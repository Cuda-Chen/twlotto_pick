#!/usr/bin/env python3
"""Local HTTP server for twlottopick web studio & C++ verification API.

Usage:
    python3 webapp/server.py --port 8080
"""

from __future__ import annotations

import argparse
import json
import mimetypes
import subprocess
import sys
import tempfile
from http import HTTPStatus
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from urllib.parse import parse_qs, urlparse

WEBAPP_DIR = Path(__file__).resolve().parent
ROOT_DIR = WEBAPP_DIR.parent
DOCS_DIR = ROOT_DIR / "docs"
CATALOG_PATH = ROOT_DIR / "data" / "catalog.json"
VERIFIER_BIN = ROOT_DIR / "cpp" / "verifier"

sys.path.insert(0, str(ROOT_DIR))
import cli as tw_cli  # noqa: E402
from core import unrank as U  # noqa: E402


STATIC_FILES = {
    "/": WEBAPP_DIR / "index.html",
    "/index.html": WEBAPP_DIR / "index.html",
    "/styles.css": WEBAPP_DIR / "styles.css",
    "/engine.js": WEBAPP_DIR / "engine.js",
    "/app.js": WEBAPP_DIR / "app.js",
    "/docs/explanation.html": DOCS_DIR / "explanation.html",
    "/docs/": DOCS_DIR / "explanation.html",
}


class Handler(BaseHTTPRequestHandler):
    def _send_json(self, payload: object, status: int = 200) -> None:
        raw = json.dumps(payload, ensure_ascii=False).encode("utf-8")
        self.send_response(status)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(raw)))
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        self.wfile.write(raw)

    def _send_file(self, path: Path) -> None:
        if not path.is_file():
            self.send_error(HTTPStatus.NOT_FOUND, "File not found")
            return
        mime, _ = mimetypes.guess_type(str(path))
        if path.suffix == ".js":
            mime = "application/javascript"
        elif path.suffix == ".css":
            mime = "text/css"
        elif path.suffix == ".html":
            mime = "text/html"
        content_type = f"{mime or 'application/octet-stream'}; charset=utf-8"
        raw = path.read_bytes()
        self.send_response(HTTPStatus.OK)
        self.send_header("Content-Type", content_type)
        self.send_header("Content-Length", str(len(raw)))
        self.end_headers()
        self.wfile.write(raw)

    def do_GET(self) -> None:  # noqa: N802
        parsed = urlparse(self.path)
        route = parsed.path

        if route in STATIC_FILES:
            self._send_file(STATIC_FILES[route])
            return

        if route == "/api/catalog":
            if not CATALOG_PATH.is_file():
                self._send_json({"error": "catalog.json missing"}, status=404)
                return
            raw = CATALOG_PATH.read_bytes()
            self.send_response(HTTPStatus.OK)
            self.send_header("Content-Type", "application/json; charset=utf-8")
            self.send_header("Content-Length", str(len(raw)))
            self.end_headers()
            self.wfile.write(raw)
            return

        if route == "/api/generate":
            qs = parse_qs(parsed.query)
            try:
                game = int(qs.get("game", ["39"])[0])
                pick = int(qs.get("pick", ["2"])[0])
                class_id = qs.get("class_id", ["canonical"])[0]
                idx_str = qs.get("index", [None])[0]
                cat = tw_cli.load_catalog()
                entry = tw_cli.get_class_entry(cat, game, pick, class_id)
                meta: dict = {}
                if idx_str is not None and idx_str != "":
                    idx = int(idx_str)
                    if pick == 2:
                        blocks, bets = U.unrank_pick2(game, idx)
                        meta = {"class_id": entry["class_id"], "index": str(idx), "blocks": blocks}
                    else:
                        base_bets, meta = tw_cli.build_bets_for_class(game, pick, entry)
                        perm = U.unrank_permutation(game, idx)
                        bets = U.apply_vertex_permutation(base_bets, perm)
                        meta["index"] = str(idx)
                        meta["permutation"] = perm
                else:
                    bets, meta = tw_cli.build_bets_for_class(game, pick, entry)
                self._send_json({
                    "game": game,
                    "pick": pick,
                    "draw_size": 5 if game == 39 else 6,
                    "num_bets": len(bets),
                    "meta": meta,
                    "bets": [list(b) for b in bets],
                })
            except Exception as exc:  # noqa: BLE001
                self._send_json({"error": str(exc)}, status=400)
            return

        if route == "/favicon.ico":
            self.send_response(HTTPStatus.NO_CONTENT)
            self.end_headers()
            return

        if route == "/api/verify":
            if not VERIFIER_BIN.is_file():
                self._send_json({"error": "C++ verifier binary not built"}, status=500)
                return
            qs = parse_qs(parsed.query)
            try:
                game = int(qs.get("game", ["39"])[0])
                pick = int(qs.get("pick", ["2"])[0])
                class_id = qs.get("class_id", ["canonical"])[0]
                idx_str = qs.get("index", [None])[0]
                seed_str = qs.get("seed", [None])[0]
                if game not in (39, 49) or pick not in (2, 3, 4):
                    raise ValueError("Invalid game or pick")
                cat = tw_cli.load_catalog()
                entry = tw_cli.get_class_entry(cat, game, pick, class_id)
                if idx_str is not None and idx_str != "":
                    idx = int(idx_str)
                    if pick == 2:
                        _, bets = U.unrank_pick2(game, idx)
                    else:
                        base_bets, _ = tw_cli.build_bets_for_class(game, pick, entry)
                        perm = U.unrank_permutation(game, idx)
                        bets = U.apply_vertex_permutation(base_bets, perm)
                else:
                    bets, _ = tw_cli.build_bets_for_class(game, pick, entry)
                if seed_str is not None and seed_str != "":
                    bets, _ = U.random_shuffle_solution(bets, game, seed=seed_str)
                with tempfile.NamedTemporaryFile("w", suffix=".json", delete=True, encoding="utf-8") as tmp:
                    json.dump({"game": game, "pick": pick, "bets": [list(b) for b in bets]}, tmp)
                    tmp.flush()
                    proc = subprocess.run(
                        [str(VERIFIER_BIN), "--game", str(game), "--pick", str(pick), "--input", tmp.name, "--json-out"],
                        capture_output=True,
                        text=True,
                        timeout=60,
                        check=True,
                    )
                self._send_json(json.loads(proc.stdout.strip()))
            except subprocess.CalledProcessError as exc:
                self._send_json({"error": exc.stderr.strip() or str(exc)}, status=500)
            except Exception as exc:  # noqa: BLE001
                self._send_json({"error": str(exc)}, status=400)
            return

        self.send_error(HTTPStatus.NOT_FOUND, f"Unknown route: {route}")

    def do_POST(self) -> None:  # noqa: N802
        parsed = urlparse(self.path)
        if parsed.path != "/api/verify":
            self.send_error(HTTPStatus.NOT_FOUND, f"Unknown POST route: {parsed.path}")
            return

        if not VERIFIER_BIN.is_file():
            self._send_json({"error": "C++ verifier binary not built"}, status=500)
            return

        try:
            length = int(self.headers.get("Content-Length", "0"))
            body = self.rfile.read(length)
            req = json.loads(body.decode("utf-8"))
            game = int(req["game"])
            pick = int(req["pick"])
            bets = req["bets"]
            if game not in (39, 49) or pick not in (2, 3, 4) or not isinstance(bets, list):
                raise ValueError("Invalid game, pick, or bets payload")
            with tempfile.NamedTemporaryFile("w", suffix=".json", delete=True, encoding="utf-8") as tmp:
                json.dump({"game": game, "pick": pick, "bets": bets}, tmp)
                tmp.flush()
                proc = subprocess.run(
                    [str(VERIFIER_BIN), "--game", str(game), "--pick", str(pick), "--input", tmp.name, "--json-out"],
                    capture_output=True,
                    text=True,
                    timeout=60,
                    check=True,
                )
            self._send_json(json.loads(proc.stdout.strip()))
        except subprocess.CalledProcessError as exc:
            self._send_json({"error": exc.stderr.strip() or str(exc)}, status=500)
        except Exception as exc:  # noqa: BLE001
            self._send_json({"error": str(exc)}, status=400)

    def log_message(self, format: str, *args: object) -> None:
        sys.stderr.write(f"[twlottopick] {self.address_string()} - {format % args}\n")


def main() -> None:
    parser = argparse.ArgumentParser(description="Serve twlottopick webapp and verification API")
    parser.add_argument("--host", default="127.0.0.1")
    parser.add_argument("--port", type=int, default=8080)
    args = parser.parse_args()
    server = ThreadingHTTPServer((args.host, args.port), Handler)
    print(f"twlottopick server listening on http://{args.host}:{args.port}/")
    print(f"Monograph available at http://{args.host}:{args.port}/docs/explanation.html")
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        print("\nShutting down.")
    finally:
        server.server_close()


if __name__ == "__main__":
    main()
