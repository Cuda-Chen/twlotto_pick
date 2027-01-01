#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <map>
#include <omp.h>
#include <set>
#include <sstream>
#include <string>
#include <vector>

static inline uint64_t nCr(int n, int r) {
    if (r < 0 || r > n) return 0;
    if (r > n - r) r = n - r;
    uint64_t res = 1;
    for (int i = 1; i <= r; ++i) {
        res = res * (n - r + i) / i;
    }
    return res;
}

static std::vector<std::vector<int>> parse_bets(const std::string& path, int v, int k, int& duplicates) {
    std::ifstream in(path);
    if (!in) {
        std::cerr << "Error: cannot open input file: " << path << "\n";
        std::exit(1);
    }
    std::ostringstream ss;
    ss << in.rdbuf();
    std::string content = ss.str();

    std::vector<std::vector<int>> raw_bets;
    // Detect JSON vs txt/csv
    size_t first_non_ws = content.find_first_not_of(" \t\r\n");
    if (first_non_ws != std::string::npos && (content[first_non_ws] == '[' || content[first_non_ws] == '{')) {
        // Locate "bets" or "solution" array if object
        size_t pos = first_non_ws;
        if (content[pos] == '{') {
            size_t bpos = content.find("\"bets\"");
            if (bpos == std::string::npos) bpos = content.find("\"solution\"");
            if (bpos == std::string::npos) bpos = content.find("\"blocks\"");
            if (bpos == std::string::npos) {
                std::cerr << "Error: JSON object missing bets/solution/blocks array\n";
                std::exit(1);
            }
            pos = content.find('[', bpos);
            if (pos == std::string::npos) {
                std::cerr << "Error: malformed JSON array\n";
                std::exit(1);
            }
        }
        // Parse array of arrays of integers starting at pos
        int depth = 0;
        std::vector<int> cur;
        bool in_num = false;
        int num = 0;
        for (size_t i = pos; i < content.size(); ++i) {
            char c = content[i];
            if (c >= '0' && c <= '9') {
                num = num * 10 + (c - '0');
                in_num = true;
            } else {
                if (in_num) {
                    if (depth == 2) cur.push_back(num);
                    num = 0;
                    in_num = false;
                }
                if (c == '[') {
                    depth++;
                    if (depth == 2) cur.clear();
                } else if (c == ']') {
                    if (depth == 2 && !cur.empty()) {
                        raw_bets.push_back(cur);
                        cur.clear();
                    }
                    depth--;
                    if (depth == 0) break;
                }
            }
        }
    } else {
        std::istringstream ls(content);
        std::string line;
        while (std::getline(ls, line)) {
            if (line.empty() || line[0] == '#') continue;
            std::vector<int> cur;
            int num = 0;
            bool in_num = false;
            bool has_alpha = false;
            for (char c : line) {
                if (c >= '0' && c <= '9') {
                    num = num * 10 + (c - '0');
                    in_num = true;
                } else {
                    if ((c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z')) has_alpha = true;
                    if (in_num) {
                        cur.push_back(num);
                        num = 0;
                        in_num = false;
                    }
                }
            }
            if (in_num) cur.push_back(num);
            if (has_alpha && (int)cur.size() != k) continue; // skip header row
            if ((int)cur.size() == k + 1 && cur[0] >= 1) {
                // Allow optional leading index column in CSV? Only skip if first token looks like header
                raw_bets.push_back(std::vector<int>(cur.begin() + 1, cur.end()));
            } else if ((int)cur.size() == k) {
                raw_bets.push_back(cur);
            }
        }
    }

    duplicates = 0;
    std::set<std::vector<int>> seen;
    std::vector<std::vector<int>> bets;
    for (auto b : raw_bets) {
        if ((int)b.size() != k) {
            std::cerr << "Error: bet size " << b.size() << " != " << k << "\n";
            std::exit(1);
        }
        std::sort(b.begin(), b.end());
        for (int i = 0; i < k; ++i) {
            if (b[i] < 1 || b[i] > v) {
                std::cerr << "Error: ball " << b[i] << " out of range 1.." << v << "\n";
                std::exit(1);
            }
            if (i > 0 && b[i] == b[i - 1]) {
                std::cerr << "Error: duplicate ball inside bet\n";
                std::exit(1);
            }
        }
        if (!seen.insert(b).second) {
            duplicates++;
        } else {
            bets.push_back(b);
        }
    }
    return bets;
}

static void print_usage(const char* prog) {
    std::cerr << "Usage: " << prog << " --game 39|49 --pick 2|3|4 --input <file> [--json-out]\n";
}

int main(int argc, char** argv) {
    int v = 0, k = 0;
    std::string input_path;
    bool json_out = false;

    for (int i = 1; i < argc; ++i) {
        std::string arg = argv[i];
        if (arg == "--game" && i + 1 < argc) {
            v = std::stoi(argv[++i]);
        } else if (arg == "--pick" && i + 1 < argc) {
            k = std::stoi(argv[++i]);
        } else if (arg == "--input" && i + 1 < argc) {
            input_path = argv[++i];
        } else if (arg == "--json-out") {
            json_out = true;
        } else {
            print_usage(argv[0]);
            return 1;
        }
    }
    if ((v != 39 && v != 49) || (k < 2 || k > 4) || input_path.empty()) {
        print_usage(argv[0]);
        return 1;
    }
    int p = (v == 39) ? 5 : 6;
    int duplicates = 0;
    auto bets = parse_bets(input_path, v, k, duplicates);
    const int num_bets = static_cast<int>(bets.size());

    auto t0 = std::chrono::steady_clock::now();

    // Build lookup tensors (0-indexed: 0..v-1)
    std::array<uint64_t, 50> adj2{};
    std::vector<uint8_t> t3;
    std::vector<uint8_t> t4;
    if (k == 2) {
        for (const auto& b : bets) {
            int x = b[0] - 1, y = b[1] - 1;
            adj2[x] |= (1ULL << y);
            adj2[y] |= (1ULL << x);
        }
    } else if (k == 3) {
        t3.assign(50 * 50 * 50, 0);
        for (const auto& b : bets) {
            int x = b[0] - 1, y = b[1] - 1, z = b[2] - 1;
            t3[(x * 50 + y) * 50 + z] = 1;
        }
    } else {
        t4.assign(50 * 50 * 50 * 50, 0);
        for (const auto& b : bets) {
            int w = b[0] - 1, x = b[1] - 1, y = b[2] - 1, z = b[3] - 1;
            t4[((w * 50 + x) * 50 + y) * 50 + z] = 1;
        }
    }

    const int max_possible = static_cast<int>(nCr(p, k));
    int nthreads = omp_get_max_threads();
    std::vector<std::vector<uint64_t>> thread_hist(nthreads, std::vector<uint64_t>(max_possible + 1, 0));
    std::vector<uint64_t> thread_draws(nthreads, 0);
    std::vector<uint64_t> thread_sum(nthreads, 0);
    std::vector<int> thread_min(nthreads, max_possible + 1);
    std::vector<int> thread_max(nthreads, -1);
    std::vector<std::array<int, 6>> thread_sample(nthreads);

    auto record_draw = [&](int tid, int hits, const std::array<int, 6>& d) {
        thread_draws[tid]++;
        thread_sum[tid] += hits;
        thread_hist[tid][hits]++;
        if (hits < thread_min[tid]) {
            thread_min[tid] = hits;
            thread_sample[tid] = d;
        }
        if (hits > thread_max[tid]) {
            thread_max[tid] = hits;
        }
    };

    const uint8_t* p3 = t3.data();
    const uint8_t* p4 = t4.data();

    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        std::array<int, 6> draw{};
        if (p == 5) {
            // Enumerate all (a < b < c < d < e) in [0, v)
            #pragma omp for schedule(dynamic, 1)
            for (int a = 0; a <= v - 5; ++a) {
                draw[0] = a + 1;
                const uint64_t ma = adj2[a];
                for (int b = a + 1; b <= v - 4; ++b) {
                    draw[1] = b + 1;
                    const int ab2 = (k == 2) ? static_cast<int>((ma >> b) & 1ULL) : 0;
                    const uint64_t mab = (k == 2) ? (ma | adj2[b]) : 0;
                    const int ab3_base = (a * 50 + b) * 50;
                    for (int c = b + 1; c <= v - 3; ++c) {
                        draw[2] = c + 1;
                        int h3 = 0;
                        int h2c = 0;
                        if (k == 2) {
                            h2c = ab2 + static_cast<int>(((ma >> c) & 1ULL) + ((adj2[b] >> c) & 1ULL));
                        } else if (k == 3) {
                            h3 = p3[ab3_base + c];
                        }
                        const int ac3_base = (a * 50 + c) * 50;
                        const int bc3_base = (b * 50 + c) * 50;
                        const int abc4_base = ((a * 50 + b) * 50 + c) * 50;
                        for (int d = c + 1; d <= v - 2; ++d) {
                            draw[3] = d + 1;
                            int h4d = 0;
                            int h3d = 0;
                            int h2d = 0;
                            if (k == 2) {
                                uint64_t md = adj2[d];
                                h2d = h2c + __builtin_popcountll(md & ((1ULL << a) | (1ULL << b) | (1ULL << c)));
                                (void)mab;
                            } else if (k == 3) {
                                h3d = h3 + p3[ab3_base + d] + p3[ac3_base + d] + p3[bc3_base + d];
                            } else {
                                h4d = p4[abc4_base + d];
                            }
                            const int ad3_base = (a * 50 + d) * 50;
                            const int bd3_base = (b * 50 + d) * 50;
                            const int cd3_base = (c * 50 + d) * 50;
                            const int abd4_base = ((a * 50 + b) * 50 + d) * 50;
                            const int acd4_base = ((a * 50 + c) * 50 + d) * 50;
                            const int bcd4_base = ((b * 50 + c) * 50 + d) * 50;
                            const uint64_t mask_abcd = (1ULL << a) | (1ULL << b) | (1ULL << c) | (1ULL << d);
                            for (int e = d + 1; e < v; ++e) {
                                draw[4] = e + 1;
                                int hits = 0;
                                if (k == 2) {
                                    hits = h2d + __builtin_popcountll(adj2[e] & mask_abcd);
                                } else if (k == 3) {
                                    hits = h3d + p3[ab3_base + e] + p3[ac3_base + e] + p3[ad3_base + e]
                                               + p3[bc3_base + e] + p3[bd3_base + e] + p3[cd3_base + e];
                                } else {
                                    hits = h4d + p4[abc4_base + e] + p4[abd4_base + e]
                                               + p4[acd4_base + e] + p4[bcd4_base + e];
                                }
                                record_draw(tid, hits, draw);
                            }
                        }
                    }
                }
            }
        } else {
            // p == 6: Enumerate all (a < b < c < d < e < f) in [0, v)
            #pragma omp for schedule(dynamic, 1)
            for (int a = 0; a <= v - 6; ++a) {
                draw[0] = a + 1;
                const uint64_t ma = adj2[a];
                for (int b = a + 1; b <= v - 5; ++b) {
                    draw[1] = b + 1;
                    const int ab2 = (k == 2) ? static_cast<int>((ma >> b) & 1ULL) : 0;
                    const int ab3_base = (a * 50 + b) * 50;
                    for (int c = b + 1; c <= v - 4; ++c) {
                        draw[2] = c + 1;
                        int h2c = 0, h3c = 0;
                        if (k == 2) {
                            h2c = ab2 + static_cast<int>(((ma >> c) & 1ULL) + ((adj2[b] >> c) & 1ULL));
                        } else if (k == 3) {
                            h3c = p3[ab3_base + c];
                        }
                        const int ac3_base = (a * 50 + c) * 50;
                        const int bc3_base = (b * 50 + c) * 50;
                        const int abc4_base = ((a * 50 + b) * 50 + c) * 50;
                        const uint64_t mask_abc = (1ULL << a) | (1ULL << b) | (1ULL << c);
                        for (int d = c + 1; d <= v - 3; ++d) {
                            draw[3] = d + 1;
                            int h2d = 0, h3d = 0, h4d = 0;
                            if (k == 2) {
                                h2d = h2c + __builtin_popcountll(adj2[d] & mask_abc);
                            } else if (k == 3) {
                                h3d = h3c + p3[ab3_base + d] + p3[ac3_base + d] + p3[bc3_base + d];
                            } else {
                                h4d = p4[abc4_base + d];
                            }
                            const int ad3_base = (a * 50 + d) * 50;
                            const int bd3_base = (b * 50 + d) * 50;
                            const int cd3_base = (c * 50 + d) * 50;
                            const int abd4_base = ((a * 50 + b) * 50 + d) * 50;
                            const int acd4_base = ((a * 50 + c) * 50 + d) * 50;
                            const int bcd4_base = ((b * 50 + c) * 50 + d) * 50;
                            const uint64_t mask_abcd = mask_abc | (1ULL << d);
                            for (int e = d + 1; e <= v - 2; ++e) {
                                draw[4] = e + 1;
                                int h2e = 0, h3e = 0, h4e = 0;
                                if (k == 2) {
                                    h2e = h2d + __builtin_popcountll(adj2[e] & mask_abcd);
                                } else if (k == 3) {
                                    h3e = h3d + p3[ab3_base + e] + p3[ac3_base + e] + p3[ad3_base + e]
                                              + p3[bc3_base + e] + p3[bd3_base + e] + p3[cd3_base + e];
                                } else {
                                    h4e = h4d + p4[abc4_base + e] + p4[abd4_base + e]
                                              + p4[acd4_base + e] + p4[bcd4_base + e];
                                }
                                const int ae3_base = (a * 50 + e) * 50;
                                const int be3_base = (b * 50 + e) * 50;
                                const int ce3_base = (c * 50 + e) * 50;
                                const int de3_base = (d * 50 + e) * 50;
                                const int abe4_base = ((a * 50 + b) * 50 + e) * 50;
                                const int ace4_base = ((a * 50 + c) * 50 + e) * 50;
                                const int ade4_base = ((a * 50 + d) * 50 + e) * 50;
                                const int bce4_base = ((b * 50 + c) * 50 + e) * 50;
                                const int bde4_base = ((b * 50 + d) * 50 + e) * 50;
                                const int cde4_base = ((c * 50 + d) * 50 + e) * 50;
                                const uint64_t mask_abcde = mask_abcd | (1ULL << e);
                                for (int f = e + 1; f < v; ++f) {
                                    draw[5] = f + 1;
                                    int hits = 0;
                                    if (k == 2) {
                                        hits = h2e + __builtin_popcountll(adj2[f] & mask_abcde);
                                    } else if (k == 3) {
                                        hits = h3e + p3[ab3_base + f] + p3[ac3_base + f] + p3[ad3_base + f] + p3[ae3_base + f]
                                                   + p3[bc3_base + f] + p3[bd3_base + f] + p3[be3_base + f]
                                                   + p3[cd3_base + f] + p3[ce3_base + f] + p3[de3_base + f];
                                    } else {
                                        hits = h4e + p4[abc4_base + f] + p4[abd4_base + f] + p4[abe4_base + f]
                                                   + p4[acd4_base + f] + p4[ace4_base + f] + p4[ade4_base + f]
                                                   + p4[bcd4_base + f] + p4[bce4_base + f] + p4[bde4_base + f]
                                                   + p4[cde4_base + f];
                                    }
                                    record_draw(tid, hits, draw);
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    auto t1 = std::chrono::steady_clock::now();
    double elapsed_ms = std::chrono::duration<double, std::milli>(t1 - t0).count();

    std::vector<uint64_t> hist(max_possible + 1, 0);
    uint64_t total_draws = 0;
    uint64_t total_hits_sum = 0;
    int min_hits = max_possible + 1;
    int max_hits = -1;
    std::array<int, 6> sample_min_draw{};

    for (int t = 0; t < nthreads; ++t) {
        total_draws += thread_draws[t];
        total_hits_sum += thread_sum[t];
        for (int h = 0; h <= max_possible; ++h) hist[h] += thread_hist[t][h];
        if (thread_min[t] < min_hits) {
            min_hits = thread_min[t];
            sample_min_draw = thread_sample[t];
        }
        if (thread_max[t] > max_hits) {
            max_hits = thread_max[t];
        }
    }
    uint64_t expected_draws = nCr(v, p);
    uint64_t expected_sum = static_cast<uint64_t>(num_bets) * nCr(v - k, p - k);
    uint64_t uncovered_draws = hist[0];
    double mean_hits = static_cast<double>(total_hits_sum) / static_cast<double>(total_draws);

    if (json_out) {
        std::cout << "{\n";
        std::cout << "  \"game\": " << v << ",\n";
        std::cout << "  \"pick\": " << k << ",\n";
        std::cout << "  \"draw_size\": " << p << ",\n";
        std::cout << "  \"num_bets\": " << num_bets << ",\n";
        std::cout << "  \"duplicate_bets\": " << duplicates << ",\n";
        std::cout << "  \"total_draws\": " << total_draws << ",\n";
        std::cout << "  \"expected_draws\": " << expected_draws << ",\n";
        std::cout << "  \"uncovered_draws\": " << uncovered_draws << ",\n";
        std::cout << "  \"min_hits\": " << min_hits << ",\n";
        std::cout << "  \"max_hits\": " << max_hits << ",\n";
        std::cout << "  \"total_hits_sum\": " << total_hits_sum << ",\n";
        std::cout << "  \"expected_hits_sum\": " << expected_sum << ",\n";
        std::cout << "  \"mean_hits\": " << std::fixed << std::setprecision(10) << mean_hits << ",\n";
        std::cout << "  \"sample_min_win_draw\": [";
        for (int i = 0; i < p; ++i) {
            if (i) std::cout << ", ";
            std::cout << sample_min_draw[i];
        }
        std::cout << "],\n";
        std::cout << "  \"hits_histogram\": {";
        bool first = true;
        for (int h = 0; h <= max_possible; ++h) {
            if (hist[h] > 0) {
                if (!first) std::cout << ", ";
                std::cout << "\"" << h << "\": " << hist[h];
                first = false;
            }
        }
        std::cout << "},\n";
        std::cout << "  \"elapsed_ms\": " << std::fixed << std::setprecision(2) << elapsed_ms << ",\n";
        std::cout << "  \"threads\": " << nthreads << "\n";
        std::cout << "}\n";
    } else {
        std::cout << "Game: " << v << "-pick-" << k << " (p=" << p << ") | Bets: " << num_bets
                  << " (dups: " << duplicates << ")\n";
        std::cout << "Draws checked: " << total_draws << " / " << expected_draws
                  << " | Uncovered: " << uncovered_draws << "\n";
        std::cout << "Min hits: " << min_hits << " | Max hits: " << max_hits
                  << " | Mean hits: " << std::fixed << std::setprecision(6) << mean_hits << "\n";
        std::cout << "Total hits sum: " << total_hits_sum << " (expected " << expected_sum << ")\n";
        std::cout << "Sample min-win draw: [";
        for (int i = 0; i < p; ++i) {
            if (i) std::cout << ", ";
            std::cout << sample_min_draw[i];
        }
        std::cout << "]\n";
        std::cout << "Elapsed: " << std::fixed << std::setprecision(2) << elapsed_ms << " ms\n";
    }

    if (total_draws != expected_draws || total_hits_sum != expected_sum) {
        std::cerr << "INTERNAL ERROR: checksum mismatch!\n";
        return 2;
    }
    return 0;
}
