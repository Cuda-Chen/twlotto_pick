#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <omp.h>
#include <random>
#include <set>
#include <sstream>
#include <string>
#include <vector>

static inline uint64_t nCr(int n, int r) {
    if (r < 0 || r > n) return 0;
    if (r > n - r) r = n - r;
    uint64_t res = 1;
    for (int i = 1; i <= r; ++i) res = res * (n - r + i) / i;
    return res;
}

static std::vector<std::vector<int>> parse_bets(const std::string& path, int v, int k) {
    std::ifstream in(path);
    if (!in) {
        std::cerr << "Error: cannot open " << path << "\n";
        std::exit(1);
    }
    std::ostringstream ss;
    ss << in.rdbuf();
    std::string content = ss.str();

    std::vector<std::vector<int>> raw;
    size_t first_non_ws = content.find_first_not_of(" \t\r\n");
    if (first_non_ws != std::string::npos && (content[first_non_ws] == '[' || content[first_non_ws] == '{')) {
        size_t pos = first_non_ws;
        if (content[pos] == '{') {
            size_t bpos = content.find("\"bets\"");
            if (bpos == std::string::npos) bpos = content.find("\"solution\"");
            pos = content.find('[', bpos);
        }
        int depth = 0, num = 0;
        bool in_num = false;
        std::vector<int> cur;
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
                        raw.push_back(cur);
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
            for (char c : line) {
                if (c >= '0' && c <= '9') {
                    num = num * 10 + (c - '0');
                    in_num = true;
                } else if (in_num) {
                    cur.push_back(num);
                    num = 0;
                    in_num = false;
                }
            }
            if (in_num) cur.push_back(num);
            if ((int)cur.size() == k) raw.push_back(cur);
        }
    }
    std::set<std::vector<int>> seen;
    std::vector<std::vector<int>> bets;
    for (auto b : raw) {
        if ((int)b.size() != k) continue;
        std::sort(b.begin(), b.end());
        bool ok = true;
        for (int i = 0; i < k; ++i) {
            if (b[i] < 1 || b[i] > v) ok = false;
            if (i > 0 && b[i] == b[i - 1]) ok = false;
        }
        if (ok && seen.insert(b).second) bets.push_back(b);
    }
    return bets;
}

static void save_improved(const std::string& path, int v, int k, const std::vector<std::vector<int>>& bets) {
    std::ofstream out(path);
    out << "{\n  \"game\": " << v << ",\n  \"pick\": " << k << ",\n  \"num_bets\": " << bets.size() << ",\n  \"bets\": [\n";
    for (size_t i = 0; i < bets.size(); ++i) {
        out << "    [";
        for (size_t j = 0; j < bets[i].size(); ++j) {
            if (j) out << ", ";
            out << bets[i][j];
        }
        out << "]" << (i + 1 < bets.size() ? "," : "") << "\n";
    }
    out << "  ]\n}\n";
}

// Fast flat index helpers (0-indexed vertices in 0..v-1)
static inline int idx3(int a, int b, int c) { return (a * 50 + b) * 50 + c; }
static inline int idx4(int a, int b, int c, int d) { return ((a * 50 + b) * 50 + c) * 50 + d; }

struct DrawInfo {
    uint64_t mask;
};

static int count_unique_and_uncovered(
    int v, int p, int k,
    const std::vector<int32_t>& tensor_id, // -1 if not a bet, else 0..num_bets-1
    int num_bets,
    int& out_uncovered,
    std::vector<uint32_t>& out_unique_count
) {
    int nthreads = omp_get_max_threads();
    std::vector<std::vector<uint32_t>> tu(nthreads, std::vector<uint32_t>(num_bets, 0));
    std::vector<uint64_t> tunc(nthreads, 0);
    const int32_t* tid_arr = tensor_id.data();

    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        auto& ucnt = tu[tid];
        uint64_t unc = 0;
        if (p == 5) {
            #pragma omp for schedule(dynamic, 1)
            for (int a = 0; a <= v - 5; ++a) {
                for (int b = a + 1; b <= v - 4; ++b) {
                    for (int c = b + 1; c <= v - 3; ++c) {
                        for (int d = c + 1; d <= v - 2; ++d) {
                            for (int e = d + 1; e < v; ++e) {
                                int hits = 0, last_id = -1;
                                if (k == 3) {
                                    int ids[10] = {
                                        tid_arr[idx3(a,b,c)], tid_arr[idx3(a,b,d)], tid_arr[idx3(a,b,e)],
                                        tid_arr[idx3(a,c,d)], tid_arr[idx3(a,c,e)], tid_arr[idx3(a,d,e)],
                                        tid_arr[idx3(b,c,d)], tid_arr[idx3(b,c,e)], tid_arr[idx3(b,d,e)],
                                        tid_arr[idx3(c,d,e)]
                                    };
                                    for (int i = 0; i < 10; ++i) if (ids[i] >= 0) { hits++; last_id = ids[i]; }
                                } else {
                                    int ids[5] = {
                                        tid_arr[idx4(a,b,c,d)], tid_arr[idx4(a,b,c,e)],
                                        tid_arr[idx4(a,b,d,e)], tid_arr[idx4(a,c,d,e)],
                                        tid_arr[idx4(b,c,d,e)]
                                    };
                                    for (int i = 0; i < 5; ++i) if (ids[i] >= 0) { hits++; last_id = ids[i]; }
                                }
                                if (hits == 0) unc++;
                                else if (hits == 1) ucnt[last_id]++;
                            }
                        }
                    }
                }
            }
        } else {
            #pragma omp for schedule(dynamic, 1)
            for (int a = 0; a <= v - 6; ++a) {
                for (int b = a + 1; b <= v - 5; ++b) {
                    for (int c = b + 1; c <= v - 4; ++c) {
                        for (int d = c + 1; d <= v - 3; ++d) {
                            for (int e = d + 1; e <= v - 2; ++e) {
                                for (int f = e + 1; f < v; ++f) {
                                    int hits = 0, last_id = -1;
                                    if (k == 3) {
                                        int ids[20] = {
                                            tid_arr[idx3(a,b,c)], tid_arr[idx3(a,b,d)], tid_arr[idx3(a,b,e)], tid_arr[idx3(a,b,f)],
                                            tid_arr[idx3(a,c,d)], tid_arr[idx3(a,c,e)], tid_arr[idx3(a,c,f)],
                                            tid_arr[idx3(a,d,e)], tid_arr[idx3(a,d,f)], tid_arr[idx3(a,e,f)],
                                            tid_arr[idx3(b,c,d)], tid_arr[idx3(b,c,e)], tid_arr[idx3(b,c,f)],
                                            tid_arr[idx3(b,d,e)], tid_arr[idx3(b,d,f)], tid_arr[idx3(b,e,f)],
                                            tid_arr[idx3(c,d,e)], tid_arr[idx3(c,d,f)], tid_arr[idx3(c,e,f)],
                                            tid_arr[idx3(d,e,f)]
                                        };
                                        for (int i = 0; i < 20; ++i) if (ids[i] >= 0) { hits++; last_id = ids[i]; if (hits > 1) break; }
                                    } else {
                                        int ids[15] = {
                                            tid_arr[idx4(a,b,c,d)], tid_arr[idx4(a,b,c,e)], tid_arr[idx4(a,b,c,f)],
                                            tid_arr[idx4(a,b,d,e)], tid_arr[idx4(a,b,d,f)], tid_arr[idx4(a,b,e,f)],
                                            tid_arr[idx4(a,c,d,e)], tid_arr[idx4(a,c,d,f)], tid_arr[idx4(a,c,e,f)],
                                            tid_arr[idx4(a,d,e,f)],
                                            tid_arr[idx4(b,c,d,e)], tid_arr[idx4(b,c,d,f)], tid_arr[idx4(b,c,e,f)],
                                            tid_arr[idx4(b,d,e,f)], tid_arr[idx4(c,d,e,f)]
                                        };
                                        for (int i = 0; i < 15; ++i) if (ids[i] >= 0) { hits++; last_id = ids[i]; if (hits > 1) break; }
                                    }
                                    if (hits == 0) unc++;
                                    else if (hits == 1) ucnt[last_id]++;
                                }
                            }
                        }
                    }
                }
            }
        }
        tunc[tid] = unc;
    }

    out_unique_count.assign(num_bets, 0);
    uint64_t total_unc = 0;
    for (int t = 0; t < nthreads; ++t) {
        total_unc += tunc[t];
        for (int i = 0; i < num_bets; ++i) out_unique_count[i] += tu[t][i];
    }
    out_uncovered = static_cast<int>(total_unc);
    int unique_bets = 0;
    for (int i = 0; i < num_bets; ++i) if (out_unique_count[i] > 0) unique_bets++;
    return unique_bets;
}

// Count how many uncovered draws remain when using uint8_t presence tensor,
// stopping early if count exceeds limit? Here we count exact total quickly via OpenMP.
static uint64_t count_uncovered_fast(int v, int p, int k, const std::vector<uint8_t>& t, std::vector<std::array<int, 6>>* sample_unc = nullptr, size_t max_samples = 64) {
    int nthreads = omp_get_max_threads();
    std::vector<uint64_t> tunc(nthreads, 0);
    std::vector<std::vector<std::array<int, 6>>> tsamp(nthreads);
    const uint8_t* ptr = t.data();

    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        uint64_t unc = 0;
        if (p == 5) {
            #pragma omp for schedule(dynamic, 1)
            for (int a = 0; a <= v - 5; ++a) {
                for (int b = a + 1; b <= v - 4; ++b) {
                    for (int c = b + 1; c <= v - 3; ++c) {
                        for (int d = c + 1; d <= v - 2; ++d) {
                            for (int e = d + 1; e < v; ++e) {
                                int hits;
                                if (k == 3) {
                                    hits = ptr[idx3(a,b,c)] + ptr[idx3(a,b,d)] + ptr[idx3(a,b,e)]
                                         + ptr[idx3(a,c,d)] + ptr[idx3(a,c,e)] + ptr[idx3(a,d,e)]
                                         + ptr[idx3(b,c,d)] + ptr[idx3(b,c,e)] + ptr[idx3(b,d,e)]
                                         + ptr[idx3(c,d,e)];
                                } else {
                                    hits = ptr[idx4(a,b,c,d)] + ptr[idx4(a,b,c,e)]
                                         + ptr[idx4(a,b,d,e)] + ptr[idx4(a,c,d,e)]
                                         + ptr[idx4(b,c,d,e)];
                                }
                                if (hits == 0) {
                                    unc++;
                                    if (sample_unc && tsamp[tid].size() < max_samples) {
                                        tsamp[tid].push_back({a, b, c, d, e, -1});
                                    }
                                }
                            }
                        }
                    }
                }
            }
        } else {
            #pragma omp for schedule(dynamic, 1)
            for (int a = 0; a <= v - 6; ++a) {
                for (int b = a + 1; b <= v - 5; ++b) {
                    for (int c = b + 1; c <= v - 4; ++c) {
                        for (int d = c + 1; d <= v - 3; ++d) {
                            for (int e = d + 1; e <= v - 2; ++e) {
                                for (int f = e + 1; f < v; ++f) {
                                    int hits;
                                    if (k == 3) {
                                        hits = ptr[idx3(a,b,c)] + ptr[idx3(a,b,d)] + ptr[idx3(a,b,e)] + ptr[idx3(a,b,f)]
                                             + ptr[idx3(a,c,d)] + ptr[idx3(a,c,e)] + ptr[idx3(a,c,f)]
                                             + ptr[idx3(a,d,e)] + ptr[idx3(a,d,f)] + ptr[idx3(a,e,f)]
                                             + ptr[idx3(b,c,d)] + ptr[idx3(b,c,e)] + ptr[idx3(b,c,f)]
                                             + ptr[idx3(b,d,e)] + ptr[idx3(b,d,f)] + ptr[idx3(b,e,f)]
                                             + ptr[idx3(c,d,e)] + ptr[idx3(c,d,f)] + ptr[idx3(c,e,f)]
                                             + ptr[idx3(d,e,f)];
                                    } else {
                                        hits = ptr[idx4(a,b,c,d)] + ptr[idx4(a,b,c,e)] + ptr[idx4(a,b,c,f)]
                                             + ptr[idx4(a,b,d,e)] + ptr[idx4(a,b,d,f)] + ptr[idx4(a,b,e,f)]
                                             + ptr[idx4(a,c,d,e)] + ptr[idx4(a,c,d,f)] + ptr[idx4(a,c,e,f)]
                                             + ptr[idx4(a,d,e,f)]
                                             + ptr[idx4(b,c,d,e)] + ptr[idx4(b,c,d,f)] + ptr[idx4(b,c,e,f)]
                                             + ptr[idx4(b,d,e,f)] + ptr[idx4(c,d,e,f)];
                                    }
                                    if (hits == 0) {
                                        unc++;
                                        if (sample_unc && tsamp[tid].size() < max_samples) {
                                            tsamp[tid].push_back({a, b, c, d, e, f});
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        tunc[tid] = unc;
    }

    uint64_t total = 0;
    for (int i = 0; i < nthreads; ++i) {
        total += tunc[i];
        if (sample_unc) {
            for (const auto& s : tsamp[i]) {
                if (sample_unc->size() < max_samples) sample_unc->push_back(s);
            }
        }
    }
    return total;
}

int main(int argc, char** argv) {
    int v = 0, k = 0;
    std::string input_path, save_path;
    double time_limit_s = 12.0;
    bool json_out = false;

    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "--game" && i + 1 < argc) v = std::stoi(argv[++i]);
        else if (a == "--pick" && i + 1 < argc) k = std::stoi(argv[++i]);
        else if (a == "--input" && i + 1 < argc) input_path = argv[++i];
        else if (a == "--seconds" && i + 1 < argc) time_limit_s = std::stod(argv[++i]);
        else if (a == "--save-improved" && i + 1 < argc) save_path = argv[++i];
        else if (a == "--json-out") json_out = true;
    }
    if ((v != 39 && v != 49) || (k != 3 && k != 4) || input_path.empty()) {
        std::cerr << "Usage: " << argv[0] << " --game 39|49 --pick 3|4 --input <file> [--seconds 12] [--save-improved <out.json>] [--json-out]\n";
        return 1;
    }
    int p = (v == 39) ? 5 : 6;
    auto bets = parse_bets(input_path, v, k);
    const int initial_bets = static_cast<int>(bets.size());

    auto t0 = std::chrono::steady_clock::now();
    size_t tsize = (k == 3) ? (50 * 50 * 50) : (50 * 50 * 50 * 50);
    std::vector<int32_t> tid_arr(tsize, -1);
    std::vector<uint8_t> pres(tsize, 0);
    for (int i = 0; i < initial_bets; ++i) {
        int id = (k == 3)
            ? idx3(bets[i][0] - 1, bets[i][1] - 1, bets[i][2] - 1)
            : idx4(bets[i][0] - 1, bets[i][1] - 1, bets[i][2] - 1, bets[i][3] - 1);
        tid_arr[id] = i;
        pres[id] = 1;
    }

    // 1. Exact redundancy check
    int initial_unc = 0;
    std::vector<uint32_t> unique_cnt;
    int unique_bets = count_unique_and_uncovered(v, p, k, tid_arr, initial_bets, initial_unc, unique_cnt);
    int removable_bets = initial_bets - unique_bets;
    uint32_t min_unique = *std::min_element(unique_cnt.begin(), unique_cnt.end());
    uint32_t max_unique = *std::max_element(unique_cnt.begin(), unique_cnt.end());

    // 2. Time-bounded OpenMP local search:
    //    Remove the bet with minimum unique-cover count (or random low-unique bet),
    //    then try 1-for-1 / 2-for-1 greedy repair swaps to reduce uncovered draws to 0!
    std::mt19937_64 rng(20261227ULL ^ (v * 100 + k));
    std::vector<int> order(initial_bets);
    for (int i = 0; i < initial_bets; ++i) order[i] = i;
    std::sort(order.begin(), order.end(), [&](int a, int b) {
        return unique_cnt[a] < unique_cnt[b];
    });

    int improved = 0;
    int best_num_bets = initial_bets;
    int iterations = 0;
    uint64_t best_unc_after_drop = UINT64_MAX;
    std::vector<std::vector<int>> best_bets;

    auto deadline = t0 + std::chrono::duration<double>(time_limit_s);

    // If any single bet is immediately removable, verify and drop it!
    if (removable_bets > 0 && initial_unc == 0) {
        std::vector<std::vector<int>> reduced;
        for (int i = 0; i < initial_bets; ++i) {
            if (unique_cnt[i] > 0) reduced.push_back(bets[i]);
        }
        // Re-check reduced (dropping multiple simultaneously could uncover a doubly-covered draw)
        std::vector<int> rm_idx;
        for (int i = 0; i < initial_bets; ++i) if (unique_cnt[i] == 0) rm_idx.push_back(i);
        // Safe drop one at a time
        std::vector<std::vector<int>> cur = bets;
        std::vector<uint8_t> cpres = pres;
        for (int idx : rm_idx) {
            int pos = (k == 3) ? idx3(bets[idx][0]-1, bets[idx][1]-1, bets[idx][2]-1)
                               : idx4(bets[idx][0]-1, bets[idx][1]-1, bets[idx][2]-1, bets[idx][3]-1);
            cpres[pos] = 0;
            if (count_uncovered_fast(v, p, k, cpres) == 0) {
                improved = 1;
            } else {
                cpres[pos] = 1;
            }
        }
        if (improved) {
            best_bets.clear();
            for (const auto& b : bets) {
                int pos = (k == 3) ? idx3(b[0]-1, b[1]-1, b[2]-1)
                                   : idx4(b[0]-1, b[1]-1, b[2]-1, b[3]-1);
                if (cpres[pos]) best_bets.push_back(b);
            }
            best_num_bets = static_cast<int>(best_bets.size());
        }
    }

    // Time-bounded swap search starting from initial_bets - 1
    while (std::chrono::steady_clock::now() < deadline && !improved) {
        // Pick one of the 100 lowest-unique-count bets to remove
        int pick_rank = std::uniform_int_distribution<int>(0, std::min(99, initial_bets - 1))(rng);
        int drop_i = order[pick_rank];
        std::vector<uint8_t> cur_pres = pres;
        int drop_pos = (k == 3)
            ? idx3(bets[drop_i][0] - 1, bets[drop_i][1] - 1, bets[drop_i][2] - 1)
            : idx4(bets[drop_i][0] - 1, bets[drop_i][1] - 1, bets[drop_i][2] - 1, bets[drop_i][3] - 1);
        cur_pres[drop_pos] = 0;

        std::vector<std::array<int, 6>> unc_samples;
        uint64_t cur_unc = count_uncovered_fast(v, p, k, cur_pres, &unc_samples, 32);
        iterations++;
        if (cur_unc < best_unc_after_drop) best_unc_after_drop = cur_unc;

        if (cur_unc == 0) {
            improved = 1;
            best_bets.clear();
            for (int i = 0; i < initial_bets; ++i) if (i != drop_i) best_bets.push_back(bets[i]);
            best_num_bets = static_cast<int>(best_bets.size());
            break;
        }

        // Try greedy 1-for-1 repair swaps for a few steps
        int local_steps = 0;
        while (local_steps < 4 && std::chrono::steady_clock::now() < deadline && !unc_samples.empty()) {
            local_steps++;
            // Choose a candidate bet inside the first uncovered draw (that isn't already present)
            auto d = unc_samples[0];
            std::vector<int> cand_pos;
            if (k == 3) {
                for (int i = 0; i < p; ++i)
                    for (int j = i + 1; j < p; ++j)
                        for (int l = j + 1; l < p; ++l) {
                            int pos = idx3(d[i], d[j], d[l]);
                            if (!cur_pres[pos] && pos != drop_pos) cand_pos.push_back(pos);
                        }
            } else {
                for (int i = 0; i < p; ++i)
                    for (int j = i + 1; j < p; ++j)
                        for (int l = j + 1; l < p; ++l)
                            for (int m = l + 1; m < p; ++m) {
                                int pos = idx4(d[i], d[j], d[l], d[m]);
                                if (!cur_pres[pos] && pos != drop_pos) cand_pos.push_back(pos);
                            }
            }
            if (cand_pos.empty()) break;

            // Sample up to 3 candidate swaps (remove a random low-unique bet, add cand)
            bool moved = false;
            int trials = std::min(3, static_cast<int>(cand_pos.size()));
            for (int tr = 0; tr < trials && std::chrono::steady_clock::now() < deadline; ++tr) {
                int add_p = cand_pos[std::uniform_int_distribution<int>(0, (int)cand_pos.size() - 1)(rng)];
                int rm_i = order[std::uniform_int_distribution<int>(0, std::min(199, initial_bets - 1))(rng)];
                int rm_p = (k == 3)
                    ? idx3(bets[rm_i][0] - 1, bets[rm_i][1] - 1, bets[rm_i][2] - 1)
                    : idx4(bets[rm_i][0] - 1, bets[rm_i][1] - 1, bets[rm_i][2] - 1, bets[rm_i][3] - 1);
                if (!cur_pres[rm_p]) continue;
                cur_pres[rm_p] = 0;
                cur_pres[add_p] = 1;
                std::vector<std::array<int, 6>> next_samp;
                uint64_t nu = count_uncovered_fast(v, p, k, cur_pres, &next_samp, 32);
                iterations++;
                if (nu < best_unc_after_drop) best_unc_after_drop = nu;
                if (nu == 0) {
                    improved = 1;
                    // Reconstruct best_bets from cur_pres
                    best_bets.clear();
                    for (int a = 0; a < v; ++a)
                        for (int b = a + 1; b < v; ++b)
                            for (int c = b + 1; c < v; ++c) {
                                if (k == 3) {
                                    if (cur_pres[idx3(a,b,c)]) best_bets.push_back({a+1,b+1,c+1});
                                } else {
                                    for (int dd = c + 1; dd < v; ++dd)
                                        if (cur_pres[idx4(a,b,c,dd)]) best_bets.push_back({a+1,b+1,c+1,dd+1});
                                }
                            }
                    best_num_bets = static_cast<int>(best_bets.size());
                    break;
                }
                if (nu < cur_unc) {
                    cur_unc = nu;
                    unc_samples = std::move(next_samp);
                    moved = true;
                    break;
                }
                cur_pres[add_p] = 0;
                cur_pres[rm_p] = 1;
            }
            if (improved || !moved) break;
        }
    }

    if (improved && !save_path.empty()) {
        save_improved(save_path, v, k, best_bets);
    }

    auto t1 = std::chrono::steady_clock::now();
    double elapsed_ms = std::chrono::duration<double, std::milli>(t1 - t0).count();

    if (json_out) {
        std::cout << "{\n";
        std::cout << "  \"game\": " << v << ",\n";
        std::cout << "  \"pick\": " << k << ",\n";
        std::cout << "  \"initial_bets\": " << initial_bets << ",\n";
        std::cout << "  \"initial_uncovered\": " << initial_unc << ",\n";
        std::cout << "  \"unique_covering_bets\": " << unique_bets << ",\n";
        std::cout << "  \"removable_single_bets\": " << removable_bets << ",\n";
        std::cout << "  \"min_unique_draws_per_bet\": " << min_unique << ",\n";
        std::cout << "  \"max_unique_draws_per_bet\": " << max_unique << ",\n";
        std::cout << "  \"search_iterations\": " << iterations << ",\n";
        std::cout << "  \"best_uncovered_after_drop\": " << best_unc_after_drop << ",\n";
        std::cout << "  \"improved\": " << (improved ? "true" : "false") << ",\n";
        std::cout << "  \"best_num_bets\": " << best_num_bets << ",\n";
        std::cout << "  \"elapsed_ms\": " << std::fixed << std::setprecision(2) << elapsed_ms << "\n";
        std::cout << "}\n";
    } else {
        std::cout << "Optimizer " << v << "-pick-" << k << " | bets=" << initial_bets
                  << " | unique=" << unique_bets << " | removable=" << removable_bets
                  << " | min_u=" << min_unique << " | max_u=" << max_unique
                  << " | iters=" << iterations << " | best_unc_drop=" << best_unc_after_drop
                  << " | improved=" << (improved ? "YES" : "NO")
                  << " | best_bets=" << best_num_bets
                  << " | elapsed=" << std::fixed << std::setprecision(1) << elapsed_ms << "ms\n";
    }
    return 0;
}
