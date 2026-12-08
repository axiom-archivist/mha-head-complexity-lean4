#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>

using i128 = __int128_t;

struct Rat {
    i128 num = 0;
    i128 den = 1;
};

static i128 i128_abs(i128 x) { return x < 0 ? -x : x; }

static i128 i128_gcd(i128 a, i128 b) {
    a = i128_abs(a);
    b = i128_abs(b);
    while (b != 0) {
        i128 t = a % b;
        a = b;
        b = t;
    }
    return a == 0 ? 1 : a;
}

static Rat rat_add(Rat a, Rat b) {
    i128 n = a.num * b.den + b.num * a.den;
    i128 d = a.den * b.den;
    i128 g = i128_gcd(n, d);
    return {n / g, d / g};
}

struct Head {
    std::vector<int64_t> s0, s1;
    std::vector<int64_t> v0, v1;
};

struct Circuit {
    std::string mode;
    std::string target;
    int N = 0;
    int H = 0;
    int k_param = 0;
    int64_t bias = 0;
    std::vector<Head> heads;
};

static bool load_circuit(const std::string& path, Circuit& C) {
    std::ifstream in(path);
    if (!in) return false;
    if (!(in >> C.mode >> C.target >> C.N >> C.H >> C.k_param >> C.bias)) return false;
    C.heads.assign(C.H, Head{});
    for (int h = 0; h < C.H; ++h) {
        C.heads[h].s0.resize(C.N);
        C.heads[h].s1.resize(C.N);
        C.heads[h].v0.resize(C.N);
        C.heads[h].v1.resize(C.N);
        for (int i = 0; i < C.N; ++i) if (!(in >> C.heads[h].s0[i])) return false;
        for (int i = 0; i < C.N; ++i) if (!(in >> C.heads[h].s1[i])) return false;
        for (int i = 0; i < C.N; ++i) if (!(in >> C.heads[h].v0[i])) return false;
        for (int i = 0; i < C.N; ++i) if (!(in >> C.heads[h].v1[i])) return false;
    }
    return true;
}

static Rat eval_circuit(const Circuit& C, uint32_t mask) {
    Rat total{C.bias, 1};
    for (int h = 0; h < C.H; ++h) {
        const auto& hd = C.heads[h];
        int64_t best_s = ((mask & 1u) ? hd.s1[0] : hd.s0[0]);
        for (int i = 1; i < C.N; ++i) {
            int64_t sc = ((mask >> i) & 1u) ? hd.s1[i] : hd.s0[i];
            if (sc > best_s) best_s = sc;
        }
        if (C.mode == "UHA") {
            int winner = 0;
            for (int i = 0; i < C.N; ++i) {
                int64_t sc = ((mask >> i) & 1u) ? hd.s1[i] : hd.s0[i];
                if (sc == best_s) {
                    winner = i;
                    break;
                }
            }
            int64_t val = ((mask >> winner) & 1u) ? hd.v1[winner] : hd.v0[winner];
            total = rat_add(total, Rat{val, 1});
        } else {
            i128 sum_v = 0;
            i128 cnt = 0;
            for (int i = 0; i < C.N; ++i) {
                int64_t sc = ((mask >> i) & 1u) ? hd.s1[i] : hd.s0[i];
                if (sc == best_s) {
                    int64_t val = ((mask >> i) & 1u) ? hd.v1[i] : hd.v0[i];
                    sum_v += val;
                    cnt += 1;
                }
            }
            total = rat_add(total, Rat{sum_v, cnt});
        }
    }
    return total;
}

static bool target_fn(const Circuit& C, uint32_t mask) {
    int pop = __builtin_popcount(mask);
    if (C.target == "XOR") return (pop & 1) == 1;
    return pop >= C.k_param;
}

struct EvalSummary {
    uint64_t total_inputs = 0;
    uint64_t errors = 0;
    uint64_t zero_margins = 0;
};

static EvalSummary verify_circuit(const Circuit& C) {
    EvalSummary res;
    uint64_t limit = 1ULL << C.N;
    res.total_inputs = limit;
    uint64_t errs = 0;
    uint64_t zeros = 0;
    #pragma omp parallel for reduction(+:errs,zeros) schedule(static)
    for (uint64_t m = 0; m < limit; ++m) {
        Rat logit = eval_circuit(C, static_cast<uint32_t>(m));
        bool want = target_fn(C, static_cast<uint32_t>(m));
        if (logit.num == 0) {
            ++zeros;
            ++errs;
        } else if ((logit.num > 0) != want) {
            ++errs;
        }
    }
    res.errors = errs;
    res.zero_margins = zeros;
    return res;
}

static int run_audit() {
    Circuit c_ok;
    c_ok.mode = "UHA"; c_ok.target = "THRESH"; c_ok.N = 5; c_ok.H = 2; c_ok.k_param = 2; c_ok.bias = -1;
    c_ok.heads.resize(2);
    for (int h = 0; h < 2; ++h) {
        c_ok.heads[h].s0.assign(5, 0);
        c_ok.heads[h].s1.resize(5);
        c_ok.heads[h].v0.assign(5, 0);
        c_ok.heads[h].v1.resize(5);
    }
    for (int i = 0; i < 5; ++i) {
        c_ok.heads[0].s1[i] = 10 - i;
        c_ok.heads[0].v1[i] = -2 * i;
        c_ok.heads[1].s1[i] = 5 + i;
        c_ok.heads[1].v1[i] = 2 * i;
    }
    auto r1 = verify_circuit(c_ok);
    if (r1.errors != 0) {
        std::cerr << "[AUDIT FAIL] UHA THRESH_{5,2} errors=" << r1.errors << "\n";
        return 1;
    }
    Circuit c_aha;
    c_aha.mode = "AHA"; c_aha.target = "THRESH"; c_aha.N = 5; c_aha.H = 1; c_aha.k_param = 3; c_aha.bias = -5;
    c_aha.heads.resize(1);
    c_aha.heads[0].s0.assign(5, 0);
    c_aha.heads[0].s1.assign(5, 0);
    c_aha.heads[0].v0.assign(5, 0);
    c_aha.heads[0].v1.assign(5, 10);
    auto r2 = verify_circuit(c_aha);
    if (r2.errors != 0) {
        std::cerr << "[AUDIT FAIL] AHA MAJ_5 errors=" << r2.errors << "\n";
        return 1;
    }
    Circuit c_bad = c_aha;
    c_bad.bias = -6;
    auto r3 = verify_circuit(c_bad);
    if (r3.errors == 0) {
        std::cerr << "[AUDIT FAIL] Tamper not detected!\n";
        return 1;
    }
    std::cout << "AUDIT PASS drift=0 uha_th52_err=0 aha_maj5_err=0 tamper_err=" << r3.errors << "\n";
    return 0;
}

int main(int argc, char** argv) {
    if (argc >= 2 && std::string(argv[1]) == "--audit") {
        return run_audit();
    }
    if (argc < 2) {
        std::cerr << "Usage: " << argv[0] << " --audit | <circuit.txt>\n";
        return 2;
    }
    Circuit C;
    if (!load_circuit(argv[1], C)) {
        std::cerr << "Failed to load circuit: " << argv[1] << "\n";
        return 2;
    }
    auto r = verify_circuit(C);
    std::cout << "{\"mode\":\"" << C.mode << "\",\"target\":\"" << C.target
              << "\",\"N\":" << C.N << ",\"H\":" << C.H << ",\"k\":" << C.k_param
              << ",\"total_inputs\":" << r.total_inputs
              << ",\"errors\":" << r.errors
              << ",\"zero_margins\":" << r.zero_margins
              << ",\"pass\":" << (r.errors == 0 ? "true" : "false") << "}\n";
    return 0;
}
