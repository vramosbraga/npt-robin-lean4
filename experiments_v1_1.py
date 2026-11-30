import math

GAMMA = 0.57721566490153286060651209008240243104215933593992
EGAMMA = math.exp(GAMMA)
BETA = 2.0 + GAMMA - math.log(4.0 * math.pi)

def sieve_primes(limit):
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[0] = sieve[1] = 0
    for i in range(2, int(limit ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i : limit + 1 : i] = b"\x00" * ((limit - i * i) // i + 1)
    return [i for i in range(2, limit + 1) if sieve[i]]

def ca_exponent(p, eps):
    lp = math.log(p)
    val = math.log(math.expm1((1.0 + eps) * lp) / math.expm1(eps * lp)) / lp
    return max(0, int(math.floor(val)) - 1)

def eval_exps(primes, exps):
    log_N = log_U = log_F = 0.0
    for p, a in zip(primes, exps):
        if a > 0:
            log_N += a * math.log(p)
            log_U -= math.log1p(-1.0 / p)
            log_F += math.log1p(-(p ** (-(a + 1))))
    U, F = math.exp(log_U), math.exp(log_F)
    sig_N = U * F
    D_N = EGAMMA * math.log(log_N) - sig_N
    A_N = U * (1.0 - F)
    return log_N, U, F, sig_N, D_N, A_N

primes = sieve_primes(20000)
print(f"Limits: (1-b)/2={(1-BETA)/2:.4f}, c_crit={(3-2*math.sqrt(2))/2:.4f}, "
      f"survival={2*math.sqrt(2)-2:.4f}, Ram=[{(2*math.sqrt(2)-2-BETA)*EGAMMA:.4f}, {(2*math.sqrt(2)-2+BETA)*EGAMMA:.4f}]")
print("    P | D(L)/A(L) |  eta(L)  | dC*sP/eg | dF*sP/eg | net*sP/eg | surv   | Ram(CA)")
for P in [101, 251, 503, 1009, 2503, 5003, 10007, 19997]:
    ps = [p for p in primes if p <= P]
    exps_L = [int(math.floor(math.log(P) / math.log(p))) for p in ps]
    eps = math.log1p(1.0 / P) / math.log(P) * (1.0 - 1e-12)
    exps_CA = [ca_exponent(p, eps) for p in ps]
    exps_CA[-1] = max(1, exps_CA[-1])
    log_L, U_L, F_L, sig_L, D_L, A_L = eval_exps(ps, exps_L)
    log_N, U_N, F_N, sig_N, D_N, A_N = eval_exps(ps, exps_CA)
    log_Lm1, _, _, sig_Lm1, D_Lm1, _ = eval_exps(ps[:-1], exps_L[:-1])
    eta_P = abs(EGAMMA * math.log1p(math.log(P) / log_Lm1) - sig_Lm1 / P) / D_Lm1
    dC = EGAMMA * math.log(log_N / log_L)
    dF = U_L * (F_N - F_L)
    s = math.sqrt(P) / EGAMMA
    print(f"{P:5d} |  {D_L/A_L:.5f}  | {eta_P:.6f} | {dC*s:+.5f} |  {dF*s:.5f} | {(dC-dF)*s:+.5f}  | {D_N/D_L:.4f} | {math.sqrt(log_N)*D_N:.4f}")