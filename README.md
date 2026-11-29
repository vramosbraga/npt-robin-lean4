# NPT-Robin: Lean 4 Formalization of Absolute-Deficit Dynamics

A machine-verified Lean 4 / Mathlib 4 formalization of the **Number Periodic Table (NPT)** structural chain—connecting elementary remainder complements (`n % d`), divisor sums ($\sigma(n)$), the $\Lambda$-weighted NPT–Riesz identity for $G_1(N)$, LCM–totient decompositions of $\psi(n) = \log L_n$, exact prime-step replication-extension dynamics of Robin's absolute deficit $D(n)$, and support-preserving $L_P \to \text{CA}$ positivity transfers, bridging directly to Mathlib's `RiemannHypothesis` and [`lsernau/grh-lean`](https://github.com/lsernau/grh-lean).

## Verification Summary (v1.2)

- **Toolchain:** Lean `v4.37.0-rc1` / Mathlib 4
- **Core File:** `NptRobin.lean`
- **Status:** **21 / 21 audited theorems** with **0 errors**, **0 `sorry`s**
- **Axioms used:** Standard Lean/Mathlib axioms only — `[propext, Classical.choice, Quot.sound]`
- **What's New in v1.2:**
  - Preserves all 15 audited v1.1 theorems verbatim.
  - Proves `NptRobin.NPT.G1_eq_gamma_sub_BLambda` (unconditional exact NPT–Riesz complement identity $G_1(N) = \gamma N - B_\Lambda(N) + (\log(N!) - N\log N + N)$).
  - Proves `D_mul_prime_gt_of_eta_lt_half` and `taskA_step_of_eta_lt_half` (Task A strict LCM deficit growth from $\eta < 1/2$).
  - Proves `ca_pos_of_normalized_margins` and `ca_central_margin_pos` (Tasks D & E: support-preserving $L_P \to N_\varepsilon$ colossally abundant positivity transfer with central margin $2\sqrt{2} - 2 - \beta > 0$).
  - Adds `NptRobin.Bridge` (`RHToNicolasBridge` and `taskC_of_RH`) for two-layer integration downstream of [`lsernau/grh-lean`](https://github.com/lsernau/grh-lean) and [`leanprover-community/riemann-hypothesis`](https://github.com/leanprover-community/riemann-hypothesis).

## Audited Theorems

| Namespace | Theorem | What It Establishes |
| :--- | :--- | :--- |
| `NptRobin.NPT` | `impulse_eq_ite_dvd` | Exact remainder-complement impulse identity for divisibility (`d ∣ n`). |
| `NptRobin.NPT` | `sigma_eq_rowCompSum_diff` | Expresses the divisor sum $\sigma(n)$ as a first difference of NPT row complement sums. |
| `NptRobin.NPT` | `sum_sigma_eq_rowCompSum` | Telescoping identity linking cumulative divisor sums $\sum_{k \le n} \sigma(k)$ to the NPT row sum. |
| `NptRobin.NPT` | `prime_iff_rowCompSum_diff_eq_two` | Structural primality criterion via the NPT row-complement difference ($n \ge 2$). |
| `NptRobin.NPT` | `G1_eq_gamma_sub_BLambda` | Exact unconditional NPT–Riesz complement identity $G_1(N) = \gamma N - B_\Lambda(N) + (\log(N!) - N\log N + N)$. |
| `NptRobin.LCMTotient` | `totient_L_eq_prod` | Exact Euler totient product formula for $L_n = \mathrm{lcm}(1, \dots, n)$. |
| `NptRobin.LCMTotient` | `log_L_eq_log_totient_add_sum` | Exact decomposition of Chebyshev's $\psi(n) = \log L_n$ into $\log \varphi(L_n)$ plus $\sum_{p \le n} \log\frac{p}{p-1}$. |
| `NptRobin.Robin` | `D_eq_A_add_B` | Decomposition of Robin's absolute deficit $D(n) = e^\gamma n \log\log n - \sigma(n)$ into saturation loss $A(n)$ and ceiling residual $B(n)$. |
| `NptRobin.Robin` | `sigma_mul_prime` | Unconditional prime-step divisor-sum law $\sigma(pN) = (p + \delta_{p,a})\sigma(N)$ for prime $p$ and $a = N.\text{factorization}\ p$. |
| `NptRobin.Robin` | `D_mul_prime` | Exact unconditional prime-step replication-extension law $D(pN) = p D(N) + G_p(N) - S_{p,a}(N)$. |
| `NptRobin.Robin` | `D_mul_prime_gt_of_eta_lt` | Unconditional strict-growth barrier: if $D(N) > 0$ and $\eta_{p,a}(N) < 1 - 1/p$, then $D(pN) > D(N)$. |
| `NptRobin.Robin` | `D_mul_prime_gt_of_eta_lt_half` | Uniform $p \ge 2$ specialization: if $D(N) > 0$ and $\eta_{p,a}(N) < 1/2$, then $D(pN) > D(N)$. |
| `NptRobin.Robin` | `taskA_step_of_eta_lt_half` | Task A strict LCM growth step: $D(L_{t-1}) < D(L_t)$ along $L_t = p L_{t-1}$ whenever $\eta < 1/2$. |
| `NptRobin.Robin` | `sigma_div_eq_U_mul_F` | Unconditional Euler-product factorization $\sigma(n)/n = U(n)F(n)$ for $F(n) = \prod_{p^a \parallel n}(1 - p^{-(a+1)})$. |
| `NptRobin.Robin` | `U_eq_of_same_primeFactors` | Proves $U(N) = U(M)$ whenever `N.primeFactors = M.primeFactors` (e.g., $L_P$ and colossally abundant $N_\varepsilon$). |
| `NptRobin.Robin` | `D_div_sub_D_div_of_same_primeFactors` | Exact support-preserving transfer identity $D(N)/N - D(M)/M = e^\gamma \log(\log N / \log M) - U(M)(F(N) - F(M))$. |
| `NptRobin.Robin` | `D_pos_of_same_primeFactors_and_budget` | Unconditional positivity transfer ($D(N) > 0$) along any support-preserving `RAISE` extension satisfying the finite-depth budget. |
| `NptRobin.Robin` | `ca_pos_of_normalized_margins` | Normalized $e^\gamma/\sqrt{P}$ transfer theorem (Tasks D & E) proving $D(N_\varepsilon) > 0$ whenever $c_F < c_L + c_{\log}$. |
| `NptRobin.Robin` | `ca_central_margin_pos` | Positivity of the central CA transfer margin $2\sqrt{2} - 2 - \beta > 0$ for $\beta \le 1/10$. |
| `NptRobin.Robin` | `taskC_on_L_of_RH` | Conditional bridge proving $D(L_x) \ge \varepsilon A(L_x)$ eventually from `NicolasRHPackage` wired directly to Mathlib's `RiemannHypothesis`. |
| `NptRobin.Bridge` | `taskC_of_RH` | Layer-1 interface discharging Task C from `RiemannHypothesis` via `RHToNicolasBridge`, ready for Layer-2 instantiation with `lsernau/grh-lean`. |

## Scope & Mathematical Rigor

- **19 theorems** (all `NPT`, `LCMTotient`, and `Robin` theorems except `taskC_on_L_of_RH`) are **unconditional** structural identities and inequalities verified directly in Lean 4.
- **2 theorems** (`Robin.taskC_on_L_of_RH` and `Bridge.taskC_of_RH`) are **conditional** on Mathlib's `RiemannHypothesis` via `NicolasRHPackage` / `RHToNicolasBridge`. This repository adopts a **two-layer architecture**: Layer 1 establishes the permanent structural dynamics downstream of RH, while Layer 2 documents optional instantiation with `Main.riemannHypothesis` from [`lsernau/grh-lean`](https://github.com/lsernau/grh-lean). It makes no claim to an independent, RH-free proof of the Riemann Hypothesis.
- The goal of this formalization is **local structural resolution**: while smooth asymptotic approximations (such as $e^\gamma n \log\log n$ or Mertens products) capture global envelopes, this framework tracks the exact discrete prime-by-prime mechanics of $D(n)$ right up against the Robin ceiling.

## How to Verify Locally

Ensure [elan / Lean 4](https://www.google.com/search?q=https%3A%2F%2Flean-lang.org%2F) is installed, then clone and verify:

```bash
git clone https://github.com/vramosbraga/npt-robin-lean4.git
cd npt-robin-lean4
lake exe cache get
lake env lean NptRobin.lean
```

### Axiom Audit

The `#print axioms` audit block at the bottom of `NptRobin.lean` runs automatically with `lake env lean NptRobin.lean`. All 21 audited theorems report strictly:

```text
depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Companion Papers & Related Publications

- **Exact Residue Ledgers, LCM–Totient Identities, and Absolute-Deficit Dynamics for Robin's Inequality (v1.2, Nov 29, 2026)** — updates v1.1: [Zenodo (DOI: 10.5281/zenodo.24564356)](https://www.google.com/search?q=https%3A%2F%2Fdoi.org%2F10.5281%2Fzenodo.24564356) | [aiXiv (2611.03098)](https://www.google.com/search?q=https%3A%2F%2Faixiv.online%2Fabs%2F2611.03098) *(updates v1.0: [10.5281/zenodo.24457010](https://www.google.com/search?q=https%3A%2F%2Fdoi.org%2F10.5281%2Fzenodo.24457010))*
- **From Formal Verification to Human Understanding: Why AI Theorem-Proving Needs a Discrete Interpretability Layer (Nov 2026)** — [https://doi.org/10.5281/zenodo.24539029](https://www.google.com/search?q=https%3A%2F%2Fdoi.org%2F10.5281%2Fzenodo.24539029)
- **Toward a Structural Proof of Robin's Inequality (Oct 2026)** — [https://zenodo.org/records/23240511](https://www.google.com/search?q=https%3A%2F%2Fzenodo.org%2Frecords%2F23240511)
- **Number Behaviorism and the Number Periodic Table in Mathematics Education (Oct 2026)** — [https://zenodo.org/records/23271784](https://www.google.com/search?q=https%3A%2F%2Fzenodo.org%2Frecords%2F23271784)
- **From the Residue Table to Divisor Sums (July 2026)** — [https://zenodo.org/records/20821488](https://www.google.com/search?q=https%3A%2F%2Fzenodo.org%2Frecords%2F20821488)
- **Chebyshev Function, Totient of the LCM, and Structural Reformulations of RH (Sept 2025)** — [https://zenodo.org/records/17019899](https://www.google.com/search?q=https%3A%2F%2Fzenodo.org%2Frecords%2F17019899)

## Author & License

- **Author:** Vinicius Ramos Braga — Independent Researcher ([ORCID: 0009-0000-6000-4634](https://www.google.com/search?q=https%3A%2F%2Forcid.org%2F0009-0000-6000-4634))
- **License:** [Apache License 2.0](https://www.google.com/search?q=LICENSE)
