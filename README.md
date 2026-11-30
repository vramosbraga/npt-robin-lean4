# NPT-Robin: Lean 4 Formalization of Absolute-Deficit Dynamics

A machine-verified Lean 4 / Mathlib 4 formalization of the **Number Periodic Table (NPT)** structural chain—connecting elementary remainder complements (`n % d`), divisor sums ($\sigma(n)$), LCM–totient decompositions of $\psi(n) = \log L_n$, exact prime-step replication-extension dynamics of Robin's absolute deficit $D(n)$, and support-preserving $L_P \to \mathrm{CA}$ positivity transfers, bridging directly to Mathlib's `RiemannHypothesis`.

## Verification Summary (v1.2)

- **Toolchain:** Lean `v4.37.0-rc1` / Mathlib 4
- **Core File:** `NptRobin.lean`
- **Status:** **15 / 15 audited theorems verified** with **0 errors**, **0 `sorry`s**, and **0 linter warnings**
- **Axioms used:** Standard Lean/Mathlib axioms only — `[propext, Classical.choice, Quot.sound]`
- **What's New in v1.2:**
  - Synced canonical root `NptRobin.lean` (eliminating `hsigma`, proving `sigma_mul_prime` and `sigma_div_eq_U_mul_F` unconditionally, and formalizing the support-preserving $L_P \to \mathrm{CA}$ transfer laws with zero long-line warnings).
  - Companion manuscript v1.2 adds Proposition 4.3 (asymptotic $L_P \to \mathrm{CA}$ transfer law: net transfer $-(3 - 2\sqrt{2})e^\gamma/\sqrt{P}$, critical threshold $c_{\mathrm{crit}} = \frac{3 - 2\sqrt{2}}{2} \approx 0.0858$, and $\approx 82.84\%$ normalized survival under RH) and Table 2 (reproducible numerical verification from $P = 101$ to $P = 19{,}997$ via `experiments_v1_1.py`, recovering Ramanujan's 1915 constants `[1.3932, 1.5578]`).

## Verified Theorems

| Namespace | Theorem | What It Establishes |
| :--- | :--- | :--- |
| `NptRobin.NPT` | `impulse_eq_ite_dvd` | Exact remainder-complement impulse identity for divisibility (`d ∣ n`). |
| `NptRobin.NPT` | `sigma_eq_rowCompSum_diff` | Expresses the divisor sum $\sigma(n)$ as a first difference of NPT row complement sums. |
| `NptRobin.NPT` | `sum_sigma_eq_rowCompSum` | Telescoping identity linking cumulative divisor sums $\sum_{k \le n} \sigma(k)$ to the NPT row sum. |
| `NptRobin.NPT` | `prime_iff_rowCompSum_diff_eq_two` | Structural primality criterion via the NPT row-complement difference ($n \ge 2$). |
| `NptRobin.LCMTotient` | `totient_L_eq_prod` | Exact Euler totient product formula for $L_n = \mathrm{lcm}(1, \dots, n)$. |
| `NptRobin.LCMTotient` | `log_L_eq_log_totient_add_sum` | Exact decomposition of Chebyshev's $\psi(n) = \log L_n$ into $\log \varphi(L_n)$ plus $\sum_{p \le n} \log\frac{p}{p-1}$. |
| `NptRobin.Robin` | `D_eq_A_add_B` | Decomposition of Robin's absolute deficit $D(n) = e^\gamma n \log\log n - \sigma(n)$ into saturation loss $A(n)$ and ceiling residual $B(n)$. |
| `NptRobin.Robin` | `sigma_mul_prime` | Unconditional prime-step divisor-sum law $\sigma(pN) = (p + \delta_{p,a})\sigma(N)$ for prime $p$ and $a = N.\text{factorization}\ p$. |
| `NptRobin.Robin` | `D_mul_prime` | Exact unconditional prime-step replication-extension law $D(pN) = p D(N) + G_p(N) - S_{p,a}(N)$. |
| `NptRobin.Robin` | `D_mul_prime_gt_of_eta_lt` | Unconditional strict-growth barrier: if $D(N) > 0$ and $\eta_{p,a}(N) < 1 - 1/p$, then $D(pN) > D(N)$. |
| `NptRobin.Robin` | `sigma_div_eq_U_mul_F` | Unconditional Euler-product factorization $\sigma(n)/n = U(n)F(n)$ for $F(n) = \prod_{p^a \parallel n}(1 - p^{-(a+1)})$. |
| `NptRobin.Robin` | `U_eq_of_same_primeFactors` | Proves $U(N) = U(M)$ whenever `N.primeFactors = M.primeFactors` (e.g., $L_P$ and colossally abundant $N_\varepsilon$). |
| `NptRobin.Robin` | `D_div_sub_D_div_of_same_primeFactors` | Exact support-preserving transfer identity $D(N)/N - D(M)/M = e^\gamma \log(\log N / \log M) - U(M)(F(N) - F(M))$. |
| `NptRobin.Robin` | `D_pos_of_same_primeFactors_and_budget` | Unconditional positivity transfer ($D(N) > 0$) along any support-preserving `RAISE` extension satisfying the finite-depth budget. |
| `NptRobin.Robin` | `taskC_on_L_of_RH` | Formally verifies the Task C deduction from the packaged Nicolas lower bound in `NicolasRHPackage` wired to Mathlib's `RiemannHypothesis`. |

## Scope & Mathematical Rigor

- Theorems 1–14 are **unconditional** structural identities and inequalities verified directly in Lean 4.
- Theorem 15 (`taskC_on_L_of_RH`) is **conditional** on Mathlib's `RiemannHypothesis` via the explicit analytic-interface record `NicolasRHPackage` (the analytic derivation of Nicolas's bound from RH is supplied in Theorem 5.1 of the companion manuscript).
- This repository makes no claim to prove RH unconditionally or establish new spatial prime-counting/gap bounds; it contributes structural knowledge of how prime-factor organization and exponent depth drive divisor-sum growth inside integers.

## How to Verify Locally

Ensure [elan / Lean 4](https://lean-lang.org/) is installed, then clone and verify:

```bash
git clone https://github.com/vramosbraga/npt-robin-lean4.git
cd npt-robin-lean4
lake exe cache get
lake env lean NptRobin.lean
```

### Axiom Audit

The `#print axioms` audit block at the bottom of `NptRobin.lean` runs automatically with `lake env lean NptRobin.lean`. All 15 audited theorems report strictly:

```text
depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Numerical Verification (Table 2, $P = 101$ to $19{,}997$)

```bash
python experiments_v1_1.py
```

## Companion Papers & Related Publications

- **Exact Residue Ledgers, LCM–Totient Identities, and Absolute-Deficit Dynamics for Robin's Inequality (v1.2, Nov 2026)** — [Zenodo (DOI: 10.5281/zenodo.24688257)](https://doi.org/10.5281/zenodo.24688257) | [aiXiv (`2611.03098`)](https://aixiv.online/abs/2611.03098) *(updates v1.1: [10.5281/zenodo.24564356](https://doi.org/10.5281/zenodo.24564356), v1.0: [10.5281/zenodo.24457010](https://doi.org/10.5281/zenodo.24457010))*
- **From Formal Verification to Human Understanding: Why AI Theorem-Proving Needs a Discrete Interpretability Layer (Nov 2026)** — [https://doi.org/10.5281/zenodo.24539029](https://doi.org/10.5281/zenodo.24539029)
- **Toward a Structural Proof of Robin's Inequality (Oct 2026)** — [https://zenodo.org/records/23240511](https://zenodo.org/records/23240511)
- **Number Behaviorism and the Number Periodic Table in Mathematics Education (Oct 2026)** — [https://zenodo.org/records/23271784](https://zenodo.org/records/23271784)
- **From the Residue Table to Divisor Sums (July 2026)** — [https://zenodo.org/records/20821488](https://zenodo.org/records/20821488)
- **Chebyshev Function, Totient of the LCM, and Structural Reformulations of RH (Sept 2025)** — [https://zenodo.org/records/17019899](https://zenodo.org/records/17019899)

## Author & License

- **Author:** Vinicius Ramos Braga — Independent Researcher ([ORCID: 0009-0000-6000-4634](https://orcid.org/0009-0000-6000-4634))
- **License:** [Apache License 2.0](LICENSE)
