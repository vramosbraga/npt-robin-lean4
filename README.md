# NPT-Robin: Lean 4 Formalization of Absolute-Deficit Dynamics

A machine-verified Lean 4 / Mathlib 4 formalization of the **Number Periodic Table (NPT)** structural chain—connecting elementary remainder complements (`n % d`), divisor sums ($\sigma(n)$), LCM–totient decompositions of $\psi(n) = \log L_n$, and the local replication-extension dynamics of Robin's absolute deficit $D(n)$, bridging directly to Mathlib's `RiemannHypothesis`.

## Verification Summary

- **Toolchain:** Lean `v4.37.0-rc1` / Mathlib 4
- **Core File:** `NptRobin.lean`
- **Status:** **10 / 10 core theorems verified** with **0 errors**, **0 `sorry`s**
- **Axioms used:** Standard Lean/Mathlib axioms only — `[propext, Classical.choice, Quot.sound]`

## Verified Theorems

| Namespace | Theorem | What It Establishes |
| :--- | :--- | :--- |
| `NptRobin.NPT` | `impulse_eq_ite_dvd` | Exact remainder-complement impulse identity for divisibility (`d ∣ n`). |
| `NptRobin.NPT` | `sigma_eq_rowCompSum_diff` | Expresses the divisor sum $\sigma(n)$ as a first difference of NPT row complement sums. |
| `NptRobin.NPT` | `sum_sigma_eq_rowCompSum` | Telescoping identity linking cumulative divisor sums $\sum_{k \le n} \sigma(k)$ to the NPT row sum. |
| `NptRobin.NPT` | `prime_iff_rowCompSum_diff_eq_two` | Structural primality criterion via the NPT row-complement difference. |
| `NptRobin.LCMTotient` | `totient_L_eq_prod` | Exact Euler totient product formula for $L_n = \mathrm{lcm}(1, \dots, n)$. |
| `NptRobin.LCMTotient` | `log_L_eq_log_totient_add_sum` | Exact decomposition of Chebyshev's $\psi(n) = \log L_n$ into $\log \varphi(L_n)$ plus a prime-power sum. |
| `NptRobin.Robin` | `D_eq_A_add_B` | Decomposition of Robin's absolute deficit $D(n) = e^\gamma n \log\log n - \sigma(n)$ into saturation loss $A(n)$ and ceiling residual $B(n)$. |
| `NptRobin.Robin` | `D_mul_prime` | Exact prime-step replication-extension law for $D(pN)$ in terms of $p \cdot D(N)$, smooth ceiling gain $G_p(N)$, and discrete divisor cost $S_{p,a}(N)$. |
| `NptRobin.Robin` | `D_mul_prime_gt_of_eta_lt` | Local positivity criterion for $D(pN)$ under the step-ratio condition $\eta < 1$. |
| `NptRobin.Robin` | `taskC_on_L_of_RH` | Conditional bridge proving positivity of Robin's absolute deficit on $L_n$ directly from Mathlib's `RiemannHypothesis`. |

## Scope & Mathematical Rigor

- Theorems 1–9 are **unconditional** structural identities and inequalities verified directly in Lean 4.
- Theorem 10 (`taskC_on_L_of_RH`) is **conditional** on Mathlib's `RiemannHypothesis`; this repository does not claim an independent proof of the Riemann Hypothesis.
- The goal of this formalization is **local structural resolution**: while smooth asymptotic approximations (such as $e^\gamma n \log\log n$ or Mertens products) capture global envelopes, this framework tracks the exact discrete prime-by-prime mechanics of $D(n)$ right up against the Robin ceiling.

## How to Verify Locally

Ensure [elan / Lean 4](https://www.google.com/search?q=https%3A%2F%2Flean-lang.org%2F) is installed, then clone and build:

```bash
git clone https://github.com/<your-username>/npt-robin-lean4.git
cd npt-robin-lean4
lake exe cache get
lake env lean NptRobin.lean
```

### Axiom Audit (Windows PowerShell)

```powershell
lake env lean NptRobin.lean
```

To print the exact axioms of all 10 theorems without modifying `NptRobin.lean`, uncomment the `-- #print axioms ...` lines at the bottom of `NptRobin.lean` and re-run `lake env lean NptRobin.lean`. Every theorem reports strictly:

```text
depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Related Publications (Zenodo)

- **Toward a Structural Proof of Robin's Inequality** (Oct 2026) — [https://zenodo.org/records/23240511](https://zenodo.org/records/23240511)
- **Number Behaviorism and the Number Periodic Table in Mathematics Education** (Oct 2026) — [https://zenodo.org/records/23271784](https://zenodo.org/records/23271784)
- **From the Residue Table to Divisor Sums** (July 2026) — [https://zenodo.org/records/20821488](https://zenodo.org/records/20821488)
- **Chebyshev Function, Totient of the LCM, and Structural Reformulations of RH** (Sept 2025) — [https://zenodo.org/records/17019899](https://zenodo.org/records/17019899)

## Author & License

- **Author:** Vinicius Ramos Braga — Independent Researcher ([ORCID: 0009-0000-6000-4634](https://orcid.org/0009-0000-6000-4634))
- **License:** [Apache License 2.0](https://www.google.com/search?q=LICENSE)
