/-
Copyright (c) 2026 Vinicius Ramos Braga (ORCID: 0009-0000-6000-4634).
All rights reserved.

Unified Lean 4 / Mathlib 4 formalization of the exact arithmetic identities and
structural Robin-deficit laws across:
  1. From the Residue Table to Divisor Sums (Zenodo 20821488)
  2. Chebyshev Function, Totient of the LCM, and Structural Reformulations of RH (Zenodo 17019899)
  3. Toward a Structural Proof of Robin's Inequality (Zenodo 23240511)

Status: v1.2 — Extends the 15 audited zero-`sorry` theorems of v1.1 (Lean v4.37.0-rc1 / Mathlib 4)
to 21 theorems:
  - Preserves all 15 audited v1.1 theorems verbatim.
  - Adds Proposition 5.1 (`NPT.G1_eq_gamma_sub_BLambda`): unconditional exact NPT–Riesz
    complement identity `G_1(N) = γ N - B_Λ(N) + (log(N!) - N log N + N)`.
  - Adds Theorem 5.2(3) (`Robin.D_mul_prime_gt_of_eta_lt_half`, `Robin.taskA_step_of_eta_lt_half`):
    strict prime-power LCM deficit growth from `η < 1/2`.
  - Adds Theorem 5.3 (`Robin.ca_pos_of_normalized_margins`, `Robin.ca_central_margin_pos`):
    support-preserving `L_P -> N_ε` CA positivity transfer with central margin `2√2 - 2 - β > 0`.
  - Adds `Bridge.RHToNicolasBridge` and `Bridge.taskC_of_RH`: Layer-1 / Layer-2 integration
    interface targeting `lsernau/grh-lean` (`Main.riemannHypothesis`).

Run `lake env lean NptRobin.lean` to type-check and print axioms.
-/

import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

open scoped BigOperators

namespace NptRobin

/-!
================================================================================
SECTION 1: NPT Residue & Positive-Complement Identities (Zenodo 20821488, 23240511 §3)
================================================================================
-/
namespace NPT

/-- Ordinary residue `R(n, d) = n mod d`. -/
def R (n d : ℕ) : ℕ := n % d

/-- Strictly positive complement `C(n, d) = d - (n mod d)` (denoted `M(i, j)` in 20821488). -/
def C (n d : ℕ) : ℕ := d - n % d

/-- Adjacent-row complement impulse `I(n, d) = 1 + C(n, d) - C(n - 1, d)`. -/
def impulse (n d : ℕ) : ℤ := 1 + (C n d : ℤ) - (C (n - 1) d : ℤ)

/-- Growing positive-complement row sum `B_row(n) = ∑_{d=1}^n C(n, d)`. -/
def rowCompSum (n : ℕ) : ℕ := ∑ d ∈ Finset.Icc 1 n, C n d

/-- Exact adjacent-row impulse identity (Zenodo 20821488, Theorem 1 / 23240511 Eq. 7):
    for `n ≥ 1` and `d ≥ 1`, `1 + C(n, d) - C(n - 1, d) = d` if `d ∣ n` and `0` otherwise. -/
theorem impulse_eq_ite_dvd {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) :
    impulse n d = if d ∣ n then (d : ℤ) else 0 := by
  unfold impulse C
  have hd_pos : 0 < d := hd
  have hle1 : n % d ≤ d := le_of_lt (Nat.mod_lt n hd_pos)
  have hle2 : (n - 1) % d ≤ d := le_of_lt (Nat.mod_lt (n - 1) hd_pos)
  split_ifs with h
  · have hmod0 : n % d = 0 := Nat.mod_eq_zero_of_dvd h
    obtain ⟨k, hk⟩ := h
    rcases k with _ | k'
    · simp at hk; omega
    · have hsub : n - 1 = d * k' + (d - 1) := by
        rw [hk, Nat.mul_succ]
        omega
      have hmod1 : (n - 1) % d = d - 1 := by
        rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      rw [hmod0, hmod1]
      omega
  · have hmod_pos : 0 < n % d := Nat.pos_of_ne_zero (fun h0 => h (Nat.dvd_of_mod_eq_zero h0))
    have hmod_prev : (n - 1) % d = n % d - 1 := by
      have hdiv : n = d * (n / d) + n % d := (Nat.div_add_mod n d).symm
      have hsub : n - 1 = d * (n / d) + (n % d - 1) := by omega
      rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [hmod_prev]
    omega

/-- Local divisor-sum identity (Zenodo 20821488 / 23240511 Prop. 3.3):
    `σ(n) = rowCompSum(n) - rowCompSum(n - 1) + n - 1` for all `n ≥ 1`. -/
theorem sigma_eq_rowCompSum_diff {n : ℕ} (hn : 1 ≤ n) :
    (ArithmeticFunction.sigma 1 n : ℤ) =
      (rowCompSum n : ℤ) - (rowCompSum (n - 1) : ℤ) + (n : ℤ) - 1 := by
  have hsum_imp :
      ∑ d ∈ Finset.Icc 1 n, impulse n d = (ArithmeticFunction.sigma 1 n : ℤ) := by
    calc ∑ d ∈ Finset.Icc 1 n, impulse n d
        = ∑ d ∈ Finset.Icc 1 n, (if d ∣ n then (d : ℤ) else 0) := by
          refine Finset.sum_congr rfl ?_
          intro d hd
          exact impulse_eq_ite_dvd hn (Finset.mem_Icc.mp hd).1
      _ = ∑ d ∈ (Finset.Icc 1 n).filter (· ∣ n), (d : ℤ) := by
          rw [Finset.sum_filter]
      _ = ∑ d ∈ n.divisors, (d : ℤ) := by
          congr 1
      _ = (ArithmeticFunction.sigma 1 n : ℤ) := by
          rw [ArithmeticFunction.sigma_apply]
          simp
  have hCn_prev : C (n - 1) n = 1 := by
    unfold C
    rcases eq_or_lt_of_le hn with rfl | hgt
    · simp
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hsum_expand :
      ∑ d ∈ Finset.Icc 1 n, impulse n d =
        (n : ℤ) + (rowCompSum n : ℤ) - ((rowCompSum (n - 1) : ℤ) + 1) := by
    unfold impulse rowCompSum
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : ∑ _d ∈ Finset.Icc 1 n, (1 : ℤ) = (n : ℤ) := by
      simp [Nat.card_Icc]
    have hprev_split :
        ∑ d ∈ Finset.Icc 1 n, (C (n - 1) d : ℤ) =
          (∑ d ∈ Finset.Icc 1 (n - 1), (C (n - 1) d : ℤ)) + 1 := by
      have : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
        ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [this, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), add_comm, hCn_prev]
      norm_cast
    rw [h1, hprev_split]
    push_cast
    ring
  linarith

/-- Cumulative divisor-sum ledger (Zenodo 20821488):
    `∑_{m=1}^n σ(m) = rowCompSum(n) + n(n - 1)/2`. -/
theorem sum_sigma_eq_rowCompSum (n : ℕ) :
    (∑ m ∈ Finset.Icc 1 n, (ArithmeticFunction.sigma 1 m : ℤ)) =
      (rowCompSum n : ℤ) + ((n * (n - 1) / 2 : ℕ) : ℤ) := by
  induction n with
  | zero =>
    simp [rowCompSum]
  | succ k ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]
    have hdiff := sigma_eq_rowCompSum_diff (n := k + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hdiff
    have htri : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
      rcases k with _ | k
      · simp
      · have h2 : (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
        rw [h2, Nat.add_mul_div_left _ _ (by omega)]
        simp
    rw [Nat.add_sub_cancel, htri, Nat.cast_add]
    push_cast at hdiff
    linarith

/-- Structural primality criterion (Zenodo 20821488):
    for `n ≥ 2`, `n` is prime iff `rowCompSum(n) - rowCompSum(n - 1) = 2`. -/
theorem prime_iff_rowCompSum_diff_eq_two {n : ℕ} (hn : 2 ≤ n) :
    Nat.Prime n ↔ (rowCompSum n : ℤ) - (rowCompSum (n - 1) : ℤ) = 2 := by
  have hdiff := sigma_eq_rowCompSum_diff (n := n) (by omega)
  constructor
  · intro hp
    have hsig : ArithmeticFunction.sigma 1 n = n + 1 := by
      rw [ArithmeticFunction.sigma_apply, hp.divisors, Finset.sum_pair hp.ne_one.symm]
      simp [add_comm]
    linarith
  · intro h2
    have hsig : ArithmeticFunction.sigma 1 n = n + 1 := by
      have : (ArithmeticFunction.sigma 1 n : ℤ) = (n : ℤ) + 1 := by linarith
      exact_mod_cast this
    rw [ArithmeticFunction.sigma_apply] at hsig
    simp only [pow_one] at hsig
    by_contra hnp
    have hne1 : n ≠ 1 := by omega
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne1
    have hp_lt : p < n := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hpdvd) (fun h => hnp (h ▸ hp))
    have hsub : ({1, p, n} : Finset ℕ) ⊆ n.divisors := by
      intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rw [Nat.mem_divisors]
      rcases hd with rfl | rfl | rfl
      · exact ⟨one_dvd _, by omega⟩
      · exact ⟨hpdvd, by omega⟩
      · exact ⟨dvd_refl _, by omega⟩
    have hle : ∑ d ∈ ({1, p, n} : Finset ℕ), d ≤ ∑ d ∈ n.divisors, d :=
      Finset.sum_le_sum_of_subset hsub
    have hcard : ∑ d ∈ ({1, p, n} : Finset ℕ), d = 1 + p + n := by
      rw [Finset.sum_insert, Finset.sum_pair (ne_of_lt hp_lt)]
      · ring
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        push Not
        exact ⟨hp.ne_one.symm, hne1.symm⟩
    have hp2 : 2 ≤ p := hp.two_le
    omega

/-- The ζ-case corrected Riesz-mean prime-power sum `G₁(N)` of Alpöge–Claude (v1.2, Eq. 16). -/
noncomputable def G1 (N : ℕ) : ℝ :=
  (∑ n ∈ Finset.Icc 1 N,
    ArithmeticFunction.vonMangoldt n * ((N : ℝ) / (n : ℝ) - 1))
  - (N : ℝ) * Real.log (N : ℝ)
  + (1 + Real.eulerMascheroniConstant) * (N : ℝ)

/-- The `Λ`-weighted NPT row-complement sum `B_Λ(N) = ∑_{n=1}^N (Λ(n)/n) · C(N, n)`. -/
noncomputable def BLambda (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N,
    (ArithmeticFunction.vonMangoldt n / (n : ℝ)) * (C N n : ℝ)

/-- Exact columnwise identity: `N / n - 1 = ⌊N / n⌋ - C(N, n) / n` for `n ≥ 1`. -/
lemma div_sub_one_eq_natDiv_sub_C_div {N n : ℕ} (hn : 1 ≤ n) :
    (N : ℝ) / (n : ℝ) - 1 = ((N / n : ℕ) : ℝ) - (C N n : ℝ) / (n : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmod_lt : N % n < n := Nat.mod_lt N (by omega)
  have hdiv : (n : ℝ) * ((N / n : ℕ) : ℝ) + (N % n : ℝ) = (N : ℝ) := by
    exact_mod_cast Nat.div_add_mod N n
  have hcomp : (C N n : ℝ) = (n : ℝ) - (N % n : ℝ) := by
    unfold C
    exact Nat.cast_sub (le_of_lt hmod_lt)
  rw [hcomp]
  field_simp [hn0]
  linarith

/-- Chebyshev's exact factorial identity: `∑_{n=1}^N Λ(n) ⌊N / n⌋ = log(N!)`. -/
lemma sum_vonMangoldt_mul_natDiv_eq_log_factorial (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N,
      ArithmeticFunction.vonMangoldt n * ((N / n : ℕ) : ℝ) =
    Real.log (Nat.factorial N : ℝ) := by
  have hfact : Real.log (Nat.factorial N : ℝ) =
      ∑ m ∈ Finset.Icc 1 N, Real.log (m : ℝ) := by
    induction N with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le k)), ← ih]
      rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul]
      · ring
      · exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      · exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [hfact]
  have hlog : ∀ m ∈ Finset.Icc 1 N,
      Real.log (m : ℝ) = ∑ d ∈ m.divisors, ArithmeticFunction.vonMangoldt d := by
    intro m _
    exact (ArithmeticFunction.vonMangoldt_sum).symm
  rw [Finset.sum_congr rfl hlog]
  calc
    ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n * ((N / n : ℕ) : ℝ)
      = ∑ d ∈ Finset.Icc 1 N,
          ∑ m ∈ (Finset.Icc 1 N).filter (fun m => d ∣ m),
            ArithmeticFunction.vonMangoldt d := by
        refine Finset.sum_congr rfl fun d hd => ?_
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        congr 1
        have hd_pos : 0 < d := (Finset.mem_Icc.mp hd).1
        have hcard : ((Finset.Icc 1 N).filter (fun m => d ∣ m)).card = N / d := by
          have hbij : (Finset.Icc 1 N).filter (fun m => d ∣ m) =
              (Finset.Icc 1 (N / d)).image (fun k => d * k) := by
            ext m
            simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
            constructor
            · rintro ⟨⟨hm1, hmN⟩, ⟨k, rfl⟩⟩
              refine ⟨k, ⟨?_, ?_⟩, rfl⟩
              · rcases eq_or_ne k 0 with rfl | hk0
                · simp at hm1
                · exact Nat.pos_of_ne_zero hk0
              · exact (Nat.le_div_iff_mul_le hd_pos).2 (by simpa [mul_comm] using hmN)
            · rintro ⟨k, ⟨hk1, hkN⟩, rfl⟩
              refine ⟨⟨?_, ?_⟩, ⟨k, rfl⟩⟩
              · exact Nat.one_le_mul hd_pos hk1
              · have := (Nat.le_div_iff_mul_le hd_pos).1 hkN
                simpa [mul_comm] using this
          rw [hbij, Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hd_pos h)]
          simp [Nat.card_Icc]
        exact_mod_cast hcard.symm
    _ = ∑ m ∈ Finset.Icc 1 N,
          ∑ d ∈ (Finset.Icc 1 N).filter (fun d => d ∣ m),
            ArithmeticFunction.vonMangoldt d := by
        rw [Finset.sum_comm]
    _ = ∑ m ∈ Finset.Icc 1 N, ∑ d ∈ m.divisors, ArithmeticFunction.vonMangoldt d := by
        refine Finset.sum_congr rfl fun m hm => ?_
        congr 1
        ext d
        simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hmN : m ≤ N := (Finset.mem_Icc.mp hm).2
        constructor
        · rintro ⟨⟨_, _⟩, hdm⟩
          exact ⟨hdm, by omega⟩
        · rintro ⟨hdm, _⟩
          have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdm (by omega)
          have hd_le : d ≤ m := Nat.le_of_dvd (by omega) hdm
          exact ⟨⟨hd_pos, le_trans hd_le hmN⟩, hdm⟩

/-- **Proposition 5.1 (v1.2, Eq. 17 — Unconditional Exact):**
    Exact NPT–Riesz complement identity:
    `G₁(N) = γ N - B_Λ(N) + (log(N!) - N log N + N)` for every `N ≥ 0`. -/
theorem G1_eq_gamma_sub_BLambda (N : ℕ) :
    G1 N =
      Real.eulerMascheroniConstant * (N : ℝ)
      - BLambda N
      + (Real.log (Nat.factorial N : ℝ) - (N : ℝ) * Real.log (N : ℝ) + (N : ℝ)) := by
  unfold G1 BLambda
  have hsum :
      ∑ n ∈ Finset.Icc 1 N,
        ArithmeticFunction.vonMangoldt n * ((N : ℝ) / (n : ℝ) - 1) =
      Real.log (Nat.factorial N : ℝ)
      - ∑ n ∈ Finset.Icc 1 N,
          (ArithmeticFunction.vonMangoldt n / (n : ℝ)) * (C N n : ℝ) := by
    rw [← sum_vonMangoldt_mul_natDiv_eq_log_factorial N, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [div_sub_one_eq_natDiv_sub_C_div (Finset.mem_Icc.mp hn).1]
    ring
  rw [hsum]
  ring

end NPT

/-!
================================================================================
SECTION 2: Chebyshev ψ, LCM Totient, and Exact Decomposition (Zenodo 17019899)
================================================================================
-/
namespace LCMTotient

/-- Least common multiple `L_n = lcm(1, 2, ..., n)`. -/
def L (n : ℕ) : ℕ := (Finset.Icc 1 n).lcm id

/-- Chebyshev's second function `ψ(n) = ∑_{k=1}^n Λ(k)`. -/
noncomputable def psi (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k

/-- Positivity of `L n`. -/
lemma L_pos (n : ℕ) : 0 < L n := by
  unfold L
  refine Nat.pos_of_ne_zero ?_
  intro h0
  rw [Finset.lcm_eq_zero_iff] at h0
  obtain ⟨k, hk, hk0⟩ := h0
  simp only [Finset.mem_Icc, id_eq] at hk hk0
  omega

/-- A prime power `p^r` divides `Nat.lcm a b` iff it divides `a` or `b` (for `a, b ≠ 0`). -/
lemma prime_pow_dvd_lcm_iff {p r a b : ℕ} (hp : Nat.Prime p) (ha : a ≠ 0) (hb : b ≠ 0) :
    p ^ r ∣ Nat.lcm a b ↔ p ^ r ∣ a ∨ p ^ r ∣ b := by
  have hlcm : Nat.lcm a b ≠ 0 := Nat.lcm_ne_zero ha hb
  rw [hp.pow_dvd_iff_le_factorization hlcm,
      hp.pow_dvd_iff_le_factorization ha,
      hp.pow_dvd_iff_le_factorization hb,
      Nat.factorization_lcm ha hb,
      Finsupp.sup_apply, le_sup_iff]

/-- If a prime power `p^r` (`r ≥ 1`) divides `s.lcm id` over a finset of nonzero naturals,
    then it divides some element of `s`. -/
lemma prime_pow_dvd_finset_lcm {p r : ℕ} (hp : Nat.Prime p) (hr : 1 ≤ r)
    (s : Finset ℕ) (hs : ∀ k ∈ s, k ≠ 0) (hdvd : p ^ r ∣ s.lcm id) :
    ∃ k ∈ s, p ^ r ∣ k := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.lcm_empty] at hdvd
    have hle := Nat.le_of_dvd one_pos hdvd
    have hgt : 1 < p ^ r := one_lt_pow₀ hp.one_lt (by omega)
    omega
  | @insert a s has ih =>
    rw [Finset.lcm_insert] at hdvd
    have ha : a ≠ 0 := hs a (Finset.mem_insert_self a s)
    have hs' : ∀ k ∈ s, k ≠ 0 := fun k hk => hs k (Finset.mem_insert_of_mem hk)
    have hslcm : s.lcm id ≠ 0 := by
      intro h0
      rw [Finset.lcm_eq_zero_iff] at h0
      obtain ⟨k, hk, hk0⟩ := h0
      exact hs' k hk hk0
    rcases (prime_pow_dvd_lcm_iff hp ha hslcm).mp hdvd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨k, hk, hkdvd⟩ := ih hs' h2
      exact ⟨k, Finset.mem_insert_of_mem hk, hkdvd⟩

/-- Prime factorization of `L n` equals `Nat.log p n` for primes `p ≤ n` and `0` otherwise. -/
lemma factorization_L (n p : ℕ) (hp : Nat.Prime p) :
    (L n).factorization p = Nat.log p n := by
  have hLne : L n ≠ 0 := ne_of_gt (L_pos n)
  have h1 : (L n).factorization p ≤ Nat.log p n := by
    by_contra hgt
    push Not at hgt
    have hdvd : p ^ (Nat.log p n + 1) ∣ L n := by
      rw [hp.pow_dvd_iff_le_factorization hLne]
      exact Nat.succ_le_of_lt hgt
    have hne : ∀ k ∈ Finset.Icc 1 n, k ≠ 0 := fun k hk => by
      have := (Finset.mem_Icc.mp hk).1; omega
    obtain ⟨k, hk, hkdvd⟩ :=
      prime_pow_dvd_finset_lcm hp (Nat.succ_pos _) (Finset.Icc 1 n) hne hdvd
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    have hpow_le : p ^ (Nat.log p n + 1) ≤ n :=
      le_trans (Nat.le_of_dvd (by omega) hkdvd) hkn
    have hlog_ge : Nat.log p n + 1 ≤ Nat.log p n :=
      Nat.le_log_of_pow_le hp.one_lt hpow_le
    omega
  have h2 : Nat.log p n ≤ (L n).factorization p := by
    rw [← hp.pow_dvd_iff_le_factorization hLne]
    by_cases h0 : Nat.log p n = 0
    · simp [h0]
    · have hle : p ^ Nat.log p n ≤ n := Nat.pow_log_le_self p (by
        intro hn0; subst hn0; simp at h0)
      have hpos : 1 ≤ p ^ Nat.log p n := Nat.one_le_pow _ _ hp.pos
      exact Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨hpos, hle⟩)
  exact le_antisymm h1 h2

/-- The prime factors of `L n` are precisely the primes `≤ n`. -/
lemma primeFactors_L (n : ℕ) : (L n).primeFactors = Nat.primesLE n := by
  have hLne : L n ≠ 0 := ne_of_gt (L_pos n)
  ext p
  simp only [Nat.mem_primeFactors, Nat.mem_primesLE]
  constructor
  · rintro ⟨hp, hdvd, _⟩
    refine ⟨?_, hp⟩
    have hpos : 0 < (L n).factorization p :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
        (by rw [Nat.support_factorization]; exact Nat.mem_primeFactors.mpr ⟨hp, hdvd, hLne⟩))
    rw [factorization_L n p hp] at hpos
    exact le_trans (by simpa using Nat.pow_le_pow_right hp.pos hpos)
      (Nat.pow_log_le_self p (by intro h0; subst h0; simp at hpos))
  · rintro ⟨hpn, hp⟩
    exact ⟨hp, Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨hp.one_lt.le, hpn⟩), hLne⟩

/-- **Theorem 3.1 (Zenodo 17019899):** Closed product formula for Euler's totient of `L_n`:
    `φ(L_n) = ∏_{p ≤ n, p prime} (p ^ ⌊log_p n⌋ - p ^ (⌊log_p n⌋ - 1))`. -/
theorem totient_L_eq_prod (n : ℕ) :
    (L n).totient =
      ∏ p ∈ Nat.primesLE n, (p ^ Nat.log p n - p ^ (Nat.log p n - 1)) := by
  have hLne : L n ≠ 0 := ne_of_gt (L_pos n)
  rw [Nat.totient_eq_prod_factorization hLne, Finsupp.prod, Nat.support_factorization,
      primeFactors_L]
  refine Finset.prod_congr rfl ?_
  intro p hp
  have hp_prime : Nat.Prime p := (Nat.mem_primesLE.mp hp).2
  have hpn : p ≤ n := (Nat.mem_primesLE.mp hp).1
  have hlog_pos : 1 ≤ Nat.log p n := Nat.le_log_of_pow_le hp_prime.one_lt (by simpa using hpn)
  rw [factorization_L n p hp_prime]
  have hsub : Nat.log p n = (Nat.log p n - 1) + 1 := by omega
  conv_rhs => rw [hsub, pow_succ]
  rw [Nat.add_sub_cancel, Nat.mul_sub_left_distrib, mul_one]

/-- Euler product ratio in `ℝ`: for any `m > 0`,
    `m / φ(m) = ∏_{p ∈ m.primeFactors} (p / (p - 1))`. -/
lemma nat_div_totient_eq_prod {m : ℕ} (hm : 0 < m) :
    (m : ℝ) / (m.totient : ℝ) =
      ∏ p ∈ m.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
  have htot_pos : (0 : ℝ) < (m.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hm
  have hprod_sub_ne : (∏ p ∈ m.primeFactors, ((p : ℝ) - 1)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr ?_
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    linarith
  have heuler : m.totient * ∏ p ∈ m.primeFactors, p = m * ∏ p ∈ m.primeFactors, (p - 1) :=
    Nat.totient_mul_prod_primeFactors m
  have heulerR :
      (m.totient : ℝ) * (∏ p ∈ m.primeFactors, (p : ℝ)) =
        (m : ℝ) * (∏ p ∈ m.primeFactors, ((p : ℝ) - 1)) := by
    have hcast : ((m.totient * ∏ p ∈ m.primeFactors, p : ℕ) : ℝ) =
        ((m * ∏ p ∈ m.primeFactors, (p - 1) : ℕ) : ℝ) := by
      exact_mod_cast heuler
    push_cast at hcast
    have hsub_prod :
        (∏ p ∈ m.primeFactors, ((p - 1 : ℕ) : ℝ)) =
          ∏ p ∈ m.primeFactors, ((p : ℝ) - 1) := by
      refine Finset.prod_congr rfl ?_
      intro p hp
      have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_lt.le
      exact Nat.cast_sub hp1
    rw [hsub_prod] at hcast
    exact hcast
  rw [Finset.prod_div_distrib, div_eq_div_iff htot_pos.ne' hprod_sub_ne]
  linarith

/-- **Theorem 4.1 (Zenodo 17019899):** Exact decomposition of Chebyshev's `ψ(n)` in the
    LCM–totient gauge:
    `log(L_n) = log φ(L_n) + ∑_{p ≤ n, p prime} log (p / (p - 1))`. -/
theorem log_L_eq_log_totient_add_sum (n : ℕ) :
    Real.log (L n : ℝ) =
      Real.log ((L n).totient : ℝ) +
        ∑ p ∈ Nat.primesLE n, Real.log ((p : ℝ) / ((p : ℝ) - 1)) := by
  have hLpos : (0 : ℝ) < (L n : ℝ) := by exact_mod_cast L_pos n
  have htot_pos : (0 : ℝ) < ((L n).totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (L_pos n)
  have hratio :
      (L n : ℝ) / ((L n).totient : ℝ) =
        ∏ p ∈ Nat.primesLE n, ((p : ℝ) / ((p : ℝ) - 1)) := by
    rw [nat_div_totient_eq_prod (L_pos n), primeFactors_L]
  have hlog_div :
      Real.log ((L n : ℝ) / ((L n).totient : ℝ)) =
        Real.log (L n : ℝ) - Real.log ((L n).totient : ℝ) :=
    Real.log_div hLpos.ne' htot_pos.ne'
  have hlog_prod :
      Real.log (∏ p ∈ Nat.primesLE n, ((p : ℝ) / ((p : ℝ) - 1))) =
        ∑ p ∈ Nat.primesLE n, Real.log ((p : ℝ) / ((p : ℝ) - 1)) := by
    refine Real.log_prod ?_
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
    exact div_ne_zero (by linarith) (by linarith)
  rw [hratio, hlog_prod] at hlog_div
  linarith

end LCMTotient

/-!
================================================================================
SECTION 3: Robin Absolute Deficit, Saturation Decomposition, and Exact Dynamics
           (Zenodo 23240511 §§2, 4, 5, 7)
================================================================================
-/
namespace Robin

/-- Smooth Robin ceiling `C(n) = e^γ · n · log(log n)`. -/
noncomputable def C (n : ℕ) : ℝ :=
  Real.exp Real.eulerMascheroniConstant * (n : ℝ) * Real.log (Real.log (n : ℝ))

/-- Absolute Robin deficit `D(n) = e^γ · n · log(log n) - σ(n)`. -/
noncomputable def D (n : ℕ) : ℝ := C n - (ArithmeticFunction.sigma 1 n : ℝ)

/-- Saturated Euler support factor `U(n) = n / φ(n)`. -/
noncomputable def U (n : ℕ) : ℝ := (n : ℝ) / (n.totient : ℝ)

/-- Finite-depth factor `F(n) = ∏_{p^a ∥ n} (1 - p^{-(a+1)})`. -/
noncomputable def F (n : ℕ) : ℝ :=
  ∏ p ∈ n.primeFactors, (1 - ((p : ℝ) ^ (n.factorization p + 1))⁻¹)

/-- Positive saturation loss `A(n) = n^2 / φ(n) - σ(n)`. -/
noncomputable def A (n : ℕ) : ℝ :=
  (n : ℝ) ^ 2 / (n.totient : ℝ) - (ArithmeticFunction.sigma 1 n : ℝ)

/-- Residual ceiling comparison `B(n) = e^γ · n · log(log n) - n^2 / φ(n)`. -/
noncomputable def B (n : ℕ) : ℝ := C n - (n : ℝ) ^ 2 / (n.totient : ℝ)

/-- **Proposition 4.1(a) (Zenodo 23240511, Eq. 12):** Exact absolute saturation decomposition
    `D(n) = A(n) + B(n)`. -/
theorem D_eq_A_add_B (n : ℕ) : D n = A n + B n := by
  unfold D A B
  ring

/-- **Smooth-discrete surplus (Zenodo 23240511, Eq. 4):**
    `C(m * n) - m * C(n) = e^γ · m · n · log(1 + log m / log n)`. -/
theorem C_mul_sub_mul_C {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n) :
    C (m * n) - (m : ℝ) * C n =
      Real.exp Real.eulerMascheroniConstant * (m : ℝ) * (n : ℝ) *
        Real.log (1 + Real.log (m : ℝ) / Real.log (n : ℝ)) := by
  unfold C
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
  have hlogm_nonneg : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
  have hlogmn_pos : 0 < Real.log ((m * n : ℕ) : ℝ) := by
    push_cast
    rw [Real.log_mul hm_pos.ne' (by linarith)]
    linarith
  have harg : Real.log ((m * n : ℕ) : ℝ) / Real.log (n : ℝ) =
      1 + Real.log (m : ℝ) / Real.log (n : ℝ) := by
    push_cast
    rw [Real.log_mul hm_pos.ne' (by linarith), add_div, div_self hlogn_pos.ne', add_comm]
  rw [← harg, Real.log_div hlogmn_pos.ne' hlogn_pos.ne']
  push_cast
  ring

/-- Exact prime-power divisor sum in `ℝ`:
    `σ(p^a) = (p^{a+1} - 1) / (p - 1)` for prime `p`. -/
lemma sigma_prime_pow_real {p : ℕ} (hp : Nat.Prime p) (a : ℕ) :
    (ArithmeticFunction.sigma 1 (p ^ a) : ℝ) =
      ((p : ℝ) ^ (a + 1) - 1) / ((p : ℝ) - 1) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
  rw [ArithmeticFunction.sigma_apply_prime_pow hp]
  simp only [mul_one, Nat.cast_sum, Nat.cast_pow]
  rw [eq_div_iff hp1_ne]
  exact geom_sum_mul (p : ℝ) (a + 1)

/-- Local discrete extension coefficient `δ_{p,a} = (p - 1) / (p^{a+1} - 1)`. -/
noncomputable def delta (p a : ℕ) : ℝ := ((p : ℝ) - 1) / ((p : ℝ) ^ (a + 1) - 1)

/-- **Unconditional prime-step divisor-sum law:**
    for prime `p`, `N ≥ 1`, and `a = N.factorization p`,
    `σ(p * N) = (p + δ_{p,a}) · σ(N)`. -/
theorem sigma_mul_prime {p N : ℕ} (hp : Nat.Prime p) (hN : 1 ≤ N) :
    (ArithmeticFunction.sigma 1 (p * N) : ℝ) =
      ((p : ℝ) + delta p (N.factorization p)) * (ArithmeticFunction.sigma 1 N : ℝ) := by
  set a := N.factorization p
  set u := N / p ^ a
  have hNne : N ≠ 0 := by omega
  have hfac : p ^ a * u = N := Nat.ordProj_mul_ordCompl_eq_self N p
  have hcop : Nat.Coprime p u := Nat.coprime_ordCompl hp hNne
  have hcop_a : Nat.Coprime (p ^ a) u := hcop.pow_left a
  have hcop_a1 : Nat.Coprime (p ^ (a + 1)) u := hcop.pow_left (a + 1)
  have hpN : p * N = p ^ (a + 1) * u := by
    rw [← hfac, pow_succ', mul_assoc]
  have hsigN : ArithmeticFunction.sigma 1 N =
      ArithmeticFunction.sigma 1 (p ^ a) * ArithmeticFunction.sigma 1 u := by
    rw [← hfac]
    exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop_a
  have hsigpN : ArithmeticFunction.sigma 1 (p * N) =
      ArithmeticFunction.sigma 1 (p ^ (a + 1)) * ArithmeticFunction.sigma 1 u := by
    rw [hpN]
    exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop_a1
  rw [hsigpN, hsigN, Nat.cast_mul, Nat.cast_mul,
      sigma_prime_pow_real hp (a + 1), sigma_prime_pow_real hp a]
  unfold delta
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
  have hpow_gt : (1 : ℝ) < (p : ℝ) ^ (a + 1) := one_lt_pow₀ (by linarith) (Nat.succ_ne_zero a)
  have hpow_ne : (p : ℝ) ^ (a + 1) - 1 ≠ 0 := by linarith
  field_simp [hp1_ne, hpow_ne]
  ring

/-- Smooth extension gain `G_p(N) = e^γ · p · N · log(1 + log p / log N)`. -/
noncomputable def G (p N : ℕ) : ℝ :=
  Real.exp Real.eulerMascheroniConstant * (p : ℝ) * (N : ℝ) *
    Real.log (1 + Real.log (p : ℝ) / Real.log (N : ℝ))

/-- Discrete divisor-sum extension cost `S_{p,a}(N) = δ_{p,a} · σ(N)`. -/
noncomputable def S (p a N : ℕ) : ℝ := delta p a * (ArithmeticFunction.sigma 1 N : ℝ)

/-- **Theorem 5.2 (Zenodo 23240511, Eq. 20) — Unconditional:**
    `D(p * N) = p * D(N) + G_p(N) - S_{p,a}(N)` for every prime `p` and `N ≥ 2`
    (with `a = N.factorization p`, zero `hsigma` hypothesis). -/
theorem D_mul_prime {p N : ℕ} (hp : Nat.Prime p) (hN : 2 ≤ N) :
    D (p * N) = (p : ℝ) * D N + G p N - S p (N.factorization p) N := by
  have hC := C_mul_sub_mul_C (m := p) (n := N) hp.one_lt.le hN
  have hsigma := sigma_mul_prime hp (by omega : 1 ≤ N)
  unfold D G S
  linarith

/-- Signed correction ratio `ε_{p,a}(N) = (G_p(N) - S_{p,a}(N)) / (p · D(N))`. -/
noncomputable def epsRatio (p a N : ℕ) : ℝ := (G p N - S p a N) / ((p : ℝ) * D N)

/-- Sign-free correction ratio `η_{p,a}(N) = |G_p(N) - S_{p,a}(N)| / (p · D(N))`. -/
noncomputable def etaRatio (p a N : ℕ) : ℝ := |G p N - S p a N| / ((p : ℝ) * D N)

/-- **Proposition 5.3 (Zenodo 23240511, Eq. 27) — Unconditional:**
    if `D(N) > 0` and `η_{p,a}(N) < 1 - 1/p`, then `D(p * N) > D(N)`. -/
theorem D_mul_prime_gt_of_eta_lt {p N : ℕ} (hp : Nat.Prime p) (hN : 2 ≤ N)
    (hD : 0 < D N)
    (heta : etaRatio p (N.factorization p) N < 1 - ((p : ℝ))⁻¹) :
    D N < D (p * N) := by
  rw [D_mul_prime hp hN]
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hpD_pos : 0 < (p : ℝ) * D N := mul_pos hp_pos hD
  unfold etaRatio at heta
  rw [div_lt_iff₀ hpD_pos] at heta
  have hneg : -|G p N - S p (N.factorization p) N| ≤ G p N - S p (N.factorization p) N :=
    neg_abs_le _
  have hmul : (1 - (p : ℝ)⁻¹) * ((p : ℝ) * D N) = ((p : ℝ) - 1) * D N := by
    field_simp [hp_pos.ne']
  rw [hmul] at heta
  linarith

/-- Uniform `p ≥ 2` specialization (v1.2, Theorem 5.2(3)):
    since `1 - 1/p ≥ 1/2` for every prime `p`, `η_{p,a}(N) < 1/2` forces `D(p * N) > D(N)`. -/
theorem D_mul_prime_gt_of_eta_lt_half {p N : ℕ} (hp : Nat.Prime p) (hN : 2 ≤ N)
    (hD : 0 < D N)
    (heta : etaRatio p (N.factorization p) N < (1 : ℝ) / 2) :
    D N < D (p * N) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hinv : ((p : ℝ))⁻¹ ≤ (1 : ℝ) / 2 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) hp2
  have hbar : etaRatio p (N.factorization p) N < 1 - ((p : ℝ))⁻¹ := by linarith
  exact D_mul_prime_gt_of_eta_lt hp hN hD hbar

/-- **Theorem 5.2(3) (Task A step — Unconditional Exact):**
    along any prime-power LCM transition `L_t = p · L_{t-1}` with `D(L_{t-1}) > 0`
    and `η_{p, k-1}(L_{t-1}) < 1/2`, strict absolute-deficit growth `D(L_t) > D(L_{t-1})` holds. -/
theorem taskA_step_of_eta_lt_half {p t : ℕ} (hp : Nat.Prime p)
    (hL : 2 ≤ LCMTotient.L (t - 1))
    (hstep : LCMTotient.L t = p * LCMTotient.L (t - 1))
    (hD : 0 < D (LCMTotient.L (t - 1)))
    (heta : etaRatio p ((LCMTotient.L (t - 1)).factorization p) (LCMTotient.L (t - 1)) < (1 : ℝ) / 2) :
    D (LCMTotient.L (t - 1)) < D (LCMTotient.L t) := by
  rw [hstep]
  exact D_mul_prime_gt_of_eta_lt_half hp hL hD heta

/-- Backward prime-power increment `I_q(n) = D(n) - D(n / q)`. -/
noncomputable def I_q (q n : ℕ) : ℝ := D n - D (n / q)

/-- **Theorem 7.3 core polynomial inequality (Zenodo 23240511, §7.1):**
    for `0 < z ≤ 1/2` and `q ≥ 2`, `(1 - z) * (1 + z)^q > 1`. -/
lemma one_sub_mul_one_add_pow_gt_one {z : ℝ} {q : ℕ}
    (hz0 : 0 < z) (hz1 : z ≤ 1 / 2) (hq : 2 ≤ q) :
    1 < (1 - z) * (1 + z) ^ q := by
  have hpow : (1 + z) ^ 2 ≤ (1 + z) ^ q :=
    pow_le_pow_right₀ (by linarith) hq
  have hquad : 1 < (1 - z) * (1 + z) ^ 2 := by
    have : (1 - z) * (1 + z) ^ 2 - 1 = z * (1 - z - z ^ 2) := by ring
    have hpos : 0 < 1 - z - z ^ 2 := by nlinarith
    nlinarith
  have h1mz : 0 < 1 - z := by linarith
  nlinarith

/-- **Lemma 7.1 core polynomial inequality (Zenodo 23240511, §7):**
    for `x ≥ log 3` and `c = log 2`, `x * (x + 2c)^2 > (x + c)^3`. -/
lemma dyadic_surplus_poly {x c : ℝ} (hc : 0 < c) (hx : c < x) :
    (x + c) ^ 3 < x * (x + 2 * c) ^ 2 := by
  have : x * (x + 2 * c) ^ 2 - (x + c) ^ 3 = c * (x ^ 2 + c * x - c ^ 2) := by ring
  have hpos : 0 < x ^ 2 + c * x - c ^ 2 := by nlinarith
  nlinarith

/-!
================================================================================
SECTION 4: Exact Euler-Product Factorization & Support-Preserving L_P -> CA Transfer
================================================================================
-/

/-- **Unconditional Euler-product identity for `σ(n)/n`:**
    for every `n ≥ 1`, `σ(n) / n = U(n) * F(n)` where `F(n) = ∏_{p^a ∥ n} (1 - p^{-(a+1)})`. -/
theorem sigma_div_eq_U_mul_F {n : ℕ} (hn : 1 ≤ n) :
    (ArithmeticFunction.sigma 1 n : ℝ) / (n : ℝ) = U n * F n := by
  have hnne : n ≠ 0 := by omega
  have hsupp_prime : ∀ p ∈ n.factorization.support, Nat.Prime p := by
    intro p hp
    rw [Nat.support_factorization] at hp
    exact Nat.prime_of_mem_primeFactors hp
  have hprod_ne : n.factorization.prod (· ^ ·) ≠ 0 := by
    rw [Finsupp.prod]
    refine Finset.prod_ne_zero_iff.mpr ?_
    intro p hp
    exact pow_ne_zero _ (hsupp_prime p hp).ne_zero
  have hprod_n : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    have hfac := Nat.factorization_prod_pow_eq_self hsupp_prime
    have heq : n.factorization.prod (· ^ ·) = n := Nat.factorization_inj hprod_ne hnne hfac
    simpa [Finsupp.prod, Nat.support_factorization] using heq
  have hcop : Set.Pairwise (n.primeFactors : Set ℕ)
      (Function.onFun Nat.Coprime (fun p => p ^ n.factorization p)) := by
    intro p hp q hq hpq
    have hp' : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hq' : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
    exact ((Nat.coprime_primes hp' hq').mpr hpq).pow _ _
  have hsig_prod :
      ArithmeticFunction.sigma 1 n =
        ∏ p ∈ n.primeFactors, ArithmeticFunction.sigma 1 (p ^ n.factorization p) := by
    conv_lhs => rw [← hprod_n]
    exact ArithmeticFunction.isMultiplicative_sigma.map_prod
      (fun p => p ^ n.factorization p) n.primeFactors hcop
  have hcast_n : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p := by
    conv_lhs => rw [← hprod_n]
    push_cast
    rfl
  rw [hsig_prod, hcast_n, Nat.cast_prod, ← Finset.prod_div_distrib]
  unfold U F
  rw [LCMTotient.nat_div_totient_eq_prod (by omega : 0 < n), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl ?_
  intro p hp
  have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  rw [sigma_prime_pow_real hp_prime (n.factorization p)]
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
  have hp_ne : (p : ℝ) ≠ 0 := by linarith
  have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
  have hpow_ne : (p : ℝ) ^ n.factorization p ≠ 0 := pow_ne_zero _ hp_ne
  have hpow1_ne : (p : ℝ) ^ (n.factorization p + 1) ≠ 0 := pow_ne_zero _ hp_ne
  field_simp [hp_ne, hp1_ne, hpow_ne, hpow1_ne]
  rw [pow_succ]
  ring

/-- Any two positive integers with the same prime support (such as `L_P` and any
    colossally abundant number `N_ε` with largest prime `P`) satisfy `U(N) = U(M)`. -/
theorem U_eq_of_same_primeFactors {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hsupp : N.primeFactors = M.primeFactors) :
    U N = U M := by
  unfold U
  rw [LCMTotient.nat_div_totient_eq_prod (by omega : 0 < N),
      LCMTotient.nat_div_totient_eq_prod (by omega : 0 < M), hsupp]

/-- Exact normalized Robin deficit using the genuine Euler product `F(n)`:
    `D(n)/n = e^γ log log n - U(n) F(n)`. -/
theorem D_div_eq_sub_U_mul_F {n : ℕ} (hn : 1 ≤ n) :
    D n / (n : ℝ) =
      Real.exp Real.eulerMascheroniConstant * Real.log (Real.log (n : ℝ)) - U n * F n := by
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  unfold D C
  rw [sub_div, sigma_div_eq_U_mul_F hn, mul_right_comm, mul_div_cancel_right₀ _ hn_ne]

/-- **Exact unconditional support-preserving transfer identity (Tasks D & E):**
    whenever `N.primeFactors = M.primeFactors`,
    `D(N)/N - D(M)/M = e^γ log(log N / log M) - U(M)(F(N) - F(M))`. -/
theorem D_div_sub_D_div_of_same_primeFactors {M N : ℕ} (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hsupp : N.primeFactors = M.primeFactors) :
    D N / (N : ℝ) - D M / (M : ℝ) =
      Real.exp Real.eulerMascheroniConstant *
          Real.log (Real.log (N : ℝ) / Real.log (M : ℝ)) -
        U M * (F N - F M) := by
  have hlogM : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hU : U N = U M := U_eq_of_same_primeFactors (by omega) (by omega) hsupp
  rw [D_div_eq_sub_U_mul_F (by omega), D_div_eq_sub_U_mul_F (by omega), hU,
      Real.log_div hlogN.ne' hlogM.ne']
  ring

/-- **Unconditional positivity transfer along any support-preserving RAISE extension
    (including `L_P -> colossally abundant N_ε`).** -/
theorem D_pos_of_same_primeFactors_and_budget {M N : ℕ} (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hsupp : N.primeFactors = M.primeFactors)
    (hbudget : U M * (F N - F M) <
      D M / (M : ℝ) +
        Real.exp Real.eulerMascheroniConstant *
          Real.log (Real.log (N : ℝ) / Real.log (M : ℝ))) :
    0 < D N := by
  have hsub := D_div_sub_D_div_of_same_primeFactors hM hN hsupp
  have hdiv_pos : 0 < D N / (N : ℝ) := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  exact (div_pos_iff_of_pos_right hN_pos).mp hdiv_pos

/-- **Theorem 5.3 (v1.2, Tasks D & E — Normalized CA Transfer):**
    Given normalized `e^γ / √P` bounds at `M = L_P` and `N = N_ε` matching Proposition 4.3
    (`c_F ≈ 2 - √2`, `c_log ≈ √2 - 1`) and Theorem 5.2(1) (`c_L ≈ 1 - β`), any net positive
    margin `c_F < c_L + c_log` forces `D(N_ε) > 0` unconditionally via Proposition 4.2. -/
theorem ca_pos_of_normalized_margins {M N : ℕ} {P c_L c_log c_F : ℝ}
    (hM : 2 ≤ M) (hN : 2 ≤ N) (hP : 0 < P)
    (hsupp : N.primeFactors = M.primeFactors)
    (hL_margin : c_L * (Real.exp Real.eulerMascheroniConstant / Real.sqrt P) ≤ D M / (M : ℝ))
    (hlog_margin : c_log * (Real.exp Real.eulerMascheroniConstant / Real.sqrt P) ≤
      Real.exp Real.eulerMascheroniConstant * Real.log (Real.log (N : ℝ) / Real.log (M : ℝ)))
    (hF_bound : U M * (F N - F M) ≤
      c_F * (Real.exp Real.eulerMascheroniConstant / Real.sqrt P))
    (hnet : c_F < c_L + c_log) :
    0 < D N := by
  have hscale_pos : 0 < Real.exp Real.eulerMascheroniConstant / Real.sqrt P :=
    div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr hP)
  have hbudget :
      U M * (F N - F M) <
        D M / (M : ℝ) +
          Real.exp Real.eulerMascheroniConstant *
            Real.log (Real.log (N : ℝ) / Real.log (M : ℝ)) := by
    have h1 : c_F * (Real.exp Real.eulerMascheroniConstant / Real.sqrt P) <
        (c_L + c_log) * (Real.exp Real.eulerMascheroniConstant / Real.sqrt P) :=
      mul_lt_mul_of_pos_right hnet hscale_pos
    linarith
  exact D_pos_of_same_primeFactors_and_budget hM hN hsupp hbudget

/-- Positivity of the central CA transfer margin `2√2 - 2 - β > 0`
    for any `β ≤ 1/10` (recall `β = 2 + γ - log(4π) ≈ 0.0461914`). -/
theorem ca_central_margin_pos {β : ℝ} (hβ : β ≤ (1 : ℝ) / 10) :
    0 < 2 * Real.sqrt 2 - 2 - β := by
  have hsqrt : (141 / 100 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

/-- Explicit analytic-interface record for Nicolas (2012, Prop. 3.1) under RH. -/
structure NicolasRHPackage where
  rh : RiemannHypothesis
  beta : ℝ
  hbeta_lt_one : beta < 1
  ratio_lower_eventually :
    ∀ᶠ x : ℕ in Filter.atTop,
      (1 - beta) / 2 ≤ D (LCMTotient.L x) / A (LCMTotient.L x)

/-- Interface corollary for Task C on `L_x` from `NicolasRHPackage`. -/
theorem taskC_on_L_of_RH (pkg : NicolasRHPackage)
    (hA_pos : ∀ᶠ x : ℕ in Filter.atTop, 0 < A (LCMTotient.L x)) :
    ∃ ε > 0, ∀ᶠ x : ℕ in Filter.atTop,
      ε * A (LCMTotient.L x) ≤ D (LCMTotient.L x) := by
  refine ⟨(1 - pkg.beta) / 2, by linarith [pkg.hbeta_lt_one], ?_⟩
  filter_upwards [pkg.ratio_lower_eventually, hA_pos] with x hrat hA
  exact (le_div_iff₀ hA).mp hrat

end Robin

/-!
================================================================================
SECTION 5: Two-Layer Integration Interface for `lsernau/grh-lean` (v1.2, §6)
================================================================================
-/
namespace Bridge

/-- Layer-1 analytic bridge: constructing `Robin.NicolasRHPackage` from Mathlib's
    `RiemannHypothesis` (Nicolas 2012, Prop. 3.1). -/
structure RHToNicolasBridge where
  build : RiemannHypothesis → Robin.NicolasRHPackage

/-- Layer-1 theorem: `RiemannHypothesis` implies Task C along `L_x` directly through
    `RHToNicolasBridge`. -/
theorem taskC_of_RH (br : RHToNicolasBridge) (hRH : RiemannHypothesis)
    (hA_pos : ∀ᶠ x : ℕ in Filter.atTop, 0 < Robin.A (LCMTotient.L x)) :
    ∃ ε > 0, ∀ᶠ x : ℕ in Filter.atTop,
      ε * Robin.A (LCMTotient.L x) ≤ Robin.D (LCMTotient.L x) :=
  Robin.taskC_on_L_of_RH (br.build hRH) hA_pos

/-
  Layer-2 unconditional instantiation (once toolchain is aligned with `lsernau/grh-lean`
  or `leanprover-community/riemann-hypothesis`, currently Lean v4.35.0 / Mathlib 56a00585):

      import Main  -- exports `Main.riemannHypothesis : RiemannHypothesis`

      theorem taskC_unconditional (br : RHToNicolasBridge)
          (hA_pos : ∀ᶠ x : ℕ in Filter.atTop, 0 < Robin.A (LCMTotient.L x)) :
          ∃ ε > 0, ∀ᶠ x : ℕ in Filter.atTop,
            ε * Robin.A (LCMTotient.L x) ≤ Robin.D (LCMTotient.L x) :=
        taskC_of_RH br Main.riemannHypothesis hA_pos
-/

end Bridge

end NptRobin

-- Axiom audit checks (runs automatically with `lake env lean NptRobin.lean`):
#print axioms NptRobin.NPT.impulse_eq_ite_dvd
#print axioms NptRobin.NPT.sigma_eq_rowCompSum_diff
#print axioms NptRobin.NPT.sum_sigma_eq_rowCompSum
#print axioms NptRobin.NPT.prime_iff_rowCompSum_diff_eq_two
#print axioms NptRobin.NPT.G1_eq_gamma_sub_BLambda
#print axioms NptRobin.LCMTotient.totient_L_eq_prod
#print axioms NptRobin.LCMTotient.log_L_eq_log_totient_add_sum
#print axioms NptRobin.Robin.D_eq_A_add_B
#print axioms NptRobin.Robin.sigma_mul_prime
#print axioms NptRobin.Robin.D_mul_prime
#print axioms NptRobin.Robin.D_mul_prime_gt_of_eta_lt
#print axioms NptRobin.Robin.D_mul_prime_gt_of_eta_lt_half
#print axioms NptRobin.Robin.taskA_step_of_eta_lt_half
#print axioms NptRobin.Robin.sigma_div_eq_U_mul_F
#print axioms NptRobin.Robin.U_eq_of_same_primeFactors
#print axioms NptRobin.Robin.D_div_sub_D_div_of_same_primeFactors
#print axioms NptRobin.Robin.D_pos_of_same_primeFactors_and_budget
#print axioms NptRobin.Robin.ca_pos_of_normalized_margins
#print axioms NptRobin.Robin.ca_central_margin_pos
#print axioms NptRobin.Robin.taskC_on_L_of_RH
#print axioms NptRobin.Bridge.taskC_of_RH
