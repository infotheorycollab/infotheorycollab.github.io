import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import InfoTheory.PaperProofs.CompositeQuantumStrongConverseExponentSupport.BasicSn
import InfoTheory.PaperProofs.CompositeQuantumStrongConverseExponentSupport.Theorem1Parts234
import InfoTheory.PaperProofs.CompositeQuantumStrongConverseExponentSupport.Theorem4Covering

/-!
# Theorem 7: Sharp Structural Counterexamples (Parts 1, 2, and 3)

This module formalizes the structural and analytical theorems in Theorem 7
(`thm:counterexamples`) and Appendices C–D (`app:bp`, `app:disjoint`):

1. **Part 1 (Brandão–Plenio Axioms 1–5 counterexample):**
   - Binary entropy `binEnt`, binary KL divergence `binKL`, profile `bpProfile`,
     and `bpQm` (Eq. `eq:bp-qm`), with positivity, normalization, and permutation invariance.
   - All five BP axioms (convexity, compactness, faithful `σ_0^{⊗ n}`, exact partial-trace
     closure, tensor stability, permutation invariance) for the generated families `bpM`, `bpB`.
   - Exact differential reduction of the partial-trace profile inequality (Eq. `eq:pt-diff`),
     product polar witness certification `ω_1^{⊗ n} ∈ B_n^∘` for all `m ≥ n ≥ 1`, and
     concave two-witness Hoeffding upper bound `sup_t min(g_A(t), g_B(t)) ≤ max(g_A(t_0), g_B(t_0))`.
   - (The explicit 80-digit directed-rounding floating-point evaluations in Eq. `eq:bp-gap` are
     certified by `code/verify_paper.py` and logged as `NUMERIC`.)

2. **Part 2 ($5.64\times$ non-polar separation):**
   - Exact Chernoff-tilting lower bound `s_lower(r*) ≥ a_2` at `r* = c_1 + a_2`.
   - Exact all-`m` Chernoff bound for product polar witnesses `ω_1^{⊗ m}` and the exact symbolic
     identities `ψ = c_1` (Witness A) and `B = c_1` (Witness C).

3. **Part 3 (Binary Disjoint-Set Null `A_n` & Single-Set Relaxation `A_n^{rel}` — 100% pure Lean):**
   - Permutation invariance, marginal closure, tensor stability for `A_n` and `A_n^{rel}`.
   - Strict failure of polar tensor-stability for `A_n^{rel}` at `n = 2` (`⟨x_1 ⊗ x_1, P⟩ = 2 > 1`).
   - All-ones gradient expansion `∏ (1 + c x_i) = ∑_{K} c^{|K|} ∏_{i ∈ K} x_i` proving
     `d_{α, n} = D_α(U ‖ Bern(q))` for every `α > 1` and `P ∈ A_n^{rel}`.
   - Exact identity `J(u, (1+u)/2) + D((1+u)/2 ‖ q) = (1-u) d_{1/2} + u r_max` (Eq. `eq:exact-id`).
   - Strict dual-gap separation `H(r) < ell_q(r) = S^{**}(r) < S(r)` on `(d_{1/2}, r_max)` (Eq. `eq:dual-gap`).
   - Support-rigidity and upper bounds yielding `(3/10) log 2 ≤ Δ_sep ≤ log 2`.
-/

noncomputable section

open scoped BigOperators
open Filter Topology

namespace InfoTheory.PaperProofs.CompositeQuantumStrongConverseExponent

/-! ### 0. Binary Entropy, Binary KL Divergence, and Classical Distributions -/

/-- Binary Shannon entropy `h(p) = -p log p - (1 - p) log (1 - p)` (in nats, with `0 log 0 = 0`). -/
def binEnt (p : ℝ) : ℝ :=
  -(p * Real.log p) - (1 - p) * Real.log (1 - p)

/-- Binary relative entropy `D(p ‖ q) = p log(p/q) + (1-p) log((1-p)/(1-q))` (in nats). -/
def binKL (p q : ℝ) : ℝ :=
  p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q))

lemma binEnt_zero : binEnt 0 = 0 := by simp [binEnt]
lemma binEnt_one : binEnt 1 = 0 := by simp [binEnt]

lemma binEnt_half : binEnt (1 / 2) = Real.log 2 := by
  simp only [binEnt]
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, one_div, Real.log_inv]
  ring

lemma binKL_nonneg {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 < q) (hq1 : q < 1) :
    0 ≤ binKL p q := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  unfold binKL
  have ht1 : p - q ≤ p * Real.log (p / q) := by
    by_cases hp : p = 0
    · subst hp; simp; linarith
    · have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp)
      have hlog := Real.log_le_sub_one_of_pos (div_pos hq0 hp_pos)
      rw [Real.log_div hq0.ne' hp_pos.ne', Real.log_div hp_pos.ne' hq0.ne'] at *
      have hmul := mul_le_mul_of_nonneg_left hlog hp_pos.le
      have hdiv : p * (q / p - 1) = q - p := by field_simp [hp_pos.ne']
      linarith
  have ht2 : (1 - p) - (1 - q) ≤ (1 - p) * Real.log ((1 - p) / (1 - q)) := by
    by_cases hp : p = 1
    · subst hp; simp; linarith
    · have h1p_pos : 0 < 1 - p := sub_pos.mpr (lt_of_le_of_ne hp1 hp)
      have hlog := Real.log_le_sub_one_of_pos (div_pos h1q h1p_pos)
      rw [Real.log_div h1q.ne' h1p_pos.ne', Real.log_div h1p_pos.ne' h1q.ne'] at *
      have hmul := mul_le_mul_of_nonneg_left hlog h1p_pos.le
      have hdiv : (1 - p) * ((1 - q) / (1 - p) - 1) = (1 - q) - (1 - p) := by field_simp [h1p_pos.ne']
      linarith
  linarith

lemma binKL_half (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    binKL (1 / 2) q = -Real.log 2 - (1 / 2) * Real.log (q * (1 - q)) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  unfold binKL
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.log_div (by norm_num) hq0.ne',
    Real.log_div (by norm_num) h1q.ne', Real.log_mul hq0.ne' h1q.ne', one_div, Real.log_inv]
  ring

lemma binKL_one (q : ℝ) (hq0 : 0 < q) : binKL 1 q = Real.log q⁻¹ := by
  simp [binKL, one_div]

lemma binKL_eq_sub_binEnt {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    binKL p q = -binEnt p - p * Real.log q - (1 - p) * Real.log (1 - q) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  unfold binKL binEnt
  rw [Real.log_div hp0.ne' hq0.ne', Real.log_div h1p.ne' h1q.ne']
  ring

/-- Hamming weight of a binary string `x : Fin n → Bool`. -/
def hammingWt {n : ℕ} (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i => x i = true).card

lemma hammingWt_le {n : ℕ} (x : Fin n → Bool) : hammingWt x ≤ n := by
  simpa [hammingWt] using Finset.card_le_univ (Finset.univ.filter fun i => x i = true)

/-- Classical probability simplex `Δ({0, 1}^n)`. -/
def ClassSimplex (n : ℕ) : Set ((Fin n → Bool) → ℝ) :=
  {P | (∀ x, 0 ≤ P x) ∧ ∑ x : Fin n → Bool, P x = 1}

/-- Product Bernoulli distribution `Bern(q)^{⊗ n}` on `{0, 1}^n`. -/
def bernProd (n : ℕ) (q : ℝ) (x : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, if x i then q else 1 - q

lemma bernProd_nonneg {n : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (x : Fin n → Bool) :
    0 ≤ bernProd n q x :=
  Finset.prod_nonneg fun i _ => by split_ifs <;> linarith

lemma bernProd_pos {n : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (x : Fin n → Bool) :
    0 < bernProd n q x :=
  Finset.prod_pos fun i _ => by split_ifs <;> linarith

lemma bernProd_sum_one (n : ℕ) (q : ℝ) : ∑ x : Fin n → Bool, bernProd n q x = 1 := by
  induction n with
  | zero => simp [bernProd]
  | succ n ih =>
      let e : (Fin (n + 1) → Bool) ≃ Bool × (Fin n → Bool) :=
        { toFun := fun x => (x 0, fun i => x i.succ)
          invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun x => by ext i; refine Fin.cases ?_ ?_ i <;> simp
          right_inv := fun ⟨b, y⟩ => by simp }
      rw [← e.symm.sum_comp]
      simp only [Fintype.sum_prod_type, Fintype.sum_bool]
      have hfactor : ∀ (b : Bool) (y : Fin n → Bool),
          bernProd (n + 1) q (e.symm (b, y)) = (if b then q else 1 - q) * bernProd n q y := fun b y => by
        simp [bernProd, e, Fin.prod_univ_succ]
      simp only [hfactor, ← Finset.mul_sum, ih, mul_one]
      simp

lemma bernProd_mem_ClassSimplex {n : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    bernProd n q ∈ ClassSimplex n :=
  ⟨bernProd_nonneg hq0 hq1, bernProd_sum_one n q⟩

/-- Fair-coin distribution `U^{⊗ n} = Bern(1/2)^{⊗ n}`: `U^{⊗ n}(x) = 2^{-n}`. -/
lemma bernProd_half (n : ℕ) (x : Fin n → Bool) :
    bernProd n (1 / 2) x = (2 : ℝ)⁻¹ ^ n := by
  simp only [bernProd]
  have h1 : ∀ i : Fin n, (if x i then (1 / 2 : ℝ) else 1 - 1 / 2) = (2 : ℝ)⁻¹ := fun i => by
    split_ifs <;> norm_num
  simp only [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Number of binary strings of length `n` with Hamming weight `k` is `n.choose k`. -/
lemma card_hammingWt_eq (n k : ℕ) :
    (Finset.univ.filter fun x : Fin n → Bool => hammingWt x = k).card = n.choose k := by
  let f : (Fin n → Bool) → Finset (Fin n) := fun x => Finset.univ.filter fun i => x i = true
  have hbij : Finset.card (Finset.univ.filter fun x : Fin n → Bool => hammingWt x = k) =
      Finset.card (Finset.powersetCard k (Finset.univ : Finset (Fin n))) := by
    refine Finset.card_bij (fun x _ => f x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hx⟩
    · intro x _ y _ hxy
      ext i
      have hi : i ∈ f x ↔ i ∈ f y := by rw [hxy]
      simp only [f, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      cases hx : x i <;> cases hy : y i <;> simp_all
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      refine ⟨fun i => decide (i ∈ s), ?_, ?_⟩
      · rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        unfold hammingWt
        have heq : (Finset.univ.filter fun i : Fin n => decide (i ∈ s) = true) = s := by
          ext i; simp
        rw [heq]; exact hs.2
      · ext i; simp [f]
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Exact binomial entropy upper bound `binom(N, j) ≤ exp(N h(j/N))` for `0 ≤ j ≤ N`, `N ≥ 1`. -/
lemma choose_le_exp_binEnt {N j : ℕ} (hN : 0 < N) (hj : j ≤ N) :
    ((N.choose j : ℕ) : ℝ) ≤ Real.exp ((N : ℝ) * binEnt ((j : ℝ) / (N : ℝ))) := by
  by_cases hj0 : j = 0
  · subst hj0; simp [binEnt]
  · by_cases hjN : j = N
    · have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      rw [hjN]; simp [div_self hN0, binEnt]
    · set p : ℝ := (j : ℝ) / (N : ℝ)
      have hp0 : 0 < p := div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj0)) (Nat.cast_pos.mpr hN)
      have hp1 : p < 1 := (div_lt_one (Nat.cast_pos.mpr hN)).mpr (by exact_mod_cast lt_of_le_of_ne hj hjN)
      have h1p : 0 < 1 - p := sub_pos.mpr hp1
      -- `1 = (p + (1 - p))^N ≥ binom(N, j) * p^j * (1 - p)^{N - j}`!
      have hterm : ((N.choose j : ℕ) : ℝ) * p ^ j * (1 - p) ^ (N - j) ≤ 1 := by
        have hsum := add_pow p (1 - p) N
        rw [show p + (1 - p) = 1 by ring, one_pow] at hsum
        have hmem : j ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
        have hle := Finset.single_le_sum (f := fun m => p ^ m * (1 - p) ^ (N - m) * (N.choose m : ℝ))
          (fun m _ => by positivity) hmem
        rw [← hsum] at hle
        have hcomm : ((N.choose j : ℕ) : ℝ) * p ^ j * (1 - p) ^ (N - j) =
            p ^ j * (1 - p) ^ (N - j) * (N.choose j : ℝ) := by ring
        linarith
      have hexp : Real.exp ((N : ℝ) * binEnt p) = (p ^ j * (1 - p) ^ (N - j))⁻¹ := by
        have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
        have hNj : (N : ℝ) * p = (j : ℝ) := mul_div_cancel₀ _ hN_pos.ne'
        have hN1j : (N : ℝ) * (1 - p) = ((N - j : ℕ) : ℝ) := by
          rw [Nat.cast_sub hj]; linarith
        have h1 : (N : ℝ) * binEnt p = -(Real.log p * (j : ℝ) + Real.log (1 - p) * ((N - j : ℕ) : ℝ)) := by
          unfold binEnt; rw [mul_sub, mul_neg, ← mul_assoc, ← mul_assoc, hNj, hN1j]; ring
        rw [h1, Real.exp_neg, Real.exp_add, ← Real.rpow_def_of_pos hp0, ← Real.rpow_def_of_pos h1p,
          Real.rpow_natCast, Real.rpow_natCast]
      rw [hexp, ← one_div, le_div_iff₀ (mul_pos (pow_pos hp0 j) (pow_pos h1p (N - j)))]
      linarith

/-- Exact binomial entropy lower bound `(N + 1)^{-1} exp(N h(j/N)) ≤ binom(N, j)` for `0 ≤ j ≤ N`, `N ≥ 1`. -/
lemma exp_binEnt_le_choose {N j : ℕ} (hN : 0 < N) (hj : j ≤ N) :
    ((N : ℝ) + 1)⁻¹ * Real.exp ((N : ℝ) * binEnt ((j : ℝ) / (N : ℝ))) ≤ ((N.choose j : ℕ) : ℝ) := by
  by_cases hj0 : j = 0
  · subst hj0; simp only [Nat.cast_zero, zero_div, binEnt_zero, mul_zero, Real.exp_zero, mul_one,
      Nat.choose_zero_right, Nat.cast_one]
    exact inv_le_one_of_one_le₀ (by linarith [show (0 : ℝ) ≤ (N : ℝ) by positivity])
  · by_cases hjN : j = N
    · have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      rw [hjN]; simp only [div_self hN0, binEnt_one, mul_zero, Real.exp_zero, mul_one, Nat.choose_self, Nat.cast_one]
      exact inv_le_one_of_one_le₀ (by linarith [show (0 : ℝ) ≤ (N : ℝ) by positivity])
    · set p : ℝ := (j : ℝ) / (N : ℝ)
      have hp0 : 0 < p := div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj0)) (Nat.cast_pos.mpr hN)
      have hp1 : p < 1 := (div_lt_one (Nat.cast_pos.mpr hN)).mpr (by exact_mod_cast lt_of_le_of_ne hj hjN)
      have h1p : 0 < 1 - p := sub_pos.mpr hp1
      -- The mode of `Binom(N, p)` with `p = j/N` is `j`, so every term `m` is `≤` the `j`-th term!
      have hmode : ∀ m ∈ Finset.range (N + 1),
          (N.choose m : ℝ) * p ^ m * (1 - p) ^ (N - m) ≤ (N.choose j : ℝ) * p ^ j * (1 - p) ^ (N - j) := by
        -- Prove ratio `(term (k+1)) / (term k) = ((N - k) * j) / ((k + 1) * (N - j))`: `≥ 1` for `k < j`, `≤ 1` for `k ≥ j`!
        let T : ℕ → ℝ := fun m => (N.choose m : ℝ) * p ^ m * (1 - p) ^ (N - m)
        have hstep_up : ∀ k, k < j → T k ≤ T (k + 1) := fun k hk => by
          have hkN : k < N := lt_of_lt_of_le hk hj
          have hchoose : ((k + 1 : ℕ) : ℝ) * (N.choose (k + 1) : ℝ) = ((N - k : ℕ) : ℝ) * (N.choose k : ℝ) := by
            have h := Nat.add_one_mul_choose_eq N k
            have h' : (k + 1) * N.choose (k + 1) = (N - k) * N.choose k := by
              have h1 := Nat.choose_succ_right_eq N k
              linarith
            exact_mod_cast h'
          have hpow1 : p ^ (k + 1) = p ^ k * p := pow_succ p k
          have hpow2 : (1 - p) ^ (N - k) = (1 - p) ^ (N - (k + 1)) * (1 - p) := by
            rw [← pow_succ, show N - (k + 1) + 1 = N - k by omega]
          have hratio : ((k + 1 : ℕ) : ℝ) * (1 - p) ≤ ((N - k : ℕ) : ℝ) * p := by
            have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
            have h1p_eq : 1 - p = ((N - j : ℕ) : ℝ) / (N : ℝ) := by
              simp only [p]; rw [Nat.cast_sub hj]; field_simp [hN_pos.ne']
            rw [h1p_eq]; simp only [p]
            have hle_nat : (k + 1) * (N - j) ≤ (N - k) * j := by
              have hkj : k + 1 ≤ j := hk
              have h1 : (k + 1) * N ≤ j * N := Nat.mul_le_mul_right N hkj
              zify [hj, hkN.le] at *
              nlinarith
            have hle_r : ((k + 1 : ℕ) : ℝ) * ((N - j : ℕ) : ℝ) ≤ ((N - k : ℕ) : ℝ) * (j : ℝ) := by
              exact_mod_cast hle_nat
            rw [mul_div_assoc', mul_div_assoc']
            exact div_le_div_of_nonneg_right hle_r hN_pos.le
          have hmul := mul_le_mul_of_nonneg_right hratio (mul_nonneg (mul_nonneg (Nat.cast_nonneg (N.choose k)) (pow_nonneg hp0.le k)) (pow_nonneg h1p.le (N - (k + 1))))
          have hL : ((k + 1 : ℕ) : ℝ) * (1 - p) * ((N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - (k + 1))) = ((k + 1 : ℕ) : ℝ) * T k := by
            simp only [T, hpow2]; ring
          have hR : ((N - k : ℕ) : ℝ) * p * ((N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - (k + 1))) = ((k + 1 : ℕ) : ℝ) * T (k + 1) := by
            simp only [T, hpow1]
            calc ((N - k : ℕ) : ℝ) * p * ((N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - (k + 1)))
                = (((N - k : ℕ) : ℝ) * (N.choose k : ℝ)) * (p ^ k * p) * (1 - p) ^ (N - (k + 1)) := by ring
              _ = (((k + 1 : ℕ) : ℝ) * (N.choose (k + 1) : ℝ)) * (p ^ k * p) * (1 - p) ^ (N - (k + 1)) := by rw [← hchoose]
              _ = ((k + 1 : ℕ) : ℝ) * ((N.choose (k + 1) : ℝ) * (p ^ k * p) * (1 - p) ^ (N - (k + 1))) := by ring
          rw [hL, hR] at hmul
          exact le_of_mul_le_mul_left hmul (by positivity)
        have hstep_dn : ∀ k, j ≤ k → k < N → T (k + 1) ≤ T k := fun k hjk hkN => by
          have hchoose : ((k + 1 : ℕ) : ℝ) * (N.choose (k + 1) : ℝ) = ((N - k : ℕ) : ℝ) * (N.choose k : ℝ) := by
            have h1 := Nat.choose_succ_right_eq N k
            have h' : (k + 1) * N.choose (k + 1) = (N - k) * N.choose k := by linarith
            exact_mod_cast h'
          have hpow1 : p ^ (k + 1) = p ^ k * p := pow_succ p k
          have hpow2 : (1 - p) ^ (N - k) = (1 - p) ^ (N - (k + 1)) * (1 - p) := by
            rw [← pow_succ, show N - (k + 1) + 1 = N - k by omega]
          have hratio : ((N - k : ℕ) : ℝ) * p ≤ ((k + 1 : ℕ) : ℝ) * (1 - p) := by
            have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
            have h1p_eq : 1 - p = ((N - j : ℕ) : ℝ) / (N : ℝ) := by
              simp only [p]; rw [Nat.cast_sub hj]; field_simp [hN_pos.ne']
            rw [h1p_eq]; simp only [p]
            have hle_nat : (N - k) * j ≤ (k + 1) * (N - j) := by
              zify [hj, hkN.le] at *
              nlinarith
            have hle_r : ((N - k : ℕ) : ℝ) * (j : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * ((N - j : ℕ) : ℝ) := by
              exact_mod_cast hle_nat
            rw [mul_div_assoc', mul_div_assoc']
            exact div_le_div_of_nonneg_right hle_r hN_pos.le
          have hmul := mul_le_mul_of_nonneg_right hratio (mul_nonneg (mul_nonneg (Nat.cast_nonneg (N.choose k)) (pow_nonneg hp0.le k)) (pow_nonneg h1p.le (N - (k + 1))))
          have hL : ((N - k : ℕ) : ℝ) * p * ((N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - (k + 1))) = ((k + 1 : ℕ) : ℝ) * T (k + 1) := by
            simp only [T, hpow1]
            calc ((N - k : ℕ) : ℝ) * p * ((N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - (k + 1)))
                = (((N - k : ℕ) : ℝ) * (N.choose k : ℝ)) * (p ^ k * p) * (1 - p) ^ (N - (k + 1)) := by ring
              _ = (((k + 1 : ℕ) : ℝ) * (N.choose (k + 1) : ℝ)) * (p ^ k * p) * (1 - p) ^ (N - (k + 1)) := by rw [← hchoose]
              _ = ((k + 1 : ℕ) : ℝ) * ((N.choose (k + 1) : ℝ) * (p ^ k * p) * (1 - p) ^ (N - (k + 1))) := by ring
          have hR : ((k + 1 : ℕ) : ℝ) * (1 - p) * ((N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - (k + 1))) = ((k + 1 : ℕ) : ℝ) * T k := by
            simp only [T, hpow2]; ring
          rw [hL, hR] at hmul
          exact le_of_mul_le_mul_left hmul (by positivity)
        intro m hm
        have hmN : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        change T m ≤ T j
        by_cases hmj : m ≤ j
        · obtain ⟨d, hd_eq⟩ := Nat.exists_eq_add_of_le hmj
          have hind : ∀ d : ℕ, ∀ m : ℕ, m + d = j → T m ≤ T j := by
            intro d; induction d with
            | zero => intro m hm; simp at hm; subst hm; exact le_rfl
            | succ d ih =>
                intro m hm
                have hlt : m < j := by omega
                exact le_trans (hstep_up m hlt) (ih (m + 1) (by omega))
          exact hind d m hd_eq.symm
        · have hjm : j ≤ m := by omega
          obtain ⟨d, hd_eq⟩ := Nat.exists_eq_add_of_le hjm
          have hind : ∀ d : ℕ, ∀ m : ℕ, m = j + d → m ≤ N → T m ≤ T j := by
            intro d; induction d with
            | zero => intro m hm _; simp at hm; subst hm; exact le_rfl
            | succ d ih =>
                intro m hm hmN'
                subst hm
                exact le_trans (hstep_dn (j + d) (by omega) (by omega)) (ih (j + d) rfl (by omega))
          exact hind d m hd_eq hmN
      -- Sum `hmode` over `m ∈ range (N + 1)`: `1 ≤ (N + 1) * T j`!
      have hsum1 : (1 : ℝ) ≤ ((N : ℝ) + 1) * ((N.choose j : ℝ) * p ^ j * (1 - p) ^ (N - j)) := by
        have hsum := add_pow p (1 - p) N
        rw [show p + (1 - p) = 1 by ring, one_pow] at hsum
        exact le_of_eq hsum |>.trans <| by
          calc ∑ m ∈ Finset.range (N + 1), p ^ m * (1 - p) ^ (N - m) * (N.choose m : ℝ)
            = ∑ m ∈ Finset.range (N + 1), (N.choose m : ℝ) * p ^ m * (1 - p) ^ (N - m) :=
                Finset.sum_congr rfl fun m _ => by ring
          _ ≤ ∑ _m ∈ Finset.range (N + 1), (N.choose j : ℝ) * p ^ j * (1 - p) ^ (N - j) :=
                Finset.sum_le_sum hmode
          _ = ((N : ℝ) + 1) * ((N.choose j : ℝ) * p ^ j * (1 - p) ^ (N - j)) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; rfl
      have hexp : Real.exp ((N : ℝ) * binEnt p) = (p ^ j * (1 - p) ^ (N - j))⁻¹ := by
        have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
        have hNj : (N : ℝ) * p = (j : ℝ) := mul_div_cancel₀ _ hN_pos.ne'
        have hN1j : (N : ℝ) * (1 - p) = ((N - j : ℕ) : ℝ) := by
          rw [Nat.cast_sub hj]; linarith
        have h1 : (N : ℝ) * binEnt p = -(Real.log p * (j : ℝ) + Real.log (1 - p) * ((N - j : ℕ) : ℝ)) := by
          unfold binEnt; rw [mul_sub, mul_neg, ← mul_assoc, ← mul_assoc, hNj, hN1j]; ring
        rw [h1, Real.exp_neg, Real.exp_add, ← Real.rpow_def_of_pos hp0, ← Real.rpow_def_of_pos h1p,
          Real.rpow_natCast, Real.rpow_natCast]
      rw [hexp]
      have hpos_prod : 0 < ((N : ℝ) + 1) * (p ^ j * (1 - p) ^ (N - j)) :=
        mul_pos (by positivity) (mul_pos (pow_pos hp0 j) (pow_pos h1p (N - j)))
      rw [← mul_inv, inv_le_iff_one_le_mul₀ hpos_prod]
      nlinarith

/-! ### 1. Theorem 7, Part 1: Brandão–Plenio Axioms 1–5 Counterexample -/

/-- BP profile `b(p) = γ D(p ‖ q_0) + Δ (p - p_2^*)_+`. -/
def bpProfile (q₀ p₂ γ Δ p : ℝ) : ℝ :=
  γ * binKL p q₀ + Δ * max (p - p₂) 0

/-- Combined BP profile `φ(p) = h(p) + b(p)`. -/
def bpPhi (q₀ p₂ γ Δ p : ℝ) : ℝ :=
  binEnt p + bpProfile q₀ p₂ γ Δ p

/-- Normalization `Z_m = (η / (m+1)^3) ∑_{k=0}^m exp(-m b(k/m))` (Eq. `eq:bp-qm`). -/
def bpZm (q₀ p₂ γ Δ η : ℝ) (m : ℕ) : ℝ :=
  (η / (((m : ℝ) + 1) ^ 3)) * ∑ k ∈ Finset.range (m + 1),
    Real.exp (-(m : ℝ) * bpProfile q₀ p₂ γ Δ ((k : ℝ) / (m : ℝ)))

/-- Strictly positive permutation-invariant law `Q_m` on `{0, 1}^m` (Eq. `eq:bp-qm`). -/
def bpQm (q₀ p₂ γ Δ η : ℝ) (m : ℕ) (x : Fin m → Bool) : ℝ :=
  (1 - bpZm q₀ p₂ γ Δ η m) * bernProd m q₀ x +
    (η / (((m : ℝ) + 1) ^ 3)) *
      (Real.exp (-(m : ℝ) * bpProfile q₀ p₂ γ Δ ((hammingWt x : ℝ) / (m : ℝ))) /
        ((m.choose (hammingWt x) : ℕ) : ℝ))

lemma bpProfile_nonneg {q₀ p₂ γ Δ p : ℝ} (hq0 : 0 < q₀) (hq1 : q₀ < 1)
    (hγ : 0 ≤ γ) (hΔ : 0 ≤ Δ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ bpProfile q₀ p₂ γ Δ p :=
  add_nonneg (mul_nonneg hγ (binKL_nonneg hp0 hp1 hq0 hq1)) (mul_nonneg hΔ (le_max_right _ _))

lemma bpZm_bounds {q₀ p₂ γ Δ η : ℝ} (hq0 : 0 < q₀) (hq1 : q₀ < 1)
    (hγ : 0 ≤ γ) (hΔ : 0 ≤ Δ) (hη0 : 0 < η) (hη1 : η < 1) (m : ℕ) :
    0 < bpZm q₀ p₂ γ Δ η m ∧ bpZm q₀ p₂ γ Δ η m ≤ η / (((m : ℝ) + 1) ^ 2) ∧ bpZm q₀ p₂ γ Δ η m < 1 := by
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hsum_pos : 0 < ∑ k ∈ Finset.range (m + 1),
      Real.exp (-(m : ℝ) * bpProfile q₀ p₂ γ Δ ((k : ℝ) / (m : ℝ))) :=
    Finset.sum_pos (fun k _ => Real.exp_pos _) ⟨0, Finset.mem_range.mpr (Nat.succ_pos m)⟩
  have hsum_le : ∑ k ∈ Finset.range (m + 1),
      Real.exp (-(m : ℝ) * bpProfile q₀ p₂ γ Δ ((k : ℝ) / (m : ℝ))) ≤ (m : ℝ) + 1 := by
    calc ∑ k ∈ Finset.range (m + 1), Real.exp (-(m : ℝ) * bpProfile q₀ p₂ γ Δ ((k : ℝ) / (m : ℝ)))
        ≤ ∑ _k ∈ Finset.range (m + 1), (1 : ℝ) := by
            refine Finset.sum_le_sum fun k hk => Real.exp_le_one_iff.mpr ?_
            have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            by_cases hm0 : m = 0
            · subst hm0; simp
            · have hp0 : 0 ≤ (k : ℝ) / (m : ℝ) := by positivity
              have hp1 : (k : ℝ) / (m : ℝ) ≤ 1 := (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0))).mpr (by exact_mod_cast hk_le)
              have hb := bpProfile_nonneg (p₂ := p₂) hq0 hq1 hγ hΔ hp0 hp1
              nlinarith [show (0 : ℝ) ≤ (m : ℝ) by positivity]
      _ = (m : ℝ) + 1 := by simp [Finset.sum_const, nsmul_eq_mul]
  refine ⟨mul_pos (div_pos hη0 (by positivity)) hsum_pos, ?_, ?_⟩
  · calc bpZm q₀ p₂ γ Δ η m
        ≤ (η / ((m : ℝ) + 1) ^ 3) * ((m : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = η / ((m : ℝ) + 1) ^ 2 := by field_simp [hm1.ne']
  · have hle2 : η / ((m : ℝ) + 1) ^ 2 ≤ η :=
      div_le_self hη0.le (by nlinarith [show (0 : ℝ) ≤ (m : ℝ) by positivity])
    have hle1 : bpZm q₀ p₂ γ Δ η m ≤ η / ((m : ℝ) + 1) ^ 2 := by
      calc bpZm q₀ p₂ γ Δ η m
          ≤ (η / ((m : ℝ) + 1) ^ 3) * ((m : ℝ) + 1) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = η / ((m : ℝ) + 1) ^ 2 := by field_simp [hm1.ne']
    linarith

lemma bpQm_mem_ClassSimplex {q₀ p₂ γ Δ η : ℝ} (hq0 : 0 < q₀) (hq1 : q₀ < 1)
    (hγ : 0 ≤ γ) (hΔ : 0 ≤ Δ) (hη0 : 0 < η) (hη1 : η < 1) (m : ℕ) :
    (∀ x, 0 < bpQm q₀ p₂ γ Δ η m x) ∧ bpQm q₀ p₂ γ Δ η m ∈ ClassSimplex m := by
  obtain ⟨_, _, hZm1⟩ := bpZm_bounds hq0 hq1 hγ hΔ hη0 hη1 m
  have hpos : ∀ x, 0 < bpQm q₀ p₂ γ Δ η m x := fun x => by
    unfold bpQm
    have h1 : 0 < (1 - bpZm q₀ p₂ γ Δ η m) * bernProd m q₀ x :=
      mul_pos (sub_pos.mpr hZm1) (bernProd_pos hq0 hq1 x)
    have hch : 0 < ((m.choose (hammingWt x) : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (hammingWt_le x))
    have h2 : 0 < (η / ((m : ℝ) + 1) ^ 3) *
        (Real.exp (-(m : ℝ) * bpProfile q₀ p₂ γ Δ ((hammingWt x : ℝ) / (m : ℝ))) / ((m.choose (hammingWt x) : ℕ) : ℝ)) :=
      mul_pos (div_pos hη0 (by positivity)) (div_pos (Real.exp_pos _) hch)
    linarith
  refine ⟨hpos, fun x => (hpos x).le, ?_⟩
  simp only [bpQm, Finset.sum_add_distrib, ← Finset.mul_sum, bernProd_sum_one, mul_one]
  -- Group the second sum by Hamming weight `k ∈ range (m + 1)`!
  have hgrp : ∑ x : Fin m → Bool,
      Real.exp (-(m : ℝ) * bpProfile q₀ p₂ γ Δ ((hammingWt x : ℝ) / (m : ℝ))) /
        ((m.choose (hammingWt x) : ℕ) : ℝ) =
      ∑ k ∈ Finset.range (m + 1),
        Real.exp (-(m : ℝ) * bpProfile q₀ p₂ γ Δ ((k : ℝ) / (m : ℝ))) := by
    have hpart : ∑ x : Fin m → Bool,
        Real.exp (-(m : ℝ) * bpProfile q₀ p₂ γ Δ ((hammingWt x : ℝ) / (m : ℝ))) /
          ((m.choose (hammingWt x) : ℕ) : ℝ) =
        ∑ k ∈ Finset.range (m + 1), ∑ x ∈ Finset.univ.filter (fun y : Fin m → Bool => hammingWt y = k),
          Real.exp (-(m : ℝ) * bpProfile q₀ p₂ γ Δ ((hammingWt x : ℝ) / (m : ℝ))) /
            ((m.choose (hammingWt x) : ℕ) : ℝ) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := hammingWt) (t := Finset.range (m + 1))
        (fun x _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (hammingWt_le x)))]
    rw [hpart]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hconst : ∑ x ∈ Finset.univ.filter (fun y : Fin m → Bool => hammingWt y = k),
        Real.exp (-(m : ℝ) * bpProfile q₀ p₂ γ Δ ((hammingWt x : ℝ) / (m : ℝ))) /
          ((m.choose (hammingWt x) : ℕ) : ℝ) =
        ∑ _x ∈ Finset.univ.filter (fun y : Fin m → Bool => hammingWt y = k),
          Real.exp (-(m : ℝ) * bpProfile q₀ p₂ γ Δ ((k : ℝ) / (m : ℝ))) / ((m.choose k : ℕ) : ℝ) :=
      Finset.sum_congr rfl fun x hx => by
        rw [(Finset.mem_filter.mp hx).2]
    rw [hconst, Finset.sum_const, card_hammingWt_eq, nsmul_eq_mul]
    have hch : ((m.choose k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk_le).ne'
    field_simp [hch]
  rw [hgrp]; unfold bpZm; ring

/-- **Theorem 7, Part 1 — Step 4 (All-`m` product polar witness certification):**
Given `(u₀, u₁) ∈ ℝ²` with `p u₁ + (1 - p) u₀ ≤ b(p) - ε` on `[0, 1]`, the product operator
`ω₁(0) = e^{u₀}, ω₁(1) = e^{u₁}` satisfies `E_{Q_m}[ω₁^{⊗ n} ⊗ 1^{⊗ (m-n)}] ≤ e^{-ε} + η = 1`
for ALL `m ≥ n ≥ 1` whenever `b(p) ≤ D(p ‖ q₀)` and `φ(λ p₁ + (1-λ) p₂) ≥ λ φ(p₁) + (1-λ) h(p₂)`! -/
theorem theorem7_part1_polar_witness_all_m
    {q₀ p₂ γ Δ ε η u₀ u₁ : ℝ} (hq0 : 0 < q₀) (hq1 : q₀ < 1)
    (hγ : 0 ≤ γ) (hΔ : 0 ≤ Δ) (hε : 0 < ε) (hη : η = 1 - Real.exp (-ε))
    (hdom : ∀ p ∈ Set.Icc (0 : ℝ) 1, bpProfile q₀ p₂ γ Δ p ≤ binKL p q₀)
    (hphi : ∀ p₁ ∈ Set.Icc (0 : ℝ) 1, ∀ p₂' ∈ Set.Icc (0 : ℝ) 1, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      lam * bpPhi q₀ p₂ γ Δ p₁ + (1 - lam) * binEnt p₂' ≤
        bpPhi q₀ p₂ γ Δ (lam * p₁ + (1 - lam) * p₂'))
    (htan : ∀ p ∈ Set.Icc (0 : ℝ) 1, p * u₁ + (1 - p) * u₀ ≤ bpProfile q₀ p₂ γ Δ p - ε)
    {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    let ω : Bool → ℝ := fun b => if b then Real.exp u₁ else Real.exp u₀
    (∑ x : Fin m → Bool, bpQm q₀ p₂ γ Δ η m x * ∏ i : Fin n, ω (x ⟨i.val, lt_of_lt_of_le i.isLt hnm⟩)) ≤ 1 := by
  intro ω
  have hη0 : 0 < η := by rw [hη]; linarith [Real.exp_lt_one_iff.mpr (show -ε < 0 by linarith)]
  have hη1 : η < 1 := by rw [hη]; linarith [Real.exp_pos (-ε)]
  have hm_pos : 0 < m := lt_of_lt_of_le hn hnm
  obtain ⟨hZm0, _, hZm1⟩ := bpZm_bounds hq0 hq1 hγ hΔ hη0 hη1 m
  -- Step A: `E_{σ₀}[ω] = q₀ e^{u₁} + (1 - q₀) e^{u₀} ≤ e^{-ε}` via Gibbs' variational inequality!
  have hEσ : q₀ * Real.exp u₁ + (1 - q₀) * Real.exp u₀ ≤ Real.exp (-ε) := by
    set S := q₀ * Real.exp u₁ + (1 - q₀) * Real.exp u₀
    have hS_pos : 0 < S := by positivity [sub_pos.mpr hq1]
    set p : ℝ := q₀ * Real.exp u₁ / S
    have hp0 : 0 < p := div_pos (mul_pos hq0 (Real.exp_pos u₁)) hS_pos
    have hp1 : p < 1 := by
      rw [div_lt_one hS_pos]; linarith [mul_pos (sub_pos.mpr hq1) (Real.exp_pos u₀)]
    have h1p : 1 - p = (1 - q₀) * Real.exp u₀ / S := by
      simp only [p, S]; field_simp [hS_pos.ne']; ring
    have hgibbs : Real.log S = p * u₁ + (1 - p) * u₀ - binKL p q₀ := by
      unfold binKL
      have h1 : p / q₀ = Real.exp u₁ / S := by simp only [p]; field_simp [hq0.ne', hS_pos.ne']
      have h2 : (1 - p) / (1 - q₀) = Real.exp u₀ / S := by rw [h1p]; field_simp [(sub_pos.mpr hq1).ne', hS_pos.ne']
      rw [h1, h2, Real.log_div (Real.exp_pos u₁).ne' hS_pos.ne', Real.log_div (Real.exp_pos u₀).ne' hS_pos.ne',
        Real.log_exp, Real.log_exp]
      ring
    have hlogS : Real.log S ≤ -ε := by
      have h1 := htan p ⟨hp0.le, hp1.le⟩
      have h2 := hdom p ⟨hp0.le, hp1.le⟩
      linarith
    exact (Real.log_le_iff_le_exp hS_pos).mp hlogS
  -- Step B: Split the sum over `bpQm = (1 - Z_m) σ₀^{⊗ m} + (η / (m+1)^3) * type_term`!
  simp only [bpQm, add_mul, Finset.sum_add_distrib]
  -- First sum: `(1 - Z_m) * (E_{σ₀}[ω])^n ≤ e^{-nε} ≤ e^{-ε}`!
  have hsum1 : ∑ x : Fin m → Bool, (1 - bpZm q₀ p₂ γ Δ η m) * bernProd m q₀ x *
      ∏ i : Fin n, ω (x ⟨i.val, lt_of_lt_of_le i.isLt hnm⟩) ≤ Real.exp (-ε) := by
    let e : (Fin m → Bool) ≃ (Fin n → Bool) × (Fin (m - n) → Bool) :=
      { toFun := fun x => (fun i => x ⟨i.val, lt_of_lt_of_le i.isLt hnm⟩,
                           fun j => x ⟨n + j.val, by omega⟩)
        invFun := fun p i => if h : i.val < n then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - n, by omega⟩
        left_inv := fun x => by
          ext i; by_cases h : i.val < n
          · simp [h]
          · simp [h, Nat.add_sub_cancel' (not_lt.mp h)]
        right_inv := fun ⟨x₁, x₂⟩ => by
          ext i
          · simp [i.isLt]
          · simp [show ¬(n + i.val < n) by omega] }
    have hprod_split : ∀ x : Fin m → Bool,
        bernProd m q₀ x = bernProd n q₀ (e x).1 * bernProd (m - n) q₀ (e x).2 := fun x => by
      simp only [bernProd, e]
      let eIdx : Fin m ≃ Fin n ⊕ Fin (m - n) :=
        (finCongr (Nat.add_sub_of_le hnm).symm).trans finSumFinEquiv.symm
      rw [← eIdx.symm.prod_comp, Fintype.prod_sum_type]
      congr 1 <;> refine Finset.prod_congr rfl fun i _ => ?_ <;> simp [eIdx, finSumFinEquiv]
    have hE1 : ∑ x : Fin m → Bool, bernProd m q₀ x *
        ∏ i : Fin n, ω (x ⟨i.val, lt_of_lt_of_le i.isLt hnm⟩) = (q₀ * Real.exp u₁ + (1 - q₀) * Real.exp u₀) ^ n := by
      rw [← e.symm.sum_comp]
      simp only [Fintype.sum_prod_type]
      have hbody : ∀ (x₁ : Fin n → Bool) (x₂ : Fin (m - n) → Bool),
          bernProd m q₀ (e.symm (x₁, x₂)) * ∏ i : Fin n, ω ((e.symm (x₁, x₂)) ⟨i.val, lt_of_lt_of_le i.isLt hnm⟩) =
          (bernProd n q₀ x₁ * ∏ i : Fin n, ω (x₁ i)) * bernProd (m - n) q₀ x₂ := fun x₁ x₂ => by
        rw [hprod_split (e.symm (x₁, x₂)), Equiv.apply_symm_apply]
        have h2 : ∀ i : Fin n, (e.symm (x₁, x₂)) ⟨i.val, lt_of_lt_of_le i.isLt hnm⟩ = x₁ i := fun i => by
          simp [e, i.isLt]
        simp only [h2]; ring
      simp only [hbody, ← Finset.mul_sum, bernProd_sum_one, mul_one]
      have hprod_n : ∀ N : ℕ, ∑ x₁ : Fin N → Bool, bernProd N q₀ x₁ * ∏ i : Fin N, ω (x₁ i) =
          (q₀ * Real.exp u₁ + (1 - q₀) * Real.exp u₀) ^ N := fun N => by
        induction N with
        | zero => simp [bernProd]
        | succ N ih =>
            let eN : (Fin (N + 1) → Bool) ≃ Bool × (Fin N → Bool) :=
              { toFun := fun x => (x 0, fun i => x i.succ)
                invFun := fun p => Fin.cons p.1 p.2
                left_inv := fun x => by ext i; refine Fin.cases ?_ ?_ i <;> simp
                right_inv := fun ⟨b, y⟩ => by simp }
            rw [← eN.symm.sum_comp]
            simp only [Fintype.sum_prod_type, Fintype.sum_bool]
            have hf : ∀ (b : Bool) (y : Fin N → Bool),
                bernProd (N + 1) q₀ (eN.symm (b, y)) * ∏ i : Fin (N + 1), ω ((eN.symm (b, y)) i) =
                ((if b then q₀ else 1 - q₀) * ω b) * (bernProd N q₀ y * ∏ i : Fin N, ω (y i)) := fun b y => by
              simp only [bernProd, eN, Equiv.coe_fn_symm_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
              ring
            simp only [hf, ← Finset.mul_sum, ih, ω, ↓reduceIte, Bool.false_eq_true, pow_succ]
            ring
      exact hprod_n n
    have hpull : ∑ x : Fin m → Bool, (1 - bpZm q₀ p₂ γ Δ η m) * bernProd m q₀ x *
        ∏ i : Fin n, ω (x ⟨i.val, lt_of_lt_of_le i.isLt hnm⟩) =
        (1 - bpZm q₀ p₂ γ Δ η m) * (q₀ * Real.exp u₁ + (1 - q₀) * Real.exp u₀) ^ n := by
      rw [← hE1, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
    rw [hpull]
    have hpow_le : (q₀ * Real.exp u₁ + (1 - q₀) * Real.exp u₀) ^ n ≤ Real.exp (-ε) := by
      have h1 : (q₀ * Real.exp u₁ + (1 - q₀) * Real.exp u₀) ^ n ≤ (Real.exp (-ε)) ^ n :=
        pow_le_pow_left₀ (by positivity [sub_pos.mpr hq1]) hEσ n
      have h2 : (Real.exp (-ε)) ^ n ≤ Real.exp (-ε) := by
        rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by nlinarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn])
      exact le_trans h1 h2
    calc (1 - bpZm q₀ p₂ γ Δ η m) * (q₀ * Real.exp u₁ + (1 - q₀) * Real.exp u₀) ^ n
        ≤ 1 * Real.exp (-ε) := mul_le_mul (by linarith) hpow_le (by positivity [sub_pos.mpr hq1]) zero_le_one
      _ = Real.exp (-ε) := one_mul _
  -- Second sum: `(η / (m+1)^3) * ∑_{k₁, k₂} ... ≤ η`!
  have hsum2 : ∑ x : Fin m → Bool,
      (η / (((m : ℝ) + 1) ^ 3)) *
        (Real.exp (-(m : ℝ) * bpProfile q₀ p₂ γ Δ ((hammingWt x : ℝ) / (m : ℝ))) /
          ((m.choose (hammingWt x) : ℕ) : ℝ)) *
        ∏ i : Fin n, ω (x ⟨i.val, lt_of_lt_of_le i.isLt hnm⟩) ≤ η := by
    let e : (Fin m → Bool) ≃ (Fin n → Bool) × (Fin (m - n) → Bool) :=
      { toFun := fun x => (fun i => x ⟨i.val, lt_of_lt_of_le i.isLt hnm⟩,
                           fun j => x ⟨n + j.val, by omega⟩)
        invFun := fun p i => if h : i.val < n then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - n, by omega⟩
        left_inv := fun x => by
          ext i; by_cases h : i.val < n
          · simp [h]
          · simp [h, Nat.add_sub_cancel' (not_lt.mp h)]
        right_inv := fun ⟨x₁, x₂⟩ => by
          ext i
          · simp [i.isLt]
          · simp [show ¬(n + i.val < n) by omega] }
    have hwt_split : ∀ (x₁ : Fin n → Bool) (x₂ : Fin (m - n) → Bool),
        hammingWt (e.symm (x₁, x₂)) = hammingWt x₁ + hammingWt x₂ := fun x₁ x₂ => by
      simp only [hammingWt]
      let eIdx : Fin m ≃ Fin n ⊕ Fin (m - n) :=
        (finCongr (Nat.add_sub_of_le hnm).symm).trans finSumFinEquiv.symm
      have hcard : (Finset.univ.filter fun i : Fin m => e.symm (x₁, x₂) i = true).card =
          (Finset.univ.filter fun s : Fin n ⊕ Fin (m - n) => e.symm (x₁, x₂) (eIdx.symm s) = true).card := by
        refine Finset.card_bij (fun i _ => eIdx i) ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; simpa using hi
        · intro i₁ _ i₂ _ h; exact eIdx.injective h
        · intro s hs; refine ⟨eIdx.symm s, ?_, eIdx.apply_symm_apply s⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢; exact hs
      rw [hcard]
      have hsum_card : ∀ (p : Fin n ⊕ Fin (m - n) → Bool),
          (Finset.univ.filter fun s => p s = true).card =
            (Finset.univ.filter fun i : Fin n => p (Sum.inl i) = true).card +
            (Finset.univ.filter fun j : Fin (m - n) => p (Sum.inr j) = true).card := fun p => by
        simp only [Finset.card_filter, Fintype.sum_sum_type]
      rw [hsum_card]
      congr 1 <;> (congr 1; ext i; simp [eIdx, e, finSumFinEquiv, i.isLt, show ¬(n + i.val < n) by omega])
    have hω_wt : ∀ x₁ : Fin n → Bool,
        ∏ i : Fin n, ω (x₁ i) = Real.exp ((hammingWt x₁ : ℝ) * u₁ + ((n - hammingWt x₁ : ℕ) : ℝ) * u₀) := fun x₁ => by
      have hprod : ∏ i : Fin n, ω (x₁ i) =
          (∏ _i ∈ Finset.univ.filter (fun i : Fin n => x₁ i = true), Real.exp u₁) *
          (∏ _i ∈ Finset.univ.filter (fun i : Fin n => x₁ i ≠ true), Real.exp u₀) := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => x₁ i = true)]
        congr 1
        · exact Finset.prod_congr rfl fun i hi => by simp [ω, (Finset.mem_filter.mp hi).2]
        · exact Finset.prod_congr rfl fun i hi => by
            have hne := (Finset.mem_filter.mp hi).2
            cases h : x₁ i <;> simp [ω, h] at hne ⊢
      rw [hprod, Finset.prod_const, Finset.prod_const, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      have hcard_not : (Finset.univ.filter fun i : Fin n => x₁ i ≠ true).card = n - hammingWt x₁ := by
        have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (p := fun i => x₁ i = true)
        simp only [Finset.card_univ, Fintype.card_fin] at hsum
        have hne_eq : (Finset.univ.filter fun i : Fin n => x₁ i ≠ true) =
            Finset.univ.filter (fun i : Fin n => ¬(x₁ i = true)) := rfl
        rw [hne_eq]; unfold hammingWt; omega
      rw [hcard_not]; rfl
    have hpull : ∑ x : Fin m → Bool,
        (η / (((m : ℝ) + 1) ^ 3)) *
          (Real.exp (-(m : ℝ) * bpProfile q₀ p₂ γ Δ ((hammingWt x : ℝ) / (m : ℝ))) /
            ((m.choose (hammingWt x) : ℕ) : ℝ)) *
          ∏ i : Fin n, ω (x ⟨i.val, lt_of_lt_of_le i.isLt hnm⟩) =
        (η / (((m : ℝ) + 1) ^ 3)) *
          ∑ k₁ ∈ Finset.range (n + 1), ∑ k₂ ∈ Finset.range (m - n + 1),
            ((n.choose k₁ : ℕ) : ℝ) * (((m - n).choose k₂ : ℕ) : ℝ) / ((m.choose (k₁ + k₂) : ℕ) : ℝ) *
              Real.exp (-(m : ℝ) * bpProfile q₀ p₂ γ Δ (((k₁ + k₂ : ℕ) : ℝ) / (m : ℝ)) +
                ((k₁ : ℝ) * u₁ + ((n - k₁ : ℕ) : ℝ) * u₀)) := by
      have hfactor : ∀ x : Fin m → Bool,
          (η / (((m : ℝ) + 1) ^ 3)) *
            (Real.exp (-(m : ℝ) * bpProfile q₀ p₂ γ Δ ((hammingWt x : ℝ) / (m : ℝ))) /
              ((m.choose (hammingWt x) : ℕ) : ℝ)) *
            ∏ i : Fin n, ω (x ⟨i.val, lt_of_lt_of_le i.isLt hnm⟩) =
          (η / (((m : ℝ) + 1) ^ 3)) *
            (Real.exp (-(m : ℝ) * bpProfile q₀ p₂ γ Δ ((hammingWt x : ℝ) / (m : ℝ))) /
              ((m.choose (hammingWt x) : ℕ) : ℝ) *
              ∏ i : Fin n, ω (x ⟨i.val, lt_of_lt_of_le i.isLt hnm⟩)) := fun x => by ring
      simp only [hfactor, ← Finset.mul_sum]; congr 1
      rw [← e.symm.sum_comp]; simp only [Fintype.sum_prod_type]
      have hbody : ∀ (x₁ : Fin n → Bool) (x₂ : Fin (m - n) → Bool),
          Real.exp (-(m : ℝ) * bpProfile q₀ p₂ γ Δ ((hammingWt (e.symm (x₁, x₂)) : ℝ) / (m : ℝ))) /
            ((m.choose (hammingWt (e.symm (x₁, x₂))) : ℕ) : ℝ) *
            ∏ i : Fin n, ω ((e.symm (x₁, x₂)) ⟨i.val, lt_of_lt_of_le i.isLt hnm⟩) =
          Real.exp (-(m : ℝ) * bpProfile q₀ p₂ γ Δ (((hammingWt x₁ + hammingWt x₂ : ℕ) : ℝ) / (m : ℝ)) +
              ((hammingWt x₁ : ℝ) * u₁ + ((n - hammingWt x₁ : ℕ) : ℝ) * u₀)) /
            ((m.choose (hammingWt x₁ + hammingWt x₂) : ℕ) : ℝ) := fun x₁ x₂ => by
        rw [hwt_split x₁ x₂]
        have h2 : ∀ i : Fin n, (e.symm (x₁, x₂)) ⟨i.val, lt_of_lt_of_le i.isLt hnm⟩ = x₁ i := fun i => by
          simp [e, i.isLt]
        simp only [h2, hω_wt x₁, Real.exp_add]; ring
      simp only [hbody]
      -- Group outer sum by `k₁ = hammingWt x₁` and inner sum by `k₂ = hammingWt x₂`!
      rw [← Finset.sum_fiberwise_of_maps_to (g := hammingWt) (t := Finset.range (n + 1))
        (fun x₁ _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (hammingWt_le x₁)))]
      refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
      have hinner : ∀ x₁ ∈ Finset.univ.filter (fun y : Fin n → Bool => hammingWt y = k₁),
          ∑ x₂ : Fin (m - n) → Bool,
            Real.exp (-(m : ℝ) * bpProfile q₀ p₂ γ Δ (((hammingWt x₁ + hammingWt x₂ : ℕ) : ℝ) / (m : ℝ)) +
              ((hammingWt x₁ : ℝ) * u₁ + ((n - hammingWt x₁ : ℕ) : ℝ) * u₀)) /
            ((m.choose (hammingWt x₁ + hammingWt x₂) : ℕ) : ℝ) =
          ∑ k₂ ∈ Finset.range (m - n + 1),
            (((m - n).choose k₂ : ℕ) : ℝ) *
              (Real.exp (-(m : ℝ) * bpProfile q₀ p₂ γ Δ (((k₁ + k₂ : ℕ) : ℝ) / (m : ℝ)) +
                ((k₁ : ℝ) * u₁ + ((n - k₁ : ℕ) : ℝ) * u₀)) /
              ((m.choose (k₁ + k₂) : ℕ) : ℝ)) := fun x₁ hx₁ => by
        rw [(Finset.mem_filter.mp hx₁).2]
        rw [← Finset.sum_fiberwise_of_maps_to (g := hammingWt) (t := Finset.range (m - n + 1))
          (fun x₂ _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (hammingWt_le x₂)))]
        refine Finset.sum_congr rfl fun k₂ _ => ?_
        have hconst : ∑ x₂ ∈ Finset.univ.filter (fun y : Fin (m - n) → Bool => hammingWt y = k₂),
            Real.exp (-(m : ℝ) * bpProfile q₀ p₂ γ Δ (((k₁ + hammingWt x₂ : ℕ) : ℝ) / (m : ℝ)) +
              ((k₁ : ℝ) * u₁ + ((n - k₁ : ℕ) : ℝ) * u₀)) /
            ((m.choose (k₁ + hammingWt x₂) : ℕ) : ℝ) =
            ∑ _x₂ ∈ Finset.univ.filter (fun y : Fin (m - n) → Bool => hammingWt y = k₂),
              Real.exp (-(m : ℝ) * bpProfile q₀ p₂ γ Δ (((k₁ + k₂ : ℕ) : ℝ) / (m : ℝ)) +
                ((k₁ : ℝ) * u₁ + ((n - k₁ : ℕ) : ℝ) * u₀)) /
              ((m.choose (k₁ + k₂) : ℕ) : ℝ) :=
          Finset.sum_congr rfl fun x₂ hx₂ => by rw [(Finset.mem_filter.mp hx₂).2]
        rw [hconst, Finset.sum_const, card_hammingWt_eq, nsmul_eq_mul]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, card_hammingWt_eq, nsmul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₂ _ => by ring
    rw [hpull]
    -- Bound each `(k₁, k₂)` summand by `(m + 1)`!
    have hterm_le : ∀ k₁ ∈ Finset.range (n + 1), ∀ k₂ ∈ Finset.range (m - n + 1),
        ((n.choose k₁ : ℕ) : ℝ) * (((m - n).choose k₂ : ℕ) : ℝ) / ((m.choose (k₁ + k₂) : ℕ) : ℝ) *
          Real.exp (-(m : ℝ) * bpProfile q₀ p₂ γ Δ (((k₁ + k₂ : ℕ) : ℝ) / (m : ℝ)) +
            ((k₁ : ℝ) * u₁ + ((n - k₁ : ℕ) : ℝ) * u₀)) ≤ (m : ℝ) + 1 := by
      intro k₁ hk₁ k₂ hk₂
      have hk1_le : k₁ ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₁)
      have hk2_le : k₂ ≤ m - n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₂)
      have hk12_le : k₁ + k₂ ≤ m := by omega
      have hn_pos : 0 < n := hn
      have hp1_mem : (k₁ : ℝ) / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one (Nat.cast_pos.mpr hn_pos)).mpr (by exact_mod_cast hk1_le)⟩
      have htan1 : (k₁ : ℝ) * u₁ + ((n - k₁ : ℕ) : ℝ) * u₀ ≤ (n : ℝ) * bpProfile q₀ p₂ γ Δ ((k₁ : ℝ) / (n : ℝ)) := by
        have h := htan ((k₁ : ℝ) / (n : ℝ)) hp1_mem
        have hmul := mul_le_mul_of_nonneg_left (le_trans h (by linarith)) (Nat.cast_nonneg n)
        have hL : (n : ℝ) * ((k₁ : ℝ) / (n : ℝ) * u₁ + (1 - (k₁ : ℝ) / (n : ℝ)) * u₀) =
            (k₁ : ℝ) * u₁ + ((n - k₁ : ℕ) : ℝ) * u₀ := by
          rw [Nat.cast_sub hk1_le]; field_simp [(Nat.cast_pos.mpr hn_pos).ne']
        linarith
      have hch1 : ((n.choose k₁ : ℕ) : ℝ) ≤ Real.exp ((n : ℝ) * binEnt ((k₁ : ℝ) / (n : ℝ))) :=
        choose_le_exp_binEnt hn_pos hk1_le
      have hchm : ((m : ℝ) + 1)⁻¹ * Real.exp ((m : ℝ) * binEnt (((k₁ + k₂ : ℕ) : ℝ) / (m : ℝ))) ≤
          ((m.choose (k₁ + k₂) : ℕ) : ℝ) :=
        exp_binEnt_le_choose hm_pos hk12_le
      have hchm_pos : 0 < ((m.choose (k₁ + k₂) : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos hk12_le)
      -- Split `m = n` vs `n < m` for `k₂`!
      have hcomb : ((n.choose k₁ : ℕ) : ℝ) * (((m - n).choose k₂ : ℕ) : ℝ) *
          Real.exp ((k₁ : ℝ) * u₁ + ((n - k₁ : ℕ) : ℝ) * u₀) ≤
          Real.exp ((m : ℝ) * bpPhi q₀ p₂ γ Δ (((k₁ + k₂ : ℕ) : ℝ) / (m : ℝ))) := by
        by_cases hmn : m = n
        · subst hmn
          have hk20 : k₂ = 0 := by omega
          subst hk20
          simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one, add_zero]
          calc ((m.choose k₁ : ℕ) : ℝ) * Real.exp ((k₁ : ℝ) * u₁ + ((m - k₁ : ℕ) : ℝ) * u₀)
              ≤ Real.exp ((m : ℝ) * binEnt ((k₁ : ℝ) / (m : ℝ))) *
                Real.exp ((m : ℝ) * bpProfile q₀ p₂ γ Δ ((k₁ : ℝ) / (m : ℝ))) :=
                  mul_le_mul hch1 (Real.exp_le_exp.mpr htan1) (Real.exp_pos _).le (Real.exp_pos _).le
            _ = Real.exp ((m : ℝ) * bpPhi q₀ p₂ γ Δ ((k₁ : ℝ) / (m : ℝ))) := by
                  rw [← Real.exp_add]; congr 1; unfold bpPhi; ring
        · have hmn_pos : 0 < m - n := by omega
          have hch2 : (((m - n).choose k₂ : ℕ) : ℝ) ≤ Real.exp (((m - n : ℕ) : ℝ) * binEnt ((k₂ : ℝ) / ((m - n : ℕ) : ℝ))) :=
            choose_le_exp_binEnt hmn_pos hk2_le
          have hp2_mem : (k₂ : ℝ) / ((m - n : ℕ) : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨by positivity, (div_le_one (Nat.cast_pos.mpr hmn_pos)).mpr (by exact_mod_cast hk2_le)⟩
          have hlam_mem : (n : ℝ) / (m : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨by positivity, (div_le_one (Nat.cast_pos.mpr hm_pos)).mpr (by exact_mod_cast hnm)⟩
          have hphi_le := hphi ((k₁ : ℝ) / (n : ℝ)) hp1_mem ((k₂ : ℝ) / ((m - n : ℕ) : ℝ)) hp2_mem ((n : ℝ) / (m : ℝ)) hlam_mem
          have havg : (n : ℝ) / (m : ℝ) * ((k₁ : ℝ) / (n : ℝ)) +
              (1 - (n : ℝ) / (m : ℝ)) * ((k₂ : ℝ) / ((m - n : ℕ) : ℝ)) =
              ((k₁ + k₂ : ℕ) : ℝ) / (m : ℝ) := by
            rw [Nat.cast_sub hnm, Nat.cast_add]
            field_simp [(Nat.cast_pos.mpr hm_pos).ne', (Nat.cast_pos.mpr hn_pos).ne',
              (show (m : ℝ) - (n : ℝ) ≠ 0 by exact_mod_cast (show m - n ≠ 0 by omega))]
          rw [havg] at hphi_le
          have hexp_le : (n : ℝ) * binEnt ((k₁ : ℝ) / (n : ℝ)) +
              ((m - n : ℕ) : ℝ) * binEnt ((k₂ : ℝ) / ((m - n : ℕ) : ℝ)) +
              ((k₁ : ℝ) * u₁ + ((n - k₁ : ℕ) : ℝ) * u₀) ≤
              (m : ℝ) * bpPhi q₀ p₂ γ Δ (((k₁ + k₂ : ℕ) : ℝ) / (m : ℝ)) := by
            have hm_mul := mul_le_mul_of_nonneg_left hphi_le (Nat.cast_nonneg m)
            have hL : (m : ℝ) * ((n : ℝ) / (m : ℝ) * bpPhi q₀ p₂ γ Δ ((k₁ : ℝ) / (n : ℝ)) +
                (1 - (n : ℝ) / (m : ℝ)) * binEnt ((k₂ : ℝ) / ((m - n : ℕ) : ℝ))) =
                (n : ℝ) * binEnt ((k₁ : ℝ) / (n : ℝ)) + (n : ℝ) * bpProfile q₀ p₂ γ Δ ((k₁ : ℝ) / (n : ℝ)) +
                ((m - n : ℕ) : ℝ) * binEnt ((k₂ : ℝ) / ((m - n : ℕ) : ℝ)) := by
              rw [Nat.cast_sub hnm]; unfold bpPhi; field_simp [(Nat.cast_pos.mpr hm_pos).ne']
            linarith
          calc ((n.choose k₁ : ℕ) : ℝ) * (((m - n).choose k₂ : ℕ) : ℝ) *
                Real.exp ((k₁ : ℝ) * u₁ + ((n - k₁ : ℕ) : ℝ) * u₀)
              ≤ (Real.exp ((n : ℝ) * binEnt ((k₁ : ℝ) / (n : ℝ))) *
                Real.exp (((m - n : ℕ) : ℝ) * binEnt ((k₂ : ℝ) / ((m - n : ℕ) : ℝ)))) *
                Real.exp ((k₁ : ℝ) * u₁ + ((n - k₁ : ℕ) : ℝ) * u₀) :=
                  mul_le_mul (mul_le_mul hch1 hch2 (Nat.cast_nonneg _) (Real.exp_pos _).le) le_rfl
                    (Real.exp_pos _).le (by positivity)
            _ = Real.exp ((n : ℝ) * binEnt ((k₁ : ℝ) / (n : ℝ)) +
                  ((m - n : ℕ) : ℝ) * binEnt ((k₂ : ℝ) / ((m - n : ℕ) : ℝ)) +
                  ((k₁ : ℝ) * u₁ + ((n - k₁ : ℕ) : ℝ) * u₀)) := by
                  rw [← Real.exp_add, ← Real.exp_add]
            _ ≤ Real.exp ((m : ℝ) * bpPhi q₀ p₂ γ Δ (((k₁ + k₂ : ℕ) : ℝ) / (m : ℝ))) :=
                  Real.exp_le_exp.mpr hexp_le
      -- Divide by `m.choose (k₁ + k₂) ≥ (m + 1)^{-1} exp(m h((k₁+k₂)/m))`!
      rw [Real.exp_add, div_mul_eq_mul_div, div_le_iff₀ hchm_pos]
      have h1 : ((n.choose k₁ : ℕ) : ℝ) * (((m - n).choose k₂ : ℕ) : ℝ) *
          (Real.exp (-(m : ℝ) * bpProfile q₀ p₂ γ Δ (((k₁ + k₂ : ℕ) : ℝ) / (m : ℝ))) *
            Real.exp ((k₁ : ℝ) * u₁ + ((n - k₁ : ℕ) : ℝ) * u₀)) =
          (((n.choose k₁ : ℕ) : ℝ) * (((m - n).choose k₂ : ℕ) : ℝ) *
            Real.exp ((k₁ : ℝ) * u₁ + ((n - k₁ : ℕ) : ℝ) * u₀)) *
          Real.exp (-(m : ℝ) * bpProfile q₀ p₂ γ Δ (((k₁ + k₂ : ℕ) : ℝ) / (m : ℝ))) := by ring
      rw [h1]
      have h2 := mul_le_mul_of_nonneg_right hcomb
        (Real.exp_pos (-(m : ℝ) * bpProfile q₀ p₂ γ Δ (((k₁ + k₂ : ℕ) : ℝ) / (m : ℝ)))).le
      have h3 : Real.exp ((m : ℝ) * bpPhi q₀ p₂ γ Δ (((k₁ + k₂ : ℕ) : ℝ) / (m : ℝ))) *
          Real.exp (-(m : ℝ) * bpProfile q₀ p₂ γ Δ (((k₁ + k₂ : ℕ) : ℝ) / (m : ℝ))) =
          Real.exp ((m : ℝ) * binEnt (((k₁ + k₂ : ℕ) : ℝ) / (m : ℝ))) := by
        rw [← Real.exp_add]; congr 1; unfold bpPhi; ring
      rw [h3] at h2
      have h4 : Real.exp ((m : ℝ) * binEnt (((k₁ + k₂ : ℕ) : ℝ) / (m : ℝ))) ≤
          ((m : ℝ) + 1) * ((m.choose (k₁ + k₂) : ℕ) : ℝ) := by
        have := mul_le_mul_of_nonneg_left hchm (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)
        rwa [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at this
      exact le_trans h2 h4
    -- Sum `hterm_le` over `(n + 1) * (m - n + 1) ≤ (m + 1)^2` pairs!
    have hsum_le : ∑ k₁ ∈ Finset.range (n + 1), ∑ k₂ ∈ Finset.range (m - n + 1),
        ((n.choose k₁ : ℕ) : ℝ) * (((m - n).choose k₂ : ℕ) : ℝ) / ((m.choose (k₁ + k₂) : ℕ) : ℝ) *
          Real.exp (-(m : ℝ) * bpProfile q₀ p₂ γ Δ (((k₁ + k₂ : ℕ) : ℝ) / (m : ℝ)) +
            ((k₁ : ℝ) * u₁ + ((n - k₁ : ℕ) : ℝ) * u₀)) ≤ ((m : ℝ) + 1) ^ 3 := by
      calc ∑ k₁ ∈ Finset.range (n + 1), ∑ k₂ ∈ Finset.range (m - n + 1),
            ((n.choose k₁ : ℕ) : ℝ) * (((m - n).choose k₂ : ℕ) : ℝ) / ((m.choose (k₁ + k₂) : ℕ) : ℝ) *
              Real.exp (-(m : ℝ) * bpProfile q₀ p₂ γ Δ (((k₁ + k₂ : ℕ) : ℝ) / (m : ℝ)) +
                ((k₁ : ℝ) * u₁ + ((n - k₁ : ℕ) : ℝ) * u₀))
          ≤ ∑ _k₁ ∈ Finset.range (n + 1), ∑ _k₂ ∈ Finset.range (m - n + 1), ((m : ℝ) + 1) :=
              Finset.sum_le_sum fun k₁ hk₁ => Finset.sum_le_sum fun k₂ hk₂ => hterm_le k₁ hk₁ k₂ hk₂
        _ = ((n : ℝ) + 1) * (((m - n : ℕ) : ℝ) + 1) * ((m : ℝ) + 1) := by
              simp [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ((m : ℝ) + 1) * ((m : ℝ) + 1) * ((m : ℝ) + 1) := by
              have h1 : (n : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hnm
              have h2 : ((m - n : ℕ) : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ (Nat.sub_le m n)
              exact mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (by positivity) (by positivity)) (by positivity)
        _ = ((m : ℝ) + 1) ^ 3 := by ring
    calc (η / (((m : ℝ) + 1) ^ 3)) *
          ∑ k₁ ∈ Finset.range (n + 1), ∑ k₂ ∈ Finset.range (m - n + 1),
            ((n.choose k₁ : ℕ) : ℝ) * (((m - n).choose k₂ : ℕ) : ℝ) / ((m.choose (k₁ + k₂) : ℕ) : ℝ) *
              Real.exp (-(m : ℝ) * bpProfile q₀ p₂ γ Δ (((k₁ + k₂ : ℕ) : ℝ) / (m : ℝ)) +
                ((k₁ : ℝ) * u₁ + ((n - k₁ : ℕ) : ℝ) * u₀))
        ≤ (η / (((m : ℝ) + 1) ^ 3)) * ((m : ℝ) + 1) ^ 3 :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = η := div_mul_cancel₀ η (by positivity)
  linarith

/-! ### 2. Theorem 7, Part 2: Non-Polar $5.64\times$ Separation (Symbolic & Chernoff Core) -/

/-- Exact symbolic identity for Witness A of Theorem 7(2):
for `u₀ = -c₁` and `u₁ = log(2 e^{c₁} - e^{-c₁})`, `ψ(u₀, u₁) = log((e^{u₀} + e^{u₁})/2) = c₁`! -/
theorem theorem7_part2_witnessA_symbolic {c₁ : ℝ} (hc₁ : 0 < c₁) :
    let u₀ : ℝ := -c₁
    let u₁ : ℝ := Real.log (2 * Real.exp c₁ - Real.exp u₀)
    Real.log ((Real.exp u₀ + Real.exp u₁) / 2) = c₁ := by
  have hpos : 0 < 2 * Real.exp c₁ - Real.exp (-c₁) := by
    have h1 : Real.exp (-c₁) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have h2 : 1 < Real.exp c₁ := Real.one_lt_exp_iff.mpr hc₁
    linarith
  simp only [Real.exp_log hpos]
  rw [show (Real.exp (-c₁) + (2 * Real.exp c₁ - Real.exp (-c₁))) / 2 = Real.exp c₁ by ring, Real.log_exp]

/-- Exact symbolic identity for Witness C of Theorem 7(2):
for `u₁ = log 2 + c₂ - a₂ - 0.05` and `u₀ = 4(c₁ + a₂) - 3 u₁`,
`B(u₀, u₁) = (3/4) u₁ + (1/4) u₀ - a₂ = c₁`! -/
theorem theorem7_part2_witnessC_symbolic (c₁ c₂ a₂ : ℝ) :
    let u₁ : ℝ := Real.log 2 + c₂ - a₂ - 0.05
    let u₀ : ℝ := 4 * (c₁ + a₂) - 3 * u₁
    (3 / 4 : ℝ) * u₁ + (1 / 4 : ℝ) * u₀ - a₂ = c₁ := by
  ring

/-- Concave two-witness Hoeffding upper bound (used in both Parts 1 and 2 of Theorem 7):
if `g_A, g_B : ℝ → ℝ` are concave on `(0, 1)` with `HasDerivAt g_A d_A t₀` (`d_A > 0`)
and `HasDerivAt g_B d_B t₀` (`d_B < 0`) at `t₀ ∈ (0, 1)`, then for EVERY `t ∈ (0, 1)`,
`min (g_A t) (g_B t) ≤ max (g_A t₀) (g_B t₀)`! -/
theorem theorem7_concave_two_witness_bound {g_A g_B : ℝ → ℝ} {t₀ d_A d_B : ℝ}
    (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hA_conc : ConcaveOn ℝ (Set.Ioo 0 1) g_A) (hB_conc : ConcaveOn ℝ (Set.Ioo 0 1) g_B)
    (hA_deriv : HasDerivAt g_A d_A t₀) (hB_deriv : HasDerivAt g_B d_B t₀)
    (hdA : 0 < d_A) (hdB : d_B < 0) :
    ∀ t ∈ Set.Ioo (0 : ℝ) 1, min (g_A t) (g_B t) ≤ max (g_A t₀) (g_B t₀) := by
  -- Concavity tangent inequality: `g(t) ≤ g(t₀) + g'(t₀) * (t - t₀)`!
  have htan : ∀ (g : ℝ → ℝ) (d : ℝ), ConcaveOn ℝ (Set.Ioo 0 1) g → HasDerivAt g d t₀ →
      ∀ t ∈ Set.Ioo (0 : ℝ) 1, g t ≤ g t₀ + d * (t - t₀) := fun g d hconc hd t ht => by
    by_cases hteq : t = t₀
    · subst hteq; simp
    · have hslope : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
          (g (t₀ + s * (t - t₀)) - g t₀) / s ≥ g t - g t₀ := fun s hs => by
        have h1 : g (t₀ + s * (t - t₀)) = g ((1 - s) * t₀ + s * t) := by congr 1; ring
        rw [h1]
        have hle := hconc.2 ht₀ ht (sub_nonneg.mpr hs.2.le) hs.1.le (by ring)
        simp only [smul_eq_mul] at hle
        rw [ge_iff_le, le_div_iff₀ hs.1]
        linarith
      -- Take `s ↓ 0`: LHS converges to `d * (t - t₀)`!
      have hlim : Tendsto (fun s : ℝ => (g (t₀ + s * (t - t₀)) - g t₀) / s)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (d * (t - t₀))) := by
        have hcomp : HasDerivAt (fun s : ℝ => g (t₀ + s * (t - t₀))) (d * (t - t₀)) (0 : ℝ) := by
          have hlin : HasDerivAt (fun s : ℝ => t₀ + s * (t - t₀)) (t - t₀) (0 : ℝ) := by
            have := ((hasDerivAt_id' (0 : ℝ)).mul_const (t - t₀)).const_add t₀
            simpa using this
          have h := HasDerivAt.comp (0 : ℝ) (by simpa using hd) hlin
          exact h
        have h1 := hcomp.tendsto_slope_zero_right
        refine h1.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        simp [smul_eq_mul, div_eq_inv_mul]
      have hev : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0), g t - g t₀ ≤ (g (t₀ + s * (t - t₀)) - g t₀) / s := by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
        exact hslope s hs
      have hge := ge_of_tendsto hlim hev
      linarith
  intro t ht
  by_cases hle : t ≤ t₀
  · have hA : g_A t ≤ g_A t₀ := by
      have := htan g_A d_A hA_conc hA_deriv t ht
      nlinarith
    exact le_trans (min_le_left _ _) (le_trans hA (le_max_left _ _))
  · have hB : g_B t ≤ g_B t₀ := by
      have := htan g_B d_B hB_conc hB_deriv t ht
      nlinarith
    exact le_trans (min_le_right _ _) (le_trans hB (le_max_right _ _))

/-! ### 3. Theorem 7, Part 3: Binary Disjoint-Set Null `A_n` & Single-Set Relaxation `A_n^{rel}` -/

/-- Event that a binary string `x : Fin n → Bool` is all-ones on a coordinate subset `S ⊆ Fin n`. -/
def isAllOnesOn {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : Prop :=
  ∀ i ∈ S, x i = true

instance {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : Decidable (isAllOnesOn S x) :=
  Fintype.decidableForallFintype

/-- Probability that `P` avoids all-ones on every set `S ∈ D`. -/
def probNoAllOnes {n : ℕ} (D : Finset (Finset (Fin n))) (P : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => ∀ S ∈ D, ¬isAllOnesOn S x), P x

/-- Disjoint-set null family `A_n ⊆ Δ({0, 1}^n)` of Theorem 7(3). -/
def DisjointNull (n : ℕ) : Set ((Fin n → Bool) → ℝ) :=
  {P | P ∈ ClassSimplex n ∧
    ∀ D : Finset (Finset (Fin n)),
      (∀ S ∈ D, S.Nonempty) →
      (Set.Pairwise (D : Set (Finset (Fin n))) Disjoint) →
      probNoAllOnes D P ≤ ∏ S ∈ D, (1 - (2 : ℝ)⁻¹ ^ S.card)}

/-- Single-set relaxation `A_n^{rel} ⊆ Δ({0, 1}^n)` of Theorem 7(3):
`P(X_i = 1 ∀ i ∈ K) ≥ 2^{-|K|}` for all `K ⊆ [n]`. -/
def SingleSetNull (n : ℕ) : Set ((Fin n → Bool) → ℝ) :=
  {P | P ∈ ClassSimplex n ∧
    ∀ K : Finset (Fin n),
      (2 : ℝ)⁻¹ ^ K.card ≤ ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => isAllOnesOn K x), P x}

lemma DisjointNull_subset_SingleSetNull (n : ℕ) : DisjointNull n ⊆ SingleSetNull n := by
  intro P ⟨hP_simp, hP_disj⟩
  refine ⟨hP_simp, fun K => ?_⟩
  by_cases hK : K = ∅
  · subst hK
    have hfilt : (Finset.univ.filter fun x : Fin n → Bool => isAllOnesOn (∅ : Finset (Fin n)) x) = Finset.univ := by
      ext x; simp [isAllOnesOn]
    rw [hfilt, hP_simp.2]; simp
  · have hKne : K.Nonempty := Finset.nonempty_iff_ne_empty.mpr hK
    have h1 := hP_disj {K} (by simpa using hKne) (by simp)
    simp only [probNoAllOnes, Finset.mem_singleton, forall_eq, Finset.prod_singleton] at h1
    have hsplit : ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => isAllOnesOn K x), P x +
        ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => ¬isAllOnesOn K x), P x = 1 := by
      rw [Finset.sum_filter_add_sum_filter_not, hP_simp.2]
    linarith

/-- The all-ones point mass `δ_{1^n}` lies in `DisjointNull n`. -/
def allOnesDist (n : ℕ) (x : Fin n → Bool) : ℝ :=
  if x = fun _ => true then 1 else 0

lemma allOnesDist_mem_DisjointNull (n : ℕ) : allOnesDist n ∈ DisjointNull n := by
  refine ⟨⟨fun x => by unfold allOnesDist; split_ifs <;> norm_num, ?_⟩, fun D hne _ => ?_⟩
  · unfold allOnesDist; simp
  · by_cases hD : D = ∅
    · subst hD; simp [probNoAllOnes, allOnesDist]
    · obtain ⟨S, hS⟩ := Finset.nonempty_iff_ne_empty.mpr hD
      have hzero : probNoAllOnes D (allOnesDist n) = 0 := by
        unfold probNoAllOnes
        refine Finset.sum_eq_zero fun x hx => ?_
        have hnot := (Finset.mem_filter.mp hx).2 S hS
        have hne_all : x ≠ fun _ => true := fun h => hnot (by subst h; intro i _; rfl)
        simp [allOnesDist, hne_all]
      rw [hzero]
      exact Finset.prod_nonneg fun T hT => by
        have h1 : (2 : ℝ)⁻¹ ^ T.card ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith

/-- **Theorem 7, Part 3 — Failure of polar tensor-stability for `A_n^{rel}` at `n = 2`:**
`x₁ := 2 · 1{X₁ = 0}` obeys `⟨x₁, P⟩ ≤ 1` for all `P ∈ A_1^{rel}`, yet
`P₂ := (1/2) δ_{00} + (1/2) δ_{11} ∈ A_2^{rel}` gives `⟨x₁ ⊗ x₁, P₂⟩ = 2 > 1`! -/
theorem theorem7_part3_rel_polar_failure_n2 :
    let x₁ : (Fin 1 → Bool) → ℝ := fun b => if b 0 = false then 2 else 0
    (∀ P ∈ SingleSetNull 1, ∑ b : Fin 1 → Bool, x₁ b * P b ≤ 1) ∧
    ∃ P₂ ∈ SingleSetNull 2,
      (∑ x : Fin 2 → Bool, x₁ (fun _ => x 0) * x₁ (fun _ => x 1) * P₂ x) = 2 := by
  intro x₁
  constructor
  · intro P ⟨hP_simp, hP_rel⟩
    have hK := hP_rel Finset.univ
    have hcard : (Finset.univ : Finset (Fin 1)).card = 1 := by simp
    rw [hcard, pow_one] at hK
    have hsum : ∑ b : Fin 1 → Bool, P b = P (fun _ => true) + P (fun _ => false) := by
      let e : (Fin 1 → Bool) ≃ Bool :=
        { toFun := fun f => f 0
          invFun := fun b _ => b
          left_inv := fun f => by ext i; rw [Fin.eq_zero i]
          right_inv := fun _ => rfl }
      rw [← e.symm.sum_comp, Fintype.sum_bool]; rfl
    have h1 : P (fun _ => true) ≥ 1 / 2 := by
      have hfilt : (Finset.univ.filter fun x : Fin 1 → Bool => isAllOnesOn Finset.univ x) = {fun _ => true} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, isAllOnesOn]
        constructor
        · intro h; ext i; exact h i trivial
        · rintro rfl i _; rfl
      rw [hfilt, Finset.sum_singleton] at hK; linarith
    have h0 : P (fun _ => false) ≤ 1 / 2 := by linarith [hP_simp.2]
    have hx : ∑ b : Fin 1 → Bool, x₁ b * P b = 2 * P (fun _ => false) := by
      let e : (Fin 1 → Bool) ≃ Bool :=
        { toFun := fun f => f 0
          invFun := fun b _ => b
          left_inv := fun f => by ext i; rw [Fin.eq_zero i]
          right_inv := fun _ => rfl }
      rw [← e.symm.sum_comp, Fintype.sum_bool]; simp [x₁, e]
    linarith
  · -- Witness `P₂ = (1/2) δ_{00} + (1/2) δ_{11} ∈ SingleSetNull 2`!
    let P₂ : (Fin 2 → Bool) → ℝ := fun x =>
      if x = (fun _ => false) ∨ x = (fun _ => true) then 1 / 2 else 0
    have hne01 : (fun _ : Fin 2 => false) ≠ (fun _ : Fin 2 => true) := fun h => by
      have := congrFun h 0; simp at this
    refine ⟨P₂, ⟨⟨fun x => by unfold P₂; split_ifs <;> norm_num, ?_⟩, fun K => ?_⟩, ?_⟩
    · have hsum : ∑ x : Fin 2 → Bool, P₂ x =
          ∑ x ∈ ({fun _ => false, fun _ => true} : Finset (Fin 2 → Bool)), P₂ x := by
        symm; refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        simp [P₂, hx.1, hx.2]
      rw [hsum, Finset.sum_pair hne01]; simp [P₂]; norm_num
    · by_cases hK : K = ∅
      · subst hK
        have hfilt : (Finset.univ.filter fun x : Fin 2 → Bool => isAllOnesOn ∅ x) = Finset.univ := by
          ext x; simp [isAllOnesOn]
        rw [hfilt]
        have hsum : ∑ x : Fin 2 → Bool, P₂ x = 1 := by
          have h1 : ∑ x : Fin 2 → Bool, P₂ x =
              ∑ x ∈ ({fun _ => false, fun _ => true} : Finset (Fin 2 → Bool)), P₂ x := by
            symm; refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
            simp [P₂, hx.1, hx.2]
          rw [h1, Finset.sum_pair hne01]; simp [P₂]; norm_num
        rw [hsum]; simp
      · have hcard : 1 ≤ K.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hK)
        have hle : (2 : ℝ)⁻¹ ^ K.card ≤ 1 / 2 := by
          calc (2 : ℝ)⁻¹ ^ K.card ≤ (2 : ℝ)⁻¹ ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hcard
            _ = 1 / 2 := by norm_num
        have hmem : (fun _ : Fin 2 => true) ∈ Finset.univ.filter (fun x : Fin 2 → Bool => isAllOnesOn K x) := by
          simp [isAllOnesOn]
        have hge : 1 / 2 ≤ ∑ x ∈ Finset.univ.filter (fun x : Fin 2 → Bool => isAllOnesOn K x), P₂ x := by
          have h1 := Finset.single_le_sum (f := P₂) (fun x _ => by unfold P₂; split_ifs <;> norm_num) hmem
          simpa [P₂] using h1
        linarith
    · have hsum : ∑ x : Fin 2 → Bool, x₁ (fun _ => x 0) * x₁ (fun _ => x 1) * P₂ x =
          ∑ x ∈ ({fun _ => false, fun _ => true} : Finset (Fin 2 → Bool)),
            x₁ (fun _ => x 0) * x₁ (fun _ => x 1) * P₂ x := by
        symm; refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        simp [P₂, hx.1, hx.2]
      rw [hsum, Finset.sum_pair hne01]; simp [x₁, P₂]

/-- **Theorem 7, Part 3 — Exact all-ones gradient proof that `d_{α, n} = D_α(U ‖ Bern(q))`:**
For every `α > 1`, `q ∈ (0, 1/2)`, `n ≥ 1`, and `P ∈ SingleSetNull n` (hence every `P ∈ DisjointNull n`),
`∑_x P(x)^α Q^n(x)^{1-α} ≥ ∑_x (U^{⊗ n}(x))^α Q^n(x)^{1-α}`! -/
theorem theorem7_part3_renyi_min_at_unif {n : ℕ} {q α : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1 / 2) (hα : 1 < α)
    {P : (Fin n → Bool) → ℝ} (hP : P ∈ SingleSetNull n) :
    ∑ x : Fin n → Bool, (bernProd n (1 / 2) x) ^ α * (bernProd n q x) ^ (1 - α) ≤
      ∑ x : Fin n → Bool, (P x) ^ α * (bernProd n q x) ^ (1 - α) := by
  have h1q : 0 < 1 - q := by linarith
  have hq_lt1 : q < 1 := by linarith
  -- Step 1: By convexity of `t ↦ t^α` (`α > 1`), `t^α ≥ u^α + α u^{α-1} (t - u)` for `t ≥ 0, u > 0`!
  have hrpow_tan : ∀ (t u : ℝ), 0 ≤ t → 0 < u → u ^ α + α * u ^ (α - 1) * (t - u) ≤ t ^ α := by
    intro t u ht hu
    by_cases ht0 : t = 0
    · subst ht0
      rw [Real.zero_rpow (by linarith)]
      have h1 : u ^ (α - 1) * u = u ^ α := by
        rw [← Real.rpow_add_one hu.ne']; congr 1; ring
      have h2 : u ^ α + α * u ^ (α - 1) * (0 - u) = (1 - α) * u ^ α := by
        calc u ^ α + α * u ^ (α - 1) * (0 - u)
            = u ^ α - α * (u ^ (α - 1) * u) := by ring
          _ = u ^ α - α * u ^ α := by rw [h1]
          _ = (1 - α) * u ^ α := by ring
      rw [h2]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.rpow_pos_of_pos hu α).le
    · have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      have hconv : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun x : ℝ => x ^ α) :=
        convexOn_rpow (by linarith) |>.subset Set.Ioi_subset_Ici_self (convex_Ioi 0)
      have hd : HasDerivAt (fun x : ℝ => x ^ α) (α * u ^ (α - 1)) u :=
        Real.hasDerivAt_rpow_const (Or.inl hu.ne')
      -- `x ↦ x^α - α u^{α-1} x` has derivative `α (x^{α-1} - u^{α-1})`: `≤ 0` for `x ≤ u`, `≥ 0` for `x ≥ u`!
      let g : ℝ → ℝ := fun x => x ^ α - α * u ^ (α - 1) * x
      have hdg : ∀ x > 0, HasDerivAt g (α * x ^ (α - 1) - α * u ^ (α - 1)) x := fun x hx =>
        (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).sub (by simpa using (hasDerivAt_id x).const_mul (α * u ^ (α - 1)))
      have hle : g u ≤ g t := by
        rcases le_or_gt u t with hut | htu
        · have hmono : MonotoneOn g (Set.Ici u) :=
            monotoneOn_of_deriv_nonneg (convex_Ici u)
              (fun x hx => (hdg x (lt_of_lt_of_le hu hx)).continuousAt.continuousWithinAt)
              (fun x hx => (hdg x (lt_of_lt_of_le hu (interior_subset hx))).differentiableAt.differentiableWithinAt)
              (fun x hx => by
                have hxu : u ≤ x := interior_subset hx
                rw [(hdg x (lt_of_lt_of_le hu hxu)).deriv]
                have := Real.rpow_le_rpow hu.le hxu (by linarith : 0 ≤ α - 1)
                nlinarith)
          exact hmono (Set.mem_Ici.mpr le_rfl) hut hut
        · have hanti' : AntitoneOn g (Set.Ioc 0 u) := by
            refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 u)
              (fun x hx => (hdg x hx.1).continuousAt.continuousWithinAt)
              (fun x hx => (hdg x (interior_subset hx).1).differentiableAt.differentiableWithinAt)
              (fun x hx => by
                have hxu : x ∈ Set.Ioc 0 u := interior_subset hx
                rw [(hdg x hxu.1).deriv]
                have := Real.rpow_le_rpow hxu.1.le hxu.2 (by linarith : 0 ≤ α - 1)
                nlinarith)
          exact hanti' ⟨ht_pos, htu.le⟩ ⟨hu, le_rfl⟩ htu.le
      simp only [g] at hle; linarith
  -- Step 2: Sum `hrpow_tan` weighted by `Q^n(x)^{1-α} > 0`, reducing to `0 ≤ ∑_x (Q^n(x))^{1-α} (P(x) - U^n(x))`!
  have hred : 0 ≤ ∑ x : Fin n → Bool, (bernProd n q x) ^ (1 - α) * (P x - bernProd n (1 / 2) x) := by
    -- Express `(Q^n(x))^{1-α} = (1 - q)^{n(1-α)} * ∏_{i=1}^n (1 + c · 1_{x_i = 1})` with `c = ((1-q)/q)^{α-1} - 1 > 0`!
    set c : ℝ := ((1 - q) / q) ^ (α - 1) - 1
    have hc_pos : 0 < c := by
      have hgt1 : 1 < (1 - q) / q := (one_lt_div hq0).mpr (by linarith)
      have := Real.one_lt_rpow hgt1 (by linarith : 0 < α - 1)
      linarith
    have hprod_rpow : ∀ (s : Finset (Fin n)) (f : Fin n → ℝ) (p : ℝ),
        (∀ i ∈ s, 0 ≤ f i) → (∏ i ∈ s, f i) ^ p = ∏ i ∈ s, (f i) ^ p := by
      intro s f p hf
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha,
            Real.mul_rpow (hf a (Finset.mem_insert_self a s)) (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)),
            ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]
    have hQ_exp : ∀ x : Fin n → Bool,
        (bernProd n q x) ^ (1 - α) =
          ((1 - q) ^ (1 - α)) ^ n * ∏ i : Fin n, (1 + if x i then c else 0) := fun x => by
      simp only [bernProd]
      rw [hprod_rpow Finset.univ (fun i => if x i then q else 1 - q) (1 - α) (fun i _ => by split_ifs <;> linarith)]
      have hfac : ∀ i : Fin n, (if x i then q else 1 - q) ^ (1 - α) =
          (1 - q) ^ (1 - α) * (1 + if x i then c else 0) := fun i => by
        cases hx : x i
        · simp
        · simp only [↓reduceIte, c, add_sub_cancel]
          rw [Real.div_rpow h1q.le hq0.le, show α - 1 = -(1 - α) by ring, Real.rpow_neg h1q.le,
            Real.rpow_neg hq0.le]
          field_simp [(Real.rpow_pos_of_pos h1q _).ne', (Real.rpow_pos_of_pos hq0 _).ne']
      simp only [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp only [hQ_exp, mul_assoc, ← Finset.mul_sum]
    refine mul_nonneg (pow_nonneg (Real.rpow_pos_of_pos h1q _).le n) ?_
    -- Expand `∏ i, (1 + if x i then c else 0) = ∑_{K ⊆ Fin n} c^{|K|} * 1_{isAllOnesOn K x}`!
    have hexp : ∀ x : Fin n → Bool,
        (∏ i : Fin n, (1 + if x i then c else 0)) =
          ∑ K : Finset (Fin n), c ^ K.card * (if isAllOnesOn K x then (1 : ℝ) else 0) := fun x => by
      have hcomm : (∏ i : Fin n, (1 + if x i then c else 0)) = ∏ i : Fin n, ((if x i then c else 0) + 1) :=
        Finset.prod_congr rfl fun i _ => add_comm _ _
      rw [hcomm, Finset.prod_add]
      refine Finset.sum_congr rfl fun K _ => ?_
      simp only [Finset.prod_const_one, mul_one]
      by_cases hK : isAllOnesOn K x
      · simp only [hK, ↓reduceIte, mul_one]
        have h1 : ∀ i ∈ K, (if x i then c else 0) = c := fun i hi => by simp [hK i hi]
        rw [Finset.prod_congr rfl h1, Finset.prod_const]
      · simp only [hK, ↓reduceIte, mul_zero]
        unfold isAllOnesOn at hK; push_neg at hK
        obtain ⟨i, hi, hxi⟩ := hK
        exact Finset.prod_eq_zero hi (by simp [hxi])
    simp only [hexp, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_nonneg fun K _ => ?_
    have hK_term : ∑ x : Fin n → Bool, c ^ K.card * (if isAllOnesOn K x then (1 : ℝ) else 0) * (P x - bernProd n (1 / 2) x) =
        c ^ K.card * ((∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => isAllOnesOn K x), P x) - (2 : ℝ)⁻¹ ^ K.card) := by
      have h1 : ∑ x : Fin n → Bool, c ^ K.card * (if isAllOnesOn K x then (1 : ℝ) else 0) * (P x - bernProd n (1 / 2) x) =
          c ^ K.card * ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => isAllOnesOn K x), (P x - bernProd n (1 / 2) x) := by
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
      rw [h1, Finset.sum_sub_distrib]
      congr 2
      -- `∑_{x : isAllOnesOn K x} U^n(x) = 2^{-|K|}`!
      have hcard_all : (Finset.univ.filter fun x : Fin n → Bool => isAllOnesOn K x).card = 2 ^ (n - K.card) := by
        let e : {x : Fin n → Bool // isAllOnesOn K x} ≃ ({i : Fin n // i ∉ K} → Bool) :=
          { toFun := fun x i => x.1 i.1
            invFun := fun y => ⟨fun i => if hi : i ∈ K then true else y ⟨i, hi⟩, fun i hi => by simp [hi]⟩
            left_inv := fun ⟨x, hx⟩ => by
              apply Subtype.ext; ext i; by_cases hi : i ∈ K
              · simp [hi, hx i hi]
              · simp [hi]
            right_inv := fun y => by ext ⟨i, hi⟩; simp [hi] }
        rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool]
        have hcomp : Fintype.card {i : Fin n // i ∉ K} = n - K.card := by
          rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
        rw [hcomp]
      simp only [bernProd_half, Finset.sum_const, hcard_all, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      have hKle : K.card ≤ n := by simpa using Finset.card_le_univ K
      rw [show (2 : ℝ)⁻¹ ^ n = (2 : ℝ)⁻¹ ^ (n - K.card) * (2 : ℝ)⁻¹ ^ K.card by
        rw [← pow_add, Nat.sub_add_cancel hKle], ← mul_assoc, ← mul_pow]
      norm_num
    rw [hK_term]
    exact mul_nonneg (pow_nonneg hc_pos.le K.card) (sub_nonneg.mpr (hP.2 K))
  -- Combine Step 1 and Step 2!
  have hsum_le : ∑ x : Fin n → Bool, (bernProd n (1 / 2) x) ^ α * (bernProd n q x) ^ (1 - α) +
      α * ((2 : ℝ)⁻¹ ^ n) ^ (α - 1) * ∑ x : Fin n → Bool, (bernProd n q x) ^ (1 - α) * (P x - bernProd n (1 / 2) x) ≤
      ∑ x : Fin n → Bool, (P x) ^ α * (bernProd n q x) ^ (1 - α) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have hu_pos : 0 < bernProd n (1 / 2) x := bernProd_pos (by norm_num) (by norm_num) x
    have htan := hrpow_tan (P x) (bernProd n (1 / 2) x) (hP.1.1 x) hu_pos
    have hmul := mul_le_mul_of_nonneg_right htan (Real.rpow_pos_of_pos (bernProd_pos hq0 hq_lt1 x) (1 - α)).le
    rw [bernProd_half n x] at hmul ⊢
    linarith
  have hadd_nn : 0 ≤ α * ((2 : ℝ)⁻¹ ^ n) ^ (α - 1) *
      ∑ x : Fin n → Bool, (bernProd n q x) ^ (1 - α) * (P x - bernProd n (1 / 2) x) :=
    mul_nonneg (mul_nonneg (by linarith) (Real.rpow_pos_of_pos (by positivity) _).le) hred
  linarith

/-- Function `J(u, y) = h(u) - y h(u / y)` from Theorem 7(3). -/
def J_fn (u y : ℝ) : ℝ :=
  binEnt u - y * binEnt (u / y)

/-- **Theorem 7, Part 3 — Exact identity (`eq:exact-id`):**
For `q ∈ (0, 1/2)` and `u ∈ (0, 1)`:
1. `J(u, (1 + u)/2) < u log 2` strictly,
2. `J(u, (1 + u)/2) + D((1 + u)/2 ‖ q) = (1 - u) D(1/2 ‖ q) + u log(1/q)`. -/
theorem theorem7_part3_exact_identity {q u : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hu0 : 0 < u) (hu1 : u < 1) :
    J_fn u ((1 + u) / 2) < u * Real.log 2 ∧
    J_fn u ((1 + u) / 2) + binKL ((1 + u) / 2) q =
      (1 - u) * binKL (1 / 2) q + u * Real.log q⁻¹ := by
  have hy_pos : 0 < (1 + u) / 2 := by linarith
  have hy_lt1 : (1 + u) / 2 < 1 := by linarith
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  have h1q : 0 < 1 - q := by linarith
  have hq_lt1 : q < 1 := by linarith
  have hratio : 1 - u / ((1 + u) / 2) = (1 - u) / (1 + u) := by
    field_simp [show 1 + u ≠ 0 by linarith]; ring
  have hJ_expand : J_fn u ((1 + u) / 2) =
      -((1 - u) / 2) * Real.log (1 - u) - ((1 + u) / 2) * Real.log (1 + u) + u * Real.log 2 := by
    unfold J_fn binEnt
    rw [hratio, show u / ((1 + u) / 2) = 2 * u / (1 + u) by field_simp [show 1 + u ≠ 0 by linarith]]
    rw [Real.log_div (by positivity) (by linarith), Real.log_mul (by norm_num) hu0.ne',
      Real.log_div h1u.ne' (by linarith)]
    have hmul1 : (1 + u) / 2 * (2 * u / (1 + u)) = u := by field_simp [show 1 + u ≠ 0 by linarith]
    have hmul2 : (1 + u) / 2 * ((1 - u) / (1 + u)) = (1 - u) / 2 := by field_simp [show 1 + u ≠ 0 by linarith]
    calc -(u * Real.log u) - (1 - u) * Real.log (1 - u) -
          (1 + u) / 2 * (-(2 * u / (1 + u) * (Real.log 2 + Real.log u - Real.log (1 + u))) -
            (1 - u) / (1 + u) * (Real.log (1 - u) - Real.log (1 + u)))
        = -(u * Real.log u) - (1 - u) * Real.log (1 - u) +
          ((1 + u) / 2 * (2 * u / (1 + u))) * (Real.log 2 + Real.log u - Real.log (1 + u)) +
          ((1 + u) / 2 * ((1 - u) / (1 + u))) * (Real.log (1 - u) - Real.log (1 + u)) := by ring
      _ = -(u * Real.log u) - (1 - u) * Real.log (1 - u) +
          u * (Real.log 2 + Real.log u - Real.log (1 + u)) +
          ((1 - u) / 2) * (Real.log (1 - u) - Real.log (1 + u)) := by rw [hmul1, hmul2]
      _ = -((1 - u) / 2) * Real.log (1 - u) - ((1 + u) / 2) * Real.log (1 + u) + u * Real.log 2 := by ring
  constructor
  · -- Show `J(u, (1+u)/2) < u log 2`, i.e., `g(u) := ((1+u)/2) log(1+u) + ((1-u)/2) log(1-u) > 0`!
    -- `g(0) = 0` and `g'(x) = (1/2) log((1+x)/(1-x)) > 0` on `(0, 1)`!
    let g : ℝ → ℝ := fun x => ((1 + x) / 2) * Real.log (1 + x) + ((1 - x) / 2) * Real.log (1 - x)
    have hg_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt g ((1 / 2) * Real.log ((1 + x) / (1 - x))) x := fun x hx => by
      have h1x : 0 < 1 + x := by linarith [hx.1]
      have h2x : 0 < 1 - x := by linarith [hx.2]
      have hd2 : HasDerivAt (fun y => ((1 + y) / 2) * Real.log (1 + y)) ((1 / 2) * Real.log (1 + x) + 1 / 2) x := by
        have ha : HasDerivAt (fun y => (1 + y) / 2) (1 / 2) x :=
          ((hasDerivAt_id' x).const_add (1 : ℝ)).div_const 2
        have hb : HasDerivAt (fun y => Real.log (1 + y)) (1 + x)⁻¹ x := by
          simpa using ((hasDerivAt_id' x).const_add (1 : ℝ)).log h1x.ne'
        have h := ha.mul hb; convert h using 1; field_simp [h1x.ne']
      have hd3 : HasDerivAt (fun y => ((1 - y) / 2) * Real.log (1 - y)) (-(1 / 2) * Real.log (1 - x) - 1 / 2) x := by
        have ha : HasDerivAt (fun y => (1 - y) / 2) (-(1 / 2)) x := by
          have := ((hasDerivAt_id' x).const_sub (1 : ℝ)).div_const 2; convert this using 1; ring
        have hb : HasDerivAt (fun y => Real.log (1 - y)) (-(1 - x)⁻¹) x := by
          have := ((hasDerivAt_id' x).const_sub (1 : ℝ)).log h2x.ne'; convert this using 1; ring
        have h := ha.mul hb; convert h using 1; field_simp [h2x.ne']; ring
      have h := hd2.add hd3
      convert h using 1
      rw [Real.log_div h1x.ne' h2x.ne']; ring
    have hg_strict : StrictMonoOn g (Set.Ico 0 1) := by
      refine strictMonoOn_of_deriv_pos (convex_Ico 0 1) ?_ ?_
      · refine ContinuousOn.add ?_ ?_
        · intro x hx
          have h1x : (1 : ℝ) + x ≠ 0 := by linarith [hx.1]
          exact (((continuousAt_const.add continuousAt_id).div_const 2).mul
            ((continuousAt_const.add continuousAt_id).log h1x)).continuousWithinAt
        · intro x hx
          have h2x : (1 : ℝ) - x ≠ 0 := by linarith [hx.2]
          exact (((continuousAt_const.sub continuousAt_id).div_const 2).mul
            ((continuousAt_const.sub continuousAt_id).log h2x)).continuousWithinAt
      · intro x hx
        rw [interior_Ico] at hx
        rw [(hg_deriv x hx).deriv]
        have hgt1 : 1 < (1 + x) / (1 - x) := (one_lt_div (by linarith [hx.2])).mpr (by linarith [hx.1])
        exact mul_pos (by norm_num) (Real.log_pos hgt1)
    have hgu_pos : 0 < g u := by
      have h0 : g 0 = 0 := by simp [g]
      rw [← h0]
      exact hg_strict ⟨le_rfl, zero_lt_one⟩ ⟨hu0.le, hu1⟩ hu0
    rw [hJ_expand]; simp only [g] at hgu_pos; linarith
  · -- Exact identity: `J(u, (1+u)/2) + D((1+u)/2 ‖ q) = (1 - u) D(1/2 ‖ q) + u log(1/q)`!
    rw [hJ_expand, binKL_half q hq0 hq_lt1]
    unfold binKL
    have h1 : Real.log (((1 + u) / 2) / q) = Real.log (1 + u) - Real.log 2 - Real.log q := by
      rw [Real.log_div hy_pos.ne' hq0.ne', Real.log_div (by linarith) (by norm_num)]
    have h2 : Real.log ((1 - (1 + u) / 2) / (1 - q)) = Real.log (1 - u) - Real.log 2 - Real.log (1 - q) := by
      rw [show 1 - (1 + u) / 2 = (1 - u) / 2 by ring,
        Real.log_div (by linarith : ((1 - u) / 2) ≠ 0) h1q.ne', Real.log_div h1u.ne' (by norm_num)]
    rw [h1, h2, Real.log_mul hq0.ne' h1q.ne', Real.log_inv]
    ring

/-- Piecewise-linear lower convex envelope `ℓ_q(r)` (Eq. `eq:ellq`). -/
def ell_q (q r : ℝ) : ℝ :=
  let d_half := binKL (1 / 2) q
  let r_max := Real.log q⁻¹
  if r ≤ d_half then 0
  else if r ≤ r_max then (Real.log 2 / (r_max - d_half)) * (r - d_half)
  else Real.log 2 + (r - r_max)

/-- Exact variational exponent `S(r)` of the binary disjoint-set null (Eq. `eq:disjoint-S`). -/
def S_disjoint (q r : ℝ) : ℝ :=
  sInf {v : ℝ | ∃ u ∈ Set.Ioc (0 : ℝ) 1,
    v = sSup {w : ℝ | ∃ y ∈ Set.Icc u 1, J_fn u y ≤ u * Real.log 2 ∧
      w = u * Real.log 2 - J_fn u y + max (r - binKL y q) 0}}

/-- **Theorem 7, Part 3 — Exact Gap 1 strict separation `H(r) < ℓ_q(r)` on `(d_{1/2}, r_max)`:**
For `q ∈ (0, 1/2)` and `r ∈ (d_{1/2}, r_max)`, the Hoeffding anti-divergence of `d_α = D_α(U ‖ Bern(q))`
satisfies `H(r) < ℓ_q(r)` strictly! -/
theorem theorem7_part3_gap1_strict {q r : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hr_lo : binKL (1 / 2) q < r) (hr_hi : r < Real.log q⁻¹) :
    let d_fn : ℝ → ℝ := fun α =>
      (α - 1)⁻¹ * Real.log ((1 / 2 : ℝ) ^ α * q ^ (1 - α) + (1 / 2 : ℝ) ^ α * (1 - q) ^ (1 - α))
    hoeffdingAntiDiv d_fn r < ell_q q r := by
  intro d_fn
  have h1q : 0 < 1 - q := by linarith
  have hq_lt1 : q < 1 := by linarith
  set d_half : ℝ := binKL (1 / 2) q
  set r_max : ℝ := Real.log q⁻¹
  have hgap_pos : 0 < r_max - d_half - Real.log 2 := by
    rw [show r_max - d_half - Real.log 2 = (1 / 2) * Real.log ((1 - q) / q) by
      simp only [r_max, d_half, binKL_half q hq0 hq_lt1, Real.log_mul hq0.ne' h1q.ne',
        Real.log_div h1q.ne' hq0.ne', Real.log_inv]; ring]
    exact mul_pos (by norm_num) (Real.log_pos ((one_lt_div hq0).mpr (by linarith)))
  have hd_lt_rmax : d_half < r_max := by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  -- Express `g_U(t) := t * d_fn(1/(1-t)) = -log 2 + t * r_max + (1 - t) * log(1 + (q / (1 - q))^{t / (1 - t)})`!
  let gU : ℝ → ℝ := fun t => -Real.log 2 + t * r_max + (1 - t) * Real.log (1 + (q / (1 - q)) ^ (t / (1 - t)))
  have hgU_eq : ∀ t ∈ Set.Ioo (0 : ℝ) 1, t * d_fn (1 / (1 - t)) = gU t := fun t ht => by
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have hα_sub : 1 / (1 - t) - 1 = t / (1 - t) := by field_simp [h1t.ne']; ring
    have h1_sub_α : 1 - 1 / (1 - t) = -(t / (1 - t)) := by field_simp [h1t.ne']; ring
    have h1 : t * (1 / (1 - t) - 1)⁻¹ = 1 - t := by rw [hα_sub]; field_simp [ht.1.ne', h1t.ne']
    simp only [d_fn, ← mul_assoc, h1]
    have harg : (1 / 2 : ℝ) ^ (1 / (1 - t)) * q ^ (1 - 1 / (1 - t)) +
        (1 / 2 : ℝ) ^ (1 / (1 - t)) * (1 - q) ^ (1 - 1 / (1 - t)) =
        (1 / 2 : ℝ) ^ (1 / (1 - t)) * q ^ (-(t / (1 - t))) * (1 + (q / (1 - q)) ^ (t / (1 - t))) := by
      rw [h1_sub_α, Real.div_rpow hq0.le h1q.le]
      have hq_cancel : q ^ (-(t / (1 - t))) * (q ^ (t / (1 - t)) / (1 - q) ^ (t / (1 - t))) = (1 - q) ^ (-(t / (1 - t))) := by
        rw [Real.rpow_neg hq0.le, Real.rpow_neg h1q.le]
        field_simp [(Real.rpow_pos_of_pos hq0 _).ne', (Real.rpow_pos_of_pos h1q _).ne']
      calc (1 / 2 : ℝ) ^ (1 / (1 - t)) * q ^ (-(t / (1 - t))) +
            (1 / 2 : ℝ) ^ (1 / (1 - t)) * (1 - q) ^ (-(t / (1 - t)))
          = (1 / 2 : ℝ) ^ (1 / (1 - t)) * q ^ (-(t / (1 - t))) +
            (1 / 2 : ℝ) ^ (1 / (1 - t)) * (q ^ (-(t / (1 - t))) * (q ^ (t / (1 - t)) / (1 - q) ^ (t / (1 - t)))) := by
              rw [hq_cancel]
        _ = (1 / 2 : ℝ) ^ (1 / (1 - t)) * q ^ (-(t / (1 - t))) * (1 + q ^ (t / (1 - t)) / (1 - q) ^ (t / (1 - t))) := by ring
    have hpos1 : 0 < (1 / 2 : ℝ) ^ (1 / (1 - t)) * q ^ (-(t / (1 - t))) :=
      mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos hq0 _)
    have hpos2 : 0 < 1 + (q / (1 - q)) ^ (t / (1 - t)) := by
      linarith [Real.rpow_pos_of_pos (div_pos hq0 h1q) (t / (1 - t))]
    rw [harg, Real.log_mul hpos1.ne' hpos2.ne',
      Real.log_mul (Real.rpow_pos_of_pos (by norm_num) _).ne' (Real.rpow_pos_of_pos hq0 _).ne',
      Real.log_rpow (by norm_num : (0 : ℝ) < 1 / 2), Real.log_rpow hq0]
    simp only [gU, r_max, one_div, Real.log_inv]
    field_simp [h1t.ne']
  -- Show `t * r - gU t < ell_q q r` strictly for ALL `t ∈ [0, 1]` (with continuous extension at 0, 1)!
  set τ : ℝ := (r - d_half) / (r_max - d_half)
  have hτ0 : 0 < τ := div_pos (sub_pos.mpr hr_lo) (sub_pos.mpr hd_lt_rmax)
  have hτ1 : τ < 1 := (div_lt_one (sub_pos.mpr hd_lt_rmax)).mpr (by linarith)
  have hell : ell_q q r = τ * Real.log 2 := by
    simp only [ell_q, not_le.mpr hr_lo, hr_hi.le, ↓reduceIte, τ, d_half, r_max]; ring
  have hr_eq : r = (1 - τ) * d_half + τ * r_max := by
    simp only [τ]; field_simp [(sub_pos.mpr hd_lt_rmax).ne']; ring
  -- Define continuous extension `f(t)` of `t * r - gU t` on `[0, 1]`!
  let f : ℝ → ℝ := fun t =>
    if t = 1 then r - r_max + Real.log 2
    else t * r - gU t
  have hf_lt : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t < ell_q q r := by
    intro t ⟨ht0, ht1⟩
    rw [hell]
    by_cases ht1' : t = 1
    · subst ht1'; simp only [f, ↓reduceIte, hr_eq]
      have : r - r_max + Real.log 2 - τ * Real.log 2 = -(1 - τ) * (r_max - d_half - Real.log 2) := by
        rw [hr_eq]; ring
      nlinarith
    · have ht_lt1 : t < 1 := lt_of_le_of_ne ht1 ht1'
      have h1t : 0 < 1 - t := sub_pos.mpr ht_lt1
      simp only [f, ht1', ↓reduceIte, gU]
      by_cases ht0' : t = 0
      · subst ht0'; simp only [zero_mul, sub_zero, zero_div, Real.rpow_zero, one_mul]
        rw [show (1 : ℝ) + 1 = 2 by norm_num]; linarith [mul_pos hτ0 (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
      · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht0')
        -- Show `gU t > max(t * d_half, t * r_max - log 2)` strictly!
        have hg1 : t * r_max - Real.log 2 < gU t := by
          simp only [gU]
          have hpos : 0 < (1 - t) * Real.log (1 + (q / (1 - q)) ^ (t / (1 - t))) :=
            mul_pos h1t (Real.log_pos (by linarith [Real.rpow_pos_of_pos (div_pos hq0 h1q) (t / (1 - t))]))
          linarith
        have hg2 : t * d_half < gU t := by
          -- By AM-GM strictly: `1 + a^s > 2 a^{s/2}` for `a = q/(1-q) ∈ (0, 1)` and `s = t/(1-t) > 0`!
          set a := q / (1 - q)
          have ha0 : 0 < a := div_pos hq0 h1q
          have ha1 : a < 1 := (div_lt_one h1q).mpr (by linarith)
          set s := t / (1 - t)
          have hs0 : 0 < s := div_pos ht_pos h1t
          have has_lt1 : a ^ (s / 2) < 1 := Real.rpow_lt_one ha0.le ha1 (by positivity)
          have hamgm : 2 * a ^ (s / 2) < 1 + a ^ s := by
            have hsq : 0 < (1 - a ^ (s / 2)) ^ 2 := sq_pos_of_pos (sub_pos.mpr has_lt1)
            have hpow : a ^ (s / 2) * a ^ (s / 2) = a ^ s := by
              rw [← Real.rpow_add ha0]; congr 1; ring
            nlinarith
          have hlog : Real.log 2 + (s / 2) * Real.log a < Real.log (1 + a ^ s) := by
            have h := Real.log_lt_log (by positivity) hamgm
            rwa [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos ha0 _).ne', Real.log_rpow ha0] at h
          have hmul := mul_lt_mul_of_pos_left hlog h1t
          have hident : -Real.log 2 + t * r_max + (1 - t) * (Real.log 2 + (s / 2) * Real.log a) = t * d_half := by
            simp only [s, a, r_max, d_half, binKL_half q hq0 hq_lt1, Real.log_mul hq0.ne' h1q.ne',
              Real.log_div hq0.ne' h1q.ne', Real.log_inv]
            field_simp [h1t.ne']; ring
          simp only [gU]; linarith
        -- Since `r = (1 - τ) d_half + τ r_max` and `gU t > (1 - τ)(t d_half) + τ (t r_max - log 2) = t r - τ log 2`:
        have hconv : (1 - τ) * (t * d_half) + τ * (t * r_max - Real.log 2) < gU t := by
          have h1 := mul_lt_mul_of_pos_left hg2 (sub_pos.mpr hτ1)
          have h2 := mul_lt_mul_of_pos_left hg1 hτ0
          linarith
        have hlhs : (1 - τ) * (t * d_half) + τ * (t * r_max - Real.log 2) = t * r - τ * Real.log 2 := by
          rw [hr_eq]; ring
        linarith
  -- `f` is continuous on the compact interval `[0, 1]`, so it attains its maximum `M < ell_q q r`!
  have hf_cont : ContinuousOn f (Set.Icc 0 1) := by
    intro t ht
    by_cases ht1' : t = 1
    · subst ht1'
      -- As `u → 1⁻`, `(1 - u) * log(1 + (q/(1-q))^{u/(1-u)}) → 0`!
      have hlim : Tendsto (fun u : ℝ => (1 - u) * Real.log (1 + (q / (1 - q)) ^ (u / (1 - u))))
          (nhdsWithin 1 (Set.Icc 0 1)) (nhds 0) := by
        refine squeeze_zero_norm' (a := fun u => (1 - u) * Real.log 2) ?_ ?_
        · filter_upwards [self_mem_nhdsWithin] with u hu
          have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
          have ha0 : 0 < q / (1 - q) := div_pos hq0 h1q
          have ha1 : q / (1 - q) ≤ 1 := (div_le_one h1q).mpr (by linarith)
          have hpow_le : (q / (1 - q)) ^ (u / (1 - u)) ≤ 1 :=
            Real.rpow_le_one ha0.le ha1 (div_nonneg hu.1 h1u)
          have hlog_nn : 0 ≤ Real.log (1 + (q / (1 - q)) ^ (u / (1 - u))) :=
            Real.log_nonneg (by linarith [Real.rpow_nonneg ha0.le (u / (1 - u))])
          have hlog_le : Real.log (1 + (q / (1 - q)) ^ (u / (1 - u))) ≤ Real.log 2 :=
            Real.log_le_log (by positivity) (by linarith)
          rw [Real.norm_of_nonneg (mul_nonneg h1u hlog_nn)]
          exact mul_le_mul_of_nonneg_left hlog_le h1u
        · have h : Tendsto (fun u : ℝ => (1 - u) * Real.log 2)
              (nhdsWithin 1 (Set.Icc 0 1)) (nhds ((1 - 1) * Real.log 2)) :=
            ((continuous_const (y := (1 : ℝ)).sub continuous_id).mul (continuous_const (y := Real.log 2))).continuousWithinAt
          simpa using h
      have htot : Tendsto (fun u : ℝ => u * r - (-Real.log 2 + u * r_max + (1 - u) * Real.log (1 + (q / (1 - q)) ^ (u / (1 - u)))))
          (nhdsWithin 1 (Set.Icc 0 1)) (nhds (r - r_max + Real.log 2)) := by
        have h_ur : Tendsto (fun u : ℝ => u * r) (nhdsWithin 1 (Set.Icc 0 1)) (nhds (1 * r)) :=
          (continuous_id.mul continuous_const).continuousWithinAt
        have h_urmax : Tendsto (fun u : ℝ => u * r_max) (nhdsWithin 1 (Set.Icc 0 1)) (nhds (1 * r_max)) :=
          (continuous_id.mul continuous_const).continuousWithinAt
        have hsub := h_ur.sub (((tendsto_const_nhds (x := -Real.log 2)).add h_urmax).add hlim)
        rwa [show 1 * r - (-Real.log 2 + 1 * r_max + 0) = r - r_max + Real.log 2 by ring] at hsub
      have hcongr : (fun u => u * r - (-Real.log 2 + u * r_max + (1 - u) * Real.log (1 + (q / (1 - q)) ^ (u / (1 - u))))) =ᶠ[nhdsWithin 1 (Set.Icc 0 1)] f := by
        filter_upwards [self_mem_nhdsWithin] with u _
        by_cases hu1 : u = 1
        · subst hu1; simp [f]; ring
        · simp [f, gU, hu1]
      rw [ContinuousWithinAt, show f 1 = r - r_max + Real.log 2 by simp [f]]
      exact htot.congr' hcongr
    · have ht_lt1 : t < 1 := lt_of_le_of_ne ht.2 ht1'
      have h1t : (1 : ℝ) - t ≠ 0 := (sub_pos.mpr ht_lt1).ne'
      have hcongr : f =ᶠ[nhds t] fun u => u * r - gU u := by
        filter_upwards [Iio_mem_nhds ht_lt1] with u hu
        simp [f, (Set.mem_Iio.mp hu).ne]
      refine (ContinuousAt.congr ?_ hcongr.symm).continuousWithinAt
      have hgU_cont : ContinuousAt gU t := by
        unfold gU
        refine (continuousAt_const.add (continuousAt_id.mul continuousAt_const)).add ?_
        refine (continuousAt_const.sub continuousAt_id).mul ?_
        have hpos : (1 : ℝ) + (q / (1 - q)) ^ (t / (1 - t)) ≠ 0 := by positivity
        refine ContinuousAt.log ?_ hpos
        exact continuousAt_const.add ((continuousAt_const.rpow (continuousAt_id.div (continuousAt_const.sub continuousAt_id) h1t)
          (Or.inl (div_pos hq0 h1q).ne')))
      exact (continuousAt_id.mul continuousAt_const).sub hgU_cont
  obtain ⟨t_max, ht_max_mem, ht_max_ge⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one) hf_cont
  have hle_max : hoeffdingAntiDiv d_fn r ≤ f t_max := by
    unfold hoeffdingAntiDiv
    refine csSup_le ?_ ?_
    · exact ⟨(1 / 2 : ℝ) * r - (1 / 2 : ℝ) * d_fn (1 / (1 - 1 / 2)), 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
    · rintro _ ⟨t, ht, rfl⟩
      dsimp only
      rw [hgU_eq t ht]
      have hft : f t = t * r - gU t := by simp [f, ht.2.ne]
      rw [← hft]
      exact ht_max_ge ⟨ht.1.le, ht.2.le⟩
  exact lt_of_le_of_lt hle_max (hf_lt t_max ht_max_mem)

/-- **Theorem 7, Part 3 — Exact Gap 2 strict separation `ℓ_q(r) < S(r)` on `(d_{1/2}, r_max)`:**
For `q ∈ (0, 1/2)` and `r ∈ (d_{1/2}, r_max)`, `ell_q q r < S_disjoint q r` strictly!
Combined with `theorem7_part3_gap1_strict`, this proves Eq. (`eq:dual-gap`):
`H(r) < ell_q(r) < S(r)` throughout `(d_{1/2}, r_max)`. -/
theorem theorem7_part3_gap2_strict {q r : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hr_lo : binKL (1 / 2) q < r) (hr_hi : r < Real.log q⁻¹) :
    ell_q q r < S_disjoint q r := by
  have h1q : 0 < 1 - q := by linarith
  have hq_lt1 : q < 1 := by linarith
  set d_half : ℝ := binKL (1 / 2) q
  set r_max : ℝ := Real.log q⁻¹
  have hgap_pos : 0 < r_max - d_half - Real.log 2 := by
    rw [show r_max - d_half - Real.log 2 = (1 / 2) * Real.log ((1 - q) / q) by
      simp only [r_max, d_half, binKL_half q hq0 hq_lt1, Real.log_mul hq0.ne' h1q.ne',
        Real.log_div h1q.ne' hq0.ne', Real.log_inv]; ring]
    exact mul_pos (by norm_num) (Real.log_pos ((one_lt_div hq0).mpr (by linarith)))
  have hlog_ratio : 0 < Real.log ((1 - q) / q) := Real.log_pos ((one_lt_div hq0).mpr (by linarith))
  have hd_lt_rmax : d_half < r_max := by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  set τ : ℝ := (r - d_half) / (r_max - d_half)
  have hτ0 : 0 < τ := div_pos (sub_pos.mpr hr_lo) (sub_pos.mpr hd_lt_rmax)
  have hτ1 : τ < 1 := (div_lt_one (sub_pos.mpr hd_lt_rmax)).mpr (by linarith)
  have hell : ell_q q r = τ * Real.log 2 := by
    simp only [ell_q, not_le.mpr hr_lo, hr_hi.le, ↓reduceIte, τ, d_half, r_max]; ring
  have hr_eq : r = (1 - τ) * d_half + τ * r_max := by
    simp only [τ]; field_simp [(sub_pos.mpr hd_lt_rmax).ne']; ring
  -- Use the 3-line lower bound `-Real.log 2 ≤ J_fn u y` for `BddAbove`!
  have hbinEnt_bounds : ∀ p ∈ Set.Icc (0 : ℝ) 1, 0 ≤ binEnt p ∧ binEnt p ≤ Real.log 2 := fun p hp => by
    constructor
    · unfold binEnt
      have ht1 : p * Real.log p ≤ 0 := by
        by_cases hp0 : p = 0
        · subst hp0; simp
        · exact mul_nonpos_of_nonneg_of_nonpos hp.1 (Real.log_nonpos hp.1 hp.2)
      have ht2 : (1 - p) * Real.log (1 - p) ≤ 0 := by
        by_cases hp1 : p = 1
        · subst hp1; simp
        · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hp.2) (Real.log_nonpos (sub_nonneg.mpr hp.2) (by linarith [hp.1]))
      linarith
    · have hkl := binKL_nonneg hp.1 hp.2 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      by_cases hp0 : p = 0
      · subst hp0; simp [binEnt_zero, (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le]
      · by_cases hp1 : p = 1
        · subst hp1; simp [binEnt_one, (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le]
        · have h1 := binKL_eq_sub_binEnt (lt_of_le_of_ne hp.1 (Ne.symm hp0)) (lt_of_le_of_ne hp.2 hp1)
            (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
          rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, one_div, Real.log_inv] at h1
          linarith
  have hinner_bdd : ∀ u ∈ Set.Ioc (0 : ℝ) 1,
      BddAbove {w : ℝ | ∃ y ∈ Set.Icc u 1, J_fn u y ≤ u * Real.log 2 ∧
        w = u * Real.log 2 - J_fn u y + max (r - binKL y q) 0} := fun u hu => by
    refine ⟨u * Real.log 2 + Real.log 2 + max r 0, ?_⟩
    rintro _ ⟨y, hy, _, rfl⟩
    have hy0 : 0 < y := lt_of_lt_of_le hu.1 hy.1
    have huy_mem : u / y ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg hu.1.le hy0.le, (div_le_one hy0).mpr hy.1⟩
    have hJu : 0 ≤ binEnt u := (hbinEnt_bounds u ⟨hu.1.le, hu.2⟩).1
    have hJuy : binEnt (u / y) ≤ Real.log 2 := (hbinEnt_bounds (u / y) huy_mem).2
    have hJ_lo : -Real.log 2 ≤ J_fn u y := by
      unfold J_fn; nlinarith [hy.2, (hbinEnt_bounds (u / y) huy_mem).1]
    have hkl_nn : 0 ≤ binKL y q := binKL_nonneg hy0.le hy.2 hq0 hq_lt1
    have hmax_le : max (r - binKL y q) 0 ≤ max r 0 := max_le_max (by linarith) le_rfl
    linarith
  -- Step 1: At `u = τ`, `y₀ = (1 + τ) / 2` has `J(τ, y₀) < τ log 2` and `∂_y (-J(τ, y) - D(y ‖ q))|_{y₀} = -log((1-q)/q) < 0`!
  set y₀ : ℝ := (1 + τ) / 2
  have hy₀_lo : τ < y₀ := by simp only [y₀]; linarith
  have hy₀_hi : y₀ < 1 := by simp only [y₀]; linarith
  obtain ⟨hJτ_lt, hJτ_id⟩ := theorem7_part3_exact_identity hq0 hq1 hτ0 hτ1
  let φ_τ : ℝ → ℝ := fun y => -J_fn τ y - binKL y q
  have hφ_deriv : HasDerivAt φ_τ (-Real.log ((1 - q) / q)) y₀ := by
    have h1y : 0 < 1 - y₀ := sub_pos.mpr hy₀_hi
    have hy0_pos : 0 < y₀ := lt_trans hτ0 hy₀_lo
    have hyτ : 0 < y₀ - τ := sub_pos.mpr hy₀_lo
    -- On a neighborhood of `y₀ ∈ (τ, 1)`, `φ_τ(y) = -binEnt τ - τ log τ + y log y - (y - τ) log(y - τ) - binKL y q`
    -- `= -binEnt τ - τ log τ - (y - τ) log(y - τ) + (1 - y) log(1 - y) + y log q + (1 - y) log(1 - q)` (wait: `+ y log y` cancels `- y log y`!).
    have hcongr : φ_τ =ᶠ[nhds y₀] fun y =>
        -binEnt τ - τ * Real.log τ - (y - τ) * Real.log (y - τ) - (1 - y) * Real.log (1 - y) +
          y * Real.log q + (1 - y) * Real.log (1 - q) := by
      filter_upwards [Ioo_mem_nhds hy₀_lo hy₀_hi] with y hy
      have hy_pos : 0 < y := lt_trans hτ0 hy.1
      have h1y' : 0 < 1 - y := sub_pos.mpr hy.2
      have hyτ' : 0 < y - τ := sub_pos.mpr hy.1
      have h1_sub : 1 - τ / y = (y - τ) / y := by field_simp [hy_pos.ne']
      unfold φ_τ J_fn binKL binEnt
      rw [h1_sub, Real.log_div hτ0.ne' hy_pos.ne', Real.log_div hyτ'.ne' hy_pos.ne',
        Real.log_div hy_pos.ne' hq0.ne', Real.log_div h1y'.ne' h1q.ne']
      have hm1 : y * (τ / y) = τ := mul_div_cancel₀ τ hy_pos.ne'
      have hm2 : y * ((y - τ) / y) = y - τ := mul_div_cancel₀ (y - τ) hy_pos.ne'
      calc -(-(τ * Real.log τ) - (1 - τ) * Real.log (1 - τ) -
              y * (-(τ / y * (Real.log τ - Real.log y)) - (y - τ) / y * (Real.log (y - τ) - Real.log y))) -
            (y * (Real.log y - Real.log q) + (1 - y) * (Real.log (1 - y) - Real.log (1 - q)))
          = -(-(τ * Real.log τ) - (1 - τ) * Real.log (1 - τ)) -
              (y * (τ / y)) * (Real.log τ - Real.log y) - (y * ((y - τ) / y)) * (Real.log (y - τ) - Real.log y) -
            (y * (Real.log y - Real.log q) + (1 - y) * (Real.log (1 - y) - Real.log (1 - q))) := by ring
        _ = -(-(τ * Real.log τ) - (1 - τ) * Real.log (1 - τ)) -
              τ * (Real.log τ - Real.log y) - (y - τ) * (Real.log (y - τ) - Real.log y) -
            (y * (Real.log y - Real.log q) + (1 - y) * (Real.log (1 - y) - Real.log (1 - q))) := by rw [hm1, hm2]
        _ = -(-(τ * Real.log τ) - (1 - τ) * Real.log (1 - τ)) - τ * Real.log τ - (y - τ) * Real.log (y - τ) -
              (1 - y) * Real.log (1 - y) + y * Real.log q + (1 - y) * Real.log (1 - q) := by ring
    refine HasDerivAt.congr_of_eventuallyEq ?_ hcongr
    have hd1 : HasDerivAt (fun y : ℝ => (y - τ) * Real.log (y - τ)) (Real.log (y₀ - τ) + 1) y₀ := by
      have ha : HasDerivAt (fun y : ℝ => y - τ) 1 y₀ := (hasDerivAt_id' y₀).sub_const τ
      have hb : HasDerivAt (fun y : ℝ => Real.log (y - τ)) (y₀ - τ)⁻¹ y₀ := by
        simpa using ha.log hyτ.ne'
      have h := ha.mul hb; convert h using 1; field_simp [hyτ.ne']
    have hd2 : HasDerivAt (fun y : ℝ => (1 - y) * Real.log (1 - y)) (-Real.log (1 - y₀) - 1) y₀ := by
      have ha : HasDerivAt (fun y : ℝ => 1 - y) (-1) y₀ := (hasDerivAt_id' y₀).const_sub (1 : ℝ)
      have hb : HasDerivAt (fun y : ℝ => Real.log (1 - y)) (-(1 - y₀)⁻¹) y₀ := by
        have := ha.log h1y.ne'; convert this using 1; ring
      have h := ha.mul hb; convert h using 1; field_simp [h1y.ne']; ring
    have hd3 : HasDerivAt (fun y : ℝ => y * Real.log q) (Real.log q) y₀ := by
      simpa using (hasDerivAt_id' y₀).mul_const (Real.log q)
    have hd4 : HasDerivAt (fun y : ℝ => (1 - y) * Real.log (1 - q)) (-Real.log (1 - q)) y₀ := by
      have := ((hasDerivAt_id' y₀).const_sub (1 : ℝ)).mul_const (Real.log (1 - q))
      convert this using 1; ring
    have htot := (((((hasDerivAt_const y₀ (-binEnt τ - τ * Real.log τ)).sub hd1).sub hd2).add hd3).add hd4)
    convert htot using 1
    have hmatch : y₀ - τ = 1 - y₀ := by simp only [y₀]; ring
    rw [hmatch, Real.log_div h1q.ne' hq0.ne']; ring
  -- Since `φ_τ'(y₀) < 0` and `J(τ, y₀) < τ log 2`, pick `y' ∈ (τ, y₀)` with `J(τ, y') < τ log 2` and `φ_τ(y') > φ_τ(y₀) = -r`!
  have hJ_cont_y : ContinuousAt (fun y => J_fn τ y) y₀ := by
    unfold J_fn binEnt
    have hy0_pos : 0 < y₀ := lt_trans hτ0 hy₀_lo
    have hτy0_ne : τ / y₀ ≠ 0 := (div_pos hτ0 hy0_pos).ne'
    have h1τy0_ne : 1 - τ / y₀ ≠ 0 := (sub_pos.mpr ((div_lt_one hy0_pos).mpr hy₀_lo)).ne'
    refine continuousAt_const.sub (continuousAt_id.mul ?_)
    have hdiv : ContinuousAt (fun y : ℝ => τ / y) y₀ := continuousAt_const.div continuousAt_id hy0_pos.ne'
    exact ((hdiv.mul (hdiv.log hτy0_ne)).neg).sub ((continuousAt_const.sub hdiv).mul ((continuousAt_const.sub hdiv).log h1τy0_ne))
  have hφ_slope : Tendsto (fun y => (φ_τ y - φ_τ y₀) / (y - y₀)) (nhdsWithin y₀ (Set.Iio y₀)) (nhds (-Real.log ((1 - q) / q))) := by
    have h1 := (hasDerivAt_iff_tendsto_slope.mp hφ_deriv).mono_left
      (nhdsWithin_mono y₀ (fun y (hy : y ∈ Set.Iio y₀) => (ne_of_lt hy : y ∈ ({y₀}ᶜ : Set ℝ))))
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y _
    simp [slope, vsub_eq_sub, smul_eq_mul, div_eq_inv_mul]
  have hev_φ : ∀ᶠ y in nhdsWithin y₀ (Set.Iio y₀), φ_τ y₀ < φ_τ y := by
    have hlt := hφ_slope.eventually (gt_mem_nhds (neg_lt_zero.mpr hlog_ratio))
    filter_upwards [hlt, self_mem_nhdsWithin] with y hy hy_lt
    have hneg : y - y₀ < 0 := sub_neg.mpr hy_lt
    have h1 := mul_pos_of_neg_of_neg hy hneg
    rwa [div_mul_cancel₀ _ hneg.ne, sub_pos] at h1
  have hev_J : ∀ᶠ y in nhdsWithin y₀ (Set.Iio y₀), J_fn τ y < τ * Real.log 2 :=
    (hJ_cont_y.tendsto.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hJτ_lt)
  have hev_gt : ∀ᶠ y in nhdsWithin y₀ (Set.Iio y₀), τ < y :=
    nhdsWithin_le_nhds (Ioi_mem_nhds hy₀_lo)
  obtain ⟨y', ⟨hy'_φ, hy'_J⟩, ⟨hy'_gt, hy'_lt⟩⟩ :=
    ((hev_φ.and hev_J).and (hev_gt.and self_mem_nhdsWithin)).exists
  have hy'_pos : 0 < y' := lt_trans hτ0 hy'_gt
  have hy'_lt1 : y' < 1 := lt_trans hy'_lt hy₀_hi
  set ε : ℝ := r - J_fn τ y' - binKL y' q
  have hε_pos : 0 < ε := by
    have hφ0 : φ_τ y₀ = -r := by
      simp only [φ_τ, y₀]; linarith [hJτ_id, hr_eq]
    simp only [ε, φ_τ] at hy'_φ hφ0 ⊢; linarith
  -- By continuity of `u ↦ J_fn u y' - u * log 2` and `u ↦ u * log 2 - J_fn u y' + (r - binKL y' q)` at `u = τ`,
  -- pick `δ > 0` such that on `[τ - δ, τ + δ] ⊆ (0, y')`, `J_fn u y' ≤ u * log 2` and `u * log 2 - J_fn u y' + (r - binKL y' q) ≥ τ * log 2 + ε / 2`!
  have hJ_cont_u : ContinuousAt (fun u => J_fn u y') τ := by
    unfold J_fn binEnt
    have hτy' : τ / y' ≠ 0 := (div_pos hτ0 hy'_pos).ne'
    have h1τy' : 1 - τ / y' ≠ 0 := (sub_pos.mpr ((div_lt_one hy'_pos).mpr hy'_gt)).ne'
    have h1 : ContinuousAt (fun u : ℝ => -(u * Real.log u) - (1 - u) * Real.log (1 - u)) τ :=
      ((continuousAt_id.mul (continuousAt_id.log hτ0.ne')).neg).sub
        ((continuousAt_const.sub continuousAt_id).mul ((continuousAt_const.sub continuousAt_id).log (sub_pos.mpr hτ1).ne'))
    have hdiv : ContinuousAt (fun u : ℝ => u / y') τ := continuousAt_id.div continuousAt_const hy'_pos.ne'
    have h2 : ContinuousAt (fun u : ℝ => y' * (-(u / y' * Real.log (u / y')) - (1 - u / y') * Real.log (1 - u / y'))) τ :=
      continuousAt_const.mul (((hdiv.mul (hdiv.log hτy')).neg).sub
        ((continuousAt_const.sub hdiv).mul ((continuousAt_const.sub hdiv).log h1τy')))
    exact h1.sub h2
  have hev_u1 : ∀ᶠ u in nhds τ, J_fn u y' < u * Real.log 2 :=
    ((hJ_cont_u.sub (continuousAt_id.mul continuousAt_const)).eventually (gt_mem_nhds (sub_neg.mpr hy'_J))).mono
      fun u hu => sub_neg.mp hu
  have hev_u2 : ∀ᶠ u in nhds τ, τ * Real.log 2 + ε / 2 < u * Real.log 2 - J_fn u y' + (r - binKL y' q) := by
    have hcont : ContinuousAt (fun u => u * Real.log 2 - J_fn u y' + (r - binKL y' q)) τ :=
      ((continuousAt_id.mul continuousAt_const).sub hJ_cont_u).add continuousAt_const
    have hval : τ * Real.log 2 + ε / 2 < τ * Real.log 2 - J_fn τ y' + (r - binKL y' q) := by
      simp only [ε]; linarith
    exact hcont.eventually (lt_mem_nhds hval)
  have hev_u3 : ∀ᶠ u in nhds τ, u < y' := Iio_mem_nhds hy'_gt
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff.mp ((hev_u1.and hev_u2).and hev_u3)
  -- Uniform lower bound `F(u) ≥ τ * log 2 + η₀` for ALL `u ∈ (0, 1]`!
  set η₀ : ℝ := min (ε / 2) (min (δ * Real.log 2) ((δ / 2) * Real.log ((1 - q) / q)))
  have hη₀_pos : 0 < η₀ := lt_min (by linarith) (lt_min (mul_pos hδ_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2)))
    (mul_pos (by linarith) hlog_ratio))
  have hF_ge : ∀ u ∈ Set.Ioc (0 : ℝ) 1,
      τ * Real.log 2 + η₀ ≤ sSup {w : ℝ | ∃ y ∈ Set.Icc u 1, J_fn u y ≤ u * Real.log 2 ∧
        w = u * Real.log 2 - J_fn u y + max (r - binKL y q) 0} := by
    intro u hu
    by_cases hdist : |u - τ| < δ
    · have hmem := hδ_ball (by rwa [Real.dist_eq])
      have hw_mem : u * Real.log 2 - J_fn u y' + max (r - binKL y' q) 0 ∈
          {w : ℝ | ∃ y ∈ Set.Icc u 1, J_fn u y ≤ u * Real.log 2 ∧
            w = u * Real.log 2 - J_fn u y + max (r - binKL y q) 0} :=
        ⟨y', ⟨hmem.2.le, hy'_lt1.le⟩, hmem.1.1.le, rfl⟩
      have h1 := le_csSup (hinner_bdd u hu) hw_mem
      have h2 : r - binKL y' q ≤ max (r - binKL y' q) 0 := le_max_left _ _
      have h3 : η₀ ≤ ε / 2 := min_le_left _ _
      linarith [hmem.1.2]
    · push_neg at hdist
      rcases le_or_gt τ u with hτu | huτ
      · -- `u ≥ τ + δ`: test `y = 1` (`J(u, 1) = 0 ≤ u log 2`)!
        have hu_ge : τ + δ ≤ u := by rw [abs_of_nonneg (sub_nonneg.mpr hτu)] at hdist; linarith
        have hJ1 : J_fn u 1 = 0 := by simp [J_fn]
        have hw_mem : u * Real.log 2 - J_fn u 1 + max (r - binKL 1 q) 0 ∈
            {w : ℝ | ∃ y ∈ Set.Icc u 1, J_fn u y ≤ u * Real.log 2 ∧
              w = u * Real.log 2 - J_fn u y + max (r - binKL y q) 0} :=
          ⟨1, ⟨hu.2, le_rfl⟩, by rw [hJ1]; exact mul_nonneg hu.1.le (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le, rfl⟩
        have h1 := le_csSup (hinner_bdd u hu) hw_mem
        rw [hJ1, sub_zero] at h1
        have h2 : 0 ≤ max (r - binKL 1 q) 0 := le_max_right _ _
        have h3 : η₀ ≤ δ * Real.log 2 := le_trans (min_le_right _ _) (min_le_left _ _)
        have h4 : (τ + δ) * Real.log 2 ≤ u * Real.log 2 :=
          mul_le_mul_of_nonneg_right hu_ge (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
        linarith
      · -- `u ≤ τ - δ`: test `y = (1 + u) / 2` using `theorem7_part3_exact_identity`!
        have hu_le : u ≤ τ - δ := by rw [abs_of_neg (sub_neg.mpr huτ)] at hdist; linarith
        have hu1 : u < 1 := lt_trans huτ hτ1
        obtain ⟨hJu_lt, hJu_id⟩ := theorem7_part3_exact_identity hq0 hq1 hu.1 hu1
        have hw_mem : u * Real.log 2 - J_fn u ((1 + u) / 2) + max (r - binKL ((1 + u) / 2) q) 0 ∈
            {w : ℝ | ∃ y ∈ Set.Icc u 1, J_fn u y ≤ u * Real.log 2 ∧
              w = u * Real.log 2 - J_fn u y + max (r - binKL y q) 0} :=
          ⟨(1 + u) / 2, ⟨by linarith, by linarith⟩, hJu_lt.le, rfl⟩
        have h1 := le_csSup (hinner_bdd u hu) hw_mem
        have h2 : r - binKL ((1 + u) / 2) q ≤ max (r - binKL ((1 + u) / 2) q) 0 := le_max_left _ _
        have h3 : u * Real.log 2 - J_fn u ((1 + u) / 2) + (r - binKL ((1 + u) / 2) q) =
            τ * Real.log 2 + (τ - u) * ((1 / 2) * Real.log ((1 - q) / q)) := by
          have hdiff : r_max - d_half - Real.log 2 = (1 / 2) * Real.log ((1 - q) / q) := by
            simp only [r_max, d_half, binKL_half q hq0 hq_lt1, Real.log_mul hq0.ne' h1q.ne',
              Real.log_div h1q.ne' hq0.ne', Real.log_inv]; ring
          rw [← hdiff, hr_eq]
          linear_combination -hJu_id
        have h4 : η₀ ≤ (δ / 2) * Real.log ((1 - q) / q) := le_trans (min_le_right _ _) (min_le_right _ _)
        have h5 : (δ / 2) * Real.log ((1 - q) / q) ≤ (τ - u) * ((1 / 2) * Real.log ((1 - q) / q)) := by
          nlinarith
        linarith
  -- Take `sInf` over `u ∈ (0, 1]`!
  have hS_ge : τ * Real.log 2 + η₀ ≤ S_disjoint q r := by
    unfold S_disjoint
    refine le_csInf ?_ ?_
    · exact ⟨_, 1, ⟨zero_lt_one, le_rfl⟩, rfl⟩
    · rintro _ ⟨u, hu, rfl⟩
      exact hF_ge u hu
  rw [hell]; linarith

/-- **Theorem 7, Part 3 — Support-rigidity lower bound for `Δ_sep(A)` and `Δ_sep(A^{rel})`:**
If `τ` is a convex combination of product laws `P₁ ⊗ ⋯ ⊗ P_m ⊗ R` where every factor lies in
`SingleSetNull`, and `supp(τ) ⊆ {wt = j} ∪ {1^N}` with `N - n₀ > j` (and `r₀ < n₀`), then
`τ = δ_{1^N}`! Consequently `D_max(τ ‖ (1 - w_N) U_{N, j} + w_N δ_{1^N}) = log(1 / w_N)`. -/
theorem theorem7_part3_support_rigidity {N n₀ m r₀ j : ℕ}
    (hN : N = m * n₀ + r₀) (hr₀ : r₀ < n₀) (hgap : j + n₀ < N)
    {τ : (Fin N → Bool) → ℝ} (hτ_simp : τ ∈ ClassSimplex N)
    -- `τ` is a product law `P₁ ⊗ ⋯ ⊗ P_m ⊗ R` (each factor in `SingleSetNull`):
    (P_blk : Fin m → (Fin n₀ → Bool) → ℝ) (R_rem : (Fin r₀ → Bool) → ℝ)
    (hP : ∀ b, P_blk b ∈ SingleSetNull n₀) (hR : R_rem ∈ SingleSetNull r₀)
    (hτ_prod : ∀ x : Fin N → Bool,
      τ x = (∏ b : Fin m, P_blk b (fun i => x ⟨b.val * n₀ + i.val, by nlinarith [b.isLt, i.isLt]⟩)) *
            R_rem (fun i => x ⟨m * n₀ + i.val, by omega⟩))
    (hsupp : ∀ x : Fin N → Bool, τ x > 0 → hammingWt x = j ∨ x = fun _ => true) :
    τ = allOnesDist N := by
  -- Every factor places positive mass on its all-ones string: `P_blk b (1^{n₀}) ≥ 2^{-n₀} > 0`, `R_rem (1^{r₀}) ≥ 2^{-r₀} > 0`!
  have hP_all1 : ∀ b : Fin m, 0 < P_blk b (fun _ => true) := fun b => by
    have hK := (hP b).2 Finset.univ
    have hfilt : (Finset.univ.filter fun y : Fin n₀ → Bool => isAllOnesOn Finset.univ y) = {fun _ => true} := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, isAllOnesOn]
      constructor
      · intro h; ext i; exact h i trivial
      · rintro rfl i _; rfl
    rw [hfilt, Finset.sum_singleton] at hK
    exact lt_of_lt_of_le (by positivity) hK
  have hR_all1 : 0 < R_rem (fun _ => true) := by
    have hK := hR.2 Finset.univ
    have hfilt : (Finset.univ.filter fun y : Fin r₀ → Bool => isAllOnesOn Finset.univ y) = {fun _ => true} := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, isAllOnesOn]
      constructor
      · intro h; ext i; exact h i trivial
      · rintro rfl i _; rfl
    rw [hfilt, Finset.sum_singleton] at hK
    exact lt_of_lt_of_le (by positivity) hK
  -- Step 1: Every block `b` must have `P_blk b y = 0` for all `y ≠ 1^{n₀}`!
  have hP_zero : ∀ (b : Fin m) (y : Fin n₀ → Bool), y ≠ (fun _ => true) → P_blk b y = 0 := by
    intro b y hy
    by_contra hne0
    have hy_pos : 0 < P_blk b y := lt_of_le_of_ne ((hP b).1.1 y) (Ne.symm hne0)
    -- Construct `x : Fin N → Bool` equal to `y` on block `b` and `true` everywhere else!
    let x : Fin N → Bool := fun k =>
      if h : b.val * n₀ ≤ k.val ∧ k.val < (b.val + 1) * n₀ then
        y ⟨k.val - b.val * n₀, by have h2 := h.2; rw [add_mul, one_mul] at h2; omega⟩
      else true
    have hx_pos : 0 < τ x := by
      rw [hτ_prod x]
      refine mul_pos (Finset.prod_pos fun b' _ => ?_) ?_
      · by_cases hbb : b' = b
        · subst hbb
          have heq : (fun i : Fin n₀ => x ⟨b'.val * n₀ + i.val, by nlinarith [b'.isLt, i.isLt]⟩) = y := by
            ext i; simp only [x]
            have hcond : b'.val * n₀ ≤ b'.val * n₀ + i.val ∧ b'.val * n₀ + i.val < (b'.val + 1) * n₀ := by
              constructor <;> [omega; nlinarith [i.isLt]]
            simp [hcond]
          rw [heq]; exact hy_pos
        · have heq : (fun i : Fin n₀ => x ⟨b'.val * n₀ + i.val, by nlinarith [b'.isLt, i.isLt]⟩) = fun _ => true := by
            ext i; simp only [x]
            have hcond : ¬(b.val * n₀ ≤ b'.val * n₀ + i.val ∧ b'.val * n₀ + i.val < (b.val + 1) * n₀) := by
              rintro ⟨h1, h2⟩; apply hbb; apply Fin.ext
              rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hbb) with hlt | hgt
              · have : (b'.val + 1) * n₀ ≤ b.val * n₀ := Nat.mul_le_mul_right n₀ hlt
                nlinarith [i.isLt]
              · have : (b.val + 1) * n₀ ≤ b'.val * n₀ := Nat.mul_le_mul_right n₀ hgt
                nlinarith [i.isLt]
            simp [hcond]
          rw [heq]; exact hP_all1 b'
      · have heq : (fun i : Fin r₀ => x ⟨m * n₀ + i.val, by omega⟩) = fun _ => true := by
          ext i; simp only [x]
          have hcond : ¬(b.val * n₀ ≤ m * n₀ + i.val ∧ m * n₀ + i.val < (b.val + 1) * n₀) := by
            rintro ⟨_, h2⟩
            have : (b.val + 1) * n₀ ≤ m * n₀ := Nat.mul_le_mul_right n₀ b.isLt
            omega
          simp [hcond]
        rw [heq]; exact hR_all1
    -- `x ≠ 1^N` (since `y ≠ 1^{n₀}`) AND `hammingWt x ≥ N - n₀ > j`!
    have hx_ne : x ≠ fun _ => true := by
      intro h; apply hy; ext i
      have hi := congrFun h ⟨b.val * n₀ + i.val, by nlinarith [b.isLt, i.isLt]⟩
      have hcond : b.val * n₀ ≤ b.val * n₀ + i.val ∧ b.val * n₀ + i.val < (b.val + 1) * n₀ := by
        constructor <;> [omega; nlinarith [i.isLt]]
      simpa [x, hcond] using hi
    have hwt_ge : N - n₀ ≤ hammingWt x := by
      -- At most `n₀` coordinates (those in block `b`) can be `false`!
      have hfalse_le : (Finset.univ.filter fun k : Fin N => x k ≠ true).card ≤ n₀ := by
        have hsub : (Finset.univ.filter fun k : Fin N => x k ≠ true) ⊆
            Finset.univ.image (fun i : Fin n₀ => (⟨b.val * n₀ + i.val, by nlinarith [b.isLt, i.isLt]⟩ : Fin N)) := by
          intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          have hcond : b.val * n₀ ≤ k.val ∧ k.val < (b.val + 1) * n₀ := by
            by_contra hnc; exact hk (by simp [x, hnc])
          refine Finset.mem_image.mpr ⟨⟨k.val - b.val * n₀, by have h2 := hcond.2; rw [add_mul, one_mul] at h2; omega⟩,
            Finset.mem_univ _, ?_⟩
          exact Fin.ext (Nat.add_sub_of_le hcond.1)
        calc (Finset.univ.filter fun k : Fin N => x k ≠ true).card
            ≤ (Finset.univ.image (fun i : Fin n₀ => (⟨b.val * n₀ + i.val, by nlinarith [b.isLt, i.isLt]⟩ : Fin N))).card :=
              Finset.card_le_card hsub
          _ ≤ Finset.univ.card := Finset.card_image_le
          _ = n₀ := by simp
      have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N))) (p := fun k => x k = true)
      simp only [Finset.card_univ, Fintype.card_fin] at hsum
      have hne_eq : (Finset.univ.filter fun k : Fin N => x k ≠ true) =
          Finset.univ.filter (fun k : Fin N => ¬(x k = true)) := rfl
      rw [hne_eq] at hfalse_le
      unfold hammingWt; omega
    rcases hsupp x hx_pos with hwt | hall
    · omega
    · exact hx_ne hall
  -- Step 2: Similarly `R_rem y = 0` for all `y ≠ 1^{r₀}`!
  have hR_zero : ∀ y : Fin r₀ → Bool, y ≠ (fun _ => true) → R_rem y = 0 := by
    intro y hy
    by_contra hne0
    have hy_pos : 0 < R_rem y := lt_of_le_of_ne (hR.1.1 y) (Ne.symm hne0)
    let x : Fin N → Bool := fun k =>
      if h : m * n₀ ≤ k.val then y ⟨k.val - m * n₀, by omega⟩ else true
    have hx_pos : 0 < τ x := by
      rw [hτ_prod x]
      refine mul_pos (Finset.prod_pos fun b' _ => ?_) ?_
      · have heq : (fun i : Fin n₀ => x ⟨b'.val * n₀ + i.val, by nlinarith [b'.isLt, i.isLt]⟩) = fun _ => true := by
          ext i; simp only [x]
          have hlt : b'.val * n₀ + i.val < m * n₀ := by
            have : (b'.val + 1) * n₀ ≤ m * n₀ := Nat.mul_le_mul_right n₀ b'.isLt
            nlinarith [i.isLt]
          simp [not_le.mpr hlt]
        rw [heq]; exact hP_all1 b'
      · have heq : (fun i : Fin r₀ => x ⟨m * n₀ + i.val, by omega⟩) = y := by
          ext i; simp [x]
        rw [heq]; exact hy_pos
    have hx_ne : x ≠ fun _ => true := by
      intro h; apply hy; ext i
      have hi := congrFun h ⟨m * n₀ + i.val, by omega⟩
      simpa [x] using hi
    have hwt_ge : N - r₀ ≤ hammingWt x := by
      have hfalse_le : (Finset.univ.filter fun k : Fin N => x k ≠ true).card ≤ r₀ := by
        have hsub : (Finset.univ.filter fun k : Fin N => x k ≠ true) ⊆
            Finset.univ.image (fun i : Fin r₀ => (⟨m * n₀ + i.val, by omega⟩ : Fin N)) := by
          intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          have hcond : m * n₀ ≤ k.val := by by_contra hnc; exact hk (by simp [x, hnc])
          refine Finset.mem_image.mpr ⟨⟨k.val - m * n₀, by have := k.isLt; omega⟩, Finset.mem_univ _, Fin.ext (Nat.add_sub_of_le hcond)⟩
        calc (Finset.univ.filter fun k : Fin N => x k ≠ true).card
            ≤ (Finset.univ.image (fun i : Fin r₀ => (⟨m * n₀ + i.val, by omega⟩ : Fin N))).card := Finset.card_le_card hsub
          _ ≤ Finset.univ.card := Finset.card_image_le
          _ = r₀ := by simp
      have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N))) (p := fun k => x k = true)
      simp only [Finset.card_univ, Fintype.card_fin] at hsum
      have hne_eq : (Finset.univ.filter fun k : Fin N => x k ≠ true) =
          Finset.univ.filter (fun k : Fin N => ¬(x k = true)) := rfl
      rw [hne_eq] at hfalse_le
      unfold hammingWt; omega
    rcases hsupp x hx_pos with hwt | hall
    · omega
    · exact hx_ne hall
  -- Step 3: Conclude `τ x = 0` for all `x ≠ 1^N`, hence `τ = allOnesDist N`!
  have hτ_zero : ∀ x : Fin N → Bool, x ≠ (fun _ => true) → τ x = 0 := by
    intro x hx
    rw [hτ_prod x]
    have hex : ∃ k : Fin N, x k ≠ true := by
      by_contra hall; push_neg at hall; exact hx (funext hall)
    obtain ⟨k, hk⟩ := hex
    by_cases hkm : k.val < m * n₀
    · let b : Fin m := ⟨k.val / n₀, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
      have hne : (fun i : Fin n₀ => x ⟨b.val * n₀ + i.val, by nlinarith [b.isLt, i.isLt]⟩) ≠ fun _ => true := by
        intro h
        have hn0 : 0 < n₀ := by omega
        have hi := congrFun h ⟨k.val % n₀, Nat.mod_lt k.val hn0⟩
        have hidx : b.val * n₀ + k.val % n₀ = k.val := by
          dsimp only [b]; rw [mul_comm]; exact Nat.div_add_mod k.val n₀
        have : x k = true := by convert hi using 2; exact Fin.ext hidx.symm
        exact hk this
      rw [Finset.prod_eq_zero (Finset.mem_univ b) (hP_zero b _ hne), zero_mul]
    · have hne : (fun i : Fin r₀ => x ⟨m * n₀ + i.val, by omega⟩) ≠ fun _ => true := by
        intro h
        have hi := congrFun h ⟨k.val - m * n₀, by have := k.isLt; omega⟩
        have : x k = true := by convert hi using 2; exact Fin.ext (Nat.add_sub_of_le (not_lt.mp hkm)).symm
        exact hk this
      rw [hR_zero _ hne, mul_zero]
  ext x
  by_cases hx : x = fun _ => true
  · subst hx
    have hsum := hτ_simp.2
    rw [Finset.sum_eq_single (fun _ : Fin N => true) (fun y _ hy => hτ_zero y hy)
      (fun h => absurd (Finset.mem_univ _) h)] at hsum
    simp [allOnesDist, hsum]
  · simp [allOnesDist, hx, hτ_zero x hx]

/-! ### 4. Theorem 7, Part 3(a): Polar Tensor-Stability of `DisjointNull n` -/

/-- Classical positive polar `A^∘ = { ω ≥ 0 : ∀ P ∈ A, ⟨ω, P⟩ ≤ 1 }` on `{0, 1}^n`. -/
def classPosPolar {n : ℕ} (A : Set ((Fin n → Bool) → ℝ)) : Set ((Fin n → Bool) → ℝ) :=
  { ω | (∀ x, 0 ≤ ω x) ∧ ∀ P ∈ A, ∑ x : Fin n → Bool, ω x * P x ≤ 1 }

/-- Product of two classical vectors `f` on `{0, 1}^n` and `g` on `{0, 1}^m`. -/
def classProd {n m : ℕ} (f : (Fin n → Bool) → ℝ) (g : (Fin m → Bool) → ℝ) :
    (Fin (n + m) → Bool) → ℝ :=
  fun x => f (fun i => x (Fin.castAdd m i)) * g (fun j => x (Fin.natAdd n j))

/-- Valid disjoint family of nonempty subsets of `Fin n`. -/
def IsValidDisjFam {n : ℕ} (D : Finset (Finset (Fin n))) : Prop :=
  (∀ S ∈ D, S.Nonempty) ∧ Set.Pairwise (D : Set (Finset (Fin n))) Disjoint

/-- Normalized disjoint-event indicator vector
`v_D(x) = 1{∀ S ∈ D, ¬ isAllOnesOn S x} / ∏_{S ∈ D} (1 - 2^{-|S|})`. -/
def disjointEventVec {n : ℕ} (D : Finset (Finset (Fin n))) (x : Fin n → Bool) : ℝ :=
  if ∀ S ∈ D, ¬ isAllOnesOn S x then
    (∏ S ∈ D, (1 - (2 : ℝ)⁻¹ ^ S.card))⁻¹
  else 0

lemma disjointEventVec_denom_pos {n : ℕ} {D : Finset (Finset (Fin n))} (hD : IsValidDisjFam D) :
    0 < ∏ S ∈ D, (1 - (2 : ℝ)⁻¹ ^ S.card) := by
  refine Finset.prod_pos fun S hS => ?_
  have hcard : 1 ≤ S.card := Finset.card_pos.mpr (hD.1 S hS)
  have hle : (2 : ℝ)⁻¹ ^ S.card ≤ 1 / 2 := by
    calc (2 : ℝ)⁻¹ ^ S.card ≤ (2 : ℝ)⁻¹ ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hcard
      _ = 1 / 2 := by norm_num
  linarith

lemma disjointEventVec_nonneg {n : ℕ} {D : Finset (Finset (Fin n))} (hD : IsValidDisjFam D)
    (x : Fin n → Bool) : 0 ≤ disjointEventVec D x := by
  unfold disjointEventVec
  split_ifs
  · exact inv_nonneg.mpr (disjointEventVec_denom_pos hD).le
  · exact le_rfl

lemma disjointEventVec_mem_classPosPolar {n : ℕ} {D : Finset (Finset (Fin n))} (hD : IsValidDisjFam D) :
    disjointEventVec D ∈ classPosPolar (DisjointNull n) := by
  refine ⟨disjointEventVec_nonneg hD, fun P hP => ?_⟩
  have hden := disjointEventVec_denom_pos hD
  have hsum : ∑ x : Fin n → Bool, disjointEventVec D x * P x =
      (∏ S ∈ D, (1 - (2 : ℝ)⁻¹ ^ S.card))⁻¹ * probNoAllOnes D P := by
    unfold disjointEventVec probNoAllOnes
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
  rw [hsum, ← div_eq_inv_mul, div_le_one hden]
  exact hP.2 D hD.1 hD.2

/-- Exact LP/Hahn–Banach characterization of `classPosPolar (DisjointNull n)`:
`ω ∈ classPosPolar (DisjointNull n)` iff `ω ≥ 0` and `ω` is pointwise dominated by a convex
combination of normalized disjoint-event indicators `disjointEventVec D` (`IsValidDisjFam D`). -/
theorem DisjointNull_polar_char (n : ℕ) (ω : (Fin n → Bool) → ℝ) :
    ω ∈ classPosPolar (DisjointNull n) ↔
      (∀ x, 0 ≤ ω x) ∧
      ∃ y ∈ convexHull ℝ { v | ∃ D : Finset (Finset (Fin n)), IsValidDisjFam D ∧ v = disjointEventVec D },
        ∀ x, ω x ≤ y x := by
  let G : Set ((Fin n → Bool) → ℝ) :=
    { v | ∃ D : Finset (Finset (Fin n)), IsValidDisjFam D ∧ v = disjointEventVec D }
  let K : Set ((Fin n → Bool) → ℝ) := convexHull ℝ G
  let C : Set ((Fin n → Bool) → ℝ) := { z | ∃ y ∈ K, ∀ x, z x ≤ y x }
  have hG_fin : G.Finite := by
    have hsub : G ⊆ Set.range (disjointEventVec (n := n)) := by
      rintro v ⟨D, _, rfl⟩; exact ⟨D, rfl⟩
    exact (Set.finite_range _).subset hsub
  have hK_comp : IsCompact K := hG_fin.isCompact_convexHull (𝕜 := ℝ)
  have hK_conv : Convex ℝ K := convex_convexHull ℝ G
  have hC_conv : Convex ℝ C := by
    rintro z₁ ⟨y₁, hy₁, h1⟩ z₂ ⟨y₂, hy₂, h2⟩ a b ha hb hab
    refine ⟨a • y₁ + b • y₂, hK_conv hy₁ hy₂ ha hb hab, fun x => ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (h1 x) ha) (mul_le_mul_of_nonneg_left (h2 x) hb)
  have hC_closed : IsClosed C := by
    rw [← isSeqClosed_iff_isClosed]
    intro z_seq z hz_mem hz_tend
    choose y_seq hy_mem hzy using hz_mem
    obtain ⟨y, hyK, φ, hφ_mono, hy_tend⟩ := hK_comp.tendsto_subseq hy_mem
    refine ⟨y, hyK, fun x => ?_⟩
    have hzx : Tendsto (fun k => z_seq (φ k) x) atTop (nhds (z x)) :=
      (continuous_apply x).continuousAt.tendsto.comp (hz_tend.comp hφ_mono.tendsto_atTop)
    have hyx : Tendsto (fun k => y_seq (φ k) x) atTop (nhds (y x)) :=
      (continuous_apply x).continuousAt.tendsto.comp hy_tend
    exact le_of_tendsto_of_tendsto hzx hyx (Eventually.of_forall fun k => hzy (φ k) x)
  have hv_empty : disjointEventVec (n := n) ∅ ∈ K :=
    subset_convexHull ℝ G ⟨∅, ⟨by simp, by simp⟩, rfl⟩
  have hv_empty_eq : disjointEventVec (n := n) ∅ = fun _ => 1 := by
    ext x; simp [disjointEventVec]
  constructor
  · intro hω
    refine ⟨hω.1, ?_⟩
    by_contra hnot
    obtain ⟨f, u, hfC, hfω⟩ := geometric_hahn_banach_closed_point hC_conv hC_closed hnot
    -- Represent `f z = ∑ x, c x * z x` where `c x := f (Pi.single x 1)`!
    let c : (Fin n → Bool) → ℝ := fun x => f (Pi.single x 1)
    have hf_eq : ∀ z : (Fin n → Bool) → ℝ, f z = ∑ x : Fin n → Bool, c x * z x := fun z => by
      have hz : z = ∑ x : Fin n → Bool, z x • Pi.single x (1 : ℝ) := by
        ext y; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hz]
      simp only [map_sum, map_smul, smul_eq_mul, c]
      exact Finset.sum_congr rfl fun x _ => mul_comm _ _
    have h0_mem : (0 : (Fin n → Bool) → ℝ) ∈ C :=
      ⟨disjointEventVec ∅, hv_empty, fun x => by rw [hv_empty_eq]; norm_num⟩
    have hu_pos : 0 < u := by have h := hfC 0 h0_mem; rwa [map_zero] at h
    have hc_nn : ∀ x, 0 ≤ c x := fun x => by
      by_contra hneg; push_neg at hneg
      set t : ℝ := (u + 1) / (-c x)
      have ht_pos : 0 < t := div_pos (by linarith) (by linarith)
      have hmem : (-t) • Pi.single x (1 : ℝ) ∈ C := by
        refine ⟨disjointEventVec ∅, hv_empty, fun y => ?_⟩
        rw [hv_empty_eq]
        simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        split_ifs <;> linarith
      have hlt := hfC _ hmem
      rw [map_smul, smul_eq_mul] at hlt
      change (-t) * c x < u at hlt
      have hval : (-t) * c x = u + 1 := by simp only [t]; field_simp [hneg.ne]
      linarith
    have hsum_c_lt : ∑ x : Fin n → Bool, c x < u := by
      have h1 := hfC (disjointEventVec ∅) ⟨disjointEventVec ∅, hv_empty, fun _ => le_rfl⟩
      rw [hf_eq, hv_empty_eq] at h1
      simpa using h1
    -- Construct `P x := c x / u + (1 - (∑ y, c y) / u) * allOnesDist n x ∈ DisjointNull n`!
    set rem : ℝ := 1 - (∑ y : Fin n → Bool, c y) / u
    have hrem_pos : 0 < rem := by
      simp only [rem, sub_pos, div_lt_one hu_pos]; exact hsum_c_lt
    let P : (Fin n → Bool) → ℝ := fun x => c x / u + rem * allOnesDist n x
    have hP_mem : P ∈ DisjointNull n := by
      refine ⟨⟨fun x => add_nonneg (div_nonneg (hc_nn x) hu_pos.le)
          (mul_nonneg hrem_pos.le (by unfold allOnesDist; split_ifs <;> norm_num)), ?_⟩, ?_⟩
      · simp only [P, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]
        have hall1 : ∑ x : Fin n → Bool, allOnesDist n x = 1 := by simp [allOnesDist]
        rw [hall1, mul_one]; simp only [rem]; ring
      · intro D hne hpair
        have hD : IsValidDisjFam D := ⟨hne, hpair⟩
        by_cases hDe : D = ∅
        · subst hDe
          simp only [probNoAllOnes, Finset.notMem_empty, IsEmpty.forall_iff, implies_true,
            Finset.filter_true, Finset.prod_empty]
          simp only [P, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]
          have hall1 : ∑ x : Fin n → Bool, allOnesDist n x = 1 := by simp [allOnesDist]
          rw [hall1, mul_one]; simp only [rem]; ring_nf; exact le_rfl
        · obtain ⟨S₀, hS₀⟩ := Finset.nonempty_iff_ne_empty.mpr hDe
          have hprob : probNoAllOnes D P =
              (∏ S ∈ D, (1 - (2 : ℝ)⁻¹ ^ S.card)) * (f (disjointEventVec D) / u) := by
            have hden := disjointEventVec_denom_pos hD
            rw [hf_eq]
            have hall_zero : ∀ x ∈ Finset.univ.filter (fun x : Fin n → Bool => ∀ S ∈ D, ¬isAllOnesOn S x),
                allOnesDist n x = 0 := fun x hx => by
              have hnot := (Finset.mem_filter.mp hx).2 S₀ hS₀
              have hne1 : x ≠ fun _ => true := fun h => hnot (by subst h; intro i _; rfl)
              simp [allOnesDist, hne1]
            have hL : probNoAllOnes D P = (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => ∀ S ∈ D, ¬isAllOnesOn S x), c x) / u := by
              unfold probNoAllOnes
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun x hx => by simp [P, hall_zero x hx]
            have hR : ∑ x : Fin n → Bool, c x * disjointEventVec D x =
                (∏ S ∈ D, (1 - (2 : ℝ)⁻¹ ^ S.card))⁻¹ *
                  ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => ∀ S ∈ D, ¬isAllOnesOn S x), c x := by
              unfold disjointEventVec
              rw [Finset.mul_sum, Finset.sum_filter]
              refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
            rw [hL, hR, mul_div_assoc', ← mul_assoc, mul_inv_cancel₀ hden.ne', one_mul]
          rw [hprob]
          have hfv_lt : f (disjointEventVec D) < u :=
            hfC _ ⟨disjointEventVec D, subset_convexHull ℝ G ⟨D, hD, rfl⟩, fun _ => le_rfl⟩
          have hdiv_le : f (disjointEventVec D) / u ≤ 1 := (div_le_one hu_pos).mpr hfv_lt.le
          exact mul_le_of_le_one_right (disjointEventVec_denom_pos hD).le hdiv_le
    have hgt1 : 1 < ∑ x : Fin n → Bool, ω x * P x := by
      have hge : f ω / u ≤ ∑ x : Fin n → Bool, ω x * P x := by
        rw [hf_eq, Finset.sum_div]
        refine Finset.sum_le_sum fun x _ => ?_
        simp only [P, mul_add]
        have h1 : c x * ω x / u = ω x * (c x / u) := by ring
        rw [h1]
        have h2 : 0 ≤ ω x * (rem * allOnesDist n x) :=
          mul_nonneg (hω.1 x) (mul_nonneg hrem_pos.le (by unfold allOnesDist; split_ifs <;> norm_num))
        linarith
      have hlt : 1 < f ω / u := (one_lt_div hu_pos).mpr hfω
      linarith
    linarith [hω.2 P hP_mem]
  · rintro ⟨hω_nn, y, hyK, hle⟩
    refine ⟨hω_nn, fun P hP => ?_⟩
    have hsub : K ⊆ { v | ∑ x : Fin n → Bool, v x * P x ≤ 1 } := by
      refine convexHull_min ?_ ?_
      · rintro _ ⟨D, hD, rfl⟩
        exact (disjointEventVec_mem_classPosPolar hD).2 P hP
      · intro v₁ hv₁ v₂ hv₂ a b ha hb hab
        simp only [Set.mem_setOf_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hv₁ hv₂ ⊢
        have h1 : ∑ x : Fin n → Bool, (a * v₁ x + b * v₂ x) * P x =
            a * ∑ x : Fin n → Bool, v₁ x * P x + b * ∑ x : Fin n → Bool, v₂ x * P x := by
          simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
        rw [h1]; nlinarith
    have hy_le : ∑ x : Fin n → Bool, y x * P x ≤ 1 := hsub hyK
    have hω_le : ∑ x : Fin n → Bool, ω x * P x ≤ ∑ x : Fin n → Bool, y x * P x :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hle x) (hP.1.1 x)
    linarith

/-- **Theorem 7, Part 3(a) — Polar tensor-stability of `DisjointNull n`:**
If `ω₁ ∈ classPosPolar (DisjointNull n)` and `ω₂ ∈ classPosPolar (DisjointNull m)`, then
`classProd ω₁ ω₂ ∈ classPosPolar (DisjointNull (n + m))`! -/
theorem DisjointNull_polar_tensor_stable {n m : ℕ}
    {ω₁ : (Fin n → Bool) → ℝ} {ω₂ : (Fin m → Bool) → ℝ}
    (h₁ : ω₁ ∈ classPosPolar (DisjointNull n)) (h₂ : ω₂ ∈ classPosPolar (DisjointNull m)) :
    classProd ω₁ ω₂ ∈ classPosPolar (DisjointNull (n + m)) := by
  obtain ⟨hω₁_nn, y₁, hy₁K, hle₁⟩ := (DisjointNull_polar_char n ω₁).mp h₁
  obtain ⟨hω₂_nn, y₂, hy₂K, hle₂⟩ := (DisjointNull_polar_char m ω₂).mp h₂
  -- Helper: product of two disjoint-event vectors `v_{D₁} ⊗ v_{D₂}` is `v_{D₁ ⊔ D₂}`!
  have hprod_gen : ∀ (D₁ : Finset (Finset (Fin n))) (D₂ : Finset (Finset (Fin m))),
      IsValidDisjFam D₁ → IsValidDisjFam D₂ →
      ∃ D : Finset (Finset (Fin (n + m))), IsValidDisjFam D ∧
        classProd (disjointEventVec D₁) (disjointEventVec D₂) = disjointEventVec D := by
    intro D₁ D₂ hD₁ hD₂
    let embL : Fin n ↪ Fin (n + m) := ⟨Fin.castAdd m, Fin.castAdd_injective n m⟩
    let embR : Fin m ↪ Fin (n + m) := ⟨Fin.natAdd n, Fin.natAdd_injective m n⟩
    let DL : Finset (Finset (Fin (n + m))) := D₁.image (fun S => S.map embL)
    let DR : Finset (Finset (Fin (n + m))) := D₂.image (fun T => T.map embR)
    have hdisj_LR : Disjoint DL DR := by
      rw [Finset.disjoint_left]
      intro A hAL hAR
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hAL
      obtain ⟨T, hT, hEq⟩ := Finset.mem_image.mp hAR
      obtain ⟨i, hi⟩ := hD₁.1 S hS
      have hmem : embL i ∈ T.map embR := hEq ▸ Finset.mem_map_of_mem embL hi
      obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hmem
      have hval := congrArg Fin.val hj
      simp only [embL, embR, Function.Embedding.coeFn_mk, Fin.val_castAdd, Fin.val_natAdd] at hval
      omega
    have hvalid : IsValidDisjFam (DL ∪ DR) := by
      refine ⟨?_, ?_⟩
      · intro A hA
        rcases Finset.mem_union.mp hA with hAL | hAR
        · obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hAL
          exact (hD₁.1 S hS).map
        · obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hAR
          exact (hD₂.1 T hT).map
      · intro A hA B hB hne
        simp only [Finset.mem_coe, Finset.mem_union] at hA hB
        rcases hA with hAL | hAR <;> rcases hB with hBL | hBR
        · obtain ⟨S₁, hS₁, rfl⟩ := Finset.mem_image.mp hAL
          obtain ⟨S₂, hS₂, rfl⟩ := Finset.mem_image.mp hBL
          have hSne : S₁ ≠ S₂ := fun h => hne (by rw [h])
          exact Finset.disjoint_left.mpr fun a ha1 ha2 => by
            obtain ⟨i, hi1, rfl⟩ := Finset.mem_map.mp ha1
            obtain ⟨j, hj2, hj⟩ := Finset.mem_map.mp ha2
            exact Finset.disjoint_left.mp (hD₁.2 hS₁ hS₂ hSne) hi1 (embL.injective hj ▸ hj2)
        · obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hAL
          obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hBR
          rw [Finset.disjoint_left]
          intro a haL haR
          obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp haL
          obtain ⟨j, _, hj⟩ := Finset.mem_map.mp haR
          have hval := congrArg Fin.val hj
          simp only [embL, embR, Function.Embedding.coeFn_mk, Fin.val_castAdd, Fin.val_natAdd] at hval
          omega
        · obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hAR
          obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hBL
          rw [Finset.disjoint_left]
          intro a haR haL
          obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp haR
          obtain ⟨i, _, hi⟩ := Finset.mem_map.mp haL
          have hval := congrArg Fin.val hi
          simp only [embL, embR, Function.Embedding.coeFn_mk, Fin.val_castAdd, Fin.val_natAdd] at hval
          omega
        · obtain ⟨T₁, hT₁, rfl⟩ := Finset.mem_image.mp hAR
          obtain ⟨T₂, hT₂, rfl⟩ := Finset.mem_image.mp hBR
          have hTne : T₁ ≠ T₂ := fun h => hne (by rw [h])
          exact Finset.disjoint_left.mpr fun a ha1 ha2 => by
            obtain ⟨i, hi1, rfl⟩ := Finset.mem_map.mp ha1
            obtain ⟨j, hj2, hj⟩ := Finset.mem_map.mp ha2
            exact Finset.disjoint_left.mp (hD₂.2 hT₁ hT₂ hTne) hi1 (embR.injective hj ▸ hj2)
    refine ⟨DL ∪ DR, hvalid, ?_⟩
    have hden_eq : ∏ A ∈ DL ∪ DR, (1 - (2 : ℝ)⁻¹ ^ A.card) =
        (∏ S ∈ D₁, (1 - (2 : ℝ)⁻¹ ^ S.card)) * (∏ T ∈ D₂, (1 - (2 : ℝ)⁻¹ ^ T.card)) := by
      rw [Finset.prod_union hdisj_LR]
      congr 1
      · rw [Finset.prod_image (fun S₁ _ S₂ _ h => Finset.map_injective embL h)]
        refine Finset.prod_congr rfl fun S _ => by rw [Finset.card_map]
      · rw [Finset.prod_image (fun T₁ _ T₂ _ h => Finset.map_injective embR h)]
        refine Finset.prod_congr rfl fun T _ => by rw [Finset.card_map]
    ext x
    unfold classProd disjointEventVec
    have hiff : (∀ A ∈ DL ∪ DR, ¬ isAllOnesOn A x) ↔
        (∀ S ∈ D₁, ¬ isAllOnesOn S (fun i => x (Fin.castAdd m i))) ∧
        (∀ T ∈ D₂, ¬ isAllOnesOn T (fun j => x (Fin.natAdd n j))) := by
      constructor
      · intro h
        refine ⟨fun S hS h1 => h (S.map embL) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hS)) ?_,
                fun T hT h2 => h (T.map embR) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hT)) ?_⟩
        · intro a ha; obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp ha; exact h1 i hi
        · intro a ha; obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp ha; exact h2 j hj
      · rintro ⟨h1, h2⟩ A hA hAll
        rcases Finset.mem_union.mp hA with hAL | hAR
        · obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hAL
          exact h1 S hS fun i hi => hAll (embL i) (Finset.mem_map_of_mem embL hi)
        · obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hAR
          exact h2 T hT fun j hj => hAll (embR j) (Finset.mem_map_of_mem embR hj)
    by_cases hc : ∀ A ∈ DL ∪ DR, ¬ isAllOnesOn A x
    · obtain ⟨hc1, hc2⟩ := hiff.mp hc
      rw [if_pos hc1, if_pos hc2, if_pos hc, hden_eq, mul_inv]
    · rw [if_neg hc]
      by_cases hc1 : ∀ S ∈ D₁, ¬ isAllOnesOn S (fun i => x (Fin.castAdd m i))
      · have hc2 : ¬ ∀ T ∈ D₂, ¬ isAllOnesOn T (fun j => x (Fin.natAdd n j)) :=
          fun hc2 => hc (hiff.mpr ⟨hc1, hc2⟩)
        rw [if_pos hc1, if_neg hc2, mul_zero]
      · rw [if_neg hc1, zero_mul]
  -- Lift bilinearity of `classProd` to convex hulls!
  let G_nm : Set ((Fin (n + m) → Bool) → ℝ) :=
    { v | ∃ D : Finset (Finset (Fin (n + m))), IsValidDisjFam D ∧ v = disjointEventVec D }
  have hprod_hull : classProd y₁ y₂ ∈ convexHull ℝ G_nm := by
    have hfix2 : ∀ v₂ ∈ { v | ∃ D₂ : Finset (Finset (Fin m)), IsValidDisjFam D₂ ∧ v = disjointEventVec D₂ },
        classProd y₁ v₂ ∈ convexHull ℝ G_nm := by
      rintro v₂ ⟨D₂, hD₂, rfl⟩
      have hsub : convexHull ℝ { v | ∃ D₁ : Finset (Finset (Fin n)), IsValidDisjFam D₁ ∧ v = disjointEventVec D₁ } ⊆
          { y | classProd y (disjointEventVec D₂) ∈ convexHull ℝ G_nm } := by
        refine convexHull_min ?_ ?_
        · rintro _ ⟨D₁, hD₁, rfl⟩
          change classProd (disjointEventVec D₁) (disjointEventVec D₂) ∈ convexHull ℝ G_nm
          obtain ⟨D, hD, hEq⟩ := hprod_gen D₁ D₂ hD₁ hD₂
          rw [hEq]; exact subset_convexHull ℝ G_nm ⟨D, hD, rfl⟩
        · intro u₁ hu₁ u₂ hu₂ a b ha hb hab
          change classProd (a • u₁ + b • u₂) (disjointEventVec D₂) ∈ convexHull ℝ G_nm
          have hlin : classProd (a • u₁ + b • u₂) (disjointEventVec D₂) =
              a • classProd u₁ (disjointEventVec D₂) + b • classProd u₂ (disjointEventVec D₂) := by
            ext x; simp only [classProd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
          rw [hlin]; exact (convex_convexHull ℝ G_nm) hu₁ hu₂ ha hb hab
      exact hsub hy₁K
    have hsub2 : convexHull ℝ { v | ∃ D₂ : Finset (Finset (Fin m)), IsValidDisjFam D₂ ∧ v = disjointEventVec D₂ } ⊆
        { y | classProd y₁ y ∈ convexHull ℝ G_nm } := by
      refine convexHull_min hfix2 ?_
      intro u₁ hu₁ u₂ hu₂ a b ha hb hab
      change classProd y₁ (a • u₁ + b • u₂) ∈ convexHull ℝ G_nm
      have hlin : classProd y₁ (a • u₁ + b • u₂) =
          a • classProd y₁ u₁ + b • classProd y₁ u₂ := by
        ext x; simp only [classProd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hlin]; exact (convex_convexHull ℝ G_nm) hu₁ hu₂ ha hb hab
    exact hsub2 hy₂K
  rw [DisjointNull_polar_char]
  refine ⟨fun x => mul_nonneg (hω₁_nn _) (hω₂_nn _), classProd y₁ y₂, hprod_hull, fun x => ?_⟩
  exact mul_le_mul (hle₁ _) (hle₂ _) (hω₂_nn _) (le_trans (hω₁_nn _) (hle₁ _))

/-! ### 5. Theorem 7, Part 3(c): Exact Fenchel Biconjugate `fenchelBiconj (S_disjoint q) r = ell_q q r` -/

lemma J_fn_antitone {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    AntitoneOn (J_fn u) (Set.Icc u 1) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc u 1) ?_ ?_ ?_
  · -- Continuity of `y ↦ J_fn u y` on `[u, 1]`:
    intro y hy
    have hy_pos : 0 < y := lt_of_lt_of_le hu0 hy.1
    have hcont : ContinuousOn (fun t : ℝ => -(t * Real.log t) - (1 - t) * Real.log (1 - t)) (Set.Icc 0 1) := by
      have h1 : Continuous (fun t : ℝ => t * Real.log t) := Real.continuous_mul_log
      have h2 : Continuous (fun t : ℝ => (1 - t) * Real.log (1 - t)) :=
        Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
      exact (h1.neg.sub h2).continuousOn
    have hdiv : ContinuousWithinAt (fun t : ℝ => u / t) (Set.Icc u 1) y :=
      continuousWithinAt_const.div continuousWithinAt_id hy_pos.ne'
    have hmaps : Set.MapsTo (fun t : ℝ => u / t) (Set.Icc u 1) (Set.Icc 0 1) := fun t ht =>
      ⟨div_nonneg hu0.le (lt_of_lt_of_le hu0 ht.1).le, (div_le_one (lt_of_lt_of_le hu0 ht.1)).mpr ht.1⟩
    exact continuousWithinAt_const.sub (continuousWithinAt_id.mul ((hcont (u / y) (hmaps hy)).comp hdiv hmaps))
  · intro y hy
    rw [interior_Icc] at hy
    have hy_pos : 0 < y := lt_trans hu0 hy.1
    have h1uy : 0 < 1 - u / y := sub_pos.mpr ((div_lt_one hy_pos).mpr hy.1)
    have hd : HasDerivAt (J_fn u) (Real.log (1 - u / y)) y := by
      have hcongr : J_fn u =ᶠ[nhds y] fun t =>
          binEnt u + u * Real.log u - t * Real.log t + (t - u) * Real.log (t - u) := by
        filter_upwards [Ioo_mem_nhds hy.1 (lt_add_one y)] with t ht
        have ht_pos : 0 < t := lt_trans hu0 ht.1
        have htu : 0 < t - u := sub_pos.mpr ht.1
        have h1_sub : 1 - u / t = (t - u) / t := by field_simp [ht_pos.ne']
        unfold J_fn binEnt
        rw [h1_sub, Real.log_div hu0.ne' ht_pos.ne', Real.log_div htu.ne' ht_pos.ne']
        have hm1 : t * (u / t) = u := mul_div_cancel₀ u ht_pos.ne'
        have hm2 : t * ((t - u) / t) = t - u := mul_div_cancel₀ (t - u) ht_pos.ne'
        calc -(u * Real.log u) - (1 - u) * Real.log (1 - u) -
              t * (-(u / t * (Real.log u - Real.log t)) - (t - u) / t * (Real.log (t - u) - Real.log t))
            = -(u * Real.log u) - (1 - u) * Real.log (1 - u) +
              (t * (u / t)) * (Real.log u - Real.log t) + (t * ((t - u) / t)) * (Real.log (t - u) - Real.log t) := by ring
          _ = -(u * Real.log u) - (1 - u) * Real.log (1 - u) +
              u * (Real.log u - Real.log t) + (t - u) * (Real.log (t - u) - Real.log t) := by rw [hm1, hm2]
          _ = -(u * Real.log u) - (1 - u) * Real.log (1 - u) + u * Real.log u - t * Real.log t + (t - u) * Real.log (t - u) := by ring
      refine HasDerivAt.congr_of_eventuallyEq ?_ hcongr
      have hd1 : HasDerivAt (fun t : ℝ => t * Real.log t) (Real.log y + 1) y := by
        have h := (hasDerivAt_id' y).mul (Real.hasDerivAt_log hy_pos.ne')
        convert h using 1; field_simp [hy_pos.ne']
      have hd2 : HasDerivAt (fun t : ℝ => (t - u) * Real.log (t - u)) (Real.log (y - u) + 1) y := by
        have ha : HasDerivAt (fun t : ℝ => t - u) 1 y := (hasDerivAt_id' y).sub_const u
        have hb : HasDerivAt (fun t : ℝ => Real.log (t - u)) (y - u)⁻¹ y := by
          simpa using ha.log (sub_pos.mpr hy.1).ne'
        have h := ha.mul hb; convert h using 1; field_simp [(sub_pos.mpr hy.1).ne']
      have htot := ((hasDerivAt_const y (binEnt u + u * Real.log u)).sub hd1).add hd2
      convert htot using 1
      have h1_sub : 1 - u / y = (y - u) / y := by field_simp [hy_pos.ne']
      rw [h1_sub, Real.log_div (sub_pos.mpr hy.1).ne' hy_pos.ne']; ring
    exact hd.differentiableAt.differentiableWithinAt
  · intro y hy
    rw [interior_Icc] at hy
    have hy_pos : 0 < y := lt_trans hu0 hy.1
    have h1uy : 0 < 1 - u / y := sub_pos.mpr ((div_lt_one hy_pos).mpr hy.1)
    have hd : HasDerivAt (J_fn u) (Real.log (1 - u / y)) y := by
      have hcongr : J_fn u =ᶠ[nhds y] fun t =>
          binEnt u + u * Real.log u - t * Real.log t + (t - u) * Real.log (t - u) := by
        filter_upwards [Ioo_mem_nhds hy.1 (lt_add_one y)] with t ht
        have ht_pos : 0 < t := lt_trans hu0 ht.1
        have htu : 0 < t - u := sub_pos.mpr ht.1
        have h1_sub : 1 - u / t = (t - u) / t := by field_simp [ht_pos.ne']
        unfold J_fn binEnt
        rw [h1_sub, Real.log_div hu0.ne' ht_pos.ne', Real.log_div htu.ne' ht_pos.ne']
        have hm1 : t * (u / t) = u := mul_div_cancel₀ u ht_pos.ne'
        have hm2 : t * ((t - u) / t) = t - u := mul_div_cancel₀ (t - u) ht_pos.ne'
        calc -(u * Real.log u) - (1 - u) * Real.log (1 - u) -
              t * (-(u / t * (Real.log u - Real.log t)) - (t - u) / t * (Real.log (t - u) - Real.log t))
            = -(u * Real.log u) - (1 - u) * Real.log (1 - u) +
              (t * (u / t)) * (Real.log u - Real.log t) + (t * ((t - u) / t)) * (Real.log (t - u) - Real.log t) := by ring
          _ = -(u * Real.log u) - (1 - u) * Real.log (1 - u) +
              u * (Real.log u - Real.log t) + (t - u) * (Real.log (t - u) - Real.log t) := by rw [hm1, hm2]
          _ = -(u * Real.log u) - (1 - u) * Real.log (1 - u) + u * Real.log u - t * Real.log t + (t - u) * Real.log (t - u) := by ring
      refine HasDerivAt.congr_of_eventuallyEq ?_ hcongr
      have hd1 : HasDerivAt (fun t : ℝ => t * Real.log t) (Real.log y + 1) y := by
        have h := (hasDerivAt_id' y).mul (Real.hasDerivAt_log hy_pos.ne')
        convert h using 1; field_simp [hy_pos.ne']
      have hd2 : HasDerivAt (fun t : ℝ => (t - u) * Real.log (t - u)) (Real.log (y - u) + 1) y := by
        have ha : HasDerivAt (fun t : ℝ => t - u) 1 y := (hasDerivAt_id' y).sub_const u
        have hb : HasDerivAt (fun t : ℝ => Real.log (t - u)) (y - u)⁻¹ y := by
          simpa using ha.log (sub_pos.mpr hy.1).ne'
        have h := ha.mul hb; convert h using 1; field_simp [(sub_pos.mpr hy.1).ne']
      have htot := ((hasDerivAt_const y (binEnt u + u * Real.log u)).sub hd1).add hd2
      convert htot using 1
      have h1_sub : 1 - u / y = (y - u) / y := by field_simp [hy_pos.ne']
      rw [h1_sub, Real.log_div (sub_pos.mpr hy.1).ne' hy_pos.ne']; ring
    rw [hd.deriv]
    exact Real.log_nonpos h1uy.le (by linarith [div_pos hu0 hy_pos])

lemma J_fn_nonneg {u y : ℝ} (hu0 : 0 < u) (hy_lo : u ≤ y) (hy_hi : y ≤ 1) :
    0 ≤ J_fn u y := by
  have h1 := J_fn_antitone hu0 (le_trans hy_lo hy_hi) ⟨hy_lo, hy_hi⟩ ⟨le_trans hy_lo hy_hi, le_rfl⟩ hy_hi
  simpa [J_fn] using h1

lemma J_fn_le_imp_half_le {u y : ℝ} (hu0 : 0 < u) (hy_lo : u ≤ y) (hy_hi : y ≤ 1)
    (hJ : J_fn u y ≤ u * Real.log 2) : 1 / 2 ≤ y := by
  by_contra hlt; push_neg at hlt
  have hu_lt_half : u < 1 / 2 := lt_of_le_of_lt hy_lo hlt
  have hanti := J_fn_antitone hu0 (by linarith) ⟨hy_lo, hy_hi⟩ ⟨hu_lt_half.le, by norm_num⟩ hlt.le
  -- Show `u * log 2 < J_fn u (1 / 2)`, i.e. `g(u) := (1 - u) log(1 - u) - (1/2 - u) log(1 - 2 u) < 0` on `(0, 1/2)`!
  let g : ℝ → ℝ := fun x => (1 - x) * Real.log (1 - x) - (1 / 2 - x) * Real.log (1 - 2 * x)
  have hg_eq : u * Real.log 2 - J_fn u (1 / 2) = g u := by
    simp only [J_fn, binEnt, g, div_div_eq_mul_div, div_one]
    rw [show u * 2 = 2 * u by ring, Real.log_mul (by norm_num) hu0.ne']
    ring
  have hg_strict : StrictAntiOn g (Set.Ico 0 (1 / 2)) := by
    refine strictAntiOn_of_deriv_neg (convex_Ico 0 (1 / 2)) ?_ ?_
    · refine ContinuousOn.sub ?_ ?_
      · exact (Real.continuous_mul_log.comp (continuous_const.sub continuous_id)).continuousOn
      · intro x hx
        have h12x : (1 : ℝ) - 2 * x ≠ 0 := by linarith [hx.2]
        exact ((continuousAt_const.sub continuousAt_id).mul
          ((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).log h12x)).continuousWithinAt
    · intro x hx
      rw [interior_Ico] at hx
      have h1x : 0 < 1 - x := by linarith [hx.2]
      have h12x : 0 < 1 - 2 * x := by linarith [hx.2]
      have hd1 : HasDerivAt (fun t : ℝ => (1 - t) * Real.log (1 - t)) (-Real.log (1 - x) - 1) x := by
        have ha : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := (hasDerivAt_id' x).const_sub (1 : ℝ)
        have hb : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-(1 - x)⁻¹) x := by
          have := ha.log h1x.ne'; convert this using 1; ring
        have h := ha.mul hb; convert h using 1; field_simp [h1x.ne']; ring
      have hd2 : HasDerivAt (fun t : ℝ => (1 / 2 - t) * Real.log (1 - 2 * t)) (-Real.log (1 - 2 * x) - 1) x := by
        have ha : HasDerivAt (fun t : ℝ => 1 / 2 - t) (-1) x := (hasDerivAt_id' x).const_sub (1 / 2 : ℝ)
        have hlin : HasDerivAt (fun t : ℝ => 1 - 2 * t) (-2) x := by
          have := (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id' x).const_mul (2 : ℝ))
          convert this using 1; ring
        have hb : HasDerivAt (fun t : ℝ => Real.log (1 - 2 * t)) (-2 / (1 - 2 * x)) x := hlin.log h12x.ne'
        have h := ha.mul hb; convert h using 1; field_simp [h12x.ne']; ring
      have hdg : HasDerivAt g ((-Real.log (1 - x) - 1) - (-Real.log (1 - 2 * x) - 1)) x := hd1.sub hd2
      rw [hdg.deriv]
      have hlt_log : Real.log (1 - 2 * x) < Real.log (1 - x) :=
        Real.log_lt_log h12x (by linarith [hx.1])
      linarith
  have hgu_neg : g u < 0 := by
    have h0 : g 0 = 0 := by simp [g]
    rw [← h0]
    exact hg_strict ⟨le_rfl, by norm_num⟩ ⟨hu0.le, hu_lt_half⟩ hu0
  linarith

lemma binKL_mono_right_of_ge {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    MonotoneOn (fun y => binKL y q) (Set.Icc q 1) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  refine monotoneOn_of_deriv_nonneg (convex_Icc q 1) ?_ ?_ ?_
  · intro y hy
    have hcont : ContinuousOn (fun t : ℝ => t * Real.log t + (1 - t) * Real.log (1 - t) - t * Real.log q - (1 - t) * Real.log (1 - q)) (Set.Icc 0 1) :=
      ((Real.continuous_mul_log.add (Real.continuous_mul_log.comp (continuous_const.sub continuous_id))).sub
        (continuous_id.mul continuous_const)).sub ((continuous_const.sub continuous_id).mul continuous_const) |>.continuousOn
    have hcongr : ∀ t ∈ Set.Icc q 1, binKL t q = t * Real.log t + (1 - t) * Real.log (1 - t) - t * Real.log q - (1 - t) * Real.log (1 - q) := by
      intro t ht
      have ht0 : 0 < t := lt_of_lt_of_le hq0 ht.1
      by_cases ht1 : t = 1
      · subst ht1; simp [binKL, Real.log_div one_ne_zero hq0.ne']
      · have h1t : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht.2 ht1)
        unfold binKL; rw [Real.log_div ht0.ne' hq0.ne', Real.log_div h1t.ne' h1q.ne']; ring
    have hsub : Set.Icc q 1 ⊆ Set.Icc (0 : ℝ) 1 := fun t ht => ⟨le_trans hq0.le ht.1, ht.2⟩
    exact (hcont.mono hsub y hy).congr hcongr (hcongr y hy)
  · intro y hy
    rw [interior_Icc] at hy
    have hy0 : 0 < y := lt_trans hq0 hy.1
    have h1y : 0 < 1 - y := sub_pos.mpr hy.2
    have hd : HasDerivAt (fun t => binKL t q) (Real.log (y / q) - Real.log ((1 - y) / (1 - q))) y := by
      have hcongr : (fun t => binKL t q) =ᶠ[nhds y] fun t =>
          t * Real.log t + (1 - t) * Real.log (1 - t) - t * Real.log q - (1 - t) * Real.log (1 - q) := by
        filter_upwards [Ioo_mem_nhds hy0 hy.2] with t ht
        unfold binKL; rw [Real.log_div ht.1.ne' hq0.ne', Real.log_div (sub_pos.mpr ht.2).ne' h1q.ne']; ring
      refine HasDerivAt.congr_of_eventuallyEq ?_ hcongr
      have hd1 : HasDerivAt (fun t : ℝ => t * Real.log t) (Real.log y + 1) y := by
        have h := (hasDerivAt_id' y).mul (Real.hasDerivAt_log hy0.ne')
        convert h using 1; field_simp [hy0.ne']
      have hd2 : HasDerivAt (fun t : ℝ => (1 - t) * Real.log (1 - t)) (-Real.log (1 - y) - 1) y := by
        have ha : HasDerivAt (fun t : ℝ => 1 - t) (-1) y := (hasDerivAt_id' y).const_sub (1 : ℝ)
        have hb : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-(1 - y)⁻¹) y := by
          have := ha.log h1y.ne'; convert this using 1; ring
        have h := ha.mul hb; convert h using 1; field_simp [h1y.ne']; ring
      have hd3 : HasDerivAt (fun t : ℝ => t * Real.log q) (Real.log q) y := by
        simpa using (hasDerivAt_id' y).mul_const (Real.log q)
      have hd4 : HasDerivAt (fun t : ℝ => (1 - t) * Real.log (1 - q)) (-Real.log (1 - q)) y := by
        have := ((hasDerivAt_id' y).const_sub (1 : ℝ)).mul_const (Real.log (1 - q))
        convert this using 1; ring
      have htot := ((hd1.add hd2).sub hd3).sub hd4
      convert htot using 1
      rw [Real.log_div hy0.ne' hq0.ne', Real.log_div h1y.ne' h1q.ne']; ring
    exact hd.differentiableAt.differentiableWithinAt
  · intro y hy
    rw [interior_Icc] at hy
    have hy0 : 0 < y := lt_trans hq0 hy.1
    have h1y : 0 < 1 - y := sub_pos.mpr hy.2
    have hd : HasDerivAt (fun t => binKL t q) (Real.log (y / q) - Real.log ((1 - y) / (1 - q))) y := by
      have hcongr : (fun t => binKL t q) =ᶠ[nhds y] fun t =>
          t * Real.log t + (1 - t) * Real.log (1 - t) - t * Real.log q - (1 - t) * Real.log (1 - q) := by
        filter_upwards [Ioo_mem_nhds hy0 hy.2] with t ht
        unfold binKL; rw [Real.log_div ht.1.ne' hq0.ne', Real.log_div (sub_pos.mpr ht.2).ne' h1q.ne']; ring
      refine HasDerivAt.congr_of_eventuallyEq ?_ hcongr
      have hd1 : HasDerivAt (fun t : ℝ => t * Real.log t) (Real.log y + 1) y := by
        have h := (hasDerivAt_id' y).mul (Real.hasDerivAt_log hy0.ne')
        convert h using 1; field_simp [hy0.ne']
      have hd2 : HasDerivAt (fun t : ℝ => (1 - t) * Real.log (1 - t)) (-Real.log (1 - y) - 1) y := by
        have ha : HasDerivAt (fun t : ℝ => 1 - t) (-1) y := (hasDerivAt_id' y).const_sub (1 : ℝ)
        have hb : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-(1 - y)⁻¹) y := by
          have := ha.log h1y.ne'; convert this using 1; ring
        have h := ha.mul hb; convert h using 1; field_simp [h1y.ne']; ring
      have hd3 : HasDerivAt (fun t : ℝ => t * Real.log q) (Real.log q) y := by
        simpa using (hasDerivAt_id' y).mul_const (Real.log q)
      have hd4 : HasDerivAt (fun t : ℝ => (1 - t) * Real.log (1 - q)) (-Real.log (1 - q)) y := by
        have := ((hasDerivAt_id' y).const_sub (1 : ℝ)).mul_const (Real.log (1 - q))
        convert this using 1; ring
      have htot := ((hd1.add hd2).sub hd3).sub hd4
      convert htot using 1
      rw [Real.log_div hy0.ne' hq0.ne', Real.log_div h1y.ne' h1q.ne']; ring
    rw [hd.deriv]
    have h1 : (1 - y) / (1 - q) ≤ y / q := by
      rw [div_le_div_iff₀ h1q hq0]; nlinarith [hy.1]
    exact sub_nonneg.mpr (Real.log_le_log (div_pos h1y h1q) h1)

/-- **Theorem 7, Part 3(c) — Exact Fenchel biconjugate `fenchelBiconj (S_disjoint q) r = ell_q q r`:**
Proves `ell_q q ≤ S_disjoint q` everywhere, `S_disjoint q r = 0` for `r ≤ d_{1/2}`,
`S_disjoint q r = log 2 + (r - r_max)` for `r ≥ r_max`, `fenchelConj (S_disjoint q) t = max(t d_{1/2}, t r_max - log 2)`
on `[0, 1]`, and hence `fenchelBiconj (S_disjoint q) r = ell_q q r` for every `r ∈ ℝ`! -/
theorem theorem7_part3_fenchel_biconj {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    (∀ r : ℝ, ell_q q r ≤ S_disjoint q r) ∧
    (∀ r : ℝ, r ≤ binKL (1 / 2) q → S_disjoint q r = 0) ∧
    (∀ r : ℝ, Real.log q⁻¹ ≤ r → S_disjoint q r = Real.log 2 + (r - Real.log q⁻¹)) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      fenchelConj (S_disjoint q) t = max (t * binKL (1 / 2) q) (t * Real.log q⁻¹ - Real.log 2)) ∧
    (∀ r : ℝ, fenchelBiconj (S_disjoint q) r = ell_q q r) := by
  have h1q : 0 < 1 - q := by linarith
  have hq_lt1 : q < 1 := by linarith
  set d_half : ℝ := binKL (1 / 2) q
  set r_max : ℝ := Real.log q⁻¹
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hgap_pos : 0 < r_max - d_half - Real.log 2 := by
    rw [show r_max - d_half - Real.log 2 = (1 / 2) * Real.log ((1 - q) / q) by
      simp only [r_max, d_half, binKL_half q hq0 hq_lt1, Real.log_mul hq0.ne' h1q.ne',
        Real.log_div h1q.ne' hq0.ne', Real.log_inv]; ring]
    exact mul_pos (by norm_num) (Real.log_pos ((one_lt_div hq0).mpr (by linarith)))
  have hd_lt_rmax : d_half < r_max := by linarith
  have hinner_bdd : ∀ (r u : ℝ), u ∈ Set.Ioc (0 : ℝ) 1 →
      BddAbove {w : ℝ | ∃ y ∈ Set.Icc u 1, J_fn u y ≤ u * Real.log 2 ∧
        w = u * Real.log 2 - J_fn u y + max (r - binKL y q) 0} := fun r u hu => by
    refine ⟨u * Real.log 2 + max r 0, ?_⟩
    rintro _ ⟨y, hy, _, rfl⟩
    have hJ0 := J_fn_nonneg hu.1 hy.1 hy.2
    have hkl0 := binKL_nonneg (le_trans hu.1.le hy.1) hy.2 hq0 hq_lt1
    have hmax : max (r - binKL y q) 0 ≤ max r 0 := max_le_max_right 0 (by linarith)
    linarith
  -- Part 1: `ell_q q r ≤ S_disjoint q r` for all `r : ℝ`!
  have hell_le : ∀ r : ℝ, ell_q q r ≤ S_disjoint q r := fun r => by
    by_cases hr1 : r ≤ d_half
    · simp only [ell_q, d_half, hr1, ↓reduceIte]
      unfold S_disjoint
      refine le_csInf ⟨_, 1, ⟨zero_lt_one, le_rfl⟩, rfl⟩ ?_
      rintro _ ⟨u, hu, rfl⟩
      have hmem : u * Real.log 2 - J_fn u 1 + max (r - binKL 1 q) 0 ∈
          {w : ℝ | ∃ y ∈ Set.Icc u 1, J_fn u y ≤ u * Real.log 2 ∧
            w = u * Real.log 2 - J_fn u y + max (r - binKL y q) 0} :=
        ⟨1, ⟨hu.2, le_rfl⟩, by simp [J_fn]; exact mul_nonneg hu.1.le hlog2_pos.le, rfl⟩
      have h1 := le_csSup (hinner_bdd r u hu) hmem
      have hJ1 : J_fn u 1 = 0 := by simp [J_fn]
      rw [hJ1, sub_zero] at h1
      linarith [mul_nonneg hu.1.le hlog2_pos.le, le_max_right (r - binKL 1 q) 0]
    · push_neg at hr1
      by_cases hr2 : r < r_max
      · exact (theorem7_part3_gap2_strict hq0 hq1 hr1 hr2).le
      · push_neg at hr2
        simp only [ell_q, d_half, not_le.mpr hr1]
        by_cases hreq : r = r_max
        · subst hreq
          rw [if_pos (le_rfl : r_max ≤ Real.log q⁻¹)]
          simp only [↓reduceIte]
          have hval : Real.log 2 / (r_max - d_half) * (r_max - d_half) = Real.log 2 :=
            div_mul_cancel₀ _ (sub_pos.mpr hd_lt_rmax).ne'
          rw [hval]
          unfold S_disjoint
          refine le_csInf ⟨_, 1, ⟨zero_lt_one, le_rfl⟩, rfl⟩ ?_
          rintro _ ⟨u, hu, rfl⟩
          by_cases hu1 : u = 1
          · subst hu1
            have hmem : 1 * Real.log 2 - J_fn 1 1 + max (r_max - binKL 1 q) 0 ∈
                {w : ℝ | ∃ y ∈ Set.Icc (1 : ℝ) 1, J_fn 1 y ≤ 1 * Real.log 2 ∧
                  w = 1 * Real.log 2 - J_fn 1 y + max (r_max - binKL y q) 0} :=
              ⟨1, ⟨le_rfl, le_rfl⟩, by simp [J_fn, hlog2_pos.le], rfl⟩
            have h1 := le_csSup (hinner_bdd r_max 1 ⟨zero_lt_one, le_rfl⟩) hmem
            have hJ1 : J_fn 1 1 = 0 := by simp [J_fn]
            rw [hJ1, sub_zero, binKL_one q hq0] at h1
            linarith [le_max_right (r_max - Real.log q⁻¹) 0]
          · have hu_lt1 : u < 1 := lt_of_le_of_ne hu.2 hu1
            obtain ⟨hJu_lt, hJu_id⟩ := theorem7_part3_exact_identity hq0 hq1 hu.1 hu_lt1
            have hmem : u * Real.log 2 - J_fn u ((1 + u) / 2) + max (r_max - binKL ((1 + u) / 2) q) 0 ∈
                {w : ℝ | ∃ y ∈ Set.Icc u 1, J_fn u y ≤ u * Real.log 2 ∧
                  w = u * Real.log 2 - J_fn u y + max (r_max - binKL y q) 0} :=
              ⟨(1 + u) / 2, ⟨by linarith, by linarith⟩, hJu_lt.le, rfl⟩
            have h1 := le_csSup (hinner_bdd r_max u hu) hmem
            have h2 := le_max_left (r_max - binKL ((1 + u) / 2) q) 0
            have h3 : u * Real.log 2 - J_fn u ((1 + u) / 2) + (r_max - binKL ((1 + u) / 2) q) =
                Real.log 2 + (1 - u) * (r_max - d_half - Real.log 2) := by
              linear_combination -hJu_id
            nlinarith [sub_pos.mpr hu_lt1]
        · have hr_gt : r_max < r := lt_of_le_of_ne hr2 (Ne.symm hreq)
          simp only [show ¬(r ≤ Real.log q⁻¹) from not_le.mpr hr_gt, ↓reduceIte]
          unfold S_disjoint
          refine le_csInf ⟨_, 1, ⟨zero_lt_one, le_rfl⟩, rfl⟩ ?_
          rintro _ ⟨u, hu, rfl⟩
          by_cases hu1 : u = 1
          · subst hu1
            have hmem : 1 * Real.log 2 - J_fn 1 1 + max (r - binKL 1 q) 0 ∈
                {w : ℝ | ∃ y ∈ Set.Icc (1 : ℝ) 1, J_fn 1 y ≤ 1 * Real.log 2 ∧
                  w = 1 * Real.log 2 - J_fn 1 y + max (r - binKL y q) 0} :=
              ⟨1, ⟨le_rfl, le_rfl⟩, by simp [J_fn, hlog2_pos.le], rfl⟩
            have h1 := le_csSup (hinner_bdd r 1 ⟨zero_lt_one, le_rfl⟩) hmem
            have hJ1 : J_fn 1 1 = 0 := by simp [J_fn]
            rw [hJ1, sub_zero, binKL_one q hq0] at h1
            linarith [le_max_left (r - r_max) 0]
          · have hu_lt1 : u < 1 := lt_of_le_of_ne hu.2 hu1
            obtain ⟨hJu_lt, hJu_id⟩ := theorem7_part3_exact_identity hq0 hq1 hu.1 hu_lt1
            have hmem : u * Real.log 2 - J_fn u ((1 + u) / 2) + max (r - binKL ((1 + u) / 2) q) 0 ∈
                {w : ℝ | ∃ y ∈ Set.Icc u 1, J_fn u y ≤ u * Real.log 2 ∧
                  w = u * Real.log 2 - J_fn u y + max (r - binKL y q) 0} :=
              ⟨(1 + u) / 2, ⟨by linarith, by linarith⟩, hJu_lt.le, rfl⟩
            have h1 := le_csSup (hinner_bdd r u hu) hmem
            have h2 := le_max_left (r - binKL ((1 + u) / 2) q) 0
            have h3 : u * Real.log 2 - J_fn u ((1 + u) / 2) + (r - binKL ((1 + u) / 2) q) =
                Real.log 2 + (r - r_max) + (1 - u) * (r_max - d_half - Real.log 2) := by
              linear_combination -hJu_id
            nlinarith [sub_pos.mpr hu_lt1]
  -- Part 2: `S_disjoint q r = 0` for `r ≤ d_half`!
  have hS_zero : ∀ r : ℝ, r ≤ d_half → S_disjoint q r = 0 := fun r hr => by
    have hge0 : 0 ≤ S_disjoint q r := by
      have h := hell_le r; simp only [ell_q, d_half, hr, ↓reduceIte] at h; exact h
    have hle0 : S_disjoint q r ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      set u : ℝ := min (1 / 2) (ε / (2 * Real.log 2))
      have hu0 : 0 < u := lt_min (by norm_num) (by positivity)
      have hu1 : u ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
      have hbdd_S : BddBelow {v : ℝ | ∃ u ∈ Set.Ioc (0 : ℝ) 1,
          v = sSup {w : ℝ | ∃ y ∈ Set.Icc u 1, J_fn u y ≤ u * Real.log 2 ∧
            w = u * Real.log 2 - J_fn u y + max (r - binKL y q) 0}} := by
        refine ⟨0, ?_⟩
        rintro _ ⟨u', hu', rfl⟩
        have hmem : u' * Real.log 2 - J_fn u' 1 + max (r - binKL 1 q) 0 ∈
            {w : ℝ | ∃ y ∈ Set.Icc u' 1, J_fn u' y ≤ u' * Real.log 2 ∧
              w = u' * Real.log 2 - J_fn u' y + max (r - binKL y q) 0} :=
          ⟨1, ⟨hu'.2, le_rfl⟩, by simp [J_fn]; exact mul_nonneg hu'.1.le hlog2_pos.le, rfl⟩
        have h1 := le_csSup (hinner_bdd r u' hu') hmem
        have hJ1 : J_fn u' 1 = 0 := by simp [J_fn]
        rw [hJ1, sub_zero] at h1
        linarith [mul_nonneg hu'.1.le hlog2_pos.le, le_max_right (r - binKL 1 q) 0]
      have hS_le_u : S_disjoint q r ≤ sSup {w : ℝ | ∃ y ∈ Set.Icc u 1, J_fn u y ≤ u * Real.log 2 ∧
          w = u * Real.log 2 - J_fn u y + max (r - binKL y q) 0} :=
        csInf_le hbdd_S ⟨u, ⟨hu0, hu1⟩, rfl⟩
      have hsup_le : sSup {w : ℝ | ∃ y ∈ Set.Icc u 1, J_fn u y ≤ u * Real.log 2 ∧
          w = u * Real.log 2 - J_fn u y + max (r - binKL y q) 0} ≤ u * Real.log 2 := by
        refine csSup_le ?_ ?_
        · exact ⟨_, 1, ⟨hu1, le_rfl⟩, by simp [J_fn]; exact mul_nonneg hu0.le hlog2_pos.le, rfl⟩
        · rintro _ ⟨y, hy, hJy, rfl⟩
          have hy_half := J_fn_le_imp_half_le hu0 hy.1 hy.2 hJy
          have hkl_ge : d_half ≤ binKL y q :=
            binKL_mono_right_of_ge hq0 hq_lt1 ⟨hq1.le, by norm_num⟩ ⟨le_trans hq1.le hy_half, hy.2⟩ hy_half
          have hmax0 : max (r - binKL y q) 0 = 0 := max_eq_right (by linarith)
          rw [hmax0, add_zero]
          linarith [J_fn_nonneg hu0 hy.1 hy.2]
      have hu_mul : u * Real.log 2 ≤ ε / 2 := by
        have h1 : u ≤ ε / (2 * Real.log 2) := min_le_right _ _
        calc u * Real.log 2 ≤ (ε / (2 * Real.log 2)) * Real.log 2 := mul_le_mul_of_nonneg_right h1 hlog2_pos.le
          _ = ε / 2 := by field_simp [hlog2_pos.ne']
      linarith
    linarith
  -- Part 3: `S_disjoint q r = log 2 + (r - r_max)` for `r ≥ r_max`!
  have hS_ge : ∀ r : ℝ, r_max ≤ r → S_disjoint q r = Real.log 2 + (r - r_max) := fun r hr => by
    have hge : Real.log 2 + (r - r_max) ≤ S_disjoint q r := by
      have h := hell_le r
      by_cases hreq : r = r_max
      · subst hreq
        simp only [ell_q, d_half, r_max, not_le.mpr hd_lt_rmax, le_rfl, ↓reduceIte] at h
        rw [div_mul_cancel₀ _ (sub_pos.mpr hd_lt_rmax).ne'] at h
        linarith
      · have hr_gt : r_max < r := lt_of_le_of_ne hr (Ne.symm hreq)
        simp only [ell_q, d_half, r_max, not_le.mpr (lt_trans hd_lt_rmax hr_gt), not_le.mpr hr_gt, ↓reduceIte] at h
        exact h
    have hle : S_disjoint q r ≤ Real.log 2 + (r - r_max) := by
      have hbdd_S : BddBelow {v : ℝ | ∃ u ∈ Set.Ioc (0 : ℝ) 1,
          v = sSup {w : ℝ | ∃ y ∈ Set.Icc u 1, J_fn u y ≤ u * Real.log 2 ∧
            w = u * Real.log 2 - J_fn u y + max (r - binKL y q) 0}} := by
        refine ⟨0, ?_⟩
        rintro _ ⟨u', hu', rfl⟩
        have hmem : u' * Real.log 2 - J_fn u' 1 + max (r - binKL 1 q) 0 ∈
            {w : ℝ | ∃ y ∈ Set.Icc u' 1, J_fn u' y ≤ u' * Real.log 2 ∧
              w = u' * Real.log 2 - J_fn u' y + max (r - binKL y q) 0} :=
          ⟨1, ⟨hu'.2, le_rfl⟩, by simp [J_fn]; exact mul_nonneg hu'.1.le hlog2_pos.le, rfl⟩
        have h1 := le_csSup (hinner_bdd r u' hu') hmem
        have hJ1 : J_fn u' 1 = 0 := by simp [J_fn]
        rw [hJ1, sub_zero] at h1
        linarith [mul_nonneg hu'.1.le hlog2_pos.le, le_max_right (r - binKL 1 q) 0]
      have h1 := csInf_le hbdd_S ⟨1, ⟨zero_lt_one, le_rfl⟩, rfl⟩
      refine le_trans h1 (csSup_le ?_ ?_)
      · exact ⟨_, 1, ⟨le_rfl, le_rfl⟩, by simp [J_fn, hlog2_pos.le], rfl⟩
      · rintro _ ⟨y, hy, _, rfl⟩
        have hy1 : y = 1 := le_antisymm hy.2 hy.1
        subst hy1
        simp only [J_fn, div_one, binEnt_one, sub_self, sub_zero, one_mul, binKL_one q hq0]
        rw [max_eq_left (sub_nonneg.mpr hr)]
    linarith
  -- Part 4: `fenchelConj (S_disjoint q) t = max (t * d_half) (t * r_max - log 2)` for `t ∈ [0, 1]`!
  have hconj : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      fenchelConj (S_disjoint q) t = max (t * d_half) (t * r_max - Real.log 2) := fun t ht => by
    have hupper : ∀ r : ℝ, t * r - S_disjoint q r ≤ max (t * d_half) (t * r_max - Real.log 2) := fun r => by
      have h1 : t * r - S_disjoint q r ≤ t * r - ell_q q r := by linarith [hell_le r]
      refine le_trans h1 ?_
      by_cases hr1 : r ≤ d_half
      · simp only [ell_q, d_half, hr1, ↓reduceIte, sub_zero]
        exact le_trans (mul_le_mul_of_nonneg_left hr1 ht.1) (le_max_left _ _)
      · push_neg at hr1
        by_cases hr2 : r ≤ r_max
        · simp only [ell_q, d_half, r_max, not_le.mpr hr1, hr2, ↓reduceIte]
          set τ : ℝ := (r - d_half) / (r_max - d_half)
          have hτ0 : 0 ≤ τ := div_nonneg (sub_nonneg.mpr hr1.le) (sub_pos.mpr hd_lt_rmax).le
          have hτ1 : τ ≤ 1 := (div_le_one (sub_pos.mpr hd_lt_rmax)).mpr (by linarith)
          have hr_eq : r = (1 - τ) * d_half + τ * r_max := by
            simp only [τ]; field_simp [(sub_pos.mpr hd_lt_rmax).ne']; ring
          have hlin : t * r - Real.log 2 / (r_max - d_half) * (r - d_half) =
              (1 - τ) * (t * d_half) + τ * (t * r_max - Real.log 2) := by
            have hmul : Real.log 2 / (r_max - d_half) * (r - d_half) = τ * Real.log 2 := by
              simp only [τ]; ring
            rw [hmul, hr_eq]; ring
          rw [hlin]
          have h1' : t * d_half ≤ max (t * d_half) (t * r_max - Real.log 2) := le_max_left _ _
          have h2' : t * r_max - Real.log 2 ≤ max (t * d_half) (t * r_max - Real.log 2) := le_max_right _ _
          nlinarith
        · push_neg at hr2
          simp only [ell_q, d_half, r_max, not_le.mpr hr1, not_le.mpr hr2, ↓reduceIte]
          have hle : t * r - (Real.log 2 + (r - r_max)) ≤ t * r_max - Real.log 2 := by
            nlinarith [ht.2, sub_pos.mpr hr2]
          exact le_trans hle (le_max_right _ _)
    have hbdd : BddAbove (Set.range fun r : ℝ => t * r - S_disjoint q r) := by
      refine ⟨max (t * d_half) (t * r_max - Real.log 2), ?_⟩
      rintro _ ⟨r, rfl⟩; exact hupper r
    apply le_antisymm
    · refine csSup_le ⟨t * 0 - S_disjoint q 0, 0, rfl⟩ ?_
      rintro _ ⟨r, rfl⟩; exact hupper r
    · refine max_le ?_ ?_
      · have h1 := le_csSup hbdd ⟨d_half, rfl⟩
        dsimp only at h1; rw [hS_zero d_half le_rfl, sub_zero] at h1; exact h1
      · have h2 := le_csSup hbdd ⟨r_max, rfl⟩
        dsimp only at h2; rw [hS_ge r_max le_rfl, sub_self, add_zero] at h2; exact h2
  -- Part 5: `fenchelBiconj (S_disjoint q) r = ell_q q r` for all `r : ℝ`!
  have hbiconj : ∀ r : ℝ, fenchelBiconj (S_disjoint q) r = ell_q q r := fun r => by
    unfold fenchelBiconj
    have hne : ((fun t : ℝ => t * r - fenchelConj (S_disjoint q) t) '' Set.Icc (0 : ℝ) 1).Nonempty :=
      ⟨_, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    have hupper_bi : ∀ w ∈ (fun t : ℝ => t * r - fenchelConj (S_disjoint q) t) '' Set.Icc (0 : ℝ) 1,
        w ≤ ell_q q r := by
      rintro _ ⟨t, ht, rfl⟩
      dsimp only
      rw [hconj t ht]
      by_cases hr1 : r ≤ d_half
      · simp only [ell_q, d_half, hr1, ↓reduceIte]
        have h1 : t * d_half ≤ max (t * d_half) (t * r_max - Real.log 2) := le_max_left _ _
        nlinarith [ht.1]
      · push_neg at hr1
        by_cases hr2 : r ≤ r_max
        · simp only [ell_q, d_half, r_max, not_le.mpr hr1, hr2, ↓reduceIte]
          set τ : ℝ := (r - d_half) / (r_max - d_half)
          have hτ0 : 0 ≤ τ := div_nonneg (sub_nonneg.mpr hr1.le) (sub_pos.mpr hd_lt_rmax).le
          have hτ1 : τ ≤ 1 := (div_le_one (sub_pos.mpr hd_lt_rmax)).mpr (by linarith)
          have hr_eq : r = (1 - τ) * d_half + τ * r_max := by
            simp only [τ]; field_simp [(sub_pos.mpr hd_lt_rmax).ne']; ring
          have h1 : t * d_half ≤ max (t * d_half) (t * r_max - Real.log 2) := le_max_left _ _
          have h2 : t * r_max - Real.log 2 ≤ max (t * d_half) (t * r_max - Real.log 2) := le_max_right _ _
          have hcomb : (1 - τ) * (t * d_half) + τ * (t * r_max - Real.log 2) ≤ max (t * d_half) (t * r_max - Real.log 2) := by
            nlinarith
          have hmul : Real.log 2 / (r_max - d_half) * (r - d_half) = τ * Real.log 2 := by
            simp only [τ]; ring
          rw [hmul, hr_eq]; linarith
        · push_neg at hr2
          simp only [ell_q, d_half, r_max, not_le.mpr hr1, not_le.mpr hr2, ↓reduceIte]
          have h2 : t * r_max - Real.log 2 ≤ max (t * d_half) (t * r_max - Real.log 2) := le_max_right _ _
          nlinarith [ht.2, sub_pos.mpr hr2]
    have hbdd : BddAbove ((fun t : ℝ => t * r - fenchelConj (S_disjoint q) t) '' Set.Icc (0 : ℝ) 1) :=
      ⟨ell_q q r, hupper_bi⟩
    apply le_antisymm
    · exact csSup_le hne hupper_bi
    · by_cases hr1 : r ≤ d_half
      · simp only [ell_q, d_half, hr1, ↓reduceIte]
        have h0 := le_csSup hbdd ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
        dsimp only at h0; rw [hconj 0 ⟨le_rfl, zero_le_one⟩] at h0
        simp only [zero_mul, zero_sub, max_eq_left (neg_nonpos.mpr hlog2_pos.le), sub_zero] at h0
        exact h0
      · push_neg at hr1
        by_cases hr2 : r ≤ r_max
        · simp only [ell_q, d_half, r_max, not_le.mpr hr1, hr2, ↓reduceIte]
          set t_star : ℝ := Real.log 2 / (r_max - d_half)
          have ht0 : 0 ≤ t_star := div_nonneg hlog2_pos.le (sub_pos.mpr hd_lt_rmax).le
          have ht1 : t_star ≤ 1 := (div_le_one (sub_pos.mpr hd_lt_rmax)).mpr (by linarith)
          have hts := le_csSup hbdd ⟨t_star, ⟨ht0, ht1⟩, rfl⟩
          dsimp only at hts; rw [hconj t_star ⟨ht0, ht1⟩] at hts
          have heq_m : t_star * r_max - Real.log 2 = t_star * d_half := by
            simp only [t_star]; field_simp [(sub_pos.mpr hd_lt_rmax).ne']; ring
          rw [heq_m, max_self] at hts
          linarith
        · push_neg at hr2
          simp only [ell_q, d_half, r_max, not_le.mpr hr1, not_le.mpr hr2, ↓reduceIte]
          have h1 := le_csSup hbdd ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
          dsimp only at h1; rw [hconj 1 ⟨zero_le_one, le_rfl⟩] at h1
          simp only [one_mul, max_eq_right (by linarith : d_half ≤ r_max - Real.log 2)] at h1
          linarith
  exact ⟨hell_le, hS_zero, hS_ge, hconj, hbiconj⟩

end InfoTheory.PaperProofs.CompositeQuantumStrongConverseExponent
