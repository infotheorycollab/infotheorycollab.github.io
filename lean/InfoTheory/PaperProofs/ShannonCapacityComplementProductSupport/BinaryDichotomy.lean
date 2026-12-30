import InfoTheory.PaperProofs.ShannonCapacityComplementProductSupport.Defs
import InfoTheory.PaperProofs.ShannonCapacityComplementProductSupport.CitedInputs
import InfoTheory.PaperProofs.ShannonCapacityComplementProductSupport.ArbitraryDPsd
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-!
# Lemma 1: Binary Krawtchouk / Doubled-Word Dichotomy (`lem:binary-dichotomy`)

Proves that there exist absolute constants `c > 0` and `k₀ : ℕ` such that for all
`k ≥ k₀`, `q ≥ 2`, and arbitrary `D ⊆ {1, ..., k}`,
`ln (α(H(k, q, D)) * ϑ(H(k, q, D)ᶜ)) ≥ c * k`.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.ShannonCapacityComplementProduct

open InfoTheory InfoTheory.Known Polynomial

/-! ## Case 1: Elementary Chernoff-Hoeffding Counting & Greedy Doubled-Word Packing -/

/-- Elementary cosh bound: `exp (-y) + exp y ≤ 2 * exp (y^2 / 2)` for all `y : ℝ`. -/
lemma exp_neg_add_exp_le (y : ℝ) : Real.exp (-y) + Real.exp y ≤ 2 * Real.exp (y ^ 2 / 2) := by
  -- Reduce to y ≥ 0 by symmetry
  wlog hy : 0 ≤ y generalizing y
  · have h := this (-y) (by linarith)
    simpa [neg_neg, add_comm, neg_sq] using h
  -- Define f(t) = 2 * exp(t^2/2) - exp(t) - exp(-t); show f(0) = 0, f'(0) = 0, f''(t) ≥ 0 for t ≥ 0
  -- Even simpler: compare power series or use f(t) = exp(-t^2/2) * (exp(t) + exp(-t)) ≤ 2
  -- Derivative of g(t) = exp(t - t^2/2) + exp(-t - t^2/2):
  -- g'(t) = (1 - t) exp(t - t^2/2) - (1 + t) exp(-t - t^2/2)
  --       = exp(-t^2/2) * ((1 - t) exp(t) - (1 + t) exp(-t)) ≤ 0 for t ≥ 0
  -- because (1 - t) exp(2t) ≤ 1 + t for t ≥ 0! (If t ≥ 1, LHS ≤ 0 ≤ RHS; if 0 ≤ t < 1,
  -- h(t) = (1 + t) exp(-2t) - (1 - t) has h(0) = 0 and h'(t) = 1 - (1 + 2t) exp(-2t) ≥ 0 since exp(2t) ≥ 1 + 2t!)
  let g : ℝ → ℝ := fun t => Real.exp (t - t ^ 2 / 2) + Real.exp (-t - t ^ 2 / 2)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g
      ((1 - t) * Real.exp (t - t ^ 2 / 2) + (-1 - t) * Real.exp (-t - t ^ 2 / 2)) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => s - s ^ 2 / 2) (1 - t) t := by
      have h : HasDerivAt (fun s : ℝ => s - s ^ 2 / 2) (1 - (2 : ℕ) * t ^ (2 - 1) / 2) t :=
        (hasDerivAt_id' t).sub ((hasDerivAt_pow 2 t).div_const 2)
      convert h using 1; norm_num
    have h2 : HasDerivAt (fun s : ℝ => -s - s ^ 2 / 2) (-1 - t) t := by
      have h : HasDerivAt (fun s : ℝ => -s - s ^ 2 / 2) (-1 - (2 : ℕ) * t ^ (2 - 1) / 2) t :=
        (hasDerivAt_id' t).neg.sub ((hasDerivAt_pow 2 t).div_const 2)
      convert h using 1; norm_num
    have h3 := (h1.exp).add (h2.exp)
    convert h3 using 1; ring
  have hgy : g y ≤ g 0 := by
    rcases eq_or_lt_of_le hy with rfl | hy_pos
    · exact le_rfl
    obtain ⟨t, ht, hmv⟩ := exists_deriv_eq_slope g hy_pos
      (fun s _ => (hg_deriv s).continuousAt.continuousWithinAt)
      (fun s _ => (hg_deriv s).differentiableAt.differentiableWithinAt)
    have hdg_nonpos : deriv g t ≤ 0 := by
      rw [(hg_deriv t).deriv]
      have hfact : (1 - t) * Real.exp (t - t ^ 2 / 2) + (-1 - t) * Real.exp (-t - t ^ 2 / 2) =
          Real.exp (-t - t ^ 2 / 2) * ((1 - t) * Real.exp (2 * t) - (1 + t)) := by
        have hsub : t - t ^ 2 / 2 = (-t - t ^ 2 / 2) + 2 * t := by ring
        rw [hsub, Real.exp_add]; ring
      rw [hfact]
      refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
      by_cases ht1 : 1 ≤ t
      · have : (1 - t) * Real.exp (2 * t) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
        linarith
      · push_neg at ht1
        let h : ℝ → ℝ := fun s => (1 + s) * Real.exp (-2 * s) - (1 - s)
        have hh_deriv : ∀ s : ℝ, HasDerivAt h (1 - (1 + 2 * s) * Real.exp (-2 * s)) s := by
          intro s
          have hd1 : HasDerivAt (fun u : ℝ => 1 + u) 1 s := (hasDerivAt_id' s).const_add 1
          have hd2 : HasDerivAt (fun u : ℝ => Real.exp (-2 * u)) ((-2) * Real.exp (-2 * s)) s := by
            have := ((hasDerivAt_id' s).const_mul (-2 : ℝ)).exp
            simpa [mul_comm] using this
          have hd3 : HasDerivAt (fun u : ℝ => 1 - u) (-1) s := (hasDerivAt_id' s).const_sub 1
          have hmul := hd1.mul hd2
          convert hmul.sub hd3 using 1
          ring
        have hh_ge : h 0 ≤ h t := by
          obtain ⟨s, hs, hmv_h⟩ := exists_deriv_eq_slope h ht.1
            (fun u _ => (hh_deriv u).continuousAt.continuousWithinAt)
            (fun u _ => (hh_deriv u).differentiableAt.differentiableWithinAt)
          have hdh_nn : 0 ≤ deriv h s := by
            rw [(hh_deriv s).deriv]
            have hexp : 1 + 2 * s ≤ Real.exp (2 * s) := by linarith [Real.add_one_le_exp (2 * s)]
            have hmul : (1 + 2 * s) * Real.exp (-2 * s) ≤ Real.exp (2 * s) * Real.exp (-2 * s) :=
              mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
            rw [← Real.exp_add] at hmul
            have hz : 2 * s + -2 * s = 0 := by ring
            rw [hz, Real.exp_zero] at hmul
            linarith
          have hslope : h t - h 0 = deriv h s * (t - 0) := by
            rw [hmv_h, div_mul_cancel₀ _ (by linarith [ht.1])]
          nlinarith [ht.1]
        simp only [h, add_zero, mul_zero, Real.exp_zero, mul_one, sub_zero, sub_self] at hh_ge
        have hmul := mul_le_mul_of_nonneg_right hh_ge (Real.exp_pos (2 * t)).le
        rw [zero_mul, sub_mul, mul_assoc, ← Real.exp_add] at hmul
        have hz : -2 * t + 2 * t = 0 := by ring
        rw [hz, Real.exp_zero, mul_one] at hmul
        linarith
    have hslope : g y - g 0 = deriv g t * (y - 0) := by
      rw [hmv, div_mul_cancel₀ _ (by linarith)]
    nlinarith
  simp only [g, zero_sub, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    neg_zero, Real.exp_zero] at hgy
  have hmul := mul_le_mul_of_nonneg_right hgy (Real.exp_pos (y ^ 2 / 2)).le
  rw [add_mul, ← Real.exp_add, ← Real.exp_add] at hmul
  simp only [sub_add_cancel] at hmul
  linarith

open Classical in
/-- Finite Chernoff-Hoeffding upper tail for binomial coefficients:
`∑_{j : b/2 + Δ ≤ j} choose b j ≤ 2^b * exp (-2 Δ^2 / b)` for `b ≥ 1`, `Δ ≥ 0`. -/
lemma binomial_upper_tail_hoeffding (b : ℕ) (Δ : ℝ) (hb : 1 ≤ b) (hΔ : 0 ≤ Δ) :
    (∑ j ∈ (Finset.range (b + 1)).filter (fun j : ℕ => (b : ℝ) / 2 + Δ ≤ (j : ℝ)),
      (Nat.choose b j : ℝ)) ≤
      (2 : ℝ) ^ b * Real.exp (-2 * Δ ^ 2 / (b : ℝ)) := by
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  let t : ℝ := 4 * Δ / (b : ℝ)
  have ht_nn : 0 ≤ t := by positivity
  -- Weighted sum: ∑_{j ≥ b/2 + Δ} choose b j * exp(t * (b/2 + Δ)) ≤ ∑_{j=0}^b choose b j * exp(t * j) = (1 + exp t)^b
  have h1 : Real.exp (t * ((b : ℝ) / 2 + Δ)) *
      (∑ j ∈ (Finset.range (b + 1)).filter (fun j : ℕ => (b : ℝ) / 2 + Δ ≤ (j : ℝ)),
        (Nat.choose b j : ℝ)) ≤
      ∑ j ∈ Finset.range (b + 1), (Nat.choose b j : ℝ) * Real.exp (t * (j : ℝ)) := by
    rw [Finset.mul_sum]
    calc ∑ j ∈ (Finset.range (b + 1)).filter (fun j : ℕ => (b : ℝ) / 2 + Δ ≤ (j : ℝ)),
            Real.exp (t * ((b : ℝ) / 2 + Δ)) * (Nat.choose b j : ℝ)
        ≤ ∑ j ∈ (Finset.range (b + 1)).filter (fun j : ℕ => (b : ℝ) / 2 + Δ ≤ (j : ℝ)),
            (Nat.choose b j : ℝ) * Real.exp (t * (j : ℝ)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj' := (Finset.mem_filter.mp hj).2
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hj' ht_nn))
            (Nat.cast_nonneg _)
      _ ≤ ∑ j ∈ Finset.range (b + 1), (Nat.choose b j : ℝ) * Real.exp (t * (j : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun j _ _ => by positivity)
  have hbinom : ∑ j ∈ Finset.range (b + 1), (Nat.choose b j : ℝ) * Real.exp (t * (j : ℝ)) =
      (1 + Real.exp t) ^ b := by
    conv_rhs => rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [one_pow, mul_one, ← Real.exp_nat_mul, mul_comm (Nat.choose b j : ℝ)]
    congr 2; ring
  rw [hbinom] at h1
  -- Divide by exp(t * (b/2 + Δ)):
  -- (1 + exp t)^b / exp(t * b / 2) = (exp(-t/2) + exp(t/2))^b ≤ (2 * exp(t^2/8))^b = 2^b * exp(b * t^2 / 8)
  have hdiv : (1 + Real.exp t) ^ b * Real.exp (-(t * ((b : ℝ) / 2 + Δ))) ≤
      (2 : ℝ) ^ b * Real.exp (-2 * Δ ^ 2 / (b : ℝ)) := by
    have hsplit : Real.exp (-(t * ((b : ℝ) / 2 + Δ))) =
        (Real.exp (-t / 2)) ^ b * Real.exp (-t * Δ) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; ring
    rw [hsplit, ← mul_assoc, ← mul_pow]
    have hbase : (1 + Real.exp t) * Real.exp (-t / 2) = Real.exp (-t / 2) + Real.exp (t / 2) := by
      rw [add_mul, one_mul, ← Real.exp_add]; congr 2; ring
    rw [hbase]
    have hcosh : Real.exp (-t / 2) + Real.exp (t / 2) ≤ 2 * Real.exp ((t / 2) ^ 2 / 2) := by
      simpa [neg_div] using exp_neg_add_exp_le (t / 2)
    calc (Real.exp (-t / 2) + Real.exp (t / 2)) ^ b * Real.exp (-t * Δ)
        ≤ (2 * Real.exp ((t / 2) ^ 2 / 2)) ^ b * Real.exp (-t * Δ) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hcosh b) (Real.exp_pos _).le
      _ = (2 : ℝ) ^ b * Real.exp ((b : ℝ) * ((t / 2) ^ 2 / 2) + (-t * Δ)) := by
          rw [mul_pow, mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
      _ = (2 : ℝ) ^ b * Real.exp (-2 * Δ ^ 2 / (b : ℝ)) := by
          congr 2
          dsimp only [t]
          field_simp [hb_pos.ne']
          ring
  have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(t * ((b : ℝ) / 2 + Δ)))).le
  have hcancel : Real.exp (t * ((b : ℝ) / 2 + Δ)) *
      (∑ j ∈ (Finset.range (b + 1)).filter (fun j : ℕ => (b : ℝ) / 2 + Δ ≤ (j : ℝ)),
        (Nat.choose b j : ℝ)) * Real.exp (-(t * ((b : ℝ) / 2 + Δ))) =
      ∑ j ∈ (Finset.range (b + 1)).filter (fun j : ℕ => (b : ℝ) / 2 + Δ ≤ (j : ℝ)),
        (Nat.choose b j : ℝ) := by
    rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  rw [hcancel] at hmul
  exact hmul.trans hdiv

open Classical in
/-- Two-sided binomial tail bound via symmetry `choose b (b - j) = choose b j`. -/
lemma binomial_two_sided_hoeffding (b : ℕ) (Δ : ℝ) (hb : 1 ≤ b) (hΔ : 0 ≤ Δ) :
    (∑ j ∈ (Finset.range (b + 1)).filter (fun j : ℕ => Δ ≤ |(j : ℝ) - (b : ℝ) / 2|),
      (Nat.choose b j : ℝ)) ≤
      2 * (2 : ℝ) ^ b * Real.exp (-2 * Δ ^ 2 / (b : ℝ)) := by
  let S_hi := (Finset.range (b + 1)).filter (fun j : ℕ => (b : ℝ) / 2 + Δ ≤ (j : ℝ))
  let S_lo := (Finset.range (b + 1)).filter (fun j : ℕ => (j : ℝ) ≤ (b : ℝ) / 2 - Δ)
  have hsub : (Finset.range (b + 1)).filter (fun j : ℕ => Δ ≤ |(j : ℝ) - (b : ℝ) / 2|) ⊆ S_hi ∪ S_lo := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_union, S_hi, S_lo] at hj ⊢
    rcases le_abs.mp hj.2 with h1 | h2
    · left; exact ⟨hj.1, by linarith⟩
    · right; exact ⟨hj.1, by linarith⟩
  have hlo_eq : ∑ j ∈ S_lo, (Nat.choose b j : ℝ) = ∑ j ∈ S_hi, (Nat.choose b j : ℝ) := by
    refine Finset.sum_bij (fun j _ => b - j) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [S_lo, S_hi, Finset.mem_filter, Finset.mem_range] at hj ⊢
      refine ⟨by omega, ?_⟩
      rw [Nat.cast_sub (by omega : j ≤ b)]
      linarith
    · intro j₁ hj₁ j₂ hj₂ h
      simp only [S_lo, Finset.mem_filter, Finset.mem_range] at hj₁ hj₂
      omega
    · intro j hj
      simp only [S_lo, S_hi, Finset.mem_filter, Finset.mem_range] at hj ⊢
      refine ⟨b - j, ⟨by omega, ?_⟩, by omega⟩
      rw [Nat.cast_sub (by omega : j ≤ b)]
      linarith
    · intro j hj
      simp only [S_lo, Finset.mem_filter, Finset.mem_range] at hj
      rw [Nat.choose_symm (by omega : j ≤ b)]
  calc ∑ j ∈ (Finset.range (b + 1)).filter (fun j : ℕ => Δ ≤ |(j : ℝ) - (b : ℝ) / 2|),
          (Nat.choose b j : ℝ)
      ≤ ∑ j ∈ S_hi ∪ S_lo, (Nat.choose b j : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)
    _ ≤ (∑ j ∈ S_hi, (Nat.choose b j : ℝ)) + (∑ j ∈ S_lo, (Nat.choose b j : ℝ)) := by
        have h := Finset.sum_union_inter (s₁ := S_hi) (s₂ := S_lo) (f := fun j => (Nat.choose b j : ℝ))
        have hnn : 0 ≤ ∑ j ∈ S_hi ∩ S_lo, (Nat.choose b j : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
        linarith
    _ = 2 * ∑ j ∈ S_hi, (Nat.choose b j : ℝ) := by rw [hlo_eq]; ring
    _ ≤ 2 * ((2 : ℝ) ^ b * Real.exp (-2 * Δ ^ 2 / (b : ℝ))) :=
        mul_le_mul_of_nonneg_left (binomial_upper_tail_hoeffding b Δ hb hΔ) (by norm_num)
    _ = 2 * (2 : ℝ) ^ b * Real.exp (-2 * Δ ^ 2 / (b : ℝ)) := by ring

/-- Case 1 of Lemma 1: if `D` contains no even integer in `[k/16, k/8]` and `k ≥ 64`,
then `α(H(k, 2, D)) ≥ (1/2) * exp (k / 768)`. -/
theorem binary_dichotomy_case1 (k : ℕ) (D : Finset ℕ) (hk : 64 ≤ k)
    (hno_even : ∀ d ∈ D, Even d → ¬ ((k : ℝ) / 16 ≤ (d : ℝ) ∧ (d : ℝ) ≤ (k : ℝ) / 8)) :
    (1 / 2 : ℝ) * Real.exp ((k : ℝ) / 768) ≤ (indepNumber (hammingGraph k 2 D) : ℝ) := by
  classical
  set b := 3 * k / 32 with hb_def
  have hb_ge6 : 6 ≤ b := by omega
  have h2b_le : 2 * b ≤ k := by omega
  -- Define bad set for w₀ : Fin b → Fin 2: words w with d_H(w₀, w) ∉ [k/32, k/16]
  let Bad : (Fin b → Fin 2) → Finset (Fin b → Fin 2) := fun w₀ =>
    Finset.univ.filter (fun w => ¬ ((k : ℝ) / 32 ≤ (hammingDist w₀ w : ℝ) ∧
      (hammingDist w₀ w : ℝ) ≤ (k : ℝ) / 16))
  -- Every Bad(w₀) has the same cardinality as Bad(0)
  have hBad_card_eq : ∀ w₀ : Fin b → Fin 2, (Bad w₀).card = (Bad (fun _ => 0)).card := by
    intro w₀
    -- Bijection w ↦ w + w₀ in Fin b → Fin 2 (XOR = addition mod 2)
    let xor : (Fin b → Fin 2) → (Fin b → Fin 2) := fun w i => w i + w₀ i
    have hxor_inv : ∀ w, xor (xor w) = w := by
      intro w; funext i; dsimp only [xor]
      have : ∀ a c : Fin 2, a + c + c = a := by decide
      exact this (w i) (w₀ i)
    have hdist : ∀ w, hammingDist w₀ (xor w) = hammingDist (fun _ => 0) w := by
      intro w; unfold hammingDist; congr 1; ext i; dsimp only [xor]
      have : ∀ a c : Fin 2, (c ≠ a + c) ↔ ((0 : Fin 2) ≠ a) := by decide
      simp [this]
    refine Finset.card_bij (fun w _ => xor w) ?_ ?_ ?_
    · intro w hw
      simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      have h1 : hammingDist (fun _ => 0) (xor w) = hammingDist w₀ w := by
        have := hdist (xor w); rw [hxor_inv] at this; exact this.symm
      rwa [h1]
    · intro w₁ _ w₂ _ h
      have := congrArg xor h; rwa [hxor_inv, hxor_inv] at this
    · intro w hw
      refine ⟨xor w, ?_, hxor_inv w⟩
      simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      rwa [hdist w]
  -- Bound |Bad(0)| ≤ 2 * 2^b * exp(-k / 768)
  have hBad0_le : ((Bad (fun _ => 0)).card : ℝ) ≤ 2 * (2 : ℝ) ^ b * Real.exp (-(k : ℝ) / 768) := by
    -- Margin: b/2 - k/32 ≥ k/128 and k/16 - b/2 ≥ k/128
    have hsub : Bad (fun _ => 0) ⊆ Finset.univ.filter (fun w : Fin b → Fin 2 =>
        (k : ℝ) / 128 ≤ |(hammingDist (fun _ => 0) w : ℝ) - (b : ℝ) / 2|) := by
      intro w hw
      simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      have hb_lo : (3 * (k : ℝ) / 32) - 1 ≤ (b : ℝ) := by
        have h1 : 3 * k - 31 ≤ 32 * b := by omega
        have h1R : 3 * (k : ℝ) - 31 ≤ 32 * (b : ℝ) := by
          have : 3 * k ≤ 32 * b + 31 := by omega
          have h2 : 3 * (k : ℝ) ≤ 32 * (b : ℝ) + 31 := by exact_mod_cast this
          linarith
        linarith
      have hb_hi : (b : ℝ) ≤ 3 * (k : ℝ) / 32 := by
        have : 32 * b ≤ 3 * k := by omega
        have hR : 32 * (b : ℝ) ≤ 3 * (k : ℝ) := by exact_mod_cast this
        linarith
      have hkR : (64 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      rw [le_abs]
      by_cases hlt : (hammingDist (fun _ => 0) w : ℝ) < (k : ℝ) / 32
      · right; linarith
      · push_neg at hlt
        have hgt : (k : ℝ) / 16 < (hammingDist (fun _ => 0) w : ℝ) := by
          by_contra hc; push_neg at hc; exact hw ⟨hlt, hc⟩
        left; linarith
    -- Group words by Hamming weight j
    have hcard_eq : ((Finset.univ.filter (fun w : Fin b → Fin 2 =>
        (k : ℝ) / 128 ≤ |(hammingDist (fun _ => 0) w : ℝ) - (b : ℝ) / 2|)).card : ℝ) =
        ∑ j ∈ (Finset.range (b + 1)).filter (fun j : ℕ => (k : ℝ) / 128 ≤ |(j : ℝ) - (b : ℝ) / 2|),
          (Nat.choose b j : ℝ) := by
      rw [← Nat.cast_sum]
      congr 1
      have hfib := Finset.card_eq_sum_card_fiberwise
        (s := Finset.univ.filter (fun w : Fin b → Fin 2 =>
          (k : ℝ) / 128 ≤ |(hammingDist (fun _ => 0) w : ℝ) - (b : ℝ) / 2|))
        (t := (Finset.range (b + 1)).filter (fun j : ℕ => (k : ℝ) / 128 ≤ |(j : ℝ) - (b : ℝ) / 2|))
        (f := fun w => hammingDist (fun _ => 0) w)
        (fun w hw =>
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hammingDist_le _ _)),
            (Finset.mem_filter.mp hw).2⟩)
      rw [hfib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_filter.mp hj
      have hset : (Finset.univ.filter (fun w : Fin b → Fin 2 =>
          (k : ℝ) / 128 ≤ |(hammingDist (fun _ => 0) w : ℝ) - (b : ℝ) / 2|)).filter
          (fun w => hammingDist (fun _ => 0) w = j) =
          Finset.univ.filter (fun w : Fin b → Fin 2 => (Finset.univ.filter (fun i => w i = 1)).card = j) := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hwt : hammingDist (fun _ => 0) w = (Finset.univ.filter (fun i => w i = 1)).card := by
          unfold hammingDist; congr 1; ext i
          have : ∀ x : Fin 2, ((0 : Fin 2) ≠ x) ↔ (x = 1) := by decide
          simp [this]
        rw [hwt]
        constructor
        · exact fun h => h.2
        · intro h; exact ⟨h ▸ hj'.2, h⟩
      rw [hset]
      -- Bijection between words of weight j and powersetCard j (univ : Finset (Fin b))
      have hbij : (Finset.univ.filter (fun w : Fin b → Fin 2 =>
          (Finset.univ.filter (fun i => w i = 1)).card = j)).card =
          (Finset.powersetCard j (Finset.univ : Finset (Fin b))).card := by
        refine Finset.card_bij (fun w _ => Finset.univ.filter (fun i => w i = 1)) ?_ ?_ ?_
        · intro w hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
          exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hw⟩
        · intro w₁ _ w₂ _ h
          ext i
          have hmem : i ∈ Finset.univ.filter (fun i => w₁ i = 1) ↔
              i ∈ Finset.univ.filter (fun i => w₂ i = 1) := by rw [h]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          have : ∀ x y : Fin 2, (x = 1 ↔ y = 1) → x = y := by decide
          exact congrArg Fin.val (this (w₁ i) (w₂ i) hmem)
        · intro S hS
          have hS' := Finset.mem_powersetCard.mp hS
          refine ⟨fun i => if i ∈ S then 1 else 0, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have : Finset.univ.filter (fun i => (if i ∈ S then (1 : Fin 2) else 0) = 1) = S := by
              ext i; simp
            rw [this, hS'.2]
          · ext i; simp
      rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hcard_le : ((Bad (fun _ => 0)).card : ℝ) ≤
        2 * (2 : ℝ) ^ b * Real.exp (-2 * ((k : ℝ) / 128) ^ 2 / (b : ℝ)) := by
      calc ((Bad (fun _ => 0)).card : ℝ)
          ≤ ((Finset.univ.filter (fun w : Fin b → Fin 2 =>
              (k : ℝ) / 128 ≤ |(hammingDist (fun _ => 0) w : ℝ) - (b : ℝ) / 2|)).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
        _ = ∑ j ∈ (Finset.range (b + 1)).filter (fun j : ℕ => (k : ℝ) / 128 ≤ |(j : ℝ) - (b : ℝ) / 2|),
              (Nat.choose b j : ℝ) := hcard_eq
        _ ≤ 2 * (2 : ℝ) ^ b * Real.exp (-2 * ((k : ℝ) / 128) ^ 2 / (b : ℝ)) :=
            binomial_two_sided_hoeffding b ((k : ℝ) / 128) (by omega) (by positivity)
    refine hcard_le.trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hb_hi : (b : ℝ) ≤ 3 * (k : ℝ) / 32 := by
      have : 32 * b ≤ 3 * k := by omega
      have hR : 32 * (b : ℝ) ≤ 3 * (k : ℝ) := by exact_mod_cast this
      linarith
    have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
    rw [div_le_div_iff₀ hb_pos (by norm_num : (0 : ℝ) < 768)]
    nlinarith
  -- Greedy maximal good subset S ⊆ Fin b → Fin 2 (every distinct pair has d_H ∈ [k/32, k/16])
  let IsGood (S : Finset (Fin b → Fin 2)) : Prop :=
    ∀ w₁ ∈ S, ∀ w₂ ∈ S, w₁ ≠ w₂ →
      (k : ℝ) / 32 ≤ (hammingDist w₁ w₂ : ℝ) ∧ (hammingDist w₁ w₂ : ℝ) ≤ (k : ℝ) / 16
  let goodSets : Finset (Finset (Fin b → Fin 2)) :=
    Finset.univ.filter (fun S => IsGood S)
  have hgood_ne : goodSets.Nonempty := ⟨∅, by simp [goodSets, IsGood]⟩
  obtain ⟨S, hS_mem, hS_max⟩ := Finset.exists_max_image goodSets Finset.card hgood_ne
  have hS_good : IsGood S := (Finset.mem_filter.mp hS_mem).2
  -- Maximality implies Finset.univ ⊆ S.biUnion Bad
  have hcover : (Finset.univ : Finset (Fin b → Fin 2)) ⊆ S.biUnion Bad := by
    intro w _
    by_contra hnot
    simp only [Finset.mem_biUnion, not_exists, not_and] at hnot
    have hw_not_S : w ∉ S := by
      intro hwS
      apply hnot w hwS
      simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, hammingDist_self, Nat.cast_zero]
      intro h; linarith [show (0 : ℝ) < (k : ℝ) / 32 by positivity]
    have hins_good : IsGood (insert w S) := by
      intro w₁ hw₁ w₂ hw₂ hne
      rcases Finset.mem_insert.mp hw₁ with rfl | hw₁S <;>
      rcases Finset.mem_insert.mp hw₂ with rfl | hw₂S
      · exact absurd rfl hne
      · have h := hnot w₂ hw₂S
        simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at h
        rwa [hammingDist_comm]
      · have h := hnot w₁ hw₁S
        simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at h
        exact h
      · exact hS_good w₁ hw₁S w₂ hw₂S hne
    have hins_mem : insert w S ∈ goodSets := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hins_good⟩
    have hcard_le := hS_max (insert w S) hins_mem
    rw [Finset.card_insert_of_notMem hw_not_S] at hcard_le
    omega
  -- Counting: 2^b ≤ |S| * |Bad(0)|
  have h2b_le_S : (2 : ℝ) ^ b ≤ (S.card : ℝ) * ((Bad (fun _ => 0)).card : ℝ) := by
    have hnat : 2 ^ b ≤ S.card * (Bad (fun _ => 0)).card := by
      calc 2 ^ b = (Finset.univ : Finset (Fin b → Fin 2)).card := by
            simp [Fintype.card_fun, Fintype.card_fin]
        _ ≤ (S.biUnion Bad).card := Finset.card_le_card hcover
        _ ≤ ∑ w₀ ∈ S, (Bad w₀).card := Finset.card_biUnion_le
        _ = ∑ _w₀ ∈ S, (Bad (fun _ => 0)).card := Finset.sum_congr rfl fun w₀ _ => hBad_card_eq w₀
        _ = S.card * (Bad (fun _ => 0)).card := by simp
    exact_mod_cast hnat
  have hS_lower : (1 / 2 : ℝ) * Real.exp ((k : ℝ) / 768) ≤ (S.card : ℝ) := by
    have h1 : (2 : ℝ) ^ b ≤ (S.card : ℝ) * (2 * (2 : ℝ) ^ b * Real.exp (-(k : ℝ) / 768)) :=
      h2b_le_S.trans (mul_le_mul_of_nonneg_left hBad0_le (Nat.cast_nonneg _))
    have h2b_pos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
    have h2 : 1 ≤ (S.card : ℝ) * (2 * Real.exp (-(k : ℝ) / 768)) := by
      nlinarith
    have hexp_pos : 0 < Real.exp ((k : ℝ) / 768) := Real.exp_pos _
    have h3 := mul_le_mul_of_nonneg_right h2 hexp_pos.le
    rw [one_mul, mul_assoc, mul_assoc, ← Real.exp_add] at h3
    have hzero : -(k : ℝ) / 768 + (k : ℝ) / 768 = 0 := by ring
    rw [hzero, Real.exp_zero, mul_one] at h3
    linarith
  -- Embed S into H(k, 2, D) via doubled words φ(w) = (w_0, w_0, ..., w_{b-1}, w_{b-1}, 0, ..., 0)
  let φ : (Fin b → Fin 2) → (Fin k → Fin 2) := fun w i =>
    if h : i.1 < 2 * b then w ⟨i.1 / 2, by omega⟩ else 0
  have hφ_inj : Function.Injective φ := by
    intro w₁ w₂ h
    funext j
    have := congrFun h ⟨2 * j.1, by omega⟩
    simpa [φ, show 2 * j.1 < 2 * b by omega, Nat.mul_div_cancel_left j.1 two_pos] using this
  have hφ_dist : ∀ w₁ w₂, hammingDist (φ w₁) (φ w₂) = 2 * hammingDist w₁ w₂ := by
    intro w₁ w₂
    unfold hammingDist
    -- Split coordinates into even < 2b and odd < 2b
    let E := Finset.univ.filter (fun i : Fin k => φ w₁ i ≠ φ w₂ i)
    let E0 := E.filter (fun i => i.1 % 2 = 0)
    let E1 := E.filter (fun i => i.1 % 2 = 1)
    have hsplit : E = E0 ∪ E1 := by
      ext i; simp only [Finset.mem_union, E0, E1, Finset.mem_filter]
      constructor
      · intro h
        rcases Nat.mod_two_eq_zero_or_one i.1 with h0 | h1
        · exact Or.inl ⟨h, h0⟩
        · exact Or.inr ⟨h, h1⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hdisj : Disjoint E0 E1 := by
      rw [Finset.disjoint_left]; intro i h1 h2
      simp only [E0, E1, Finset.mem_filter] at h1 h2; omega
    change E.card = _
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
    have hc0 : E0.card = (Finset.univ.filter (fun j : Fin b => w₁ j ≠ w₂ j)).card := by
      refine Finset.card_bij (fun i _ => ⟨i.1 / 2, by
        have hi := (Finset.mem_filter.mp (Finset.mem_filter.mp ‹_›).1).2
        by_contra hc; push_neg at hc
        have hnot : ¬ i.1 < 2 * b := by omega
        simp [φ, hnot] at hi⟩) ?_ ?_ ?_
      · intro i hi
        have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
        have hlt : i.1 < 2 * b := by
          by_contra hc; simp [φ, hc] at h1
        simp only [φ, hlt, ↓reduceDIte] at h1
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
      · intro i₁ hi₁ i₂ hi₂ h
        have hm1 := (Finset.mem_filter.mp hi₁).2
        have hm2 := (Finset.mem_filter.mp hi₂).2
        have hdiv : i₁.1 / 2 = i₂.1 / 2 := congrArg Fin.val h
        exact Fin.ext (by omega)
      · intro j hj
        have hj' := (Finset.mem_filter.mp hj).2
        refine ⟨⟨2 * j.1, by omega⟩, ?_, by simp⟩
        simp only [E0, E, Finset.mem_filter, Finset.mem_univ, true_and, φ,
          show 2 * j.1 < 2 * b by omega, ↓reduceDIte, Nat.mul_div_cancel_left j.1 two_pos]
        exact ⟨hj', by omega⟩
    have hc1 : E1.card = (Finset.univ.filter (fun j : Fin b => w₁ j ≠ w₂ j)).card := by
      refine Finset.card_bij (fun i _ => ⟨i.1 / 2, by
        have hi := (Finset.mem_filter.mp (Finset.mem_filter.mp ‹_›).1).2
        by_contra hc; push_neg at hc
        have hnot : ¬ i.1 < 2 * b := by omega
        simp [φ, hnot] at hi⟩) ?_ ?_ ?_
      · intro i hi
        have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
        have hlt : i.1 < 2 * b := by
          by_contra hc; simp [φ, hc] at h1
        simp only [φ, hlt, ↓reduceDIte] at h1
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
      · intro i₁ hi₁ i₂ hi₂ h
        have hm1 := (Finset.mem_filter.mp hi₁).2
        have hm2 := (Finset.mem_filter.mp hi₂).2
        have hdiv : i₁.1 / 2 = i₂.1 / 2 := congrArg Fin.val h
        exact Fin.ext (by omega)
      · intro j hj
        have hj' := (Finset.mem_filter.mp hj).2
        refine ⟨⟨2 * j.1 + 1, by omega⟩, ?_, Fin.ext (by simp; omega)⟩
        simp only [E1, E, Finset.mem_filter, Finset.mem_univ, true_and, φ,
          show 2 * j.1 + 1 < 2 * b by omega, ↓reduceDIte]
        refine ⟨?_, by omega⟩
        have hdiv : (2 * j.1 + 1) / 2 = j.1 := by omega
        simpa [hdiv] using hj'
    rw [hc0, hc1]; ring
  have hS_indep : IsIndepSet (hammingGraph k 2 D) (S.image φ) := by
    intro x hx y hy hadj
    obtain ⟨w₁, hw₁, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨w₂, hw₂, rfl⟩ := Finset.mem_image.mp hy
    rcases hadj with ⟨hne, hmem⟩
    have hw_ne : w₁ ≠ w₂ := fun h => hne (congrArg φ h)
    have hgood := hS_good w₁ hw₁ w₂ hw₂ hw_ne
    rw [hφ_dist] at hmem
    have heven : Even (2 * hammingDist w₁ w₂) := ⟨hammingDist w₁ w₂, by ring⟩
    refine hno_even (2 * hammingDist w₁ w₂) hmem heven ⟨?_, ?_⟩
    · push_cast; linarith
    · push_cast; linarith
  have hle_alpha : S.card ≤ indepNumber (hammingGraph k 2 D) := by
    rw [← Finset.card_image_of_injective S hφ_inj]
    exact card_le_indepNumber hS_indep
  exact hS_lower.trans (by exact_mod_cast hle_alpha)

/-! ## Case 2: Binary Krawtchouk 3-Term Recurrence & Exponential Middle Decay -/

/-- Generating polynomial `G_t(X) = (1 + X)^(k - t) * (1 - X)^t` has `coeff i G_t = choose k i * P_i(t)`. -/
lemma krawtchouk_coeff_eq (k i t : ℕ) (ht : t ≤ k) :
    ((1 + X : Polynomial ℝ) ^ (k - t) * (1 - X : Polynomial ℝ) ^ t).coeff i =
      (Nat.choose k i : ℝ) * krawtchouk k i t := by
  by_cases hik : i ≤ k
  · have hpos : (Nat.choose k i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hik).ne'
    unfold krawtchouk
    rw [mul_div_cancel₀ _ hpos, hammingEig_eq_sum_range]
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    -- Reindex by u = second coordinate (from (1 - X)^t)
    have hcoeff1 : ∀ a : ℕ, ((1 + X : Polynomial ℝ) ^ (k - t)).coeff a = (Nat.choose (k - t) a : ℝ) := by
      intro a
      rw [add_comm, add_pow, ← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply, one_pow, mul_one]
      have hterm : ∀ b : ℕ, ((X : Polynomial ℝ) ^ b * (Nat.choose (k - t) b : Polynomial ℝ)).coeff a =
          if b = a then (Nat.choose (k - t) a : ℝ) else 0 := by
        intro b
        rw [mul_comm, ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul_X_pow]
        by_cases h : a = b
        · subst h; simp
        · simp [h, Ne.symm h]
      simp_rw [hterm]
      by_cases ha : a ≤ k - t
      · rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hba; simp [hba]
        · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le ha)) h
      · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    have hcoeff2 : ∀ u : ℕ, ((1 - X : Polynomial ℝ) ^ t).coeff u =
        (-1 : ℝ) ^ u * (Nat.choose t u : ℝ) := by
      intro u
      rw [sub_eq_add_neg, add_comm, add_pow, ← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply, one_pow, mul_one]
      have hterm : ∀ b : ℕ, ((-X : Polynomial ℝ) ^ b * (Nat.choose t b : Polynomial ℝ)).coeff u =
          if b = u then (-1 : ℝ) ^ u * (Nat.choose t u : ℝ) else 0 := by
        intro b
        rw [neg_eq_neg_one_mul, mul_pow, mul_assoc, mul_comm (X ^ b), ← mul_assoc]
        have hC : (-1 : Polynomial ℝ) ^ b * (Nat.choose t b : Polynomial ℝ) =
            Polynomial.C ((-1 : ℝ) ^ b * (Nat.choose t b : ℝ)) := by simp [map_pow]
        rw [hC, Polynomial.coeff_C_mul_X_pow]
        by_cases h : u = b
        · subst h; simp
        · simp [h, Ne.symm h]
      simp_rw [hterm]
      by_cases hu : u ≤ t
      · rw [Finset.sum_eq_single u]
        · simp
        · intro b _ hbu; simp [hbu]
        · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hu)) h
      · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    have hsum_eq : ∑ x ∈ Finset.range (i + 1),
        ((1 + X : Polynomial ℝ) ^ (k - t)).coeff (i - x) * ((1 - X : Polynomial ℝ) ^ t).coeff x =
        ∑ u ∈ Finset.range (min i (k - (k - t)) + 1),
          (-1 : ℝ) ^ u * ((Nat.choose (k - t) (i - u) : ℝ) * (Nat.choose (k - (k - t)) u : ℝ) * (1 : ℝ)⁻¹ ^ u) := by
      have hkt : k - (k - t) = t := by omega
      rw [hkt]
      simp_rw [hcoeff1, hcoeff2, inv_one, one_pow, mul_one]
      have hre : ∑ u ∈ Finset.range (i + 1), (Nat.choose (k - t) (i - u) : ℝ) * ((-1 : ℝ) ^ u * (Nat.choose t u : ℝ)) =
          ∑ u ∈ Finset.range (i + 1), (-1 : ℝ) ^ u * ((Nat.choose (k - t) (i - u) : ℝ) * (Nat.choose t u : ℝ)) :=
        Finset.sum_congr rfl fun u _ => by ring
      rw [hre]
      by_cases hit : i ≤ t
      · rw [min_eq_left hit]
      · rw [min_eq_right (by omega : t ≤ i)]
        symm
        refine Finset.sum_subset (Finset.range_mono (by omega : t + 1 ≤ i + 1)) (fun u _ hu => ?_)
        have hgt : t < u := by simp only [Finset.mem_range] at hu; omega
        rw [Nat.choose_eq_zero_of_lt hgt]; ring
    have hreflect : ∑ x ∈ Finset.range i.succ,
        ((1 + X : Polynomial ℝ) ^ (k - t)).coeff (x, i - x).1 * ((1 - X : Polynomial ℝ) ^ t).coeff (x, i - x).2 =
        ∑ x ∈ Finset.range (i + 1),
          ((1 + X : Polynomial ℝ) ^ (k - t)).coeff (i - x) * ((1 - X : Polynomial ℝ) ^ t).coeff x := by
      rw [← Finset.sum_range_reflect (fun x => ((1 + X : Polynomial ℝ) ^ (k - t)).coeff (i - x) *
        ((1 - X : Polynomial ℝ) ^ t).coeff x) (i + 1)]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx' : x ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
      simp only [Nat.add_sub_cancel, Nat.sub_sub_self hx']
    rw [hreflect]
    exact hsum_eq
  · push_neg at hik
    rw [Nat.choose_eq_zero_of_lt hik, Nat.cast_zero, zero_mul]
    refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
    have h1 : ((1 + X : Polynomial ℝ) ^ (k - t)).natDegree ≤ k - t := by
      refine (Polynomial.natDegree_pow_le).trans ?_
      have : (1 + X : Polynomial ℝ).natDegree ≤ 1 := by compute_degree!
      nlinarith
    have h2 : ((1 - X : Polynomial ℝ) ^ t).natDegree ≤ t := by
      refine (Polynomial.natDegree_pow_le).trans ?_
      have : (1 - X : Polynomial ℝ).natDegree ≤ 1 := by compute_degree!
      nlinarith
    have h3 := Polynomial.natDegree_mul_le (p := (1 + X : Polynomial ℝ) ^ (k - t))
      (q := (1 - X : Polynomial ℝ) ^ t)
    omega

/-- Three-term Krawtchouk recurrence (`eq:kraw-rec`):
`(k - i) * P_{i+1}(t) = (k - 2t) * P_i(t) - i * P_{i-1}(t)` for `1 ≤ i < k`, `t ≤ k`. -/
theorem krawtchouk_recurrence (k i t : ℕ) (hi1 : 1 ≤ i) (hik : i < k) (ht : t ≤ k) :
    ((k - i : ℕ) : ℝ) * krawtchouk k (i + 1) t =
      ((k : ℝ) - 2 * (t : ℝ)) * krawtchouk k i t - (i : ℝ) * krawtchouk k (i - 1) t := by
  let G : Polynomial ℝ := (1 + X) ^ (k - t) * (1 - X) ^ t
  -- Differential equation: (1 - X^2) * derivative G = ((k - 2t) - k * X) * G
  have hdiff : (1 - X ^ 2) * Polynomial.derivative G =
      (Polynomial.C ((k : ℝ) - 2 * (t : ℝ)) - Polynomial.C (k : ℝ) * X) * G := by
    have hd1 : Polynomial.derivative ((1 + X : Polynomial ℝ) ^ (k - t)) =
        Polynomial.C ((k - t : ℕ) : ℝ) * (1 + X) ^ (k - t - 1) := by
      rw [Polynomial.derivative_pow, Polynomial.derivative_add, Polynomial.derivative_one,
        Polynomial.derivative_X, zero_add, mul_one, Polynomial.C_eq_natCast]
    have hd2 : Polynomial.derivative ((1 - X : Polynomial ℝ) ^ t) =
        -Polynomial.C (t : ℝ) * (1 - X) ^ (t - 1) := by
      rw [Polynomial.derivative_pow, Polynomial.derivative_sub, Polynomial.derivative_one,
        Polynomial.derivative_X, zero_sub, Polynomial.C_eq_natCast]; ring
    have h1x2 : (1 - X ^ 2 : Polynomial ℝ) = (1 + X) * (1 - X) := by ring
    dsimp only [G]
    rw [Polynomial.derivative_mul, hd1, hd2, h1x2]
    have hA : (1 + X : Polynomial ℝ) * (1 - X) *
        (Polynomial.C ((k - t : ℕ) : ℝ) * (1 + X) ^ (k - t - 1) * (1 - X) ^ t) =
        Polynomial.C ((k - t : ℕ) : ℝ) * (1 - X) * ((1 + X) ^ (k - t) * (1 - X) ^ t) := by
      by_cases hkt : k - t = 0
      · simp [hkt]
      · have : (1 + X : Polynomial ℝ) * (1 + X) ^ (k - t - 1) = (1 + X) ^ (k - t) := by
          rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hkt)]
        calc (1 + X : Polynomial ℝ) * (1 - X) *
              (Polynomial.C ((k - t : ℕ) : ℝ) * (1 + X) ^ (k - t - 1) * (1 - X) ^ t)
            = Polynomial.C ((k - t : ℕ) : ℝ) * (1 - X) *
              (((1 + X) * (1 + X) ^ (k - t - 1)) * (1 - X) ^ t) := by ring
          _ = Polynomial.C ((k - t : ℕ) : ℝ) * (1 - X) * ((1 + X) ^ (k - t) * (1 - X) ^ t) := by rw [this]
    have hB : (1 + X : Polynomial ℝ) * (1 - X) *
        ((1 + X) ^ (k - t) * (-Polynomial.C (t : ℝ) * (1 - X) ^ (t - 1))) =
        -Polynomial.C (t : ℝ) * (1 + X) * ((1 + X) ^ (k - t) * (1 - X) ^ t) := by
      by_cases ht0 : t = 0
      · simp [ht0]
      · have : (1 - X : Polynomial ℝ) * (1 - X) ^ (t - 1) = (1 - X) ^ t := by
          rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero ht0)]
        calc (1 + X : Polynomial ℝ) * (1 - X) *
              ((1 + X) ^ (k - t) * (-Polynomial.C (t : ℝ) * (1 - X) ^ (t - 1)))
            = -Polynomial.C (t : ℝ) * (1 + X) *
              ((1 + X) ^ (k - t) * ((1 - X) * (1 - X) ^ (t - 1))) := by ring
          _ = -Polynomial.C (t : ℝ) * (1 + X) * ((1 + X) ^ (k - t) * (1 - X) ^ t) := by rw [this]
    rw [mul_add, hA, hB, ← add_mul]
    congr 1
    have hkt_cast : ((k - t : ℕ) : ℝ) = (k : ℝ) - (t : ℝ) := Nat.cast_sub ht
    rw [hkt_cast, map_sub, map_sub, map_mul, map_ofNat]
    ring
  -- Extract coeff i of hdiff
  have hci := congrArg (fun P : Polynomial ℝ => P.coeff i) hdiff
  have hlhs : ((1 - X ^ 2) * Polynomial.derivative G).coeff i =
      ((i + 1 : ℕ) : ℝ) * G.coeff (i + 1) - ((i - 1 : ℕ) : ℝ) * G.coeff (i - 1) := by
    rw [sub_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_derivative]
    congr 1
    · push_cast; ring
    · by_cases hi2 : 2 ≤ i
      · have hi_eq : i = (i - 2) + 2 := by omega
        have h1 : i - 2 + 1 = i - 1 := by omega
        have h1R : ((i - 2 : ℕ) : ℝ) + 1 = ((i - 1 : ℕ) : ℝ) := by exact_mod_cast h1
        conv_lhs => rw [hi_eq, show (X ^ 2 : Polynomial ℝ) * Polynomial.derivative G = X * (X * Polynomial.derivative G) by ring,
          Polynomial.coeff_X_mul, Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
        rw [h1, ← h1R]; ring
      · have hi1' : i = 1 := by omega
        subst hi1'
        rw [show (X ^ 2 : Polynomial ℝ) * Polynomial.derivative G = X * (X * Polynomial.derivative G) by ring,
          Polynomial.coeff_X_mul, Polynomial.coeff_X_mul_zero]; simp
  have hrhs : ((Polynomial.C ((k : ℝ) - 2 * (t : ℝ)) - Polynomial.C (k : ℝ) * X) * G).coeff i =
      ((k : ℝ) - 2 * (t : ℝ)) * G.coeff i - (k : ℝ) * G.coeff (i - 1) := by
    rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, mul_assoc, Polynomial.coeff_C_mul]
    congr 2
    have hi_eq : i = (i - 1) + 1 := by omega
    conv_lhs => rw [hi_eq]
    exact Polynomial.coeff_X_mul G (i - 1)
  rw [hlhs, hrhs] at hci
  rw [krawtchouk_coeff_eq k (i + 1) t ht, krawtchouk_coeff_eq k i t ht,
      krawtchouk_coeff_eq k (i - 1) t ht] at hci
  -- Use (i+1) * choose k (i+1) = (k - i) * choose k i and (k - i + 1) * choose k (i-1) = i * choose k i
  have hc_succ : ((i + 1 : ℕ) : ℝ) * (Nat.choose k (i + 1) : ℝ) =
      ((k - i : ℕ) : ℝ) * (Nat.choose k i : ℝ) := by
    have hnat : (i + 1) * Nat.choose k (i + 1) = (k - i) * Nat.choose k i := by
      rw [mul_comm, Nat.choose_succ_right_eq, mul_comm]
    exact_mod_cast hnat
  have hc_pred : (((k : ℝ) - ((i - 1 : ℕ) : ℝ)) * (Nat.choose k (i - 1) : ℝ)) =
      (i : ℝ) * (Nat.choose k i : ℝ) := by
    have hi_eq : i = (i - 1) + 1 := by omega
    have hnat : i * Nat.choose k i = (k - (i - 1)) * Nat.choose k (i - 1) := by
      conv_lhs => rw [hi_eq, mul_comm, Nat.choose_succ_right_eq]
      ring
    have hR : (i : ℝ) * (Nat.choose k i : ℝ) = ((k - (i - 1) : ℕ) : ℝ) * (Nat.choose k (i - 1) : ℝ) := by
      exact_mod_cast hnat
    rw [Nat.cast_sub (by omega : i - 1 ≤ k)] at hR
    exact hR.symm
  have hch_pos : (0 : ℝ) < Nat.choose k i := Nat.cast_pos.mpr (Nat.choose_pos hik.le)
  have hscaled : (Nat.choose k i : ℝ) * (((k - i : ℕ) : ℝ) * krawtchouk k (i + 1) t) =
      (Nat.choose k i : ℝ) *
        (((k : ℝ) - 2 * (t : ℝ)) * krawtchouk k i t - (i : ℝ) * krawtchouk k (i - 1) t) := by
    calc (Nat.choose k i : ℝ) * (((k - i : ℕ) : ℝ) * krawtchouk k (i + 1) t)
        = (((i + 1 : ℕ) : ℝ) * (Nat.choose k (i + 1) : ℝ)) * krawtchouk k (i + 1) t := by
          rw [hc_succ]; ring
      _ = ((i + 1 : ℕ) : ℝ) * ((Nat.choose k (i + 1) : ℝ) * krawtchouk k (i + 1) t) := by ring
      _ = ((k : ℝ) - 2 * (t : ℝ)) * ((Nat.choose k i : ℝ) * krawtchouk k i t) -
          (((k : ℝ) - ((i - 1 : ℕ) : ℝ)) * (Nat.choose k (i - 1) : ℝ)) * krawtchouk k (i - 1) t := by
          linarith [hci]
      _ = (Nat.choose k i : ℝ) *
          (((k : ℝ) - 2 * (t : ℝ)) * krawtchouk k i t - (i : ℝ) * krawtchouk k (i - 1) t) := by
          rw [hc_pred]; ring
  exact mul_left_cancel₀ hch_pos.ne' hscaled

/-- Positive extreme left tail: for `t ≤ k / 32` and `d ≤ k / 8`, `P_d(t) > 0`. -/
lemma krawtchouk_pos_left (k d t : ℕ) (hk : 8 ≤ k) (hdk : (d : ℝ) ≤ (k : ℝ) / 8)
    (ht : (t : ℝ) ≤ (k : ℝ) / 32) :
    0 < krawtchouk k d t := by
  have hkt : t ≤ k := by
    have : (t : ℝ) ≤ (k : ℝ) := by linarith
    exact_mod_cast this
  have h0 : krawtchouk k 0 t = 1 := by
    have h := krawtchouk_coeff_eq k 0 t hkt
    simp [Polynomial.coeff_zero_eq_eval_zero] at h; exact h.symm
  have h1 : krawtchouk k 1 t = 1 - 2 * (t : ℝ) / (k : ℝ) := by
    have h := krawtchouk_coeff_eq k 1 t hkt
    have hG1 : ((1 + X : Polynomial ℝ) ^ (k - t) * (1 - X : Polynomial ℝ) ^ t).coeff 1 =
        (k : ℝ) - 2 * (t : ℝ) := by
      rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.sub_zero, Nat.sub_self]
      have ha0 : ((1 + X : Polynomial ℝ) ^ (k - t)).coeff 0 = 1 := by simp [Polynomial.coeff_zero_eq_eval_zero]
      have hb0 : ((1 - X : Polynomial ℝ) ^ t).coeff 0 = 1 := by simp [Polynomial.coeff_zero_eq_eval_zero]
      have ha1 : ((1 + X : Polynomial ℝ) ^ (k - t)).coeff 1 = ((k - t : ℕ) : ℝ) := by
        have hc := Polynomial.coeff_derivative ((1 + X : Polynomial ℝ) ^ (k - t)) 0
        have hd : Polynomial.derivative ((1 + X : Polynomial ℝ) ^ (k - t)) =
            Polynomial.C ((k - t : ℕ) : ℝ) * (1 + X) ^ (k - t - 1) := by
          rw [Polynomial.derivative_pow, Polynomial.derivative_add, Polynomial.derivative_one,
            Polynomial.derivative_X, zero_add, mul_one, Polynomial.C_eq_natCast]
        rw [hd, Polynomial.coeff_zero_eq_eval_zero] at hc; simp at hc; exact hc.symm
      have hb1 : ((1 - X : Polynomial ℝ) ^ t).coeff 1 = -(t : ℝ) := by
        have hc := Polynomial.coeff_derivative ((1 - X : Polynomial ℝ) ^ t) 0
        have hd : Polynomial.derivative ((1 - X : Polynomial ℝ) ^ t) =
            -Polynomial.C (t : ℝ) * (1 - X) ^ (t - 1) := by
          rw [Polynomial.derivative_pow, Polynomial.derivative_sub, Polynomial.derivative_one,
            Polynomial.derivative_X, zero_sub, Polynomial.C_eq_natCast]; ring
        rw [hd, Polynomial.coeff_zero_eq_eval_zero] at hc; simp at hc; exact hc.symm
      rw [ha0, hb0, ha1, hb1, Nat.cast_sub hkt]; ring
    rw [hG1, Nat.choose_one_right] at h
    have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    field_simp [hkpos.ne']
    linarith
  -- Induction: for all i ≤ d, P_i(t) > 0 and (i > 0 → (1/2) P_{i-1}(t) ≤ P_i(t))
  have hind : ∀ i ≤ d, 0 < krawtchouk k i t ∧ (1 ≤ i → (1 / 2 : ℝ) * krawtchouk k (i - 1) t ≤ krawtchouk k i t) := by
    intro i
    induction i with
    | zero => intro _; exact ⟨by rw [h0]; exact zero_lt_one, fun h => by omega⟩
    | succ j ih =>
      intro hjd
      rcases j with _ | j'
      · refine ⟨?_, fun _ => ?_⟩
        · rw [h1]; have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
          have : 2 * (t : ℝ) / (k : ℝ) ≤ 1 / 16 := by rw [div_le_iff₀ hkpos]; linarith
          linarith
        · rw [h1, h0]; have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
          have : 2 * (t : ℝ) / (k : ℝ) ≤ 1 / 16 := by rw [div_le_iff₀ hkpos]; linarith
          linarith
      · have ⟨hpos, hstep⟩ := ih (by omega)
        have hstep' := hstep (by omega)
        simp only [Nat.add_sub_cancel] at hstep'
        have hj1_lt_k : j' + 1 < k := by
          have : ((j' + 1 : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : j' + 1 < d)
          have : ((j' + 1 : ℕ) : ℝ) < (k : ℝ) := by linarith
          exact_mod_cast this
        have hrec := krawtchouk_recurrence k (j' + 1) t (by omega) hj1_lt_k hkt
        simp only [Nat.add_sub_cancel] at hrec
        have hki_pos : (0 : ℝ) < ((k - (j' + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hki_cast : ((k - (j' + 1) : ℕ) : ℝ) = (k : ℝ) - ((j' + 1 : ℕ) : ℝ) := Nat.cast_sub hj1_lt_k.le
        have hj1_le_k8 : ((j' + 1 : ℕ) : ℝ) ≤ (k : ℝ) / 8 := by
          have : ((j' + 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : j' + 1 ≤ d)
          linarith
        have hge : (1 / 2 : ℝ) * ((k - (j' + 1) : ℕ) : ℝ) * krawtchouk k (j' + 1) t ≤
            ((k - (j' + 1) : ℕ) : ℝ) * krawtchouk k (j' + 2) t := by
          rw [hrec]
          have h1' : ((j' + 1 : ℕ) : ℝ) * krawtchouk k j' t ≤
              2 * ((j' + 1 : ℕ) : ℝ) * krawtchouk k (j' + 1) t := by
            have : krawtchouk k j' t ≤ 2 * krawtchouk k (j' + 1) t := by linarith [hstep']
            nlinarith [Nat.cast_nonneg (α := ℝ) (j' + 1)]
          nlinarith [hki_cast, hpos]
        have hnext_ge : (1 / 2 : ℝ) * krawtchouk k (j' + 1) t ≤ krawtchouk k (j' + 2) t := by
          nlinarith
        exact ⟨by linarith, fun _ => hnext_ge⟩
  exact (hind d le_rfl).1

/-- Symmetry of Krawtchouk polynomials: `P_d(k - t) = (-1)^d * P_d(t)`. -/
lemma krawtchouk_symm (k d t : ℕ) (ht : t ≤ k) :
    krawtchouk k d (k - t) = (-1 : ℝ) ^ d * krawtchouk k d t := by
  by_cases hdk : d ≤ k
  · have hch_ne : (Nat.choose k d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hdk).ne'
    have h1 := krawtchouk_coeff_eq k d (k - t) (Nat.sub_le k t)
    have h2 := krawtchouk_coeff_eq k d t ht
    have hcomp : ((1 + X : Polynomial ℝ) ^ (k - (k - t)) * (1 - X : Polynomial ℝ) ^ (k - t)) =
        (((1 + X : Polynomial ℝ) ^ (k - t) * (1 - X : Polynomial ℝ) ^ t)).comp (-X) := by
      have hkt : k - (k - t) = t := by omega
      rw [hkt, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.pow_comp,
        Polynomial.add_comp, Polynomial.sub_comp, Polynomial.one_comp, Polynomial.X_comp]
      ring
    have hcoeff_neg' : ∀ (P : Polynomial ℝ) (n : ℕ),
        (P.comp (-X)).coeff n = (-1 : ℝ) ^ n * P.coeff n := by
      intro P n
      induction P using Polynomial.induction_on' with
      | add p q ihp ihq => simp [Polynomial.add_comp, ihp, ihq, mul_add]
      | monomial m a =>
        have hmc : (Polynomial.monomial m a).comp (-X) =
            Polynomial.monomial m (a * (-1 : ℝ) ^ m) := by
          rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
            Polynomial.pow_comp, Polynomial.X_comp, neg_eq_neg_one_mul, mul_pow, ← mul_assoc]
          have hC : Polynomial.C a * (-1 : Polynomial ℝ) ^ m = Polynomial.C (a * (-1 : ℝ) ^ m) := by
            simp [map_pow]
          rw [hC, Polynomial.C_mul_X_pow_eq_monomial]
        rw [hmc, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
        by_cases h : m = n
        · subst h; simp [mul_comm]
        · simp [h]
    rw [hcomp, hcoeff_neg', h2] at h1
    apply mul_left_cancel₀ hch_ne
    linarith
  · push_neg at hdk
    unfold krawtchouk
    rw [Nat.choose_eq_zero_of_lt hdk]; simp

/-- Coefficient-magnitude polynomial bound: if `P = ∑ c_i X^i`, define `absEval P x = ∑ |c_i| x^i`.
Then `absEval (P * Q) x ≤ absEval P x * absEval Q x` for `x ≥ 0` and `|P.coeff d| * x^d ≤ absEval P x`. -/
noncomputable def polyAbsEval (P : Polynomial ℝ) (x : ℝ) : ℝ :=
  P.sum (fun i c => |c| * x ^ i)

lemma coeff_abs_mul_pow_le_polyAbsEval (P : Polynomial ℝ) (d : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    |P.coeff d| * x ^ d ≤ polyAbsEval P x := by
  unfold polyAbsEval
  by_cases hd : d ∈ P.support
  · exact Finset.single_le_sum (f := fun i => |P.coeff i| * x ^ i) (fun i _ => by positivity) hd
  · have hz : P.coeff d = 0 := Polynomial.notMem_support_iff.mp hd
    rw [hz, abs_zero, zero_mul]
    exact Finset.sum_nonneg fun i _ => by positivity

lemma polyAbsEval_add_le (P Q : Polynomial ℝ) (x : ℝ) (hx : 0 ≤ x) :
    polyAbsEval (P + Q) x ≤ polyAbsEval P x + polyAbsEval Q x := by
  classical
  unfold polyAbsEval
  simp only [Polynomial.sum_def]
  have hsub : (P + Q).support ⊆ P.support ∪ Q.support := Polynomial.support_add
  calc ∑ i ∈ (P + Q).support, |(P + Q).coeff i| * x ^ i
      ≤ ∑ i ∈ P.support ∪ Q.support, |(P + Q).coeff i| * x ^ i :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ ∑ i ∈ P.support ∪ Q.support, (|P.coeff i| * x ^ i + |Q.coeff i| * x ^ i) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Polynomial.coeff_add, ← add_mul]
        exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity)
    _ = (∑ i ∈ P.support ∪ Q.support, |P.coeff i| * x ^ i) +
        (∑ i ∈ P.support ∪ Q.support, |Q.coeff i| * x ^ i) := Finset.sum_add_distrib
    _ = (∑ i ∈ P.support, |P.coeff i| * x ^ i) + (∑ i ∈ Q.support, |Q.coeff i| * x ^ i) := by
        congr 1
        · symm; refine Finset.sum_subset Finset.subset_union_left fun i _ hi => ?_
          rw [Polynomial.notMem_support_iff.mp hi, abs_zero, zero_mul]
        · symm; refine Finset.sum_subset Finset.subset_union_right fun i _ hi => ?_
          rw [Polynomial.notMem_support_iff.mp hi, abs_zero, zero_mul]

lemma polyAbsEval_monomial (n : ℕ) (a x : ℝ) :
    polyAbsEval (Polynomial.monomial n a) x = |a| * x ^ n := by
  unfold polyAbsEval
  rw [Polynomial.sum_monomial_index]
  simp

lemma polyAbsEval_mul_le (P Q : Polynomial ℝ) (x : ℝ) (hx : 0 ≤ x) :
    polyAbsEval (P * Q) x ≤ polyAbsEval P x * polyAbsEval Q x := by
  classical
  unfold polyAbsEval
  simp only [Polynomial.sum_def]
  have h1 : ∀ k ∈ (P * Q).support,
      |(P * Q).coeff k| * x ^ k ≤
        ∑ p ∈ Finset.antidiagonal k, |P.coeff p.1| * x ^ p.1 * (|Q.coeff p.2| * x ^ p.2) := by
    intro k _
    rw [Polynomial.coeff_mul]
    calc |∑ p ∈ Finset.antidiagonal k, P.coeff p.1 * Q.coeff p.2| * x ^ k
        ≤ (∑ p ∈ Finset.antidiagonal k, |P.coeff p.1 * Q.coeff p.2|) * x ^ k :=
          mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ = ∑ p ∈ Finset.antidiagonal k, |P.coeff p.1| * |Q.coeff p.2| * x ^ k := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ => by rw [abs_mul]
      _ = ∑ p ∈ Finset.antidiagonal k, |P.coeff p.1| * x ^ p.1 * (|Q.coeff p.2| * x ^ p.2) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          have hadd : p.1 + p.2 = k := (Finset.mem_antidiagonal.mp hp)
          rw [← hadd, pow_add]; ring
  have h2 : ∑ k ∈ (P * Q).support,
      ∑ p ∈ Finset.antidiagonal k, |P.coeff p.1| * x ^ p.1 * (|Q.coeff p.2| * x ^ p.2) ≤
      (∑ i ∈ P.support, |P.coeff i| * x ^ i) * (∑ j ∈ Q.support, |Q.coeff j| * x ^ j) := by
    rw [Finset.sum_mul_sum]
    -- Map (k, p) with p.1 + p.2 = k to p ∈ P.support ×ˢ Q.support (skipping zero terms)
    let N := (P * Q).natDegree + P.natDegree + Q.natDegree + 1
    have hsub_PQ : (P * Q).support ⊆ Finset.range N := fun k hk =>
      Finset.mem_range.mpr (by have := Polynomial.le_natDegree_of_mem_supp k hk; omega)
    have hsub_P : P.support ⊆ Finset.range N := fun i hi =>
      Finset.mem_range.mpr (by have := Polynomial.le_natDegree_of_mem_supp i hi; omega)
    have hsub_Q : Q.support ⊆ Finset.range N := fun j hj =>
      Finset.mem_range.mpr (by have := Polynomial.le_natDegree_of_mem_supp j hj; omega)
    have hP_eq : ∑ i ∈ P.support, |P.coeff i| * x ^ i =
        ∑ i ∈ Finset.range N, |P.coeff i| * x ^ i := by
      refine Finset.sum_subset hsub_P fun i _ hi => ?_
      rw [Polynomial.notMem_support_iff.mp hi, abs_zero, zero_mul]
    have hQ_eq : ∑ j ∈ Q.support, |Q.coeff j| * x ^ j =
        ∑ j ∈ Finset.range N, |Q.coeff j| * x ^ j := by
      refine Finset.sum_subset hsub_Q fun j _ hj => ?_
      rw [Polynomial.notMem_support_iff.mp hj, abs_zero, zero_mul]
    have hprod_eq : ∑ i ∈ P.support, ∑ j ∈ Q.support, |P.coeff i| * x ^ i * (|Q.coeff j| * x ^ j) =
        ∑ p ∈ (Finset.range N ×ˢ Finset.range N), |P.coeff p.1| * x ^ p.1 * (|Q.coeff p.2| * x ^ p.2) := by
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul, hP_eq, hQ_eq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_product']
    rw [hprod_eq]
    have hstep1 : ∑ k ∈ (P * Q).support,
        ∑ p ∈ Finset.antidiagonal k, |P.coeff p.1| * x ^ p.1 * (|Q.coeff p.2| * x ^ p.2) ≤
        ∑ k ∈ Finset.range N,
          ∑ p ∈ Finset.antidiagonal k, |P.coeff p.1| * x ^ p.1 * (|Q.coeff p.2| * x ^ p.2) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_PQ
        (fun _ _ _ => Finset.sum_nonneg fun _ _ => by positivity)
    refine hstep1.trans ?_
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro p hp
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_antidiagonal, Finset.mem_product] at hp ⊢
      obtain ⟨k, hk, hadd⟩ := hp
      exact ⟨by omega, by omega⟩
    · intro k₁ _ k₂ _ hne
      change Disjoint (Finset.antidiagonal k₁) (Finset.antidiagonal k₂)
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have h1 := Finset.mem_antidiagonal.mp hp1
      have h2 := Finset.mem_antidiagonal.mp hp2
      exact hne (h1.symm.trans h2)
  exact (Finset.sum_le_sum h1).trans h2

lemma polyAbsEval_pow_le (P : Polynomial ℝ) (n : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    polyAbsEval (P ^ n) x ≤ (polyAbsEval P x) ^ n := by
  induction n with
  | zero =>
    simp only [pow_zero]
    have h1 : (1 : Polynomial ℝ) = Polynomial.monomial 0 1 := by
      rw [Polynomial.monomial_zero_left, map_one]
    rw [h1, polyAbsEval_monomial]; simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    refine (polyAbsEval_mul_le (P ^ n) P x hx).trans ?_
    exact mul_le_mul_of_nonneg_right ih (by unfold polyAbsEval; exact Finset.sum_nonneg fun _ _ => by positivity)

/-- Exponential middle decay for binary Krawtchouk polynomials:
for `k / 16 ≤ d ≤ k / 8` and `k / 32 < t < 31 k / 32`,
`|P_d(t)| ≤ (k + 1) * (113 / 128)^(k / 32)`. -/
lemma krawtchouk_middle_decay (k d t : ℕ)
    (hk : 64 ≤ k)
    (hd_lo : (k : ℝ) / 16 ≤ (d : ℝ)) (hd_hi : (d : ℝ) ≤ (k : ℝ) / 8)
    (ht_lo : (k : ℝ) / 32 < (t : ℝ)) (ht_hi : (t : ℝ) < 31 * (k : ℝ) / 32) :
    |krawtchouk k d t| ≤ ((k : ℝ) + 1) * (113 / 128 : ℝ) ^ ((k : ℝ) / 32) := by
  have hdk : d < k := by
    have : (d : ℝ) < (k : ℝ) := by linarith
    exact_mod_cast this
  have hd_pos : 0 < d := by
    have : (0 : ℝ) < (d : ℝ) := by linarith
    exact_mod_cast this
  have htk : t ≤ k := by
    have : (t : ℝ) ≤ (k : ℝ) := by linarith
    exact_mod_cast this
  set a := min t (k - t) with ha_def
  have ha_gt : (k : ℝ) / 32 < (a : ℝ) := by
    dsimp only [a]
    by_cases h : t ≤ k - t
    · rw [min_eq_left h]; exact ht_lo
    · rw [min_eq_right (by omega : k - t ≤ t), Nat.cast_sub htk]; linarith
  have h2a_le : 2 * a ≤ k := by omega
  set x : ℝ := (d : ℝ) / ((k - d : ℕ) : ℝ)
  have hx_pos : 0 < x := div_pos (Nat.cast_pos.mpr hd_pos) (Nat.cast_pos.mpr (by omega))
  -- Factor G_t = (1 - X^2)^a * (1 ± X)^(k - 2a)
  let G : Polynomial ℝ := (1 + X) ^ (k - t) * (1 - X) ^ t
  have hG_abs : polyAbsEval G x ≤ (1 + x ^ 2) ^ a * (1 + x) ^ (k - 2 * a) := by
    have h1x2 : polyAbsEval (1 - X ^ 2 : Polynomial ℝ) x ≤ 1 + x ^ 2 := by
      rw [sub_eq_add_neg]
      refine (polyAbsEval_add_le 1 (-X ^ 2) x hx_pos.le).trans ?_
      have h1 : polyAbsEval (1 : Polynomial ℝ) x = 1 := by
        have h1' : (1 : Polynomial ℝ) = Polynomial.monomial 0 1 := by rw [Polynomial.monomial_zero_left, map_one]
        rw [h1', polyAbsEval_monomial]; simp
      have h2 : polyAbsEval (-X ^ 2 : Polynomial ℝ) x = x ^ 2 := by
        have : (-X ^ 2 : Polynomial ℝ) = Polynomial.monomial 2 (-1) := by
          rw [← Polynomial.C_mul_X_pow_eq_monomial]; simp
        rw [this, polyAbsEval_monomial]; simp
      rw [h1, h2]
    have h1px : polyAbsEval (1 + X : Polynomial ℝ) x ≤ 1 + x := by
      refine (polyAbsEval_add_le 1 X x hx_pos.le).trans ?_
      have h1 : polyAbsEval (1 : Polynomial ℝ) x = 1 := by
        have h1' : (1 : Polynomial ℝ) = Polynomial.monomial 0 1 := by rw [Polynomial.monomial_zero_left, map_one]
        rw [h1', polyAbsEval_monomial]; simp
      have h2 : polyAbsEval (X : Polynomial ℝ) x = x := by
        have : (X : Polynomial ℝ) = Polynomial.monomial 1 1 := by
          rw [← Polynomial.C_mul_X_pow_eq_monomial]; simp
        rw [this, polyAbsEval_monomial]; simp
      rw [h1, h2]
    have h1mx : polyAbsEval (1 - X : Polynomial ℝ) x ≤ 1 + x := by
      rw [sub_eq_add_neg]
      refine (polyAbsEval_add_le 1 (-X) x hx_pos.le).trans ?_
      have h1 : polyAbsEval (1 : Polynomial ℝ) x = 1 := by
        have h1' : (1 : Polynomial ℝ) = Polynomial.monomial 0 1 := by rw [Polynomial.monomial_zero_left, map_one]
        rw [h1', polyAbsEval_monomial]; simp
      have h2 : polyAbsEval (-X : Polynomial ℝ) x = x := by
        have : (-X : Polynomial ℝ) = Polynomial.monomial 1 (-1) := by
          rw [← Polynomial.C_mul_X_pow_eq_monomial]; simp
        rw [this, polyAbsEval_monomial]; simp
      rw [h1, h2]
    by_cases h : t ≤ k - t
    · have ha_eq : a = t := min_eq_left h
      have hG_eq : G = (1 - X ^ 2) ^ a * (1 + X) ^ (k - 2 * a) := by
        dsimp only [G]
        have h1 : (1 - X ^ 2 : Polynomial ℝ) ^ a = (1 + X) ^ a * (1 - X) ^ a := by
          rw [← mul_pow]; congr 1; ring
        have h2 : k - t = a + (k - 2 * a) := by omega
        calc (1 + X : Polynomial ℝ) ^ (k - t) * (1 - X) ^ t
            = (1 + X) ^ (a + (k - 2 * a)) * (1 - X) ^ a := by rw [h2, ha_eq]
          _ = ((1 + X) ^ a * (1 - X) ^ a) * (1 + X) ^ (k - 2 * a) := by rw [pow_add]; ring
          _ = (1 - X ^ 2) ^ a * (1 + X) ^ (k - 2 * a) := by rw [← h1]
      rw [hG_eq]
      refine (polyAbsEval_mul_le _ _ x hx_pos.le).trans ?_
      refine mul_le_mul ?_ ?_ (by unfold polyAbsEval; exact Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      · exact (polyAbsEval_pow_le _ a x hx_pos.le).trans (pow_le_pow_left₀ (by unfold polyAbsEval; exact Finset.sum_nonneg fun _ _ => by positivity) h1x2 a)
      · exact (polyAbsEval_pow_le _ (k - 2 * a) x hx_pos.le).trans (pow_le_pow_left₀ (by unfold polyAbsEval; exact Finset.sum_nonneg fun _ _ => by positivity) h1px _)
    · have ha_eq : a = k - t := min_eq_right (by omega)
      have hG_eq : G = (1 - X ^ 2) ^ a * (1 - X) ^ (k - 2 * a) := by
        dsimp only [G]
        have h1 : (1 - X ^ 2 : Polynomial ℝ) ^ a = (1 + X) ^ a * (1 - X) ^ a := by
          rw [← mul_pow]; congr 1; ring
        have h2 : t = a + (k - 2 * a) := by omega
        calc (1 + X : Polynomial ℝ) ^ (k - t) * (1 - X) ^ t
            = (1 + X) ^ a * (1 - X) ^ (a + (k - 2 * a)) := by rw [← ha_eq, h2]
          _ = ((1 + X) ^ a * (1 - X) ^ a) * (1 - X) ^ (k - 2 * a) := by rw [pow_add]; ring
          _ = (1 - X ^ 2) ^ a * (1 - X) ^ (k - 2 * a) := by rw [← h1]
      rw [hG_eq]
      refine (polyAbsEval_mul_le _ _ x hx_pos.le).trans ?_
      refine mul_le_mul ?_ ?_ (by unfold polyAbsEval; exact Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      · exact (polyAbsEval_pow_le _ a x hx_pos.le).trans (pow_le_pow_left₀ (by unfold polyAbsEval; exact Finset.sum_nonneg fun _ _ => by positivity) h1x2 a)
      · exact (polyAbsEval_pow_le _ (k - 2 * a) x hx_pos.le).trans (pow_le_pow_left₀ (by unfold polyAbsEval; exact Finset.sum_nonneg fun _ _ => by positivity) h1mx _)
  -- Deduce |P_d(t)| ≤ ((1 + x)^k / (x^d * choose k d)) * ((1 + x^2) / (1 + x)^2)^a
  have hch_pos : (0 : ℝ) < Nat.choose k d := Nat.cast_pos.mpr (Nat.choose_pos hdk.le)
  have hPd_le : |krawtchouk k d t| ≤
      ((1 + x) ^ k / (x ^ d * (Nat.choose k d : ℝ))) * ((1 + x ^ 2) / (1 + x) ^ 2) ^ a := by
    have hcoeff := krawtchouk_coeff_eq k d t htk
    have hbound := (coeff_abs_mul_pow_le_polyAbsEval G d x hx_pos.le).trans hG_abs
    rw [hcoeff, abs_mul, abs_of_pos hch_pos] at hbound
    have hden_pos : 0 < x ^ d * (Nat.choose k d : ℝ) := by positivity
    have hdiv : ((1 + x ^ 2) / (1 + x) ^ 2) ^ a = (1 + x ^ 2) ^ a / ((1 + x) ^ 2) ^ a := div_pow _ _ _
    rw [hdiv, div_mul_div_comm, le_div_iff₀ (by positivity)]
    have h1 : (1 + x) ^ k = (1 + x) ^ (k - 2 * a) * ((1 + x) ^ 2) ^ a := by
      rw [← pow_mul, ← pow_add, Nat.sub_add_cancel h2a_le]
    rw [h1]
    have h2 : |krawtchouk k d t| * (x ^ d * (Nat.choose k d : ℝ) * ((1 + x) ^ 2) ^ a) =
        ((Nat.choose k d : ℝ) * |krawtchouk k d t| * x ^ d) * ((1 + x) ^ 2) ^ a := by ring
    rw [h2]
    calc ((Nat.choose k d : ℝ) * |krawtchouk k d t| * x ^ d) * ((1 + x) ^ 2) ^ a
        ≤ ((1 + x ^ 2) ^ a * (1 + x) ^ (k - 2 * a)) * ((1 + x) ^ 2) ^ a :=
          mul_le_mul_of_nonneg_right hbound (by positivity)
      _ = (1 + x) ^ (k - 2 * a) * ((1 + x) ^ 2) ^ a * (1 + x ^ 2) ^ a := by ring
  -- Bound (1 + x)^k / (x^d * choose k d) ≤ k + 1 (since d is the mode of Bin(k, d/k))
  have hmode : (1 + x) ^ k / (x ^ d * (Nat.choose k d : ℝ)) ≤ (k : ℝ) + 1 := by
    rw [div_le_iff₀ (by positivity)]
    -- (1 + x)^k = ∑_{j=0}^k choose k j * x^j, and each term ≤ choose k d * x^d!
    have hbinom : (1 + x) ^ k = ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) * x ^ j := by
      rw [add_comm, add_pow]
      refine Finset.sum_congr rfl fun j _ => by rw [one_pow, mul_one]; ring
    rw [hbinom]
    have hterm_le : ∀ j ∈ Finset.range (k + 1),
        (Nat.choose k j : ℝ) * x ^ j ≤ (Nat.choose k d : ℝ) * x ^ d := by
      intro j hj
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      -- Show step ratio: for j < d, term(j+1) ≥ term(j); for j ≥ d, term(j+1) ≤ term(j)
      have hstep_up : ∀ i < d, (Nat.choose k i : ℝ) * x ^ i ≤ (Nat.choose k (i + 1) : ℝ) * x ^ (i + 1) := by
        intro i hi
        have hik : i < k := lt_trans hi hdk
        have hc : ((i + 1 : ℕ) : ℝ) * (Nat.choose k (i + 1) : ℝ) = ((k - i : ℕ) : ℝ) * (Nat.choose k i : ℝ) := by
          exact_mod_cast (by rw [mul_comm, Nat.choose_succ_right_eq, mul_comm] : (i + 1) * Nat.choose k (i + 1) = (k - i) * Nat.choose k i)
        have hrat : (1 : ℝ) ≤ (((k - i : ℕ) : ℝ) / ((i + 1 : ℕ) : ℝ)) * x := by
          dsimp only [x]
          have hden : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) * ((k - d : ℕ) : ℝ) :=
            mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
          rw [div_mul_div_comm, one_le_div hden]
          have hnat : (i + 1) * (k - d) ≤ (k - i) * d := by
            have h1 : i + 1 ≤ d := hi
            have h2 : k - d ≤ k - i := by omega
            calc (i + 1) * (k - d) ≤ d * (k - i) := Nat.mul_le_mul h1 h2
              _ = (k - i) * d := mul_comm _ _
          exact_mod_cast hnat
        rw [pow_succ, ← mul_assoc]
        have hpos_i1 : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hch_eq : (Nat.choose k (i + 1) : ℝ) = (((k - i : ℕ) : ℝ) / ((i + 1 : ℕ) : ℝ)) * (Nat.choose k i : ℝ) := by
          rw [div_mul_eq_mul_div, eq_div_iff hpos_i1.ne']; linarith
        rw [hch_eq]
        have hnn : 0 ≤ (Nat.choose k i : ℝ) * x ^ i := by positivity
        calc (Nat.choose k i : ℝ) * x ^ i
            = 1 * ((Nat.choose k i : ℝ) * x ^ i) := (one_mul _).symm
          _ ≤ ((((k - i : ℕ) : ℝ) / ((i + 1 : ℕ) : ℝ)) * x) * ((Nat.choose k i : ℝ) * x ^ i) :=
              mul_le_mul_of_nonneg_right hrat hnn
          _ = ((k - i : ℕ) : ℝ) / ((i + 1 : ℕ) : ℝ) * (Nat.choose k i : ℝ) * x ^ i * x := by ring
      have hstep_dn : ∀ i, d ≤ i → i < k →
          (Nat.choose k (i + 1) : ℝ) * x ^ (i + 1) ≤ (Nat.choose k i : ℝ) * x ^ i := by
        intro i hdi hik
        have hc : ((i + 1 : ℕ) : ℝ) * (Nat.choose k (i + 1) : ℝ) = ((k - i : ℕ) : ℝ) * (Nat.choose k i : ℝ) := by
          exact_mod_cast (by rw [mul_comm, Nat.choose_succ_right_eq, mul_comm] : (i + 1) * Nat.choose k (i + 1) = (k - i) * Nat.choose k i)
        have hrat : (((k - i : ℕ) : ℝ) / ((i + 1 : ℕ) : ℝ)) * x ≤ 1 := by
          dsimp only [x]
          have hden : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) * ((k - d : ℕ) : ℝ) :=
            mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
          rw [div_mul_div_comm, div_le_one hden]
          have hnat : (k - i) * d ≤ (i + 1) * (k - d) := by
            have h1 : k - i ≤ k - d := by omega
            have h2 : d ≤ i + 1 := by omega
            calc (k - i) * d ≤ (k - d) * (i + 1) := Nat.mul_le_mul h1 h2
              _ = (i + 1) * (k - d) := mul_comm _ _
          exact_mod_cast hnat
        rw [pow_succ, ← mul_assoc]
        have hpos_i1 : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hch_eq : (Nat.choose k (i + 1) : ℝ) = (((k - i : ℕ) : ℝ) / ((i + 1 : ℕ) : ℝ)) * (Nat.choose k i : ℝ) := by
          rw [div_mul_eq_mul_div, eq_div_iff hpos_i1.ne']; linarith
        rw [hch_eq]
        have hnn : 0 ≤ (Nat.choose k i : ℝ) * x ^ i := by positivity
        calc ((k - i : ℕ) : ℝ) / ((i + 1 : ℕ) : ℝ) * (Nat.choose k i : ℝ) * x ^ i * x
            = ((((k - i : ℕ) : ℝ) / ((i + 1 : ℕ) : ℝ)) * x) * ((Nat.choose k i : ℝ) * x ^ i) := by ring
          _ ≤ 1 * ((Nat.choose k i : ℝ) * x ^ i) := mul_le_mul_of_nonneg_right hrat hnn
          _ = (Nat.choose k i : ℝ) * x ^ i := one_mul _
      by_cases hjd : j ≤ d
      · have hup : ∀ n : ℕ, j + n ≤ d →
            (Nat.choose k j : ℝ) * x ^ j ≤ (Nat.choose k (j + n) : ℝ) * x ^ (j + n) := by
          intro n; induction n with
          | zero => intro _; simp
          | succ n ihn =>
            intro hn
            exact (ihn (by omega)).trans (by simpa [Nat.add_assoc] using hstep_up (j + n) (by omega))
        simpa [Nat.add_sub_of_le hjd] using hup (d - j) (by omega)
      · push_neg at hjd
        have hdn : ∀ n : ℕ, d + n ≤ k →
            (Nat.choose k (d + n) : ℝ) * x ^ (d + n) ≤ (Nat.choose k d : ℝ) * x ^ d := by
          intro n; induction n with
          | zero => intro _; simp
          | succ n ihn =>
            intro hn
            have h := hstep_dn (d + n) (by omega) (by omega)
            rw [Nat.add_assoc] at h
            exact h.trans (ihn (by omega))
        simpa [Nat.add_sub_of_le hjd.le] using hdn (j - d) (by omega)
    calc ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) * x ^ j
        ≤ ∑ _j ∈ Finset.range (k + 1), (Nat.choose k d : ℝ) * x ^ d := Finset.sum_le_sum hterm_le
      _ = ((k : ℝ) + 1) * (x ^ d * (Nat.choose k d : ℝ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  -- Bound (1 + x^2) / (1 + x)^2 ≤ 113 / 128
  have hbase_le : (1 + x ^ 2) / (1 + x) ^ 2 ≤ 113 / 128 := by
    set p₀ : ℝ := (d : ℝ) / (k : ℝ)
    have hp0_lo : 1 / 16 ≤ p₀ := by
      dsimp only [p₀]; rw [le_div_iff₀ (Nat.cast_pos.mpr (by omega))]; linarith
    have hp0_hi : p₀ ≤ 1 / 8 := by
      dsimp only [p₀]; rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega))]; linarith
    have hkd_cast : ((k - d : ℕ) : ℝ) = (k : ℝ) - (d : ℝ) := Nat.cast_sub hdk.le
    have h1px : 1 + x = (k : ℝ) / ((k : ℝ) - (d : ℝ)) := by
      dsimp only [x]; rw [hkd_cast]
      have hne : (k : ℝ) - (d : ℝ) ≠ 0 := by
        have : (d : ℝ) < (k : ℝ) := by exact_mod_cast hdk
        linarith
      field_simp [hne]; ring
    have hratio_eq : (1 + x ^ 2) / (1 + x) ^ 2 = 1 - 2 * p₀ * (1 - p₀) := by
      have hne : (k : ℝ) - (d : ℝ) ≠ 0 := by
        have : (d : ℝ) < (k : ℝ) := by exact_mod_cast hdk
        linarith
      have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
      dsimp only [x, p₀]; rw [hkd_cast]
      field_simp [hne, hk_ne]; ring
    rw [hratio_eq]
    nlinarith
  have hpow_le : ((1 + x ^ 2) / (1 + x) ^ 2) ^ a ≤ (113 / 128 : ℝ) ^ ((k : ℝ) / 32) := by
    have h1 : ((1 + x ^ 2) / (1 + x) ^ 2) ^ a ≤ (113 / 128 : ℝ) ^ a :=
      pow_le_pow_left₀ (by positivity) hbase_le a
    have h2 : (113 / 128 : ℝ) ^ a = (113 / 128 : ℝ) ^ (a : ℝ) := (Real.rpow_natCast _ a).symm
    have h3 : (113 / 128 : ℝ) ^ (a : ℝ) ≤ (113 / 128 : ℝ) ^ ((k : ℝ) / 32) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) ha_gt.le
    exact h1.trans (h2 ▸ h3)
  calc |krawtchouk k d t|
      ≤ ((1 + x) ^ k / (x ^ d * (Nat.choose k d : ℝ))) * ((1 + x ^ 2) / (1 + x) ^ 2) ^ a := hPd_le
    _ ≤ ((k : ℝ) + 1) * (113 / 128 : ℝ) ^ ((k : ℝ) / 32) :=
        mul_le_mul hmode hpow_le (by positivity) (by positivity)

/-- **Lemma 1 (`lem:binary-dichotomy`)**: Binary Krawtchouk / doubled-word dichotomy.
There exist absolute constants `c > 0` and `k₀ : ℕ` such that for all `k ≥ k₀`, `q ≥ 2`,
and `D ⊆ {1, ..., k}`, `ln (α(H(k, q, D)) * ϑ(H(k, q, D)ᶜ)) ≥ c * k`. -/
theorem binary_dichotomy (hSDP : HammingSchemeSDP) :
    ∃ (c : ℝ) (k₀ : ℕ), 0 < c ∧ ∀ (k q : ℕ) (D : Finset ℕ),
      k₀ ≤ k → 2 ≤ q →
      c * (k : ℝ) ≤ Real.log ((indepNumber (hammingGraph k q D) : ℝ) *
        lovaszTheta (hammingGraph k q D)ᶜ) := by
  -- Find k₁ such that for all k ≥ k₁:
  -- (k + 1) * (113 / 128)^(k / 32) ≤ exp(-k / 300) AND (1/2) * exp(k/768) ≥ exp(k/1600)
  have hlog_ratio : Real.log (113 / 128 : ℝ) / 32 < -(1 / 300 : ℝ) := by
    -- 113 / 128 = 1 - 15 / 128, and log(1 - u) ≤ -u, so log(113/128) ≤ -15/128,
    -- and (-15/128) / 32 = -15/4096 < -1/300 (since 15*300 = 4500 > 4096)!
    have h1 : Real.log (113 / 128 : ℝ) ≤ -(15 / 128 : ℝ) := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 113 / 128)
      linarith
    linarith
  have hev : ∀ᶠ k : ℕ in Filter.atTop,
      64 ≤ k ∧
      ((k : ℝ) + 1) * (113 / 128 : ℝ) ^ ((k : ℝ) / 32) ≤ Real.exp (-(k : ℝ) / 300) ∧
      Real.exp ((k : ℝ) / 1600) ≤ (1 / 2 : ℝ) * Real.exp ((k : ℝ) / 768) := by
    -- For the first decay: ln(k+1) + (k/32) * ln(113/128) ≤ -k/300, i.e., ln(k+1)/k ≤ -1/300 - ln(113/128)/32 > 0
    set δ : ℝ := -(1 / 300 : ℝ) - Real.log (113 / 128 : ℝ) / 32
    have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
    have hlim1 : Filter.Tendsto (fun k : ℕ => Real.log ((k : ℝ) + 1) / (k : ℝ)) Filter.atTop (nhds 0) := by
      have h0 : Filter.Tendsto (fun x : ℝ => Real.log x / x) Filter.atTop (nhds 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have h1 : Filter.Tendsto (fun k : ℕ => Real.log ((k : ℝ) + 1) / ((k : ℝ) + 1)) Filter.atTop (nhds 0) :=
        h0.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h2 : Filter.Tendsto (fun k : ℕ => ((k : ℝ) + 1) / (k : ℝ)) Filter.atTop (nhds 1) := by
        have hinv : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / (k : ℝ)) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        have hsum : Filter.Tendsto (fun k : ℕ => (1 : ℝ) + 1 / (k : ℝ)) Filter.atTop (nhds (1 + 0)) :=
          tendsto_const_nhds.add hinv
        rw [add_zero] at hsum
        refine hsum.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with k hk
        have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hk0]
      have hmul := h1.mul h2
      rw [zero_mul] at hmul
      refine hmul.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hk1]
    have hev1 : ∀ᶠ k : ℕ in Filter.atTop,
        ((k : ℝ) + 1) * (113 / 128 : ℝ) ^ ((k : ℝ) / 32) ≤ Real.exp (-(k : ℝ) / 300) := by
      filter_upwards [hlim1.eventually (gt_mem_nhds hδ_pos), Filter.eventually_ge_atTop 1] with k hk h1
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr h1
      have hlog_le : Real.log ((k : ℝ) + 1) ≤ δ * (k : ℝ) := by
        rw [div_lt_iff₀ hk_pos] at hk; linarith
      have hrhs : Real.log (((k : ℝ) + 1) * (113 / 128 : ℝ) ^ ((k : ℝ) / 32)) ≤ -(k : ℝ) / 300 := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow (by norm_num)]
        dsimp only [δ] at hlog_le
        linarith
      calc ((k : ℝ) + 1) * (113 / 128 : ℝ) ^ ((k : ℝ) / 32)
          = Real.exp (Real.log (((k : ℝ) + 1) * (113 / 128 : ℝ) ^ ((k : ℝ) / 32))) :=
            (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp (-(k : ℝ) / 300) := Real.exp_le_exp.mpr hrhs
    have hev2 : ∀ᶠ k : ℕ in Filter.atTop,
        Real.exp ((k : ℝ) / 1600) ≤ (1 / 2 : ℝ) * Real.exp ((k : ℝ) / 768) := by
      filter_upwards [Filter.eventually_ge_atTop 2000] with k hk
      have hkR : (2000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have h1 : Real.log 2 ≤ (k : ℝ) / 768 - (k : ℝ) / 1600 := by
        have hln2 : Real.log 2 < 1 := by
          calc Real.log 2 < Real.log (Real.exp 1) :=
                Real.log_lt_log (by norm_num) (by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)])
            _ = 1 := Real.log_exp 1
        linarith
      have h2 : (2 : ℝ) ≤ Real.exp ((k : ℝ) / 768 - (k : ℝ) / 1600) := by
        calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
          _ ≤ Real.exp ((k : ℝ) / 768 - (k : ℝ) / 1600) := Real.exp_le_exp.mpr h1
      rw [Real.exp_sub] at h2
      have hexp_pos : 0 < Real.exp ((k : ℝ) / 1600) := Real.exp_pos _
      rw [le_div_iff₀ hexp_pos] at h2
      linarith
    filter_upwards [Filter.eventually_ge_atTop 64, hev1, hev2] with k h64 h1 h2 using ⟨h64, h1, h2⟩
  rw [Filter.eventually_atTop] at hev
  obtain ⟨k₀, hk₀⟩ := hev
  refine ⟨1 / 1600, k₀, by norm_num, fun k q D hk hq => ?_⟩
  obtain ⟨hk64, hdecay, hexp_gap⟩ := hk₀ k hk
  -- Embed H(k, 2, D) into H(k, q, D)
  let emb : (Fin k → Fin 2) → (Fin k → Fin q) := fun x i => ⟨(x i).1, by omega⟩
  have hemb_inj : Function.Injective emb := by
    intro x y h; funext i; exact Fin.ext (congrArg (Fin.val : Fin q → ℕ) (congrFun h i))
  have hemb_dist : ∀ x y, hammingDist (emb x) (emb y) = hammingDist x y := by
    intro x y; unfold hammingDist; refine congrArg Finset.card ?_; ext i
    simp [emb, Fin.ext_iff]
  have halpha_le : (indepNumber (hammingGraph k 2 D) : ℝ) ≤ (indepNumber (hammingGraph k q D) : ℝ) := by
    refine Nat.cast_le.mpr (indepNumber_le_of_injective emb hemb_inj fun x y hadj => ?_)
    obtain ⟨hne, hmem⟩ := hadj
    exact ⟨fun h => hne (congrArg emb h), by rwa [hemb_dist] at hmem⟩
  have : Nonempty (Fin k → Fin 2) := ⟨fun _ => 0⟩
  have : Nonempty (Fin k → Fin q) := ⟨fun _ => ⟨0, by omega⟩⟩
  have htheta_le : lovaszTheta (hammingGraph k 2 D)ᶜ ≤ lovaszTheta (hammingGraph k q D)ᶜ := by
    refine lovaszTheta_le_of_embedding emb hemb_inj fun x y hnadj => ?_
    simp only [SimpleGraph.compl_adj, not_and, not_not] at hnadj ⊢
    intro hne
    have hxy : x ≠ y := fun h => hne (congrArg emb h)
    have hadj := hnadj hxy
    exact ⟨hne, by rw [hemb_dist]; exact hadj.2⟩
  have halpha2_ge1 : (1 : ℝ) ≤ (indepNumber (hammingGraph k 2 D) : ℝ) := by
    exact_mod_cast one_le_indepNumber (hammingGraph k 2 D)
  have htheta2_ge1 : (1 : ℝ) ≤ lovaszTheta (hammingGraph k 2 D)ᶜ :=
    le_trans (by exact_mod_cast one_le_indepNumber (hammingGraph k 2 D)ᶜ)
      (indepNumber_le_lovaszTheta (hammingGraph k 2 D)ᶜ)
  have hprod_le : (indepNumber (hammingGraph k 2 D) : ℝ) * lovaszTheta (hammingGraph k 2 D)ᶜ ≤
      (indepNumber (hammingGraph k q D) : ℝ) * lovaszTheta (hammingGraph k q D)ᶜ :=
    mul_le_mul halpha_le htheta_le (by linarith) (by linarith)
  -- Dichotomy on whether D contains an even integer in [k/16, k/8]
  by_cases hex : ∃ d ∈ D, Even d ∧ (k : ℝ) / 16 ≤ (d : ℝ) ∧ (d : ℝ) ≤ (k : ℝ) / 8
  · -- Case 2: even d ∈ D ∩ [k/16, k/8]
    obtain ⟨d, hdD, hd_even, hd_lo, hd_hi⟩ := hex
    have hdpos : 0 < d := by
      have hkR : (64 : ℝ) ≤ k := by exact_mod_cast hk64
      have hdR : (0 : ℝ) < d := by linarith only [hd_lo, hkR]
      exact_mod_cast hdR
    have hdk : d ≤ k := by
      have : (d : ℝ) ≤ (k : ℝ) := by linarith
      exact_mod_cast this
    have hprimal : 1 + Real.exp ((k : ℝ) / 300) ≤ lovaszTheta (hammingGraph k 2 D)ᶜ := by
      refine hSDP.binary_krawtchouk_primal k d D (Real.exp ((k : ℝ) / 300)) hdD hdpos hdk
        (Real.exp_pos _).le fun t ht => ?_
      by_cases ht_left : (t : ℝ) ≤ (k : ℝ) / 32
      · have hpos := krawtchouk_pos_left k d t (by omega) hd_hi ht_left
        have : 0 ≤ Real.exp ((k : ℝ) / 300) * krawtchouk k d t := mul_nonneg (Real.exp_pos _).le hpos.le
        linarith
      · push_neg at ht_left
        by_cases ht_right : 31 * (k : ℝ) / 32 ≤ (t : ℝ)
        · have hkt_left : ((k - t : ℕ) : ℝ) ≤ (k : ℝ) / 32 := by rw [Nat.cast_sub ht]; linarith
          have hpos := krawtchouk_pos_left k d (k - t) (by omega) hd_hi hkt_left
          have hsym := krawtchouk_symm k d t ht
          have hev_pow : (-1 : ℝ) ^ d = 1 := hd_even.neg_one_pow
          rw [hev_pow, one_mul] at hsym
          have hpos' : 0 < krawtchouk k d t := by linarith
          have : 0 ≤ Real.exp ((k : ℝ) / 300) * krawtchouk k d t := mul_nonneg (Real.exp_pos _).le hpos'.le
          linarith
        · push_neg at ht_right
          have hmid := (krawtchouk_middle_decay k d t hk64 hd_lo hd_hi ht_left ht_right).trans hdecay
          have hlo : -Real.exp (-(k : ℝ) / 300) ≤ krawtchouk k d t := (abs_le.mp hmid).1
          have hmul := mul_le_mul_of_nonneg_left hlo (Real.exp_pos ((k : ℝ) / 300)).le
          rw [mul_neg, ← Real.exp_add] at hmul
          have hzero : (k : ℝ) / 300 + -(k : ℝ) / 300 = 0 := by ring
          rw [hzero, Real.exp_zero] at hmul
          linarith
    have hexp_le : Real.exp ((k : ℝ) / 1600) ≤
        (indepNumber (hammingGraph k q D) : ℝ) * lovaszTheta (hammingGraph k q D)ᶜ := by
      have h1 : Real.exp ((k : ℝ) / 1600) ≤ Real.exp ((k : ℝ) / 300) :=
        Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
      have h2 : Real.exp ((k : ℝ) / 300) ≤
          (indepNumber (hammingGraph k 2 D) : ℝ) * lovaszTheta (hammingGraph k 2 D)ᶜ := by
        nlinarith [Real.exp_pos ((k : ℝ) / 300)]
      exact h1.trans (h2.trans hprod_le)
    calc (1 / 1600 : ℝ) * (k : ℝ) = Real.log (Real.exp ((k : ℝ) / 1600)) := by
          rw [Real.log_exp]; ring
      _ ≤ Real.log ((indepNumber (hammingGraph k q D) : ℝ) * lovaszTheta (hammingGraph k q D)ᶜ) :=
          Real.log_le_log (Real.exp_pos _) hexp_le
  · -- Case 1: no even d ∈ D ∩ [k/16, k/8]
    push_neg at hex
    have hcase1 := binary_dichotomy_case1 k D hk64 (fun d hdD hev h => not_le.mpr (hex d hdD hev h.1) h.2)
    have hexp_le : Real.exp ((k : ℝ) / 1600) ≤
        (indepNumber (hammingGraph k q D) : ℝ) * lovaszTheta (hammingGraph k q D)ᶜ := by
      have h1 : Real.exp ((k : ℝ) / 1600) ≤ (indepNumber (hammingGraph k 2 D) : ℝ) :=
        hexp_gap.trans hcase1
      have h2 : (indepNumber (hammingGraph k 2 D) : ℝ) ≤
          (indepNumber (hammingGraph k 2 D) : ℝ) * lovaszTheta (hammingGraph k 2 D)ᶜ := by
        nlinarith
      exact h1.trans (h2.trans hprod_le)
    calc (1 / 1600 : ℝ) * (k : ℝ) = Real.log (Real.exp ((k : ℝ) / 1600)) := by
          rw [Real.log_exp]; ring
      _ ≤ Real.log ((indepNumber (hammingGraph k q D) : ℝ) * lovaszTheta (hammingGraph k q D)ᶜ) :=
          Real.log_le_log (Real.exp_pos _) hexp_le

end InfoTheory.PaperProofs.ShannonCapacityComplementProduct

