import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.WreathDichotomy
import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.BallPacking
import InfoTheory.Known.Coding
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Explicit (non-asymptotic) forms of the two regimes of Theorem 5 used on the small-`p`
route.

* `regime3`: if the wreath orbit code succeeds with probability at least `λ`, then all but at
  most `ln(1/λ)/τ` blocks have error at most `τ`; blocks with error at most `τ` are assumed to
  have rate at most `r` (this is where Theorem 2 enters), so
  `log₂ |w (N ≀ S_m)| ≤ log₂ m! + m B r + B ln(1/λ)/τ`.
* `regime1`: the matching dichotomy with distance cap `D` and `t` moves. If
  `ln(1/λ) < t p^{2D}`, the first alternative is impossible, and the count of
  `card_orb_wreath_le_mask` with an entropy bound for `C(m, |X|)` gives
  `log₂ |w (N ≀ S_m)| ≤ m δ (log₂(1/δ) + 2) + δ m B + m ℓ` whenever every code of
  distance more than `D` has at most `2^ℓ` words.

Two code-size bounds feed `regime1`: `card_le_of_dist_gt_two_mul` (ball packing with
`C(B, r) ≥ 2^{12 r}` for `2^{13} r ≤ B`) and `card_le_one_of_dist_gt` (distance more than the
length). -/

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.OrbitalCodesBscConverse

open InfoTheory Real
open scoped BigOperators

section Binomial

/-- Entropy bound for a binomial coefficient: `C(n, j) ≤ 2^{n δ (log₂(1/δ) + 2)}` for
`j ≤ δ n`, `0 < δ ≤ 1/2`. -/
theorem choose_le_two_rpow {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1 / 2) (n j : ℕ)
    (hj : (j : ℝ) ≤ δ * n) :
    (n.choose j : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (δ * (logb 2 (1 / δ) + 2))) := by
  have hδ1 : 0 < 1 - δ := by linarith
  set E := Real.exp (n * (δ * Real.log δ + (1 - δ) * Real.log (1 - δ)))
  have hK := InfoTheory.Known.sum_choose_mul_exp_le_one h0 h1 n j hj
  have hE : 0 < E := Real.exp_pos _
  have hsum : (n.choose j : ℝ) ≤ ∑ i ∈ Finset.range (j + 1), (n.choose i : ℝ) :=
    Finset.single_le_sum (f := fun i => (n.choose i : ℝ)) (fun i _ => Nat.cast_nonneg _)
      (Finset.self_mem_range_succ j)
  have h1E : (n.choose j : ℝ) ≤ E⁻¹ := by
    have hCE : (n.choose j : ℝ) * E ≤ 1 := (mul_le_mul_of_nonneg_right hsum hE.le).trans hK
    calc (n.choose j : ℝ) = (n.choose j : ℝ) * E * E⁻¹ := by field_simp
      _ ≤ 1 * E⁻¹ := mul_le_mul_of_nonneg_right hCE (inv_nonneg.mpr hE.le)
      _ = E⁻¹ := one_mul _
  refine h1E.trans ?_
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_neg]
  apply Real.exp_le_exp.mpr
  -- `-(1-δ) ln(1-δ) ≤ δ ≤ 2 δ ln 2`
  have hl1 : -Real.log (1 - δ) ≤ δ / (1 - δ) := by
    have := Real.one_sub_inv_le_log_of_pos hδ1
    rw [show 1 - (1 - δ)⁻¹ = -(δ / (1 - δ)) by field_simp; ring] at this
    linarith
  have hl2 : -((1 - δ) * Real.log (1 - δ)) ≤ δ := by
    have := mul_le_mul_of_nonneg_left hl1 hδ1.le
    rw [mul_div_cancel₀ _ hδ1.ne'] at this
    linarith
  have hln2 : (1 : ℝ) / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hlogb : logb 2 (1 / δ) * Real.log 2 = -Real.log δ := by
    rw [logb, div_mul_cancel₀ _ (Real.log_pos (by norm_num)).ne', one_div, Real.log_inv]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have key : -(δ * Real.log δ + (1 - δ) * Real.log (1 - δ)) ≤
      Real.log 2 * (δ * (logb 2 (1 / δ) + 2)) := by
    nlinarith
  calc -(↑n * (δ * Real.log δ + (1 - δ) * Real.log (1 - δ)))
      = n * (-(δ * Real.log δ + (1 - δ) * Real.log (1 - δ))) := by ring
    _ ≤ n * (Real.log 2 * (δ * (logb 2 (1 / δ) + 2))) := mul_le_mul_of_nonneg_left key hn
    _ = Real.log 2 * (↑n * (δ * (logb 2 (1 / δ) + 2))) := by ring

/-- `2^{12 r} ≤ C(B, r)` when `2^{13} r ≤ B`. -/
theorem two_pow_le_choose {B r : ℕ} (hr : 2 ^ 13 * r ≤ B) : 2 ^ (12 * r) ≤ B.choose r := by
  have hfac := Nat.factorial_pos r
  have hdesc : (B + 1 - r) ^ r ≤ B.choose r * r.factorial := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.pow_sub_le_descFactorial B r
  have hbase : 2 ^ 12 * r ≤ B + 1 - r := by omega
  have h1 : 2 ^ (12 * r) * r.factorial ≤ (2 ^ 12 * r) ^ r := by
    rw [mul_pow, pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.factorial_le_pow r)
  have h2 : (2 ^ 12 * r) ^ r ≤ (B + 1 - r) ^ r := Nat.pow_le_pow_left hbase r
  exact Nat.le_of_mul_le_mul_right (h1.trans (h2.trans hdesc)) hfac

/-- Ball packing with an explicit binomial: a code of distance more than `2r`, with
`2^{13} r ≤ B`, has `|C| 2^{12 r} ≤ 2^B`. -/
theorem card_le_of_dist_gt_two_mul {B : ℕ} (C : Finset (Fin B → Bool)) (r : ℕ)
    (hr : 2 ^ 13 * r ≤ B)
    (hC : ∀ u ∈ C, ∀ u' ∈ C, u ≠ u' → 2 * r < hammingDist u u') :
    C.card * 2 ^ (12 * r) ≤ 2 ^ B :=
  (Nat.mul_le_mul_left _ (two_pow_le_choose hr)).trans (card_mul_choose_le C r hC)

/-- A code whose distinct words are farther apart than the length has at most one word. -/
theorem card_le_one_of_dist_gt {B : ℕ} (C : Finset (Fin B → Bool))
    (hC : ∀ u ∈ C, ∀ u' ∈ C, u ≠ u' → B < hammingDist u u') : C.card ≤ 1 := by
  rw [Finset.card_le_one]
  intro u hu u' hu'
  by_contra hne
  have h1 := hC u hu u' hu' hne
  have h2 : hammingDist u u' ≤ B := by
    simpa using hammingDist_le_card_fintype (x := u) (y := u')
  omega

end Binomial

section Regimes

variable {m B : ℕ}
variable (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)

/-- If `λ ≤ ∏ (1 - ε_i)` with `ε_i ∈ [0, 1]`, then `∑ ε_i ≤ ln(1/λ)`. -/
theorem sum_le_log_of_le_prod {κ : Type*} (s : Finset κ) (ε : κ → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ ε i) (h1 : ∀ i ∈ s, ε i ≤ 1) {lam : ℝ} (hl : 0 < lam)
    (h : lam ≤ ∏ i ∈ s, (1 - ε i)) : ∑ i ∈ s, ε i ≤ Real.log (1 / lam) := by
  have hprod : ∏ i ∈ s, (1 - ε i) ≤ Real.exp (-∑ i ∈ s, ε i) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun i hi => by linarith [h1 i hi]) (fun i _ => ?_)
    have := Real.add_one_le_exp (-ε i)
    linarith
  have := Real.log_le_log hl (h.trans hprod)
  rw [Real.log_exp] at this
  rw [one_div, Real.log_inv]
  linarith

/-- If `λ ≤ (1 - y)^t` with `y ∈ [0, 1]`, then `t y ≤ ln(1/λ)`. -/
theorem mul_le_log_of_le_pow {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (t : ℕ) {lam : ℝ}
    (hl : 0 < lam) (h : lam ≤ (1 - y) ^ t) : t * y ≤ Real.log (1 / lam) := by
  have := sum_le_log_of_le_prod (Finset.range t) (fun _ => y) (fun _ _ => hy0) (fun _ _ => hy1)
    hl (by simpa using h)
  simpa using this

theorem one_le_card_orb {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → Bool)
    (G : Subgroup (Equiv.Perm ι)) : (1 : ℝ) ≤ (orb v G).card := by
  exact_mod_cast (orb_nonempty v G).card_pos

theorem logb_card_le_card {B : ℕ} (C : Finset (Fin B → Bool)) (hC : C.Nonempty) :
    logb 2 (C.card : ℝ) ≤ B := by
  have h1 : (C.card : ℝ) ≤ 2 ^ (B : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast (Finset.card_le_univ C).trans (by simp)
  have hpos : (0 : ℝ) < C.card := by exact_mod_cast hC.card_pos
  calc logb 2 (C.card : ℝ) ≤ logb 2 ((2 : ℝ) ^ (B : ℝ)) :=
        Real.logb_le_logb_of_le (by norm_num) hpos h1
    _ = B := by rw [Real.logb_rpow (by norm_num) (by norm_num)]

/-- **Regime 3, explicit form.** -/
theorem regime3 (N : Subgroup (Equiv.Perm (Fin B))) (w : Fin m × Fin B → Bool)
    {lam τ r : ℝ} (hl : 0 < lam) (hτ : 0 < τ) (hr : 0 ≤ r)
    (hs : lam ≤ succ p hp0 hp1 (Fin m × Fin B) (orb w (wreath N)))
    (hgood : ∀ i, 1 - succ p hp0 hp1 (Fin B) (orb (blockWord w i) N) ≤ τ →
      logb 2 ((orb (blockWord w i) N).card : ℝ) ≤ B * r) :
    logb 2 ((orb w (wreath N)).card : ℝ) ≤
      logb 2 (m.factorial : ℝ) + m * B * r + Real.log (1 / lam) / τ * B := by
  classical
  set U : Fin m → Finset (Fin B → Bool) := fun i => orb (blockWord w i) N
  set ε : Fin m → ℝ := fun i => 1 - succ p hp0 hp1 (Fin B) (U i)
  have hε0 : ∀ i, 0 ≤ ε i := fun i => by
    have := succ_orb_le_one p hp0 hp1 (blockWord w i) N; simp only [ε, U]; linarith
  have hε1 : ∀ i, ε i ≤ 1 := fun i => by
    have := succ_orb_nonneg p hp0 hp1 (blockWord w i) N; simp only [ε, U]; linarith
  -- the sum of the block errors
  have hsum : ∑ i, ε i ≤ Real.log (1 / lam) := by
    refine sum_le_log_of_le_prod Finset.univ ε (fun i _ => hε0 i) (fun i _ => hε1 i) hl ?_
    refine hs.trans ((succ_orb_wreath_le_prod p hp0 hp1 N w).trans_eq ?_)
    exact Finset.prod_congr rfl fun i _ => by simp [ε, U]
  -- the bad set
  set bad := Finset.univ.filter fun i => τ < ε i
  have hbad : (bad.card : ℝ) * τ ≤ Real.log (1 / lam) := by
    calc (bad.card : ℝ) * τ = ∑ _i ∈ bad, τ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ bad, ε i := Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2.le
      _ ≤ ∑ i, ε i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun i _ _ => hε0 i)
      _ ≤ _ := hsum
  -- termwise bound on block rates
  have hterm : ∀ i, logb 2 ((U i).card : ℝ) ≤ B * r + if i ∈ bad then (B : ℝ) else 0 := by
    intro i
    by_cases hi : i ∈ bad
    · rw [if_pos hi]
      have := logb_card_le_card (U i) (orb_nonempty _ _)
      have : (0 : ℝ) ≤ B * r := mul_nonneg (Nat.cast_nonneg _) hr
      linarith
    · rw [if_neg hi, add_zero]
      have hn : ¬ (τ < ε i) := by simpa [bad] using hi
      exact hgood i (le_of_not_gt hn)
  have hcard := card_orb_wreath_le N w
  have hpos : ∀ i, (0 : ℝ) < (U i).card := fun i => by exact_mod_cast (orb_nonempty _ _).card_pos
  have hfac : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  have hprodpos : (0 : ℝ) < ∏ i, ((U i).card : ℝ) := Finset.prod_pos fun i _ => hpos i
  calc logb 2 ((orb w (wreath N)).card : ℝ)
      ≤ logb 2 ((m.factorial : ℝ) * ∏ i, ((U i).card : ℝ)) := by
        refine Real.logb_le_logb_of_le (by norm_num) (by
          have := one_le_card_orb w (wreath N); linarith) ?_
        exact_mod_cast hcard
    _ = logb 2 (m.factorial : ℝ) + ∑ i, logb 2 ((U i).card : ℝ) := by
        rw [Real.logb_mul hfac.ne' hprodpos.ne', Real.logb_prod]
        intro i _; exact (hpos i).ne'
    _ ≤ logb 2 (m.factorial : ℝ) + ∑ i, (B * r + if i ∈ bad then (B : ℝ) else 0) := by
        gcongr with i; exact hterm i
    _ = logb 2 (m.factorial : ℝ) + m * B * r + bad.card * B := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_ite_mem, Finset.univ_inter,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
        ring
    _ ≤ logb 2 (m.factorial : ℝ) + m * B * r + Real.log (1 / lam) / τ * B := by
        have hB : (0 : ℝ) ≤ B := Nat.cast_nonneg _
        have : (bad.card : ℝ) ≤ Real.log (1 / lam) / τ := by
          rw [le_div_iff₀ hτ]; exact hbad
        nlinarith

/-- **Regime 1, explicit form.** -/
theorem regime1 (hp : p ≤ 1 / 2) (N : Subgroup (Equiv.Perm (Fin B))) (w : Fin m × Fin B → Bool)
    (D t : ℕ) {lam δ ℓ : ℝ} (hl : 0 < lam) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (ht : 2 * (t : ℝ) ≤ δ * m) (hℓ : 0 ≤ ℓ)
    (hs : lam ≤ succ p hp0 hp1 (Fin m × Fin B) (orb w (wreath N)))
    (hcase : Real.log (1 / lam) < t * p ^ (2 * D))
    (hpack : ∀ Dc : Finset (Fin B → Bool),
      (∀ u ∈ Dc, ∀ u' ∈ Dc, u ≠ u' → D < hammingDist u u') → (Dc.card : ℝ) ≤ 2 ^ ℓ) :
    logb 2 ((orb w (wreath N)).card : ℝ) ≤
      m * (δ * (logb 2 (1 / δ) + 2)) + δ * m * B + m * ℓ := by
  rcases dichotomy p hp0 hp1 hp N w D t with h1 | ⟨X, hX, Dc, hDc, hdist⟩
  · exfalso
    have hy0 : 0 ≤ p ^ (2 * D) := pow_nonneg hp0 _
    have hy1 : p ^ (2 * D) ≤ 1 := pow_le_one₀ hp0 hp1
    have := mul_le_log_of_le_pow hy0 hy1 t hl (hs.trans h1)
    linarith
  · have hc := card_orb_wreath_le_mask N w X Dc hDc
    have hXr : (X.card : ℝ) ≤ δ * m := by
      have : (X.card : ℝ) < 2 * t := by exact_mod_cast hX
      linarith
    have hXm : X.card ≤ m := by
      simpa using Finset.card_le_univ X
    have hch := choose_le_two_rpow hδ0 hδ1 m X.card hXr
    have hDc' := hpack Dc hdist
    have h2 : ((2 : ℝ) ^ B) ^ X.card ≤ (2 : ℝ) ^ (δ * m * B) := by
      rw [← pow_mul, ← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast
      nlinarith [(Nat.cast_nonneg B : (0 : ℝ) ≤ B)]
    have h3 : (Dc.card : ℝ) ^ (m - X.card) ≤ (2 : ℝ) ^ (m * ℓ) := by
      calc (Dc.card : ℝ) ^ (m - X.card) ≤ ((2 : ℝ) ^ ℓ) ^ (m - X.card) :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hDc' _
        _ = (2 : ℝ) ^ (((m - X.card : ℕ) : ℝ) * ℓ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm]
        _ ≤ (2 : ℝ) ^ (m * ℓ) := by
            apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
            have : ((m - X.card : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m X.card
            nlinarith
    have hcR : ((orb w (wreath N)).card : ℝ) ≤
        (2 : ℝ) ^ ((m : ℝ) * (δ * (logb 2 (1 / δ) + 2))) * (2 : ℝ) ^ (δ * m * B) *
          (2 : ℝ) ^ (m * ℓ) := by
      calc ((orb w (wreath N)).card : ℝ)
          ≤ (m.choose X.card : ℝ) * (((2 : ℝ) ^ B) ^ X.card * (Dc.card : ℝ) ^ (m - X.card)) := by
            exact_mod_cast hc
        _ ≤ _ := by
            rw [← mul_assoc]
            refine mul_le_mul (mul_le_mul hch h2 (by positivity) (by positivity)) h3
              (by positivity) (by positivity)
    have hpos : (0 : ℝ) < ((orb w (wreath N)).card : ℝ) := by
      have := one_le_card_orb w (wreath N); linarith
    calc logb 2 ((orb w (wreath N)).card : ℝ)
        ≤ logb 2 ((2 : ℝ) ^ ((m : ℝ) * (δ * (logb 2 (1 / δ) + 2))) * (2 : ℝ) ^ (δ * m * B) *
            (2 : ℝ) ^ (m * ℓ)) := Real.logb_le_logb_of_le (by norm_num) hpos hcR
      _ = _ := by
        rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num),
          Real.logb_rpow (by norm_num) (by norm_num)]

end Regimes

end InfoTheory.PaperProofs.OrbitalCodesBscConverse
