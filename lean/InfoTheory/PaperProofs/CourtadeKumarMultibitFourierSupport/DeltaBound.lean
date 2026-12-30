import InfoTheory.PaperProofs.CourtadeKumarMultibitFourierSupport.Rescaled
import InfoTheory.PaperProofs.CourtadeKumarMultibitFourierSupport.Trig

/-!
# Lower bound for `Δ(w) = 1 + Q - 12 P` (Appendix A)

For `|w_i| ≤ α < 3/2` and `∑ w_i² = s ≤ 4`, given numbers `P̂, Ê, q₀` with
`exp(-π² s/8) ≤ P̂`, `sin²(π(α-1)/2) exp(-π²(s-2α²)/8) ≤ P̂` (if `α > 1`),
`exp(-π²(s-α²)/2) ≤ Ê`, and `((1-q₀)/2)³ ≤ P̂²`,
`Δ(w) ≥ min(1 - 12P̂, 1 - Ê - 12P̂, 1 - q₀³ - 12P̂, 0)`.
-/

open scoped BigOperators
open Real

namespace InfoTheory.PaperProofs.CourtadeKumarMultibitFourier

theorem prod_of_nonpos {ι : Type*} (T : Finset ι) (f : ι → ℝ) (h : ∀ i ∈ T, f i ≤ 0) :
    ∏ i ∈ T, f i = (-1) ^ T.card * ∏ i ∈ T, |f i| := by
  rw [← Finset.prod_neg]
  exact Finset.prod_congr rfl fun i hi => by rw [abs_of_nonpos (h i hi), neg_neg]

theorem prod_abs_le_three {n : ℕ} (f : Fin n → ℝ) (hf : ∀ i, |f i| ≤ 1) {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∏ i, |f i| ≤ |f a| * |f b| * |f c| := by
  classical
  set T : Finset (Fin n) := {a, b, c}
  have hT : T ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.prod_sdiff hT]
  have h3 : ∏ i ∈ T, |f i| = |f a| * |f b| * |f c| := by
    simp only [T]
    rw [Finset.prod_insert (by simp [hab, hac]), Finset.prod_insert (by simp [hbc]),
      Finset.prod_singleton]; ring
  rw [h3]
  have h1 : ∏ i ∈ Finset.univ \ T, |f i| ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ => abs_nonneg _) (fun i _ => hf i)
  have h0 : 0 ≤ |f a| * |f b| * |f c| := by positivity
  nlinarith

theorem prod_cos_half_le {n : ℕ} (w : Fin n → ℝ) (s : Finset (Fin n))
    (h : ∀ i ∈ s, |w i| ≤ 1) :
    ∏ i ∈ s, Real.cos (π * w i / 2) ≤ Real.exp (-(π ^ 2 * (∑ i ∈ s, w i ^ 2) / 8)) := by
  have e : -(π ^ 2 * (∑ i ∈ s, w i ^ 2) / 8) = ∑ i ∈ s, -(π ^ 2 * w i ^ 2 / 8) := by
    rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib]
  rw [e, Real.exp_sum]
  apply Finset.prod_le_prod₀
  · intro i hi; exact cos_half_nonneg (h i hi)
  · intro i hi; exact (le_abs_self _).trans (abs_cos_half_le (h i hi))

theorem prod_abs_cos_full_le {n : ℕ} (w : Fin n → ℝ) (s : Finset (Fin n))
    (h : ∀ i ∈ s, |w i| ≤ 1 / 2) :
    ∏ i ∈ s, |Real.cos (π * w i)| ≤ Real.exp (-(π ^ 2 * (∑ i ∈ s, w i ^ 2) / 2)) := by
  have e : -(π ^ 2 * (∑ i ∈ s, w i ^ 2) / 2) = ∑ i ∈ s, -(π ^ 2 * w i ^ 2 / 2) := by
    rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib]
  rw [e, Real.exp_sum]
  apply Finset.prod_le_prod₀
  · intro i _; exact abs_nonneg _
  · intro i hi; exact abs_cos_full_le (h i hi)

/-- Upper bound on `P(w)`. -/
theorem Pw_le {n : ℕ} (w : Fin n → ℝ) {α P : ℝ} (hα : α < 3 / 2) (hw : ∀ i, |w i| ≤ α)
    (hs4 : ∑ i, w i ^ 2 ≤ 4)
    (hP1 : Real.exp (-(π ^ 2 * (∑ i, w i ^ 2) / 8)) ≤ P)
    (hP2 : 1 < α → Real.sin (π * (α - 1) / 2) ^ 2 *
      Real.exp (-(π ^ 2 * (∑ i, w i ^ 2 - 2 * α ^ 2) / 8)) ≤ P) :
    Pw w ≤ P := by
  classical
  have hpi := Real.pi_pos
  have hP0 : 0 ≤ P := (Real.exp_pos _).le.trans hP1
  set K := Finset.univ.filter (fun i => 1 < |w i|) with hK
  set c : Fin n → ℝ := fun i => Real.cos (π * w i / 2)
  have hsplit : Pw w = (∏ i ∈ K, c i) * ∏ i ∈ Finset.univ.filter (fun i => ¬ 1 < |w i|), c i := by
    unfold Pw; rw [Finset.prod_filter_mul_prod_filter_not]
  have hKneg : ∀ i ∈ K, c i ≤ 0 := fun i hi => by
    simp only [hK, Finset.mem_filter] at hi
    exact (cos_half_neg hi.2 (by linarith [hw i])).le
  have hrest_nn : 0 ≤ ∏ i ∈ Finset.univ.filter (fun i => ¬ 1 < |w i|), c i :=
    Finset.prod_nonneg fun i hi => by
      simp only [Finset.mem_filter, not_lt] at hi; exact cos_half_nonneg hi.2
  have hrest_le : ∏ i ∈ Finset.univ.filter (fun i => ¬ 1 < |w i|), c i ≤
      Real.exp (-(π ^ 2 * (∑ i ∈ Finset.univ.filter (fun i => ¬ 1 < |w i|), w i ^ 2) / 8)) :=
    prod_cos_half_le w _ fun i hi => by
      simp only [Finset.mem_filter, not_lt] at hi; exact hi.2
  have hsumK : ∑ i, w i ^ 2 = ∑ i ∈ K, w i ^ 2 +
      ∑ i ∈ Finset.univ.filter (fun i => ¬ 1 < |w i|), w i ^ 2 :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hKsq : ∀ i ∈ K, 1 < w i ^ 2 := fun i hi => by
    simp only [hK, Finset.mem_filter] at hi
    have := hi.2; rw [← sq_abs]; nlinarith
  have hKcard : K.card ≤ 3 := by
    by_contra h
    push_neg at h
    have h1 : (K.card : ℝ) ≤ ∑ i ∈ K, w i ^ 2 := by
      rw [← mul_one (K.card : ℝ), ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun i hi => (hKsq i hi).le
    have h2 : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i => ¬ 1 < |w i|), w i ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h4 : (4:ℝ) ≤ K.card := by exact_mod_cast h
    -- strictness: K nonempty so the sum is > card
    obtain ⟨j, hj⟩ : K.Nonempty := Finset.card_pos.mp (by omega)
    have hstrict : (K.card : ℝ) < ∑ i ∈ K, w i ^ 2 := by
      rw [← mul_one (K.card : ℝ), ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_lt_sum (fun i hi => (hKsq i hi).le) ⟨j, hj, hKsq j hj⟩
    linarith
  rw [hsplit, prod_of_nonpos K c hKneg]
  rcases Nat.even_or_odd K.card with hev | hodd
  · rw [hev.neg_one_pow, one_mul]
    -- K.card ∈ {0, 2}
    have hc2 : K.card = 0 ∨ K.card = 2 := by
      obtain ⟨k, hk⟩ := hev; omega
    rcases hc2 with h0 | h2
    · rw [Finset.card_eq_zero.mp h0, Finset.prod_empty, one_mul]
      refine hrest_le.trans (le_trans ?_ hP1)
      have hK0 : ∑ i ∈ K, w i ^ 2 = 0 := by rw [Finset.card_eq_zero.mp h0, Finset.sum_empty]
      rw [hsumK, hK0, zero_add]
    · obtain ⟨j, hj⟩ : K.Nonempty := Finset.card_pos.mp (by omega)
      have hα1 : 1 < α := by
        simp only [hK, Finset.mem_filter] at hj; linarith [hw j]
      have hσ : ∀ i ∈ K, |c i| ≤ Real.sin (π * (α - 1) / 2) := fun i hi => by
        simp only [hK, Finset.mem_filter] at hi
        exact abs_cos_half_le_sin hi.2.le (hw i) (by linarith)
      have hσ0 : 0 ≤ Real.sin (π * (α - 1) / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by nlinarith)
      have hprodK : ∏ i ∈ K, |c i| ≤ Real.sin (π * (α - 1) / 2) ^ 2 := by
        calc ∏ i ∈ K, |c i| ≤ ∏ _i ∈ K, Real.sin (π * (α - 1) / 2) :=
              Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) hσ
          _ = _ := by rw [Finset.prod_const, h2]
      have hsumK2 : ∑ i ∈ K, w i ^ 2 ≤ 2 * α ^ 2 := by
        calc ∑ i ∈ K, w i ^ 2 ≤ ∑ _i ∈ K, α ^ 2 := Finset.sum_le_sum fun i _ => by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hw i) 2
          _ = 2 * α ^ 2 := by rw [Finset.sum_const, h2, nsmul_eq_mul]; norm_num
      have hexp : Real.exp (-(π ^ 2 * (∑ i ∈ Finset.univ.filter (fun i => ¬ 1 < |w i|),
          w i ^ 2) / 8)) ≤ Real.exp (-(π ^ 2 * (∑ i, w i ^ 2 - 2 * α ^ 2) / 8)) := by
        rw [Real.exp_le_exp, hsumK]
        have := mul_le_mul_of_nonneg_left hsumK2 (sq_nonneg π)
        nlinarith
      calc (∏ i ∈ K, |c i|) * ∏ i ∈ Finset.univ.filter (fun i => ¬ 1 < |w i|), c i
          ≤ Real.sin (π * (α - 1) / 2) ^ 2 *
              Real.exp (-(π ^ 2 * (∑ i, w i ^ 2 - 2 * α ^ 2) / 8)) :=
            mul_le_mul hprodK (hrest_le.trans hexp) hrest_nn (by positivity)
        _ ≤ P := hP2 hα1
  · rw [hodd.neg_one_pow]
    have : 0 ≤ ∏ i ∈ K, |c i| := Finset.prod_nonneg fun _ _ => abs_nonneg _
    nlinarith

/-- **Appendix A lower bound for `Δ`.** -/
theorem Δw_lower {n : ℕ} (w : Fin n → ℝ) {α P E q₀ : ℝ} (hα : α < 3 / 2)
    (hw : ∀ i, |w i| ≤ α) (hPw : Pw w ≤ P) (hP0 : 0 ≤ P)
    (hE : Real.exp (-(π ^ 2 * (∑ i, w i ^ 2 - α ^ 2) / 2)) ≤ E)
    (hq0 : 0 ≤ q₀) (hq1 : q₀ ≤ 1) (hcert : ((1 - q₀) / 2) ^ 3 ≤ P ^ 2) :
    min (min (1 - 12 * P) (1 - E - 12 * P)) (min (1 - q₀ ^ 3 - 12 * P) 0) ≤ Δw w := by
  classical
  have hpi := Real.pi_pos
  unfold Δw
  rcases le_total 0 (Qw w) with hQ | hQ
  · exact (min_le_left _ _).trans ((min_le_left _ _).trans (by linarith))
  set N := Finset.univ.filter (fun i => Real.cos (π * w i) < 0) with hN
  set q : Fin n → ℝ := fun i => Real.cos (π * w i)
  have hQsplit : Qw w = (∏ i ∈ N, q i) * ∏ i ∈ Finset.univ.filter
      (fun i => ¬ Real.cos (π * w i) < 0), q i := by
    unfold Qw; rw [Finset.prod_filter_mul_prod_filter_not]
  have hrest_nn : 0 ≤ ∏ i ∈ Finset.univ.filter (fun i => ¬ Real.cos (π * w i) < 0), q i :=
    Finset.prod_nonneg fun i hi => by simpa using (Finset.mem_filter.mp hi).2
  have hNneg : ∀ i ∈ N, q i ≤ 0 := fun i hi => (Finset.mem_filter.mp hi).2.le
  have habsQ : ∀ i, |q i| ≤ 1 := fun i => Real.abs_cos_le_one _
  -- coordinates outside N satisfy |w_i| ≤ 1/2
  have hsmall : ∀ i, i ∉ N → |w i| ≤ 1 / 2 := by
    intro i hi
    by_contra h
    push_neg at h
    have : Real.cos (π * w i) < 0 := by
      rw [← Real.cos_abs, abs_mul, abs_of_pos hpi]
      apply Real.cos_neg_of_pi_div_two_lt_of_lt <;> nlinarith [hw i]
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, this⟩)
  rcases Nat.even_or_odd N.card with hev | hodd
  · -- even number of negative factors: Q ≥ 0, contradiction unless Q = 0
    rw [hQsplit, prod_of_nonpos N q hNneg, hev.neg_one_pow, one_mul] at hQ
    have : 0 ≤ (∏ i ∈ N, |q i|) *
        ∏ i ∈ Finset.univ.filter (fun i => ¬ Real.cos (π * w i) < 0), q i :=
      mul_nonneg (Finset.prod_nonneg fun _ _ => abs_nonneg _) hrest_nn
    have hQ0 : Qw w = 0 := by
      rw [hQsplit, prod_of_nonpos N q hNneg, hev.neg_one_pow, one_mul]; linarith
    rw [hQ0]
    exact (min_le_left _ _).trans ((min_le_left _ _).trans (by linarith))
  · obtain ⟨k, hk⟩ := hodd
    rcases Nat.lt_or_ge N.card 3 with hlt | hge
    · -- exactly one negative factor
      have h1 : N.card = 1 := by omega
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp h1
      have hQabs : |Qw w| ≤ Real.exp (-(π ^ 2 * (∑ i, w i ^ 2 - α ^ 2) / 2)) := by
        unfold Qw
        rw [Finset.abs_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
        have hrest : ∏ i ∈ Finset.univ.erase j, |Real.cos (π * w i)| ≤
            Real.exp (-(π ^ 2 * (∑ i ∈ Finset.univ.erase j, w i ^ 2) / 2)) := by
          apply prod_abs_cos_full_le
          intro i hi
          have hiN : i ∉ N := by
            rw [hj]; simp only [Finset.mem_singleton]; exact Finset.ne_of_mem_erase hi
          exact hsmall i hiN
        have hsum := Finset.add_sum_erase Finset.univ (fun i => w i ^ 2) (Finset.mem_univ j)
        have hwj : w j ^ 2 ≤ α ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hw j) 2
        have hexp : Real.exp (-(π ^ 2 * (∑ i ∈ Finset.univ.erase j, w i ^ 2) / 2)) ≤
            Real.exp (-(π ^ 2 * (∑ i, w i ^ 2 - α ^ 2) / 2)) := by
          rw [Real.exp_le_exp, ← hsum]
          have := mul_le_mul_of_nonneg_left hwj (sq_nonneg π)
          nlinarith
        calc |Real.cos (π * w j)| * ∏ i ∈ Finset.univ.erase j, |Real.cos (π * w i)|
            ≤ 1 * Real.exp (-(π ^ 2 * (∑ i, w i ^ 2 - α ^ 2) / 2)) :=
              mul_le_mul (Real.abs_cos_le_one _) (hrest.trans hexp)
                (Finset.prod_nonneg fun _ _ => abs_nonneg _) zero_le_one
          _ = _ := one_mul _
      have := neg_abs_le (Qw w)
      refine (min_le_left _ _).trans ((min_le_right _ _).trans ?_)
      linarith
    · -- at least three negative factors
      obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp (by omega : 2 < N.card)
      have hqa := (Finset.mem_filter.mp ha).2
      have hqb := (Finset.mem_filter.mp hb).2
      have hqc := (Finset.mem_filter.mp hc).2
      obtain ⟨G, hG0, hG1, hGprod, hGam⟩ := amgm_three (q₁ := -q a) (q₂ := -q b) (q₃ := -q c)
        (by simp only [q]; linarith) (by simp only [q]; linarith) (by simp only [q]; linarith)
        (by simp only [q]; linarith [Real.neg_one_le_cos (π * w a)])
        (by simp only [q]; linarith [Real.neg_one_le_cos (π * w b)])
        (by simp only [q]; linarith [Real.neg_one_le_cos (π * w c)])
      -- |Q| ≤ G³
      have hQabs : |Qw w| ≤ G ^ 3 := by
        unfold Qw; rw [Finset.abs_prod]
        refine (prod_abs_le_three q habsQ hab hac hbc).trans (le_of_eq ?_)
        rw [← hGprod, abs_of_neg hqa, abs_of_neg hqb, abs_of_neg hqc]
      -- |P| ≤ √(((1-G)/2)³)
      set p : Fin n → ℝ := fun i => Real.cos (π * w i / 2)
      have hp1 : ∀ i, |p i| ≤ 1 := fun i => Real.abs_cos_le_one _
      have hpsq : ∀ i, p i ^ 2 = (1 - (-q i)) / 2 := fun i => by
        simp only [p, q]; rw [cos_half_sq]; ring
      have hPabs : |Pw w| ≤ Real.sqrt (((1 - G) / 2) ^ 3) := by
        unfold Pw; rw [Finset.abs_prod]
        refine (prod_abs_le_three p hp1 hab hac hbc).trans ?_
        rw [← Real.sqrt_sq (by positivity : 0 ≤ |p a| * |p b| * |p c|)]
        apply Real.sqrt_le_sqrt
        rw [mul_pow, mul_pow, sq_abs, sq_abs, sq_abs, hpsq, hpsq, hpsq]
        have : (1 - -q a) / 2 * ((1 - -q b) / 2) * ((1 - -q c) / 2) =
            ((1 - -q a) * (1 - -q b) * (1 - -q c)) / 8 := by ring
        rw [this, show ((1 - G) / 2) ^ 3 = (1 - G) ^ 3 / 8 by ring]
        exact div_le_div_of_nonneg_right hGam (by norm_num)
      have hPmin : Pw w ≤ min P (Real.sqrt (((1 - G) / 2) ^ 3)) :=
        le_min hPw ((le_abs_self _).trans hPabs)
      have hg := g_lower hG0 hG1 hq0 hq1 hP0 hcert
      have := neg_abs_le (Qw w)
      refine (min_le_right _ _).trans (hg.trans ?_)
      linarith

end InfoTheory.PaperProofs.CourtadeKumarMultibitFourier
