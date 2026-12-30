import InfoTheory.PaperProofs.SecretKeyRankTwoEavesdropperSupport.ZeroRate
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen

/-!
# Scalar concavity and the column inequality for affine channels (Theorem 1, Step 6 core)

For a finite output family with weights `c_o ≥ 0` and slopes `τ_o`, the *affine channel*
`v ↦ (c_o (1 + τ_o v))_o` has output entropy `Hc c τ v = Σ_o negPLogP (c_o (1 + τ_o v))`.

* `concaveOn_entropy_gap`: if `Σ_{o'} c'τ'²/(1+τ'v) ≤ Σ_o cτ²/(1+τv)` on the open interval,
  then `G = Hc c τ − Hc c' τ'` is concave on the closed interval (second-derivative test;
  `G'' = −(Σ cτ²/(1+τv) − Σ c'τ'²/(1+τ'v)) / ln 2`).
* `column_le_of_concave`: concavity of `G` gives the column (conditional-entropy) form of the
  less-noisy comparison between the two affine channels, by finite Jensen.
-/

open scoped BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace InfoTheory.PaperProofs.SecretKeyRankTwoEavesdropper

open InfoTheory InfoTheory.Bridge InfoTheory.Solutions.IntrinsicVsSecretKeyGap

/-! ## Calculus of one term -/

section Calculus

lemma negPLogP_eq_max (x : ℝ) : negPLogP x = Real.negMulLog (max x 0) / Real.log 2 := by
  rcases le_or_gt x 0 with h | h
  · simp [negPLogP, h, max_eq_right h]
  · rw [max_eq_left h.le]
    unfold negPLogP log2 Real.negMulLog
    rw [if_neg (not_le.mpr h)]
    ring

lemma continuous_negPLogP : Continuous negPLogP := by
  have : negPLogP = fun x => Real.negMulLog (max x 0) / Real.log 2 := funext negPLogP_eq_max
  rw [this]
  exact (Real.continuous_negMulLog.comp (continuous_id.max continuous_const)).div_const _

lemma negPLogP_pos_eq {a : ℝ} (ha : 0 < a) : negPLogP a = -(a * Real.log a) / Real.log 2 := by
  unfold negPLogP log2
  rw [if_neg (not_le.mpr ha)]
  ring

/-- First derivative of `v ↦ negPLogP (c (1 + τ v))`. -/
noncomputable def d1 (c τ v : ℝ) : ℝ := -(c * τ) * (Real.log (c * (1 + τ * v)) + 1) / Real.log 2

/-- Second derivative of `v ↦ negPLogP (c (1 + τ v))`. -/
noncomputable def d2 (c τ v : ℝ) : ℝ := -(c * τ ^ 2 / (1 + τ * v)) / Real.log 2

lemma term_deriv {c τ : ℝ} (hc : 0 ≤ c) {S : Set ℝ}
    (hpos : 0 < c → ∀ w ∈ S, 0 < 1 + τ * w) {x : ℝ} (hx : x ∈ S) :
    HasDerivWithinAt (fun v => negPLogP (c * (1 + τ * v))) (d1 c τ x) S x ∧
      HasDerivWithinAt (fun v => d1 c τ v) (d2 c τ x) S x := by
  rcases hc.eq_or_lt with rfl | hc'
  · have e1 : (fun v => negPLogP (0 * (1 + τ * v))) = fun _ => (0 : ℝ) := by
      funext v; simp [negPLogP]
    have e2 : (fun v => d1 0 τ v) = fun _ => (0 : ℝ) := by funext v; simp [d1]
    have e3 : d1 0 τ x = 0 := by simp [d1]
    have e4 : d2 0 τ x = 0 := by simp [d2]
    rw [e1, e2, e3, e4]
    exact ⟨hasDerivWithinAt_const _ _ _, hasDerivWithinAt_const _ _ _⟩
  · have hp := hpos hc'
    have ha : ∀ w, HasDerivAt (fun v => c * (1 + τ * v)) (c * τ) w := by
      intro w
      have := (((hasDerivAt_id w).const_mul τ).const_add 1).const_mul c
      simpa using this
    have hx1 : 0 < 1 + τ * x := hp x hx
    have hax : 0 < c * (1 + τ * x) := mul_pos hc' hx1
    constructor
    · have h1 := (ha x).mul ((ha x).log hax.ne')
      have h2 := h1.neg.div_const (Real.log 2)
      refine ((h2.hasDerivWithinAt (s := S)).congr (fun w hw => ?_) ?_).congr_deriv ?_
      · exact negPLogP_pos_eq (mul_pos hc' (hp w hw))
      · exact negPLogP_pos_eq hax
      · unfold d1
        field_simp
        try ring
    · have h3 : HasDerivAt (fun v => d1 c τ v)
          (-(c * τ) * ((c * τ) / (c * (1 + τ * x))) / Real.log 2) x := by
        unfold d1
        exact ((((ha x).log hax.ne').add_const 1).const_mul (-(c * τ))).div_const _
      refine h3.hasDerivWithinAt.congr_deriv ?_
      unfold d2
      field_simp
      try ring

end Calculus

/-! ## Affine-channel entropies and concavity of their gap -/

section Gap

variable {O O' : Type*} [Fintype O] [Fintype O']

/-- Output entropy of the affine channel `(c_o (1 + τ_o v))_o`. -/
noncomputable def Hc (c τ : O → ℝ) (v : ℝ) : ℝ := ∑ o, negPLogP (c o * (1 + τ o * v))

/-- `Σ_o c_o τ_o² / (1 + τ_o v)`. -/
noncomputable def curv (c τ : O → ℝ) (v : ℝ) : ℝ := ∑ o, c o * τ o ^ 2 / (1 + τ o * v)

lemma continuous_Hc (c τ : O → ℝ) : Continuous (Hc c τ) := by
  unfold Hc
  exact continuous_finsetSum _ fun o _ =>
    continuous_negPLogP.comp (continuous_const.mul (continuous_const.add
      (continuous_const.mul continuous_id)))

lemma Hc_deriv (c τ : O → ℝ) (hc : ∀ o, 0 ≤ c o) {S : Set ℝ}
    (hpos : ∀ o, 0 < c o → ∀ w ∈ S, 0 < 1 + τ o * w) {x : ℝ} (hx : x ∈ S) :
    HasDerivWithinAt (Hc c τ) (∑ o, d1 (c o) (τ o) x) S x ∧
      HasDerivWithinAt (fun v => ∑ o, d1 (c o) (τ o) v) (∑ o, d2 (c o) (τ o) x) S x := by
  constructor
  · have := HasDerivWithinAt.fun_sum (u := Finset.univ)
      (fun o _ => (term_deriv (hc o) (hpos o) hx).1)
    exact this
  · exact HasDerivWithinAt.fun_sum (u := Finset.univ)
      (fun o _ => (term_deriv (hc o) (hpos o) hx).2)

lemma sum_d2 (c τ : O → ℝ) (x : ℝ) :
    ∑ o, d2 (c o) (τ o) x = -(curv c τ x) / Real.log 2 := by
  unfold d2 curv
  rw [← Finset.sum_div, Finset.sum_neg_distrib]

/-- **Concavity of the entropy gap** `G = Hc c τ − Hc c' τ'` on a closed interval. -/
theorem concaveOn_entropy_gap (c τ : O → ℝ) (c' τ' : O' → ℝ) (hc : ∀ o, 0 ≤ c o)
    (hc' : ∀ o, 0 ≤ c' o) {lo hi : ℝ}
    (hpos : ∀ o, 0 < c o → ∀ w ∈ Set.Ioo lo hi, 0 < 1 + τ o * w)
    (hpos' : ∀ o, 0 < c' o → ∀ w ∈ Set.Ioo lo hi, 0 < 1 + τ' o * w)
    (hcurv : ∀ v ∈ Set.Ioo lo hi, curv c' τ' v ≤ curv c τ v) :
    ConcaveOn ℝ (Set.Icc lo hi) (fun v => Hc c τ v - Hc c' τ' v) := by
  have hint : interior (Set.Icc lo hi) = Set.Ioo lo hi := interior_Icc
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc lo hi)
    (f' := fun v => ∑ o, d1 (c o) (τ o) v - ∑ o, d1 (c' o) (τ' o) v)
    (f'' := fun v => ∑ o, d2 (c o) (τ o) v - ∑ o, d2 (c' o) (τ' o) v) ?_ ?_ ?_ ?_
  · exact ((continuous_Hc c τ).sub (continuous_Hc c' τ')).continuousOn
  · intro x hx
    rw [hint] at hx ⊢
    exact (Hc_deriv c τ hc hpos hx).1.sub (Hc_deriv c' τ' hc' hpos' hx).1
  · intro x hx
    rw [hint] at hx ⊢
    exact (Hc_deriv c τ hc hpos hx).2.sub (Hc_deriv c' τ' hc' hpos' hx).2
  · intro x hx
    rw [hint] at hx
    simp only [sum_d2]
    have hl := Real.log_pos one_lt_two
    have := hcurv x hx
    rw [div_sub_div_same, div_nonpos_iff]
    right
    exact ⟨by linarith, hl.le⟩

end Gap

/-! ## The column inequality -/

section Column

variable {O O' K : Type*} [Fintype O] [Fintype O'] [Fintype K]

/-- `Φ(m, w) = Σ_o negPLogP (c_o (m + τ_o w))`. -/
noncomputable def Phi (c τ : O → ℝ) (m w : ℝ) : ℝ := ∑ o, negPLogP (c o * (m + τ o * w))

lemma colsum_affine (c τ : O → ℝ) (m w : K → ℝ) :
    ∑ o, colEnt (fun k => c o * (m k + τ o * w k)) =
      ∑ k, Phi c τ (m k) (w k) - Phi c τ (∑ k, m k) (∑ k, w k) := by
  unfold colEnt Phi
  rw [Finset.sum_sub_distrib, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun o _ => ?_
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  all_goals (try (refine Finset.sum_congr rfl fun k _ => ?_; ring))

/-- Homogeneity: `Φ(m, w) = m Hc(w/m) + negPLogP m` for `m > 0`, when the outputs at `w/m` are
    nonnegative and sum to one. -/
lemma Phi_eq (c τ : O → ℝ) (hsum : ∀ v, ∑ o, c o * (1 + τ o * v) = 1) {m w : ℝ} (hm : 0 < m)
    (hnn : ∀ o, 0 ≤ c o * (1 + τ o * (w / m))) :
    Phi c τ m w = m * Hc c τ (w / m) + negPLogP m := by
  unfold Phi Hc
  have e : ∀ o, c o * (m + τ o * w) = m * (c o * (1 + τ o * (w / m))) := fun o => by
    field_simp
  simp_rw [e, ivsk_negPLogP_mul hm.le (hnn _)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hsum, one_mul]

lemma Phi_zero (c τ : O → ℝ) : Phi c τ 0 0 = 0 := by
  simp [Phi, negPLogP]

/-- **Column inequality from concavity.** Rows `(m_k, w_k)` with `m_k ≥ 0`, `w_k = 0` when
    `m_k = 0`, and `w_k / m_k ∈ [lo, hi]`; two affine channels whose outputs are nonnegative
    on `[lo, hi]` and sum to one; `0 ∈ [lo, hi]`; and the entropy gap concave on `[lo, hi]`.
    Then `Σ_o colEnt(c-column) ≤ Σ_o colEnt(c'-column)`. -/
theorem column_le_of_concave (c τ : O → ℝ) (c' τ' : O' → ℝ) {lo hi : ℝ} (h0 : (0 : ℝ) ∈ Set.Icc lo hi)
    (hsum : ∀ v, ∑ o, c o * (1 + τ o * v) = 1) (hsum' : ∀ v, ∑ o, c' o * (1 + τ' o * v) = 1)
    (hnn : ∀ o, ∀ v ∈ Set.Icc lo hi, 0 ≤ c o * (1 + τ o * v))
    (hnn' : ∀ o, ∀ v ∈ Set.Icc lo hi, 0 ≤ c' o * (1 + τ' o * v))
    (hG : ConcaveOn ℝ (Set.Icc lo hi) (fun v => Hc c τ v - Hc c' τ' v))
    (m w : K → ℝ) (hm : ∀ k, 0 ≤ m k) (hw0 : ∀ k, m k = 0 → w k = 0)
    (hwI : ∀ k, 0 < m k → w k / m k ∈ Set.Icc lo hi) :
    ∑ o, colEnt (fun k => c o * (m k + τ o * w k)) ≤
      ∑ o, colEnt (fun k => c' o * (m k + τ' o * w k)) := by
  classical
  rw [colsum_affine, colsum_affine]
  set G : ℝ → ℝ := fun v => Hc c τ v - Hc c' τ' v with hGdef
  let vk : K → ℝ := fun k => if m k = 0 then 0 else w k / m k
  have hvk : ∀ k, vk k ∈ Set.Icc lo hi := by
    intro k
    by_cases h : m k = 0
    · simp only [vk, h, if_true]; exact h0
    · simp only [vk, h, if_false]; exact hwI k (lt_of_le_of_ne (hm k) (Ne.symm h))
  have hmv : ∀ k, m k * vk k = w k := by
    intro k
    by_cases h : m k = 0
    · simp only [vk, h, if_true, zero_mul]; exact (hw0 k h).symm
    · simp only [vk, h, if_false]; field_simp
  -- each row contributes `m_k G(v_k)`
  have hrow : ∀ k, Phi c τ (m k) (w k) - Phi c' τ' (m k) (w k) = m k * G (vk k) := by
    intro k
    by_cases h : m k = 0
    · rw [h, hw0 k h, Phi_zero, Phi_zero, zero_mul, sub_zero]
    · have hpos : 0 < m k := lt_of_le_of_ne (hm k) (Ne.symm h)
      have hv : vk k = w k / m k := by simp only [vk, h, if_false]
      rw [Phi_eq c τ hsum hpos (fun o => hnn o _ (hv ▸ hvk k)),
        Phi_eq c' τ' hsum' hpos (fun o => hnn' o _ (hv ▸ hvk k)), hGdef, ← hv]
      ring
  set M := ∑ k, m k with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun k _ => hm k
  have hWsum : ∑ k, w k = ∑ k, m k * vk k := Finset.sum_congr rfl fun k _ => (hmv k).symm
  rcases hM0.eq_or_lt with hMz | hMpos
  · have hmz : ∀ k, m k = 0 := fun k =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hm k)).1 hMz.symm k (Finset.mem_univ _)
    have hwz : ∑ k, w k = 0 := Finset.sum_eq_zero fun k _ => hw0 k (hmz k)
    rw [← hMz, hwz, Phi_zero, Phi_zero]
    have : ∀ k, Phi c τ (m k) (w k) = Phi c' τ' (m k) (w k) := fun k => by
      rw [hmz k, hw0 k (hmz k), Phi_zero, Phi_zero]
    simp only [this, sub_zero, le_refl]
  · -- the total row
    have hbar : (∑ k, w k) / M ∈ Set.Icc lo hi := by
      have hsum1 : ∑ k, m k / M = 1 := by rw [← Finset.sum_div, ← hM, div_self hMpos.ne']
      have hconv := (convex_Icc lo hi).sum_mem (t := Finset.univ) (w := fun k => m k / M)
        (z := vk) (fun k _ => div_nonneg (hm k) hMpos.le) hsum1 (fun k _ => hvk k)
      have e : ∑ k, (m k / M) • vk k = (∑ k, w k) / M := by
        rw [hWsum, Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [smul_eq_mul]; ring
      rwa [e] at hconv
    have htot : Phi c τ M (∑ k, w k) - Phi c' τ' M (∑ k, w k) = M * G ((∑ k, w k) / M) := by
      rw [Phi_eq c τ hsum hMpos (fun o => hnn o _ hbar),
        Phi_eq c' τ' hsum' hMpos (fun o => hnn' o _ hbar), hGdef]
      ring
    have hJ := hG.le_map_sum (t := Finset.univ) (w := fun k => m k / M) (p := vk)
      (fun k _ => div_nonneg (hm k) hMpos.le)
      (by rw [← Finset.sum_div, ← hM, div_self hMpos.ne']) (fun k _ => hvk k)
    have e2 : ∑ k, (m k / M) • vk k = (∑ k, w k) / M := by
      rw [hWsum, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_eq_mul]; ring
    rw [e2] at hJ
    simp only [smul_eq_mul] at hJ
    have hJ' : ∑ k, m k * G (vk k) ≤ M * G ((∑ k, w k) / M) := by
      have : ∑ k, m k / M * G (vk k) = (∑ k, m k * G (vk k)) / M := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [this, div_le_iff₀ hMpos] at hJ
      linarith
    have hrows : ∑ k, Phi c τ (m k) (w k) - ∑ k, Phi c' τ' (m k) (w k) =
        ∑ k, m k * G (vk k) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => hrow k
    linarith

end Column

end InfoTheory.PaperProofs.SecretKeyRankTwoEavesdropper
