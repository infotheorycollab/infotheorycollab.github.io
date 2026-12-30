import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ModerateComparison

/-! Heavy words have strictly positive score surplus. The other retained words gain power through the likelihood union. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

theorem moderate_test_word (W : DMC Bool Z) (hw : ∀ z, 0 < W.trans false z)
    (hχ : 0 < chiSqDivergence (dmcRow W true) (dmcRow W false))
    {A L : ℝ} (ha : 0 < A) (hl : 0 < L) (t : ℝ) :
    let χ := chiSqDivergence (dmcRow W true) (dmcRow W false)
    ∃ C > 0, ∃ p > 0, ∀ᶠ n : ℕ in atTop, ∀ y : Fin n → Bool,
      let w := (binaryWeight y:ℝ)
      let Q := dmcRow (W.power n) y
      let G := moderateAccept W n t L
      ∀ S : Finset (Fin n → Z), ∀ b : ℝ, 0 ≤ b → b ≤ 1 →
      (∀ F : Finset (Fin n → Z), (∀ u v : Fin n → Z,
        (∀ j, y j = false → u j = v j) → (u ∈ F ↔ v ∈ F)) →
          b * eventMass Q F ≤ eventMass Q (S ∩ F)) →
      eventMass Q (G \ S) + b*p ≤ stdNormalCDF (t-A*√χ)+C/√n +
        √(2*χ)/√n * max (A*√n-w) 0 := by
  intro χ
  have hp := show 0 < χ from hχ
  have ha2 : 0 < 2*A := by positivity
  obtain ⟨C,hC,hc⟩ := moderate_comparison W hw hχ ha hl t
  obtain ⟨D,hD,hd⟩ := moderate_comparison W hw hχ ha2 hl t
  obtain ⟨p,hp',hF⟩ := moderate_inactive W hw hχ ha2 hl t
  let u := stdNormalCDF (t-A*√χ)
  let v := stdNormalCDF (t-2*A*√χ)
  have hlt : v < u := multiTesting_cdf_strict (by linarith only [mul_pos ha (sqrt_pos.mpr hp)])
  refine ⟨max C D,lt_max_of_lt_left hC,min p (u-v),lt_min hp' (sub_pos.mpr hlt),?_⟩
  filter_upwards [hc,hd,hF] with n hc' hd' hf y w Q G S b hb hb1 hg
  have hsub : eventMass Q (G \ S) ≤ eventMass Q G :=
    sum_le_sum_of_subset_of_nonneg sdiff_subset (fun z _ _ => Q.nonneg z)
  rcases le_total w (2*A*√n) with h|h
  · obtain ⟨F,hfg,hfi,hfp⟩ := hf y h
    have hh := hg F hfi
    have hle : eventMass Q (G \ S) + eventMass Q (S ∩ F) ≤ eventMass Q G := by
      have hdis : Disjoint (G \ S) (S ∩ F) :=
        disjoint_left.mpr fun z hz hz' => (mem_sdiff.mp hz).2 (mem_inter.mp hz').1
      rw [eventMass,eventMass,← sum_union hdis]
      exact sum_le_sum_of_subset_of_nonneg
        (union_subset sdiff_subset (inter_subset_right.trans hfg)) (fun z _ _ => Q.nonneg z)
    have hh' : b*min p (u-v) ≤ eventMass Q (S ∩ F) :=
      (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans hfp) hb).trans hh
    refine ((add_le_add le_rfl hh').trans hle).trans ((hc' y).trans ?_)
    exact add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right (le_max_left _ _)
      (sqrt_nonneg _))) le_rfl
  have hh : eventMass Q G ≤ v+D/√n := by
    have hu := hd' y
    rw [max_eq_right (sub_nonpos.mpr h),mul_zero,add_zero] at hu
    exact hu
  have hb' := mul_le_of_le_one_left (le_of_lt (lt_min hp' (sub_pos.mpr hlt))) hb1
  have hb'' : b*min p (u-v) ≤ u-v := hb'.trans (min_le_right _ _)
  apply le_add_of_le_of_nonneg _ (mul_nonneg (by positivity) (le_max_right _ _))
  change _ ≤ u + _
  linarith only [hh,hsub,hb'',div_le_div_of_nonneg_right (le_max_right C D) (sqrt_nonneg (n:ℝ))]

end
open Lean in
run_cmd do
  for decl in [``moderate_test_word] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
