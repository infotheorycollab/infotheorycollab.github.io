import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiTestingCap

/-! Strict null and alternative margins for a split test calibrated to
exclude a prescribed positive fraction of transverse displacements. -/
open InfoTheory InfoTheory.Bridge Real MeasureTheory Filter
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section

theorem multiTesting_range (t : ℝ) : 0 < stdNormalCDF t ∧ stdNormalCDF t < 1 := by
  have h (x : ℝ) : 0 ≤ stdNormalCDF x ∧ stdNormalCDF x ≤ 1 := by
    rw [← multiTesting_cdf_real]
    exact ⟨measureReal_nonneg,(measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩
  exact ⟨(h (t-1)).1.trans_lt (multiTesting_cdf_strict (by linarith)),
    (multiTesting_cdf_strict (by linarith : t < t+1)).trans_le (h _).2⟩

theorem multiStrip_bounds (b : ℝ) : 0 ≤ multiStrip b ∧ multiStrip b ≤ 1 := by
  unfold multiStrip
  exact ⟨sub_nonneg.mpr (multiTesting_cdf_strict.monotone (by linarith)),
    (sub_le_self _ (multiTesting_range _).1.le).trans (multiTesting_range _).2.le⟩

theorem multiSplit_gap (s t A : ℝ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ l h ε M D : ℝ, l < h ∧ 0 < ε ∧ 0 ≤ D ∧ D ≤ M ∧
      stdNormalCDF t + 2*ε ≤ multiSplit l h 0 (multiStrip 0) ∧
      M - D*η + 4*ε ≤ stdNormalCDF (t-s) ∧
      ∀ᶠ n : ℕ in atTop, ∀ a b : ℝ, s-A/(n:ℝ)^(1/4:ℝ) ≤ a →
        multiSplit l h a (multiStrip b) + (if δ ≤ |b| then D else 0) ≤ M + ε := by
  obtain ⟨hgap,hb⟩ := multiStrip_gap hδ
  let q := multiStrip 0
  let p := multiStrip δ
  let r := q - η*(q-p)
  have hr : r < q := sub_lt_self _ (mul_pos hη hgap)
  obtain ⟨l,h,hl,h0,h1⟩ := multiSplit_calibrate t s hr
  let M := multiSplit l h s q
  let D := M - multiSplit l h s p
  have hD : 0 ≤ D := sub_nonneg.mpr (multiSplit_mono hl.le le_rfl
    (multiStrip_bounds δ).1 (multiStrip_bounds δ).2 (hb δ).1)
  have hM : D ≤ M := sub_le_self _ (add_nonneg (multiTesting_range _).1.le
    (mul_nonneg (sub_nonneg.mpr (multiTesting_cdf_strict.monotone
      (sub_le_sub hl.le le_rfl))) (multiStrip_bounds δ).1))
  have heq : M-D*η = multiSplit l h s r := by unfold D M r multiSplit; ring
  let ε := min ((multiSplit l h 0 q - stdNormalCDF t)/2)
    ((stdNormalCDF (t-s) - multiSplit l h s r)/4)
  have he : 0 < ε := lt_min (half_pos (sub_pos.mpr h0)) (div_pos (sub_pos.mpr h1) (by norm_num))
  refine ⟨l,h,ε,M,D,hl,he,hD,hM,?_,?_,?_⟩
  · have h' : ε ≤ (multiSplit l h 0 q - stdNormalCDF t)/2 := min_le_left _ _
    unfold q at h'
    linarith only [h']
  · have h' : ε ≤ (stdNormalCDF (t-s) - multiSplit l h s r)/4 := min_le_right _ _
    linarith only [heq,h']
  let w := fun n : ℕ => s-A/(n:ℝ)^(1/4:ℝ)
  have ht : Tendsto w atTop (𝓝 s) := by
    have ht₁ : Tendsto (fun n : ℕ => (n:ℝ)^(1/4:ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp tendsto_natCast_atTop_atTop
    simpa only [sub_zero] using ((tendsto_const_nhds (x := A)).div_atTop ht₁).const_sub s
  have he' (z : ℝ) : ∀ᶠ n in atTop, multiSplit l h (w n) z < multiSplit l h s z + ε := by
    have hc : Continuous stdNormalCDF := continuous_iff_continuousAt.mpr fun _ =>
      (multiTesting_cdf_deriv _).continuousAt
    have hm : Continuous (fun a => multiSplit l h a z) := by unfold multiSplit; fun_prop
    exact (hm.continuousAt.tendsto.comp ht).eventually (gt_mem_nhds (lt_add_of_pos_right _ he))
  filter_upwards [he' p,he' q] with n hp hq a b ha
  have hm {q : ℝ} := multiSplit_mono (q := q) hl.le (show w n ≤ a from ha) (multiStrip_bounds b).1 (multiStrip_bounds b).2
  split
  · next hbad =>
      have h : multiSplit l h a (multiStrip b) ≤ multiSplit l h (w n) p := hm ((hb b).2 hbad)
      unfold D
      linarith only [h,hp]
  · rw [add_zero]
    exact (hm (hb b).1).trans hq.le

end
open Lean in
run_cmd do
  for decl in [``multiTesting_range,
      ``multiStrip_bounds,
      ``multiSplit_gap] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder

