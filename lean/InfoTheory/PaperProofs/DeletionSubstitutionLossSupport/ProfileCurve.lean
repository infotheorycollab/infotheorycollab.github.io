import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.StatisticLimit
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Quadratic
open InfoTheory Real MeasureTheory ProbabilityTheory Filter Topology
variable {b m : ℕ} {δ s T B : ℝ}
noncomputable section

def profileCurve (δ s : ℝ) (P : Profile.Space b m) : Test :=
  fun t => ∑ u : Bins b m, (boxSet δ s u).indicator
    (fun z => Profile.interpolate (P u.1) u.2 (z.2/s-u.2.val)) t

theorem curve_measurable (δ s : ℝ) (P : Profile.Space b m) :
    Measurable (profileCurve δ s P) := by
  unfold profileCurve
  apply Finset.measurable_fun_sum
  intro u _
  refine Measurable.indicator ?_ (measurableSet_Ico.prod measurableSet_Ico)
  unfold Profile.interpolate
  fun_prop

theorem curve_on (hd : 0 < δ) (hs : 0 < s) (P : Profile.Space b m)
    (u : Bins b m) {t : ℝ × ℝ} (ht : t ∈ boxSet δ s u) :
    profileCurve δ s P t = Profile.interpolate (P u.1) u.2 (t.2/s-u.2.val) := by
  unfold profileCurve
  rw [Finset.sum_eq_single_of_mem u (Finset.mem_univ _),Set.indicator_of_mem ht]
  intro v _ hv
  exact Set.indicator_of_notMem (fun h : t ∈ boxSet δ s v => hv (Prod.ext
    (Fin.ext (band_unique hd h.1 ht.1)) (Fin.ext (band_unique hs h.2 ht.2)))) _

theorem curve_bound (hd : 0 < δ) (hs : 0 < s) (P : Profile.Space b m) (t : ℝ × ℝ) :
    |profileCurve δ s P t| ≤ 1 := by
  by_cases h : ∃ u : Bins b m, t ∈ boxSet δ s u
  · obtain ⟨u,hu⟩ := h
    rw [curve_on hd hs P u hu]
    apply Profile.interpolate_bound
    exact ⟨sub_nonneg.mpr ((le_div_iff₀ hs).mpr hu.2.1),
      sub_le_iff_le_add'.mpr ((div_le_iff₀ hs).mpr hu.2.2.le)⟩
  push Not at h
  simp [profileCurve,h]

theorem curve_integral (hd : 0 < δ) (hs : 0 < s) (P : Profile.Space b m) (u : Modes b m) :
    (∫ t, modeTest δ s u t * profileCurve δ s P t) = Profile.signal δ s P u := by
  rw [← target_integral hd hs P u]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : t ∈ boxSet δ s (binOf u)
  · rw [curve_on hd hs P (binOf u) ht]
    rfl
  simp [modeTest,ht]

end

run_cmd do
  for result in #[``curve_measurable, ``curve_on, ``curve_bound, ``curve_integral] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Quadratic
