import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Band

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Quadratic
open Real InfoTheory
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open MeasureTheory Filter Topology

theorem stable_interval {a b x : ℝ} (ha : x ≠ a) (hb : x ≠ b) :
    ∀ᶠ y in 𝓝 x, y ∈ Set.Ico a b ↔ x ∈ Set.Ico a b := by
  rcases lt_or_gt_of_ne ha with hx|hx
  · filter_upwards [gt_mem_nhds hx] with y hy
    simp [Set.mem_Ico,hx.not_ge,hy.not_ge]
  rcases lt_or_gt_of_ne hb with ht|ht
  · filter_upwards [lt_mem_nhds hx, gt_mem_nhds ht] with y hy hz
    simp [Set.mem_Ico,hx.le,hy.le,ht,hz]
  filter_upwards [lt_mem_nhds ht] with y hy
  simp [Set.mem_Ico,ht.not_gt,hy.not_gt]

theorem rect_continuous (a b c d : ℝ) {f : Test} (hf : Continuous f) :
    ∀ᵐ z ∂volume, ContinuousAt ((Set.Ico a b ×ˢ Set.Ico c d).indicator f) z := by
  have h (x : ℝ) : ∀ᵐ z : ℝ × ℝ ∂volume, z.1 ≠ x :=
    Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume x)
  have k (x : ℝ) : ∀ᵐ z : ℝ × ℝ ∂volume, z.2 ≠ x :=
    Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne volume x)
  filter_upwards [h a,h b,k c,k d] with z ha hb hc hd
  have e : ∀ᶠ y in 𝓝 z, y ∈ Set.Ico a b ×ˢ Set.Ico c d ↔ z ∈ Set.Ico a b ×ˢ Set.Ico c d := by
    filter_upwards [continuous_fst.continuousAt.eventually (stable_interval ha hb),
      continuous_snd.continuousAt.eventually (stable_interval hc hd)] with y hy hx
    exact and_congr hy hx
  by_cases hz : z ∈ Set.Ico a b ×ˢ Set.Ico c d
  · apply hf.continuousAt.congr
    filter_upwards [e] with y hy
    exact (Set.indicator_of_mem (hy.mpr hz) f).symm
  apply (continuousAt_const (y := (0:ℝ))).congr
  filter_upwards [e] with y hy
  exact (Set.indicator_of_notMem (mt hy.mp hz) f).symm

/-- In particular bounded polynomial pieces on a finite rectangular partition
    qualify. Any continuous function on each piece may be used. -/
theorem regular_pieces {T B : ℝ} {g : Test}
    (bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ z, |g z| ≤ C)
    (support : ∀ z, z ∉ Set.Ico 0 T ×ˢ Set.Ico 0 B → g z = 0)
    (a b c d : ι → ℝ) (f : ι → Test) (hf : ∀ i, Continuous (f i))
    (hg : ∀ z, g z = ∑ i, (Set.Ico (a i) (b i) ×ˢ Set.Ico (c i) (d i)).indicator (f i) z) :
    Regular g T B := by
  refine ⟨?_,bound,support,?_⟩
  · rw [funext hg]
    exact Finset.measurable_fun_sum _ fun i _ =>
      (hf i).measurable.indicator (measurableSet_Ico.prod measurableSet_Ico)
  have h := ae_all_iff.mpr (fun i => rect_continuous (a i) (b i) (c i) (d i) (hf i))
  filter_upwards [h] with z hz
  rw [funext hg]
  exact tendsto_finsetSum _ fun i _ => (hz i).tendsto

run_cmd do
  for result in #[``stable_interval, ``rect_continuous, ``regular_pieces] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Quadratic
