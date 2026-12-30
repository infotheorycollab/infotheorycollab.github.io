import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiTestingGaussian

/-! Theorem 1, Step 3. Continuity of the deterministic acceptance event
under weak convergence of the centered law and convergence of the shift. -/
open InfoTheory InfoTheory.Bridge Real MeasureTheory Filter
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section

open ProbabilityTheory Set
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem proj_null (g : E) (hg : ‖g‖ = 1) (y : E) (a : ℝ) :
    ((stdGaussian E).map (· + y)) ((fun x => ⟪g,x⟫_ℝ) ⁻¹' {a}) = 0 := by
  have he : (· + y) ⁻¹' ((fun x => ⟪g,x⟫_ℝ) ⁻¹' {a}) =
      (fun x => ⟪g,x⟫_ℝ) ⁻¹' {a-⟪g,y⟫_ℝ} := by
    ext x
    simp [inner_add_right,eq_sub_iff_add_eq]
  letI := nullSingletonClass_gaussianReal (μ := 0) (v := 1) (by norm_num)
  rw [Measure.map_apply (by fun_prop) ((measurableSet_singleton a).preimage (by fun_prop)),
    he, ← Measure.map_apply (by fun_prop) (measurableSet_singleton _),
    multiTesting_gaussian_map g hg,measure_singleton]

theorem multiAccept_null (g v : E) (hg : ‖g‖ = 1) (hv : ‖v‖ = 1)
    {l h : ℝ} (hl : l < h) (y : E) :
    ((stdGaussian E).map (· + y)) (frontier (multiAccept g v l h)) = 0 := by
  let μ := (stdGaussian E).map (· + y)
  have hs (w : E) (hw : ‖w‖ = 1) {a b : ℝ} (hab : a < b) :
      μ (frontier ((fun x => ⟪w,x⟫_ℝ) ⁻¹' Ioc a b)) = 0 := by
    have hc : Continuous (fun x => ⟪w,x⟫_ℝ) := by fun_prop
    apply measure_mono_null (hc.frontier_preimage_subset _)
    rw [frontier_Ioc hab,show ({a,b} : Set ℝ) = {a} ∪ {b} by rfl,preimage_union]
    exact measure_union_null (proj_null w hw y a) (proj_null w hw y b)
  have hc : Continuous (fun x => ⟪g,x⟫_ℝ) := by fun_prop
  unfold multiAccept
  refine measure_mono_null ((frontier_union_subset _ _).trans (union_subset_union inter_subset_left inter_subset_right)) (measure_union_null ?_
    (measure_mono_null ((frontier_inter_subset _ _).trans (union_subset_union inter_subset_left inter_subset_right))
      (measure_union_null (hs g hg hl) (hs v hv (by norm_num : (-1:ℝ) < 1)))))
  exact measure_mono_null ((hc.frontier_preimage_subset _).trans
    (preimage_mono (frontier_Iic_subset _))) (proj_null g hg y l)

theorem multiAccept_limit (g v : E) (hg : ‖g‖ = 1) (hv : ‖v‖ = 1) (ho : ⟪g,v⟫_ℝ = 0)
    {l h : ℝ} (hl : l < h) {μ : ℕ → ProbabilityMeasure E} {x : ℕ → E} {y : E}
    (hμ : Tendsto μ atTop (𝓝 (show ProbabilityMeasure E from ⟨stdGaussian E,inferInstance⟩)))
    (hx : Tendsto x atTop (𝓝 y)) :
    Tendsto (fun j => ((μ j : Measure E).map (· + x j)).real (multiAccept g v l h))
      atTop (𝓝 (multiSplit l h ⟪g,y⟫_ℝ (multiStrip ⟪v,y⟫_ℝ))) := by
  let G : ProbabilityMeasure E := ⟨stdGaussian E,inferInstance⟩
  have ht : Tendsto (fun j => ProbabilityMeasure.map (μ j) (· + x j))
      atTop (𝓝 (ProbabilityMeasure.map G (· + y))) := by
    apply ProbabilityMeasure.tendsto_of_tendsto_charFun
    intro t
    simp only [ProbabilityMeasure.toMeasure_map,charFun_map_add_const]
    have hc : Continuous (fun a : E => Complex.exp ((⟪a,t⟫_ℝ : ℂ) * Complex.I)) := by fun_prop
    exact ((ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hμ) t).mul
      (hc.continuousAt.tendsto.comp hx)
  rw [← multiAccept_gaussian g v hg hv ho hl.le y]
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' ht
      (multiAccept_null g v hg hv hl y))

end
open Lean in
run_cmd do
  for decl in [``multiAccept_null,
      ``multiAccept_limit] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder

