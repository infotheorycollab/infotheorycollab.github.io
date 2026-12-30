import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.ConnectedAverage

/-! Finite mixtures preserve the whole input vector and two continuous
statistics. The sum of input coordinates is one. -/

open Set Module MeasureTheory

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

variable {I : Type} [Fintype I] [Nonempty I]

private abbrev StatSpace (I : Type) := (I → ℝ) × ℝ × ℝ

private noncomputable def heightMap (I : Type) [Fintype I] : StatSpace I →ₗ[ℝ] ℝ where
  toFun z := ∑ i, z.1 i
  map_add' a b := by simp [Finset.sum_add_distrib]
  map_smul' a b := by simp [Finset.mul_sum]

theorem simplex_average {U : Type*} [MeasurableSpace U]
    (ν : Measure U) [IsProbabilityMeasure ν]
    {p : U → I → ℝ} (hm : Measurable p) (hp : ∀ᵐ u ∂ν, p u ∈ stdSimplex ℝ I)
    {f g : (I → ℝ) → ℝ} (hf : ContinuousOn f (stdSimplex ℝ I))
    (hg : ContinuousOn g (stdSimplex ℝ I)) :
    ∃ (ι : Type) (_ : Fintype ι), Fintype.card ι ≤ Fintype.card I + 1 ∧
      ∃ (q : ι → I → ℝ) (w : ι → ℝ), (∀ i, q i ∈ stdSimplex ℝ I) ∧
        (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
        (∀ j, ∑ i, w i * q i j = ∫ u, p u j ∂ν) ∧
        (∑ i, w i * f (q i) = ∫ u, f (p u) ∂ν) ∧
        (∑ i, w i * g (q i) = ∫ u, g (p u) ∂ν) := by
  classical
  let T : (I → ℝ) → StatSpace I := fun r => (r,f r,g r)
  let S := T '' stdSimplex ℝ I
  let P := ν.map p
  haveI : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have ht : ContinuousOn T (stdSimplex ℝ I) := continuousOn_id.prodMk (hf.prodMk hg)
  have hs : IsPreconnected S := (convex_stdSimplex ℝ I).isPreconnected.image T ht
  have hc : IsCompact S := (isCompact_stdSimplex ℝ I).image_of_continuousOn ht
  have hl : ∀ x ∈ S, heightMap I x = 1 := by
    rintro _ ⟨r,hr,rfl⟩
    exact hr.2
  have hd : finrank ℝ (StatSpace I) = Fintype.card I + 2 := by
    simp [StatSpace,Module.finrank_prod]
  have hd' : 1 < finrank ℝ (StatSpace I) := by omega
  have hP : ∀ᵐ r ∂P, r ∈ stdSimplex ℝ I :=
    (ae_map_iff hm.aemeasurable (isCompact_stdSimplex ℝ I).measurableSet).mpr hp
  have hi : Integrable T P := by
    have h := ht.integrableOn_compact (μ := P) (isCompact_stdSimplex ℝ I)
    rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hP] at h
  have hx := (convex_convexHull ℝ S).integral_mem
    (compact_connected_hull hs hc (heightMap I) hl hd').isClosed
    (hP.mono fun r hr => subset_convexHull ℝ S (mem_image_of_mem T hr)) hi
  obtain ⟨ι,hι,hn,z,w,hz,hw,hw₁,he⟩ := connected_simplex_reduction hs (heightMap I) hl hd' hx
  choose q hq heq using hz
  have hcoord (L : StatSpace I →L[ℝ] ℝ) :
      ∑ i, w i * L (T (q i)) = ∫ u, L (T (p u)) ∂ν := by
    have he' := congrArg L he
    rw [map_sum,← L.integral_comp_comm hi] at he'
    simp only [map_smul,smul_eq_mul] at he'
    simp_rw [heq]
    exact he'.trans (integral_map hm.aemeasurable (L.integrable_comp hi).1)
  refine ⟨ι,hι,by omega,q,w,hq,hw,hw₁,fun j => ?_,?_,?_⟩
  · exact hcoord ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℝ _ _))
  · exact hcoord ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  · exact hcoord ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))

open Lean in
run_cmd do
  let decl := ``simplex_average
  let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
