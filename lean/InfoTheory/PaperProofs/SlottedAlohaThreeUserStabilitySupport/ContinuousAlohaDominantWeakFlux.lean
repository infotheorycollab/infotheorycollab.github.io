import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ContinuousAlohaPhysicalInvariant
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ContinuousAlohaReachableBoundary
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ContinuousAlohaTiltConvergence
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.AlohaStationaryContinuity
import Lean.Util.CollectAxioms

/-! Stationary flux and reachable support from the physical dominant weak limit. -/

open MeasureTheory Filter Finset Set unitInterval
open scoped BigOperators Topology NNReal ENNReal

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

/-- The distributions at successive physical ticks from empty. -/
def alohaCTDominantTickIterate {m : ℕ} (rates : Fin m → ℝ≥0) (p₁ : I) (p : Fin m → I) : ℕ → PMF (AlohaCTState m)
  | 0 => PMF.pure 0
  | n + 1 => (alohaCTDominantTickIterate rates p₁ p n).bind (alohaCTPhysicalTickLaw rates p₁ p)

theorem aloha_ct_dominant_tick_iterate_test {m : ℕ} (rates : Fin m → ℝ≥0) (p₁ : I) (p : Fin m → I)
    (n : ℕ) (f : AlohaCTState m → ℝ) {B : ℝ} (hf : ∀ q, |f q| ≤ B) :
    (∫ q, f q ∂(alohaCTDominantTickIterate rates p₁ p n).toMeasure) =
      (harrisMarkStep (fun z => (alohaCTMarkLaw rates p₁ p z).toReal) alohaCTUpdate)^[n] f 0 := by
  let D := alohaCTMarkLaw rates p₁ p
  let U := alohaCTUpdate (m := m)
  let w := fun z => (D z).toReal
  let H := harrisMarkStep w U
  let K := alohaCTPhysicalTickLaw rates p₁ p
  have hK (g : AlohaCTState m → ℝ) (q : AlohaCTState m) :
      (∫ x, g x ∂(K q).toMeasure) = H g q := aloha_ct_physical_tick_test rates p₁ p q g
  have hH (g : AlohaCTState m → ℝ) {B : ℝ} (hg : ∀ q, |g q| ≤ B) : ∀ q, |H g q| ≤ B := by
    intro q
    simpa only [Function.iterate_one] using aloha_ct_mark_iterate_abs_bound w U
      (fun _ => ENNReal.toReal_nonneg) (aloha_ct_mark_weights_sum rates p₁ p) g hg 1 q
  induction n generalizing f with
  | zero => rw [alohaCTDominantTickIterate, PMF.toMeasure_pure, integral_dirac]; rfl
  | succ n ih =>
    let P := alohaCTDominantTickIterate rates p₁ p n
    have hInt : Integrable f (P.bind K).toMeasure := Integrable.of_bound AEStronglyMeasurable.of_discrete B
      (Eventually.of_forall fun q => by simpa only [Real.norm_eq_abs] using hf q)
    have hOther : Integrable (H f) P.toMeasure := Integrable.of_bound AEStronglyMeasurable.of_discrete B
      (Eventually.of_forall fun q => by simpa only [Real.norm_eq_abs] using hH f hf q)
    change (∫ q, f q ∂(P.bind K).toMeasure) = H^[n + 1] f 0
    rw [aloha_ct_integral_pmf_bind P K f hInt]
    simp_rw [hK]
    have hIntEq := PMF.integral_eq_tsum P (H f) hOther
    simp only [smul_eq_mul] at hIntEq
    rw [← hIntEq, Function.iterate_succ_apply]
    exact ih (H f) (hH f hf)

theorem aloha_ct_dominant_tick_order {m : ℕ} (rates : Fin m → ℝ≥0) (p₁ : I) (p : Fin m → I)
    (S : Set (AlohaCTState m)) (hS : IsLowerSet S) :
    Antitone (fun n => (alohaCTDominantTickIterate rates p₁ p n).toMeasure.real S) := by
  let G := S.indicator (fun _ => (1 : ℝ))
  let w := fun z => (alohaCTMarkLaw rates p₁ p z).toReal
  let K := harrisMarkStep w alohaCTUpdate
  have hG (q : AlohaCTState m) : |G q| ≤ 1 := by
    by_cases hq : q ∈ S <;> simp [G, Set.indicator, hq]
  have hAnti : Antitone G := by
    intro q r hqr
    by_cases hr : r ∈ S
    · have hq := hS hqr hr
      simp [G, Set.indicator, hr, hq]
    · by_cases hq : q ∈ S <;> simp [G, Set.indicator, hr, hq]
  have hPres (g : AlohaCTState m → ℝ) (hg : Antitone g) : Antitone (K g) := by
    intro q r hqr
    exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
      (hg (aloha_ct_update_mono z hqr)) ENNReal.toReal_nonneg
  apply antitone_nat_of_succ_le
  intro n
  have hEq (n : ℕ) : (alohaCTDominantTickIterate rates p₁ p n).toMeasure.real S = K^[n] G 0 := by
    rw [← integral_indicator_one (show MeasurableSet S from .of_discrete)]
    exact aloha_ct_dominant_tick_iterate_test rates p₁ p n G hG
  rw [hEq, hEq]
  change K^[n + 1] G 0 ≤ K^[n] G 0
  have hn : Antitone (K^[n] G) := by
    induction n with
    | zero => exact hAnti
    | succ n ih => rw [Function.iterate_succ_apply']; exact hPres _ ih
  rw [Function.iterate_succ_apply']
  change (∑ z, w z * K^[n] G (alohaCTUpdate 0 z)) ≤ _
  calc
    _ ≤ ∑ z, w z * K^[n] G 0 := Finset.sum_le_sum fun z _ =>
      mul_le_mul_of_nonneg_left (hn (fun i => Nat.zero_le (alohaCTUpdate 0 z i))) ENNReal.toReal_nonneg
    _ = _ := by rw [← Finset.sum_mul, aloha_ct_mark_weights_sum rates p₁ p, one_mul]

private theorem ct_dominant_limit_lower_cdf {m : ℕ} (rates : Fin m → ℝ≥0) (p₁ : I) (p : Fin m → I)
    (π : ProbabilityMeasure (AlohaCTState m)) (hWeak : Tendsto (alohaCTEmptyLaw rates p₁ p) atTop (𝓝 π))
    (S : Set (AlohaCTState m)) (hS : IsLowerSet S) :
    Tendsto (fun n => (alohaCTDominantTickIterate rates p₁ p n).toMeasure.real S) atTop
      (𝓝 ((π : Measure (AlohaCTState m)).real S)) := by
  let P := alohaCTDominantTickIterate rates p₁ p
  let a := fun n => (P n).toMeasure.real S
  let G := S.indicator (fun _ => (1 : ℝ))
  let w := fun z => (alohaCTMarkLaw rates p₁ p z).toReal
  let K := harrisMarkStep w alohaCTUpdate
  let R := (alohaCTClockRate rates : ℝ)
  have hR : 0 < R := by unfold R alohaCTClockRate; positivity
  have hG (q : AlohaCTState m) : |G q| ≤ 1 := by
    by_cases hq : q ∈ S <;> simp [G, hq]
  have hₐ : Tendsto a atTop (𝓝 (⨅ n, a n)) := tendsto_atTop_ciInf
    (aloha_ct_dominant_tick_order rates p₁ p S hS) ⟨0, by rintro _ ⟨n, rfl⟩; exact measureReal_nonneg⟩
  have hStep (n : ℕ) : a n = K^[n] G 0 := by
    unfold a
    rw [← integral_indicator_one (show MeasurableSet S from .of_discrete)]
    exact aloha_ct_dominant_tick_iterate_test rates p₁ p n G hG
  have hV : Tendsto (fun n => K^[n] G 0) atTop (𝓝 (⨅ n, a n)) := by
    exact hₐ.congr hStep
  have hB (n : ℕ) : |K^[n] G 0| ≤ 1 := aloha_ct_mark_iterate_abs_bound w alohaCTUpdate
    (fun _ => ENNReal.toReal_nonneg) (aloha_ct_mark_weights_sum rates p₁ p) G hG n 0
  have hPois := aloha_ct_poissonize_bounded_limit R hR _ hB hV
  have hT : Tendsto (fun t => ∫ q, G q ∂(alohaCTLaw rates p₁ p t 0).toMeasure) atTop
      (𝓝 (⨅ n, a n)) := by
    simp_rw [aloha_ct_law_integral_poisson_marks rates p₁ p _ 0 G hG]
    exact hPois
  let f := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete G 1 (fun q => by
    simpa only [Real.norm_eq_abs] using hG q)
  have hW : Tendsto (fun t => ∫ q, G q ∂(alohaCTLaw rates p₁ p t 0).toMeasure) atTop
      (𝓝 (∫ q, G q ∂(π : Measure (AlohaCTState m)))) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hWeak f
  have hEq := tendsto_nhds_unique hT hW
  change Tendsto a atTop (𝓝 ((π : Measure (AlohaCTState m)).real S))
  rw [← integral_indicator_one (show MeasurableSet S from .of_discrete)]
  change Tendsto a atTop (𝓝 (∫ q, G q ∂(π : Measure (AlohaCTState m))))
  rw [← hEq]
  exact hₐ

private theorem ct_dominant_limit_singleton_identity {m : ℕ} (μ : Measure (AlohaCTState m)) [IsFiniteMeasure μ]
    (q : AlohaCTState m) : μ.real {q} = μ.real (Iic q) - μ.real (Iio q) := by
  have hEq : Iic q \ Iio q = {q} := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_Iic, Set.mem_Iio, mem_singleton_iff]
    exact ⟨fun h => eq_of_le_of_not_lt h.1 h.2, fun h => h ▸ ⟨le_rfl, lt_irrefl _⟩⟩
  have hSub : Iio q ⊆ Iic q := fun _ h => le_of_lt (Set.mem_Iio.mp h)
  rw [← hEq, measureReal_sdiff hSub .of_discrete]

/-- The empty-start physical tick singleton probabilities converge to
the actual continuous-time weak limit. -/
theorem aloha_ct_dominant_tick_limit_of_weak_limit {m : ℕ} (rates : Fin m → ℝ≥0) (p₁ : I) (p : Fin m → I)
    (π : ProbabilityMeasure (AlohaCTState m)) (hWeak : Tendsto (alohaCTEmptyLaw rates p₁ p) atTop (𝓝 π))
    (q : AlohaCTState m) :
    Tendsto (fun n => (alohaCTDominantTickIterate rates p₁ p n q).toReal) atTop
      (𝓝 (((π : Measure (AlohaCTState m)).toPMF q).toReal)) := by
  have hIic := ct_dominant_limit_lower_cdf rates p₁ p π hWeak (Iic q) (fun _ _ hxy hy => hxy.trans hy)
  have hIio := ct_dominant_limit_lower_cdf rates p₁ p π hWeak (Iio q) (fun _ _ hxy hy => lt_of_le_of_lt hxy hy)
  have h := hIic.sub hIio
  simp only [← ct_dominant_limit_singleton_identity _ q] at h
  simpa only [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), Measure.toPMF_apply] using h

/-- Weak convergence of the actual physical law from empty implies
stationary balance for its generator. -/
theorem aloha_ct_dominant_flux_of_weak_limit {m : ℕ} (rates : Fin m → ℝ≥0) (p₁ : I) (p : Fin m → I)
    (π : ProbabilityMeasure (AlohaCTState m)) (hWeak : Tendsto (alohaCTEmptyLaw rates p₁ p) atTop (𝓝 π)) :
    AlohaCTStationaryFlux π (fun i _ => (rates i : ℝ)) (alohaCTOrdinaryDeath p₁ p) := by
  let P := alohaCTDominantTickIterate rates p₁ p
  let ν := (π : Measure (AlohaCTState m)).toPMF
  let K := alohaCTPhysicalTickLaw rates p₁ p
  have hPoint := aloha_ct_dominant_tick_limit_of_weak_limit rates p₁ p π hWeak
  apply (aloha_ct_physical_tick_invariant_iff rates p₁ p π).mp
  change ν.bind K = ν
  ext y
  apply (ENNReal.toReal_eq_toReal_iff' ((ν.bind K).apply_ne_top y) (ν.apply_ne_top y)).mp
  exact tendsto_nhds_unique
    (aloha_pmf_bind_tendsto_pointwise P ν (fun _ => K) K hPoint (fun _ _ => tendsto_const_nhds) y)
    ((hPoint y).comp (tendsto_add_atTop_nat 1))

private theorem ct_dominant_reachable_of_tick_support {m : ℕ} (rates : Fin m → ℝ≥0) (p₁ : I) (p : Fin m → I)
    (n : ℕ) (q : AlohaCTState m) (hq : q ∈ (alohaCTDominantTickIterate rates p₁ p n).support) :
    Relation.ReflTransGen (alohaCTPhysicalEdge rates p₁ p) 0 q := by
  induction n generalizing q with
  | zero =>
    rw [alohaCTDominantTickIterate, PMF.mem_support_pure_iff] at hq
    subst q
    exact Relation.ReflTransGen.refl
  | succ n ih =>
    rw [alohaCTDominantTickIterate, PMF.mem_support_bind_iff] at hq
    obtain ⟨r, hr, hrq⟩ := hq
    by_cases h : r = q
    · subst q
      exact ih r hr
    · have hP : 0 < (alohaCTPhysicalTickLaw rates p₁ p r q).toReal :=
        ENNReal.toReal_pos hrq ((alohaCTPhysicalTickLaw rates p₁ p r).apply_ne_top q)
      rw [aloha_ct_physical_tick_mass, ite_eq_right h, add_zero] at hP
      have hR : 0 < (alohaCTClockRate rates : ℝ) := by unfold alohaCTClockRate; positivity
      exact (ih r hr).tail ((div_pos_iff_of_pos_right hR).mp hP)

/-- Each positive atom of the dominant weak limit is reachable from empty. -/
theorem aloha_ct_dominant_support_reachable_of_weak_limit {m : ℕ} (rates : Fin m → ℝ≥0)
    (p₁ : I) (p : Fin m → I) (π : ProbabilityMeasure (AlohaCTState m))
    (hWeak : Tendsto (alohaCTEmptyLaw rates p₁ p) atTop (𝓝 π))
    (q : AlohaCTState m) (hq : 0 < (π : Measure (AlohaCTState m)).real {q}) :
    Relation.ReflTransGen (alohaCTPhysicalEdge rates p₁ p) 0 q := by
  have hlim := aloha_ct_dominant_tick_limit_of_weak_limit rates p₁ p π hWeak q
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (Ioi_mem_nhds hq))
  have hN₀ : 0 < (alohaCTDominantTickIterate rates p₁ p N q).toReal := hN N le_rfl
  exact ct_dominant_reachable_of_tick_support rates p₁ p N q (ENNReal.toReal_pos_iff.mp hN₀).1.ne'

open Lean Elab Command in
run_cmd do
  for n in [``aloha_ct_dominant_tick_iterate_test, ``aloha_ct_dominant_tick_order,
      ``aloha_ct_dominant_tick_limit_of_weak_limit, ``aloha_ct_dominant_flux_of_weak_limit,
      ``aloha_ct_dominant_support_reachable_of_weak_limit] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
