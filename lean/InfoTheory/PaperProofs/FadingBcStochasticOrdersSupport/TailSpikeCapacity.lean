import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.PeakAchievability
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.TailSpikeOrder
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.TailSpikePhysical
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.GaussianCircularEndpoint

/-! The positive operational weak rate on the sum face in Theorem 5(2). -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory NNReal Topology

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

/-- The set in the definition of the maximum weak rate, with the
operational region supplied as T. -/
def fadingSumFaceRates (μ : Measure ℂ) (p : ℝ) (T : Set (ℝ × ℝ)) : Set ℝ :=
  {r | 0 ≤ r ∧ ((∫ s, Real.log (1+s*p) ∂μ.map (fun h : ℂ => ‖h‖^2)) - r, r) ∈ T}

/-- A positive witness on the face gives an attained positive maximum
whenever the region is closed and has nonnegative first rates. -/
theorem fadingSumFace_max (μ : Measure ℂ) (p : ℝ) {T : Set (ℝ × ℝ)}
    (hT : IsClosed T) (hn : ∀ r ∈ T, 0 ≤ r.1)
    {r₁ r₂ : ℝ} (hr : (r₁,r₂) ∈ T) (hp : 0 < r₂)
    (hs : r₁+r₂ = ∫ s, Real.log (1+s*p) ∂μ.map (fun h : ℂ => ‖h‖^2)) :
    IsGreatest (fadingSumFaceRates μ p T) (sSup (fadingSumFaceRates μ p T)) ∧
      0 < sSup (fadingSumFaceRates μ p T) := by
  let C := ∫ s, Real.log (1+s*p) ∂μ.map (fun h : ℂ => ‖h‖^2)
  have hc : IsClosed (fadingSumFaceRates μ p T) :=
    isClosed_Ici.inter (hT.preimage (show Continuous (fun x : ℝ => (C-x,x)) by fun_prop))
  have hb : BddAbove (fadingSumFaceRates μ p T) := by
    refine ⟨C, fun x hx => ?_⟩
    exact sub_nonneg.mp (hn (C-x,x) hx.2)
  have hm : r₂ ∈ fadingSumFaceRates μ p T :=
    ⟨hp.le, by rw [← hs, add_sub_cancel_right]; exact hr⟩
  exact ⟨⟨hc.csSup_mem ⟨_,hm⟩ hb, fun _ hx => le_csSup hb hx⟩, hp.trans_le (le_csSup hb hm)⟩

variable (μ₁ μ₂ : Measure ℂ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]

/-- The survival test gives a positive maximum on the actual
average-power sum face. -/
theorem fading_tailSpike_positive_max (hImmse : GuoShamaiVerduVectorIMMSE2005)
    (P : ℝ≥0) (hP : 0 < P) {a : ℝ} (ha : 0 < a)
    (hi : Integrable id (μ₁.map (fun h => ‖h‖^2)))
    (horder : ∀ t > 0, (∫ s, min s t ∂μ₂.map (fun h => ‖h‖^2)) ≤
      ∫ s, min s t ∂μ₁.map (fun h => ‖h‖^2))
    (htest : 0 < ∫ t in Ioi a, ((P:ℝ)/(1+(P:ℝ)*t)^2)*
      ((μ₂.map (fun h => ‖h‖^2)).real (Ioi t) - (μ₁.map (fun h => ‖h‖^2)).real (Ioi t))) :
    let T := fadingSumFaceRates μ₁ P (fadingAverageCapacity μ₁ μ₂ P)
    IsGreatest T (sSup T) ∧ 0 < sSup T := by
  have hp : 0 < (P:ℝ) := NNReal.coe_pos.mpr hP
  obtain ⟨_,_,ν,K,x,y,hν,hK,_,hx,h₁,h₂,hs,hw,ha',hb⟩ :=
    physical_tailSpike_positive_polygon P hP ha μ₁ μ₂ hi horder htest
  have hpow : (∫ z, ‖z‖^2 ∂(K ∘ₘ ν)) = (P:ℝ) := by rw [hx, circularPowerInput_power]
  have hint : Integrable (fun z => ‖z‖^2) (K ∘ₘ ν) := by
    by_contra hn
    exact hp.ne ((integral_undef hn).symm.trans hpow)
  have hr : (x,y) ∈ fadingAverageCapacity μ₁ μ₂ P := by
    rw [(fading_capacity_region μ₁ μ₂ hImmse hi horder hp).1]
    exact subset_closure (show (x,y) ∈ fadingFiniteUnion μ₁ μ₂ P from
      ⟨Bool,inferInstance,inferInstance,inferInstance,ν,K,h₁,h₂.le,hν,hK,
        hint,hpow.le,hw,ha',hb⟩)
  have hn : fadingAverageCapacity μ₁ μ₂ P ⊆ {r : ℝ × ℝ | 0 ≤ r.1} :=
    closure_minimal (fun _ h => h.1) (isClosed_le continuous_const continuous_fst)
  exact fadingSumFace_max μ₁ P isClosed_closure (fun _ h => hn h) hr h₂ hs

/-- Theorem 5(2). A strict reversed stop-loss test for the transformed
gains gives an eventual binary-auxiliary advantage. The positive maximum
on the sum face is attained for both operational constraints. -/
theorem fading_tailSpike_operational (hImmse : GuoShamaiVerduVectorIMMSE2005)
    (P : ℝ≥0) (hP : 0 < P)
    (hi : Integrable id (μ₁.map (fun h => ‖h‖^2)))
    (horder : ∀ t > 0, (∫ s, min s t ∂μ₂.map (fun h => ‖h‖^2)) ≤
      ∫ s, min s t ∂μ₁.map (fun h => ‖h‖^2))
    (hrev : ∃ c : ℝ, (∫ s, max (-(1+(P:ℝ)*s)⁻¹ - c) 0 ∂μ₁.map (fun h => ‖h‖^2)) <
      (∫ s, max (-(1+(P:ℝ)*s)⁻¹ - c) 0 ∂μ₂.map (fun h => ‖h‖^2))) :
    let A := fadingSumFaceRates μ₁ P (fadingAverageCapacity μ₁ μ₂ P)
    let B := fadingSumFaceRates μ₁ P (fadingPeakCapacity μ₁ μ₂ P)
    (∃ a > 0, (0 < ∫ t in Ioi a, ((P:ℝ)/(1+(P:ℝ)*t)^2)*
        ((μ₂.map (fun h => ‖h‖^2)).real (Ioi t) - (μ₁.map (fun h => ‖h‖^2)).real (Ioi t))) ∧
      ∀ᶠ Δ in atTop,
        let X := tailSpikeComplexAuxiliary (1+(P:ℝ)*a)⁻¹ P Δ
        fadingAuxiliaryInformation μ₁ X < fadingAuxiliaryInformation μ₂ X) ∧
    IsGreatest A (sSup A) ∧ IsGreatest B (sSup A) ∧ 0 < sSup A := by
  have hp : 0 < (P:ℝ) := NNReal.coe_pos.mpr hP
  have hn (μ : Measure ℂ) : ∀ᵐ s ∂μ.map (fun h => ‖h‖^2), 0 ≤ s :=
    (ae_map_iff (by fun_prop) measurableSet_Ici).mpr (Eventually.of_forall fun _ => sq_nonneg _)
  obtain ⟨a,ha,ht⟩ := (tail_spike_order_test _ _ (hn μ₁) (hn μ₂) hi horder hp).mp hrev
  obtain ⟨hm,hpos⟩ := fading_tailSpike_positive_max μ₁ μ₂ hImmse P hP ha hi horder ht
  obtain ⟨he,hf,_⟩ := fading_capacity_region μ₁ μ₂ hImmse hi horder hp
  refine ⟨⟨a,ha,ht,physical_tailSpike_advantage P hP ha μ₁ μ₂ ht⟩, hm, ?_, hpos⟩
  rw [hf.trans he.symm]
  exact hm

open Lean in
run_cmd do
  for result in #[``fadingSumFaceRates, ``fadingSumFace_max, ``fading_tailSpike_positive_max,
      ``fading_tailSpike_operational] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
