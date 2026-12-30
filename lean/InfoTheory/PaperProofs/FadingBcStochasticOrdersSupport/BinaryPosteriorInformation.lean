import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.CoherentInformation
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ReferenceKL

/-! Exact identification of the binary posterior information integral. -/

open MeasureTheory ProbabilityTheory InformationTheory Set InfoTheory InfoTheory.Bridge
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

private theorem posterior_bool_measure (ν : Measure Bool) [IsProbabilityMeasure ν]
    {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (hν : ν {true} = ENNReal.ofReal p) :
    ν = toMeasure (ProbDist.bernoulli p hp.1 hp.2) := by
  apply Measure.ext_of_singleton
  intro b
  cases b
  · rw [toMeasure_singleton]
    have he : ({false} : Set Bool) = {true}ᶜ := by ext b; cases b <;> simp
    rw [he, measure_compl (measurableSet_singleton true) (measure_ne_top _ _), measure_univ, hν]
    simpa only [ProbDist.bernoulli, Bool.false_eq_true, ite_false, ENNReal.ofReal_one] using
      (ENNReal.ofReal_sub 1 hp.1).symm
  · simpa [toMeasure_singleton,ProbDist.bernoulli] using hν

noncomputable def binaryPosteriorKL (p q : ℝ) : ℝ :=
  p*Real.log (p/q)+(1-p)*Real.log ((1-p)/(1-q))

private theorem binaryPosteriorKL_exact {p q : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1) :
    let P := toMeasure (ProbDist.bernoulli p hp.1 hp.2)
    let Q := toMeasure (ProbDist.bernoulli q hq.1.le hq.2.le)
    klDiv P Q ≠ ⊤ ∧ (klDiv P Q).toReal = binaryPosteriorKL p q := by
  let P := ProbDist.bernoulli p hp.1 hp.2
  let Q := ProbDist.bernoulli q hq.1.le hq.2.le
  have hQ (b : Bool) : 0 < Q.pmf b := by
    cases b
    · exact sub_pos.mpr hq.2
    · exact hq.1
  have hac : AbsCont P Q := fun b h => ((hQ b).ne' h).elim
  refine ⟨klDiv_ne_top ((toMeasure_absCont_iff P Q).mpr hac) Integrable.of_finite, ?_⟩
  have hEq := klDivergence_eq_toReal_klDiv P Q hac
  change CovertCommunicationSecondOrder.klNats P Q = _ at hEq
  rw [CovertCommunicationSecondOrder.klNats_eq_sum, Fintype.sum_bool] at hEq
  have hterm (b : Bool) :
      (if P.pmf b ≤ 0 then 0 else P.pmf b*Real.log (P.pmf b/Q.pmf b)) =
        P.pmf b*Real.log (P.pmf b/Q.pmf b) := by
    by_cases h : P.pmf b ≤ 0
    · simp [h,le_antisymm h (P.nonneg b)]
    · simp [h]
  simp only [hterm] at hEq
  exact hEq.symm

private theorem binaryPosteriorKL_range {p q : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1) :
    0 ≤ binaryPosteriorKL p q ∧ binaryPosteriorKL p q ≤ -Real.log q-Real.log (1-q) := by
  refine ⟨(binaryPosteriorKL_exact hp hq).2 ▸ ENNReal.toReal_nonneg, ?_⟩
  have hu {x q : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1) :
      x*Real.log (x/q) ≤ -Real.log q := by
    have hlog : 0 ≤ -Real.log q := neg_nonneg.mpr (Real.log_nonpos hq.1.le hq.2.le)
    by_cases h : x = 0
    · simpa [h] using hlog
    have h₁ := Real.mul_log_nonpos hx.1 hx.2
    have h₂ := mul_le_of_le_one_left hlog hx.2
    rw [Real.log_div h hq.1.ne']
    linarith
  have hq' : 1-q ∈ Ioo (0:ℝ) 1 := ⟨sub_pos.mpr hq.2,by linarith [hq.1]⟩
  have hp' : 1-p ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hp.2,by linarith [hp.1]⟩
  exact add_le_add (hu hp hq) (hu hp' hq')

theorem binaryPosteriorKL_nonneg {p q : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1) :
    0 ≤ binaryPosteriorKL p q :=
  (binaryPosteriorKL_range hp hq).1

/-- A joint binary-label experiment has information equal to the
expected Bernoulli divergence at its actual posterior success parameter. -/
theorem jointInformation_binary_posterior {Y : Type*} [MeasurableSpace Y]
    (J : Measure (Bool × Y)) [IsProbabilityMeasure J]
    (μ : Measure Y) [IsProbabilityMeasure μ] (hsnd : J.snd = μ)
    (p : Y → ℝ) (hp : Measurable p) (hrange : ∀ y, p y ∈ Icc (0:ℝ) 1)
    (q : ℝ) (hq : q ∈ Ioo (0:ℝ) 1) (hqmass : J.fst {true} = ENNReal.ofReal q)
    (hrow : ∀ s, MeasurableSet s →
      J ({true} ×ˢ s) = (μ.withDensity fun y => ENNReal.ofReal (p y)) s) :
    jointInformation J = ENNReal.ofReal (∫ y, binaryPosteriorKL (p y) q ∂μ) := by
  let L := J.map Prod.swap
  letI : IsProbabilityMeasure L :=
    (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).mpr inferInstance
  let K := L.condKernel
  have hLfst : L.fst = μ := (Measure.fst_map_swap (ρ := J)).trans hsnd
  have hLsnd : L.snd = J.fst := Measure.snd_map_swap (ρ := J)
  have hk : μ ⊗ₘ K = L := by
    rw [← hLfst]
    exact L.disintegrate K
  have hq' := posterior_bool_measure J.fst ⟨hq.1.le,hq.2.le⟩ hqmass
  have htrue : MeasurableSet ({true} : Set Bool) := measurableSet_singleton _
  have hdens : (μ.withDensity fun y => K y {true}) =
      μ.withDensity fun y => ENNReal.ofReal (p y) := by
    ext s hs
    rw [withDensity_apply _ hs, ← Measure.compProd_apply_prod hs htrue, hk]
    change J.map Prod.swap (s ×ˢ {true}) = _
    rw [Measure.map_apply measurable_swap (hs.prod htrue), preimage_swap_prod]
    exact hrow s hs
  have hpK := (withDensity_eq_iff_of_sigmaFinite (μ := μ)
    (K.measurable_coe htrue).aemeasurable (ENNReal.measurable_ofReal.comp hp).aemeasurable).mp hdens
  have hI : jointInformation J = jointInformation L := by
    change klDiv J (J.fst.prod J.snd) = klDiv L (L.fst.prod L.snd)
    rw [hLfst,← hsnd,hLsnd,← Measure.prod_swap (μ := J.fst) (ν := J.snd)]
    exact (flash_klDiv_map_equiv _ _ (MeasurableEquiv.prodComm : Bool × Y ≃ᵐ Y × Bool)).symm
  have hD : jointInformation L = ∫⁻ y, klDiv (K y) J.fst ∂μ := by
    change klDiv L (L.fst.prod L.snd) = _
    rw [hLfst,hLsnd,← hk,← Measure.compProd_const,
      GaussianDhtAffineBridge.klDiv_common_marginal_eq_lintegral] <;> rfl
  have hf : Measurable (fun y => binaryPosteriorKL (p y) q) := by
    unfold binaryPosteriorKL
    have h₁ : Measurable (fun y => p y * Real.log (p y / q)) :=
      hp.mul (Real.measurable_log.comp (hp.div measurable_const))
    have h₂ : Measurable (fun y => 1-p y) := measurable_const.sub hp
    exact h₁.add (h₂.mul (Real.measurable_log.comp (h₂.div measurable_const)))
  have hi : Integrable (fun y => binaryPosteriorKL (p y) q) μ := by
    refine (integrable_const (-Real.log q-Real.log (1-q))).mono'
      hf.aestronglyMeasurable (Filter.Eventually.of_forall ?_)
    intro y
    obtain ⟨h₀,h₁⟩ := binaryPosteriorKL_range (hrange y) hq
    rwa [Real.norm_of_nonneg h₀]
  rw [hI,hD,ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun y => (binaryPosteriorKL_range (hrange y) hq).1)]
  apply lintegral_congr_ae
  filter_upwards [hpK] with y hy
  rw [posterior_bool_measure (K y) (hrange y) hy,hq']
  have he := binaryPosteriorKL_exact (hrange y) hq
  rw [← he.2,ENNReal.ofReal_toReal he.1]

open Lean in
run_cmd do
  for result in #[``binaryPosteriorKL_nonneg, ``jointInformation_binary_posterior] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
