import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.GenieInformation

/-! The two endpoint regimes of the physical finite-block converse. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

variable {M Ω : Type*} [MeasurableSpace M] [MeasurableSpace Ω]
  [Fintype M] [MeasurableSingletonClass M]
variable {n : ℕ}
local notation "V" => Fin n → ℝ

/-- The baseline bounds the endpoint gap exactly when the scalar penalty
vanishes, for the actual message information. -/
theorem message_endpoint_nonpositive_tradeoff (hI : GuoShamaiVerdu2005FiniteVectorIMMSE)
    (hn : 0 < n) (J : Measure (M × (V))) [IsProbabilityMeasure J]
    (hp : Integrable blockPower J.snd) {A B v k : ℝ} (hA : 0 < A) (hAB : A < B)
    (hv : 0 ≤ v) (hpow : (∫ x, blockPower x ∂J.snd) = n*v)
    (hw : tradeoff B (v,k) ≤ 0) :
    messageGainRate J A⁻¹ - messageGainRate J B⁻¹ ≤ phi A B (v,k) := by
  have hB := hA.trans hAB
  have hpen : penalty B (v,k) = 0 := by
    simp [penalty, max_eq_right hw]
  rw [phi, if_pos (hw.trans hA.le), hpen]
  simp only [wiretapRate, gaussianRate, zero_div, add_zero, Real.log_one, sub_self, sub_zero]
  have h := messageGainRate_gap hI hn J hp hv hpow (inv_pos.mpr hB) (inv_strictAnti₀ hA hAB)
  have he := wiretapRate_log hA hB hv
  unfold wiretapRate gaussianRate at he
  rw [he]
  simpa [div_eq_mul_inv, mul_comm] using h

/-- The clamped branch equals the genie rate at and beyond the switch. -/
theorem phi_eq_genie_of_tradeoff_ge {P Q A B : ℝ} (hA : 0 < A) (hAB : A < B)
    {p : ℝ × ℝ} (hp : p ∈ feasible P Q) (hw : A ≤ tradeoff B p) :
    phi A B p = gaussianRate A (residual p) := by
  rcases hw.eq_or_lt with he | hlt
  · rw [phi, if_pos he.ge]
    exact phi_branches_eq hA hAB hp he.symm
  · exact if_neg (not_le_of_gt hlt)

/-- In the genie-limited regime the actual finite-block information gap
is bounded by the scalar objective, including the switching point. -/
theorem message_endpoint_genie_limited [StandardBorelSpace M]
    (hn : 0 < n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω → V) (hT : Measurable T) (G : Ω → V) (m : Ω → M)
    (hG : Measurable G) (hm : Measurable m)
    (hind : μ.map (fun x => (m x,G x)) = (μ.map m).prod (μ.map G))
    (hstd : μ.map G = Measure.pi (fun _ : Fin n => gaussianReal 0 1))
    (hp : Integrable blockPower (μ.map T)) {P Q A B v k : ℝ}
    (hA : 0 < A) (hAB : A < B)
    (hpow : (∫ x, blockPower x ∂μ.map T) = n*v) (hk : corr μ G T = k)
    (hv : (v,k) ∈ feasible P Q) (hw : A ≤ tradeoff B (v,k)) :
    let J := μ.map (fun x => (m x,T x))
    messageGainRate J A⁻¹ - messageGainRate J B⁻¹ ≤ phi A B (v,k) := by
  have h := genie_matched_bound hn μ T hT A⁻¹ G m hG hm hind hstd hp v k hpow hk
    (residual_nonneg hv) (inv_nonneg.mpr hA.le)
  have hnon : 0 ≤ messageGainRate (μ.map (fun x => (m x,T x))) B⁻¹ := by
    unfold messageGainRate
    positivity
  have hp' := (sub_le_self _ hnon).trans (h.1.trans h.2)
  rw [phi_eq_genie_of_tradeoff_ge hA hAB hv hw]
  simpa [gaussianRate, residual, div_eq_mul_inv, mul_comm] using hp'

open Lean in
run_cmd do
  for result in #[``message_endpoint_nonpositive_tradeoff, ``phi_eq_genie_of_tradeoff_ge,
      ``message_endpoint_genie_limited] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
