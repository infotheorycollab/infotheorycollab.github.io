import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.ConditionalNoise
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.PhysicalReceiverLikelihood

/-! The likelihood and affine kernel of a receiver in unit-noise coordinates. -/

open MeasureTheory ProbabilityTheory Real
open scoped ProbabilityTheory

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

noncomputable section

private abbrev V (n : ℕ) := Fin n → ℝ

/-- The physical output after dividing by the receiver noise standard deviation. -/
def unitBookObservation {n : ℕ} (ℓ A : ℝ) (p : (V n × V n) × V n) : V n :=
  (Real.sqrt A)⁻¹ • (p.1.1 + ℓ • p.1.2) + p.2

theorem unitBookObservation_measurable {n : ℕ} (ℓ A : ℝ) :
    Measurable (unitBookObservation (n := n) ℓ A) := by
  unfold unitBookObservation
  fun_prop

/-- The comparison parameters give the conditional and marginal variances
of the receiver after division by its positive noise standard deviation. -/
theorem unitBookReceiver_variance {r A : ℝ} (hr : 0 < r) (hA : 0 < A) (k ℓ : ℝ) :
    let u := r+(k-ℓ)^2
    let d := (Real.sqrt A)⁻¹ * (1+ℓ*(k-ℓ)/u)
    let v := 1+A⁻¹*(ℓ^2*r/u)
    let w := 1+A⁻¹*(r+k^2)
    0 < u ∧ 0 < v ∧ 0 < w ∧ w = v+d^2*u := by
  intro u d v w
  have hu : 0 < u := by unfold u; positivity
  refine ⟨hu, by unfold v; positivity, by unfold w; positivity, ?_⟩
  unfold w v d
  rw [mul_pow, inv_pow, Real.sq_sqrt hA.le]
  field_simp [hu.ne',hA.ne']
  unfold u
  ring

/-- The receiver's normalized Gaussian likelihood has the printed
information threshold. -/
theorem unitBookReceiver_geometry {r A : ℝ} (hr : 0 < r) (hA : 0 < A) (k ℓ : ℝ) :
    let u := r+(k-ℓ)^2
    let v := 1+A⁻¹*(ℓ^2*r/u)
    let w := 1+A⁻¹*(r+k^2)
    let a := sqrt u
    let b := sqrt w
    let ρ := (sqrt A)⁻¹*(1+ℓ*(k-ℓ)/u)*a/b
    let c := sqrt v/b
    0 < a ∧ 0 < b ∧ 0 < c ∧ c^2 = 1-ρ^2 ∧ -log c = log w/2-log v/2 := by
  intro u v w a b ρ c
  obtain ⟨hu,hv,hw,_⟩ := unitBookReceiver_variance hr hA k ℓ
  have h := (ComparisonLaw.receiver_block_likelihood hr (inv_nonneg.mpr hA.le)
    k ℓ (fun _ : Fin 1 => 0)).1
  simp only [sqrt_inv] at h
  obtain ⟨ha,hb,hc,hCorr⟩ := h
  refine ⟨ha,hb,hc,hCorr,?_⟩
  unfold c b
  rw [log_div (sqrt_ne_zero'.mpr hv) (sqrt_ne_zero'.mpr hw),
    log_sqrt hv.le, log_sqrt hw.le]
  ring

theorem unitBookReceiver_kernel {n : ℕ} {r A : ℝ} (hr : 0 < r) (hA : 0 < A)
    (k ℓ : ℝ) :
    let u := r+(k-ℓ)^2
    let d := (Real.sqrt A)⁻¹ * (1+ℓ*(k-ℓ)/u)
    let v := 1+ A⁻¹*(ℓ^2*r/u)
    conditionalNoiseKernel (gaussianAffineRows (n := n) ((k-ℓ)/u) (r/u).toNNReal)
      (books (normalSD 1) n) (unitBookObservation ℓ A) = gaussianAffineRows d v.toNNReal := by
  intro u d v
  have hu : 0 < u := by unfold u; positivity
  have hv : 0 < v := by unfold v; positivity
  let b := 1 + A⁻¹*(r+k^2)
  have hb : 0 < b := by unfold b; positivity
  ext1 x
  have hx := (ComparisonLaw.receiver_block_likelihood (n := n) hr
    (inv_nonneg.mpr hA.le) k ℓ x).2.1
  rw [Real.sqrt_inv] at hx
  rw [conditionalNoiseKernel_apply _ _ (unitBookObservation_measurable ℓ A)]
  have hN : books (normalSD 1) n = Measure.pi (fun _ : Fin n => gaussianReal 0 1) := by
    simp [books, normalSD]
  have hf : (fun p : V n × V n => unitBookObservation ℓ A ((x,p.1),p.2)) =
      fun p i => (Real.sqrt A)⁻¹ * (x i+ℓ*p.1 i)+p.2 i := rfl
  rw [hN, hf, hx]
  exact gaussianAffineRows_likelihood (d := d) hu hb hv x

open Lean in
run_cmd do
  for decl in #[``unitBookObservation, ``unitBookObservation_measurable, ``unitBookReceiver_variance,
      ``unitBookReceiver_geometry, ``unitBookReceiver_kernel] do
    let ax ← Lean.collectAxioms decl
    let extra := ax.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
