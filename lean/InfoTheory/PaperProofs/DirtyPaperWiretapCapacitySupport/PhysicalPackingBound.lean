import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.WiretapIdealTail
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.GaussianLikelihoodMean
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.WiretapPackingRealization
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.WiretapPackingDecoder
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.GaussianReceiverRows

/-! Error on the physical affine Gaussian receiver in a random book. -/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

/-- At a threshold strictly below the Gaussian information rate, the
actual decoding error for each transmitted row is at most an exponential
miss probability plus the false-alarm union bound. -/
theorem gaussian_receiver_packing {u w v d τ : ℝ} (hu : 0 < u) (hw : 0 < w)
    (hv : 0 < v) (hvar : w = v + d^2*u) (hτ : τ < log w/2 - log v/2) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ (n m l : ℕ) (i : Fin m × Fin l),
      let a := sqrt u
      let b := sqrt w
      let ρ := d*a/b
      let c := sqrt v/b
      let f := blockLog (n := n) (gaussianIota a b ρ c)
      let μ := books (normalSD a) n
      let K := gaussianAffineRows (n := n) d v.toNNReal
      ((Measure.pi fun _ : Fin m × Fin l => μ) ⊗ₘ
        K.comap (Function.eval i) (measurable_pi_apply i)).map Prod.swap
        {p | packingDecoder f (n*τ) p ≠ some i.1} ≤
      ENNReal.ofReal (exp (-(n:ℝ)*γ)) + (m : ℝ≥0∞)*l*ENNReal.ofReal (exp (-(n*τ))) := by
  let a := sqrt u
  let b := sqrt w
  let ρ := d*a/b
  let c := sqrt v/b
  have ha : 0 < a := sqrt_pos.mpr hu
  have hb : 0 < b := sqrt_pos.mpr hw
  have hc : 0 < c := div_pos (sqrt_pos.mpr hv) hb
  have hr : c^2 = 1-ρ^2 := by
    unfold c ρ
    rw [div_pow, div_pow, mul_pow, show a^2 = u from sq_sqrt hu.le,
      show b^2 = w from sq_sqrt hw.le, sq_sqrt hv.le]
    field_simp [hw.ne']
    linarith
  have hmean : τ < ∫ p, gaussianIota a b ρ c p * exp (gaussianIota a b ρ c p)
        ∂(normalSD b).prod (normalSD a) := by
    rw [gaussian_likelihood_mean ha hb hc hr]
    unfold c b
    rw [Real.log_div (Real.sqrt_ne_zero'.mpr hv) (Real.sqrt_ne_zero'.mpr hw),
      Real.log_sqrt hv.le, Real.log_sqrt hw.le]
    linarith
  obtain ⟨γ,hγ,hmiss⟩ := gaussianPacking_miss_exponent ha hb hc hr hmean
  refine ⟨γ,hγ,?_⟩
  intro n m l i
  let f := blockLog (n := n) (gaussianIota a b ρ c)
  let μ := books (normalSD a) n
  let ν := books (normalSD b) n
  let K := gaussianAffineRows (n := n) d v.toNNReal
  have hf : Measurable f := by unfold f blockLog gaussianIota; fun_prop
  have hK (x : Fin n → ℝ) :
      K x = ν.withDensity (fun y => ENNReal.ofReal (exp (f (y,x)))) :=
    (gaussianAffineRows_likelihood hu hw hv (d := d) x).symm
  change (((Measure.pi fun _ : Fin m × Fin l => μ) ⊗ₘ
      K.comap (Function.eval i) (measurable_pi_apply i)).map Prod.swap)
        {p | packingDecoder f (n*τ) p ≠ some i.1} ≤ _
  rw [idealPackingLaw_of_kernel μ ν K hf hK i, packingDecoder_error f (n*τ) i]
  exact (gaussianPacking_error ha hb hc hr n m l i τ).2.trans
    (add_le_add_left (hmiss n) _)

open Lean in
run_cmd do
  let ax ← Lean.collectAxioms ``gaussian_receiver_packing
  let extra := ax.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "gaussian_receiver_packing depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
