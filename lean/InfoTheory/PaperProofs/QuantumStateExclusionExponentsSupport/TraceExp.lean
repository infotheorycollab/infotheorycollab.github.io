module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.LogRadius
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {ε η θ : ℝ}

theorem meridian_trace (c x z : ℝ) :
    (NormedSpace.exp (meridian c x z)).trace.re =
      exp (c + √(z^2+x^2)) + exp (c - √(z^2+x^2)) := by
  let u : ℂ := ⟨z,x⟩
  have he := frame_formula u.arg c ‖u‖
  rw [Complex.norm_mul_cos_arg,Complex.norm_mul_sin_arg] at he
  have hm : ‖u‖ = √(z^2+x^2) := by simp [Complex.norm_def,Complex.normSq_apply,u,sq]
  have hu : IsUnit (frame u.arg) := (isUnit_iff_isUnit_det _).mpr (isUnit_det_of_left_inverse
    (frame_invol u.arg))
  have hv : (frame u.arg)⁻¹ = frame u.arg := inv_eq_left_inv (frame_invol u.arg)
  change (NormedSpace.exp (meridian c u.im u.re)).trace.re = _
  rw [← he,rotate,frame_adj]
  rw [show ∀ A : Op (Fin 2), frame u.arg * A * frame u.arg = frame u.arg * A * (frame u.arg)⁻¹ from fun _ => by rw [hv]]
  rw [Matrix.exp_conj _ _ hu,hv,trace_mul_cycle,frame_invol,one_mul,diagR,
    Matrix.exp_diagonal,trace_diagonal,Fin.sum_univ_two]
  simp only [pairValues,Matrix.cons_val_zero,Matrix.cons_val_one,Pi.coe_exp,← NormedSpace.ofReal_exp_ℝ_ℝ,Complex.add_re,Complex.ofReal_re,hm,← Real.exp_eq_exp_ℝ]

/-- The scalar profile is exactly minus the log of the trace of the
operator exponential of the weighted matrix logarithms. -/
theorem south_trace_profile (hε : ε ∈ Set.Ioo (0:ℝ) 1) (hη : η ∈ Set.Ioo (0:ℝ) 1) (θ : ℝ)
    {p : Option Bool → ℝ} (hp : law p) :
    let L := ternary (noisyData hε).hamiltonian
      (polarData hη θ).hamiltonian (polarData hη (-θ)).hamiltonian
    southProfile ε η θ p = -log (NormedSpace.exp (-mixOp p L)).trace.re := by
  dsimp only
  rw [south_log hε hη θ hp,meridian_trace]
  rfl

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
