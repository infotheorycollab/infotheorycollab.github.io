module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Orbit

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
variable {J : Type} [Fintype J] [DecidableEq J] {U : Op J} {n : ℕ}

def wave (j a : Fin 2) := xData.column j a
def beam (n : ℕ) (j : Fin 2) (a : Fin 3) := copies n (phaseGate a *ᵥ wave j)
def orbitSum (n : ℕ) (j : Fin 2) := ∑ a, beam n j a
def orbOverlap : ℂ := (1+omega3)/2
def sectorMass (n : ℕ) := (1+2*(orbOverlap^n).re)/3

theorem root_mul (a b : Fin 3) : root3 a * root3 b = root3 (a+b) := by
  have h : omega3 * star omega3 = 1 := root_norm 1
  have hh := congrArg star omega_sq
  rw [star_pow,star_star] at hh
  have hu : conj omega3 * conj omega3 = omega3 := by rw [← sq]; exact hh
  have hv : omega3 * omega3 = conj omega3 := by rw [← sq]; exact omega_sq
  fin_cases a <;> fin_cases b <;> norm_num [root3,Fin.add_def,hu,hv] <;> first | exact h | exact (mul_comm _ _).trans h

theorem gate_mul (a b : Fin 3) : phaseGate a * phaseGate b = phaseGate (a+b) := by
  rw [phaseGate,phaseGate,phaseGate,diagonal_mul_diagonal]
  congr 1
  funext i
  fin_cases i <;> simp [root_mul]

theorem gate_zero : phaseGate 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [phaseGate,root3]

theorem beam_zero (n : ℕ) (j : Fin 2) : beam n j 0 = copies n (wave j) := by
  rw [beam,gate_zero,one_mulVec]

theorem orbit_fixed (n : ℕ) (j : Fin 2) : invariant (orbitSum n j) := by
  intro a
  simp only [orbitSum,mulVec_sum,beam,tensor_vec,mulVec_mulVec,gate_mul]
  exact Equiv.sum_comp (Equiv.addLeft a) (beam n j)

theorem orbit_symmetric (n : ℕ) (j : Fin 2) : symmetric (orbitSum n j) := by
  intro σ i
  simp only [orbitSum,beam,Finset.sum_apply,symmetric_copies _ σ i]

theorem wave_unit (j : Fin 2) : star (wave j) ⬝ᵥ wave j = 1 := by
  have h := congrArg (fun B : Op (Fin 2) => B j j) xData.left
  simpa only [wave,Spectral.column,dotProduct,Pi.star_apply,Matrix.mul_apply,conjTranspose_apply,
    Matrix.one_apply_eq] using h

theorem beam_unit (n : ℕ) (j : Fin 2) (a : Fin 3) : sizeSq (beam n j a) = 1 := by
  rw [beam,← tensor_vec,gate_isometry (by rw [← tensor_adjoint,← tensor_mul,phase_left,tensor_one])]
  exact size_unit (by rw [copies_inner,wave_unit,one_pow])

theorem wave_values (j k : Fin 2) : star (wave j k) * wave j k = 1/2 := by
  have hh := congrArg Complex.ofReal (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2))
  push_cast at hh
  fin_cases j <;> fin_cases k <;>
    simp [wave,Spectral.column,xData,polarData,frame,show π/2/2 = π/4 by ring,
      Real.sin_pi_div_four,Real.cos_pi_div_four] <;> linear_combination 1/4 * hh

theorem orbit_first (n : ℕ) (j : Fin 2) :
    pairing (beam n j 0) (orbitSum n j) = 3*sectorMass n := by
  have h a : star (wave j) ⬝ᵥ phaseGate a *ᵥ wave j = (1+root3 a)/2 := by
    simp only [phaseGate,dotProduct,Fin.sum_univ_two,mulVec_diagonal,Pi.star_apply]
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,one_mul,
      mul_left_comm (star (wave j 1)),wave_values]
    ring
  rw [pairing,beam_zero,orbitSum,dotProduct_sum,Fin.sum_univ_three]
  simp only [beam,copies_inner,h]
  have he : (1+star omega3)/2 = star orbOverlap := by simp [orbOverlap]
  change (((1+1)/2:ℂ)^n + orbOverlap^n + ((1+star omega3)/2)^n).re = _
  rw [he,← star_pow,show (1+1:ℂ)/2 = 1 by norm_num,one_pow]
  simp only [Complex.add_re,Complex.one_re,Complex.star_def,Complex.conj_re,sectorMass]
  ring

theorem invariant_pair (n : ℕ) (j : Fin 2) {v : (Fin n → Fin 2) → ℂ}
    (hv : invariant v) (a : Fin 3) :
    star (beam n j a) ⬝ᵥ v = star (beam n j 0) ⬝ᵥ v := by
  rw [beam_zero,beam,← tensor_vec,star_mulVec,← dotProduct_mulVec]
  have he : (tensor n (phaseGate a))ᴴ *ᵥ v = v := by
    conv_lhs => rhs; rw [← hv a]
    rw [mulVec_mulVec,← tensor_adjoint,← tensor_mul,phase_left,tensor_one,one_mulVec]
  rw [he]

theorem orbit_norm (n : ℕ) (j : Fin 2) : sizeSq (orbitSum n j) = 9*sectorMass n := by
  have h := orbit_first n j
  change (star (orbitSum n j) ⬝ᵥ (1:Op (Fin n → Fin 2)) *ᵥ orbitSum n j).re = _
  rw [one_mulVec]
  conv_lhs => arg 1; lhs; rw [orbitSum,star_sum]
  rw [sum_dotProduct]
  simp_rw [invariant_pair n j (orbit_fixed n j)]
  rw [Fin.sum_univ_three,Complex.add_re,Complex.add_re]
  unfold pairing at h
  linarith

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
