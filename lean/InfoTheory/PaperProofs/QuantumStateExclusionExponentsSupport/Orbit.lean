module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Rotate

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
variable {J : Type} [Fintype J] [DecidableEq J] {U : Op J} {n : ℕ}

def omega3 : ℂ := (-1+Complex.I*(√3:ℝ))/2
def root3 : Fin 3 → ℂ := ![1,omega3,star omega3]
def phaseGate (a : Fin 3) : Op (Fin 2) := diagonal ![1,root3 a]
def trineBase := xData.functional (pairValues (2/3) 0)
def trine (a : Fin 3) := rotate (phaseGate a) trineBase

theorem omega_conj : star omega3 = -1-omega3 := by
  simp [omega3]; ring

theorem omega_sq : omega3^2 = star omega3 := by
  have hh : ((√3:ℝ):ℂ)^2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  rw [omega_conj,omega3]
  linear_combination ((√3:ℝ):ℂ)^2/4 * Complex.I_sq - 1/4 * hh

theorem root_norm (a : Fin 3) : root3 a * star (root3 a) = 1 := by
  have h : omega3 * star omega3 = 1 := by
    rw [omega_conj]
    linear_combination -omega_sq - omega_conj
  fin_cases a <;> simp [root3] <;> first | exact h | exact (mul_comm _ _).trans h

theorem phase_left (a : Fin 3) : (phaseGate a)ᴴ * phaseGate a = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [phaseGate,Matrix.mul_apply,Fin.sum_univ_two]
  exact (mul_comm _ _).trans (root_norm a)

theorem phase_right (a : Fin 3) : phaseGate a * (phaseGate a)ᴴ = 1 :=
  mul_eq_one_comm.mp (phase_left a)

theorem trine_form (a : Fin 3) : trine a =
    !![1/3,star (root3 a)/3; root3 a/3,1/3] := by
  rw [trine,trineBase,xData_eval]
  have hh : root3 a * conj (root3 a) = 1 := root_norm a
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotate,meridian,phaseGate,Matrix.mul_apply,Fin.sum_univ_two] <;>
    first | ring1 | linear_combination 1/3 * hh

theorem trine_povm : trine ∈ fullPOVM (Fin 3) (Fin 2) := by
  constructor
  · intro a
    have h : trineBase.PosSemidef := by
      exact (diag_positive (l := pairValues (2/3) 0) (by intro i; fin_cases i <;>
        norm_num [pairValues])).mul_mul_conjTranspose_same _
    exact h.mul_mul_conjTranspose_same _
  · simp_rw [trine_form]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_succ,root3,omega_conj] <;> ring

theorem trine_mgf (a : Fin 3) (t : ℝ) :
    mixOp (fun x => exp (-t * failTest a x)) trine =
      rotate (phaseGate a) (xData.functional (xTilt t)) := by
  have hm : mixOp (fun x => exp (-t * failTest a x)) trine =
      (exp t:ℂ) • (1:Op (Fin 2)) + ((exp (-2*t)-exp t:ℝ):ℂ) • trine a := by
    have he (x : Fin 3) : (exp (-t * failTest a x):ℂ) • trine x =
        (exp t:ℂ) • trine x + if x = a then ((exp (-2*t)-exp t:ℝ):ℂ) • trine x else 0 := by
      by_cases h : x = a
      · simp only [failTest,ite_eq_left h,← add_smul,Complex.ofReal_sub,add_sub_cancel,
          show -t*2 = -2*t by ring]
      · simp [failTest,h]
    simp only [mixOp,he,sum_add_distrib,← Finset.smul_sum,trine_povm.2,
      sum_ite_eq',mem_univ,ite_true]
  have hk : xData.functional (xTilt t) =
      (exp t:ℂ) • (1:Op (Fin 2)) + ((exp (-2*t)-exp t:ℝ):ℂ) • trineBase := by
    rw [xTilt,trineBase,xData_eval,xData_eval]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [meridian] <;> ring
  rw [hm,hk,trine,rotate,rotate,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.smul_mul,mul_one,phase_right]

omit [DecidableEq J] in
theorem tensor_rotate (n : ℕ) (U A : Op J) :
    tensor n (rotate U A) = rotate (tensor n U) (tensor n A) := by
  simp only [rotate,tensor_mul,tensor_adjoint]

theorem rotate_eval (hu : Uᴴ*U = 1) (A : Op J) (v : J → ℂ) :
    Q (rotate U A) (U *ᵥ v) = Q A v := by
  rw [Q,rotate,quad_pullback,mulVec_mulVec,hu,one_mulVec]
  rfl

theorem gate_isometry (hu : Uᴴ*U = 1) (v : J → ℂ) : sizeSq (U *ᵥ v) = sizeSq v := by
  have hh : U*Uᴴ = 1 := mul_eq_one_comm.mp hu
  simpa only [sizeSq,rotate,mul_one,hh] using rotate_eval hu 1 v

def invariant (v : (Fin n → Fin 2) → ℂ) :=
  ∀ a : Fin 3, tensor n (phaseGate a) *ᵥ v = v

theorem trine_barrier {δ : ℝ} (hd : 0 < δ) {v : (Fin n → Fin 2) → ℂ}
    (hv : sizeSq v = 1) (hi : invariant v) :
    Q (xCut n δ) v ≤ 2/3 + 2*√(exp (-(δ/6*δ)*n)) := by
  have ht : 0 ≤ δ/6 := by positivity
  refine observed_barrier trine_povm hv ht (by positivity) (fun a => ?_)
  have hu : (tensor n (phaseGate a))ᴴ * tensor n (phaseGate a) = 1 := by
    rw [← tensor_adjoint,← tensor_mul,phase_left,tensor_one]
  refine ⟨tensor n (phaseGate a) *ᵥ (xCut n δ *ᵥ v),?_,?_⟩
  · have hh := cut_props (xData.lift n) (total spinX) (n*δ)
    have he := gate_isometry hu (v - xCut n δ *ᵥ v)
    rw [mulVec_sub,hi a] at he
    exact he.trans ((cut_residual hh.1.isHermitian hh.2.2 v).trans (by rw [hv]; rfl))
  · rw [trine_mgf,tensor_rotate,rotate_eval hu,Real.sq_sqrt (exp_pos _).le]
    exact tilt_remainder ht (by ring) hv

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
