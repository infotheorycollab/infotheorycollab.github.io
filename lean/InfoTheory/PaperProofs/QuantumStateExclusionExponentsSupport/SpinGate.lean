module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.PlateauLow
public import Mathlib.Analysis.SpecialFunctions.Arsinh

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology Spectral
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
variable {J : Type} [Fintype J] [DecidableEq J] {U : Op J} {n : ℕ}
variable {δ : ℝ} {a : Fin 3}

def spinGain (t : ℝ) := xData.functional (fun j => exp (t*spinX j))
def phaseLoss (t : ℝ) := arsinh (sinh t/2)
def phaseRate (t δ : ℝ) := 2*t*δ - phaseLoss t

theorem gain_matrix (t : ℝ) : spinGain t = meridian (cosh (t/2)) (sinh (t/2)) 0 := by
  have he : (fun j => exp (t*spinX j)) = pairValues (exp (t/2)) (exp (-(t/2))) := by
    funext j
    fin_cases j <;> simp [spinX,pairValues] <;> ring_nf
  rw [spinGain,he,xData_eval,Real.cosh_eq,Real.sinh_eq]

def tiltDiag (c : ℝ) : Op (Fin 2) :=
  !![orbOverlap*(c:ℂ) + (1-omega3)/2,0;0,orbOverlap*(c:ℂ) - (1-omega3)/2]
def tiltFlip (s : ℝ) : Op (Fin 2) := !![0,orbOverlap*(s:ℂ);orbOverlap*(s:ℂ),0]

theorem gain_decomposition (t : ℝ) :
    spinGain t * phaseGate 1 * spinGain t = tiltDiag (cosh t) + tiltFlip (sinh t) := by
  have h₁ := congrArg Complex.ofReal (Real.cosh_sq_sub_sinh_sq (t/2))
  have h₂ := congrArg Complex.ofReal (Real.cosh_two_mul (t/2))
  have h₃ := congrArg Complex.ofReal (Real.sinh_two_mul (t/2))
  rw [show 2*(t/2) = t by ring] at h₂ h₃
  push_cast at h₁ h₂ h₃
  rw [gain_matrix]
  have hc : conj omega3 = -1-omega3 := omega_conj
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tiltDiag,tiltFlip,meridian,orbOverlap,phaseGate,root3,vecMul_diagonal,Matrix.mul_apply,Fin.sum_univ_two]
  · linear_combination (1-omega3)/2*h₁ - (1+omega3)/2*h₂
  · linear_combination -(1+omega3)/2*h₃
  · linear_combination -(1+omega3)/2*h₃
  · linear_combination (omega3-1)/2*h₁ - (1+omega3)/2*h₂

theorem tiltDiag_square (t : ℝ) :
    (tiltDiag (cosh t))ᴴ * tiltDiag (cosh t) = (((1+(sinh t/2)^2:ℝ)):ℂ) • (1:Op (Fin 2)) := by
  have h := congrArg Complex.ofReal (Real.cosh_sq_sub_sinh_sq t)
  push_cast at h
  rw [← Complex.ofReal_cosh] at h
  have hf : omega3^2+omega3+1 = 0 := by rw [omega_sq,omega_conj]; ring
  have hc : conj omega3 = -1-omega3 := omega_conj
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tiltDiag,orbOverlap,Matrix.mul_apply,Fin.sum_univ_two,hc,map_ofNat,-Complex.ofReal_cosh]
  · linear_combination 1/4*h - ((cosh t:ℂ)-1)^2/4*hf
  · linear_combination 1/4*h - ((cosh t:ℂ)+1)^2/4*hf

theorem tiltFlip_square (s : ℝ) :
    (tiltFlip s)ᴴ * tiltFlip s = (((s/2)^2:ℝ):ℂ) • (1:Op (Fin 2)) := by
  have hf : omega3^2+omega3+1 = 0 := by rw [omega_sq,omega_conj]; ring
  have hc : conj omega3 = -1-omega3 := omega_conj
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tiltFlip,orbOverlap,Matrix.mul_apply,Fin.sum_univ_two,hc,map_ofNat] <;>
    linear_combination -(s:ℂ)^2/4*hf

theorem norm_pull (U : Op J) (v : J → ℂ) : sizeSq (U *ᵥ v) = Q (Uᴴ * U) v := by
  rw [sizeSq,Q,quad,one_mulVec,star_mulVec,← dotProduct_mulVec,mulVec_mulVec]
  rfl

theorem two_squares {A B : Op J} {c s : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s)
    (ha : Aᴴ * A = ((c^2:ℝ):ℂ) • (1:Op J)) (hb : Bᴴ * B = ((s^2:ℝ):ℂ) • (1:Op J)) :
    (A+B)ᴴ * (A+B) ≤ (((s+c)^2:ℝ):ℂ) • (1:Op J) := by
  apply le_of_Q (posSemidef_conjTranspose_mul_self _) (PosSemidef.one.smul
    (Complex.zero_le_real.mpr (sq_nonneg _)))
  intro v
  have h := pairing_sq (A *ᵥ v) (B *ᵥ v)
  rw [norm_pull,norm_pull,ha,hb,Q_scale,Q_scale,← sizeSq] at h
  have he : pairing (A *ᵥ v) (B *ᵥ v) ≤ c*s*sizeSq v := by
    refine (le_abs_self _).trans ?_
    rw [← Real.sqrt_sq (mul_nonneg (mul_nonneg hc hs) (size_nonneg v))]
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  rw [← norm_pull,add_mulVec,size_add,norm_pull,norm_pull,ha,hb,Q_scale,Q_scale,Q_scale,← sizeSq]
  linarith

theorem gain_bound {t : ℝ} (ht : 0 < t) :
    (spinGain t * phaseGate 1 * spinGain t)ᴴ * (spinGain t * phaseGate 1 * spinGain t) ≤
      (((exp (phaseLoss t))^2:ℝ):ℂ) • (1:Op (Fin 2)) := by
  rw [gain_decomposition,phaseLoss,Real.exp_arsinh]
  apply two_squares (Real.sqrt_nonneg _) (half_pos (Real.sinh_pos_iff.mpr ht)).le _
    (tiltFlip_square _)
  rw [Real.sq_sqrt (by positivity),tiltDiag_square]

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
