module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Double
public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Halfspace

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {n : ℕ} {p : ℝ}

def plusBasis (hp : p ∈ Set.Ioo (0:ℝ) (1/2)) : Spectral (signal p) where
  U := frame (π/2)
  s := pairValues p (1-p)
  left := xData.left
  right := xData.right
  nonneg := by
    intro i; fin_cases i <;> simp [pairValues] <;> linarith [hp.1,hp.2]
  eq := by
    have h := frame_formula (π/2) (1/2) (-(1-2*p)/2)
    rw [show (1:ℝ)/2 + -(1-2*p)/2 = p by ring,
      show (1:ℝ)/2 - -(1-2*p)/2 = 1-p by ring] at h
    change signal p = rotate (frame (π/2)) (diagR (pairValues p (1-p)))
    rw [h,signal,polar,sin_neg,cos_neg,cos_pi_div_two,sin_pi_div_two]
    congr 1 <;> ring

theorem plus_reverse (hp : p ∈ Set.Ioo (0:ℝ) (1/2)) :
    perturb p 0 = (plusBasis hp).functional (pairValues (1-p) p) := by
  have h := frame_formula (π/2) (1/2) ((1-2*p)/2)
  rw [show (1:ℝ)/2 + (1-2*p)/2 = 1-p by ring,
    show (1:ℝ)/2 - (1-2*p)/2 = p by ring] at h
  change perturb p 0 = rotate (frame (π/2)) _
  rw [h,perturb,polar,sub_zero]

def popIndex (i : Bits n) := bins i 1
def xMode (n k : ℕ) := (xData.lift n).U *ᵥ mode n k
def xProjector (n : ℕ) := (xData.lift n).component popIndex

theorem mode_transform_size (k : Fin (n+1)) : star (xMode n k) ⬝ᵥ xMode n k = 1 := by
  have hu := quad_real (show (1 : Op (Bits n)).PosSemidef from PosSemidef.one) (mode n k)
  rw [show Q 1 (mode n k) = 1 from mode_size (Nat.le_of_lt_succ k.isLt),
    quad,one_mulVec,Complex.ofReal_one] at hu
  rw [xMode,star_mulVec,← dotProduct_mulVec,mulVec_mulVec,(xData.lift n).left,one_mulVec,hu]

theorem plus_coordinates (i : Bits n) :
    ((xData.lift n).Uᴴ *ᵥ copies n north) i = ((√2/2)^n:ℝ) := by
  change ((tensor n xData.U)ᴴ *ᵥ copies n north) i = _
  rw [← tensor_adjoint,tensor_vec]
  have h (j : Fin 2) : (xData.Uᴴ *ᵥ north) j = (√2/2:ℝ) := by
    fin_cases j <;> simp [xData,polarData,frame,north,mulVec,dotProduct,Fin.sum_univ_two,
      show π/2/2 = π/4 by ring,Real.sin_pi_div_four,Real.cos_pi_div_four,map_ofNat]
  simp [copies,h,div_pow]

theorem projected_mode (k : Fin (n+1)) :
    xProjector n k *ᵥ copies n north = (((√2/2)^n * √(n.choose k:ℝ) : ℝ):ℂ) • xMode n k := by
  rw [xProjector,Spectral.component,Spectral.functional,rotate,← mulVec_mulVec,
    ← mulVec_mulVec,xMode,← mulVec_smul]
  congr 1
  ext i
  rw [diagR,mulVec_diagonal,plus_coordinates,Pi.smul_apply,smul_eq_mul]
  have he : popIndex i = k ↔ pop i = k.val := Fin.ext_iff
  have hp : (√(n.choose k:ℝ):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sqrt_pos_of_pos
      (by exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ k.isLt))).ne'
  by_cases h : popIndex i = k
  · simp [h,mode,he.mp h,hp]
  · simp [h,mode,mt he.mpr h]

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
