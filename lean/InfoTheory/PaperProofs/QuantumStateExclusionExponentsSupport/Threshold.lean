module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.ReflectedLog
public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Qubit
public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Midpoint
public import Mathlib.Analysis.SpecialFunctions.Artanh

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
variable {η θ : ℝ}

def meridian (u x z : ℝ) : Op (Fin 2) :=
  !![((u+z:ℝ):ℂ),(x:ℂ);(x:ℂ),((u-z:ℝ):ℂ)]

def polar (η θ : ℝ) := meridian (1/2) (η/2 * sin θ) (η/2 * cos θ)

def frame (θ : ℝ) : Op (Fin 2) :=
  !![(cos (θ/2):ℂ), (sin (θ/2):ℂ); (sin (θ/2):ℂ), -(cos (θ/2):ℂ)]

def pairValues (t u : ℝ) : Fin 2 → ℝ := ![t,u]

def baseline (η : ℝ) := log 2 - 1/2*log (1-η^2)

theorem north_unit : star north ⬝ᵥ north = 1 := by simp [north,dotProduct,Fin.sum_univ_two]

theorem meridian_quad (c x z : ℝ) : quad (meridian c x z) north = ↑(c+z) := by
  simp [north,quad,mulVec,dotProduct,Fin.sum_univ_two,meridian]

theorem meridian_perp (c x z : ℝ) :
    quad (meridian c x z) north • perp north ≤ sandwich (perp north) (meridian c x z) ↔ z ≤ 0 := by
  have he : sandwich (perp north) (meridian c x z) -
      quad (meridian c x z) north • perp north = diagR (pairValues 0 (-2*z)) := by
    rw [meridian_quad]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [sandwich,perp,ket,Matrix.mul_apply,Fin.sum_univ_two,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,vecMulVec_apply,Pi.star_apply] <;>
      simp [north,meridian,
        diagR,pairValues]; ring
  rw [Matrix.le_iff,he]
  constructor
  · intro h
    have hh := h.diag_nonneg (i := 1)
    change 0 ≤ diagonal (fun i => ((pairValues 0 (-2*z) i):ℂ)) 1 1 at hh
    rw [diagonal_apply_eq,Complex.zero_le_real] at hh
    change 0 ≤ -2*z at hh
    linarith
  · intro h; apply diag_positive; intro j
    fin_cases j <;> simp [pairValues]; linarith

theorem frame_adj (θ : ℝ) : (frame θ)ᴴ = frame θ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [frame,-Complex.ofReal_cos,-Complex.ofReal_sin]

theorem frame_invol (θ : ℝ) : frame θ * frame θ = 1 := by
  have hh := congrArg Complex.ofReal (sin_sq_add_cos_sq (θ/2))
  push_cast at hh
  ext i j
  fin_cases i <;> fin_cases j <;> simp [frame,Matrix.mul_apply,Fin.sum_univ_two] <;>
    first | ring1 | linear_combination hh

theorem frame_formula (θ c z : ℝ) :
    rotate (frame θ) (diagR (pairValues (c+z) (c-z))) = meridian c (z*sin θ) (z*cos θ) := by
  have hh := congrArg Complex.ofReal (sin_sq_add_cos_sq (θ/2))
  have he : cos θ = 2*cos (θ/2)^2-1 := by rw [← cos_two_mul]; ring_nf
  have hf : sin θ = 2*sin (θ/2)*cos (θ/2) := by rw [← sin_two_mul]; ring_nf
  push_cast at hh
  rw [rotate,frame_adj,he,hf]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [frame,Matrix.mul_apply,vecMul_diagonal,Fin.sum_univ_two,diagR,pairValues,meridian]
  · linear_combination (c-z:ℂ)*hh
  · ring
  · ring
  · linear_combination (c+z:ℂ)*hh

def polarData (hη : η ∈ Set.Ioo (0:ℝ) 1) (θ : ℝ) : Spectral (polar η θ) where
  U := frame θ
  s := pairValues (1/2 + η/2) (1/2 - η/2)
  left := by rw [frame_adj,frame_invol]
  right := by rw [frame_adj,frame_invol]
  nonneg := by
    intro i
    fin_cases i <;> simp [pairValues] <;> linarith [hη.1,hη.2]
  eq := (frame_formula θ (1/2) (η/2)).symm

theorem polar_eigen (hη : η ∈ Set.Ioo (0:ℝ) 1) (θ : ℝ) (i : Fin 2) :
    0 < (polarData hη θ).s i := by
  fin_cases i <;> simp [polarData,pairValues] <;> linarith [hη.1,hη.2]

theorem polar_pd (hη : η ∈ Set.Ioo (0:ℝ) 1) (θ : ℝ) : (polar η θ).PosDef := by
  let D := polarData hη θ
  have hh : (diagR D.s).PosDef := PosDef.diagonal (fun i => Complex.zero_lt_real.mpr (polar_eigen hη θ i))
  have hu : IsUnit D.Uᴴ := (isUnit_iff_isUnit_det _).mpr (isUnit_det_of_left_inverse D.right)
  have hk := hh.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.mpr hu)
  rwa [conjTranspose_conjTranspose,← D.eq] at hk

theorem polar_trace (η θ : ℝ) : (polar η θ).trace = 1 := by
  simp [polar,meridian,Matrix.trace,Fin.sum_univ_two]
  ring

theorem polar_reflection (η θ : ℝ) : sandwich (reflection north) (polar η θ) = polar η (-θ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [sandwich,reflection,ket,Matrix.mul_apply,Fin.sum_univ_two,Matrix.add_apply,Matrix.sub_apply,Matrix.one_apply,vecMulVec_apply,Pi.star_apply] <;> simp [north,polar,meridian]

theorem polar_log (hη : η ∈ Set.Ioo (0:ℝ) 1) (θ : ℝ) :
    (polarData hη θ).hamiltonian = meridian (baseline η) (-artanh η*sin θ) (-artanh η*cos θ) := by
  have hp : 0 < 1+η := by linarith [hη.1]
  have hq : 0 < 1-η := by linarith [hη.2]
  have he : (polarData hη θ).energyLevel =
      pairValues (baseline η + -artanh η) (baseline η - -artanh η) := by
    rw [baseline,artanh_eq_half_log ⟨by linarith [hη.1],hη.2.le⟩,
      show 1-η^2 = (1+η)*(1-η) by ring,log_mul hp.ne' hq.ne',log_div hp.ne' hq.ne']
    funext i
    fin_cases i <;> simp [Spectral.energyLevel,polarData,pairValues,-one_div,show 1/2 + η/2 = (1+η)/2 by ring,show 1/2 - η/2 = (1-η)/2 by ring,
      log_div hp.ne' two_ne_zero,log_div hq.ne' two_ne_zero] <;> ring
  rw [Spectral.hamiltonian,he]
  exact frame_formula _ _ _

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
