module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Signals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {p ε δ μ : ℝ}
variable {c x z : ℝ}

theorem meridian_pos (h : |x| + |z| ≤ c) : (meridian c x z).PosSemidef := by
  let r : ℝ := if x < 0 then -1 else 1
  have hr : r^2 = 1 := by unfold r; split <;> norm_num
  have hx : |x| * r = x := by
    unfold r; split
    · rw [abs_of_neg (by assumption)]; ring
    · rw [abs_of_nonneg (le_of_not_gt (by assumption)),mul_one]
  let u : Fin 2 → ℂ := ![1,(r:ℂ)]
  have he : meridian c x z =
      diagR (pairValues (c+z-|x|) (c-z-|x|)) + ((|x|:ℝ):ℂ) • ket u := by
    have hh := congrArg Complex.ofReal hx
    have hk := congrArg Complex.ofReal hr
    push_cast at hh hk
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.add_apply,Matrix.smul_apply,ket,vecMulVec_apply,Pi.star_apply] <;>
      simp [u,meridian,diagR,pairValues]
    · exact hh.symm
    · exact hh.symm
    · linear_combination -((|x|:ℝ):ℂ)*hk
  rw [he]
  apply PosSemidef.add _ ((ket_pos u).smul (Complex.zero_le_real.mpr (abs_nonneg x)))
  apply diag_positive
  intro i; fin_cases i <;> simp [pairValues] <;> linarith [neg_le_abs z,le_abs_self z]

theorem perturb_gap (hp : p ∈ Set.Ioo (0:ℝ) (1/2)) (hδ : 0 ≤ δ) :
    perturb p δ ≤ perturb p 0 + (δ:ℂ) • (1:Op (Fin 2)) ∧
    perturb p 0 ≤ perturb p δ + (δ:ℂ) • (1:Op (Fin 2)) := by
  let η := (1-2*p)/2
  let x := η*(sin (π/2-δ) - sin (π/2))
  let z := η*(cos (π/2-δ) - cos (π/2))
  have hη : 0 < η := by unfold η; linarith [hp.2]
  have he : |x|+|z| ≤ δ := by
    have h₁ := abs_sin_sub_sin_le (π/2-δ) (π/2)
    have h₂ := abs_cos_sub_cos_le (π/2-δ) (π/2)
    rw [show π/2-δ-π/2 = -δ by ring,abs_neg,abs_of_nonneg hδ] at h₁ h₂
    unfold x z
    rw [abs_mul,abs_mul,abs_of_pos hη]
    apply (add_le_add (mul_le_mul_of_nonneg_left h₁ hη.le)
      (mul_le_mul_of_nonneg_left h₂ hη.le)).trans
    unfold η; nlinarith [hp.1]
  have hh : perturb p δ + (δ:ℂ) • (1:Op (Fin 2)) - perturb p 0 = meridian δ x z := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [perturb,polar,meridian,x,z,η] <;> ring
  have hk : perturb p 0 + (δ:ℂ) • (1:Op (Fin 2)) - perturb p δ = meridian δ (-x) (-z) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [perturb,polar,meridian,x,z,η] <;> ring
  rw [Matrix.le_iff,Matrix.le_iff,hh,hk]
  exact ⟨meridian_pos (by simpa),meridian_pos he⟩

theorem perturb_floor (hp : p ∈ Set.Ioo (0:ℝ) (1/2)) :
    (p:ℂ) • (1:Op (Fin 2)) ≤ perturb p 0 := by
  rw [← (signalData hp).functional_const,signal_reverse hp]
  apply Spectral.functional_mono
  intro j; fin_cases j <;> simp [pairValues]; linarith [hp.2]

theorem perturb_order (hp : p ∈ Set.Ioo (0:ℝ) (1/2)) (hδ : 0 ≤ δ) :
    perturb p δ ≤ ((1+δ/p:ℝ):ℂ) • perturb p 0 ∧
    ((1-δ/p:ℝ):ℂ) • perturb p 0 ≤ perturb p δ := by
  have hp' := hp.1
  have hh : (δ:ℂ) • (1:Op (Fin 2)) ≤ ((δ/p:ℝ):ℂ) • perturb p 0 := by
    have hk := (Matrix.le_iff.mp (perturb_floor hp)).smul
      (Complex.zero_le_real.mpr (div_nonneg hδ hp'.le))
    rw [smul_sub,smul_smul,← Complex.ofReal_mul,div_mul_cancel₀ _ hp'.ne'] at hk
    exact Matrix.le_iff.mpr hk
  obtain ⟨h,k⟩ := perturb_gap hp hδ
  rw [Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_one,add_smul,sub_smul,one_smul,
    sub_le_iff_le_add]
  exact ⟨h.trans (add_le_add le_rfl hh),k.trans (add_le_add le_rfl hh)⟩

variable {J : Type} [Fintype J] [DecidableEq J] [Nonempty J] {A B : Op J}

def relativeMax (hA : A.PosDef) (hB : B.PosDef) :=
  let D := spectral (sandwich_pd (sqrt_pd hB).inv hA).posSemidef
  univ.sup' univ_nonempty D.s

theorem relative_ceiling (hA : A.PosDef) (hB : B.PosDef) :
    0 < relativeMax hA hB ∧ A ≤ ((relativeMax hA hB:ℝ):ℂ) • B := by
  let U := CFC.sqrt B
  have hu : U.PosDef := sqrt_pd hB
  let D := spectral (sandwich_pd hu.inv hA).posSemidef
  have hh i : D.s i ≤ relativeMax hA hB := le_sup' D.s (mem_univ i)
  have hp i : 0 < D.s i := (sandwich_pd hu.inv hA).eigenvalues_pos _
  refine ⟨(hp (Classical.arbitrary J)).trans_le (hh _),?_⟩
  have hk : sandwich U⁻¹ A ≤ ((relativeMax hA hB:ℝ):ℂ) • (1:Op J) := by
    rw [← D.functional_const]
    exact D.eq.le.trans (D.functional_mono hh)
  have he := sandwich_mono hu.isHermitian hk
  have hl := sandwich_cancel hu.inv A
  rw [inv_invol hu] at hl
  rwa [hl,sandwich,Matrix.mul_smul,mul_one,Matrix.smul_mul,
    show U*U = B from CFC.sqrt_mul_sqrt_self _ hB.posSemidef.nonneg] at he

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
