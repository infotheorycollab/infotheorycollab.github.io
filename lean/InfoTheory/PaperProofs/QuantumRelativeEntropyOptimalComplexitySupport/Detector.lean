import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.QFT
import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.Readout

/-! Leakage and arbitrary Fourier events of the same projective readout. -/
noncomputable section
open Matrix Real Finset InfoTheory
open scoped Matrix MatrixOrder ComplexOrder Kronecker ComplexConjugate Matrix.Norms.L2Operator
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Jordan
open Recovery (Op)
open Window
variable {K I J : Type} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] {L q N : ℕ} {δ : ℝ}
  {V : Matrix K I ℂ} {Q : Matrix J I ℂ}

def detect (V : Matrix K I ℂ) (Q : Matrix J I ℂ) (s : Finset J) :=
  diagonal (fun j : J => if j ∈ s then (1:ℂ) else 0) * Q * Vᴴ

lemma detector_norm [Nonempty I] (hv : Vᴴ*V=1) (hq : Qᴴ*Q=1) (s : Finset J) :
    ‖detect V Q s‖ ≤ 1 := by
  unfold detect
  apply (l2_opNorm_mul _ _).trans
  rw [l2_opNorm_conjTranspose,iso_norm hv,mul_one]
  apply (l2_opNorm_mul _ _).trans
  rw [iso_norm hq,mul_one,l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  split <;> simp

lemma leak_proj (hv : Vᴴ*V=1) : IsStarProjection (1-V*Vᴴ) := by
  have ht : IsStarProjection (V*Vᴴ) := by
    constructor
    · rw [IsIdempotentElem,Matrix.mul_assoc,← Matrix.mul_assoc Vᴴ,hv,Matrix.one_mul]
    · simp [IsSelfAdjoint,star_eq_conjTranspose]
  constructor
  · rw [IsIdempotentElem,sub_mul,one_mul,mul_sub,mul_one,ht.isIdempotentElem.eq,sub_self,sub_zero]
  · simp [IsSelfAdjoint,ht.isSelfAdjoint.star_eq]

lemma detector_probability (hv : Vᴴ*V=1) (Q : Matrix J I ℂ) (s : Finset J)
    (f w : I → ℂ) :
    ‖detect V Q s * (V * diagonal f * ket w)‖^2 =
      ∑ j ∈ s, ‖∑ i, Q j i * (f i * w i)‖^2 := by
  have he : detect V Q s * (V * diagonal f * ket w) =
      ket (fun j => if j ∈ s then ∑ i, Q j i * (f i * w i) else 0) := by
    unfold detect
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ Vᴴ V,hv,Matrix.mul_one,
      Matrix.mul_assoc,Matrix.mul_assoc]
    ext j u
    by_cases h : j ∈ s <;> simp [ket,h,Matrix.mul_apply,Matrix.diagonal_apply,ite_mul]
  rw [he,ket_norm]
  calc
    _ = ∑ j, if j ∈ s then ‖∑ i, Q j i * (f i * w i)‖^2 else 0 := by
      exact sum_congr rfl fun j _ => by split <;> simp
    _ = _ := by rw [← Finset.sum_filter];simp

theorem measurement [Nonempty I] (hv : Vᴴ*V=1) (hq : Qᴴ*Q=1)
    (a : Matrix K Unit ℂ) (f w : I → ℂ)
    (he : ∀ {H : Type} [Fintype H] [DecidableEq H] (M : Matrix H K ℂ), ‖M‖ ≤ 1 →
      ‖M*a‖^2 ≤ 2*‖M*(V*diagonal f*ket w)‖^2 + δ/8)
    (s : Finset J) :
    ‖(1-V*Vᴴ)*a‖^2 + ‖detect V Q s*a‖^2 ≤
      2*(∑ j ∈ s, ‖∑ i, Q j i * (f i * w i)‖^2) + δ/4 := by
  have h1 := he _ (leak_proj hv).norm_le
  have h2 := he _ (detector_norm hv hq s)
  rw [detector_probability hv] at h2
  have hz : (1-V*Vᴴ)*V = 0 := by
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,hv,Matrix.mul_one,sub_self]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hz,Matrix.zero_mul,Matrix.zero_mul,norm_zero] at h1
  linarith
end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Jordan
