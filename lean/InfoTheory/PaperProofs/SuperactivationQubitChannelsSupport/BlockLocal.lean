import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockDescent
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.PerturbCone
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Real

open Matrix Set
open scoped Matrix Kronecker ComplexOrder ComplexConjugate
open InfoTheory.PaperProofs.RegularizedReeAdditivityBounds
open InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
namespace Block
variable {I : Type} [Fintype I] [DecidableEq I]
variable {d : ℕ}
variable {J L : Type} [Fintype J] [Fintype L] [DecidableEq J] [DecidableEq L]
variable {R X B E : Type} [Fintype R] [Fintype X] [Fintype B] [Fintype E]
  [DecidableEq R] [DecidableEq X] [DecidableEq B] [DecidableEq E]

theorem positive_weight {A : Op Bit} (ha : A.PosSemidef) :
    ∃ (w : ℝ) (B : Op Bit), 0 ≤ w ∧ IsState B ∧ A = (w:ℂ) • B := by
  by_cases hz : A = 0
  · refine ⟨0,(2:ℂ)⁻¹ • (1 : Op Bit),le_rfl,⟨PosSemidef.one.smul (by positivity),?_⟩,?_⟩
    · norm_num [trace_smul,trace_one,Bit]
    · simp [hz]
  have ht : A.trace ≠ 0 := mt ha.trace_eq_zero_iff.mp hz
  obtain ⟨hr,hi⟩ := Complex.nonneg_iff.mp ha.trace_nonneg
  have he : (A.trace.re:ℂ) = A.trace := by apply Complex.ext <;> simp [hi]
  refine ⟨A.trace.re,A.trace⁻¹ • A,hr,⟨ha.smul (inv_nonneg.mpr ha.trace_nonneg),?_⟩,?_⟩
  · rw [trace_smul,smul_eq_mul,inv_mul_cancel₀ ht]
  rw [he,smul_smul,mul_inv_cancel₀ ht,one_smul]

theorem local_mixture (K : Op Bit) {A : Op (Bit × Bit)} (hs : Tie.Separable A) :
    Perturb.Mixture (act K A) := by
  obtain ⟨n,w,U,V,hw,_,hu,hv,rfl⟩ := hs
  choose v T h0 ht he using fun i => positive_weight ((hv i).1.mul_mul_conjTranspose_same K)
  refine ⟨Fin n,inferInstance,fun i => w i * v i,U,T,fun i => mul_nonneg (hw i) (h0 i),
    hu,ht,?_⟩
  rw [act,Matrix.mul_sum,Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_smul,Matrix.smul_mul,conjTranspose_kronecker,conjTranspose_one,
    ← mul_kronecker_mul,← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,
    he,kronecker_smul,smul_smul,Complex.ofReal_mul]

theorem local_pos {K : Op Bit} (hk : IsUnit K)
    {A : Op (Bit × Bit)} (ha : A.PosDef) : (act K A).PosDef := by
  apply ha.mul_mul_conjTranspose_same
  rw [vecMul_injective_iff_isUnit,isUnit_iff_isUnit_det,det_kronecker,det_one,one_pow,one_mul]
  exact ((isUnit_iff_isUnit_det _).mp hk).pow _

theorem local_trace (K : Op Bit) (A : Op (Bit × Bit)) :
    trL (act K A) = K * trL A * Kᴴ := trL_iso _ _ (by simp) _
end Block
open Lean in
run_cmd do
  for n in #[``Block.positive_weight, ``Block.local_mixture, ``Block.local_pos, ``Block.local_trace] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
