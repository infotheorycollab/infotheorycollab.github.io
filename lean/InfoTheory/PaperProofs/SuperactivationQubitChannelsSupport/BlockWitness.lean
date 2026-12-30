import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockExtend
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
variable [Nonempty I] [Nonempty J] [Nonempty L]

def Advantage (N : FaithfulChannelMap (Slot d × I) J)
    (P : FaithfulChannelMap (Slot d × I) L) : Prop :=
  ∃ ρ : Fin 2 → Op (Slot d × I), (∀ i, IsState (ρ i)) ∧
    trL (ρ 0) = trL (ρ 1) ∧
    holevoNat (fun _ : Fin 2 => 1/2) (fun i => P.toFun (ρ i)) <
      holevoNat (fun _ : Fin 2 => 1/2) (fun i => N.toFun (ρ i))

theorem marginal (A : Op (Slot d × I)) (W : Op I) (z w : ℂ) :
    trL (A + z • w • shift W d) = trL A := by
  ext i j
  simp only [trL,of_apply,Matrix.add_apply,Matrix.smul_apply,shift,
    kronecker_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum,
    ← Finset.sum_mul]
  have h : ∑ k, H d k k = 0 := H_trace d
  rw [h,zero_mul,mul_zero,mul_zero,add_zero]

theorem witness {N : FaithfulChannelMap (Slot d × I) J}
    {P : FaithfulChannelMap (Slot d × I) L}
    {A : Op (Slot d × I)} (hp : IsStrictlyPos A) (ht : A.trace = 1)
    {W : Op I} (hw : IsState W) (z : ℝ)
    (hg : bkmMetric (P.toFun ((z:ℂ) • shift W d)) (P.toFun A) <
      bkmMetric (N.toFun ((z:ℂ) • shift W d)) (N.toFun A)) : Advantage N P := by
  have hz : ((z:ℂ) • shift W d).IsHermitian := by
    rw [IsHermitian,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,(shift_herm hw d).eq]
  have hu : ((z:ℂ) • shift W d).trace = 0 := by rw [trace_smul,shift_trace,smul_zero]
  obtain ⟨ε,_,hl,hr,he⟩ := binary_gap (M₁:=N) (M₂:=P) hp ht hz hu hg
  refine ⟨![A + (ε:ℂ) • (z:ℂ) • shift W d,A + ((-ε:ℝ):ℂ) • (z:ℂ) • shift W d],?_,?_,he⟩
  · intro i
    fin_cases i
    · exact ⟨hl.posSemidef,by simp [trace_add,trace_smul,shift_trace,ht]⟩
    · exact ⟨hr.posSemidef,by simp [trace_add,trace_smul,shift_trace,ht]⟩
  · exact (marginal A W _ _).trans (marginal A W _ _).symm

end Block
open Lean in
run_cmd do
  for n in #[``Block.marginal, ``Block.witness] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
