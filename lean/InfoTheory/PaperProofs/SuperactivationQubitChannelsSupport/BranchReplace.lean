import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BranchSelect
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.Replace
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

open scoped Kronecker
variable {X B E D Y C F R J : Type} [Fintype X] [Fintype B] [Fintype E] [Fintype D]
  [Fintype Y] [Fintype C] [Fintype F] [Fintype R] [Fintype J]
  [DecidableEq X] [DecidableEq B] [DecidableEq E] [DecidableEq D] [DecidableEq Y]
  [DecidableEq C] [DecidableEq F] [DecidableEq R]
variable (P : Chan X B D) (N : Chan X B E) (K : J → Op X) (W : J → Op B)

lemma trace_out (ρ : Op X) : (N.out ρ).trace = ρ.trace := by
  rw [Chan.out,trace_trR,trace_mul_cycle,N.iso,Matrix.one_mul]

lemma branch_total (h : BranchRule P N K W) (hw : ∀ j, (W j)ᴴ * W j = 1)
    {ρ : Op X} (hp : IsState ρ) :
    ∑ j, (K j * ρ * (K j)ᴴ).trace.re = 1 := by
  have he := (trace_out P ρ).trans hp.2
  rw [h,Matrix.trace_sum] at he
  have hw' (j : J) (σ : Op X) : (W j * N.out σ * (W j)ᴴ).trace = σ.trace := by
    rw [trace_mul_cycle,hw,Matrix.one_mul,trace_out]
  simp_rw [hw'] at he
  simpa only [Complex.re_sum,Complex.one_re] using congrArg Complex.re he

def PreservesRank : Prop := ∀ ρ, IsState ρ →
  ∃ τ : Op X, IsState τ ∧ τ.rank ≤ ρ.rank ∧ P.ic ρ ≤ N.ic τ

lemma branch_replace (h : BranchRule P N K W) (hw : ∀ j, (W j)ᴴ * W j = 1) :
    PreservesRank P N := by
  intro ρ hρ
  haveI : Nonempty X := by
    by_contra! he
    have hh := hρ.2
    simp [Matrix.trace] at hh
  have he := branch_ic P N K W h hw (rootState ρ)
  rw [rootState_eq hρ] at he
  exact select_some N (fun j => K j * ρ * (K j)ᴴ) (fun r => r ≤ ρ.rank) (P.ic ρ)
    (fun j => hρ.1.mul_mul_conjTranspose_same _) (branch_total P N K W h hw hρ)
    (fun j => (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)) he

def CompleteRank : Prop := ∀ {U V H : Type} [Fintype U] [Fintype V] [Fintype H]
    [DecidableEq U] [DecidableEq V] [DecidableEq H] (L : Chan U V H),
      PreservesRank (P.tensor L) (N.tensor L)

lemma complete_rank (h : BranchRule P N K W) (hw : ∀ j, (W j)ᴴ * W j = 1) :
    CompleteRank P N := by
  intro U V H _ _ _ _ _ _ L
  exact branch_replace _ _ _ _ (branch_tensor P N K W h L) (carry_unit W hw)

lemma rank_Q1 [Nonempty X] (h : PreservesRank P N) : P.Q1 ≤ N.Q1 := by
  apply P.Q1_le
  intro ρ hp
  obtain ⟨τ,ht,_,he⟩ := h ρ hp
  exact he.trans (N.ic_le_Q1 ht)

lemma rank_Dom [Nonempty X] (h : CompleteRank P N) : Dom P N := by
  intro U V H _ _ _ _ _ _ _ L
  exact rank_Q1 _ _ (h L)


open Lean in
run_cmd do
  for n in #[``trace_out, ``branch_total, ``PreservesRank, ``branch_replace, ``CompleteRank, ``complete_rank, ``rank_Q1, ``rank_Dom] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
