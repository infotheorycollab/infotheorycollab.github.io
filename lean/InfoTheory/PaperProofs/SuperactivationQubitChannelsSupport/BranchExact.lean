import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BranchReplace
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.FilterReduction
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

lemma rank_conj_unit (A ρ : Op X) (h : IsUnit A) :
    (A * ρ * Aᴴ).rank = ρ.rank := by
  have hd := (isUnit_iff_isUnit_det A).mp h
  rw [rank_mul_eq_left_of_isUnit_det,rank_mul_eq_right_of_isUnit_det _ _ hd]
  rw [det_conjTranspose]; exact hd.star

lemma carry_invertible (h : ∀ j, IsUnit (K j)) (j : J) : IsUnit (carry Y K j) := by
  rw [carry,isUnit_iff_isUnit_det,det_kronecker,det_one,one_pow,mul_one]
  exact ((isUnit_iff_isUnit_det _).mp (h j)).pow _

def SameRank : Prop := ∀ ρ, IsState ρ →
  ∃ τ : Op X, IsState τ ∧ τ.rank = ρ.rank ∧ P.ic ρ ≤ N.ic τ

lemma branch_exact (h : BranchRule P N K W) (hw : ∀ j, (W j)ᴴ * W j = 1)
    (hk : ∀ j, IsUnit (K j)) : SameRank P N := by
  intro ρ hρ
  have : Nonempty X := by
    by_contra! he
    have hh := hρ.2
    simp [Matrix.trace] at hh
  have he := branch_ic P N K W h hw (rootState ρ)
  rw [rootState_eq hρ] at he
  exact select_some N (fun j => K j * ρ * (K j)ᴴ) (fun r => r = ρ.rank) (P.ic ρ)
    (fun j => hρ.1.mul_mul_conjTranspose_same _) (branch_total P N K W h hw hρ)
    (fun j => rank_conj_unit _ _ (hk j)) he

def CompleteExact : Prop := ∀ {U V H : Type} [Fintype U] [Fintype V] [Fintype H]
    [DecidableEq U] [DecidableEq V] [DecidableEq H] (L : Chan U V H),
      SameRank (P.tensor L) (N.tensor L)

lemma complete_exact (h : BranchRule P N K W) (hw : ∀ j, (W j)ᴴ * W j = 1)
    (hk : ∀ j, IsUnit (K j)) : CompleteExact P N := by
  intro U V H _ _ _ _ _ _ L
  exact branch_exact _ _ _ _ (branch_tensor P N K W h L) (carry_unit W hw) (carry_invertible K hk)

theorem filter_replacement (c : Filter.Chen) (a : Filter.Axes) (d : Filter.ChoiAD)
    (L : Chan Bit Bit E) (hn : ¬ L.AD) :
    ∃ (p : Fin 4 → ℝ) (hp : Weights p),
      ¬ (Pauli p hp).AD ∧ Filter.margin (Pauli p hp).choi = Filter.margin L.choi ∧
      CompleteExact (Pauli p hp) L ∧ Dom (Pauli p hp) L ∧ (Pauli p hp).Q ≤ L.Q := by
  obtain ⟨p,hp,T,U,_,hw,hk,hout,hna,hm⟩ := Filter.reduce_regular c a d L hn
  have hb : BranchRule (Pauli p hp) L T U := fun ρ => congrFun hout ρ
  have hd : Dom (Pauli p hp) L := rank_Dom (Pauli p hp) L (complete_rank (Pauli p hp) L T U hb hw)
  exact ⟨p,hp,hna,hm,complete_exact _ _ _ _ hb hw (fun j => (hk j).1),hd,hd.capacity⟩


open Lean in
run_cmd do
  for n in #[``rank_conj_unit, ``carry_invertible, ``SameRank, ``branch_exact, ``CompleteExact, ``complete_exact, ``filter_replacement] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
