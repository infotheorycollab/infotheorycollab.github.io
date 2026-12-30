import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Blocks
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Series

/-! For fixed gaps, marginalize over the skipped bits. At each sample
one skips k₀ sites before retaining the requested next symbol. -/
noncomputable section
open Finset
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
namespace StationaryLaw

variable {n : ℕ} (X : StationaryLaw)

def fixed : {n : ℕ} → (Fin n → ℕ) → Word n → List Bool → ℝ
  | 0, _, _, u => X.prob u
  | _+1, k, x, u =>
    skip (k 0) (fun v => fixed (Fin.tail k) (Fin.tail x) (v ++ [x 0])) u

theorem fixed_nonneg (k : Fin n → ℕ) (x : Word n) (u : List Bool) :
    0 ≤ X.fixed k x u ∧ X.fixed k x u ≤ X.prob u := by
  induction n generalizing u with
  | zero => exact ⟨X.nonneg _, le_rfl⟩
  | succ n ih =>
    rw [fixed]
    apply skip_bounds X.consistent
    intro v
    obtain ⟨ha,hb⟩ := ih (Fin.tail k) (Fin.tail x) (v ++ [x 0])
    refine ⟨ha,hb.trans ?_⟩
    cases x 0 <;> linarith [(X.consistent.2 v).2, X.nonneg (v ++ [false]), X.nonneg (v ++ [true])]

theorem skip_total {f : Bool → Word n → Law}
    (h : ∀ v, ∑ x, (f false x v + f true x v) = X.prob v) (m : ℕ) (u : List Bool) :
    (∑ x, (skip m (f false x) u + skip m (f true x) u)) = X.prob u := by
  induction m generalizing u with
  | zero => exact h u
  | succ m ih =>
    simp only [skip, sum_add_distrib] at *
    linarith [ih (u ++ [false]),ih (u ++ [true]),(X.consistent.2 u).2]

theorem fixed_total (k : Fin n → ℕ) (u : List Bool) :
    ∑ x : Word n, X.fixed k x u = X.prob u := by
  induction n generalizing u with
  | zero => simp [Word,fixed]
  | succ n ih =>
    let e : Bool × Word n ≃ Word (n+1) := Fin.consEquiv (fun _ => Bool)
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool, add_comm, ← sum_add_distrib]
    have hh := X.skip_total (f := fun a x v => X.fixed (Fin.tail k) x (v ++ [a]))
      (fun v => by rw [sum_add_distrib, ih, ih, (X.consistent.2 v).2]) (k 0) u
    simpa [e,fixed] using hh

def selected (k : Fin n → ℕ) (x : Word (n+1)) :=
  X.fixed k (Fin.tail x) [x 0]

theorem selected_total (k : Fin n → ℕ) : ∑ x, X.selected k x = 1 := by
  let e : Bool × Word n ≃ Word (n+1) := Fin.consEquiv (fun _ => Bool)
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  simpa [e,selected,fixed_total] using ((X.consistent.2 []).1.trans X.consistent.1)

open Lean in
run_cmd do
  for nm in #[``fixed_nonneg, ``skip_total, ``fixed_total, ``selected_total] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end StationaryLaw
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
end
