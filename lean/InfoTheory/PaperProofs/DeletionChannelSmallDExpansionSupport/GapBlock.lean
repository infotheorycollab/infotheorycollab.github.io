import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.ReadGaps

/-! Push forward a finite input block through prescribed gaps. -/
noncomputable section
open Finset
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.StationaryLaw
variable (X : StationaryLaw) {n R : ℕ}

theorem fixed_block (k : Fin n → ℕ) (x : Word n) (u : List Bool)
    (h : n + ∑ i, k i ≤ R) :
    X.fixed k x u = ∑ y : Word R, if readGaps k (List.ofFn y) = x
      then X.prob (u ++ List.ofFn y) else 0 := by
  induction n generalizing R u with
  | zero =>
    simp only [Subsingleton.elim (readGaps k _) x,ite_true, fixed]
    exact (X.marginal_right R u).symm
  | succ n ih =>
    rw [Fin.sum_univ_succ] at h
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (show k 0 + 1 ≤ R by omega)
    have ht : n + ∑ i, Fin.tail k i ≤ r := by unfold Fin.tail; omega
    rw [show R = k 0 + (r+1) by omega]
    rw [fixed,skip_as_sum,sum_join (fun z => if readGaps k z = x then X.prob (u ++ z) else 0)]
    apply sum_congr rfl
    intro w _
    rw [ih (Fin.tail k) (Fin.tail x) _ ht,
      sum_cons r (fun z => if readGaps k (List.ofFn w ++ z) = x
        then X.prob (u ++ (List.ofFn w ++ z)) else 0)]
    apply sum_congr rfl
    intro y _
    have he (a : Bool) (v : Word n) :
        Fin.cons a v = x ↔ a = x 0 ∧ v = Fin.tail x := by
      constructor
      · intro hh
        subst x
        simp
      · rintro ⟨rfl,rfl⟩
        simp
    simp only [read_cons, he]
    cases hx : x 0 <;> simp

open Lean in
run_cmd do
  for ax in ← collectAxioms ``fixed_block do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.StationaryLaw
end
