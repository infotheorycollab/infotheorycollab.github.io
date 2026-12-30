import Mathlib.GroupTheory.Index
import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.Book

noncomputable section
namespace InfoTheory.PaperProofs.TwoObserverKmStateDmc
open Filter Topology InfoTheory.Bridge InfoTheory.Known
open scoped Classical

open Finset
namespace Nested
variable {F G K L : Type} [Field F] [Fintype G] [AddCommGroup G] [Module F G]
  [Fintype K] [AddCommGroup K] [Module F K] [Fintype L] [AddCommGroup L] [Module F L]

def suffix (A : Checks F G K L) : G →+ L where
  toFun x := (A x).2
  map_zero' := by simp
  map_add' x y := by simp

theorem suffix_card (A : Checks F G K L) :
    Fintype.card G ≤ Fintype.card (suffix A).ker * Fintype.card L := by
  have h := AddSubgroup.card_ker_mul_card_range (suffix A)
  simp only [Nat.card_eq_fintype_card] at h
  rw [← h]
  exact Nat.mul_le_mul_left _ (Fintype.card_le_of_injective _ Subtype.val_injective)

def coset (A : Checks F G K L) (T : Finset G) (d : K) (e : G → G) : Book G where
  X := (suffix A).ker
  K := K
  L := G
  D := ⟨K × L,L,scheme A T d e⟩
  enc := Subtype.val
  fst := pre A
  snd := fun t b => b + e t
  dec := fun k y => Function.invFun (fun x : (suffix A).ker => (x:G))
    (y - decoder T A (k-d,(A y).2))
  correct := by
    intro x t z h
    have hx : (A x).2 = 0 := x.property
    change decoder T A ((A (t+z)).1-d,(A (t+z)).2-(A (t-e t)).2) = e t+z at h
    have hh : (A ((x:G)+z+e t)).2 = (A (t+z)).2-(A (t-e t)).2 := by
      simp only [map_add,map_sub,Prod.snd_add,Prod.snd_sub,hx]
      abel
    change Function.invFun (fun x : (suffix A).ker => (x:G))
      ((x:G)+z+e t - decoder T A ((A (t+z)).1-d,(A ((x:G)+z+e t)).2)) = x
    rw [hh,h,show (x:G)+z+e t-(e t+z) = x by abel]
    exact Function.leftInverse_invFun Subtype.val_injective x

theorem coset_size (A : Checks F G K L) (T : Finset G) (d : K) (e : G → G) :
    Fintype.card G ≤ Fintype.card (coset A T d e).X * Fintype.card L :=
  suffix_card A

theorem translate [Fintype (Checks F G K L)] (A : Checks F G K L) (T : Finset G) (N : ProbDist G) (p : G → ℝ)
    (hp : ∀ e,0 ≤ p e) :
    ∃ d e, merit p N T A ≤ (scheme A T d e).success N := by
  let f := fun k => reward (pre A) (score N T A) k (best (pre A) (score N T A) k)
  obtain ⟨d,hd⟩ := choose_offset (ProbDist.uniform : ProbDist G) (pre A) f
  let e := fun t => best (pre A) (score N T A) (pre A t - d)
  refine ⟨d,e, (fiber_selection p hp _ _ (score_mem N T A)).trans
    (hd.trans ?_)⟩
  unfold Plan.success
  apply sum_le_sum
  intro t _
  apply mul_le_mul_of_nonneg_left _ (ProbDist.nonneg _ _)
  change reward (pre A) (score N T A) (pre A t - d) (e t) ≤ _
  unfold reward
  split
  next h =>
    unfold score
    apply sum_le_sum
    intro z _
    rw [wins A T d e z t h]
  exact sum_nonneg fun z _ =>
    mul_nonneg (N.nonneg z) (by unfold Plan.win;split <;> norm_num)

end Nested

open Lean in
run_cmd do
  for n in #[``Nested.suffix_card, ``Nested.coset, ``Nested.translate] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.TwoObserverKmStateDmc
end
