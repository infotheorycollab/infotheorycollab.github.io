import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! The collision count behind the forest estimate of Lemma 1.
Orient each pair from its smaller to its larger index. The larger indices
are strictly increasing, so all other bits determine the entire word. -/
noncomputable section
open scoped Classical
open Finset
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion

abbrev Word (L : ℕ) := Fin L → Bool

variable {L m : ℕ}

def collisions (i j : Fin m ↪o Fin L) : Finset (Word L) :=
  univ.filter fun x => ∀ r, x (i r) = x (j r)

theorem forest_bound (i j : Fin m ↪o Fin L) (hne : ∀ r, i r ≠ j r) :
    (collisions i j).card ≤ 2 ^ (L - m) := by
  let top := fun r => max (i r) (j r)
  have ht : StrictMono top := fun _ _ h =>
    max_lt (lt_of_lt_of_le (i.strictMono h) (le_max_left _ _))
      (lt_of_lt_of_le (j.strictMono h) (le_max_right _ _))
  let free := (univ.image top)ᶜ
  have hf : free.card = L - m := by
    simp [free, Finset.card_compl, card_image_of_injective _ ht.injective]
  let encode : ↥(collisions i j) → (↥free → Bool) := fun x a => x.val a.val
  have hinj : Function.Injective encode := by
    intro x y h
    have hx := (mem_filter.mp x.property).2
    have hy := (mem_filter.mp y.property).2
    apply Subtype.ext
    funext a
    induction a using WellFoundedLT.induction with
    | ind a ih =>
      by_cases ha : a ∈ free
      · exact congrFun h ⟨a, ha⟩
      have hm : a ∈ univ.image top := by simpa [free] using ha
      obtain ⟨r, _, rfl⟩ := mem_image.mp hm
      rcases lt_or_gt_of_ne (hne r) with hr | hr
      · simp only [top, max_eq_right hr.le] at ih ⊢
        exact (hx r).symm.trans ((ih _ hr).trans (hy r))
      · simp only [top, max_eq_left hr.le] at ih ⊢
        exact (hx r).trans ((ih _ hr).trans (hy r).symm)
  simpa [Fintype.card_fun, hf] using Fintype.card_le_of_injective encode hinj

/-- Index the two increasing tuples by their deleted sets. -/
def witnesses (s t : Finset (Fin L)) : Finset (Word L) :=
  if h : tᶜ.card = sᶜ.card then
    let i := sᶜ.orderEmbOfFin rfl
    let j := tᶜ.orderEmbOfFin h
    if ∀ r, i r ≠ j r then collisions i j else ∅
  else ∅

theorem witness_bound (s t : Finset (Fin L)) :
    (witnesses s t).card ≤ 2 ^ s.card := by
  unfold witnesses
  split
  · dsimp only
    split
    · rename_i hn
      have e : L - sᶜ.card = s.card := by
        have := s.card_le_univ
        simp only [card_compl, Fintype.card_fin] at *
        omega
      exact e ▸ forest_bound (sᶜ.orderEmbOfFin rfl) _ hn
    · simp
  · simp

def smallMasks (L k : ℕ) : Finset (Finset (Fin L)) :=
  univ.powerset.filter fun s => s.card ≤ k

def badWords (L : ℕ) : Finset (Word L) :=
  let S := smallMasks L (5 * (L / 1000))
  (S ×ˢ S).biUnion fun p => witnesses p.1 p.2

theorem bad_count (L : ℕ) :
    (badWords L).card ≤ (smallMasks L (5 * (L / 1000))).card ^ 2 *
      2 ^ (5 * (L / 1000)) := by
  let S := smallMasks L (5 * (L / 1000))
  unfold badWords
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _p ∈ S ×ˢ S, 2 ^ (5 * (L / 1000)) := by
      apply sum_le_sum
      intro p hp
      exact (witness_bound _ _).trans (Nat.pow_le_pow_right (by decide)
        (mem_filter.mp (mem_product.mp hp).1).2)
    _ = _ := by simp [card_product, S, sq]

open Lean in
run_cmd do
  for nm in #[``forest_bound, ``witness_bound, ``bad_count] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
end
