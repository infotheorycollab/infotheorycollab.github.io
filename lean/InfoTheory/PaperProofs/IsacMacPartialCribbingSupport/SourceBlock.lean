import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Normalized
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.OneSided
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
variable {A B X Y D E : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]

open Dialogue Bridge Filter
variable {t m : ℕ}

/-- A finite interactive code described by its ideal transcript on each pair
of source words. The two uniqueness conditions let the terminals reproduce
the next index using only their own word and the other side's past. -/
structure Sensing (A B D E : Type) (m t : ℕ) where
  k : Fin t → ℕ
  l : Fin t → ℕ
  kp : ∀ j, 0 < k j
  lp : ∀ j, 0 < l j
  left : (Fin m → A) → (Fin m → B) → (j : Fin t) → Fin (k j)
  right : (Fin m → A) → (Fin m → B) → (j : Fin t) → Fin (l j)
  left_local : ∀ x y y' j, (∀ i, i < j → right x y i = right x y' i) →
    left x y j = left x y' j
  right_local : ∀ x x' y j, (∀ i, i < j → left x y i = left x' y i) →
    right x y j = right x' y j
  aHat : (Fin m → A) → ((j : Fin t) → Fin (l j)) → Fin m → D
  bHat : (Fin m → B) → ((j : Fin t) → Fin (k j)) → Fin m → E

namespace Sensing
variable (S : Sensing A B D E m t)

abbrev Left := (i : Fin t) → Fin (S.k i)
abbrev Right := (i : Fin t) → Fin (S.l i)

def firstLoss (p : ProbDist A) (q : ProbDist B) (d : A → B → D → ℝ) :=
  average (iidDist p m) (iidDist q m)
    (fun x y => ∑ i, d (x i) (y i) (S.aHat x (S.right x y) i)) / m

def secondLoss (p : ProbDist A) (q : ProbDist B) (e : B → A → E → ℝ) :=
  average (iidDist p m) (iidDist q m)
    (fun x y => ∑ i, e (y i) (x i) (S.bHat y (S.left x y) i)) / m

def encodeLeft (x : Fin m → A) (v : S.Right) (j : Fin t) : Fin (S.k j) :=
  if h : ∃ y, ∀ i, i < j → S.right x y i = v i then S.left x h.choose j else ⟨0,S.kp j⟩

def encodeRight (y : Fin m → B) (v : S.Left) (j : Fin t) : Fin (S.l j) :=
  if h : ∃ x, ∀ i, i < j → S.left x y i = v i then S.right h.choose y j else ⟨0,S.lp j⟩

theorem send_left (x : Fin m → A) (y : Fin m → B) (v : S.Right) (j : Fin t)
    (h : ∀ i, i < j → S.right x y i = v i) : S.encodeLeft x v j = S.left x y j := by
  have he : ∃ y, ∀ i, i < j → S.right x y i = v i := ⟨y,h⟩
  rw [encodeLeft,dif_pos he]
  exact S.left_local _ _ _ _ (fun i hi => (he.choose_spec i hi).trans (h i hi).symm)

theorem send_right (x : Fin m → A) (y : Fin m → B) (v : S.Left) (j : Fin t)
    (h : ∀ i, i < j → S.left x y i = v i) : S.encodeRight y v j = S.right x y j := by
  have he : ∃ x, ∀ i, i < j → S.left x y i = v i := ⟨x,h⟩
  rw [encodeRight,dif_pos he]
  exact S.right_local _ _ _ _ (fun i hi => (he.choose_spec i hi).trans (h i hi).symm)
end Sensing
open Lean in
run_cmd do
  for n in #[``Sensing.firstLoss, ``Sensing.secondLoss, ``Sensing.encodeLeft, ``Sensing.encodeRight, ``Sensing.send_left, ``Sensing.send_right] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
