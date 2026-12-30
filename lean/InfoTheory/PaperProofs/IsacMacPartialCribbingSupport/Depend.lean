import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Transmit
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Crib
variable {A B D E X Y G H O U V J K : Type} {m t b : ℕ}

namespace Sensing
variable [Fintype A] [Fintype B]
variable (S : Sensing A B D E m t) (T : S.Books X Y G H O U V J K)
  (x : Fin b → Fin m → A) (y : Fin b → Fin m → B)
  (u : ℕ → U) (v : ℕ → V) (j : ℕ → J) (k : ℕ → K)

theorem sameX (seed : V) (a : ℕ) (x' : Fin b → Fin m → A)
    (trace other : ℕ → Fin m → H)
    (hx : ∀ i : Fin b, i.val < a → x i = x' i)
    (ht : ∀ i, i < a → trace i = other i) :
    S.transmitX T x u j seed a trace = S.transmitX T x' u j seed a other := by
  have hh (i : ℕ) (hi : i ≤ a) :
      S.fromY T u seed trace i = S.fromY T u seed other i :=
    track_past _ _ i trace other (fun r hr => ht r (hr.trans_le hi))
  have hp : S.sendLeft x a (fun r => (S.fromY T u seed trace (r+1)).2) =
      S.sendLeft x' a (fun r => (S.fromY T u seed other (r+1)).2) := by
    funext p
    unfold sendLeft
    cases he : origin b a p.val with
    | none => rfl
    | some c =>
      have ha := origin_some.mp he
      simp only [hx c (by omega)]
      let vals := fun i : Fin t => (S.fromY T u seed trace (c.val+i.val+1+1)).2 i
      let t' := fun i : Fin t => (S.fromY T u seed other (c.val+i.val+1+1)).2 i
      change S.encodeLeft (x' c) vals p = S.encodeLeft (x' c) t' p
      have ht' (i : Fin t) (hi : i < p) : vals i = t' i := by
        unfold vals t'
        rw [hh _ (by omega)]
      unfold encodeLeft
      split <;> split
      · rename_i h h'
        apply S.left_local
        exact fun i hi => (h.choose_spec i hi).trans ((ht' i hi).trans (h'.choose_spec i hi).symm)
      · rename_i h h'
        exact False.elim (h' ⟨_,fun i hi => (h.choose_spec i hi).trans (ht' i hi)⟩)
      · rename_i h h'
        exact False.elim (h ⟨_,fun i hi => (h'.choose_spec i hi).trans (ht' i hi).symm⟩)
      · rfl
  simp only [transmitX,hh a le_rfl,hp]

theorem sameY (seed : U) (a : ℕ) (y' : Fin b → Fin m → B)
    (trace other : ℕ → Fin m → G)
    (hx : ∀ i : Fin b, i.val < a → y i = y' i)
    (ht : ∀ i, i < a → trace i = other i) :
    S.transmitY T y v k seed a trace = S.transmitY T y' v k seed a other := by
  have hh (i : ℕ) (hi : i ≤ a) :
      S.fromX T v seed trace i = S.fromX T v seed other i :=
    track_past _ _ i trace other (fun r hr => ht r (hr.trans_le hi))
  have hp : S.sendRight y a (fun r => (S.fromX T v seed trace (r+1)).2) =
      S.sendRight y' a (fun r => (S.fromX T v seed other (r+1)).2) := by
    funext p
    unfold sendRight
    cases he : origin b a p.val with
    | none => rfl
    | some c =>
      have ha := origin_some.mp he
      simp only [hx c (by omega)]
      let vals := fun i : Fin t => (S.fromX T v seed trace (c.val+i.val+1+1)).2 i
      let t' := fun i : Fin t => (S.fromX T v seed other (c.val+i.val+1+1)).2 i
      change S.encodeRight (y' c) vals p = S.encodeRight (y' c) t' p
      have ht' (i : Fin t) (hi : i < p) : vals i = t' i := by
        unfold vals t'
        rw [hh _ (by omega)]
      unfold encodeRight
      split <;> split
      · rename_i h h'
        apply S.right_local
        exact fun i hi => (h.choose_spec i hi).trans ((ht' i hi).trans (h'.choose_spec i hi).symm)
      · rename_i h h'
        exact False.elim (h' ⟨_,fun i hi => (h.choose_spec i hi).trans (ht' i hi)⟩)
      · rename_i h h'
        exact False.elim (h ⟨_,fun i hi => (h'.choose_spec i hi).trans (ht' i hi).symm⟩)
      · rfl
  simp only [transmitY,hh a le_rfl,hp]
end Sensing
open Lean in
run_cmd do
  for n in #[``Sensing.sameX, ``Sensing.sameY] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
