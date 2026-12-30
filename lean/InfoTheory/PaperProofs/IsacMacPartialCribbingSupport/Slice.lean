import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Past
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.ConditionFresh
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset Dialogue Record
variable {m n b : ℕ} {A M G H : Type}

namespace Block

def read (a : A) (x : Fin n → A) (r : ℕ) (j : Fin m) : A :=
  if h : r*m+j.val < n then x ⟨_,h⟩ else a

def view (a : A) (x : Fin n → A) : Fin b → Fin m → A :=
  fun i => read a x i.val

def observe (v : G × H) (l : List (G × H)) (r : ℕ) (j : Fin m) :=
  (l.reverse[r*m+j.val]?).getD v

theorem earlier (r : ℕ) (i : Fin n) (j : Fin m) (h : r < i.val / m) :
    r*m+j.val < i.val := by
  calc
    _ < (r+1)*m := by rw [Nat.add_mul,one_mul];omega
    _ ≤ (i.val/m)*m := Nat.mul_le_mul_right _ h
    _ ≤ _ := Nat.div_mul_le_self _ _

theorem view_past (a : A) (x : Record M A n) (i k : Fin n) (hi : i ≤ k)
    (u : A) (r : Fin b) (hr : r.val < i.val / m) :
    view (b:=b) (m:=m) a (put k x u).1 r = view a x.1 r := by
  funext j
  have ht := earlier _ i j hr
  have hn := ht.trans i.isLt
  simp only [view,read,hn,dif_pos,put]
  exact Function.update_of_ne (show (⟨_,hn⟩ : Fin n) ≠ k from
    ne_of_lt (lt_of_lt_of_le (show (⟨_,hn⟩ : Fin n) < i from ht) hi)) _ _

theorem observe_past (v : G × H) (l : List (G × H)) (w : Fin n → G × H)
    (i : Fin n) (hl : l.length = i.val) (hw : Policy.agrees w l) (r : ℕ) (hr : r < i.val/m) :
    observe (m:=m) v l r = read v w r := by
  funext j
  have ht := earlier _ i j hr
  have hn := ht.trans i.isLt
  have he := hw ⟨_,hn⟩ (by simpa only [hl] using ht)
  simp only [observe,read,hn,dif_pos,he,Option.getD_some]
end Block
open Lean in
run_cmd do
  for n in #[``Block.read, ``Block.view, ``Block.observe, ``Block.earlier, ``Block.view_past, ``Block.observe_past] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
