import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Frame
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Observed
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset Dialogue Record
variable {m n b : ℕ} {A M G H : Type}

namespace Block

def useAt (r : ℕ) (j : Fin m) (h : (r+1)*m ≤ n) : Fin n :=
  ⟨r*m+j.val,by rw [Nat.add_mul,one_mul] at h;omega⟩

theorem quotient (r : ℕ) (j : Fin m) (h : (r+1)*m ≤ n) :
    (useAt r j h).val / m = r := by
  have hp : 0 < m := Nat.zero_lt_of_lt j.isLt
  change (r*m+j.val) / m = r
  rw [Nat.add_comm,Nat.add_mul_div_right _ _ hp,Nat.div_eq_of_lt j.isLt,Nat.zero_add]

theorem remainder (r : ℕ) (j : Fin m) (h : (r+1)*m ≤ n) :
    (useAt r j h).val % m = j.val := by
  change (r*m+j.val) % m = j.val
  rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt j.isLt]

theorem lookup (r : ℕ) (j : Fin m) (h : (r+1)*m ≤ n)
    (d : G × H) (w : Fin n → G × H) (l : List (G × H))
    (hl : l.length = (useAt r j h).val) (hw : Policy.agrees w l)
    (s : ℕ) (hs : s < r) (k : Fin m) :
    observe d l s k = w (useAt s k ((Nat.mul_le_mul_right m (show s+1 ≤ r+1 by omega)).trans h)) := by
  have hp : (s+1)*m ≤ n := (Nat.mul_le_mul_right m (show s+1 ≤ r+1 by omega)).trans h
  have he : (useAt s k hp).val < l.length := by
    rw [hl]
    exact earlier s (useAt r j h) k (by rw [quotient];exact hs)
  unfold observe
  have he' := hw (useAt s k hp) he
  unfold useAt at he'
  rw [he']
  rfl
end Block
open Lean in
run_cmd do
  for n in #[``Block.useAt, ``Block.quotient, ``Block.remainder, ``Block.lookup] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
