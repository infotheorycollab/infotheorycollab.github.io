import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.BlockUse
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

namespace Block
variable {m n b : ℕ} {D : Type}

def offset (h : b*m ≤ n) (r : Fin b) (i : Fin m) :=
  useAt r.val i ((Nat.mul_le_mul_right m r.isLt).trans h)

theorem offset_inj (h : b*m ≤ n) :
    Function.Injective (fun w : Fin b × Fin m => offset h w.1 w.2) := by
  rintro ⟨r,i⟩ ⟨s,j⟩ he
  have hv := congrArg (fun l : Fin n => l.val / m) he
  have hw := congrArg (fun l : Fin n => l.val % m) he
  simp only [offset,quotient,remainder] at hv hw
  exact Prod.ext (Fin.ext hv) (Fin.ext hw)

def scatter [NeZero m] (d : D) (f : Fin b → Fin m → D) (l : Fin n) :=
  if h : l.val / m < b then f ⟨_,h⟩ ⟨l.val%m,Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne m))⟩
  else d

theorem scatter_at [NeZero m] (d : D) (f : Fin b → Fin m → D) (h : b*m ≤ n)
    (r : Fin b) (i : Fin m) :
    scatter d f (offset h r i) = f r i := by
  have hq : (offset h r i).val / m = r.val := quotient _ _ _
  have hr : (offset h r i).val % m = i.val := remainder _ _ _
  unfold scatter
  rw [dite_eq_left (hq.symm ▸ r.isLt : (offset h r i).val / m < b)]
  exact congrArg₂ f (Fin.ext hq) (Fin.ext hr)

theorem view_at (d : D) (x : Fin n → D) (h : b*m ≤ n) (r : Fin b) (i : Fin m) :
    view d x r i = x (offset h r i) := by
  unfold view Block.read
  rw [dite_eq_left (show r.val*m+i.val < n from (offset h r i).isLt)]
  rfl
end Block
open Lean in
run_cmd do
  for n in #[``Block.offset, ``Block.offset_inj, ``Block.scatter, ``Block.scatter_at, ``Block.view_at] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
