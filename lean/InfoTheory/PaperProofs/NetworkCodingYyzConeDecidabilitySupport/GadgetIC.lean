import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.Gadget
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.GroupModel
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset
namespace Gadget
variable {n : ℕ} [NeZero n]

inductive want : Label n → Finset (Label n) → Prop
  | all (x : Sig n) : want (sig x) (univ.image src)
  | localMap (x : Sig n) : want (sig x) (inputs x)
  | request (p : Sink n) : want (src (target p)) (side p)

abbrev number (n : ℕ) := Fintype.equivFin (Label n)
def listed (A : Finset (Label n)) := A.image (number n)

variable (w : Label n → ℕ) (hw : ∀ z, 0 < w z)
def bandwidth := ∑ x, w (sig x)

def ic : IC (Fintype.card (Label n)) where
  w i := w ((number n).symm i)
  pos i := hw _
  bc := bandwidth w
  hbc := by
    have h := hw (sig (.v (0 : Fin n)))
    exact h.trans_le (single_le_sum (f:=fun x => w (sig x))
      (fun _ _ => Nat.zero_le _) (mem_univ _))
  demands := by
    classical
    exact univ.filter fun d => ∃ l A, want l A ∧ number n l = d.1 ∧ listed A = d.2

theorem request_iff (d) :
    d ∈ (ic w hw).demands ↔ ∃ l A, want l A ∧ number n l = d.1 ∧ listed A = d.2 := by
  classical
  simp [ic]

lemma request_mem {l : Label n} {A : Finset (Label n)} (h : want l A) :
    (number n l,listed A) ∈ (ic w hw).demands :=
  (request_iff w hw _).mpr ⟨_,_,h,rfl,rfl⟩

lemma want_fresh {l : Label n} {A : Finset (Label n)} (h : want l A) : l ∉ A := by
  cases h with
  | all x => simp [src,sig]
  | localMap x => cases x <;> simp [inputs,vs,src,sig]
  | request p =>
    cases p with
    | upper q =>
      have he : full n ≠ q.val.1 := by
        intro e
        exact q.property (by rw [← e];exact mem_univ _)
      simp [side,target,src,sig,he]
    | _ => simp [side,target,src,sig,vs]

theorem ic_fresh : ∀ d ∈ (ic w hw).demands, d.1 ∉ d.2 := by
  rintro ⟨i,S⟩ hd
  obtain ⟨l,A,h,rfl,rfl⟩ := (request_iff w hw _).mp hd
  simpa [listed] using want_fresh h

theorem ic_nonempty : (ic w hw).demands.Nonempty :=
  ⟨_,request_mem w hw (.all (.v (0:Fin n)))⟩

end Gadget

open Lean in
run_cmd do
  for n in #[``Gadget.bandwidth, ``Gadget.ic, ``Gadget.request_iff, ``Gadget.request_mem, ``Gadget.want_fresh, ``Gadget.ic_fresh, ``Gadget.ic_nonempty] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
