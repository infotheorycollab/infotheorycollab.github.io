import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.Gadget
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.Decoding
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.Regroup
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset
namespace Gadget
variable {n : ℕ} [NeZero n]

variable {m : ℕ}
structure Signals (n m : ℕ) where
  S : Part n → Finset (Fin m)
  X : Label n → Finset (Fin m)

namespace Signals
variable (F : Signals n m)

def obs (A : Finset (Label n)) := A.biUnion F.X
def Z (A : Part n) := F.X (src A)
def Y (x : Sig n) := F.X (sig x)
def family (A : Finset (Fin n)) := A.biUnion (fun i => F.Y (.v i))
def pairView (p : Pair n) := F.Y (.v p.val.2) ∪ F.Y (.helper p)

@[simp] lemma obs_insert (x : Label n) (A : Finset (Label n)) :
    F.obs (insert x A) = F.X x ∪ F.obs A := by simp [obs]
@[simp] lemma obs_single (x : Label n) : F.obs {x} = F.X x := by simp [obs]
@[simp] lemma obs_vs (A : Finset (Fin n)) : F.obs (vs A) = F.family A := by
  ext x
  simp [family,obs,Y,vs,mem_biUnion]
@[simp] lemma family_insert (A : Finset (Fin n)) (i : Fin n) :
    F.family (insert i A) = F.Y (.v i) ∪ F.family A := by simp [family]

/-- A weighted signal realization, with possibly distinct source and
forwarded groups. The two gadget families differ in their leakage bounds. -/
structure Readable (h : Space m) (g : Space n) : Prop where
  cone : InAlmostEntropicCone m h
  cap : ∀ x, h (F.Y x) ≤ cost g x
  encode : ∀ x, extra h (F.Y x) (F.obs (inputs x)) = 0
  decode : ∀ p, extra h (F.S (target p)) (F.obs (side p)) = 0

variable {F} {h : Space m} {g : Space n}

lemma type_one (hr : F.Readable h g) (A : Part n) :
    h (F.S (full n)) ≤ h (F.family A.val) + (g univ - g A.val) := by
  have hp := Known.almostEntropic_isPolymatroid hr.cone
  have dec (p : Sink n) : h (F.S (target p)) ≤ h (F.obs (side p)) := by
    have he := hr.decode p
    exact (hp.2.1 _ _ subset_union_left).trans_eq (sub_eq_zero.mp he)
  by_cases he : A.val = univ
  · simpa [he,side,target] using dec .all
  let B : Proper n := ⟨A,he⟩
  have hh := dec (.one B)
  simp only [target,side,obs_insert,obs_vs] at hh
  have hc : h (F.Y (.e B)) ≤ g univ - g A.val := hr.cap (.e B)
  have h1 : h (F.S (full n)) ≤ h (F.Y (.e B) ∪ F.family A.val) := hh
  linarith only [h1,hc,subadd hp (F.Y (.e B)) (F.family A.val)]

lemma pair_cap (hr : F.Readable h g) (p : Pair n) :
    h (F.pairView p) ≤ g (insert p.val.2 p.val.1.val) := by
  apply (subadd (Known.almostEntropic_isPolymatroid hr.cone) _ _).trans
  have h1 := hr.cap (.v p.val.2)
  have h2 := hr.cap (.helper p)
  simp only [cost] at h1 h2
  linarith

end Signals
end Gadget

open Lean in
run_cmd do
  for n in #[``Gadget.Signals.obs_insert, ``Gadget.Signals.obs_single, ``Gadget.Signals.obs_vs, ``Gadget.Signals.family_insert, ``Gadget.Signals.type_one, ``Gadget.Signals.pair_cap] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
