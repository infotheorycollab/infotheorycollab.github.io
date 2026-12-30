import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.Losses
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset
namespace Gadget
variable {n : ℕ} [NeZero n]

namespace Signals
variable {m : ℕ} {F : Signals n m} {h : Space m} {g : Space n}

lemma pair_proper (p : Pair n) : p.val.1 ≠ full n := by
  intro e
  exact p.property (by rw [e];exact mem_univ _)

lemma visible (hr : F.Readable h g) (A : Finset (Fin n)) :
    extra h (F.family A) (F.Z (full n)) = 0 := by
  have hp := Known.almostEntropic_isPolymatroid hr.cone
  induction A using Finset.induction_on with
  | empty => simp [family,extra]
  | @insert i A _ ih =>
    rw [family_insert]
    apply extra_zero_union hp _ ih
    simpa [inputs,Z] using hr.encode (.v i)

lemma visible_pair (hr : F.Readable h g) (p : Pair n) :
    extra h (F.family p.val.1.val ∪ F.pairView p) (F.Z (full n)) = 0 := by
  have hp := Known.almostEntropic_isPolymatroid hr.cone
  have he := hr.encode (.helper p)
  simp only [inputs,obs_vs] at he
  have hh := extra_data (X:=F.Y (.helper p)) hp (visible hr (insert p.val.2 p.val.1.val))
  have h0 : extra h (F.Y (.helper p)) (F.Z (full n)) = 0 :=
    le_antisymm (hh.trans_eq he) (extra_nonneg hp _ _)
  have hv := visible hr {p.val.2}
  simp only [family,singleton_biUnion] at hv
  exact extra_zero_union hp (visible hr _) (extra_zero_union hp hv h0)

/-- If source pairs retain their entropy even after conditioning, an
imperfect forwarded copy costs at most its excess entropy. -/
lemma forwarded_loss (hp : IsPolymatroid m h) {P Q Y : Finset (Fin m)}
    {u d e : ℝ} (hq : u-d ≤ extra h Q P) (hy : extra h Y P ≤ e) :
    u-(d+e) ≤ extra h Q Y := by
  have h1 := extra_union_bound hp Q Y P
  have h2 := conditioning hp (show Y ⊆ Y ∪ P from subset_union_left) Q
  linarith only [h1,h2,hq,hy]

theorem paired_losses (hr : F.Readable h g) {d e : ℝ}
    (hs : ∀ A B : Part n, A ≠ B → g A.val - d ≤ extra h (F.S A) (F.S B))
    (hz : ∀ A, extra h (F.Z A) (F.S A) ≤ e) : F.Losses h g (d+e) (d+e) e := by
  have hp := Known.almostEntropic_isPolymatroid hr.cone
  refine ⟨fun p => ?_,fun p => ?_,fun _ => hz _⟩
  · exact forwarded_loss hp (hs (full n) _ (pair_proper p).symm) (hz _)
  · exact (forwarded_loss hp (hs _ _ (pair_proper p)) (hz (full n))).trans
      (extra_data hp (visible_pair hr p))

theorem paired_distance (hn : 2 ≤ n) (hg : g ∅ = 0) (hr : F.Readable h g)
    {d e : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e)
    (hs : ∀ A B : Part n, A ≠ B → g A.val - d ≤ extra h (F.S A) (F.S B))
    (hz : ∀ A, extra h (F.Z A) (F.S A) ≤ e) :
    coneDist g ≤ ((n:ℝ)-1)*(2*d+3*e) := by
  let i : Fin n := 0
  let A : Part n := ⟨{i},singleton_nonempty _⟩
  have ha : full n ≠ A := by
    intro h'
    have heq : (univ : Finset (Fin n)) = {i} := congrArg Subtype.val h'
    have heq' := congrArg Finset.card heq
    simp at heq'
    omega
  have hb : g univ - d ≤ h (F.S (full n)) :=
    (hs _ _ ha).trans (extra_le (Known.almostEntropic_isPolymatroid hr.cone) _ _)
  rw [show 2*d+3*e = d+e+(d+e)+e by ring]
  exact distance_bound hn hg hr (paired_losses hr hs hz) (by positivity) (by linarith)

end Signals
end Gadget

open Lean in
run_cmd do
  for n in #[``Gadget.Signals.pair_proper, ``Gadget.Signals.visible, ``Gadget.Signals.visible_pair, ``Gadget.Signals.forwarded_loss, ``Gadget.Signals.paired_losses, ``Gadget.Signals.paired_distance] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
