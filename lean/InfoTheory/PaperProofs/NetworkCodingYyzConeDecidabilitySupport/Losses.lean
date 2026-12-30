import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.Readable
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.Accumulation
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset
namespace Gadget
variable {n : ℕ} [NeZero n]

namespace Signals
variable {m : ℕ} {F : Signals n m} {h : Space m} {g : Space n}

structure Losses (F : Signals n m) (h : Space m) (g : Space n) (a b c : ℝ) : Prop where
  upper : ∀ p : Pair n, g univ - a ≤ extra h (F.S (full n)) (F.Z p.val.1)
  lower : ∀ p : Pair n, g p.val.1.val - b ≤
    extra h (F.S p.val.1) (F.family p.val.1.val ∪ F.pairView p)
  forwarded : ∀ p : Pair n, extra h (F.Z p.val.1) (F.S p.val.1) ≤ c

variable {a b c : ℝ}

theorem step_bound (hr : F.Readable h g) (hl : F.Losses h g a b c) (p : Pair n) :
    h (F.family (insert p.val.2 p.val.1.val)) - g (insert p.val.2 p.val.1.val) ≤
      h (F.family p.val.1.val) - g p.val.1.val + a + b + c := by
  have hp := Known.almostEntropic_isPolymatroid hr.cone
  have enc := hr.encode (.w p)
  simp only [inputs,obs_insert,obs_vs] at enc
  have hU := hr.decode (.upper p)
  have hL := hr.decode (.lower p)
  simp only [side,target,obs_insert,obs_single] at hU hL
  have hu : extra h (F.S (full n)) ((F.Y (.prime p) ∪ F.Y (.w p)) ∪ F.Z p.val.1) = 0 := by
    simpa only [Y,Z,union_assoc,union_left_comm,union_comm] using hU
  have hh := two_sink_step hp (F.family p.val.1.val) (F.pairView p) (F.Y (.w p))
    (F.Y (.prime p)) (F.Z p.val.1) (F.S p.val.1) (F.S (full n))
    (g:=g p.val.1.val) (G:=g univ) (pair_cap hr p) (hr.cap (.w p)) (hr.cap (.prime p))
    (hl.upper p) (hl.lower p) (hl.forwarded p) enc hu hL
  refine le_trans ?_ hh
  rw [family_insert]
  have hsub : F.Y (.v p.val.2) ∪ F.family p.val.1.val ⊆
      F.family p.val.1.val ∪ F.pairView p :=
    union_subset (Subset.trans subset_union_left subset_union_right) subset_union_left
  linarith only [hp.2.1 _ _ hsub]

theorem distance_bound (hn : 2 ≤ n) (hg : g ∅ = 0) (hr : F.Readable h g)
    (hl : F.Losses h g a b c) (h0 : 0 ≤ a+b+c)
    (hQ : g univ - (a+b+c) ≤ h (F.S (full n))) :
    coneDist g ≤ ((n:ℝ)-1)*(a+b+c) := by
  have hu : InAlmostEntropicCone n (fun A => h (F.family A)) :=
    almost_biUnion hr.cone (fun i => F.Y (.v i))
  refine extraction_distance hn h0 hu hg ?_ ?_ ?_
  · intro i
    simpa [family,cost] using hr.cap (.v i)
  · intro A ha
    have he : h (F.S (full n)) ≤ h (F.family A) + (g univ - g A) := type_one hr ⟨A,ha⟩
    linarith
  · intro A ha i hi
    have hstep : h (F.family (insert i A)) - g (insert i A) ≤
        h (F.family A) - g A + a + b + c := step_bound hr hl ⟨(⟨A,ha⟩,i),hi⟩
    linarith

end Signals
end Gadget

open Lean in
run_cmd do
  for n in #[``Gadget.Signals.step_bound, ``Gadget.Signals.distance_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
