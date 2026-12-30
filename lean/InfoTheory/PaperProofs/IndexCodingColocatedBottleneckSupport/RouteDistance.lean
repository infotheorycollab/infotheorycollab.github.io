import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.RouteData
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Gadget Gadget.Signals
namespace Route
variable {n m : ℕ} [NeZero n] {F : Signals n m} {h : Space m} {g : Space n} {ε : ℝ}

theorem step (hr : Data F h g ε) (p : Pair n) :
    h (F.family (insert p.val.2 p.val.1.val)) - g (insert p.val.2 p.val.1.val) ≤
      h (F.family p.val.1.val) - g p.val.1.val + 5*ε := by
  have hp := Known.almostEntropic_isPolymatroid hr.cone
  have enc := hr.encode (.w p)
  simp only [inputs,obs_insert,obs_vs] at enc
  have hU := hr.decode (.upper p)
  have hL := hr.decode (.lower p)
  simp only [side,target,obs_insert,obs_single] at hU hL
  have hu : extra h (F.Z (full n)) ((F.Y (.prime p) ∪ F.Y (.w p)) ∪ F.Z p.val.1) ≤ ε := by
    simpa only [Y,Z,union_assoc,union_left_comm,union_comm] using hU
  have ht : h (F.pairView p) ≤ g (insert p.val.2 p.val.1.val) := by
    apply (subadd hp _ _).trans
    have h1 := hr.cap (.v p.val.2)
    have h2 := hr.cap (.helper p)
    simp only [cost] at h1 h2
    linarith
  have hl := (hr.pair _ _ (pair_proper p)).trans (extra_data hp (Route.visible_pair hr p))
  have hh := two_sinks hp (F.family p.val.1.val) (F.pairView p) (F.Y (.w p))
    (F.Y (.prime p)) (F.Z p.val.1) (F.Z (full n))
    (g:=g p.val.1.val) (G:=g univ) ht (hr.cap (.w p)) (hr.cap (.prime p))
    (hr.pair _ _ (pair_proper p).symm) hl enc hu hL
  refine le_trans ?_ hh
  rw [family_insert]
  have hsub : F.Y (.v p.val.2) ∪ F.family p.val.1.val ⊆
      F.family p.val.1.val ∪ F.pairView p :=
    union_subset (Subset.trans subset_union_left subset_union_right) subset_union_left
  linarith only [hp.2.1 _ _ hsub]

theorem distance (hn : 2 ≤ n) (hg : g ∅ = 0) (hr : Data F h g ε) (he : 0 ≤ ε) :
    coneDist g ≤ ((n:ℝ)-1)*(5*ε) := by
  have hu : InAlmostEntropicCone n (fun A => h (F.family A)) :=
    almost_biUnion hr.cone (fun i => F.Y (.v i))
  refine extraction_distance hn (by positivity) hu hg ?_ ?_ ?_
  · intro i
    simpa [family,cost] using hr.cap (.v i)
  · intro A ha
    have hh : g A - 2*ε ≤ h (F.family A) := first hr ⟨A,ha⟩
    linarith
  intro A ha i hi
  exact step hr ⟨(⟨A,ha⟩,i),hi⟩

end Route

open Lean in
run_cmd do
  for n in #[``Route.step, ``Route.distance] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
