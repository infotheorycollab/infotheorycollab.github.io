import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.ApproximateSinks
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.SourceLoss
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Gadget Gadget.Signals
namespace Route
variable {n m : ℕ} [NeZero n] {F : Signals n m} {h : Space m} {g : Space n} {ε : ℝ}

/-- At the original sinks we allow the single common entropy deficit
provided by the chain lemma. No independence is assumed on the stable set. -/
structure Data (F : Signals n m) (h : Space m) (g : Space n) (ε : ℝ) : Prop where
  cone : InAlmostEntropicCone m h
  cap : ∀ x, h (F.Y x) ≤ cost g x
  encode : ∀ x, extra h (F.Y x) (F.obs (inputs x)) = 0
  decode : ∀ p, extra h (F.Z (target p)) (F.obs (side p)) ≤ ε
  source : ∀ A : Part n, g A.val - ε ≤ h (F.Z A)
  pair : ∀ A B : Part n, A ≠ B → g A.val - ε ≤ extra h (F.Z A) (F.Z B)

lemma visible (hr : Data F h g ε) (A : Finset (Fin n)) :
    extra h (F.family A) (F.Z (full n)) = 0 := by
  have hp := Known.almostEntropic_isPolymatroid hr.cone
  induction A using Finset.induction_on with
  | empty => simp [family,extra]
  | @insert i A _ ih =>
    rw [family_insert]
    apply extra_zero_union hp _ ih
    simpa [inputs,Z] using hr.encode (.v i)

lemma visible_pair (hr : Data F h g ε) (p : Pair n) :
    extra h (F.family p.val.1.val ∪ F.pairView p) (F.Z (full n)) = 0 := by
  have hp := Known.almostEntropic_isPolymatroid hr.cone
  have he := hr.encode (.helper p)
  simp only [inputs,obs_vs] at he
  have hh := extra_data (X:=F.Y (.helper p)) hp (Route.visible hr (insert p.val.2 p.val.1.val))
  have h0 : extra h (F.Y (.helper p)) (F.Z (full n)) = 0 :=
    le_antisymm (hh.trans_eq he) (extra_nonneg hp _ _)
  have hv := Route.visible hr {p.val.2}
  simp only [family,singleton_biUnion] at hv
  exact extra_zero_union hp (Route.visible hr _) (extra_zero_union hp hv h0)


theorem first (hr : Data F h g ε) (A : Part n) :
    g A.val - 2*ε ≤ h (F.family A.val) := by
  have hp := Known.almostEntropic_isPolymatroid hr.cone
  have hs : g univ - ε ≤ h (F.Z (full n)) := hr.source _
  have dec (p : Sink n) : h (F.Z (target p)) ≤ h (F.obs (side p)) + ε := by
    have hu := hr.decode p
    unfold extra at hu
    linarith only [hu,hp.2.1 (F.Z (target p)) (F.Z (target p) ∪ F.obs (side p)) subset_union_left]
  by_cases he : A.val = univ
  · rw [he]
    have hh := dec .all
    simp only [target,side,obs_vs] at hh
    linarith
  let B : Proper n := ⟨A,he⟩
  have hh := dec (.one B)
  simp only [target,side,obs_insert,obs_vs] at hh
  have hc : h (F.Y (.e B)) ≤ g univ - g A.val := hr.cap (.e B)
  have hu : h (F.Z (full n)) ≤ h (F.Y (.e B) ∪ F.family A.val) + ε := hh
  linarith only [hs,hu,hc,subadd hp (F.Y (.e B)) (F.family A.val)]

end Route

open Lean in
run_cmd do
  for n in #[``Route.Data, ``Route.visible, ``Route.visible_pair, ``Route.first] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
