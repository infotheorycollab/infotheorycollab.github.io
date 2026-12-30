import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.SingleQuery
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
open InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open InfoTheory.Problems.NetworkCodingCapacityDecidability
open CertGadget CertGadget.Enum CertIso
namespace Render

open InfoTheory.PaperProofs.StrictLinearIipUndecidability

/-- Partial comparison algorithms need halt only on admissible networks.
The two r.e. sets encode possible true and false answers. -/
def promised (zero : Bool) :=
  ∃ Y N : Output → Prop, REPred Y ∧ REPred N ∧
    ∀ g, admissible g → ∀ p q k : ℕ, (Y (g,p,q,k) ∨ N (g,p,q,k)) ∧
      (Y (g,p,q,k) → (p:ℝ)/(q+1:ℝ) - 1/(k+1:ℝ) < cost zero g) ∧
      (N (g,p,q,k) → cost zero g < (p:ℝ)/(q+1:ℝ) + 1/(k+1:ℝ))

def uniform := ∃ a : Input → Bool, Computable a ∧ decides a

set_option maxHeartbeats 600000 in
theorem from_promise (zero : Bool) (h : promised zero) : uniform := by
  obtain ⟨Y,N,hy,hn,h⟩ := h
  have hc (x : Input) : Y (query x) ∨ N (query x) :=
    (h _ (legal (design x)) ((x.2.2.1+1)*(factor x-1)) (factor x-1) (factor x-1)).1
  obtain ⟨f,hf,hs⟩ := Algorithm.race (re_preimage hy p_query.to_comp)
    (re_preimage hn p_query.to_comp) hc
  refine ⟨f,hf,?_⟩
  intro g p q k
  let D := Precision.scale (count g) (k+1)
  have hd : 1 ≤ D := Nat.succ_le_of_lt (by unfold D Precision.scale count; positivity)
  have he : (↑(D-1):ℝ)+1 = D := by rw [Nat.cast_sub hd,Nat.cast_one]; ring
  have ha := h _ (legal (g,p,q+1)) ((q+1)*(D-1)) (D-1) (D-1)
  rw [he] at ha
  have hb := Precision.transfer (cost_range zero g p (q+1) (Nat.succ_pos _))
    (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos k)
  simp only [Nat.cast_succ] at hb
  constructor
  · intro hl
    cases e : f (g,p,q,k) with
    | true => rfl
    | false => exact (not_lt_of_ge (hb.1 hl) (ha.2.2 ((hs (g,p,q,k)).2 e))).elim
  intro hu
  cases e : f (g,p,q,k) with
  | false => rfl
  | true => exact (not_lt_of_ge (hb.2 hu) (ha.2.1 ((hs (g,p,q,k)).1 e))).elim

end Render

open Lean in
run_cmd do
  for n in #[``Render.promised, ``Render.uniform, ``Render.from_promise] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
