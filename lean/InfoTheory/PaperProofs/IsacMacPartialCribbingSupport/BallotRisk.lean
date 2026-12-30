import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Rivals
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset Decode
open scoped Classical
namespace Packing
variable {A I J K : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype K]

theorem ballot_risk (P : ProbDist A) (fallback w : Candidates I J K)
    (p q s t : Candidates I J K → A → Prop) (u v y z : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hp : ∀ j, j ≠ w.2.1 → riskOf P (fun a => ¬p (w.1,j,w.2.2) a) ≤ u)
    (hq : ∀ k, k ≠ w.2.2 → riskOf P (fun a => ¬q (w.1,w.2.1,k) a) ≤ v)
    (hs : ∀ j k, j ≠ w.2.1 → k ≠ w.2.2 → riskOf P (fun a => ¬s (w.1,j,k) a) ≤ y)
    (ht : ∀ b : Candidates I J K, b.1 ≠ w.1 → riskOf P (fun a => ¬t b a) ≤ z) :
    riskOf P (fun a => ballot fallback p q s t a = w) ≤
      (riskOf P (p w) + toll (Fintype.card J) u) +
      ((riskOf P (q w) + toll (Fintype.card K) v) +
      ((riskOf P (s w) + toll (Fintype.card (J × K)) y) +
      (riskOf P (t w) + toll (Fintype.card (Candidates I J K)) z))) := by
  refine le_trans (risk_mono P (g:=rivals w p q s t)
    (fun a _ => ballot_ok fallback w p q s t a)) ?_
  unfold rivals
  refine (risk_and P _ _).trans (add_le_add (win_bound P _ _ _ w.2.1 (by simp) u hu hp) ?_)
  refine (risk_and P _ _).trans (add_le_add (win_bound P _ _ _ w.2.2 (by simp) v hv hq) ?_)
  refine (risk_and P _ _).trans (add_le_add (win_bound P _ _ _ w.2 (by simp) y hy ?_)
    (win_bound P _ _ _ w (by simp) z hz ht))
  exact fun b h => hs _ _ h.1 h.2
end Packing
open Lean in
run_cmd do
  for n in #[``Packing.ballot_risk] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
