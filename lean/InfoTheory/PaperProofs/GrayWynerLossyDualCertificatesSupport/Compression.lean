import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Descent
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

namespace Support
variable {J : Type} [Fintype J] {n : ℕ}

/-- Eliminate atoms while preserving the moments and never raising the cost.
Apply with the source probabilities alone for the lower envelope, or include
six further moments and use zero cost for the common auxiliary. -/
theorem compress (v : Fin n → J → ℝ) (cost w : Fin n → ℝ)
    (mass : (J → ℝ) →ₗ[ℝ] ℝ) (h : ∀ i, mass (v i) = 1)
    (hw : w ∈ stdSimplex ℝ (Fin n)) :
    ∃ m ≤ Fintype.card J, ∃ (k : Fin m → ℝ) (e : Fin m → Fin n),
      k ∈ stdSimplex ℝ (Fin m) ∧
      (∑ i, k i • v (e i)) = (∑ i, w i • v i) ∧
      (∑ i, k i * cost (e i)) ≤ (∑ i, w i * cost i) := by
  induction n with
  | zero => exact ⟨0,Nat.zero_le _,w,id,hw,rfl,le_rfl⟩
  | succ n ih =>
    rcases le_or_gt (n+1) (Fintype.card J) with hn|hn
    · exact ⟨n+1,hn,w,id,hw,rfl,le_rfl⟩
    obtain ⟨k,hk,he,hc,a,ha⟩ := descend v cost w mass h hn hw
    have hs : k ∘ a.succAbove ∈ stdSimplex ℝ (Fin n) := by
      refine ⟨fun i => hk.1 _,?_⟩
      have ht := hk.2
      rw [Fin.sum_univ_succAbove _ a,ha,zero_add] at ht
      exact ht
    rw [Fin.sum_univ_succAbove _ a,ha,zero_smul,zero_add] at he
    rw [Fin.sum_univ_succAbove _ a,ha,zero_mul,zero_add] at hc
    obtain ⟨m,hm,l,e,hl,hv,hc'⟩ := ih (v ∘ a.succAbove) (cost ∘ a.succAbove)
      (k ∘ a.succAbove) (fun i => h _) hs
    exact ⟨m,hm,l,a.succAbove ∘ e,hl,hv.trans he,hc'.trans hc⟩

end Support

open Lean in
run_cmd do
  for n in #[``Support.compress] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end
