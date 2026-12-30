import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Stable
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory InfoTheory.Bridge
open scoped Classical
variable {α β : Type} [Fintype α] [Fintype β] {n : ℕ}
open Filter
open scoped Topology

def Bounds (f g : α × α → β) (l u v w : ℝ) (T : ProbDist (α × α)) (δ : ℝ) :=
  l < nats T.fst ∧ nats (T.map g) - nats T.fst < w ∧
    (2*nats T.fst - δ ≤ nats T → u < nats (T.map f) - nats T.fst ∧ nats (T.map g) - nats T.fst < v)

theorem threshold (P : ProbDist α) (f g : α × α → β) {l u v w : ℝ}
    (hl : l < nats P) (hu : u < nats ((P.prod P).map f) - nats P)
    (hv : nats ((P.prod P).map g) - nats P < v)
    (hw : ∀ W : ProbDist (α × α), W.fst = P → W.snd = P → nats (W.map g) - nats P < w) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ W : ProbDist (α × α), W.fst = W.snd →
      (∀ a, |W.fst.pmf a - P.pmf a| < δ) → Bounds f g l u v w W δ := by
  apply stable_couplings
  intro W h₁ h₂ U hU d hd
  have hm := hU.map Prod.fst
  simp only [(map_marginals _).1,h₁] at hm
  have hL := hm.entropy.eventually (lt_mem_nhds hl)
  have hW := ((hU.map g).entropy.sub hm.entropy).eventually (gt_mem_nhds (hw W h₁ h₂))
  by_cases he : 2*nats P ≤ nats W
  · have hI := independent_limit W P h₁ h₂ he
    rw [← hI] at hu hv
    filter_upwards [hL,hW,((hU.map f).entropy.sub hm.entropy).eventually (lt_mem_nhds hu),
      ((hU.map g).entropy.sub hm.entropy).eventually (gt_mem_nhds hv)] with k h₃ h₄ h₅ h₆
    exact ⟨h₃,h₄,fun _ => ⟨h₅,h₆⟩⟩
  have hT := (hm.entropy.const_mul 2).sub hd
  rw [sub_zero] at hT
  filter_upwards [hL,hW,(hT.sub hU.entropy).eventually (lt_mem_nhds (sub_pos.mpr (lt_of_not_ge he)))]
    with k h₃ h₄ h₅
  exact ⟨h₃,h₄,fun h => False.elim (not_le.mpr (sub_pos.mp h₅) h)⟩

open Lean in
run_cmd do
  for n in #[``Bounds, ``threshold] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
