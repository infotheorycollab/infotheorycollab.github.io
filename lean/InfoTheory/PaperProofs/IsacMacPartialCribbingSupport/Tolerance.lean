import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.RealizeSubset
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Exhaustion
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Filter Topology Set
namespace Strategy

def within (E : Experiment) (n : ℕ) (x : Point) (δ : ℝ) :=
  0 ≤ δ ∧ ∃ e ≤ δ, E.realizes n x.1 x.2.1 (x.2.2.1+δ) (x.2.2.2+δ) e

theorem within_mono {E : Experiment} {n : ℕ} {x : Point} {a b : ℝ}
    (ha : within E n x a) (hab : a ≤ b) : within E n x b := by
  obtain ⟨h,e,he,hc⟩ := ha
  exact ⟨h.trans hab,e,he.trans hab,MatrixCode.loosen hc
    (add_le_add le_rfl hab) (add_le_add le_rfl hab)⟩

theorem diagonal (S : ℕ → Set ℝ) (hs : ∀ i, (S i).Nonempty)
    (hp : ∀ i, ∀ x ∈ S i, 0 ≤ x)
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop, δ ∈ S i) :
    ∃ d : ℕ → ℝ, Tendsto d atTop (𝓝 0) ∧ ∀ i, d i ∈ S i := by
  have hb (i) : BddBelow (S i) := ⟨0,fun _ hx => hp i _ hx⟩
  have hinf : Tendsto (fun i => sInf (S i)) atTop (𝓝 0) := by
    apply tendsto_order.mpr
    constructor
    · intro a ha
      exact Eventually.of_forall fun i => ha.trans_le (le_csInf (hs i) (hp i))
    · intro b hpos
      filter_upwards [h (b/2) (by positivity)] with i hi
      exact (csInf_le (hb i) hi).trans_lt (by linarith)
  have hx (i : ℕ) : ∃ t ∈ S i, t < sInf (S i) + 1/((i:ℝ)+1) :=
    exists_lt_of_csInf_lt (hs i) (lt_add_of_pos_right _ (by positivity))
  choose d hd hu using hx
  have ht : Tendsto (fun i : ℕ => 1/((i:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun i => le_add_of_nonneg_right
      (by norm_num : (0:ℝ) ≤ 1)) tendsto_natCast_atTop_atTop)
  refine ⟨d,?_,hd⟩
  have hlim : Tendsto (fun i : ℕ => sInf (S i) + 1/((i:ℝ)+1)) atTop (𝓝 0) := by
    simpa using hinf.add ht
  have hh := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    hlim (fun i => hp i _ (hd i)) (fun i => (hu i).le)
  simpa using hh
end Strategy
open Lean in
run_cmd do
  for n in #[``Strategy.within, ``Strategy.within_mono, ``Strategy.diagonal] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
