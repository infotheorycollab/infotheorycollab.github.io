import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.StrategyPadding
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.SplitCount
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Filter Topology Thinning
namespace Strategy

/-- Run two independent codes in disjoint segments, reset the
feedback history and concatenate both reconstruction rules. The
decoder errs only if a segment decoder errs. -/
def concatenates (E : ℕ → Experiment) (B : ℝ) :=
  ∀ (m n : ℕ), 0 < m → 0 < n →
    ∀ (r s d e p u v g h q : ℝ),
    (E m).realizes m r s d e p → (E n).realizes n u v g h q →
    ∃ C : MatrixCode (E (m+n)) (Fin (count r m * count u n)) (Fin (count s m * count v n)),
      (∀ i a b, C.costs i a b ∈ Set.Icc 0 B) ∧
      matrix C.err ≤ p+q ∧
      matrix C.left ≤ (m*d+n*g)/(m+n:ℕ) ∧ matrix C.right ≤ (m*e+n*h)/(m+n:ℕ)

def base (E : ℕ → Experiment) : Set Point := {x |
  0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ 0 ≤ x.2.2.1 ∧ 0 ≤ x.2.2.2 ∧
  ∃ δ ε e : ℕ → ℝ, Tendsto δ atTop (𝓝 x.2.2.1) ∧ Tendsto ε atTop (𝓝 x.2.2.2) ∧
    Tendsto e atTop (𝓝 0) ∧ ∀ i : ℕ, (E (i+1)).realizes (i+1) x.1 x.2.1 (δ i) (ε i) (e i)}

theorem base_attainable {E : ℕ → Experiment} {x : Point} (hx : x ∈ base E) :
    attainable E x := by
  obtain ⟨hr,hs,ha,hb,d,f,e,hd,hf,he,h⟩ := hx
  refine ⟨hr,hs,ha,hb,fun δ hδ => ?_⟩
  have hu : ∀ᶠ i in atTop, within (E (i+1)) (i+1) x δ := by
    filter_upwards [hd.eventually (gt_mem_nhds (lt_add_of_pos_right _ hδ)),
      hf.eventually (gt_mem_nhds (lt_add_of_pos_right _ hδ)),
      he.eventually (gt_mem_nhds hδ)] with i hi hj hk
    exact ⟨hδ.le,e i,hk.le,MatrixCode.loosen (h i) hi.le hj.le⟩
  obtain ⟨k,hk⟩ := eventually_atTop.1 hu
  filter_upwards [eventually_ge_atTop (k+1)] with n hn
  cases n with
  | zero => omega
  | succ i => exact hk i (by omega)
end Strategy
open Lean in
run_cmd do
  for n in #[``Strategy.concatenates, ``Strategy.base, ``Strategy.base_attainable] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
