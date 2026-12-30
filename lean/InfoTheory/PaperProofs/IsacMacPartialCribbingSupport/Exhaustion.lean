import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Experiment
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset Decode Channel Filter Topology
open scoped Classical
namespace Strategy

variable (E : ℕ → Experiment) (I : ℕ → Set Point)

def operational : Set Point := closure {x |
  0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ 0 ≤ x.2.2.1 ∧ 0 ≤ x.2.2.2 ∧
  ∃ δ ε e : ℕ → ℝ, Tendsto δ atTop (𝓝 x.2.2.1) ∧ Tendsto ε atTop (𝓝 x.2.2.2) ∧
    Tendsto e atTop (𝓝 0) ∧ ∀ i : ℕ, (E (i+1)).realizes (i+1) x.1 x.2.1 (δ i) (ε i) (e i)}

def level (n : ℕ) := closure (convexHull ℝ (I n))

theorem converse_hierarchy (inner : ∀ n : ℕ, 0 < n → (E n).independent n ⊆ I n) :
    operational E ⊆ closure (⋃ i : ℕ, level I (i+1)) := by
  apply closure_minimal _ isClosed_closure
  rintro x ⟨hr,hs,_,_,δ,ε,e,hd,hk,he,hc⟩
  have hη := slack_limit hr hs he
  refine mem_closure_of_tendsto ((trim_limit hr hη).prodMk_nhds
    ((trim_limit hs hη).prodMk_nhds (hd.prodMk_nhds hk))) ?_
  refine Eventually.of_forall fun i => Set.mem_iUnion.mpr ⟨i,?_⟩
  exact subset_closure (subset_convexHull ℝ _ (inner _ (Nat.succ_pos i)
    ((E (i+1)).reduce_code (i+1) hr hs (hc i))))

/-- The cited inner bound is used in two directions: constant auxiliaries
contain the independent pentagon, and the normalized raw region is achievable.
Convexity is the time-sharing property of the underlying channel. -/
theorem exhaustion (inner : ∀ n : ℕ, 0 < n → (E n).independent n ⊆ I n)
    (coding : ∀ n : ℕ, 0 < n → I n ⊆ operational E)
    (sharing : Convex ℝ (operational E)) :
    closure (⋃ i : ℕ, level I (i+1)) = operational E := by
  refine Set.Subset.antisymm (closure_minimal ?_ isClosed_closure)
    (converse_hierarchy E I inner)
  exact Set.iUnion_subset fun i =>
    closure_minimal (convexHull_min (coding _ (Nat.succ_pos i)) sharing) isClosed_closure
end Strategy
open Lean in
run_cmd do
  for n in #[``Strategy.operational, ``Strategy.level, ``Strategy.converse_hierarchy, ``Strategy.exhaustion] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
