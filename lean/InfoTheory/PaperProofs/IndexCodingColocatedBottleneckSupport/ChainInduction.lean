import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.ChainLogic
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
namespace Chain
variable {n : ℕ} {h : Finset (Fin n) → ℝ} {A B C D : Finset (Fin n)}

variable {S P T : Block n} {us : List (Block n)} {b : ℝ}

theorem stages_cover (hp : IsPolymatroid n h) (hc : Stages h S P us T b) :
    ∀ U ∈ P::us, Cover h S T U b := by
  induction hc with
  | @last P dec =>
    intro U hu
    simp only [List.mem_singleton] at hu
    subst U
    exact ⟨∅,hp.1.le,by simpa using dec⟩
  | @next P U W R T us b w hw hr enc dec rest ih =>
    have head := ih _ List.mem_cons_self
    intro V hv
    rcases List.mem_cons.mp hv with rfl|hv
    · exact lift_cover hp hr (by_inclusion subset_union_right)
        (join hp enc (by_inclusion subset_union_right)) head
    rcases List.mem_cons.mp hv with rfl|hv
    · rw [union_comm] at dec
      exact lift_cover hp hw dec (join hp (by_inclusion subset_union_right) dec) head
    exact lift_cover hp hr (by_inclusion subset_union_right) (by_inclusion subset_union_left)
      (ih V (List.mem_cons_of_mem _ hv))

/-- All other independent sources can be given unchanged to the receiver.
They need only satisfy alphabet caps, even on a conditioned success set. -/
theorem chain_bound (hp : IsPolymatroid n h) (hc : Stages h S P us T b)
    (X E : Block n) (a e ε : ℝ) (hx : h X ≤ a) (he : h E ≤ e)
    (ht : a + b + e - ε ≤ h (X ∪ (T ∪ E)))
    (ho : ∀ U ∈ P::us, Recovers h X (U ∪ S)) :
    ∀ U ∈ P::us, h (U ∪ S) - h U ≤ ε := by
  intro U hu
  obtain ⟨W,hw,ha⟩ := stages_cover hp hc U hu
  have hk : Recovers h (U ∪ (W ∪ E)) (S ∪ (T ∪ E)) := by
    rw [← union_assoc,← union_assoc]
    exact join hp (enlarge hp ha subset_union_left) (by_inclusion subset_union_right)
  linarith only [replace hp X U S (T ∪ E) (W ∪ E) (ho U hu) hk,
    subadd hp W E,hx,he,ht,hw]

end Chain

open Lean in
run_cmd do
  for n in #[``Chain.stages_cover, ``Chain.chain_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
