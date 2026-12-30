import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Tolerance
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Filter Topology Set Thinning
open scoped Classical
namespace Strategy

theorem nonempty_within (E : Experiment) (n : ℕ) (x : Point)
    (k : E.K) (l : E.L) : {δ | within E n x δ}.Nonempty := by
  let C : MatrixCode E (Mail x.1 n) (Mail x.2.1 n) :=
    ⟨fun _ => k,fun _ => l,fun _ => Classical.arbitrary _,
      fun _ => Classical.arbitrary _,fun _ => Classical.arbitrary _⟩
  let δ := max (max 0 (matrix C.err))
    (max (matrix C.left - x.2.2.1) (matrix C.right - x.2.2.2))
  have hl : matrix C.left - x.2.2.1 ≤ δ := (le_max_left _ _).trans (le_max_right _ _)
  have hr : matrix C.right - x.2.2.2 ≤ δ := (le_max_right _ _).trans (le_max_right _ _)
  exact ⟨δ,(le_max_left _ _).trans (le_max_left _ _),_,
    (le_max_right _ _).trans (le_max_left _ _),
    MatrixCode.exact_code C (by linarith only [hl]) (by linarith only [hr])⟩

def attainable (E : ℕ → Experiment) (x : Point) :=
  0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ 0 ≤ x.2.2.1 ∧ 0 ≤ x.2.2.2 ∧
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, within (E n) n x δ

theorem attainable_mem {E : ℕ → Experiment} {x : Point} (hx : attainable E x)
    (hne : ∀ n, 0 < n → Nonempty (E n).K ∧ Nonempty (E n).L) : x ∈ operational E := by
  obtain ⟨hr,hs,hd,he,h⟩ := hx
  have h₀ (i : ℕ) := nonempty_within (E (i+1)) (i+1) x
    (Classical.choice (hne _ (Nat.succ_pos i)).1) (Classical.choice (hne _ (Nat.succ_pos i)).2)
  obtain ⟨d,ht,hu⟩ := diagonal _ h₀ (fun _ _ h => h.1)
    (fun δ hδ => (tendsto_add_atTop_nat 1).eventually (h δ hδ))
  choose e hle hc using fun i => (hu i).2
  exact subset_closure ⟨hr,hs,hd,he,(fun i => x.2.2.1+d i),(fun i => x.2.2.2+d i),e,by simpa using tendsto_const_nhds (x:=x.2.2.1) |>.add ht,
    by simpa using tendsto_const_nhds (x:=x.2.2.2) |>.add ht,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun i => (hc i).1) hle,hc⟩
end Strategy
open Lean in
run_cmd do
  for n in #[``Strategy.nonempty_within, ``Strategy.attainable, ``Strategy.attainable_mem] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
