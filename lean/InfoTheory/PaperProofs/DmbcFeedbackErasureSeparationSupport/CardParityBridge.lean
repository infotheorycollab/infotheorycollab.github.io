import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.CardParityRegion
import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.Model

/-! The parity noise law plugged into the baseline formulas. -/
namespace InfoTheory.PaperProofs.Dmbc.Parity
noncomputable section
open Bridge Solutions.WiretapWithFeedbackCapacitySupport
open scoped Classical
variable {Z : Type} [Fintype Z] {n : ℕ} (p : ProbDist Z)

theorem total_one (hn : 0 < n) : T (base (law n p) (coords (n+1))) = 1 := by
  rw [parity_base p hn]
  simp [T]

/-- The same baseline expression under the concrete decidable equality on Fin. -/
def bitBaseline (μ : ProbDist (Z × Bits n)) (i : Fin n) :=
  log2 (Fintype.card (ZMod 2)) -
    (shannonEntropy (μ.map (fun z ↦ (z.1,z.2 i))) - shannonEntropy μ.fst)

theorem baseline_of_bits (μ : ProbDist (Z × Bits n)) {h : ℝ}
    (hb : base μ (coords n) = (h,fun _ => 1)) :
    bitBaseline μ = 0 := by
  funext i
  have he := base_eq μ Prod.fst Prod.snd (coords n)
  rw [map_identity, hb] at he
  have hi := congrFun (congrArg Prod.snd he) i
  change (1:ℝ) = Hc μ (fun t => t.2 i) Prod.fst at hi
  rw [Hc_eq, H_swap, H, H, Known.Operational.map_fst_eq_fst] at hi
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  unfold bitBaseline
  rw [← hi]
  simp [ZMod.card,log2,h2]

theorem baseline_zero (hn : 0 < n) :
    bitBaseline (law n p) = 0 :=
  baseline_of_bits _ (parity_base p hn)

theorem marginal_region (j : Fin (n+1)) {c : ℝ} (hc : 0 ≤ c) :
    let μ := (law n p).map (fun t => (t.1,t.2 ∘ j.succAbove))
    region (bitBaseline μ) c (tuples μ (coords n)) = poly 0 c := by
  dsimp only
  rw [omit_uniform p j,baseline_of_bits _ (bits_base p)]
  exact marginal_no_gain p hc

open Lean in
run_cmd do
  for decl in [``total_one, ``baseline_zero, ``marginal_region] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end
end InfoTheory.PaperProofs.Dmbc.Parity
