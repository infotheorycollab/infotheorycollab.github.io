import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.Fair

noncomputable section
namespace InfoTheory.PaperProofs.MutualFInformationSubadditivity
open Real Set Filter Topology
open scoped Classical BigOperators



variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable {p : Law X} {q : Law Y} {r : Law Z} {A B v : X → ℝ} {f : ℝ → ℝ}

variable {U : Y → X → ℝ} {W : Chan X Y} {t : ℝ}

def G (f : ℝ → ℝ) (p : Law X) (q : Law Y) (U : Y → X → ℝ) (v : X → ℝ) (t : ℝ) :=
  (H f p q U v t + H f p q U v (-t))/2 - H f p q U v 0 -
    (row f p (fun _ => 1) v t + row f p (fun _ => 1) v (-t))/2

theorem G_exact (hw : Represents p W q U) (hu : Columns p q U) (f : ℝ → ℝ)
    (hv : p.E v = 0) (ht : Good v t) :
    G f p q U v t =
      I f p (W.prod (osc_cols hv ht).channel) - I f p W - I f p (osc_cols hv ht).channel := by
  rw [G,H_info hw hu f hv ht,H_zero hw hu,osc_info f hv ht]

theorem G_limit (hg : Generator f) (hu : Columns p q U) (hv : p.E v = 0) :
    Tendsto (fun t => G f p q U v t/t) (𝓝[>] 0)
      (𝓝 ((Hjump f p q U v - p.E (fun x => |v x|)*jump f 1)/2)) := by
  have hone : Column p (fun _ => 1) := ⟨fun _ => one_pos,p.const 1⟩
  have h := row_limit hg hone v
  have he : rowJump f p (fun _ => 1) v = p.E (fun x => |v x|)*jump f 1 := by
    simp [rowJump,cross,hv,p.mul']
  rw [he] at h
  have hz : row f p (fun _ => 1) v 0 = 0 := by simp [row,perspective,hg.2]
  apply ((H_limit hg hu v).sub h |>.div_const 2).congr
  intro t
  simp only [G,excess,hz]
  ring

theorem Binary.limit_nonpos (h : Binary f) (hx : Fintype.card X ≤ 4) (hg : Generator f)
    {r : Law Bool} {L : Bool → X → ℝ} (hl : Columns p r L) (hr : ∀ y, 0 < r.w y)
    (hv : p.E v = 0) :
    (Hjump f p r L v - p.E (fun x => |v x|)*jump f 1)/2 ≤ 0 := by
  apply le_of_tendsto (G_limit hg hl hv)
  filter_upwards [self_mem_nhdsWithin,good_eventually v] with t ht he
  rw [G_exact hl.rep hl f hv he]
  exact div_nonpos_of_nonpos_of_nonneg
    (h.real hx p _ _ (hl.strict hr) ((osc_cols hv he).strict fair_pos)) (le_of_lt ht)

open Lean in
run_cmd do
  for n in #[``G, ``G_exact, ``G_limit, ``Binary.limit_nonpos] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MutualFInformationSubadditivity
end
