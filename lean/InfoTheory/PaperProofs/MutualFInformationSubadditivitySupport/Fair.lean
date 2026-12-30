import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.Jump

noncomputable section
namespace InfoTheory.PaperProofs.MutualFInformationSubadditivity
open Real Set Filter Topology
open scoped Classical BigOperators



variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable {p : Law X} {q : Law Y} {r : Law Z} {A B v : X → ℝ} {f : ℝ → ℝ}

variable {U : Y → X → ℝ} {W : Chan X Y} {t : ℝ}

def fair := two (one_pos : (0:ℝ)<1) one_pos

def osc (v : X → ℝ) (t : ℝ) := pair (path v t) (path v (-t))

def Good (v : X → ℝ) (t : ℝ) := (∀ x,0 < path v t x) ∧ ∀ x,0 < path v (-t) x

theorem fair_pos : ∀ b,0 < fair.w b := two_pos _ _

theorem fair_E (g : Bool → ℝ) : fair.E g = (g true + g false)/2 := by
  rw [fair,two_E]
  norm_num

theorem good_eventually (v : X → ℝ) : ∀ᶠ t in 𝓝[>] (0:ℝ), Good v t := by
  have hn : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (show ContinuousAt (fun t : ℝ => -t) 0 by fun_prop).tendsto
  exact ((path_pos v).and (hn.eventually (path_pos v))).filter_mono nhdsWithin_le_nhds

theorem osc_cols (hv : p.E v = 0) (ht : Good v t) : Columns p fair (osc v t) := by
  apply two_cols _ _ ⟨ht.1,path_mean hv t⟩ ⟨ht.2,path_mean hv (-t)⟩
  intro x
  unfold path
  ring

theorem H_zero (hw : Represents p W q U) (hu : Columns p q U) (f : ℝ → ℝ) (v : X → ℝ) :
    H f p q U v 0 = I f p W := by
  rw [hw.info hu]
  simp [H,row,perspective]

theorem H_info (hw : Represents p W q U) (hu : Columns p q U) (f : ℝ → ℝ)
    (hv : p.E v = 0) (ht : Good v t) :
    I f p (W.prod (osc_cols hv ht).channel) = (H f p q U v t + H f p q U v (-t))/2 := by
  rw [hw.joint_I (osc_cols hv ht).rep,H,H,← q.add,← q.div]
  apply q.congr
  intro y _
  rw [fair_E]
  exact congrArg (fun a : ℝ => a/2)
    (congrArg₂ (· + ·) (J_eq_row f (hu.col y).2 v t) (J_eq_row f (hu.col y).2 v (-t)))

theorem osc_info (f : ℝ → ℝ) (hv : p.E v = 0) (ht : Good v t) :
    I f p (osc_cols hv ht).channel =
      (row f p (fun _ => 1) v t + row f p (fun _ => 1) v (-t))/2 := by
  rw [(osc_cols hv ht).rep.info (osc_cols hv ht),fair_E]
  simp [row,perspective,cross,hv,osc,pair,path]

open Lean in
run_cmd do
  for n in #[``fair, ``osc, ``Good, ``fair_pos, ``fair_E, ``good_eventually, ``osc_cols, ``H_zero, ``H_info, ``osc_info] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MutualFInformationSubadditivity
end
