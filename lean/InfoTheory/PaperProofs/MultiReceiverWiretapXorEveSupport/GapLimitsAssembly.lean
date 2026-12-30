import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.GapLimitsChannel
import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.GapWitness
import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.GapRational
import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.GapModel
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Gap.Limits
open Filter Topology
open scoped Classical

open Continuity
attribute [local instance] channelTopology jointTopology
variable {q : ℕ}

theorem endpoint (h : Inputs) (hq : 2 ≤ q) :
    (family hq 0).C = log2 q / 2 ∧ (family hq 0).Y = log2 q / 2 ∧
    (family hq 0).S = log2 q / 2 := by
  haveI : NeZero q := ⟨by omega⟩
  have hz : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := by constructor <;> norm_num
  have hc : log2 q / 2 ≤ (family hq 0).C := by
    rw [family_C,path_eq hq 0 hz]
    linarith [uniformCEG hq hz]
  have hs : (family hq 0).S ≤ log2 q / 2 := by
    rw [family_S,path_eq hq 0 hz]
    exact zero_capacity_upper hq (h.ck _ _)
  obtain ⟨hcy,hys,_⟩ := channel_floor h (family hq 0)
  exact ⟨le_antisymm (hcy.trans (hys.trans hs)) hc,
    le_antisymm (hys.trans hs) (hc.trans hcy),le_antisymm hs (hc.trans (hcy.trans hys))⟩

theorem family_estimates (h : Inputs) (hq : 2 ≤ q) :
    Estimates (log2 q) (Channel.C ∘ family hq) (Channel.Y ∘ family hq) (Channel.S ∘ family hq) := by
  refine ⟨?_, (endpoint h hq).1, ?_, ?_, fun r _ => h.yag _, fun r _ =>
    (channel_floor h (family hq r)).2.2⟩
  · have ht : 1 < (q:ℝ) := by exact_mod_cast (show 1 < q from hq)
    exact div_pos (Real.log_pos ht) (Real.log_pos (by norm_num))
  · intro r hr
    rw [Function.comp_apply,family_C,path_eq hq r ⟨hr.1.le,hr.2.le⟩]
    exact ceg_upper hq r _ hr.1
  · intro r hr
    rw [Function.comp_apply,family_Y,path_eq hq r ⟨hr.1.le,hr.2.le⟩]
    exact uniformYAG hq r _

theorem family_limit (h : Inputs) (hq : 2 ≤ q) :
    Tendsto (fun r => (family hq r).C) (𝓝[>] 0) (𝓝 (log2 q / 4)) :=
  ceg_limit (family_estimates h hq)

theorem family_discontinuous (h : Inputs) (hq : 2 ≤ q) :
    ¬ ContinuousAt
      (CEG (reveal Prod.fst) (reveal Prod.snd)) (path hq 0) := by
  have he := family_estimates h hq
  have hh : Channel.C ∘ family hq = CEG (reveal Prod.fst) (reveal Prod.snd) ∘ path hq :=
    funext (family_C hq)
  rw [hh] at he
  exact discontinuous hq he

theorem sharp_ratios (h : Inputs) :
    sSup (ratios Channel.C Channel.Y Channel.S) = 2 ∧
    sSup (ratios Channel.C Channel.S Channel.S) = 2 :=
  both_ratios _ _ _ (fun w _ => h.yag w) (fun w _ => (channel_floor h w).2.2)
    (family (q := 2) (by decide)) (family_estimates h _)

theorem family_gap (h : Inputs) (hq : 2 ≤ q) {r : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) 1) :
    (1 - 2*r)/4 * log2 q + r/12 ≤ (family hq r).Y - (family hq r).C :=
  additive_gap (family_estimates h hq) hr

def total (q : ℕ) (r : ℝ) :=
  if hq : 2 ≤ q then family hq r else family (q := 2) (by decide) r

theorem unbounded_gap (h : Inputs) {r : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) (1/2)) :
    Tendsto (fun q => (total q r).Y - (total q r).C) atTop atTop := by
  apply gap_diverges (C := fun q => Channel.C ∘ total q)
    (Y := fun q => Channel.Y ∘ total q) (S := fun q => Channel.S ∘ total q) _ hr
  intro q hq
  rw [show total q = family hq by funext r; simp [total,hq]]
  exact family_estimates h hq

theorem family_joint_discontinuous (h : Inputs) (hq : 2 ≤ q) :
    ¬ ContinuousAt jointCEG (jointPath hq 0) :=
  joint_jump hq (family_estimates h hq)

theorem sharp_rational_ratios (h : Inputs) :
    sSup (restricted Channel.C Channel.Y Channel.S Channel.admissible) = 2 ∧
    sSup (restricted Channel.C Channel.S Channel.S Channel.admissible) = 2 := by
  apply rational_ratios _ _ _ _ (fun w _ => h.yag w) (fun w _ => (channel_floor h w).2.2)
  intro ε hp hu δ hd
  have hr : (ε : ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨by exact_mod_cast hp.le,by exact_mod_cast hu.le⟩
  have hy := uniformYAG (q := 2) (by decide) ε hr
  have he : log2 (2:ℝ) = 1 := div_self (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  norm_num [he] at hy
  obtain ⟨W,ha,hc,hl⟩ := rational_instance ε hp hu δ hd hy
  exact ⟨{ X := Letter 2, Z := Alphabet 2, D := fun _ => Fin 2, W := W },ha,hc,hl⟩

open Lean in
run_cmd do
  for n in #[``endpoint, ``family_estimates, ``family_limit, ``family_discontinuous, ``sharp_ratios, ``family_gap, ``unbounded_gap, ``family_joint_discontinuous, ``sharp_rational_ratios] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Gap.Limits
end
