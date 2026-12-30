import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.PerturbSplit
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

open scoped Kronecker Topology
open Filter Tie
namespace Perturb


lemma small {c : ℝ} (hc : 0 < c) (u : ℝ) :
    ∀ᶠ t : ℝ in 𝓝 0, |t*u| < c := by
  have h : Continuous (fun t : ℝ => |t*u|) := by fun_prop
  exact h.continuousAt.eventually (gt_mem_nhds (by simpa using hc))

lemma interior {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 2*(a+b)=1) (x y : ℝ) :
    ∀ᶠ t : ℝ in 𝓝 0, let X := rho (even a b) + (t:ℂ) • rho (odd x y); Separable X ∧ X.PosDef := by
  let c := min a b / 4
  have hc : 0 < c := by unfold c; positivity
  have h₁ : 2*c < a := by unfold c; linarith [min_le_left a b]
  have h₂ : 2*c < b := by unfold c; linarith [min_le_right a b]
  filter_upwards [small hc ((x+y)/2),small hc ((y-x)/2),small hc x,small hc y]
    with t hx hy hx' hy'
  refine ⟨(mixture h₁ h₂ hx hy).separable ?_,?_⟩
  · simp [trace_add,trace_smul,rho_trace,even_sum hs,odd_sum]
  rw [← rho_scale,← rho_add]
  apply rho_pd
  intro i
  fin_cases i <;> simp [even,odd] <;> linarith [abs_lt.mp hx',abs_lt.mp hy']


open Lean in
run_cmd do
  for n in #[``small, ``interior] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end Perturb
end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
