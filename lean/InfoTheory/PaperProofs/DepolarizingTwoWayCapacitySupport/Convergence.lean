import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Scaling
import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Lyapunov
import Mathlib.Topology.Order.MonotoneConvergence
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace Bell
open Filter
open scoped Topology

/-- Macchiavello's convergence conclusion including the rank-two edge. -/
theorem global_convergence : GlobalConvergence := by
  intro x hs ha
  let X : ℕ → Bell := fun n => step^[n] x
  let F : ℕ → ℝ := fun n => (X n).score
  have hx (n : ℕ) : (X n).distillable := by
    induction n with
    | zero => exact ⟨hs,ha⟩
    | succ n ih =>
      simp only [X,Function.iterate_succ_apply']
      exact ih.step
  have hm : Monotone F := monotone_nat_of_le_succ (by
    intro n
    simp only [F,X,Function.iterate_succ_apply']
    exact score_mono (hx n))
  have hb : BddAbove (Set.range F) := by
    refine ⟨1,?_⟩
    rintro _ ⟨i,rfl⟩
    exact (score_bounds (hx i)).2.1.trans (score_bounds (hx i)).2.2
  have hf := tendsto_atTop_ciSup hm hb
  have h0 : 0 < F 0 := (score_bounds (hx 0)).1
  have hg : Tendsto (fun n => (F (n+2) - F n)/(F 0)^2) atTop (𝓝 0) := by
    simpa only [Function.comp_def,sub_self,zero_div] using
      ((hf.comp (tendsto_add_atTop_nat 2)).sub hf).div_const ((F 0)^2)
  have hu (n : ℕ) : 0 ≤ 1-(X n).a := by linarith [(score_bounds (hx n)).2.2]
  have hp : Tendsto (fun n => 1-(X n).a) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg hu
    intro n
    rw [le_div_iff₀ (by positivity),mul_comm]
    have h : (F 0)^2 ≤ (F n)^2 := by nlinarith [hm (Nat.zero_le n)]
    refine (mul_le_mul_of_nonneg_right h (hu n)).trans ?_
    simp only [F,X,Function.iterate_succ_apply']
    exact two_gain (hx n)
  have ht : Tendsto (fun n => (X n).a) atTop (𝓝 1) := by
    simpa only [sub_sub_cancel,sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hp
  have hb' : Tendsto (fun n => (X n).b) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hp
      (fun n => (hx n).1.2.1) ?_
    intro n
    obtain ⟨_,_,hc,hd,he⟩ := (hx n).1
    linarith
  have hc' : Tendsto (fun n => (X n).c) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hp
      (fun n => (hx n).1.2.2.1) ?_
    intro n
    obtain ⟨_,hb,_,hd,he⟩ := (hx n).1
    linarith
  have hd' : Tendsto (fun n => (X n).d) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hp
      (fun n => (hx n).1.2.2.2.1) ?_
    intro n
    obtain ⟨_,hb,hc,_,he⟩ := (hx n).1
    linarith
  exact ht.prodMk_nhds (hb'.prodMk_nhds (hc'.prodMk_nhds hd'))

theorem yield_law (h : FiniteData) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ εmax →
      c * ε ^ α ≤ (werner ε).yieldRate ∧ (werner ε).yieldRate ≤ C * ε ^ α :=
  dejmps_scaling global_convergence h

end Bell

open Lean in
run_cmd do
  for n in #[``Bell.global_convergence, ``Bell.yield_law] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
