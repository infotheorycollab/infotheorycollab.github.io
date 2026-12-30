import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.FiniteRounds
import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Balance
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace Bell
open Filter
open scoped Topology

/-- Input from Macchiavello's recurrence convergence theorem. -/
def GlobalConvergence : Prop := ∀ x : Bell, x.simplex → 1/2 < x.a →
    Tendsto (fun n : ℕ => pack (step^[n] x)) atTop (𝓝 (1,0,0,0))

theorem entropy_cont : Continuous (fun v => (unpack v).H) := by
  have a : Continuous (fun v => (unpack v).a) := continuous_fst
  have b : Continuous (fun v => (unpack v).b) := continuous_fst.comp continuous_snd
  have c : Continuous (fun v => (unpack v).c) :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have d : Continuous (fun v => (unpack v).d) :=
    continuous_snd.comp (continuous_snd.comp continuous_snd)
  exact ((((Real.continuous_mul_log.comp a).add (Real.continuous_mul_log.comp b)).add
    (Real.continuous_mul_log.comp c)).add (Real.continuous_mul_log.comp d)).neg.div_const _

theorem positive_payoff {x : Bell} (h : x.simplex) (n : ℕ)
    (he : (step^[n] x).H < 1) : 0 < x.payoff n := by
  induction n generalizing x with
  | zero =>
    rw [Function.iterate_zero_apply] at he
    rw [payoff_zero,reward]
    exact (sub_pos.mpr he).trans_le (le_max_right _ _)
  | succ n ih =>
    rw [Function.iterate_succ_apply] at he
    rw [payoff_succ]
    exact mul_pos (by linarith [lower h]) (ih (step_simplex h) he)

theorem positive_yield (hc : GlobalConvergence) (v : Box) (hv : v ∈ exitSet) :
    0 < (unpack v).yieldRate := by
  have hb : 1/2 < (unpack v).a := by
    have h := hv.2
    unfold δ U at h
    linarith
  have ht := (entropy_cont.tendsto _).comp (hc _ hv.1 hb)
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds (show (unpack (1,0,0,0)).H < 1 by
    norm_num [unpack,H]))).exists
  exact (positive_payoff hv.1 n hn).trans_le (payoff_le hv.1 n)

theorem uniform_exit (hc : GlobalConvergence) :
    ∃ C : ℝ, ∀ x : Bell, x.Near → δ ≤ x.U → 0 < x.yieldRate ∧ |x.error| ≤ C := by
  obtain ⟨v,hv,hm⟩ := lower_semicontinuous.exists_isMinOn ⟨_,mem_exit⟩ compact_exit
  have hp := positive_yield hc v hv
  refine ⟨-log (unpack v).yieldRate - α*log δ,fun x hx he => ?_⟩
  have hl : (unpack v).yieldRate ≤ x.yieldRate := (isMinOn_iff.mp hm) x.pack ⟨hx.1,he⟩
  have hg := hp.trans_le hl
  refine ⟨hg,?_⟩
  have h1 := Real.log_le_log hp hl
  have h2 := Real.log_nonpos hg.le (yield_bounds hx.1).2
  have h3 := Real.log_nonpos hx.2.1.le (show x.U ≤ 1 by
    have h := hx.2.2.1; unfold δ at h; linarith)
  have h4 := Real.log_le_log (show 0 < δ by unfold δ; norm_num) he
  rw [error,abs_le]
  constructor <;> linarith [mul_nonpos_of_nonneg_of_nonpos alpha_bounds.1.le h3,
    mul_le_mul_of_nonneg_left h4 alpha_bounds.1.le]

end Bell

open Lean in
run_cmd do
  for n in #[``Bell.entropy_cont, ``Bell.positive_payoff, ``Bell.positive_yield, ``Bell.uniform_exit] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
