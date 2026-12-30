import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Entry
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace Bell

theorem small_simplex {ε : ℝ} (hp : 0 < ε) (he : ε ≤ εmax) :
    (werner ε).simplex := by
  unfold εmax at he
  simp only [simplex,werner]
  constructor
  · linarith
  exact ⟨by linarith,by linarith,by linarith,by ring⟩

theorem log_scaling (hc : GlobalConvergence) (hd : FiniteData) :
    ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ εmax →
      0 < (werner ε).yieldRate ∧ |log (werner ε).yieldRate - α * log ε| ≤ C := by
  obtain ⟨C,hC⟩ := uniform_exit hc
  refine ⟨C + 120,?_⟩
  intro ε hp he
  have hu : (werner ε).U = ε := by simp only [U,werner]; ring
  obtain ⟨hr,hy⟩ := hd.entry ε hp he
  generalize hn : (10:ℕ) = n at hr hy
  obtain ⟨hs,hp',hu',hf⟩ := first_rounds n (werner ε) (small_simplex hp he)
    (hu.symm ▸ hp) hr
  generalize (step^[n] (werner ε)) = z at hs hp' hu' hf hy
  have hnear : z.Near := by
    refine ⟨hs,hp',hu'.trans ?_,hy⟩
    rw [hu,← hn]
    unfold εmax at he
    unfold δ
    linarith only [he]
  obtain ⟨hpos,herr⟩ := tracking (finite_to_local hd) C hC hnear
  obtain ⟨hg,hg'⟩ := hf hpos
  rw [error,hu,← hn] at hg'
  norm_num at hg'
  exact ⟨hg,by linarith only [hg',herr]⟩

/-- Uniform two-sided power law for the actual supremum over stopping rounds. -/
theorem dejmps_scaling (hc : GlobalConvergence) (hd : FiniteData) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ εmax →
      c * ε ^ α ≤ (werner ε).yieldRate ∧ (werner ε).yieldRate ≤ C * ε ^ α := by
  obtain ⟨L,hL⟩ := log_scaling hc hd
  refine ⟨exp (-L),exp L,Real.exp_pos _,Real.exp_pos _,?_⟩
  intro ε hp he
  obtain ⟨hy,hl⟩ := hL ε hp he
  rw [abs_le] at hl
  rw [Real.rpow_def_of_pos hp,← Real.exp_add,← Real.exp_add]
  constructor
  · exact (Real.exp_le_exp.mpr (show -L+log ε * α ≤ log (werner ε).yieldRate
      by linarith)).trans_eq (Real.exp_log hy)
  exact (Real.exp_log hy).symm.trans_le (Real.exp_le_exp.mpr (by linarith))

end Bell

open Lean in
run_cmd do
  for n in #[``Bell.small_simplex, ``Bell.log_scaling, ``Bell.dejmps_scaling] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
