import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Witness
import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Envelope
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace Boundary
open PPT

theorem value_pos {p : ℝ} (hp : 0 < p) (hu : p < 1) (m s : ℕ) :
    0 < value m s p := by
  have h1 : 0 < 1-p := by linarith
  have h2 : 0 < 3-2*p := by linarith
  unfold value
  positivity

theorem value_log {p : ℝ} (hp : 0 < p) (hu : p < 1)
    {m s n : ℕ} (he : n = 3*m+s) (hn : 0 < n) :
    log (value m s p) = n * curve p (m/n) := by
  have h1 : 0 < 1-p := by linarith
  have h2 : 0 < 3-2*p := by linarith
  have h3 : 0 < (n:ℝ) := by exact_mod_cast hn
  have h4 : (n:ℝ) = 3*(m:ℝ)+s := by exact_mod_cast he
  unfold value curve
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_pow]
  push_cast
  field_simp
  rw [h4]
  ring

theorem stationary_point {p t : ℝ} (hp : 0 < p) (hu : p < 1/2) (ht : θ p ≤ t)
    (ht' : t < 2/9) :
    ∃ q, p ≤ q ∧ q < 1/2 ∧ θ q = t := by
  have h : ContinuousOn θ (Set.Icc p (1/2)) := by
    unfold θ
    exact (show Continuous (fun x : ℝ => x*(3-2*x)) by fun_prop).continuousOn.div
      (show Continuous (fun x : ℝ => 3*(2-x)) by fun_prop).continuousOn (by
        intro x hx
        have hx' := hx.2
        linarith)
  have hu' : θ (1/2) = 2/9 := by norm_num [θ]
  obtain ⟨q,hq,hqt⟩ := intermediate_value_Icc hu.le h
    (show t ∈ Set.Icc (θ p) (θ (1/2)) from ⟨ht,ht'.le.trans_eq hu'.symm⟩)
  exact ⟨q,hq.1,lt_of_le_of_ne hq.2 (by rintro rfl; linarith),hqt⟩

theorem value_max {q : ℝ} (hq : 0 < q) (hu : q < 1/2)
    {m s n : ℕ} (he : n = 3*m+s) (hm : 0 < m) (hs : 0 < s)
    (ht : θ q = m/n) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    value m s x ≤ value m s q := by
  have hv := value_pos hq (by linarith) m s
  rcases hx.1.eq_or_lt with h0|h0
  · rw [← h0,show value m s 0 = 0 by simp [value,zero_pow hm.ne',zero_pow
      (show 2*m ≠ 0 by omega)]]
    exact hv.le
  rcases hx.2.eq_or_lt with h1|h1
  · rw [h1,show value m s 1 = 0 by simp [value,zero_pow hs.ne']]
    exact hv.le
  by_cases h : x = q
  · rw [h]
  have hn : 0 < n := by omega
  rw [← Real.log_le_log_iff (value_pos h0 h1 m s) hv,value_log h0 h1 he hn,
    value_log hq (by linarith) he hn,← ht]
  exact mul_le_mul_of_nonneg_left (peak hq hu h0 h1 h).le (by positivity)

end Boundary

open Lean in
run_cmd do
  for n in #[``Boundary.value_pos, ``Boundary.value_log, ``Boundary.stationary_point, ``Boundary.value_max] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
