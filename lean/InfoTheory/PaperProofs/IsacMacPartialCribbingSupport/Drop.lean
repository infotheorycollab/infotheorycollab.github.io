import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Power
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Step
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
namespace Process
variable {L : Type} [Fintype L] {t : ℕ} (P : Process L t)

theorem summed (n : ℕ) (hn : n ≤ t) :
    P.E (P.value n) + coeff * ∑ i ∈ range n, P.E (P.inc i) ≤ starRate := by
  induction n with
  | zero =>
    have hz : P.value 0 = fun _ => starRate := funext fun l => by rw [value,P.p0,P.q0,start]
    simp [hz,P.const]
  | succ n ih =>
    rw [sum_range_succ]
    linarith only [ih (by omega),P.step n hn]

theorem uniform_bound : P.E (P.value t) ≤ starRate := by
  have h : 0 ≤ ∑ i ∈ range t, P.E (P.inc i) :=
    sum_nonneg fun i _ => sum_nonneg fun l _ => mul_nonneg (P.nn l)
      (pow_nonneg (le_max_right _ _) _)
  exact (le_add_of_nonneg_right (mul_nonneg coeff_pos.le h)).trans (P.summed t le_rfl)

theorem terminal (ht : 0 < t) :
    P.E (fun l => excess (P.p t l) (P.q t l)) ≤
      (t:ℝ)^2 * ∑ i ∈ range t, P.E (P.inc i) := by
  have hh :
      (∑ i ∈ range t, P.E (P.inc i)) =
      P.E (fun l => ∑ i ∈ range t, P.inc i l) := by
    simp only [E,mul_sum]
    exact sum_comm
  rw [hh,← scale]
  apply mono
  intro l _
  simpa only [excess,P.p0,P.q0,max_self,inc,jump] using
    climb (fun i => max (P.p i l) (P.q i l)) t ht

theorem drop (ht : 0 < t) :
    P.E (P.value t) + (coeff / (t:ℝ)^2) * P.E (fun l => excess (P.p t l) (P.q t l)) ≤
      starRate := by
  apply le_trans _ (P.summed t le_rfl)
  apply add_le_add le_rfl
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (P.terminal ht) coeff_pos.le]

end Process
open Lean in
run_cmd do
  for n in #[``Process.summed, ``Process.uniform_bound, ``Process.terminal, ``Process.drop] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
