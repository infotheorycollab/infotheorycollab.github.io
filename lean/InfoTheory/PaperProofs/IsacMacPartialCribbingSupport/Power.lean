import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Process
import Mathlib.Analysis.MeanInequalitiesPow
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset

def excess (p q : ℝ) := max (max p q - 1/2) 0 ^ 3

theorem climb (M : ℕ → ℝ) (t : ℕ) (ht : 0 < t) :
    max (M t-M 0) 0 ^ 3 ≤ (t:ℝ)^2 * ∑ i ∈ range t, max (M (i+1)-M i) 0 ^ 3 := by
  let u := fun i => max (M (i+1)-M i) 0
  have hu (i : ℕ) : 0 ≤ u i := le_max_right _ _
  have h : max (M t-M 0) 0 ≤ ∑ i ∈ range t, u i := by
    apply max_le _ (sum_nonneg (fun i _ => hu i))
    rw [← sum_range_sub M t]
    exact sum_le_sum fun i _ => le_max_left _ _
  have hp : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have hh := Real.pow_arith_mean_le_arith_mean_pow (range t) (fun _ => (t:ℝ)⁻¹) u
    (fun _ _ => by positivity) (by simp [hp.ne']) (fun i _ => hu i) 3
  rw [← mul_sum,← mul_sum] at hh
  apply le_trans (pow_le_pow_left₀ (le_max_right _ _) h 3)
  change (∑ i ∈ range t, u i)^3 ≤ (t:ℝ)^2 * ∑ i ∈ range t, u i^3
  field_simp at hh
  exact hh

namespace Process
variable {L : Type} [Fintype L] {t : ℕ} (P : Process L t)

theorem cross_step (i : ℕ) (hi : i < t) :
    P.E (fun l => P.p (i+1) l * P.q (i+1) l) = P.E (fun l => P.p i l * P.q i l) := by
  have a := P.balanceP i hi (fun _ y => y)
  have b := P.balanceQ i hi (fun x _ => x)
  unfold E
  rw [← sub_eq_zero,← a] -- use both zero sums
  rw [← sum_sub_distrib]
  have hb := b
  rw [← add_zero (∑ l, P.w l * (P.q i l * (P.p (i+1) l - P.p i l))),← hb,← sum_add_distrib]
  apply sum_congr rfl
  intro l _
  rcases P.turn i hi l with h|h <;> simp only [h] <;> ring

theorem cross (n : ℕ) (hn : n ≤ t) :
    P.E (fun l => P.p n l * P.q n l) = 1/4 := by
  induction n with
  | zero => simp only [P.p0,P.q0,P.const]; norm_num
  | succ n ih => exact (P.cross_step n hn).trans (ih (by omega))

end Process
open Lean in
run_cmd do
  for n in #[``climb, ``Process.cross_step, ``Process.cross] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
