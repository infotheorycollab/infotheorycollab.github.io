import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Dominate
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Prescribed
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open Filter

theorem eventually_label (α β : Type) [Fintype α] [Fintype β]
    {v V r : ℝ} (hv : 0 ≤ v) (hV : 0 ≤ V) (hr : v < r*V) :
    ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, 1 ≤ (N:ℝ) → n*r ≤ log N →
      labelLimit n N (poly α n) (poly β n) v ≤ exp (log N * (1+V)) := by
  filter_upwards [eventually_compare hr 72 (Fintype.card α + Fintype.card β)] with n h
  intro N hn hN
  have hp : 0 < (N:ℝ) := by linarith
  rw [pow_add,← mul_assoc] at h
  have hu : 72*poly α n*poly β n*exp (n*v) ≤ exp (log N*V) := by
    apply h.trans
    rw [← mul_assoc]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right hN hV)
  have ha (γ : Type) [Fintype γ] : 1 ≤ poly γ n := one_le_pow₀ (by simp)
  have hb := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hn (ha α)) (ha β))
    (one_le_exp (by positivity : 0 ≤ (n:ℝ)*v))
  unfold labelLimit
  rw [mul_add (log _),mul_one,exp_add,exp_log hp]
  linarith only [hb,mul_le_mul_of_nonneg_left hu hp.le]

theorem eventually_diameter {ε r : ℝ} (he : 0 < ε) (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, 0 < (N:ℝ) → n*r ≤ log N →
      128*(N:ℝ)^2*((n:ℝ)+1)^5 ≤ exp (log N * (2+ε)) := by
  filter_upwards [eventually_exp (mul_pos hr he) 128 5] with n h
  intro N hn hN
  have hu : 128*((n:ℝ)+1)^5 ≤ exp (log N * ε) :=
    h.trans (exp_le_exp.mpr (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hN he.le))
  rw [mul_add (log _),exp_add,mul_two,exp_add,exp_log hn]
  linarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg (N:ℝ))]

open Lean in
run_cmd do
  for n in #[``eventually_label, ``eventually_diameter] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
