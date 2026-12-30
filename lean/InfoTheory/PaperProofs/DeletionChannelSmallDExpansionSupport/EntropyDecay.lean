import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.OutputEnvelope
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RunRate

/-! A common exponential envelope for the entropy cost of a rare cylinder or a long run. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open _root_.InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding

theorem rare_cost {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1)
    (hb : x ≤ 18*exp (-(n:ℝ)/4)) : |negMulLog x| ≤ 19*exp (-(n:ℝ)/8) := by
  rw [abs_of_nonneg (negMulLog_nonneg hx hu),negMulLog_eq_neg]
  have ha := atom_bound hx zero_le_one zero_le_one
    (fun _ => ⟨one_pos,one_pos⟩) (-(n:ℝ)/8)
  rw [log_one] at ha
  have ht := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (n:ℝ)/8)
  have hv := mul_le_mul_of_nonneg_right
    (le_trans (le_add_of_nonneg_right zero_le_one) (add_one_le_exp ((n:ℝ)/8)))
    (exp_pos (-(n:ℝ)/4)).le
  rw [← exp_add,show (n:ℝ)/8 + -(n:ℝ)/4 = -(n:ℝ)/8 by ring] at hv
  linarith

theorem rho_decay (n : ℕ) : ρ^n ≤ exp (-(n:ℝ)/4) := by
  have he : ρ ≤ exp (-(1:ℝ)/4) := by unfold ρ; linarith [add_one_le_exp (-(1:ℝ)/4)]
  rw [show -(n:ℝ)/4 = n*(-1/4:ℝ) by ring,exp_nat_mul]
  exact pow_le_pow_left₀ rho_pos.le he n

theorem cylinder_decay {X : StationaryLaw} {W : ℂ → List Bool → ℂ} {τ : ℝ}
    (h : Family W τ 18) {d : ℂ} (hd : ‖d‖ < τ) (hm : W d = cylinders X)
    (w : List Bool) (hn : n ≤ w.length) : X.prob w ≤ 18*exp (-(n:ℝ)/4) := by
  have ht := h.bound d hd w
  rw [hm,cylinders,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (X.nonneg _)] at ht
  refine ht.trans ?_
  rw [div_le_iff₀ (by positivity)]
  have hw : (n:ℝ) ≤ w.length := by exact_mod_cast hn
  have hh : exp (1/3) ≤ 2 := by
    have he := add_one_le_exp (-(1/3))
    rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _)] at he
    linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (exp_pos _).le hh w.length) (by positivity))
  rw [← exp_nat_mul,mul_assoc,← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by norm_num)

theorem mono_cost {X : StationaryLaw}
    (h : ∀ w : List Bool, n ≤ w.length → X.prob w ≤ 18*exp (-(n:ℝ)/4))
    (a : Bool) : |cost X (runPrefix a n)| ≤ 57*exp (-(n:ℝ)/8) := by
  have ht (w : List Bool) (hw : n ≤ w.length) :=
    rare_cost (X.nonneg w) (X.atom_le w) (h w hw)
  unfold cost
  refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add (ht _ (by simp [runPrefix]; omega)) (ht _ (by simp [runPrefix]; omega))))
      (ht _ (by simp [runPrefix]))).trans_eq ?_)
  ring

open Lean in
run_cmd do
  for nm in #[``rare_cost,``rho_decay,``cylinder_decay,``mono_cost] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
