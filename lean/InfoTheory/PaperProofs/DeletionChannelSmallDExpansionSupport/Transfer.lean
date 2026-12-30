import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Perturb

/-! Explicit constants in the short-word perturbation estimate. -/
noncomputable section
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion

variable {A : Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra ℝ A]

omit [NormOneClass A] in
theorem scaled_transfer (Q : Bool → A) (w : List Bool) :
    transfer Q w = ((1/2 : ℝ)^w.length) • transfer (fun a => (2:ℝ) • Q a) w := by
  induction w with
  | nil => simp [transfer]
  | cons a w ih =>
    change Q a * transfer Q w = ((1/2 : ℝ)^(w.length + 1)) •
      (((2:ℝ) • Q a) * transfer (fun a => (2:ℝ) • Q a) w)
    rw [ih, mul_smul_comm, smul_mul_assoc, smul_smul, pow_succ, mul_assoc]
    norm_num

variable [CompleteSpace A] {Q : A} {t : ℝ}

theorem insertion_bound (ht : |t| < 1/3) (hq : ‖Q‖ ≤ 1) :
    ‖(1-t) • resolvent t Q - 1‖ ≤ 3 * |t| := by
  obtain ⟨_,hr,_,hu,_⟩ := small_resolvent ht hq
  let R := resolvent t Q
  have h : (1-t) • R - 1 = t • (R * Q - R) := by
    change R * (1 - t • Q) = 1 at hr
    rw [mul_sub, mul_one, mul_smul_comm] at hr
    rw [sub_smul, one_smul, smul_sub]
    rw [← hr]
    abel
  rw [h, norm_smul, Real.norm_eq_abs, mul_comm (3:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hh := (norm_mul_le R Q).trans (mul_le_of_le_one_right (norm_nonneg _) hq)
  change ‖R‖ ≤ 3/2 at hu
  linarith [norm_sub_le (R * Q) R]

theorem short_perturbation (ht : |t| < 1/3) (hq : ‖Q‖ ≤ 1)
    (F : Bool → A) (M : ℕ) (hs : 576 * M * |t| ≤ 1)
    (hb : ∀ w : List Bool, w.length ≤ M → ‖transfer (fun a => (2:ℝ) • F a) w‖ ≤ 2)
    (w : List Bool) (hw : w.length ≤ M) :
    ‖transfer (fun a => signedStep t (resolvent t Q) (F a)) w - transfer F w‖ ≤
      (1/2 : ℝ)^w.length / 32 := by
  have hp := prefix_perturbation hb (insertion_bound ht hq) (by linarith) [] w (by simpa using hw)
  rw [show transfer (fun a => (2:ℝ) • F a) [] = 1 by simp [transfer], one_mul] at hp
  let B := fun a => signedStep t (resolvent t Q) (F a)
  have hfun : (fun a => (2:ℝ) • B a) =
      (fun a => ((1-t) • resolvent t Q) * ((2:ℝ) • F a)) := by
    funext a
    rw [mul_smul_comm, smul_mul_assoc]
    rfl
  rw [scaled_transfer B, scaled_transfer F, hfun, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < (1/2:ℝ)^w.length), div_eq_mul_inv]
  have hm := mul_le_mul_of_nonneg_right (show (w.length:ℝ) ≤ M by exact_mod_cast hw) (abs_nonneg t)
  have hh : 6 * (w.length : ℝ) * (3 * |t|) ≤ (32:ℝ)⁻¹ := by rw [← one_div]; linarith
  exact mul_le_mul_of_nonneg_left (hp.trans hh) (by positivity)

open Lean in
run_cmd do
  for nm in #[``scaled_transfer, ``insertion_bound, ``short_perturbation] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
end
