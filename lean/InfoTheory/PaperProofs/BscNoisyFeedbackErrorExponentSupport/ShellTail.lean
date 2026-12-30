import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.ShellWeights
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.BiasPinsker

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section
variable {m : ℕ}

theorem row_mass (m : ℕ) (d : ℝ) : ∑ u : Word m, rowProduct (1-d) d u = 1 := by
  have h := Finset.prod_univ_sum (fun _ : Fin m => (Finset.univ : Finset Bool))
    (fun _ b => if b then d else 1-d)
  rw [Fintype.piFinset_univ] at h
  refine h.symm.trans (Finset.prod_eq_one ?_)
  intro t _
  simp

theorem row_tail {x d : ℝ} (hx : 0 < x ∧ x < 1) (hd : 0 < d ∧ d < 1)
    (u : Word m) (h : (wordWeight u - m*x) * (log d - log (1-d) - (log x - log (1-x))) ≤ 0) :
    rowProduct (1-d) d u ≤ exp (-(m:ℝ)*(2*(x-d)^2)) * rowProduct (1-x) x u := by
  have hp := sub_pos.mpr hd.2
  have hq := sub_pos.mpr hx.2
  have hr := row_pos hq hx.1 u
  rw [← log_le_log_iff (row_pos hp hd.1 u) (mul_pos (exp_pos _) hr),
    log_mul (exp_pos _).ne' hr.ne',log_exp,row_log hp hd.1,row_log hq hx.1,
    log_div hd.1.ne' hp.ne',log_div hx.1.ne' hq.ne']
  have hKL := mul_le_mul_of_nonneg_left (bern_pinsker ⟨hx.1.le,hx.2.le⟩ hd)
    (show 0 ≤ (m:ℝ) by positivity)
  unfold bernCost at hKL
  linarith only [h,hKL]

theorem outside_shell {d ε : ℝ} (hd : 0 < d ∧ d < 1) (hε : 0 < ε) (hl : 0 < d-ε)
    (hu : d+ε < 1) {u : Word m} (h : ¬shell d ε ε u) :
    rowProduct (1-d) d u ≤ exp (-(m:ℝ)*(2*ε^2)) *
      (rowProduct (1-(d-ε)) (d-ε) u + rowProduct (1-(d+ε)) (d+ε) u) := by
  have ha : d-ε < d := by linarith
  have hb : d < d+ε := by linarith
  have hc := ha.trans hd.2
  have he := hd.1.trans hb
  unfold shell at h
  rw [not_and_or] at h
  rcases h with h|h
  · have ht := row_tail ⟨hl,hc⟩ hd u (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (le_of_not_ge h)) (sub_nonneg.mpr (sub_le_sub (log_le_log hl ha.le)
      (log_le_log (sub_pos.mpr hd.2) (by linarith)))))
    rw [show (d-ε-d)^2 = ε^2 by ring] at ht
    exact ht.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (row_pos (sub_pos.mpr hu) he u).le) (exp_pos _).le)
  · have ht := row_tail ⟨he,hu⟩ hd u (mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr (le_of_not_ge h)) (sub_nonpos.mpr (sub_le_sub (log_le_log hd.1 hb.le)
      (log_le_log (sub_pos.mpr hu) (by linarith)))))
    rw [show (d+ε-d)^2 = ε^2 by ring] at ht
    exact ht.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (row_pos (sub_pos.mpr hc) hl u).le) (exp_pos _).le)

end
open Lean Elab Command in
run_cmd do
  for result in #[``row_mass,``outside_shell] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
