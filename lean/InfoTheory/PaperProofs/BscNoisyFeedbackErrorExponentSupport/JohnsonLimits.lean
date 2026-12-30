import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.BurnashevInterval

/-! The limiting tridiagonal coefficients recover exactly the second
linear-programming distance, with a finite margin on a fixed window. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
noncomputable section
open Real Set Filter Topology
variable {a u e : ℝ}

def upRate (a u v : ℝ) :=
  (a-u)*(1-a-u)*(1-u+v)/((1-2*u)*(1-2*u+v))
def downRate (a u v : ℝ) :=
  (a-u)*(1-a-u)*(u+v)/((1-2*u)*(1-2*u-v))

theorem rate_identity (hu : 0 < u ∧ u < a) (ha : a ≤ 1/2) :
    upRate a u 0 + downRate a u 0 - 2*sqrt (upRate a u 0 * downRate a u 0) =
    lpDistance a u / 2 := by
  let F := (a-u)*(1-a-u)/(1-2*u)^2
  have hf : 0 ≤ F := div_nonneg (mul_nonneg (sub_nonneg.mpr hu.2.le)
    (by linarith [hu.2])) (sq_nonneg _)
  have h₁ : upRate a u 0 = F*(1-u) := by unfold upRate F; simp only [add_zero]; ring
  have h₂ : downRate a u 0 = F*u := by unfold downRate F; simp only [add_zero,sub_zero]; ring
  rw [h₁,h₂,show F*(1-u)*(F*u)=F^2*(u*(1-u)) by ring,
    Real.sqrt_mul (sq_nonneg F),Real.sqrt_sq hf]
  have h₀ : 0 < 1-2*u := by linarith [hu.2]
  have hs := Real.sq_sqrt (show 0 ≤ u*(1-u) by nlinarith [hu.1,hu.2])
  have hd : 0 < 1+2*sqrt (u*(1-u)) := by positivity
  have he : (1-2*sqrt (u*(1-u)))*(1+2*sqrt (u*(1-u)))=(1-2*u)^2 := by
    linarith only [hs]
  calc
    _ = F*(1-2*sqrt (u*(1-u))) := by ring
    _ = (a-u)*(1-a-u)/(1+2*sqrt (u*(1-u))) := by
      rw [eq_div_iff hd.ne',mul_assoc,he]
      exact div_mul_cancel₀ _ (pow_ne_zero 2 h₀.ne')
    _ = _ := by unfold lpDistance; ring

theorem parameters (hu : 0 < u ∧ u < a) (ha : a ≤ 1/2) (he : lpDistance a u < e) :
    ∃ R C : ℝ, ∃ L : ℕ, upRate a u 0 + downRate a u 0 < R ∧
      C < sqrt (upRate a u 0 * downRate a u 0) ∧
      ((L:ℝ)+1)*R - L*(2*C) < ((L:ℝ)+1)*(e/2) := by
  let δ := (e-lpDistance a u)/8
  have hδ : 0 < δ := by unfold δ; linarith
  let R := upRate a u 0+downRate a u 0+δ
  let C := sqrt (upRate a u 0*downRate a u 0)-δ
  have hh : 0 < e/2-R+2*C := by unfold R C δ; linarith only [he,rate_identity hu ha]
  obtain ⟨L,hL⟩ := exists_nat_gt ((R-e/2)/(e/2-R+2*C))
  rw [div_lt_iff₀ hh] at hL
  exact ⟨R,C,L,lt_add_of_pos_right _ hδ,sub_lt_self _ hδ,by linarith only [hL]⟩

end
open Lean Elab Command in
run_cmd do
  for result in #[``rate_identity,``parameters] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
