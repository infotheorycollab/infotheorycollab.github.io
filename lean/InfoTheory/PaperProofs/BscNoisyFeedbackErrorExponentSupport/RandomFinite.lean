import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.RandomTilt
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.RandomPrefix

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section

theorem distance_mean {p : ℝ} (hp : 0 < p ∧ p < 1/2) (m : ℕ) :
    wordMean (m:=m) (distanceWeight p) = exp (-(m:ℝ)*randomIntercept p) := by
  simp only [wordMean,distanceWeight,random_tilt hp,← Finset.mul_sum,row_mass,mul_one]

theorem envelope_mean {p ε : ℝ} (hp : 0 < p ∧ p < 1/2) (he : 0 < ε)
    (hl : 0 < shellDistance p-ε) (hu : shellDistance p+ε < 1) (m : ℕ) (V : ℝ) :
    wordMean (m:=m) (directedEnvelope p (shellDistance p) ε ε V) ≤
      exp (-(m:ℝ)*randomIntercept p) * (sqrt V + 2*exp (-(m:ℝ)*(2*ε^2))) := by
  let d := shellDistance p
  let A := exp (-(m:ℝ)*randomIntercept p)
  let B := exp (-(m:ℝ)*(2*ε^2))
  let w := fun t (u : Word m) => rowProduct (1-t) t u
  have hd : 0 < d ∧ d < 1 := ⟨(random_parameters hp).1,by unfold d; linarith⟩
  have h (u : Word m) : ((2:ℝ)^m)⁻¹*directedEnvelope p d ε ε V u ≤
      A * (sqrt V*w d u + B*(w (d-ε) u+w (d+ε) u)) := by
    have hw := (row_pos (sub_pos.mpr hd.2) hd.1 u).le
    unfold directedEnvelope distanceWeight
    rw [← mul_assoc,random_tilt hp]
    change A*w d u * _ ≤ _
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    split
    · rw [mul_comm (w d u)]
      have h₁ := row_pos (show 0 < 1-(d-ε) by linarith [hd.2]) hl u
      have h₂ := row_pos (sub_pos.mpr hu) (show 0 < d+ε by linarith [hd.1]) u
      exact le_add_of_nonneg_right (mul_nonneg (exp_pos _).le (add_nonneg h₁.le h₂.le))
    · rename_i hno
      rw [mul_one]
      exact (outside_shell hd he hl hu hno).trans (le_add_of_nonneg_left (mul_nonneg (sqrt_nonneg _) hw))
  refine (Finset.sum_le_sum fun u _ => h u).trans_eq ?_
  simp only [← Finset.mul_sum,Finset.sum_add_distrib,w,row_mass]
  unfold A B
  ring

theorem random_finite {p q ε ρ : ℝ} (hp : 0 < p ∧ p < 1/2)
    (hq : 0 ≤ q ∧ q < 1/2) (he : 0 < ε)
    (hl : 0 < shellDistance p-ε) (hu : shellDistance p+ε < 1)
    (hr : 0 < ρ ∧ ρ ≤ 1) (m l k : ℕ) :
    let V := shellBound m k (idPlus p q) (shellDistance p) ε ε ρ
    noisyMinError p q (m+l) (k+2) ≤ ((k:ℝ)+2) * exp (-(m:ℝ)*randomIntercept p) *
      (2*exp (-(l:ℝ)*bscB p) + 2*sqrt V + 4*exp (-(m:ℝ)*(2*ε^2))) := by
  intro V
  obtain ⟨hd,hd',_⟩ := random_parameters hp
  have h := random_prefix_bound (lo:=ε) (hi:=ε) hp hq ⟨hd,hd'⟩ hr m l k
  dsimp only at h
  rw [distance_mean hp] at h
  refine h.trans ?_
  have ht := mul_le_mul_of_nonneg_left (envelope_mean hp he hl hu m V)
    (show 0 ≤ ((k:ℝ)+2)*2 by positivity)
  unfold V at *
  linarith only [ht]

end
open Lean Elab Command in
run_cmd do
  let axioms ← Lean.collectAxioms ``random_finite
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do throwError "random_finite depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
