import Mathlib.Tactic
import Mathlib.Analysis.MeanInequalities

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent

variable {Ω : Type*} [Fintype Ω]

/-- Finite weighted absolute first moment from the second moment. -/
theorem abs_moment_le_sqrt (w z : Ω → ℝ) (h₀ : ∀ i, 0 ≤ w i)
    (hw : ∑ i, w i = 1) {v : ℝ} (hv : (∑ i, w i * (z i)^2) ≤ v) :
    (∑ i, w i * |z i|) ≤ Real.sqrt v := by
  let b := ∑ i, w i * |z i|
  have h : 0 ≤ ∑ i, (w i * (z i)^2 - w i * |z i| * (2*b) + w i * b^2) := by
    apply Finset.sum_nonneg
    intro i _
    have hi := mul_nonneg (h₀ i) (sq_nonneg (|z i| - b))
    rw [sub_sq, sq_abs] at hi
    linarith only [hi]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.sum_mul, hw] at h
  apply Real.le_sqrt_of_sq_le
  dsimp [b] at h
  linarith only [h,hv]

/-- Finite coupled testing. On each auxiliary trajectory at least one
decoder error occurs. Only likelihood ratios on the auxiliary support
are required. Both accumulated predictable terms have the same upper
envelope, so the error penalty involves two second moments. -/
theorem coupled_testing (w p₁ p₂ d₁ d₂ z₁ z₂ a : Ω → ℝ)
    (e₁ e₂ : Ω → Prop) [DecidablePred e₁] [DecidablePred e₂]
    (h₀ : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1)
    (hp₁ : ∀ i, 0 ≤ p₁ i) (hp₂ : ∀ i, 0 ≤ p₂ i)
    (he : ∀ i, 0 < w i → e₁ i ∨ e₂ i)
    (hd₁ : ∀ i, 0 < w i → w i * Real.exp (-d₁ i) = p₁ i)
    (hd₂ : ∀ i, 0 < w i → w i * Real.exp (-d₂ i) = p₂ i)
    (ha₁ : ∀ i, d₁ i ≤ a i + z₁ i)
    (ha₂ : ∀ i, d₂ i ≤ a i + z₂ i)
    {v c : ℝ} (hv₁ : (∑ i, w i * (z₁ i)^2) ≤ v)
    (hv₂ : (∑ i, w i * (z₂ i)^2) ≤ v)
    (hc : (∑ i, w i * a i) ≤ c) :
    Real.exp (-c - 2 * Real.sqrt v) ≤
      (∑ i, if e₁ i then p₁ i else 0) + (∑ i, if e₂ i then p₂ i else 0) := by
  let f := fun i => -(a i + |z₁ i| + |z₂ i|)
  have hm : -c - 2 * Real.sqrt v ≤ ∑ i, w i * f i := by
    simp only [f, mul_neg, mul_add, Finset.sum_neg_distrib, Finset.sum_add_distrib]
    linarith only [hc, abs_moment_le_sqrt w z₁ h₀ hw hv₁, abs_moment_le_sqrt w z₂ h₀ hw hv₂]
  have hj := convexOn_exp.map_sum_le (t := Finset.univ) (p := f)
    (fun i _ => h₀ i) hw (fun i _ => Set.mem_univ (f i))
  simp only [smul_eq_mul] at hj
  refine (Real.exp_le_exp.mpr hm).trans (hj.trans ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hn₁ : 0 ≤ if e₁ i then p₁ i else 0 := by split <;> simp [hp₁]
  have hn₂ : 0 ≤ if e₂ i then p₂ i else 0 := by split <;> simp [hp₂]
  rcases (h₀ i).eq_or_lt with hi|hi
  · rw [← hi, zero_mul]
    exact add_nonneg hn₁ hn₂
  rcases he i hi with h|h
  · refine le_add_of_le_of_nonneg ?_ hn₂
    rw [ite_eq_left h, ← hd₁ i hi]
    apply mul_le_mul_of_nonneg_left _ (h₀ i)
    apply Real.exp_le_exp.mpr
    dsimp [f]
    linarith only [ha₁ i, le_abs_self (z₁ i), abs_nonneg (z₂ i)]
  · refine le_add_of_nonneg_of_le hn₁ ?_
    rw [ite_eq_left h, ← hd₂ i hi]
    apply mul_le_mul_of_nonneg_left _ (h₀ i)
    apply Real.exp_le_exp.mpr
    dsimp [f]
    linarith only [ha₂ i, le_abs_self (z₂ i), abs_nonneg (z₁ i)]


/-- Orthogonality of centered increments suffices for the block variance
bound. The weights include the message-pair draw. -/
theorem coupled_second_moment {n : ℕ} (w : Ω → ℝ) (z : Fin n → Ω → ℝ)
    (V : ℝ) (hv : ∀ t, (∑ i, w i * (z t i)^2) ≤ V)
    (ho : ∀ t u, t ≠ u → (∑ i, w i * z t i * z u i) = 0) :
    (∑ i, w i * (∑ t, z t i)^2) ≤ (n : ℝ) * V := by
  have hrow (t : Fin n) :
      (∑ i, w i * z t i * (∑ u, z u i)) ≤ V := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_eq_single t]
    · simpa only [pow_two, mul_assoc] using hv t
    · intro u _ hu
      exact ho t u (Ne.symm hu)
    · simp
  calc
    _ = ∑ t, ∑ i, w i * z t i * (∑ u, z u i) := by
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      simp only [← Finset.sum_mul, ← Finset.mul_sum, pow_two, mul_assoc]
    _ ≤ ∑ _ : Fin n, V := Finset.sum_le_sum fun t _ => hrow t
    _ = _ := by simp

/-- Sum expected one-step costs without presupposing which cost is larger. -/
theorem coupled_drift {n : ℕ} (w : Ω → ℝ) (hw : ∑ i, w i = 1)
    (δ : Fin n → Ω → ℝ) (c d f : ℝ)
    (hδ : ∀ t, 0 ≤ (∑ i, w i * δ t i) ∧ (∑ i, w i * δ t i) ≤ f) :
    (∑ i, w i * (∑ t, (c + (d-c) * δ t i))) ≤
      (n : ℝ) * max c ((1-f)*c + f*d) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have h (t : Fin n) :
      (∑ i, w i * (c + (d-c) * δ t i)) ≤ max c ((1-f)*c + f*d) := by
    simp_rw [mul_add, mul_left_comm (w _) (d-c)]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hw, ← Finset.mul_sum]
    rcases le_total c d with hcd | hdc
    · exact le_max_of_le_right (by nlinarith [mul_le_mul_of_nonneg_left (hδ t).2 (sub_nonneg.mpr hcd)])
    · exact le_max_of_le_left (by nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hdc) (hδ t).1])
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun t _ => h t)

open Lean Elab Command in
run_cmd do
  for result in #[``abs_moment_le_sqrt, ``coupled_testing, ``coupled_second_moment, ``coupled_drift] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
