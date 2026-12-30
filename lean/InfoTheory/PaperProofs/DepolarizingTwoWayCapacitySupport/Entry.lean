import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.ExitYield
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace Bell

def werner (ε : ℝ) : Bell := ⟨1/2+ε,1/6-ε/3,1/6-ε/3,1/6-ε/3⟩

def εmax : ℝ := 1/1000000000000

/-- Interval checks in verify_tracking.py. No dynamic or asymptotic claims
are included in these data. -/
structure FiniteData : Prop where
  entry : ∀ ε : ℝ, 0 < ε → ε ≤ εmax →
    (∀ n : ℕ, n < 10 → let x := step^[n] (werner ε)
       x.purity ≤ 1/2 ∧ 1/2 ≤ x.factor ∧ x.factor ≤ 2) ∧
    (step^[10] (werner ε)).Y ≤ 0.008
  boxes : ∀ x : Bell, x.Near → x.U < δ →
    x.purity ≤ 1/2 ∧ 1.2 ≤ x.factor ∧ x.factor ≤ 2 ∧ |x.slope| ≤ 1 ∧ x.gram ∧
    x.f11^2+x.f21^2 ≤ 100

theorem finite_to_local (h : FiniteData) : LocalData := by
  constructor
  intro x hx hu
  obtain ⟨hp,hl,hh,hs,hg,hf⟩ := h.boxes x hx hu
  exact ⟨hl,hh,contract hx.1 hx.2.1.le hg hf,collision hx.1 hp,log_control hx hs hl⟩

theorem earlier {x : Bell} (h : x.simplex) (hp : 0 < x.U) (hc : x.purity ≤ 1/2)
    (hl : 1/2 ≤ x.factor) (hh : x.factor ≤ 2) (hy : 0 < x.step.yieldRate) :
    0 < x.yieldRate ∧ |x.error| ≤ |x.step.error| + 10 := by
  have hs : 0 < x.success/2 := by linarith [lower h]
  have ht : 0 < x.factor := by linarith
  have he := continue_eq h (collision h hc)
  have h1 := Real.log_nonpos hs.le (by linarith [upper h])
  have h2 := Real.log_le_sub_one_of_pos (inv_pos.mpr hs)
  rw [Real.log_inv] at h2
  have h3 : (x.success/2)⁻¹ ≤ 4 := by
    rw [inv_eq_one_div,div_le_iff₀ hs]
    linarith [lower h]
  have h4 := Real.log_le_sub_one_of_pos ht
  have h5 := Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
  rw [Real.log_inv] at h5
  have h6 : x.factor⁻¹ ≤ 2 := by
    rw [inv_eq_one_div,div_le_iff₀ ht]
    linarith
  have h7 : |α*log x.factor| ≤ 4 := by
    rw [abs_mul,abs_of_pos alpha_bounds.1]
    exact (mul_le_mul_of_nonneg_left (show |log x.factor| ≤ 1 by rw [abs_le]; constructor <;> linarith)
      alpha_bounds.1.le).trans (by linarith [alpha_bounds.2])
  refine ⟨by rw [he]; exact mul_pos hs hy,?_⟩
  have he' : x.error = x.step.error + (log (x.success/2) + α*log x.factor) := by
    unfold error
    rw [he,Real.log_mul hs.ne' hy.ne',U_step h,Real.log_mul ht.ne' hp.ne']
    ring
  rw [he']
  apply (abs_add_le _ _).trans
  apply add_le_add le_rfl
  apply (abs_add_le _ _).trans
  rw [abs_of_nonpos h1]
  linarith

theorem first_rounds (n : ℕ) (x : Bell) (hs : x.simplex) (hu : 0 < x.U)
    (h : ∀ i < n, let z := step^[i] x
      z.purity ≤ 1/2 ∧ 1/2 ≤ z.factor ∧ z.factor ≤ 2) :
    let z := step^[n] x
    z.simplex ∧ 0 < z.U ∧ z.U ≤ 2^n * x.U ∧
    (0 < z.yieldRate → 0 < x.yieldRate ∧ |x.error| ≤ |z.error| + n*10) := by
  induction n generalizing x with
  | zero =>
    simp only [Function.iterate_zero_apply]
    exact ⟨hs,hu,by simp,fun hy => ⟨hy,by simp⟩⟩
  | succ n ih =>
    obtain ⟨hc,hl,hh⟩ := h 0 (Nat.zero_lt_succ _)
    simp only [Function.iterate_zero_apply] at hc hl hh
    have ht : 0 < x.step.U := by rw [U_step hs]; exact mul_pos (by linarith) hu
    have hnext := ih x.step (step_simplex hs) ht (fun i hi => by
      simpa only [Function.iterate_succ_apply] using h (i+1) (Nat.succ_lt_succ hi))
    simp only [Function.iterate_succ_apply]
    refine ⟨hnext.1,hnext.2.1,hnext.2.2.1.trans ?_,?_⟩
    · rw [pow_succ,mul_assoc,U_step hs]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh hu.le) (by positivity)
    intro hy
    obtain ⟨hp,he⟩ := hnext.2.2.2 hy
    obtain ⟨hp',he'⟩ := earlier hs hu hc hl hh hp
    exact ⟨hp', by push_cast; linarith⟩

end Bell

open Lean in
run_cmd do
  for n in #[``Bell.finite_to_local, ``Bell.earlier, ``Bell.first_rounds] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
