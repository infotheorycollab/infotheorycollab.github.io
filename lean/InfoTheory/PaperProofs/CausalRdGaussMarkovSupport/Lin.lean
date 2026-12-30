import Mathlib

/-! # Linear combinations of integrals, in a form convenient for rewriting -/

open MeasureTheory

namespace InfoTheory.PaperProofs.CausalRdGaussMarkov

variable {α : Type*} [MeasurableSpace α] {ν : Measure α} {F f g h : α → ℝ} {a b c : ℝ}

lemma lin2 (hf : Integrable f ν) (hg : Integrable g ν) (hF : ∀ x, F x = a * f x + b * g x) :
    Integrable F ν ∧ ∫ x, F x ∂ν = a * ∫ x, f x ∂ν + b * ∫ x, g x ∂ν := by
  have e : F = fun x => a * f x + b * g x := funext hF
  have i1 : Integrable (fun x => a * f x) ν := hf.const_mul a
  have i2 : Integrable (fun x => b * g x) ν := hg.const_mul b
  rw [e]
  refine ⟨i1.add i2, ?_⟩
  rw [integral_add i1 i2, integral_const_mul, integral_const_mul]

lemma lin3 (hf : Integrable f ν) (hg : Integrable g ν) (hh : Integrable h ν)
    (hF : ∀ x, F x = a * f x + b * g x + c * h x) :
    Integrable F ν ∧ ∫ x, F x ∂ν = a * ∫ x, f x ∂ν + b * ∫ x, g x ∂ν + c * ∫ x, h x ∂ν := by
  obtain ⟨i1, e1⟩ := lin2 (F := fun x => a * f x + b * g x) hf hg fun _ => rfl
  obtain ⟨i2, e2⟩ := lin2 (F := F) (a := 1) (b := c) i1 hh fun x => by rw [hF, one_mul]
  exact ⟨i2, by rw [e2, e1, one_mul]⟩

lemma ilin2 {F f g : ℝ → ℝ} {s t : ℝ} (hf : Continuous f) (hg : Continuous g)
    (hF : ∀ x, F x = a * f x + b * g x) :
    ∫ x in s..t, F x = a * (∫ x in s..t, f x) + b * ∫ x in s..t, g x := by
  have e : F = fun x => a * f x + b * g x := funext hF
  have i1 : Continuous fun x => a * f x := continuous_const.mul hf
  have i2 : Continuous fun x => b * g x := continuous_const.mul hg
  rw [e, intervalIntegral.integral_add (i1.intervalIntegrable _ _) (i2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

lemma ilin3 {F f g h : ℝ → ℝ} {s t : ℝ} (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (hF : ∀ x, F x = a * f x + b * g x + c * h x) :
    ∫ x in s..t, F x = a * (∫ x in s..t, f x) + b * (∫ x in s..t, g x) + c * ∫ x in s..t, h x := by
  have i1 : Continuous fun x => a * f x + b * g x :=
    (continuous_const.mul hf).add (continuous_const.mul hg)
  rw [ilin2 (F := F) (a := 1) (b := c) i1 hh fun x => by rw [hF, one_mul],
    ilin2 (F := fun x => a * f x + b * g x) hf hg fun _ => rfl, one_mul]

end InfoTheory.PaperProofs.CausalRdGaussMarkov
