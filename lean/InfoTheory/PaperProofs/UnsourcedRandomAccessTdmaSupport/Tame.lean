import InfoTheory.PaperProofs.UnsourcedRandomAccessTdmaSupport.Regret

/-! Functions of polynomial growth: everything the converse integrates against a likelihood. -/

namespace InfoTheory.PaperProofs.UnsourcedRandomAccessTdma
open MeasureTheory ProbabilityTheory Real InnerProductSpace
open scoped RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- Measurable with polynomial growth. -/
def Tame (g : F → ℝ) : Prop := Measurable g ∧ ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧ ∀ y, |g y| ≤ C * (1 + ‖y‖) ^ k

lemma Tame.of_bdd {g : F → ℝ} (hg : Measurable g) {B : ℝ} (hB : ∀ y, |g y| ≤ B) : Tame g :=
  ⟨hg, B, 0, (abs_nonneg _).trans (hB 0), by simpa using hB⟩

lemma Tame.const (r : ℝ) : Tame fun _ : F => r := .of_bdd measurable_const fun _ => le_rfl

lemma Tame.add {f g : F → ℝ} (hf : Tame f) (hg : Tame g) : Tame fun y => f y + g y := by
  obtain ⟨mf, C, k, hC, h⟩ := hf
  obtain ⟨mg, D, l, hD, h'⟩ := hg
  refine ⟨mf.add mg, C + D, k + l, by positivity, fun y => ?_⟩
  have h1 : (1 : ℝ) ≤ 1 + ‖y‖ := by linarith [norm_nonneg y]
  have hk := pow_le_pow_right₀ h1 (Nat.le_add_right k l)
  have hl := pow_le_pow_right₀ h1 (Nat.le_add_left l k)
  calc |f y + g y| ≤ |f y| + |g y| := abs_add_le _ _
    _ ≤ C * (1 + ‖y‖) ^ (k + l) + D * (1 + ‖y‖) ^ (k + l) :=
      add_le_add ((h y).trans (by gcongr)) ((h' y).trans (by gcongr))
    _ = _ := by ring

lemma Tame.mul {f g : F → ℝ} (hf : Tame f) (hg : Tame g) : Tame fun y => f y * g y := by
  obtain ⟨mf, C, k, hC, h⟩ := hf
  obtain ⟨mg, D, l, hD, h'⟩ := hg
  refine ⟨mf.mul mg, C * D, k + l, by positivity, fun y => ?_⟩
  rw [abs_mul, pow_add]
  calc _ ≤ (C * (1 + ‖y‖) ^ k) * (D * (1 + ‖y‖) ^ l) :=
        mul_le_mul (h y) (h' y) (abs_nonneg _) (by positivity)
    _ = _ := by ring

lemma Tame.const_mul {f : F → ℝ} (r : ℝ) (hf : Tame f) : Tame fun y => r * f y := (Tame.const r).mul hf

lemma Tame.sub {f g : F → ℝ} (hf : Tame f) (hg : Tame g) : Tame fun y => f y - g y := by
  simpa [sub_eq_add_neg] using hf.add (hg.const_mul (-1))

lemma Tame.pow {f : F → ℝ} (hf : Tame f) (k : ℕ) : Tame fun y => f y ^ k := by
  induction k with
  | zero => simpa using Tame.const (F := F) 1
  | succ k ih => simpa [pow_succ] using ih.mul hf

lemma Tame.sum {ι : Type*} (s : Finset ι) {f : ι → F → ℝ} (h : ∀ i ∈ s, Tame (f i)) :
    Tame fun y => ∑ i ∈ s, f i y := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Tame.const (F := F) 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))

lemma Tame.inner (a : F) : Tame fun y => ⟪a, y⟫ := by
  refine ⟨by fun_prop, ‖a‖, 1, norm_nonneg _, fun y => (abs_real_inner_le_norm a y).trans ?_⟩
  rw [pow_one]; gcongr; linarith [norm_nonneg y]

lemma Tame.norm_sub (a : F) : Tame fun y => ‖y - a‖ := by
  refine ⟨by fun_prop, 1 + ‖a‖, 1, by positivity, fun y => ?_⟩
  rw [abs_of_nonneg (norm_nonneg _), pow_one]
  nlinarith [norm_sub_le y a, norm_nonneg a, norm_nonneg y]

lemma Tame.comp_add {g : F → ℝ} (hg : Tame g) (a : F) : Tame fun y => g (a + y) := by
  obtain ⟨mg, C, k, hC, h⟩ := hg
  refine ⟨by fun_prop, C * (1 + ‖a‖) ^ k, k, by positivity, fun y => (h _).trans ?_⟩
  rw [mul_assoc, ← mul_pow]
  gcongr
  nlinarith [norm_add_le a y, norm_nonneg a, norm_nonneg y]

/-- Domination: a measurable function below a tame one is tame. -/
lemma Tame.mono {f g : F → ℝ} (hg : Tame g) (hf : Measurable f) (h : ∀ y, |f y| ≤ g y) : Tame f := by
  obtain ⟨_, C, k, hC, h'⟩ := hg
  exact ⟨hf, C, k, hC, fun y => ((h y).trans (le_abs_self _)).trans (h' y)⟩

lemma integrable_norm_pow (k : ℕ) : Integrable (fun y : F => ‖y‖ ^ k) (stdGaussian F) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have := (IsGaussian.memLp_id (stdGaussian F) (k : ℝ≥0∞) (by simp)).integrable_norm_pow hk.ne'
    simpa using this

lemma Tame.integrable {g : F → ℝ} (hg : Tame g) : Integrable g (stdGaussian F) := by
  obtain ⟨mg, C, k, hC, h⟩ := hg
  have hi : Integrable (fun y : F => C * (2 ^ k * (1 + ‖y‖ ^ k))) (stdGaussian F) :=
    (((integrable_const 1).add (integrable_norm_pow k)).const_mul _).const_mul _
  refine hi.mono' mg.aestronglyMeasurable (Filter.Eventually.of_forall fun y => (h y).trans ?_)
  gcongr
  rcases le_total ‖y‖ 1 with h1 | h1
  · calc (1 + ‖y‖) ^ k ≤ 2 ^ k := by gcongr; linarith
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg (norm_nonneg y) k])
  · calc (1 + ‖y‖) ^ k ≤ (2 * ‖y‖) ^ k := by gcongr; linarith
      _ = 2 ^ k * ‖y‖ ^ k := mul_pow _ _ _
      _ ≤ _ := by gcongr; linarith

lemma Tame.integrable_lik {g : F → ℝ} (hg : Tame g) (a : F) :
    Integrable (fun y => lik a y * g y) (stdGaussian F) :=
  (integrable_shift a hg.1).1 (hg.comp_add a).integrable

end InfoTheory.PaperProofs.UnsourcedRandomAccessTdma
