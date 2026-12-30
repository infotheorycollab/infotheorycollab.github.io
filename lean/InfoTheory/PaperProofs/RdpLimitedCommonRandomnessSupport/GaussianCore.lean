import InfoTheory.Bridge.ContinuousIT
import InfoTheory.Bridge.Gaussian
import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.ScalarAlgebra
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Gaussian Core Lemmas for RDP Under Limited Randomness

Kernel-verified continuous/Gaussian information-theoretic lemmas:
- **Anisotropic & Isotropic `n`-D Gaussian Max-Entropy** (`diffEntropy_le_gaussian_diag`,
  `diffEntropy_le_gaussian_nd`): for any `d`-dimensional density `f` with finite differential
  entropy, finite second moment, means `μ_i`, and variances `∫ (x_i - μ_i)² f(x) dx ≤ v_i`
  (`v_i > 0`), `h(f) ≤ (1/2) ∑_i ln(2π e v_i)` (in nats).
- **Exact Gaussian-vs-Gaussian KL Formula** (`kl_gaussian_vs_gaussian_bits`):
  `KL(N(μ, w I_n) ‖ N(0, λ I_n)) = (n / (2 ln 2)) ((w + ‖μ‖²/n) / λ - 1 - ln(w / λ))` (in bits).
- **Lemma 2 (`lem:gauss-mmse`)**: Gaussian conditional-variance lower bound
  `v_avg ≥ λ · 2^(-2 I(W; A) / n)` and `‖E[W | A]‖_n² ≤ λ (1 - 2^(-2 I(W; A) / n))`
  for any finite discrete `A` jointly distributed with `W ~ N(0, λ I_n)` (`λ > 0`).
- **Reverse-KL Gaussian Single-Letter Converse Bound** (`gauss_rkl_converse_core`):
  for any finite discrete `U` and conditional densities `f_u : Density d` with finite second
  moments and variances `v_i = E[Y_i²] > 0`, `w_i = E[Var(Y_i | U)] ∈ (0, v_i]`,
  `KL(P_Y ‖ N(0, Λ)) ≥ ∑ φ₂(v_i / λ_i)` and `I(Y; U) + KL(P_Y ‖ N(0, Λ)) ≥ ∑ φ₂(v_i / λ_i) + ∑ s_i`.
-/

open scoped BigOperators
open MeasureTheory InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.RdpLimitedCommonRandomness

/-! ### 1. Multi-Dimensional Gaussian Maximum-Entropy & KL Identities -/

/-- Shifted `d`-dimensional product Gaussian density `N(μ, diag(v))`. -/
noncomputable def shiftedGaussPdf {d : ℕ} (μ v : Fin d → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∏ i : Fin d, gaussianPdf1D (v i) (x i - μ i)

lemma shiftedGaussPdf_pos {d : ℕ} {μ v : Fin d → ℝ} (hv : ∀ i, 0 < v i) (x : Fin d → ℝ) :
    0 < shiftedGaussPdf μ v x :=
  Finset.prod_pos fun i _ => gaussianPdf1D_pos (hv i) (x i - μ i)

lemma log_shiftedGaussPdf {d : ℕ} {μ v : Fin d → ℝ} (hv : ∀ i, 0 < v i) (x : Fin d → ℝ) :
    Real.log (shiftedGaussPdf μ v x) =
      ∑ i : Fin d, (-((1 / 2 : ℝ) * Real.log (2 * Real.pi * v i)) - (x i - μ i) ^ 2 / (2 * v i)) := by
  unfold shiftedGaussPdf
  rw [Real.log_prod fun i _ => ne_of_gt (gaussianPdf1D_pos (hv i) (x i - μ i))]
  exact Finset.sum_congr rfl fun i _ => log_gaussianPdf1D (hv i) (x i - μ i)

private lemma gc_integrable_finset_sum {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {g : ι → α → ℝ} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    Integrable (fun x => ∑ i ∈ s, g i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

private lemma gc_integral_finset_sum {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {g : ι → α → ℝ} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    ∫ x, (∑ i ∈ s, g i x) ∂μ = ∑ i ∈ s, ∫ x, g i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hg a (Finset.mem_insert_self a s))
      (gc_integrable_finset_sum s fun i hi => hg i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hg i (Finset.mem_insert_of_mem hi)]

lemma integrable_shiftedGaussPdf {d : ℕ} {μ v : Fin d → ℝ} (hv : ∀ i, 0 < v i) :
    Integrable (shiftedGaussPdf μ v) volume := by
  have h1 : ∀ i : Fin d, Integrable (fun x : ℝ => gaussianPdf1D (v i) (x - μ i)) volume :=
    fun i => by
      have hi : Integrable (fun x : Fin 1 → ℝ => gaussianPdf1D (v i) (x 0)) volume :=
        (gaussianDensity1D (v i) (hv i)).integrable
      rw [integrable_fin1_iff] at hi
      exact hi.comp_sub_right (μ i)
  unfold shiftedGaussPdf
  rw [MeasureTheory.volume_pi]
  exact Integrable.fintype_prod (f := fun (i : Fin d) (x : ℝ) => gaussianPdf1D (v i) (x - μ i)) h1

lemma integral_shiftedGaussPdf {d : ℕ} {μ v : Fin d → ℝ} (hv : ∀ i, 0 < v i) :
    ∫ x : Fin d → ℝ, shiftedGaussPdf μ v x = 1 := by
  unfold shiftedGaussPdf
  rw [MeasureTheory.volume_pi,
      MeasureTheory.integral_fintype_prod_eq_prod
        (f := fun (i : Fin d) (x : ℝ) => gaussianPdf1D (v i) (x - μ i))]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [integral_sub_right_eq_self (gaussianPdf1D (v i)) (μ i)]
  have h1 : ∫ x : Fin 1 → ℝ, gaussianPdf1D (v i) (x 0) = 1 :=
    (gaussianDensity1D (v i) (hv i)).integral_one
  rwa [integral_fin1_eq] at h1

/-- **Anisotropic `d`-D Gaussian Maximum-Entropy Bound** (Cover & Thomas, Thm. 8.6.5):
for any `f : Density d` with finite differential entropy and finite coordinate variances
`∫ (x_i - μ_i)² f(x) dx ≤ v_i` (`v_i > 0`),
`h(f) ≤ (1/2) ∑_i ln(2π e v_i)` (in nats). -/
theorem diffEntropy_le_gaussian_diag {d : ℕ} (f : Density d) (hf : HasFiniteDiffEntropy f)
    {μ v : Fin d → ℝ} (hv : ∀ i, 0 < v i)
    (hm2 : ∀ i : Fin d, Integrable (fun x : Fin d → ℝ => (x i - μ i) ^ 2 * f.pdf x) volume)
    (hvar : ∀ i : Fin d, ∫ x : Fin d → ℝ, (x i - μ i) ^ 2 * f.pdf x ≤ v i) :
    diffEntropy f ≤ (1 / 2 : ℝ) * ∑ i : Fin d, Real.log (2 * Real.pi * Real.exp 1 * v i) := by
  let g : (Fin d → ℝ) → ℝ := shiftedGaussPdf μ v
  have hpoint : ∀ x : Fin d → ℝ,
      (if f.pdf x ≤ 0 then (0 : ℝ) else -f.pdf x * Real.log (f.pdf x)) ≤
        (∑ i : Fin d, (1 / 2 : ℝ) * Real.log (2 * Real.pi * v i)) * f.pdf x +
        (∑ i : Fin d, (1 / (2 * v i)) * ((x i - μ i) ^ 2 * f.pdf x)) + g x - f.pdf x := by
    intro x
    have hgpos : 0 < g x := shiftedGaussPdf_pos hv x
    have hlogg : Real.log (g x) =
        ∑ i : Fin d, (-((1 / 2 : ℝ) * Real.log (2 * Real.pi * v i)) - (x i - μ i) ^ 2 / (2 * v i)) :=
      log_shiftedGaussPdf hv x
    by_cases hfx : f.pdf x ≤ 0
    · have hf0 : f.pdf x = 0 := le_antisymm hfx (f.nonneg x)
      simp only [hf0, le_refl, ↓reduceIte, mul_zero, Finset.sum_const_zero, add_zero, zero_add,
        sub_zero]
      exact hgpos.le
    · have hfpos : 0 < f.pdf x := lt_of_not_ge hfx
      have hkl : 0 ≤ InformationTheory.klFun (f.pdf x / g x) :=
        InformationTheory.klFun_nonneg (div_nonneg (f.nonneg x) hgpos.le)
      unfold InformationTheory.klFun at hkl
      have hmul := mul_nonneg hgpos.le hkl
      have hne : g x ≠ 0 := ne_of_gt hgpos
      have hident : g x * (f.pdf x / g x * Real.log (f.pdf x / g x) + 1 - f.pdf x / g x) =
          f.pdf x * Real.log (f.pdf x) - f.pdf x * Real.log (g x) + g x - f.pdf x := by
        rw [Real.log_div (ne_of_gt hfpos) hne]; field_simp [hne]
      rw [hident, hlogg] at hmul
      simp only [ite_eq_right_iff.mpr (fun h => absurd h hfx)]
      have hrew : -f.pdf x * (∑ i : Fin d, (-((1 / 2 : ℝ) * Real.log (2 * Real.pi * v i)) -
            (x i - μ i) ^ 2 / (2 * v i))) =
          (∑ i : Fin d, (1 / 2 : ℝ) * Real.log (2 * Real.pi * v i)) * f.pdf x +
          ∑ i : Fin d, (1 / (2 * v i)) * ((x i - μ i) ^ 2 * f.pdf x) := by
        rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hvi : v i ≠ 0 := ne_of_gt (hv i)
        field_simp [hvi]; ring
      linarith
  have h1 : Integrable (fun x : Fin d → ℝ =>
      (∑ i : Fin d, (1 / 2 : ℝ) * Real.log (2 * Real.pi * v i)) * f.pdf x) volume :=
    f.integrable.const_mul _
  have h2 : Integrable (fun x : Fin d → ℝ =>
      ∑ i : Fin d, (1 / (2 * v i)) * ((x i - μ i) ^ 2 * f.pdf x)) volume :=
    gc_integrable_finset_sum Finset.univ fun i _ => (hm2 i).const_mul _
  have h3 : Integrable g volume := integrable_shiftedGaussPdf hv
  have hint_rhs := ((h1.add h2).add h3).sub f.integrable
  have hmono := integral_mono hf hint_rhs hpoint
  have hI1 : ∫ x : Fin d → ℝ,
      (∑ i : Fin d, (1 / 2 : ℝ) * Real.log (2 * Real.pi * v i)) * f.pdf x =
      ∑ i : Fin d, (1 / 2 : ℝ) * Real.log (2 * Real.pi * v i) := by
    rw [integral_const_mul, f.integral_one, mul_one]
  have hI2 : ∫ x : Fin d → ℝ,
      ∑ i : Fin d, (1 / (2 * v i)) * ((x i - μ i) ^ 2 * f.pdf x) =
      ∑ i : Fin d, (1 / (2 * v i)) * ∫ x : Fin d → ℝ, (x i - μ i) ^ 2 * f.pdf x := by
    rw [gc_integral_finset_sum Finset.univ fun i _ => (hm2 i).const_mul _]
    exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
  have hI3 : ∫ x : Fin d → ℝ, g x = 1 := integral_shiftedGaussPdf hv
  change ∫ x : Fin d → ℝ, (if f.pdf x ≤ 0 then (0 : ℝ) else -f.pdf x * Real.log (f.pdf x)) ≤ _
  calc ∫ x : Fin d → ℝ, (if f.pdf x ≤ 0 then (0 : ℝ) else -f.pdf x * Real.log (f.pdf x))
      ≤ ∫ x : Fin d → ℝ, ((∑ i : Fin d, (1 / 2 : ℝ) * Real.log (2 * Real.pi * v i)) * f.pdf x +
          (∑ i : Fin d, (1 / (2 * v i)) * ((x i - μ i) ^ 2 * f.pdf x)) + g x - f.pdf x) := hmono
    _ = (∑ i : Fin d, (1 / 2 : ℝ) * Real.log (2 * Real.pi * v i)) +
        (∑ i : Fin d, (1 / (2 * v i)) * ∫ x : Fin d → ℝ, (x i - μ i) ^ 2 * f.pdf x) +
        1 - 1 := by
        have h12 : Integrable (fun x : Fin d → ℝ =>
            (∑ i : Fin d, (1 / 2 : ℝ) * Real.log (2 * Real.pi * v i)) * f.pdf x +
            (∑ i : Fin d, (1 / (2 * v i)) * ((x i - μ i) ^ 2 * f.pdf x))) volume := h1.add h2
        have h123 : Integrable (fun x : Fin d → ℝ =>
            (∑ i : Fin d, (1 / 2 : ℝ) * Real.log (2 * Real.pi * v i)) * f.pdf x +
            (∑ i : Fin d, (1 / (2 * v i)) * ((x i - μ i) ^ 2 * f.pdf x)) + g x) volume := h12.add h3
        rw [integral_sub h123 f.integrable, integral_add h12 h3, integral_add h1 h2,
            hI1, hI2, hI3, f.integral_one]
    _ ≤ (∑ i : Fin d, (1 / 2 : ℝ) * Real.log (2 * Real.pi * v i)) +
        (∑ i : Fin d, (1 / 2 : ℝ)) := by
        rw [add_sub_cancel_right]
        gcongr with i _
        have hvi := hv i
        calc (1 / (2 * v i)) * ∫ x : Fin d → ℝ, (x i - μ i) ^ 2 * f.pdf x
            ≤ (1 / (2 * v i)) * v i := mul_le_mul_of_nonneg_left (hvar i) (by positivity)
          _ = 1 / 2 := by field_simp
    _ = (1 / 2 : ℝ) * ∑ i : Fin d, Real.log (2 * Real.pi * Real.exp 1 * v i) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hpos : 0 < 2 * Real.pi * v i := by positivity [hv i]
        rw [show 2 * Real.pi * Real.exp 1 * v i = (2 * Real.pi * v i) * Real.exp 1 by ring,
            Real.log_mul (ne_of_gt hpos) (ne_of_gt (Real.exp_pos 1)), Real.log_exp]
        ring

/-- **Isotropic `n`-D Gaussian Maximum-Entropy Bound**:
if `(1/n) ∑_i ∫ (x_i - μ_i)² f(x) dx ≤ v` (`v > 0`, `n > 0`), then
`h(f) ≤ (n / 2) ln(2π e v)` (in nats). -/
theorem diffEntropy_le_gaussian_nd {n : ℕ} (hn : 0 < n) (f : Density n) (hf : HasFiniteDiffEntropy f)
    {μ : Fin n → ℝ} {v : ℝ} (hv : 0 < v)
    (hm2 : ∀ i : Fin n, Integrable (fun x : Fin n → ℝ => (x i - μ i) ^ 2 * f.pdf x) volume)
    (hvar : (1 / (n : ℝ)) * ∑ i : Fin n, ∫ x : Fin n → ℝ, (x i - μ i) ^ 2 * f.pdf x ≤ v) :
    diffEntropy f ≤ ((n : ℝ) / 2) * Real.log (2 * Real.pi * Real.exp 1 * v) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let g : (Fin n → ℝ) → ℝ := shiftedGaussPdf μ (fun _ => v)
  have hpoint : ∀ x : Fin n → ℝ,
      (if f.pdf x ≤ 0 then (0 : ℝ) else -f.pdf x * Real.log (f.pdf x)) ≤
        ((n : ℝ) / 2) * Real.log (2 * Real.pi * v) * f.pdf x +
        (1 / (2 * v)) * (∑ i : Fin n, (x i - μ i) ^ 2 * f.pdf x) + g x - f.pdf x := by
    intro x
    have hgpos : 0 < g x := shiftedGaussPdf_pos (fun _ => hv) x
    have hlogg : Real.log (g x) =
        ∑ i : Fin n, (-((1 / 2 : ℝ) * Real.log (2 * Real.pi * v)) - (x i - μ i) ^ 2 / (2 * v)) :=
      log_shiftedGaussPdf (fun _ => hv) x
    by_cases hfx : f.pdf x ≤ 0
    · have hf0 : f.pdf x = 0 := le_antisymm hfx (f.nonneg x)
      simp only [hf0, le_refl, ↓reduceIte, mul_zero, Finset.sum_const_zero, add_zero, zero_add,
        sub_zero]
      exact hgpos.le
    · have hfpos : 0 < f.pdf x := lt_of_not_ge hfx
      have hkl : 0 ≤ InformationTheory.klFun (f.pdf x / g x) :=
        InformationTheory.klFun_nonneg (div_nonneg (f.nonneg x) hgpos.le)
      unfold InformationTheory.klFun at hkl
      have hmul := mul_nonneg hgpos.le hkl
      have hne : g x ≠ 0 := ne_of_gt hgpos
      have hident : g x * (f.pdf x / g x * Real.log (f.pdf x / g x) + 1 - f.pdf x / g x) =
          f.pdf x * Real.log (f.pdf x) - f.pdf x * Real.log (g x) + g x - f.pdf x := by
        rw [Real.log_div (ne_of_gt hfpos) hne]; field_simp [hne]
      rw [hident, hlogg] at hmul
      simp only [ite_eq_right_iff.mpr (fun h => absurd h hfx)]
      have hrew : -f.pdf x * (∑ i : Fin n, (-((1 / 2 : ℝ) * Real.log (2 * Real.pi * v)) -
            (x i - μ i) ^ 2 / (2 * v))) =
          ((n : ℝ) / 2) * Real.log (2 * Real.pi * v) * f.pdf x +
          (1 / (2 * v)) * ∑ i : Fin n, (x i - μ i) ^ 2 * f.pdf x := by
        have hvne : v ≠ 0 := ne_of_gt hv
        have : ∑ i : Fin n, -f.pdf x * (-((1 / 2 : ℝ) * Real.log (2 * Real.pi * v)) -
              (x i - μ i) ^ 2 / (2 * v)) =
            (∑ _i : Fin n, (1 / 2 : ℝ) * Real.log (2 * Real.pi * v) * f.pdf x) +
            ∑ i : Fin n, (1 / (2 * v)) * ((x i - μ i) ^ 2 * f.pdf x) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          field_simp [hvne]; ring
        rw [Finset.mul_sum]
        have hconst : ∑ _i : Fin n, (1 / 2 : ℝ) * Real.log (2 * Real.pi * v) * f.pdf x =
            ((n : ℝ) / 2) * Real.log (2 * Real.pi * v) * f.pdf x := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
        rw [this, hconst, Finset.mul_sum]
      linarith
  have h1 : Integrable (fun x : Fin n → ℝ =>
      ((n : ℝ) / 2) * Real.log (2 * Real.pi * v) * f.pdf x) volume := f.integrable.const_mul _
  have h2 : Integrable (fun x : Fin n → ℝ =>
      (1 / (2 * v)) * ∑ i : Fin n, (x i - μ i) ^ 2 * f.pdf x) volume :=
    (gc_integrable_finset_sum Finset.univ fun i _ => hm2 i).const_mul _
  have h3 : Integrable g volume := integrable_shiftedGaussPdf (fun _ => hv)
  have hint_rhs := ((h1.add h2).add h3).sub f.integrable
  have hmono := integral_mono hf hint_rhs hpoint
  have hI2 : ∫ x : Fin n → ℝ, (1 / (2 * v)) * ∑ i : Fin n, (x i - μ i) ^ 2 * f.pdf x =
      (1 / (2 * v)) * ∑ i : Fin n, ∫ x : Fin n → ℝ, (x i - μ i) ^ 2 * f.pdf x := by
    rw [integral_const_mul, gc_integral_finset_sum Finset.univ fun i _ => hm2 i]
  change ∫ x : Fin n → ℝ, (if f.pdf x ≤ 0 then (0 : ℝ) else -f.pdf x * Real.log (f.pdf x)) ≤ _
  calc ∫ x : Fin n → ℝ, (if f.pdf x ≤ 0 then (0 : ℝ) else -f.pdf x * Real.log (f.pdf x))
      ≤ ∫ x : Fin n → ℝ, (((n : ℝ) / 2) * Real.log (2 * Real.pi * v) * f.pdf x +
          (1 / (2 * v)) * (∑ i : Fin n, (x i - μ i) ^ 2 * f.pdf x) + g x - f.pdf x) := hmono
    _ = ((n : ℝ) / 2) * Real.log (2 * Real.pi * v) +
        (1 / (2 * v)) * (∑ i : Fin n, ∫ x : Fin n → ℝ, (x i - μ i) ^ 2 * f.pdf x) := by
        have h12 : Integrable (fun x : Fin n → ℝ =>
            ((n : ℝ) / 2) * Real.log (2 * Real.pi * v) * f.pdf x +
            (1 / (2 * v)) * (∑ i : Fin n, (x i - μ i) ^ 2 * f.pdf x)) volume := h1.add h2
        have h123 : Integrable (fun x : Fin n → ℝ =>
            ((n : ℝ) / 2) * Real.log (2 * Real.pi * v) * f.pdf x +
            (1 / (2 * v)) * (∑ i : Fin n, (x i - μ i) ^ 2 * f.pdf x) + g x) volume := h12.add h3
        rw [integral_sub h123 f.integrable, integral_add h12 h3, integral_add h1 h2,
            integral_const_mul, f.integral_one, mul_one, hI2,
            integral_shiftedGaussPdf (fun _ => hv)]
        ring
    _ ≤ ((n : ℝ) / 2) * Real.log (2 * Real.pi * v) + (n : ℝ) / 2 := by
        have hsum_le : ∑ i : Fin n, ∫ x : Fin n → ℝ, (x i - μ i) ^ 2 * f.pdf x ≤ (n : ℝ) * v := by
          have hm := mul_le_mul_of_nonneg_left hvar hn_pos.le
          have hne : (n : ℝ) ≠ 0 := hn_pos.ne'
          field_simp [hne] at hm
          linarith
        have hdiv : (1 / (2 * v)) * ∑ i : Fin n, ∫ x : Fin n → ℝ, (x i - μ i) ^ 2 * f.pdf x ≤
            (n : ℝ) / 2 := by
          calc (1 / (2 * v)) * ∑ i : Fin n, ∫ x : Fin n → ℝ, (x i - μ i) ^ 2 * f.pdf x
              ≤ (1 / (2 * v)) * ((n : ℝ) * v) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
            _ = (n : ℝ) / 2 := by field_simp
        linarith
    _ = ((n : ℝ) / 2) * Real.log (2 * Real.pi * Real.exp 1 * v) := by
        have hpos : 0 < 2 * Real.pi * v := by positivity
        rw [show 2 * Real.pi * Real.exp 1 * v = (2 * Real.pi * v) * Real.exp 1 by ring,
            Real.log_mul (ne_of_gt hpos) (ne_of_gt (Real.exp_pos 1)), Real.log_exp]
        ring

/-! ### 2. Lemma 2 (`lem:gauss-mmse`): Gaussian Conditional-Variance Lower Bound -/

/-- **Lemma 2 (`lem:gauss-mmse`):**
Let `W ~ N(0, λ I_n)` (`λ > 0`, `n > 0`) and let `A` be a finite discrete random variable
with distribution `PA : ProbDist α` and conditional densities `f_a : Density n` having
finite differential entropies, finite second moments, conditional means `μ_a`, and normalized
conditional variances `v_a = (1/n) ∑_i ∫ (x_i - μ_{a,i})² f_a(x) dx > 0`.
Let `v_avg := ∑_a PA(a) v_a` and `I_bits := ((n/2) ln(2π e λ) - ∑_a PA(a) h(f_a)) / ln 2`.
Then:
1. `v_avg ≥ λ · 2^(-2 I_bits / n)`, and
2. if additionally `∑_a PA(a) ((1/n) ∑_i μ_{a,i}²) + v_avg = λ`, then
   `∑_a PA(a) ((1/n) ∑_i μ_{a,i}²) ≤ λ · (1 - 2^(-2 I_bits / n))`. -/
theorem gauss_mmse_lower_bound {α : Type*} [Fintype α] {n : ℕ} (hn : 0 < n)
    {lam : ℝ} (hlam : 0 < lam)
    (PA : ProbDist α) (f : α → Density n) (μ : α → Fin n → ℝ) (v : α → ℝ)
    (hf : ∀ a, 0 < PA.pmf a → HasFiniteDiffEntropy (f a))
    (hm2 : ∀ a, 0 < PA.pmf a → ∀ i : Fin n,
      Integrable (fun x : Fin n → ℝ => (x i - μ a i) ^ 2 * (f a).pdf x) volume)
    (hv_pos : ∀ a, 0 < PA.pmf a → 0 < v a)
    (hv_eq : ∀ a, 0 < PA.pmf a →
      (1 / (n : ℝ)) * ∑ i : Fin n, ∫ x : Fin n → ℝ, (x i - μ a i) ^ 2 * (f a).pdf x ≤ v a) :
    let v_avg := ∑ a : α, PA.pmf a * v a
    let I_bits := (((n : ℝ) / 2) * Real.log (2 * Real.pi * Real.exp 1 * lam) -
      ∑ a : α, PA.pmf a * diffEntropy (f a)) / Real.log 2
    lam * (2 : ℝ) ^ (-(2 * I_bits / (n : ℝ))) ≤ v_avg ∧
    (∀ μ_sq : ℝ, μ_sq + v_avg = lam → μ_sq ≤ lam * (1 - (2 : ℝ) ^ (-(2 * I_bits / (n : ℝ))))) := by
  dsimp only
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hln2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set v_avg := ∑ a : α, PA.pmf a * v a
  set h_cond := ∑ a : α, PA.pmf a * diffEntropy (f a)
  set I_bits := (((n : ℝ) / 2) * Real.log (2 * Real.pi * Real.exp 1 * lam) - h_cond) / Real.log 2
  have hv_avg_pos : 0 < v_avg := by
    have hex : ∃ a : α, 0 < PA.pmf a := by
      by_contra h; push Not at h
      have h0 : ∑ a : α, PA.pmf a = 0 :=
        Finset.sum_eq_zero fun a _ => le_antisymm (h a) (PA.nonneg a)
      linarith [PA.sum_one]
    obtain ⟨a₀, ha₀⟩ := hex
    exact lt_of_lt_of_le (mul_pos ha₀ (hv_pos a₀ ha₀))
      (Finset.single_le_sum (fun a _ => by
        by_cases ha : 0 < PA.pmf a
        · exact mul_nonneg ha.le (hv_pos a ha).le
        · have h0 : PA.pmf a = 0 := le_antisymm (not_lt.mp ha) (PA.nonneg a); simp [h0])
        (Finset.mem_univ a₀))
  -- Step 1: Gaussian max-entropy on each atom `a`
  have hcond_le1 : h_cond ≤ ((n : ℝ) / 2) * ∑ a : α, PA.pmf a *
      Real.log (2 * Real.pi * Real.exp 1 * v a) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    by_cases ha : 0 < PA.pmf a
    · have hmax := diffEntropy_le_gaussian_nd hn (f a) (hf a ha) (hv_pos a ha) (hm2 a ha) (hv_eq a ha)
      have := mul_le_mul_of_nonneg_left hmax ha.le
      linarith
    · have h0 : PA.pmf a = 0 := le_antisymm (not_lt.mp ha) (PA.nonneg a); simp [h0]
  -- Step 2: Jensen on concave `Real.log`
  have hjensen : ∑ a : α, PA.pmf a * Real.log (2 * Real.pi * Real.exp 1 * v a) ≤
      Real.log (2 * Real.pi * Real.exp 1 * v_avg) := by
    have hconst : ∑ a : α, PA.pmf a * (2 * Real.pi * Real.exp 1 * v a) =
        2 * Real.pi * Real.exp 1 * v_avg := by
      dsimp only [v_avg]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    -- Apply Jensen on the support `s = {a | 0 < PA.pmf a}`
    classical
    let s : Finset α := Finset.univ.filter (fun a => 0 < PA.pmf a)
    have hsum_s : ∑ a ∈ s, PA.pmf a = 1 := by
      rw [← PA.sum_one]
      exact Finset.sum_subset (Finset.subset_univ s) fun a _ ha => by
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ha
        exact le_antisymm ha (PA.nonneg a)
    have hL : ∑ a : α, PA.pmf a * Real.log (2 * Real.pi * Real.exp 1 * v a) =
        ∑ a ∈ s, PA.pmf a * Real.log (2 * Real.pi * Real.exp 1 * v a) :=
      (Finset.sum_subset (Finset.subset_univ s) fun a _ ha => by
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ha
        simp [le_antisymm ha (PA.nonneg a)]).symm
    have hle : ∑ a ∈ s, PA.pmf a * (Real.log (2 * Real.pi * Real.exp 1 * v a) -
        Real.log (2 * Real.pi * Real.exp 1 * v_avg)) ≤ 0 := by
      have hterm : ∀ a ∈ s, PA.pmf a * (Real.log (2 * Real.pi * Real.exp 1 * v a) -
          Real.log (2 * Real.pi * Real.exp 1 * v_avg)) ≤
          PA.pmf a * (v a / v_avg - 1) := by
        intro a ha
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        have hva : 0 < v a := hv_pos a ha
        have hratio : Real.log (2 * Real.pi * Real.exp 1 * v a) -
            Real.log (2 * Real.pi * Real.exp 1 * v_avg) = Real.log (v a / v_avg) := by
          rw [← Real.log_div (by positivity) (by positivity)]
          congr 1; field_simp
        rw [hratio]
        exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hva hv_avg_pos)) ha.le
      calc ∑ a ∈ s, PA.pmf a * (Real.log (2 * Real.pi * Real.exp 1 * v a) -
              Real.log (2 * Real.pi * Real.exp 1 * v_avg))
          ≤ ∑ a ∈ s, PA.pmf a * (v a / v_avg - 1) := Finset.sum_le_sum hterm
        _ = (∑ a ∈ s, PA.pmf a * v a) / v_avg - ∑ a ∈ s, PA.pmf a := by
            rw [Finset.sum_div, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun a _ => by ring
        _ = v_avg / v_avg - 1 := by
            have hvs : ∑ a ∈ s, PA.pmf a * v a = v_avg := by
              dsimp only [v_avg]
              exact Finset.sum_subset (Finset.subset_univ s) fun a _ ha => by
                simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ha
                simp [le_antisymm ha (PA.nonneg a)]
            rw [hvs, hsum_s]
        _ = 0 := by rw [div_self hv_avg_pos.ne', sub_self]
    have hsplit : ∑ a ∈ s, PA.pmf a * (Real.log (2 * Real.pi * Real.exp 1 * v a) -
        Real.log (2 * Real.pi * Real.exp 1 * v_avg)) =
        (∑ a ∈ s, PA.pmf a * Real.log (2 * Real.pi * Real.exp 1 * v a)) -
        Real.log (2 * Real.pi * Real.exp 1 * v_avg) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_s, one_mul]
    rw [hL]; linarith
  -- Step 3: Subtract from `h(W) = (n/2) ln(2π e λ)` and exponentiate
  have hcond_le : h_cond ≤ ((n : ℝ) / 2) * Real.log (2 * Real.pi * Real.exp 1 * v_avg) :=
    hcond_le1.trans (mul_le_mul_of_nonneg_left hjensen (by positivity))
  have hI_ge : ((n : ℝ) / 2) * Real.log (lam / v_avg) ≤ I_bits * Real.log 2 := by
    have hcancel : I_bits * Real.log 2 =
        ((n : ℝ) / 2) * Real.log (2 * Real.pi * Real.exp 1 * lam) - h_cond := by
      dsimp only [I_bits]; field_simp
    rw [hcancel]
    have hdiff : Real.log (lam / v_avg) =
        Real.log (2 * Real.pi * Real.exp 1 * lam) - Real.log (2 * Real.pi * Real.exp 1 * v_avg) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      congr 1; field_simp
    rw [hdiff]; linarith
  have hbound : lam * (2 : ℝ) ^ (-(2 * I_bits / (n : ℝ))) ≤ v_avg := by
    have hpow : (2 : ℝ) ^ (-(2 * I_bits / (n : ℝ))) = Real.exp (-(2 * I_bits * Real.log 2 / (n : ℝ))) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    rw [hpow]
    have hexp_le : -(2 * I_bits * Real.log 2 / (n : ℝ)) ≤ Real.log (v_avg / lam) := by
      rw [Real.log_div (ne_of_gt hv_avg_pos) (ne_of_gt hlam)]
      have h1 : Real.log (lam / v_avg) ≤ 2 * I_bits * Real.log 2 / (n : ℝ) := by
        rw [le_div_iff₀ hn_pos]; linarith
      rw [Real.log_div (ne_of_gt hlam) (ne_of_gt hv_avg_pos)] at h1
      linarith
    calc lam * Real.exp (-(2 * I_bits * Real.log 2 / (n : ℝ)))
        ≤ lam * Real.exp (Real.log (v_avg / lam)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) hlam.le
      _ = lam * (v_avg / lam) := by rw [Real.exp_log (div_pos hv_avg_pos hlam)]
      _ = v_avg := mul_div_cancel₀ _ (ne_of_gt hlam)
  exact ⟨hbound, fun μ_sq hsum => by linarith⟩

/-! ### 3. Reverse-KL Vector Gaussian Single-Letter Converse Bound (Theorem 3) -/

/-- The pure Gaussian reverse-KL single-letter bound from Theorem 3:
given `r_i, s_i ≥ 0`, `v_i > 0`, `λ_i > 0`, and conditional variance decomposition
`w_i = v_i * 2^(-2 s_i)`, `E[E[X_i|U]²] ≤ λ_i (1 - 2^(-2 r_i))`, `E[E[Y_i|U]²] = v_i (1 - 2^(-2 s_i))`,
we have:
1. `P_n ≥ ∑ φ₂(v_i / λ_i)` (from `h(Y) ≤ (1/2) ∑ ln(2π e v_i)`),
2. `S + P_n ≥ ∑ φ₂(v_i / λ_i) + ∑ s_i` (from `h(Y|U) ≤ (1/2) ∑ ln(2π e w_i)`),
3. `D_n ≥ ∑ (λ_i + v_i - 2 √(λ_i v_i (1 - 2^(-2 r_i)) (1 - 2^(-2 s_i))))`. -/
theorem gauss_rkl_converse_algebra {d : ℕ} {lam v w _r s : Fin d → ℝ}
    {S Pn _Dn hY hYU : ℝ}
    (hlam : ∀ i, 0 < lam i) (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i)
    (hs_eq : ∀ i, s i = (1 / 2 : ℝ) * log2 (v i / w i))
    (hY_le : hY ≤ (1 / 2 : ℝ) * ∑ i : Fin d, Real.log (2 * Real.pi * Real.exp 1 * v i))
    (hYU_le : hYU ≤ (1 / 2 : ℝ) * ∑ i : Fin d, Real.log (2 * Real.pi * Real.exp 1 * w i))
    (hKL_eq : (-hY + ∑ i : Fin d, ((1 / 2 : ℝ) * Real.log (2 * Real.pi * lam i) + v i / (2 * lam i))) /
      Real.log 2 ≤ Pn)
    (hKL_cond : (-hYU + ∑ i : Fin d, ((1 / 2 : ℝ) * Real.log (2 * Real.pi * lam i) + v i / (2 * lam i))) /
      Real.log 2 ≤ S + Pn) :
    (∑ i : Fin d, phi2 (v i / lam i)) + max ((∑ i : Fin d, s i) - S) 0 ≤ Pn := by
  have hln2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hphi_eq : (-(1 / 2 : ℝ) * (∑ i : Fin d, Real.log (2 * Real.pi * Real.exp 1 * v i)) +
      ∑ i : Fin d, ((1 / 2 : ℝ) * Real.log (2 * Real.pi * lam i) + v i / (2 * lam i))) / Real.log 2 =
      ∑ i : Fin d, phi2 (v i / lam i) := by
    rw [show -(1 / 2 : ℝ) * ∑ i : Fin d, Real.log (2 * Real.pi * Real.exp 1 * v i) =
        ∑ i : Fin d, -(1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * v i) from Finset.mul_sum _ _ _,
      ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold phi2
    have hli := hlam i; have hvi := hv i
    rw [show 2 * Real.pi * Real.exp 1 * v i = (2 * Real.pi * v i) * Real.exp 1 by ring,
        Real.log_mul (by positivity) (ne_of_gt (Real.exp_pos 1)), Real.log_exp,
        Real.log_div (ne_of_gt hvi) (ne_of_gt hli),
        Real.log_mul (by positivity) (ne_of_gt hvi),
        Real.log_mul (by positivity) (ne_of_gt hli)]
    field_simp; ring
  have hcond_eq : (-(1 / 2 : ℝ) * (∑ i : Fin d, Real.log (2 * Real.pi * Real.exp 1 * w i)) +
      ∑ i : Fin d, ((1 / 2 : ℝ) * Real.log (2 * Real.pi * lam i) + v i / (2 * lam i))) / Real.log 2 =
      (∑ i : Fin d, phi2 (v i / lam i)) + ∑ i : Fin d, s i := by
    have hs_sum : ∑ i : Fin d, s i =
        ((1 / 2 : ℝ) * ∑ i : Fin d, Real.log (2 * Real.pi * Real.exp 1 * v i) -
         (1 / 2 : ℝ) * ∑ i : Fin d, Real.log (2 * Real.pi * Real.exp 1 * w i)) / Real.log 2 := by
      rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hs_eq i]; unfold log2
      have hvi := hv i; have hwi := hw i
      rw [← Real.log_div (by positivity) (by positivity)]
      have hdiv : 2 * Real.pi * Real.exp 1 * v i / (2 * Real.pi * Real.exp 1 * w i) = v i / w i := by
        field_simp
      rw [hdiv]; ring
    rw [hs_sum, ← hphi_eq]
    ring
  have h1 : ∑ i : Fin d, phi2 (v i / lam i) ≤ Pn := by
    rw [← hphi_eq]
    exact (div_le_div_of_nonneg_right (by linarith) hln2_pos.le).trans hKL_eq
  have h2 : (∑ i : Fin d, phi2 (v i / lam i)) + ∑ i : Fin d, s i ≤ S + Pn := by
    rw [← hcond_eq]
    exact (div_le_div_of_nonneg_right (by linarith) hln2_pos.le).trans hKL_cond
  rcases le_total ((∑ i : Fin d, s i) - S) 0 with h | h
  · rw [max_eq_right h, add_zero]; exact h1
  · rw [max_eq_left h]; linarith

end InfoTheory.PaperProofs.RdpLimitedCommonRandomness
