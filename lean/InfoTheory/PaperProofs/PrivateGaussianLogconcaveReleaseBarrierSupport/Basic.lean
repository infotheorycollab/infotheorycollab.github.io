import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Core Definitions for Private Gaussian Mean Estimation Under Log-Concave Perturbation

Defines the Euclidean vector/matrix conventions, two-sided `(ε, δ)`-indistinguishability,
differential privacy, non-degenerate isotropic spherically symmetric log-concave laws,
public-seed log-concave perturbation mechanisms, parameter affine equivariance,
and uniform `(2/3, α)`-Mahalanobis accuracy.
-/

open scoped BigOperators NNReal Real Matrix MatrixOrder
open MeasureTheory ProbabilityTheory

namespace InfoTheory.PaperProofs.PrivateGaussianLogconcaveReleaseBarrier

/-- `d`-dimensional Euclidean vectors. -/
abbrev Vec (d : ℕ) := Fin d → ℝ

/-- `d × d` real matrices. -/
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

/-- Squared Euclidean norm `‖x‖₂²`. -/
def euclidNormSq {d : ℕ} (x : Vec d) : ℝ :=
  ∑ i : Fin d, (x i) ^ 2

/-- Euclidean norm `‖x‖₂`. -/
noncomputable def euclidNorm {d : ℕ} (x : Vec d) : ℝ :=
  Real.sqrt (euclidNormSq x)

/-- Standard inner product `xᵀ y`. -/
def dot {d : ℕ} (x y : Vec d) : ℝ :=
  ∑ i : Fin d, x i * y i

lemma euclidNormSq_nonneg {d : ℕ} (x : Vec d) : 0 ≤ euclidNormSq x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma euclidNorm_nonneg {d : ℕ} (x : Vec d) : 0 ≤ euclidNorm x :=
  Real.sqrt_nonneg _

lemma euclidNorm_sq {d : ℕ} (x : Vec d) : (euclidNorm x) ^ 2 = euclidNormSq x :=
  Real.sq_sqrt (euclidNormSq_nonneg x)

lemma dot_self {d : ℕ} (x : Vec d) : dot x x = euclidNormSq x := by
  simp [dot, euclidNormSq, sq]

lemma dot_comm {d : ℕ} (x y : Vec d) : dot x y = dot y x := by
  simp [dot, mul_comm]

lemma dot_add_left {d : ℕ} (x y z : Vec d) : dot (x + y) z = dot x z + dot y z := by
  simp [dot, add_mul, Finset.sum_add_distrib]

lemma dot_add_right {d : ℕ} (x y z : Vec d) : dot x (y + z) = dot x y + dot x z := by
  simp [dot, mul_add, Finset.sum_add_distrib]

lemma dot_sub_left {d : ℕ} (x y z : Vec d) : dot (x - y) z = dot x z - dot y z := by
  simp [dot, sub_mul, Finset.sum_sub_distrib]

lemma dot_sub_right {d : ℕ} (x y z : Vec d) : dot x (y - z) = dot x y - dot x z := by
  simp [dot, mul_sub, Finset.sum_sub_distrib]

lemma dot_smul_left {d : ℕ} (c : ℝ) (x y : Vec d) : dot (c • x) y = c * dot x y := by
  simp [dot, Finset.mul_sum, mul_assoc]

lemma dot_smul_right {d : ℕ} (c : ℝ) (x y : Vec d) : dot x (c • y) = c * dot x y := by
  rw [dot_comm, dot_smul_left, dot_comm]

lemma dot_neg_left {d : ℕ} (x y : Vec d) : dot (-x) y = -dot x y := by
  simp [dot, Finset.sum_neg_distrib]

lemma dot_mulVec_transpose {d : ℕ} (A : Mat d) (x y : Vec d) :
    dot (A.mulVec x) y = dot x (Aᵀ.mulVec y) := by
  simp only [dot, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma dot_mulVec_eq_dotProduct {d : ℕ} (x y : Vec d) : dot x y = dotProduct x y := rfl

lemma euclidNormSq_eq_zero_iff {d : ℕ} (x : Vec d) : euclidNormSq x = 0 ↔ x = 0 := by
  constructor
  · intro h
    ext i
    have hi : (x i) ^ 2 = 0 := by
      have hle : (x i) ^ 2 ≤ euclidNormSq x :=
        Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
      linarith [sq_nonneg (x i)]
    exact sq_eq_zero_iff.mp hi
  · rintro rfl
    simp [euclidNormSq]

lemma euclidNorm_eq_zero_iff {d : ℕ} (x : Vec d) : euclidNorm x = 0 ↔ x = 0 := by
  rw [euclidNorm, Real.sqrt_eq_zero (euclidNormSq_nonneg x), euclidNormSq_eq_zero_iff]

lemma cauchy_schwarz_dot {d : ℕ} (x y : Vec d) :
    |dot x y| ≤ euclidNorm x * euclidNorm y := by
  have hsq : (dot x y) ^ 2 ≤ euclidNormSq x * euclidNormSq y := by
    simpa [dot, euclidNormSq] using
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y)
  have h1 : |dot x y| ^ 2 ≤ (euclidNorm x * euclidNorm y) ^ 2 := by
    rw [sq_abs, mul_pow, euclidNorm_sq, euclidNorm_sq]
    exact hsq
  nlinarith [abs_nonneg (dot x y), mul_nonneg (euclidNorm_nonneg x) (euclidNorm_nonneg y)]

lemma euclidNorm_add_le {d : ℕ} (x y : Vec d) :
    euclidNorm (x + y) ≤ euclidNorm x + euclidNorm y := by
  have hsq : euclidNormSq (x + y) ≤ (euclidNorm x + euclidNorm y) ^ 2 := by
    have h1 : euclidNormSq (x + y) = euclidNormSq x + 2 * dot x y + euclidNormSq y := by
      simp only [euclidNormSq, dot, Pi.add_apply]
      have : ∀ i : Fin d, (x i + y i) ^ 2 = (x i) ^ 2 + 2 * (x i * y i) + (y i) ^ 2 := fun i => by ring
      simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hcs := cauchy_schwarz_dot x y
    have hle : dot x y ≤ euclidNorm x * euclidNorm y := (abs_le.mp hcs).2
    rw [h1]
    nlinarith [euclidNorm_sq x, euclidNorm_sq y]
  have h2 : (euclidNorm (x + y)) ^ 2 ≤ (euclidNorm x + euclidNorm y) ^ 2 := by
    rw [euclidNorm_sq]; exact hsq
  nlinarith [euclidNorm_nonneg (x + y), euclidNorm_nonneg x, euclidNorm_nonneg y]

lemma euclidNorm_smul {d : ℕ} (c : ℝ) (x : Vec d) :
    euclidNorm (c • x) = |c| * euclidNorm x := by
  rw [euclidNorm, euclidNorm]
  have h : euclidNormSq (c • x) = c ^ 2 * euclidNormSq x := by
    simp only [euclidNormSq, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma euclidNorm_neg {d : ℕ} (x : Vec d) : euclidNorm (-x) = euclidNorm x := by
  have : -x = (-1 : ℝ) • x := by ext i; simp
  rw [this, euclidNorm_smul]; simp

/-- Orthogonal matrices `O(d)`. -/
def IsOrthogonal {d : ℕ} (U : Mat d) : Prop :=
  Uᵀ * U = 1

/-- Positive semidefinite symmetric `d × d` matrices `𝕊₊ᵈ`. -/
abbrev IsPSD {d : ℕ} (V : Mat d) : Prop :=
  V.PosSemidef

/-- Positive definite symmetric `d × d` matrices `𝕊₊₊ᵈ`. -/
abbrev IsPD {d : ℕ} (V : Mat d) : Prop :=
  V.PosDef

/-- Standard basis vector `e_i` in `ℝᵈ`. -/
def stdBasis {d : ℕ} (i : Fin d) : Vec d :=
  fun j => if j = i then 1 else 0

/-- First coordinate projection `e₁ᵀ x` (for `d ≥ 1`). -/
def coord0 {d : ℕ} [NeZero d] (x : Vec d) : ℝ :=
  x ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩

/-- Two probability measures are two-sided `(ε, δ)`-indistinguishable. -/
def TwoSidedIndist {α : Type*} [MeasurableSpace α] (ε δ : ℝ) (μ ν : Measure α) : Prop :=
  ∀ E : Set α, MeasurableSet E →
    μ.real E ≤ Real.exp ε * ν.real E + δ ∧ ν.real E ≤ Real.exp ε * μ.real E + δ

/-- Two datasets of size `n` in `ℝᵈ` are neighboring if they differ in at most one entry. -/
def Neighboring {n d : ℕ} (D D' : Fin n → Vec d) : Prop :=
  ∃ i : Fin n, ∀ j : Fin n, j ≠ i → D j = D' j

lemma Neighboring.symm {n d : ℕ} {D D' : Fin n → Vec d} (h : Neighboring D D') :
    Neighboring D' D := by
  rcases h with ⟨i, hi⟩
  exact ⟨i, fun j hj => (hi j hj).symm⟩

/-- `(ε, δ)`-differential privacy for a family of output distributions. -/
def IsDP {n d : ℕ} {α : Type*} [MeasurableSpace α] (ε δ : ℝ)
    (M : (Fin n → Vec d) → Measure α) : Prop :=
  ∀ D D' : Fin n → Vec d, Neighboring D D' →
    ∀ E : Set α, MeasurableSet E → (M D).real E ≤ Real.exp ε * (M D').real E + δ

/-- Log-concavity of a probability measure on `ℝᵈ` (Brunn–Minkowski / Borell form). -/
def IsLogConcaveMeasure {d : ℕ} (μ : Measure (Vec d)) : Prop :=
  ∀ A B C : Set (Vec d), MeasurableSet A → MeasurableSet B → MeasurableSet C →
    ∀ ⦃lam : ℝ⦄, 0 < lam → lam < 1 →
      (∀ x ∈ A, ∀ y ∈ B, lam • x + (1 - lam) • y ∈ C) →
      (μ.real A) ^ lam * (μ.real B) ^ (1 - lam) ≤ μ.real C

/-- Spherical symmetry of a measure on `ℝᵈ`: invariant under `O(d)`. -/
def IsSphericallySymmetric {d : ℕ} (μ : Measure (Vec d)) : Prop :=
  ∀ U : Mat d, IsOrthogonal U → Measure.map (fun x => U.mulVec x) μ = μ

/-- Isotropy of a probability measure on `ℝᵈ`: mean `0` and covariance `I_d`. -/
def IsIsotropic {d : ℕ} (μ : Measure (Vec d)) : Prop :=
  IsProbabilityMeasure μ ∧
  (∀ i : Fin d, Integrable (fun x : Vec d => x i) μ ∧ ∫ x, x i ∂μ = 0) ∧
  (∀ i j : Fin d, Integrable (fun x : Vec d => x i * x j) μ ∧
    ∫ x, x i * x j ∂μ = if i = j then 1 else 0)

/-- Non-degeneracy: `μ` is absolutely continuous with respect to Lebesgue measure `volume`
(so all hyperplanes and singletons have measure `0`). -/
def IsNonDegenerate {d : ℕ} (μ : Measure (Vec d)) : Prop :=
  μ ≪ volume

/-- Standard Gaussian `𝓝(0, I_d)` on `ℝᵈ`. -/
noncomputable def stdGaussian (d : ℕ) : Measure (Vec d) :=
  Measure.pi fun _ : Fin d => ProbabilityTheory.gaussianReal 0 1

instance stdGaussian_isProbabilityMeasure (d : ℕ) : IsProbabilityMeasure (stdGaussian d) := by
  unfold stdGaussian
  infer_instance

/-- Multivariate Gaussian `𝓝(μ, T Tᵀ)` via affine pushforward of `𝓝(0, I_d)`. -/
noncomputable def gaussianMeasure {d : ℕ} (μ : Vec d) (T : Mat d) : Measure (Vec d) :=
  Measure.map (fun z : Vec d => μ + T.mulVec z) (stdGaussian d)

/-- `n` i.i.d. draws from `𝓝(μ, T Tᵀ)`. -/
noncomputable def gaussianSampleMeasure (n d : ℕ) (μ : Vec d) (T : Mat d) :
    Measure (Fin n → Vec d) :=
  Measure.pi fun _ : Fin n => gaussianMeasure μ T

/-- Affine action on a dataset `AD + a = (Ax₁ + a, ..., Axₙ + a)`. -/
def affineDataset {n d : ℕ} (A : Mat d) (a : Vec d) (D : Fin n → Vec d) : Fin n → Vec d :=
  fun i => A.mulVec (D i) + a

/-- Output space `𝒴 = ℝᵈ ∪ {⊥}` represented as `Vec d ⊕ Unit` (`Sum.inl y` = `y`, `Sum.inr ()` = `⊥`). -/
abbrev ReleaseOut (d : ℕ) := Vec d ⊕ Unit

/-- Affine action on `ReleaseOut d` with `A ⊥ + a = ⊥`. -/
def affineReleaseOut {d : ℕ} (A : Mat d) (a : Vec d) : ReleaseOut d → ReleaseOut d
  | Sum.inl y => Sum.inl (A.mulVec y + a)
  | Sum.inr () => Sum.inr ()

/-- Conditional release measure on `ReleaseOut d` (`Sum.inr () = ⊥`, `Sum.inl y = y`)
given pass probability `p ∈ [0, 1]`, center `b`, PSD covariance `V`,
scale law `S_law` on `ℝ`, and noise law `L_law` on `ℝᵈ`. -/
noncomputable def releaseMeasure {d : ℕ}
    (p : ℝ) (b : Vec d) (V : Mat d)
    (S_law : Measure ℝ) (L_law : Measure (Vec d)) : Measure (ReleaseOut d) :=
  ENNReal.ofReal (1 - p) • Measure.dirac (Sum.inr ()) +
  ENNReal.ofReal p • Measure.map
    (fun sx : ℝ × Vec d => Sum.inl (b + sx.1 • ((CFC.sqrt V).mulVec sx.2)))
    (S_law.prod L_law)

/-- Uniform `(2/3, α)`-Mahalanobis accuracy of a mechanism family `M : (Fin n → Vec d) → Measure (ReleaseOut d)`. -/
def HasMahalanobisAccuracy {n d : ℕ} (α : ℝ)
    (M : (Fin n → Vec d) → Measure (ReleaseOut d)) : Prop :=
  ∀ (μ : Vec d) (T : Mat d), IsUnit T.det →
    (2 / 3 : ℝ) ≤ ∫ D, (M D).real {y | ∃ v : Vec d, y = Sum.inl v ∧
      euclidNorm (T⁻¹.mulVec (v - μ)) ≤ α} ∂(gaussianSampleMeasure n d μ T)

/-- Matrix-vector multiplication `x ↦ M *ᵥ x` is measurable. -/
lemma measurable_mulVec {d : ℕ} (M : Mat d) : Measurable (fun x : Vec d => M.mulVec x) := by
  refine measurable_pi_iff.mpr fun i => ?_
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum _ fun j _ => measurable_const.mul (measurable_pi_apply j)

/-- Scaling change of variables for Lebesgue `lintegral` on `ℝ`:
for `a > 0` and measurable `f : ℝ → ℝ≥0∞`,
`∫⁻ x, f x ∂volume = ENNReal.ofReal a * ∫⁻ x, f (a * x) ∂volume`. -/
lemma real_lintegral_eq_mul_comp_mul_left {a : ℝ} (ha : 0 < a) (f : ℝ → ENNReal)
    (hf : Measurable f) :
    (∫⁻ x : ℝ, f x ∂volume) = ENNReal.ofReal a * ∫⁻ x : ℝ, f (a * x) ∂volume := by
  have hsmul : ENNReal.ofReal |a| • Measure.map (a * ·) (volume : Measure ℝ) = volume :=
    Real.smul_map_volume_mul_left ha.ne'
  conv_lhs => rw [← hsmul]
  rw [lintegral_smul_measure, abs_of_pos ha, smul_eq_mul,
      lintegral_map hf (measurable_const_mul a)]

end InfoTheory.PaperProofs.PrivateGaussianLogconcaveReleaseBarrier
