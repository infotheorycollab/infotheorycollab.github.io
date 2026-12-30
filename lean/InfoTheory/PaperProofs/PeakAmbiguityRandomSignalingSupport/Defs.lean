import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Core Definitions for Peak Ambiguity of Random Communication Signals

This module defines the symbol constellation model (`SymbolLaw`), the three ambiguity
search geometries (`SearchKind`: periodic ranging, aperiodic ranging, joint periodic),
the shift matrices `W_z`, the worst-case power cap feasibility predicate, and the
explicit Gaussian comparison fields `Z`, `R`, and `Z₁` on a product standard Gaussian
probability space.
-/

noncomputable section

open scoped BigOperators Matrix ComplexConjugate
open MeasureTheory ProbabilityTheory

namespace InfoTheory.PaperProofs.PeakAmbiguityRandomSignaling

/-! ### 1. Symbol Constellation Law -/

/-- A fixed finite complex constellation law with quarter-turn symmetry, no zero symbol,
unit mean power, and symbol-energy variance `v = E[|s|⁴] - 1 ∈ [0, 1]`. -/
structure SymbolLaw where
  supp : Finset ℂ
  weight : ℂ → ℝ
  weight_nonneg : ∀ c, 0 ≤ weight c
  weight_eq_zero_of_notMem : ∀ c, c ∉ supp → weight c = 0
  weight_pos_of_mem : ∀ c ∈ supp, 0 < weight c
  sum_weight : ∑ c ∈ supp, weight c = 1
  quarter_turn : ∀ c, weight (Complex.I * c) = weight c
  zero_notMem : (0 : ℂ) ∉ supp
  unit_power : ∑ c ∈ supp, weight c * ‖c‖ ^ 2 = 1
  fourth_moment_le_two : ∑ c ∈ supp, weight c * ‖c‖ ^ 4 ≤ 2

namespace SymbolLaw

variable (μ : SymbolLaw)

/-- Symbol-energy variance `v = E[|s|⁴] - 1`. -/
def energyVar : ℝ := (∑ c ∈ μ.supp, μ.weight c * ‖c‖ ^ 4) - 1

lemma supp_nonempty : μ.supp.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have := μ.sum_weight
  rw [h, Finset.sum_empty] at this
  norm_num at this

/-- Smallest symbol modulus `a = min_{c ∈ supp} |c|`. -/
def minModulus : ℝ := μ.supp.inf' μ.supp_nonempty (fun c => ‖c‖)

/-- Largest symbol modulus `b = max_{c ∈ supp} |c|`. -/
def maxModulus : ℝ := μ.supp.sup' μ.supp_nonempty (fun c => ‖c‖)

lemma minModulus_pos : 0 < μ.minModulus := by
  unfold minModulus
  rw [Finset.lt_inf'_iff]
  intro c hc
  exact norm_pos_iff.mpr (fun h0 => μ.zero_notMem (h0 ▸ hc))

lemma minModulus_le_norm {c : ℂ} (hc : c ∈ μ.supp) : μ.minModulus ≤ ‖c‖ :=
  Finset.inf'_le (fun c => ‖c‖) hc

lemma norm_le_maxModulus {c : ℂ} (hc : c ∈ μ.supp) : ‖c‖ ≤ μ.maxModulus :=
  Finset.le_sup' (fun c => ‖c‖) hc

lemma maxModulus_pos : 0 < μ.maxModulus := by
  obtain ⟨c, hc⟩ := μ.supp_nonempty
  exact lt_of_lt_of_le μ.minModulus_pos ((μ.minModulus_le_norm hc).trans (μ.norm_le_maxModulus hc))

lemma energyVar_le_one : μ.energyVar ≤ 1 := by
  unfold energyVar
  linarith [μ.fourth_moment_le_two]

lemma energyVar_nonneg : 0 ≤ μ.energyVar := by
  unfold energyVar
  have hsq : 0 ≤ ∑ c ∈ μ.supp, μ.weight c * (‖c‖ ^ 2 - 1) ^ 2 :=
    Finset.sum_nonneg fun c _ => mul_nonneg (μ.weight_nonneg c) (sq_nonneg _)
  have hexp :
      ∑ c ∈ μ.supp, μ.weight c * (‖c‖ ^ 2 - 1) ^ 2 =
        (∑ c ∈ μ.supp, μ.weight c * ‖c‖ ^ 4) - 2 * (∑ c ∈ μ.supp, μ.weight c * ‖c‖ ^ 2) +
          ∑ c ∈ μ.supp, μ.weight c := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  rw [hexp, μ.unit_power, μ.sum_weight] at hsq
  linarith

lemma mem_supp_of_quarter_turn {c : ℂ} (hc : c ∈ μ.supp) : Complex.I * c ∈ μ.supp := by
  by_contra hnot
  have h0 : μ.weight (Complex.I * c) = 0 := μ.weight_eq_zero_of_notMem _ hnot
  rw [μ.quarter_turn] at h0
  exact ne_of_gt (μ.weight_pos_of_mem c hc) h0

lemma sum_quarter_turn_invariant {E : Type*} [AddCommMonoid E] (f : ℂ → E) :
    ∑ c ∈ μ.supp, f (Complex.I * c) = ∑ c ∈ μ.supp, f c := by
  refine Finset.sum_bij (fun c _ => Complex.I * c) ?_ ?_ ?_ ?_
  · intro c hc
    exact μ.mem_supp_of_quarter_turn hc
  · intro c₁ _ c₂ _ h
    have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    exact mul_left_cancel₀ hI h
  · intro c hc
    refine ⟨-Complex.I * c, ?_, ?_⟩
    · have h1 := μ.mem_supp_of_quarter_turn hc
      have h2 := μ.mem_supp_of_quarter_turn h1
      have h3 := μ.mem_supp_of_quarter_turn h2
      have heq : Complex.I * (Complex.I * (Complex.I * c)) = -Complex.I * c := by
        calc Complex.I * (Complex.I * (Complex.I * c))
            = (Complex.I * Complex.I) * (Complex.I * c) := by ring
          _ = (-1) * (Complex.I * c) := by rw [Complex.I_mul_I]
          _ = -Complex.I * c := by ring
      rwa [heq] at h3
    · calc Complex.I * (-Complex.I * c) = -(Complex.I * Complex.I) * c := by ring
        _ = -(-1) * c := by rw [Complex.I_mul_I]
        _ = c := by ring
  · intro _ _
    rfl

lemma expect_sym_zero : ∑ c ∈ μ.supp, (μ.weight c : ℂ) * c = 0 := by
  have h := μ.sum_quarter_turn_invariant (fun c => (μ.weight c : ℂ) * c)
  have h1 : ∑ c ∈ μ.supp, (μ.weight (Complex.I * c) : ℂ) * (Complex.I * c) =
      Complex.I * ∑ c ∈ μ.supp, (μ.weight c : ℂ) * c := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [μ.quarter_turn]
    ring
  rw [h1] at h
  have h2 : (Complex.I - 1) * ∑ c ∈ μ.supp, (μ.weight c : ℂ) * c = 0 := by
    linear_combination h
  have hI1 : (Complex.I : ℂ) - 1 ≠ 0 := by
    intro hc
    have := congr_arg Complex.im hc
    simp at this
  exact (mul_eq_zero.mp h2).resolve_left hI1

lemma expect_sq_zero : ∑ c ∈ μ.supp, (μ.weight c : ℂ) * c ^ 2 = 0 := by
  have h := μ.sum_quarter_turn_invariant (fun c => (μ.weight c : ℂ) * c ^ 2)
  have h1 : ∑ c ∈ μ.supp, (μ.weight (Complex.I * c) : ℂ) * (Complex.I * c) ^ 2 =
      -(∑ c ∈ μ.supp, (μ.weight c : ℂ) * c ^ 2) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [μ.quarter_turn, mul_pow, Complex.I_sq]
    ring
  rw [h1] at h
  have h2 : (2 : ℂ) * ∑ c ∈ μ.supp, (μ.weight c : ℂ) * c ^ 2 = 0 := by
    linear_combination -h
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

lemma expect_cube_norm_zero :
    ∑ c ∈ μ.supp, (μ.weight c : ℂ) * c * (‖c‖ ^ 2 : ℂ) = 0 := by
  have h := μ.sum_quarter_turn_invariant (fun c => (μ.weight c : ℂ) * c * (‖c‖ ^ 2 : ℂ))
  have h1 : ∑ c ∈ μ.supp, (μ.weight (Complex.I * c) : ℂ) * (Complex.I * c) *
      (‖Complex.I * c‖ ^ 2 : ℂ) =
      Complex.I * ∑ c ∈ μ.supp, (μ.weight c : ℂ) * c * (‖c‖ ^ 2 : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [μ.quarter_turn, norm_mul, Complex.norm_I, one_mul]
    ring
  rw [h1] at h
  have h2 : (Complex.I - 1) * ∑ c ∈ μ.supp, (μ.weight c : ℂ) * c * (‖c‖ ^ 2 : ℂ) = 0 := by
    linear_combination h
  have hI1 : (Complex.I : ℂ) - 1 ≠ 0 := by
    intro hc
    have := congr_arg Complex.im hc
    simp at this
  exact (mul_eq_zero.mp h2).resolve_left hI1

lemma expect_re_zero : ∑ c ∈ μ.supp, μ.weight c * c.re = 0 := by
  have h := congr_arg Complex.re μ.expect_sym_zero
  rw [Complex.re_sum, Complex.zero_re] at h
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [Complex.mul_re]

lemma expect_im_zero : ∑ c ∈ μ.supp, μ.weight c * c.im = 0 := by
  have h := congr_arg Complex.im μ.expect_sym_zero
  rw [Complex.im_sum, Complex.zero_im] at h
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [Complex.mul_im]

lemma expect_re_sq : ∑ c ∈ μ.supp, μ.weight c * c.re ^ 2 = 1 / 2 := by
  have hsq_re := congr_arg Complex.re μ.expect_sq_zero
  rw [Complex.re_sum, Complex.zero_re] at hsq_re
  have hnorm : ∑ c ∈ μ.supp, μ.weight c * (c.re ^ 2 + c.im ^ 2) = 1 := by
    have := μ.unit_power
    refine Eq.trans ?_ this
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 1
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hdiff : ∑ c ∈ μ.supp, μ.weight c * (c.re ^ 2 - c.im ^ 2) = 0 := by
    refine Eq.trans ?_ hsq_re
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [sq, Complex.mul_re]
  have hadd : ∑ c ∈ μ.supp, μ.weight c * (c.re ^ 2 + c.im ^ 2) +
      ∑ c ∈ μ.supp, μ.weight c * (c.re ^ 2 - c.im ^ 2) =
      2 * ∑ c ∈ μ.supp, μ.weight c * c.re ^ 2 := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  linarith

lemma expect_im_sq : ∑ c ∈ μ.supp, μ.weight c * c.im ^ 2 = 1 / 2 := by
  have hnorm : ∑ c ∈ μ.supp, μ.weight c * (c.re ^ 2 + c.im ^ 2) = 1 := by
    have := μ.unit_power
    refine Eq.trans ?_ this
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 1
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hsplit : ∑ c ∈ μ.supp, μ.weight c * (c.re ^ 2 + c.im ^ 2) =
      ∑ c ∈ μ.supp, μ.weight c * c.re ^ 2 + ∑ c ∈ μ.supp, μ.weight c * c.im ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  linarith [μ.expect_re_sq]

lemma expect_re_im_zero : ∑ c ∈ μ.supp, μ.weight c * (c.re * c.im) = 0 := by
  have hsq_im := congr_arg Complex.im μ.expect_sq_zero
  rw [Complex.im_sum, Complex.zero_im] at hsq_im
  have h2 : 2 * ∑ c ∈ μ.supp, μ.weight c * (c.re * c.im) = 0 := by
    rw [Finset.mul_sum]
    refine Eq.trans ?_ hsq_im
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [sq, Complex.mul_im]
    ring
  linarith

lemma expect_re_energy_zero : ∑ c ∈ μ.supp, μ.weight c * (c.re * (‖c‖ ^ 2 - 1)) = 0 := by
  have h3 := congr_arg Complex.re μ.expect_cube_norm_zero
  rw [Complex.re_sum, Complex.zero_re] at h3
  have h3' : ∑ c ∈ μ.supp, μ.weight c * (c.re * ‖c‖ ^ 2) = 0 := by
    refine Eq.trans ?_ h3
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Complex.ofReal_pow, Complex.mul_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hsub : ∑ c ∈ μ.supp, μ.weight c * (c.re * (‖c‖ ^ 2 - 1)) =
      ∑ c ∈ μ.supp, μ.weight c * (c.re * ‖c‖ ^ 2) - ∑ c ∈ μ.supp, μ.weight c * c.re := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  rw [hsub, h3', μ.expect_re_zero, sub_zero]

lemma expect_im_energy_zero : ∑ c ∈ μ.supp, μ.weight c * (c.im * (‖c‖ ^ 2 - 1)) = 0 := by
  have h3 := congr_arg Complex.im μ.expect_cube_norm_zero
  rw [Complex.im_sum, Complex.zero_im] at h3
  have h3' : ∑ c ∈ μ.supp, μ.weight c * (c.im * ‖c‖ ^ 2) = 0 := by
    refine Eq.trans ?_ h3
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Complex.ofReal_pow, Complex.mul_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hsub : ∑ c ∈ μ.supp, μ.weight c * (c.im * (‖c‖ ^ 2 - 1)) =
      ∑ c ∈ μ.supp, μ.weight c * (c.im * ‖c‖ ^ 2) - ∑ c ∈ μ.supp, μ.weight c * c.im := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  rw [hsub, h3', μ.expect_im_zero, sub_zero]

/-- Probability measure on `ℂ` associated with `μ`. -/
def toMeasure : Measure ℂ :=
  Measure.sum fun c : μ.supp => ENNReal.ofReal (μ.weight c) • Measure.dirac (c : ℂ)

instance : IsProbabilityMeasure μ.toMeasure := by
  refine ⟨?_⟩
  unfold toMeasure
  rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one, Finset.univ_eq_attach]
  rw [Finset.sum_attach (s := μ.supp) (f := fun c => ENNReal.ofReal (μ.weight c))]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun c _ => μ.weight_nonneg c), μ.sum_weight,
    ENNReal.ofReal_one]

/-- Product measure on payloads `Fin N → ℂ` for i.i.d. draws from `μ`. -/
def payloadMeasure (N : ℕ) : Measure (Fin N → ℂ) :=
  Measure.pi (fun _ : Fin N => μ.toMeasure)

instance (N : ℕ) : IsProbabilityMeasure (μ.payloadMeasure N) := by
  unfold payloadMeasure
  infer_instance

/-- Finite support of payloads `Fin N → ℂ`. -/
def payloadSupp (N : ℕ) : Finset (Fin N → ℂ) :=
  Fintype.piFinset (fun _ : Fin N => μ.supp)

/-- Joint weight of a payload `s : Fin N → ℂ`. -/
def payloadWeight (N : ℕ) (s : Fin N → ℂ) : ℝ :=
  ∏ i : Fin N, μ.weight (s i)

lemma payloadWeight_nonneg (N : ℕ) (s : Fin N → ℂ) : 0 ≤ μ.payloadWeight N s :=
  Finset.prod_nonneg fun i _ => μ.weight_nonneg (s i)

lemma sum_payloadWeight (N : ℕ) : ∑ s ∈ μ.payloadSupp N, μ.payloadWeight N s = 1 := by
  unfold payloadSupp payloadWeight
  rw [← Finset.prod_univ_sum]
  simp [μ.sum_weight]

lemma integral_toMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : ℂ → E) :
    ∫ c, f c ∂μ.toMeasure = ∑ c ∈ μ.supp, μ.weight c • f c := by
  unfold toMeasure
  have hint : Integrable f
      (Measure.sum fun c : μ.supp => ENNReal.ofReal (μ.weight c) • Measure.dirac (c : ℂ)) := by
    rw [integrable_sum_measure_iff]
    refine ⟨fun c => (integrable_dirac (by simp)).smul_measure (by simp), ?_⟩
    exact Summable.of_finite
  rw [integral_sum_measure hint, tsum_fintype, Finset.univ_eq_attach]
  have hterm : ∀ c : μ.supp,
      ∫ x, f x ∂(ENNReal.ofReal (μ.weight c) • Measure.dirac (c : ℂ)) = μ.weight c • f c := by
    intro c
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (μ.weight_nonneg c)]
  simp_rw [hterm]
  exact Finset.sum_attach (s := μ.supp) (f := fun c => μ.weight c • f c)

end SymbolLaw

/-! ### 2. Search Geometries, Shift Matrices, and Feasibility -/

/-- The three ambiguity search geometries studied in the paper. -/
inductive SearchKind
  | periodicRanging
  | aperiodicRanging
  | jointPeriodic
  deriving DecidableEq, Repr

/-- Periodic delay-Doppler shift matrix `W_{(k,l)}` with entries
`(W_{(k,l)})_{a,b} = exp(-2πi l b / N)` if `a + k ≡ b (mod N)`, else `0`. -/
def cyclicShiftMat (N : ℕ) (k l : Fin N) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun a b =>
    if (a.val + k.val) % N = b.val then
      Complex.exp (-2 * Real.pi * Complex.I * (l.val : ℂ) * (b.val : ℂ) / (N : ℂ))
    else 0

/-- Aperiodic ranging shift matrix `W_k` with entries `(W_k)_{a,b} = 1` if `a + k = b`, else `0`. -/
def aperiodicShiftMat (N : ℕ) (k : Fin N) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun a b =>
    if a.val + k.val = b.val then 1 else 0

/-- Shift matrix `W_z` for a given search geometry. -/
def shiftMat (kind : SearchKind) (N : ℕ) (z : Fin N × Fin N) : Matrix (Fin N) (Fin N) ℂ :=
  match kind with
  | .aperiodicRanging => aperiodicShiftMat N z.1
  | .periodicRanging => cyclicShiftMat N z.1 z.2
  | .jointPeriodic => cyclicShiftMat N z.1 z.2

/-- The set of shifts `z = (k, l)` searched in each geometry. -/
def searchShifts (kind : SearchKind) (N : ℕ) : Finset (Fin N × Fin N) :=
  match kind with
  | .periodicRanging => Finset.univ.filter fun z : Fin N × Fin N => z.1.val ≠ 0 ∧ z.2.val = 0
  | .aperiodicRanging => Finset.univ.filter fun z : Fin N × Fin N => z.1.val ≠ 0 ∧ z.2.val = 0
  | .jointPeriodic => Finset.univ.filter fun z : Fin N × Fin N => z.1.val ≠ 0 ∨ z.2.val ≠ 0

/-- Modulated shift matrix `B_z = Uᴴ W_z U`. -/
def modShiftMat (kind : SearchKind) (N : ℕ) (U : Matrix (Fin N) (Fin N) ℂ)
    (z : Fin N × Fin N) : Matrix (Fin N) (Fin N) ℂ :=
  Uᴴ * shiftMat kind N z * U

/-- Ambiguity value `A_z(U s) = (U s)ᴴ W_z (U s)`. -/
def ambiguityVal (kind : SearchKind) (N : ℕ) (U : Matrix (Fin N) (Fin N) ℂ)
    (z : Fin N × Fin N) (s : Fin N → ℂ) : ℂ :=
  let x := U.mulVec s
  dotProduct (star x) ((shiftMat kind N z).mulVec x)

lemma ambiguityVal_eq_quadForm (kind : SearchKind) (N : ℕ) (U : Matrix (Fin N) (Fin N) ℂ)
    (z : Fin N × Fin N) (s : Fin N → ℂ) :
    ambiguityVal kind N U z s = dotProduct (star s) ((modShiftMat kind N U z).mulVec s) := by
  unfold ambiguityVal modShiftMat
  dsimp only
  calc star (U *ᵥ s) ⬝ᵥ (shiftMat kind N z *ᵥ (U *ᵥ s))
      = (star s ᵥ* Uᴴ) ⬝ᵥ (shiftMat kind N z *ᵥ (U *ᵥ s)) := by
          congr 1; ext j
          simp [Matrix.vecMul, dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, mul_comm]
    _ = star s ⬝ᵥ (Uᴴ *ᵥ (shiftMat kind N z *ᵥ (U *ᵥ s))) := by
          rw [← Matrix.dotProduct_mulVec]
    _ = star s ⬝ᵥ ((Uᴴ * shiftMat kind N z * U) *ᵥ s) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Normalized squared peak sidelobe `M = max_z |A_z|² / N`. -/
def normPeakSq (kind : SearchKind) (N : ℕ) (U : Matrix (Fin N) (Fin N) ℂ)
    (s : Fin N → ℂ) : ℝ :=
  ((searchShifts kind N).fold max (0 : ℝ) fun z => ‖ambiguityVal kind N U z s‖ ^ 2) / (N : ℝ)

/-- Worst-case peak-to-average power cap feasibility for a unitary basis `U`. -/
def IsFeasibleBasis (μ : SymbolLaw) (N : ℕ) (γ : ℝ) (U : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  U ∈ Matrix.unitaryGroup (Fin N) ℂ ∧
    ∀ s : Fin N → ℂ, (∀ j, s j ∈ μ.supp) →
      ∀ n : Fin N, (N : ℝ) * ‖U.mulVec s n‖ ^ 2 ≤ γ * ∑ j : Fin N, ‖s j‖ ^ 2

/-- Identity matrix is feasible whenever `γ ≥ (b / a)²`. -/
lemma isFeasibleBasis_one (μ : SymbolLaw) (N : ℕ) {γ : ℝ}
    (hγ : (μ.maxModulus / μ.minModulus) ^ 2 ≤ γ) :
    IsFeasibleBasis μ N γ (1 : Matrix (Fin N) (Fin N) ℂ) := by
  refine ⟨OneMemClass.one_mem _, fun s hs n => ?_⟩
  rw [Matrix.one_mulVec]
  have ha : 0 < μ.minModulus := μ.minModulus_pos
  have hsn : ‖s n‖ ≤ μ.maxModulus := μ.norm_le_maxModulus (hs n)
  have hsum : (N : ℝ) * μ.minModulus ^ 2 ≤ ∑ j : Fin N, ‖s j‖ ^ 2 := by
    calc (N : ℝ) * μ.minModulus ^ 2
        = ∑ _j : Fin N, μ.minModulus ^ 2 := by simp
      _ ≤ ∑ j : Fin N, ‖s j‖ ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          exact pow_le_pow_left₀ ha.le (μ.minModulus_le_norm (hs j)) 2
  have h1 : ‖s n‖ ^ 2 ≤ (μ.maxModulus / μ.minModulus) ^ 2 * μ.minModulus ^ 2 := by
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 ha.ne')]
    exact pow_le_pow_left₀ (norm_nonneg _) hsn 2
  have h2 : (N : ℝ) * ‖s n‖ ^ 2 ≤ γ * ((N : ℝ) * μ.minModulus ^ 2) := by
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    calc (N : ℝ) * ‖s n‖ ^ 2
        ≤ (N : ℝ) * ((μ.maxModulus / μ.minModulus) ^ 2 * μ.minModulus ^ 2) :=
          mul_le_mul_of_nonneg_left h1 hN0
      _ = (μ.maxModulus / μ.minModulus) ^ 2 * ((N : ℝ) * μ.minModulus ^ 2) := by ring
      _ ≤ γ * ((N : ℝ) * μ.minModulus ^ 2) :=
          mul_le_mul_of_nonneg_right hγ (mul_nonneg hN0 (sq_nonneg _))
  exact h2.trans (mul_le_mul_of_nonneg_left hsum (le_trans (sq_nonneg _) hγ))

/-- Centering sequence `b_N` from Table I of the paper. -/
def centering (kind : SearchKind) (N : ℕ) : ℝ :=
  match kind with
  | .periodicRanging => Real.log ((N : ℝ) / 2)
  | .aperiodicRanging => Real.log (N : ℝ) - Real.log (Real.log (N : ℝ))
  | .jointPeriodic => Real.log (((N : ℝ) ^ 2) / 2)

/-- Shift variance weight `w_z = N⁻¹ tr(W_zᴴ W_z)`. -/
def shiftWeight (kind : SearchKind) (N : ℕ) (z : Fin N × Fin N) : ℝ :=
  ((Matrix.trace ((shiftMat kind N z)ᴴ * shiftMat kind N z)).re) / (N : ℝ)

/-- Diagonal energy contribution `d_z = N⁻¹ ∑_j |(B_z)_{jj}|²`. -/
def diagEnergy (kind : SearchKind) (N : ℕ) (U : Matrix (Fin N) (Fin N) ℂ)
    (z : Fin N × Fin N) : ℝ :=
  (∑ j : Fin N, ‖modShiftMat kind N U z j j‖ ^ 2) / (N : ℝ)

/-! ### 3. Concrete Gaussian Comparison Fields `Z`, `R`, `Z₁` -/

/-- Coordinate index type for the underlying i.i.d. standard real Gaussian vector. -/
abbrev GaussIdx (N : ℕ) :=
  (Fin N × Fin N) ⊕ (Fin N × Fin N) ⊕ Fin N ⊕ Fin N

/-- Sample space for the Gaussian comparison fields. -/
abbrev GaussOmega (N : ℕ) := GaussIdx N → ℝ

/-- Standard product Gaussian probability measure on `GaussOmega N`. -/
def gaussMeasure (N : ℕ) : Measure (GaussOmega N) :=
  Measure.pi (fun _ : GaussIdx N => ProbabilityTheory.gaussianReal 0 1)

instance (N : ℕ) : IsProbabilityMeasure (gaussMeasure N) := by
  unfold gaussMeasure
  infer_instance

/-- Off-diagonal Hermitian standard complex Gaussian matrix `G_off(ω)`. -/
def gOffMatrix (N : ℕ) (ω : GaussOmega N) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j =>
    if i < j then
      ((ω (Sum.inl (i, j)) : ℂ) + Complex.I * (ω (Sum.inr (Sum.inl (i, j))) : ℂ)) /
        (Real.sqrt 2 : ℂ)
    else if j < i then
      ((ω (Sum.inl (j, i)) : ℂ) - Complex.I * (ω (Sum.inr (Sum.inl (j, i))) : ℂ)) /
        (Real.sqrt 2 : ℂ)
    else 0

lemma gOffMatrix_isHermitian (N : ℕ) (ω : GaussOmega N) :
    (gOffMatrix N ω).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, gOffMatrix, Matrix.of_apply, Complex.star_def]
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hnot : ¬ (j < i) := not_lt.mpr hij.le
    simp [hij, hnot, sub_eq_add_neg]
  · simp
  · have hnot : ¬ (i < j) := not_lt.mpr hji.le
    simp [hji, hnot, sub_eq_add_neg]

/-- The comparison Gaussian linear functional `Z(B)` with covariance
`E[Z(H) Z(K)] = N⁻¹ tr((OH)(OK) + v (DH)(DK))` on Hermitian matrices, extended `ℂ`-linearly. -/
def ZField (v : ℝ) (N : ℕ) (B : Matrix (Fin N) (Fin N) ℂ) (ω : GaussOmega N) : ℂ :=
  (Matrix.trace (gOffMatrix N ω * B) +
    (Real.sqrt v : ℂ) * ∑ i : Fin N, (ω (Sum.inr (Sum.inr (Sum.inl i))) : ℂ) * B i i) /
    (Real.sqrt N : ℂ)

/-- Independent diagonal Gaussian correction `R(B)` with `E[|R(B)|²] = (1 - v) d(B)`. -/
def RField (v : ℝ) (N : ℕ) (B : Matrix (Fin N) (Fin N) ℂ) (ω : GaussOmega N) : ℂ :=
  ((Real.sqrt (1 - v) : ℂ) * ∑ i : Fin N, (ω (Sum.inr (Sum.inr (Sum.inr i))) : ℂ) * B i i) /
    (Real.sqrt N : ℂ)

/-- Coupled unitary-invariant Gaussian field `Z₁(B) = Z(B) + R(B)`. -/
def Z1Field (v : ℝ) (N : ℕ) (B : Matrix (Fin N) (Fin N) ℂ) (ω : GaussOmega N) : ℂ :=
  ZField v N B ω + RField v N B ω

/-- Normalized squared peak of the comparison field `M_Z = max_z |Z(B_z)|²`. -/
def gaussPeakSq (kind : SearchKind) (v : ℝ) (N : ℕ) (U : Matrix (Fin N) (Fin N) ℂ)
    (ω : GaussOmega N) : ℝ :=
  (searchShifts kind N).fold max (0 : ℝ) fun z => ‖ZField v N (modShiftMat kind N U z) ω‖ ^ 2

/-- Normalized squared peak of the coupled field `M_{Z₁} = max_z |Z₁(B_z)|²`. -/
def gauss1PeakSq (kind : SearchKind) (v : ℝ) (N : ℕ) (U : Matrix (Fin N) (Fin N) ℂ)
    (ω : GaussOmega N) : ℝ :=
  (searchShifts kind N).fold max (0 : ℝ) fun z => ‖Z1Field v N (modShiftMat kind N U z) ω‖ ^ 2

/-- Off-diagonal part `O H` of a matrix. -/
def offDiagMat {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j => if i = j then 0 else H i j

/-- Diagonal part `D H` of a matrix. -/
def diagPartMat {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j => if i = j then H i j else 0

lemma offDiag_add_diagPart {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) :
    offDiagMat H + diagPartMat H = H := by
  ext i j
  by_cases h : i = j <;> simp [offDiagMat, diagPartMat, h]

lemma ZField_real_of_isHermitian (v : ℝ) (N : ℕ) {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) (ω : GaussOmega N) :
    (ZField v N H ω).im = 0 := by
  unfold ZField
  have htr_conj : star (Matrix.trace (gOffMatrix N ω * H)) = Matrix.trace (gOffMatrix N ω * H) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hH.eq,
      (gOffMatrix_isHermitian N ω).eq, Matrix.trace_mul_comm]
  have htr_im : (Matrix.trace (gOffMatrix N ω * H)).im = 0 := by
    have := congr_arg Complex.im htr_conj
    simp only [Complex.star_def, Complex.conj_im] at this
    linarith
  have hdiag_im : (∑ i : Fin N, (ω (Sum.inr (Sum.inr (Sum.inl i))) : ℂ) * H i i).im = 0 := by
    rw [Complex.im_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hHi : (H i i).im = 0 := by
      have := congr_arg Complex.im (congr_fun (congr_fun hH.eq i) i)
      simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at this
      linarith
    simp [Complex.mul_im, hHi]
  rw [Complex.div_ofReal_im, Complex.add_im, htr_im, zero_add, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, hdiag_im, mul_zero, zero_mul, add_zero, zero_div]

end InfoTheory.PaperProofs.PeakAmbiguityRandomSignaling
