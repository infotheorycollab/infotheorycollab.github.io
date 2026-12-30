import InfoTheory.PaperProofs.IdentificationEntropySupport.QuantumModel
import InfoTheory.PaperProofs.IdentificationEntropySupport.ClassicalModel
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Quantization and Converse Bounds (Section III, eq. (3))

Proves:
1. Binary effect affinity inequality (quantum and classical) and monotonicity bound `≤ exp(-κ s)`.
2. Abstract quantization injectivity via maximal packings.
3. Unconstrained upper bound `n⁻¹ log N ≤ F(c₀ / √m)` (zero remainder).
4. Cost-constrained upper bound `n⁻¹ log N ≤ F(c₀ / √m, Γ) + O(log L)` via `1/L`-cost rounding
   and stars-and-bars composition counting.
-/

open scoped BigOperators Matrix ComplexOrder
open MeasureTheory

namespace InfoTheory.PaperProofs.IdentificationEntropy

section BinaryAffinity

/-- Monotonicity of binary affinity: if `0 ≤ a ≤ λ₁`, `0 ≤ b ≤ λ₂`, and `λ₁ + λ₂ < 1`, then
`√((1 - a) b) + √(a (1 - b)) ≤ √((1 - λ₁) λ₂) + √(λ₁ (1 - λ₂)) < 1`. -/
lemma binary_affinity_le {a b eps₁ eps₂ : ℝ}
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (ha : a ≤ eps₁) (hb : b ≤ eps₂) (hsum : eps₁ + eps₂ < 1) :
    Real.sqrt ((1 - a) * b) + Real.sqrt (a * (1 - b)) ≤
      Real.sqrt ((1 - eps₁) * eps₂) + Real.sqrt (eps₁ * (1 - eps₂)) ∧
    Real.sqrt ((1 - eps₁) * eps₂) + Real.sqrt (eps₁ * (1 - eps₂)) < 1 := by
  have he₁0 : 0 ≤ eps₁ := le_trans ha0 ha
  have he₂0 : 0 ≤ eps₂ := le_trans hb0 hb
  have he₁1 : eps₁ ≤ 1 := by linarith
  have he₂1 : eps₂ ≤ 1 := by linarith
  have ha1 : a ≤ 1 := le_trans ha he₁1
  have hb1 : b ≤ 1 := le_trans hb he₂1
  -- Identity: `1 - (√((1-x)y) + √(x(1-y)))² = (√((1-x)(1-y)) - √(xy))²`.
  have hid : ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      1 - (Real.sqrt ((1 - x) * y) + Real.sqrt (x * (1 - y))) ^ 2 =
      (Real.sqrt ((1 - x) * (1 - y)) - Real.sqrt (x * y)) ^ 2 := by
    intro x y hx0 hx1 hy0 hy1
    rw [add_sq, sub_sq,
      Real.sq_sqrt (mul_nonneg (by linarith) hy0),
      Real.sq_sqrt (mul_nonneg hx0 (by linarith)),
      Real.sq_sqrt (mul_nonneg (by linarith) (by linarith)),
      Real.sq_sqrt (mul_nonneg hx0 hy0)]
    have hmul : Real.sqrt ((1 - x) * y) * Real.sqrt (x * (1 - y)) =
        Real.sqrt ((1 - x) * (1 - y)) * Real.sqrt (x * y) := by
      rw [← Real.sqrt_mul (mul_nonneg (by linarith) hy0),
        ← Real.sqrt_mul (mul_nonneg (by linarith) (by linarith))]
      congr 1; ring
    linarith
  have hdiff_e : 0 < Real.sqrt ((1 - eps₁) * (1 - eps₂)) - Real.sqrt (eps₁ * eps₂) := by
    have hlt : eps₁ * eps₂ < (1 - eps₁) * (1 - eps₂) := by nlinarith
    have hsq := Real.sqrt_lt_sqrt (mul_nonneg he₁0 he₂0) hlt
    linarith
  have hdiff_le :
      Real.sqrt ((1 - eps₁) * (1 - eps₂)) - Real.sqrt (eps₁ * eps₂) ≤
      Real.sqrt ((1 - a) * (1 - b)) - Real.sqrt (a * b) := by
    have h1 : (1 - eps₁) * (1 - eps₂) ≤ (1 - a) * (1 - b) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    have h2 : a * b ≤ eps₁ * eps₂ := mul_le_mul ha hb hb0 he₁0
    linarith [Real.sqrt_le_sqrt h1, Real.sqrt_le_sqrt h2]
  have hsq_le :
      (Real.sqrt ((1 - eps₁) * (1 - eps₂)) - Real.sqrt (eps₁ * eps₂)) ^ 2 ≤
      (Real.sqrt ((1 - a) * (1 - b)) - Real.sqrt (a * b)) ^ 2 := by
    nlinarith
  have hsq_ab : (Real.sqrt ((1 - a) * b) + Real.sqrt (a * (1 - b))) ^ 2 ≤
      (Real.sqrt ((1 - eps₁) * eps₂) + Real.sqrt (eps₁ * (1 - eps₂))) ^ 2 := by
    have h1 := hid a b ha0 ha1 hb0 hb1
    have h2 := hid eps₁ eps₂ he₁0 he₁1 he₂0 he₂1
    linarith
  have hsq_lt1 : (Real.sqrt ((1 - eps₁) * eps₂) + Real.sqrt (eps₁ * (1 - eps₂))) ^ 2 < 1 := by
    have h2 := hid eps₁ eps₂ he₁0 he₁1 he₂0 he₂1
    nlinarith
  have hnn1 : 0 ≤ Real.sqrt ((1 - a) * b) + Real.sqrt (a * (1 - b)) := by positivity
  have hnn2 : 0 ≤ Real.sqrt ((1 - eps₁) * eps₂) + Real.sqrt (eps₁ * (1 - eps₂)) := by positivity
  exact ⟨by nlinarith, by nlinarith⟩

/-- Universal exponential binary affinity decay constant `κ_exp > 0`:
for all `s ≥ 1` and `a, b ∈ [0, exp(-s)]`, `√((1-a)b) + √(a(1-b)) ≤ exp(-κ_exp * s)`. -/
noncomputable def kappaExp : ℝ :=
  min (1 / 4) (-Real.log (Real.sqrt ((1 - Real.exp (-1)) * Real.exp (-1)) +
    Real.sqrt (Real.exp (-1) * (1 - Real.exp (-1)))) / 4)

lemma kappaExp_pos : 0 < kappaExp := by
  unfold kappaExp
  have he1 : Real.exp (-1 : ℝ) < 1 / 2 := by
    have h2 : (2 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
      linarith
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith
  have hlt1 : Real.sqrt ((1 - Real.exp (-1)) * Real.exp (-1)) +
      Real.sqrt (Real.exp (-1) * (1 - Real.exp (-1))) < 1 :=
    (binary_affinity_le (Real.exp_pos _).le (Real.exp_pos _).le le_rfl le_rfl (by linarith)).2
  have hpos : 0 < Real.sqrt ((1 - Real.exp (-1)) * Real.exp (-1)) +
      Real.sqrt (Real.exp (-1) * (1 - Real.exp (-1))) := by
    have h1 : 0 < (1 - Real.exp (-1)) * Real.exp (-1) :=
      mul_pos (by linarith) (Real.exp_pos _)
    linarith [Real.sqrt_pos.mpr h1, Real.sqrt_nonneg (Real.exp (-1) * (1 - Real.exp (-1)))]
  have hlog_neg : Real.log (Real.sqrt ((1 - Real.exp (-1)) * Real.exp (-1)) +
      Real.sqrt (Real.exp (-1) * (1 - Real.exp (-1)))) < 0 :=
    Real.log_neg hpos hlt1
  exact lt_min (by norm_num) (by linarith)

lemma binary_affinity_exp_le {a b s : ℝ} (hs : 1 ≤ s)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (ha : a ≤ Real.exp (-s)) (hb : b ≤ Real.exp (-s)) :
    Real.sqrt ((1 - a) * b) + Real.sqrt (a * (1 - b)) ≤ Real.exp (-kappaExp * s) := by
  have he1 : Real.exp (-1 : ℝ) < 1 / 2 := by
    have h2 : (2 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
      linarith
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith
  by_cases hs4 : 4 ≤ s
  · -- For `s ≥ 4`, `√((1-a)b) + √(a(1-b)) ≤ √b + √a ≤ 2 e^{-s/2} ≤ e^{-s/4} ≤ e^{-κ s}`.
    have h1 : Real.sqrt ((1 - a) * b) ≤ Real.sqrt (Real.exp (-s)) := by
      apply Real.sqrt_le_sqrt
      have : (1 - a) * b ≤ 1 * b := mul_le_mul_of_nonneg_right (by linarith) hb0
      linarith
    have h2 : Real.sqrt (a * (1 - b)) ≤ Real.sqrt (Real.exp (-s)) := by
      apply Real.sqrt_le_sqrt
      have : a * (1 - b) ≤ a * 1 := mul_le_mul_of_nonneg_left (by linarith) ha0
      linarith
    have hsqrt_exp : Real.sqrt (Real.exp (-s)) = Real.exp (-s / 2) := by
      rw [Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le,
        ← Real.exp_add]
      congr 1; ring
    have h2_le : (2 : ℝ) ≤ Real.exp (s / 4) := by
      have h := Real.add_one_le_exp (s / 4)
      linarith
    have hstep : 2 * Real.exp (-s / 2) ≤ Real.exp (-(1 / 4) * s) := by
      calc
        2 * Real.exp (-s / 2) ≤ Real.exp (s / 4) * Real.exp (-s / 2) :=
          mul_le_mul_of_nonneg_right h2_le (Real.exp_pos _).le
        _ = Real.exp (s / 4 + -s / 2) := (Real.exp_add _ _).symm
        _ = Real.exp (-(1 / 4) * s) := by congr 1; ring
    have hκ : kappaExp ≤ 1 / 4 := min_le_left _ _
    have hexp_mono : Real.exp (-(1 / 4) * s) ≤ Real.exp (-kappaExp * s) :=
      Real.exp_le_exp.mpr (by nlinarith)
    linarith
  · -- For `1 ≤ s < 4`, use monotonicity to `s = 1`.
    push_neg at hs4
    have ha1 : a ≤ Real.exp (-1) := le_trans ha (Real.exp_le_exp.mpr (by linarith))
    have hb1 : b ≤ Real.exp (-1) := le_trans hb (Real.exp_le_exp.mpr (by linarith))
    have hmono := (binary_affinity_le ha0 hb0 ha1 hb1 (by linarith)).1
    set v := Real.sqrt ((1 - Real.exp (-1)) * Real.exp (-1)) +
      Real.sqrt (Real.exp (-1) * (1 - Real.exp (-1)))
    have hv_pos : 0 < v := by
      have h1 : 0 < (1 - Real.exp (-1)) * Real.exp (-1) := mul_pos (by linarith) (Real.exp_pos _)
      linarith [Real.sqrt_pos.mpr h1, Real.sqrt_nonneg (Real.exp (-1) * (1 - Real.exp (-1)))]
    have hκ : kappaExp ≤ -Real.log v / 4 := min_le_right _ _
    have hlog_le : Real.log v ≤ -kappaExp * s := by
      have hlog_neg : Real.log v < 0 :=
        Real.log_neg hv_pos (binary_affinity_le (Real.exp_pos _).le (Real.exp_pos _).le le_rfl le_rfl (by linarith)).2
      nlinarith
    have hv_le : v ≤ Real.exp (-kappaExp * s) := by
      rw [← Real.exp_log hv_pos]
      exact Real.exp_le_exp.mpr hlog_le
    exact le_trans hmono hv_le

end BinaryAffinity

section EffectAffinity

/-- Quantum binary-effect affinity inequality: for any `n`-fold product states `ρ, σ` and
effect `0 ≤ Q ≤ I`, the product affinity is at most the binary affinity of `(1-a, a)` and `(b, 1-b)`
where `a = Tr(ρ (I - Q))` and `b = Tr(σ Q)`. -/
lemma quantum_effect_affinity_le {n d : ℕ} (ρ σ : Fin n → DensityMatrix d)
    (Q : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)
    (hQ0 : Q.PosSemidef) (hQ1 : (1 - Q).PosSemidef) :
    ∏ k : Fin n, quantumAffinity (ρ k) (σ k) ≤
      Real.sqrt ((1 - (tensorProdMat (fun k => (ρ k).mat) * (1 - Q)).trace.re) *
        (tensorProdMat (fun k => (σ k).mat) * Q).trace.re) +
      Real.sqrt ((tensorProdMat (fun k => (ρ k).mat) * (1 - Q)).trace.re *
        (1 - (tensorProdMat (fun k => (σ k).mat) * Q).trace.re)) := by
  rw [← tensorProdMat_affinity_eq ρ σ]
  set Sρ := tensorProdMat (fun k => posSemidefSqrt (ρ k).posSemidef)
  set Sσ := tensorProdMat (fun k => posSemidefSqrt (σ k).posSemidef)
  set Rρ := tensorProdMat (fun k => (ρ k).mat)
  set Rσ := tensorProdMat (fun k => (σ k).mat)
  have hSρ_herm : Sρᴴ = Sρ := by
    show (tensorProdMat (fun k => posSemidefSqrt (ρ k).posSemidef))ᴴ = _
    rw [tensorProdMat_conjTranspose]
    exact congrArg tensorProdMat (funext fun k => (posSemidefSqrt_isHermitian (ρ k).posSemidef).eq)
  have hSσ_herm : Sσᴴ = Sσ := by
    show (tensorProdMat (fun k => posSemidefSqrt (σ k).posSemidef))ᴴ = _
    rw [tensorProdMat_conjTranspose]
    exact congrArg tensorProdMat (funext fun k => (posSemidefSqrt_isHermitian (σ k).posSemidef).eq)
  have hSρ_sq : Sρ * Sρ = Rρ := by
    show tensorProdMat _ * tensorProdMat _ = _
    rw [tensorProdMat_mul]
    exact congrArg tensorProdMat (funext fun k => posSemidefSqrt_mul_self (ρ k).posSemidef)
  have hSσ_sq : Sσ * Sσ = Rσ := by
    show tensorProdMat _ * tensorProdMat _ = _
    rw [tensorProdMat_mul]
    exact congrArg tensorProdMat (funext fun k => posSemidefSqrt_mul_self (σ k).posSemidef)
  -- Insert `Q + (1 - Q) = 1` between `Sρ` and `Sσ`.
  have hsplit : (Sρ * Sσ).trace.re = (Sρ * Q * Sσ).trace.re + (Sρ * (1 - Q) * Sσ).trace.re := by
    have h1 : Sρ * Sσ = Sρ * Q * Sσ + Sρ * (1 - Q) * Sσ := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, add_sub_cancel]
    rw [h1, Matrix.trace_add, Complex.add_re]
  -- Bound each term by Hilbert–Schmidt Cauchy–Schwarz.
  have hterm : ∀ (E : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) (hE : E.PosSemidef),
      (Sρ * E * Sσ).trace.re ≤ Real.sqrt ((Rρ * E).trace.re * (Rσ * E).trace.re) := by
    intro E hE
    set SE := posSemidefSqrt hE
    have hSE_herm : SEᴴ = SE := (posSemidefSqrt_isHermitian hE).eq
    have hSE_sq : SE * SE = E := posSemidefSqrt_mul_self hE
    have htr_eq : (Sρ * E * Sσ).trace = ((SE * Sρ)ᴴ * (SE * Sσ)).trace := by
      calc
        (Sρ * E * Sσ).trace = (Sρ * (SE * SE) * Sσ).trace := by rw [hSE_sq]
        _ = (Sρ * SE * (SE * Sσ)).trace := by simp only [Matrix.mul_assoc]
        _ = ((SE * Sρ)ᴴ * (SE * Sσ)).trace := by rw [Matrix.conjTranspose_mul, hSρ_herm, hSE_herm]
    have hA : ((SE * Sρ)ᴴ * (SE * Sρ)).trace.re = (Rρ * E).trace.re := by
      have h : ((SE * Sρ)ᴴ * (SE * Sρ)).trace = (Rρ * E).trace := by
        calc
          ((SE * Sρ)ᴴ * (SE * Sρ)).trace = (Sρ * SE * (SE * Sρ)).trace := by
            rw [Matrix.conjTranspose_mul, hSρ_herm, hSE_herm]
          _ = (Sρ * (SE * SE * Sρ)).trace := by simp only [Matrix.mul_assoc]
          _ = (SE * SE * Sρ * Sρ).trace := Matrix.trace_mul_comm _ _
          _ = (E * (Sρ * Sρ)).trace := by rw [hSE_sq]; simp only [Matrix.mul_assoc]
          _ = (Rρ * E).trace := by rw [hSρ_sq, Matrix.trace_mul_comm]
      rw [h]
    have hB : ((SE * Sσ)ᴴ * (SE * Sσ)).trace.re = (Rσ * E).trace.re := by
      have h : ((SE * Sσ)ᴴ * (SE * Sσ)).trace = (Rσ * E).trace := by
        calc
          ((SE * Sσ)ᴴ * (SE * Sσ)).trace = (Sσ * SE * (SE * Sσ)).trace := by
            rw [Matrix.conjTranspose_mul, hSσ_herm, hSE_herm]
          _ = (Sσ * (SE * SE * Sσ)).trace := by simp only [Matrix.mul_assoc]
          _ = (SE * SE * Sσ * Sσ).trace := Matrix.trace_mul_comm _ _
          _ = (E * (Sσ * Sσ)).trace := by rw [hSE_sq]; simp only [Matrix.mul_assoc]
          _ = (Rσ * E).trace := by rw [hSσ_sq, Matrix.trace_mul_comm]
      rw [h]
    have hcs := le_trans (le_abs_self _) (hs_cauchy_schwarz_re (SE * Sρ) (SE * Sσ))
    rw [← htr_eq] at hcs
    unfold hsNorm at hcs
    rw [← Real.sqrt_mul (trace_conjTranspose_mul_self_re_nonneg _), hA, hB] at hcs
    exact hcs
  have h1ρ : (Rρ * Q).trace.re = 1 - (Rρ * (1 - Q)).trace.re := by
    have htr1 : Rρ.trace.re = 1 := by rw [tensorProdMat_trace_one ρ]; simp
    have hsub : (Rρ * (1 - Q)).trace.re = Rρ.trace.re - (Rρ * Q).trace.re := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, Complex.sub_re]
    linarith
  have h1σ : (Rσ * (1 - Q)).trace.re = 1 - (Rσ * Q).trace.re := by
    have htr1 : Rσ.trace.re = 1 := by rw [tensorProdMat_trace_one σ]; simp
    have hsub : (Rσ * (1 - Q)).trace.re = Rσ.trace.re - (Rσ * Q).trace.re := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, Complex.sub_re]
    linarith
  have ht1 := hterm Q hQ0
  have ht2 := hterm (1 - Q) hQ1
  rw [h1ρ] at ht1
  rw [h1σ] at ht2
  linarith

/-- Classical binary-effect affinity inequality: for any `n`-fold product probability measures
`μ, ν` and measurable `0 ≤ Q ≤ 1`, the product affinity is at most the binary affinity of
`(1 - a, a)` and `(b, 1 - b)` where `a = ∫ (1 - Q) d(⊗ μ)` and `b = ∫ Q d(⊗ ν)`. -/
lemma classical_effect_affinity_le {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ ν : Fin n → Measure Ω) [∀ k, IsProbabilityMeasure (μ k)] [∀ k, IsProbabilityMeasure (ν k)]
    (Q : (Fin n → Ω) → ℝ) (hQm : Measurable Q) (hQ0 : ∀ ω, 0 ≤ Q ω) (hQ1 : ∀ ω, Q ω ≤ 1) :
    ∏ k : Fin n, classicalAffinity (μ k) (ν k) ≤
      Real.sqrt ((1 - ∫ ω, (1 - Q ω) ∂(Measure.pi μ)) * (∫ ω, Q ω ∂(Measure.pi ν))) +
      Real.sqrt ((∫ ω, (1 - Q ω) ∂(Measure.pi μ)) * (1 - ∫ ω, Q ω ∂(Measure.pi ν))) := by
  rw [← classicalAffinity_pi μ ν]
  set P := Measure.pi μ
  set R := Measure.pi ν
  set m := halfMean P R
  set f : (Fin n → Ω) → ℝ := fun ω => (P.rnDeriv m ω).toReal
  set g : (Fin n → Ω) → ℝ := fun ω => (R.rnDeriv m ω).toReal
  have hP_ac : P ≪ m := absolutelyContinuous_halfMean_left P R
  have hR_ac : R ≪ m := absolutelyContinuous_halfMean_right P R
  have hf_int : Integrable f m := integrable_toReal_rnDeriv_prob P m
  have hg_int : Integrable g m := integrable_toReal_rnDeriv_prob R m
  have hfg_int : Integrable (fun ω => Real.sqrt (f ω * g ω)) m := integrable_sqrt_rnDeriv_mul P R m
  -- Helper: Cauchy–Schwarz for `∫ √(f * E) * √(g * E) dm ≤ √(∫ f E dm * ∫ g E dm)` for measurable `0 ≤ E ≤ 1`.
  have hcs_eff : ∀ (E : (Fin n → Ω) → ℝ), Measurable E → (∀ ω, 0 ≤ E ω) → (∀ ω, E ω ≤ 1) →
      ∫ ω, Real.sqrt (f ω * g ω) * E ω ∂m ≤
        Real.sqrt ((∫ ω, E ω ∂P) * (∫ ω, E ω ∂R)) := by
    intro E hEm hE0 hE1
    have hP_eq : ∫ ω, E ω ∂P = ∫ ω, f ω * E ω ∂m := by
      have hwd : P = m.withDensity (P.rnDeriv m) := (Measure.withDensity_rnDeriv_eq P m hP_ac).symm
      conv_lhs => rw [hwd]
      rw [integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv P m)
        (Measure.rnDeriv_lt_top P m)]
      simp only [f, smul_eq_mul]
    have hR_eq : ∫ ω, E ω ∂R = ∫ ω, g ω * E ω ∂m := by
      have hwd : R = m.withDensity (R.rnDeriv m) := (Measure.withDensity_rnDeriv_eq R m hR_ac).symm
      conv_lhs => rw [hwd]
      rw [integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv R m)
        (Measure.rnDeriv_lt_top R m)]
      simp only [g, smul_eq_mul]
    rw [hP_eq, hR_eq]
    have hfE : Integrable (fun ω => f ω * E ω) m :=
      hf_int.mono' ((Measure.measurable_rnDeriv P m).ennreal_toReal.mul hEm).aestronglyMeasurable
        (ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (hE0 ω))]
          exact mul_le_of_le_one_right ENNReal.toReal_nonneg (hE1 ω))
    have hgE : Integrable (fun ω => g ω * E ω) m :=
      hg_int.mono' ((Measure.measurable_rnDeriv R m).ennreal_toReal.mul hEm).aestronglyMeasurable
        (ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (hE0 ω))]
          exact mul_le_of_le_one_right ENNReal.toReal_nonneg (hE1 ω))
    have hfgE : Integrable (fun ω => Real.sqrt (f ω * g ω) * E ω) m :=
      hfg_int.mono' ((((Measure.measurable_rnDeriv P m).ennreal_toReal.mul
        (Measure.measurable_rnDeriv R m).ennreal_toReal).sqrt).mul hEm).aestronglyMeasurable
        (ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hE0 ω))]
          exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (hE1 ω))
    -- Quadratic discriminant proof of Cauchy–Schwarz: `∀ t, 0 ≤ ∫ (t √(fE) - √(gE))² dm`.
    have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * (∫ ω, f ω * E ω ∂m) -
        2 * t * (∫ ω, Real.sqrt (f ω * g ω) * E ω ∂m) + (∫ ω, g ω * E ω ∂m) := by
      intro t
      have hnn : 0 ≤ ∫ ω, (t * Real.sqrt (f ω * E ω) - Real.sqrt (g ω * E ω)) ^ 2 ∂m :=
        integral_nonneg fun _ => sq_nonneg _
      have ht1 : Integrable (fun ω => t ^ 2 * (f ω * E ω)) m := hfE.const_mul (t ^ 2)
      have ht2 : Integrable (fun ω => (2 * t) * (Real.sqrt (f ω * g ω) * E ω)) m := hfgE.const_mul (2 * t)
      have ht12 : Integrable (fun ω => t ^ 2 * (f ω * E ω) - (2 * t) * (Real.sqrt (f ω * g ω) * E ω)) m :=
        ht1.sub ht2
      have hexp : ∫ ω, (t * Real.sqrt (f ω * E ω) - Real.sqrt (g ω * E ω)) ^ 2 ∂m =
          t ^ 2 * (∫ ω, f ω * E ω ∂m) - 2 * t * (∫ ω, Real.sqrt (f ω * g ω) * E ω ∂m) + (∫ ω, g ω * E ω ∂m) := by
        have hfun : (fun ω => (t * Real.sqrt (f ω * E ω) - Real.sqrt (g ω * E ω)) ^ 2) =
            fun ω => (t ^ 2 * (f ω * E ω) - (2 * t) * (Real.sqrt (f ω * g ω) * E ω)) + (g ω * E ω) := by
          funext ω
          rw [sub_sq, mul_pow, Real.sq_sqrt (mul_nonneg ENNReal.toReal_nonneg (hE0 ω)),
            Real.sq_sqrt (mul_nonneg ENNReal.toReal_nonneg (hE0 ω))]
          have hcross : Real.sqrt (f ω * E ω) * Real.sqrt (g ω * E ω) = Real.sqrt (f ω * g ω) * E ω := by
            rw [← Real.sqrt_mul (mul_nonneg ENNReal.toReal_nonneg (hE0 ω)),
              show f ω * E ω * (g ω * E ω) = (f ω * g ω) * (E ω) ^ 2 by ring,
              Real.sqrt_mul (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
              Real.sqrt_sq (hE0 ω)]
          calc
            t ^ 2 * (f ω * E ω) - 2 * (t * Real.sqrt (f ω * E ω)) * Real.sqrt (g ω * E ω) + g ω * E ω
              = t ^ 2 * (f ω * E ω) - 2 * t * (Real.sqrt (f ω * E ω) * Real.sqrt (g ω * E ω)) + g ω * E ω := by ring
            _ = t ^ 2 * (f ω * E ω) - 2 * t * (Real.sqrt (f ω * g ω) * E ω) + g ω * E ω := by rw [hcross]
        rw [hfun, integral_add ht12 hgE, integral_sub ht1 ht2,
          integral_const_mul, integral_const_mul]
      linarith
    set A := ∫ ω, f ω * E ω ∂m
    set B := ∫ ω, Real.sqrt (f ω * g ω) * E ω ∂m
    set C := ∫ ω, g ω * E ω ∂m
    have hA : 0 ≤ A := integral_nonneg fun ω => mul_nonneg ENNReal.toReal_nonneg (hE0 ω)
    have hB : 0 ≤ B := integral_nonneg fun ω => mul_nonneg (Real.sqrt_nonneg _) (hE0 ω)
    have hC : 0 ≤ C := integral_nonneg fun ω => mul_nonneg ENNReal.toReal_nonneg (hE0 ω)
    have hBsq : B ^ 2 ≤ A * C := by
      by_cases hA0 : A = 0
      · have hB0 : B = 0 := by
          by_contra hne
          have h1 := hquad ((C + 1) / (2 * B))
          rw [hA0, mul_zero, zero_sub] at h1
          have h2 : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by field_simp [hne]
          linarith
        rw [hB0, hA0]; norm_num
      · have hA_pos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
        have h1 := hquad (B / A)
        have h2 : (B / A) ^ 2 * A - 2 * (B / A) * B + C = C - B ^ 2 / A := by
          field_simp [hA_pos.ne']; ring
        rw [h2] at h1
        have h3 := (div_le_iff₀ hA_pos).mp (by linarith : B ^ 2 / A ≤ C)
        linarith
    exact Real.le_sqrt_of_sq_le hBsq
  -- Split `classicalAffinity P R = ∫ √(fg) Q + ∫ √(fg) (1 - Q)`.
  have hQ_int : Integrable (fun ω => Real.sqrt (f ω * g ω) * Q ω) m :=
    hfg_int.mono' ((((Measure.measurable_rnDeriv P m).ennreal_toReal.mul
      (Measure.measurable_rnDeriv R m).ennreal_toReal).sqrt).mul hQm).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hQ0 ω))]
        exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (hQ1 ω))
  have h1Q_int : Integrable (fun ω => Real.sqrt (f ω * g ω) * (1 - Q ω)) m :=
    hfg_int.mono' ((((Measure.measurable_rnDeriv P m).ennreal_toReal.mul
      (Measure.measurable_rnDeriv R m).ennreal_toReal).sqrt).mul (measurable_const.sub hQm)).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by linarith [hQ1 ω]))]
        exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (by linarith [hQ0 ω]))
  have hsplit : classicalAffinity P R =
      (∫ ω, Real.sqrt (f ω * g ω) * Q ω ∂m) + (∫ ω, Real.sqrt (f ω * g ω) * (1 - Q ω) ∂m) := by
    unfold classicalAffinity
    rw [← integral_add hQ_int h1Q_int]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    ring
  have hP_comp : ∫ ω, Q ω ∂P = 1 - ∫ ω, (1 - Q ω) ∂P := by
    have hQ_P : Integrable Q P :=
      (integrable_const (1 : ℝ)).mono' hQm.aestronglyMeasurable
        (ae_of_all _ fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (hQ0 ω)]; exact hQ1 ω)
    have h := integral_sub (integrable_const (1 : ℝ)) hQ_P
    rw [integral_const, smul_eq_mul, mul_one, Measure.real, measure_univ, ENNReal.toReal_one] at h
    linarith
  have hR_comp : ∫ ω, (1 - Q ω) ∂R = 1 - ∫ ω, Q ω ∂R := by
    have hQ_R : Integrable Q R :=
      (integrable_const (1 : ℝ)).mono' hQm.aestronglyMeasurable
        (ae_of_all _ fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (hQ0 ω)]; exact hQ1 ω)
    have h := integral_sub (integrable_const (1 : ℝ)) hQ_R
    rw [integral_const, smul_eq_mul, mul_one, Measure.real, measure_univ, ENNReal.toReal_one] at h
    linarith
  have ht1 := hcs_eff Q hQm hQ0 hQ1
  have ht2 := hcs_eff (fun ω => 1 - Q ω) (measurable_const.sub hQm)
    (fun ω => by linarith [hQ1 ω]) (fun ω => by linarith [hQ0 ω])
  rw [hP_comp] at ht1
  rw [hR_comp] at ht2
  linarith

end EffectAffinity

section Quantization

variable {X : Type*}

/-- Existence of a maximal `r`-packing inside a subset `U : X → Prop` when its packing number is finite. -/
lemma exists_maximal_packing_subset (h : X → X → ℝ) (hself : ∀ x, h x x = 0)
    (hsymm : ∀ x y, h x y = h y x) (U : X → Prop) {r : ℝ} (hr : 0 ≤ r) {K : ℕ}
    (hfin : ∀ S : Finset X, IsPacking h r S → (∀ x ∈ S, U x) → S.card ≤ K) :
    ∃ S : Finset X, IsPacking h r S ∧ (∀ x ∈ S, U x) ∧
      ∀ x : X, U x → ∃ y ∈ S, h x y ≤ r := by
  classical
  let P_card : ℕ → Prop := fun k => ∃ S : Finset X, IsPacking h r S ∧ (∀ x ∈ S, U x) ∧ S.card = k
  have hne : ∃ k, P_card k := ⟨0, ∅, by simp [IsPacking], by simp, by simp⟩
  have hbdd : ∀ k, P_card k → k ≤ K := by
    rintro k ⟨S, hS, hU, rfl⟩; exact hfin S hS hU
  let valid : Finset ℕ := (Finset.range (K + 1)).filter P_card
  have hvalid : valid.Nonempty := by
    rcases hne with ⟨k, hk⟩
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hbdd k hk)), hk⟩⟩
  set k_max := valid.max' hvalid
  have hk_max : P_card k_max := (Finset.mem_filter.mp (Finset.max'_mem valid hvalid)).2
  rcases hk_max with ⟨S, hS, hU, hcard⟩
  refine ⟨S, hS, hU, ?_⟩
  intro x hxU
  by_contra hnone
  push_neg at hnone
  have hx_not_mem : x ∉ S := fun hmem => not_lt_of_ge (by rw [hself x]; exact hr) (hnone x hmem)
  have hins_pack : IsPacking h r (insert x S) := by
    intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with rfl | haS <;> rcases Finset.mem_insert.mp hb with rfl | hbS
    · exact absurd rfl hab
    · exact le_of_lt (hnone b hbS)
    · rw [hsymm]; exact le_of_lt (hnone a haS)
    · exact hS a haS b hbS hab
  have hins_U : ∀ a ∈ insert x S, U a := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | haS
    · exact hxU
    · exact hU a haS
  have hins_card : (insert x S).card = k_max + 1 := by
    rw [Finset.card_insert_of_notMem hx_not_mem, hcard]
  have hins_P : P_card (k_max + 1) := ⟨insert x S, hins_pack, hins_U, hins_card⟩
  have hins_mem : k_max + 1 ∈ valid :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hbdd _ hins_P)), hins_P⟩
  have hle : k_max + 1 ≤ k_max := Finset.le_max' valid _ hins_mem
  omega

lemma finset_prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : 0 ≤ g a := le_trans hfa (hfg a (Finset.mem_insert_self a s))
    have hps : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      hps hga

/-- Elementary bound `1 - u ≥ exp(-2 u)` for `0 ≤ u ≤ 1/2`. -/
lemma exp_neg_two_mul_le_one_sub {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp (-2 * u) ≤ 1 - u := by
  have hpos : 0 < 1 - u := by linarith
  have hinv : 1 / (1 - u) ≤ 1 + 2 * u := by
    rw [div_le_iff₀ hpos]
    nlinarith
  have hexp : 1 / (1 - u) ≤ Real.exp (2 * u) :=
    le_trans hinv (by linarith [Real.add_one_le_exp (2 * u)])
  rw [show -2 * u = -(2 * u) by ring, Real.exp_neg, inv_le_comm₀ (Real.exp_pos (2 * u)) hpos]
  simpa [one_div] using hexp

/-- Abstract quantization injectivity: if `code : Fin M → (Fin n → X)` has pairwise product affinity
at most `exp (-κ * s)` and each coordinate `k` maps into a finite set `S k` of `r`-quantizers
(where `r = c₀ / √m`, `m = n / s`, `4 * c₀² < κ`, `2 * c₀² / m ≤ 1/2`), then `M ≤ ∏ k, (S k).card`. -/
lemma quantization_card_le (h : X → X → ℝ) (A : X → X → ℝ)
    (hnonneg : ∀ x y, 0 ≤ h x y)
    (hrel : ∀ x y, h x y ^ 2 = 2 - 2 * A x y)
    (htri : ∀ x y z, h x z ≤ h x y + h y z)
    (hsymm : ∀ x y, h x y = h y x)
    {n M : ℕ} {s κ c₀ : ℝ} (hn : 0 < n) (hs : 0 < s) (hc₀ : 0 < c₀)
    (hκ : 4 * c₀ ^ 2 < κ) (hm_large : 4 * c₀ ^ 2 ≤ (n : ℝ) / s)
    (code : Fin M → (Fin n → X))
    (haff : ∀ i j : Fin M, i ≠ j → ∏ k : Fin n, A (code i k) (code j k) ≤ Real.exp (-κ * s))
    (S : Fin n → Finset X)
    (hcover : ∀ (i : Fin M) (k : Fin n), ∃ y ∈ S k, h (code i k) y ≤ c₀ / Real.sqrt ((n : ℝ) / s)) :
    M ≤ ∏ k : Fin n, (S k).card := by
  classical
  set m : ℝ := (n : ℝ) / s
  have hm_pos : 0 < m := div_pos (Nat.cast_pos.mpr hn) hs
  have hsqrt_m : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  -- Choose a quantizer `q i k ∈ S k` for each codeword `i` and coordinate `k`.
  choose q hq_mem hq_dist using hcover
  -- Show `i ↦ fun k => ⟨q i k, hq_mem i k⟩` is injective.
  have hinj : Function.Injective (fun i : Fin M => fun k : Fin n => (⟨q i k, hq_mem i k⟩ : S k)) := by
    intro i j hij
    by_contra hne
    have hq_eq : ∀ k : Fin n, q i k = q j k := fun k =>
      congrArg Subtype.val (congrFun hij k)
    have hcoord : ∀ k : Fin n, 1 - 2 * c₀ ^ 2 / m ≤ A (code i k) (code j k) := by
      intro k
      have hdist : h (code i k) (code j k) ≤ 2 * (c₀ / Real.sqrt m) := by
        calc
          h (code i k) (code j k)
            ≤ h (code i k) (q i k) + h (q i k) (code j k) := htri _ _ _
          _ = h (code i k) (q i k) + h (code j k) (q j k) := by rw [hq_eq k, hsymm (q j k)]
          _ ≤ c₀ / Real.sqrt m + c₀ / Real.sqrt m := add_le_add (hq_dist i k) (hq_dist j k)
          _ = 2 * (c₀ / Real.sqrt m) := by ring
      have hsq : h (code i k) (code j k) ^ 2 ≤ 4 * c₀ ^ 2 / m := by
        calc
          h (code i k) (code j k) ^ 2
            ≤ (2 * (c₀ / Real.sqrt m)) ^ 2 :=
              pow_le_pow_left₀ (hnonneg _ _) hdist 2
          _ = 4 * c₀ ^ 2 / (Real.sqrt m) ^ 2 := by ring
          _ = 4 * c₀ ^ 2 / m := by rw [Real.sq_sqrt hm_pos.le]
      have hr := hrel (code i k) (code j k)
      have hhalf : 4 * c₀ ^ 2 / m = 2 * (2 * c₀ ^ 2 / m) := by ring
      linarith
    have hu0 : 0 ≤ 2 * c₀ ^ 2 / m := by positivity
    have hu1 : 2 * c₀ ^ 2 / m ≤ 1 / 2 := by
      rw [div_le_iff₀ hm_pos]; linarith
    have hexp1 : Real.exp (-4 * c₀ ^ 2 / m) ≤ 1 - 2 * c₀ ^ 2 / m := by
      have h1 := exp_neg_two_mul_le_one_sub hu0 hu1
      simpa [show -2 * (2 * c₀ ^ 2 / m) = -4 * c₀ ^ 2 / m by ring] using h1
    have hprod_ge : Real.exp (-4 * c₀ ^ 2 * s) ≤ ∏ k : Fin n, A (code i k) (code j k) := by
      calc
        Real.exp (-4 * c₀ ^ 2 * s)
          = Real.exp ((n : ℝ) * (-4 * c₀ ^ 2 / m)) := by
              congr 1; simp only [m]; field_simp [hs.ne', (Nat.cast_pos.mpr hn).ne']
        _ = (Real.exp (-4 * c₀ ^ 2 / m)) ^ n := by rw [Real.exp_nat_mul]
        _ = ∏ _k : Fin n, Real.exp (-4 * c₀ ^ 2 / m) := by simp
        _ ≤ ∏ k : Fin n, A (code i k) (code j k) :=
              finset_prod_le_prod_of_nonneg Finset.univ (fun _ _ => (Real.exp_pos _).le) fun k _ =>
                le_trans hexp1 (hcoord k)
    have hlt : Real.exp (-κ * s) < Real.exp (-4 * c₀ ^ 2 * s) :=
      Real.exp_lt_exp.mpr (by nlinarith)
    linarith [haff i j hne]
  have hcard := Fintype.card_le_of_injective _ hinj
  simpa [Fintype.card_pi, Fintype.card_coe] using hcard

/-- Unconstrained abstract upper bound: `logENat M / n ≤ logENat (packingNumber h (c₀ / √m))`
with ZERO remainder. -/
lemma unconstrained_upper_bound_abstract (h : X → X → ℝ) (A : X → X → ℝ)
    (hnonneg : ∀ x y, 0 ≤ h x y) (hself : ∀ x, h x x = 0)
    (hsymm : ∀ x y, h x y = h y x) (htri : ∀ x y z, h x z ≤ h x y + h y z)
    (hrel : ∀ x y, h x y ^ 2 = 2 - 2 * A x y)
    {n M : ℕ} {s κ c₀ : ℝ} (hn : 0 < n) (hs : 0 < s) (hc₀ : 0 < c₀)
    (hκ : 4 * c₀ ^ 2 < κ) (hm_large : 4 * c₀ ^ 2 ≤ (n : ℝ) / s)
    (code : Fin M → (Fin n → X))
    (haff : ∀ i j : Fin M, i ≠ j → ∏ k : Fin n, A (code i k) (code j k) ≤ Real.exp (-κ * s)) :
    (Real.log (M : ℝ) / (n : ℝ) : EReal) ≤ logENat (packingNumber h (c₀ / Real.sqrt ((n : ℝ) / s))) := by
  set r := c₀ / Real.sqrt ((n : ℝ) / s)
  have hr : 0 ≤ r := by positivity
  cases hP : packingNumber h r with
  | top => exact le_top
  | coe K =>
    have hfin : ∀ S : Finset X, IsPacking h r S → (∀ _x ∈ S, True) → S.card ≤ K := by
      intro S hS _
      have hle : (S.card : ENat) ≤ (K : ENat) := by
        rw [← hP]; exact le_iSup₂_of_le S hS le_rfl
      exact Nat.cast_le.mp hle
    rcases exists_maximal_packing_subset h hself hsymm (fun _ => True) hr hfin with
      ⟨S, hS_pack, _, hS_cov⟩
    have hM_le : M ≤ S.card ^ n := by
      have hq := quantization_card_le h A hnonneg hrel htri hsymm hn hs hc₀ hκ hm_large code haff
        (fun _ => S) (fun i k => hS_cov (code i k) trivial)
      simpa using hq
    have hS_le_K : S.card ≤ K := hfin S hS_pack (fun _ _ => trivial)
    have hM_le_K : M ≤ K ^ n := le_trans hM_le (Nat.pow_le_pow_left hS_le_K n)
    rw [logENat_coe]
    refine EReal.coe_le_coe_iff.mpr ?_
    by_cases hM0 : M = 0
    · subst hM0
      have h0 : Real.log ((0 : ℕ) : ℝ) * ((n : ℝ))⁻¹ = 0 := by simp
      rw [h0]
      by_cases hK0 : K = 0
      · subst hK0; simp
      · have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hK0
        exact Real.log_nonneg hK1
    · have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM0)
      have hlog : Real.log (M : ℝ) ≤ (n : ℝ) * Real.log (K : ℝ) := by
        calc
          Real.log (M : ℝ) ≤ Real.log ((K ^ n : ℕ) : ℝ) :=
            Real.log_le_log hM_pos (Nat.cast_le.mpr hM_le_K)
          _ = Real.log ((K : ℝ) ^ n) := by push_cast; rfl
          _ = (n : ℝ) * Real.log (K : ℝ) := Real.log_pow _ _
      exact (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr (by rw [mul_comm]; exact hlog)

/-- Stars-and-bars bound: the number of `n`-tuples `f : Fin n → Fin (K + 1)` with `∑ i, f i ≤ K`
is at most `(n + K).choose n`. -/
lemma card_nat_tuples_sum_le (n K : ℕ) :
    ((Finset.univ : Finset (Fin n → Fin (K + 1))).filter
      fun f => ∑ i : Fin n, (f i : ℕ) ≤ K).card ≤ (n + K).choose n := by
  classical
  -- Map `f` to the `n`-element subset `{ i + ∑_{j ≤ i} f j : i ∈ Fin n }` of `Fin (n + K)`.
  let pos (f : Fin n → Fin (K + 1)) (i : Fin n) : ℕ :=
    (i : ℕ) + ∑ j ∈ Finset.univ.filter (· ≤ i), (f j : ℕ)
  have hstrict : ∀ f, StrictMono (pos f) := by
    intro f i j hij
    have hsub : Finset.univ.filter (· ≤ i) ⊆ Finset.univ.filter (· ≤ j) := by
      intro k hk
      rw [Finset.mem_filter] at hk ⊢
      exact ⟨Finset.mem_univ _, le_trans hk.2 (le_of_lt hij)⟩
    have hsum := Finset.sum_le_sum_of_subset hsub (f := fun k => (f k : ℕ))
    have hij' : (i : ℕ) < (j : ℕ) := hij
    simp only [pos]
    omega
  let img (f : Fin n → Fin (K + 1)) : Finset ℕ := Finset.univ.image (pos f)
  have himg_mem : ∀ f ∈ (Finset.univ : Finset (Fin n → Fin (K + 1))).filter
      (fun f => ∑ i : Fin n, (f i : ℕ) ≤ K),
      img f ∈ (Finset.range (n + K)).powersetCard n := by
    intro f hf
    have hsumK : ∑ i : Fin n, (f i : ℕ) ≤ K := (Finset.mem_filter.mp hf).2
    rw [Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      rw [Finset.mem_range]
      have hsum_le : ∑ j ∈ Finset.univ.filter (· ≤ i), (f j : ℕ) ≤ ∑ j : Fin n, (f j : ℕ) :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      have hi : (i : ℕ) < n := i.2
      change (i : ℕ) + ∑ j ∈ Finset.univ.filter (· ≤ i), (f j : ℕ) < n + K
      omega
    · rw [Finset.card_image_of_injective _ (hstrict f).injective, Finset.card_univ, Fintype.card_fin]
  have hinj : Set.InjOn img ((Finset.univ : Finset (Fin n → Fin (K + 1))).filter
      fun f => ∑ i : Fin n, (f i : ℕ) ≤ K) := by
    intro f₁ _ f₂ _ heq
    have hpos_eq : ∀ i : Fin n, pos f₁ i = pos f₂ i := by
      intro i
      have hrank : ∀ (f : Fin n → Fin (K + 1)) (k : Fin n),
          ((img f).filter (· < pos f k)).card = (k : ℕ) := by
        intro f k
        have hfilt : (img f).filter (· < pos f k) =
            (Finset.univ.filter (· < k)).image (pos f) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_image, img, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨j, rfl⟩, hlt⟩
            exact ⟨j, (hstrict f).lt_iff_lt.mp hlt, rfl⟩
          · rintro ⟨j, hlt, rfl⟩
            exact ⟨⟨j, rfl⟩, hstrict f hlt⟩
        rw [hfilt, Finset.card_image_of_injective _ (hstrict f).injective]
        have hlt_card : (Finset.univ.filter fun j : Fin n => j < k).card = (k : ℕ) := by
          have : (Finset.univ.filter fun j : Fin n => j < k) = Finset.Iio k := by
            ext j; simp
          rw [this, Fin.card_Iio]
        exact hlt_card
      have hmem2 : pos f₁ i ∈ img f₂ := by rw [← heq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      rcases Finset.mem_image.mp hmem2 with ⟨j, _, hj⟩
      have hr1 := hrank f₁ i
      have hr2 := hrank f₂ j
      rw [heq, ← hj] at hr1
      have : i = j := Fin.ext (hr1.symm.trans hr2)
      rw [← hj, this]
    funext i
    apply Fin.ext
    -- Prefix sums `∑_{j ≤ i} f₁ j = ∑_{j ≤ i} f₂ j` for all `i`.
    have hpref : ∀ k : Fin n,
        ∑ j ∈ Finset.univ.filter (· ≤ k), (f₁ j : ℕ) =
        ∑ j ∈ Finset.univ.filter (· ≤ k), (f₂ j : ℕ) := by
      intro k
      have h := hpos_eq k
      simp only [pos] at h
      omega
    rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | hipos
    · have hfilt : Finset.univ.filter (· ≤ i) = {i} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hle; exact Fin.ext (by omega)
        · rintro rfl; exact le_rfl
      have h := hpref i
      rw [hfilt, Finset.sum_singleton, Finset.sum_singleton] at h
      exact h
    · let prev : Fin n := ⟨(i : ℕ) - 1, by omega⟩
      have hsplit : Finset.univ.filter (· ≤ i) = insert i (Finset.univ.filter (· ≤ prev)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hle
          by_cases hji : j = i
          · left; exact hji
          · right
            have hlt : (j : ℕ) < (i : ℕ) := lt_of_le_of_ne hle (fun h => hji (Fin.ext h))
            exact Nat.le_sub_one_of_lt hlt
        · rintro (rfl | hle)
          · exact le_rfl
          · exact le_trans hle (show (prev : ℕ) ≤ (i : ℕ) by dsimp [prev]; omega)
      have hnotmem : i ∉ Finset.univ.filter (· ≤ prev) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
        change ¬ ((i : ℕ) ≤ (i : ℕ) - 1)
        omega
      have h1 := hpref i
      have h2 := hpref prev
      rw [hsplit, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem] at h1
      omega
  calc
    ((Finset.univ : Finset (Fin n → Fin (K + 1))).filter
      fun f => ∑ i : Fin n, (f i : ℕ) ≤ K).card
      ≤ ((Finset.range (n + K)).powersetCard n).card := Finset.card_le_card_of_injOn img himg_mem hinj
    _ = (n + K).choose n := by rw [Finset.card_powersetCard, Finset.card_range]

/-- Elementary binomial coefficient log bound:
`log ((n + K).choose n) ≤ n * log (e * (1 + K / n))` for `n > 0`. -/
lemma log_choose_add_le {n K : ℕ} (hn : 0 < n) :
    Real.log (((n + K).choose n : ℕ) : ℝ) ≤
      (n : ℝ) * Real.log (Real.exp 1 * (1 + (K : ℝ) / (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpos_ch : (0 : ℝ) < ((n + K).choose n : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right n K))
  -- Use `((n + K).choose n) * x^n ≤ (1 + x)^(n + K)` at `x = n / (n + K)`?
  -- Even simpler: `((n + K).choose n) ≤ (n + K)^n / n!`, and `n! ≥ (n / e)^n`,
  -- i.e. `((n + K).choose n) * n^n ≤ (n + K)^n * e^n`? Wait: `n^n / n! ≤ e^n`!
  -- Because `e^n = ∑_{k=0}^∞ n^k / k! ≥ n^n / n!`! That's a 1-line proof!
  have hfact : ((n : ℝ) ^ n) / (Nat.factorial n : ℝ) ≤ Real.exp (n : ℝ) := by
    have hsum : ∑ i ∈ Finset.range (n + 1), (n : ℝ) ^ i / (Nat.factorial i : ℝ) ≤ Real.exp (n : ℝ) :=
      Real.sum_le_exp_of_nonneg (Nat.cast_nonneg n) (n + 1)
    have hterm : ((n : ℝ) ^ n) / (Nat.factorial n : ℝ) ≤
        ∑ i ∈ Finset.range (n + 1), ((n : ℝ) ^ i) / (Nat.factorial i : ℝ) :=
      Finset.single_le_sum (f := fun i => (n : ℝ) ^ i / (Nat.factorial i : ℝ))
        (fun i _ => div_nonneg (pow_nonneg (Nat.cast_nonneg n) i) (Nat.cast_nonneg _))
        (Finset.mem_range.mpr (Nat.lt_succ_self n))
    exact le_trans hterm hsum
  have hch_le : (((n + K).choose n : ℕ) : ℝ) ≤ (Real.exp 1 * (1 + (K : ℝ) / (n : ℝ))) ^ n := by
    have h1_nat : (n + K).choose n * Nat.factorial n ≤ (n + K) ^ n := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow (n + K) n
    have h1 : (((n + K).choose n : ℕ) : ℝ) * (Nat.factorial n : ℝ) ≤ ((n + K : ℕ) : ℝ) ^ n := by
      exact_mod_cast h1_nat
    have hfact_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have h2 : (((n + K).choose n : ℕ) : ℝ) ≤ ((n + K : ℕ) : ℝ) ^ n / (Nat.factorial n : ℝ) :=
      (le_div_iff₀ hfact_pos).mpr h1
    have h3 : ((n + K : ℕ) : ℝ) ^ n / (Nat.factorial n : ℝ) =
        ((1 + (K : ℝ) / (n : ℝ)) ^ n) * ((n : ℝ) ^ n / (Nat.factorial n : ℝ)) := by
      have hadd : ((n + K : ℕ) : ℝ) = (n : ℝ) * (1 + (K : ℝ) / (n : ℝ)) := by
        push_cast; field_simp [hn_pos.ne']
      rw [hadd, mul_pow]
      ring
    calc
      (((n + K).choose n : ℕ) : ℝ)
        ≤ ((1 + (K : ℝ) / (n : ℝ)) ^ n) * ((n : ℝ) ^ n / (Nat.factorial n : ℝ)) := by
            rw [← h3]; exact h2
      _ ≤ ((1 + (K : ℝ) / (n : ℝ)) ^ n) * Real.exp (n : ℝ) :=
            mul_le_mul_of_nonneg_left hfact (by positivity)
      _ = (Real.exp 1 * (1 + (K : ℝ) / (n : ℝ))) ^ n := by
            rw [mul_pow, ← Real.exp_nat_mul, mul_one, mul_comm]
  calc
    Real.log (((n + K).choose n : ℕ) : ℝ)
      ≤ Real.log ((Real.exp 1 * (1 + (K : ℝ) / (n : ℝ))) ^ n) := Real.log_le_log hpos_ch hch_le
    _ = (n : ℝ) * Real.log (Real.exp 1 * (1 + (K : ℝ) / (n : ℝ))) := Real.log_pow _ _

/-- Cost-constrained abstract upper bound (Section III, eq. (3)):
under polynomial packing growth and existence of a free letter, for sufficiently large `m = n / s`,
`log M / n ≤ F(c₀ / √m, Γ) + C_up * log L`. -/
lemma cost_upper_bound_abstract (h : X → X → ℝ) (A : X → X → ℝ) (c : X → ℝ)
    (hnonneg : ∀ x y, 0 ≤ h x y) (hself : ∀ x, h x x = 0)
    (hsymm : ∀ x y, h x y = h y x) (htri : ∀ x y z, h x z ≤ h x y + h y z)
    (hrel : ∀ x y, h x y ^ 2 = 2 - 2 * A x y)
    (hc_nonneg : ∀ x, 0 ≤ c x) {x₀ : X} (hx₀ : c x₀ = 0)
    {C D Γ : ℝ} (hG : HasPolyPackingGrowth h c C D) (hΓ : 0 < Γ)
    {n M : ℕ} {s κ c₀ : ℝ} (hn : 0 < n) (hs : 0 < s) (hc₀ : 0 < c₀)
    (hκ : 4 * c₀ ^ 2 < κ)
    (hm_large : max (max (4 * c₀ ^ 2) (c₀ ^ 2 + 1)) (Real.exp 3) ≤ (n : ℝ) / s)
    (code : Fin M → (Fin n → X))
    (hcost : ∀ i : Fin M, ∑ k : Fin n, c (code i k) ≤ (n : ℝ) * Γ)
    (haff : ∀ i j : Fin M, i ≠ j → ∏ k : Fin n, A (code i k) (code j k) ≤ Real.exp (-κ * s)) :
    Real.log (M : ℝ) / (n : ℝ) ≤
      costEnvelope h c (c₀ / Real.sqrt ((n : ℝ) / s)) Γ +
      (Real.log (Real.exp 1 * (2 + Γ)) + 1 +
        (Real.log C + D * Real.log (1 + Γ) + D * |Real.log c₀| + D) / Γ) *
        Real.log (Real.log ((n : ℝ) / s)) := by
  classical
  set m : ℝ := (n : ℝ) / s
  set L : ℝ := Real.log m
  set r : ℝ := c₀ / Real.sqrt m
  have hm_ge1 : 4 * c₀ ^ 2 ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm_large
  have hm_ge2 : c₀ ^ 2 + 1 ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm_large
  have hm_ge_e3 : Real.exp 3 ≤ m := le_trans (le_max_right _ _) hm_large
  have hm_pos : 0 < m := lt_of_lt_of_le (Real.exp_pos 3) hm_ge_e3
  have hL_ge3 : 3 ≤ L := by
    have := Real.log_le_log (Real.exp_pos 3) hm_ge_e3
    rwa [Real.log_exp] at this
  have hL_pos : 0 < L := by linarith
  have hlogL_ge1 : 1 ≤ Real.log L := by
    have he1 : Real.exp 1 ≤ 3 := by
      have h := Real.exp_one_lt_d9
      linarith
    have := Real.log_le_log (Real.exp_pos 1) (le_trans he1 hL_ge3)
    rwa [Real.log_exp] at this
  have hr_pos : 0 < r := div_pos hc₀ (Real.sqrt_pos.mpr hm_pos)
  have hr_lt1 : r < 1 := by
    rw [div_lt_one (Real.sqrt_pos.mpr hm_pos)]
    have hsq : c₀ ^ 2 < m := by linarith
    have := Real.sqrt_lt_sqrt (sq_nonneg c₀) hsq
    rwa [Real.sqrt_sq hc₀.le] at this
  set C_up : ℝ := Real.log (Real.exp 1 * (2 + Γ)) + 1 +
    (Real.log C + D * Real.log (1 + Γ) + D * |Real.log c₀| + D) / Γ
  have hC_up_nn : 0 ≤ C_up := by
    have h1 : 0 ≤ Real.log (Real.exp 1 * (2 + Γ)) := Real.log_nonneg (by
      have he : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      nlinarith)
    have h2 : 0 ≤ Real.log C := Real.log_nonneg hG.1
    have h3 : 0 ≤ Real.log (1 + Γ) := Real.log_nonneg (by linarith)
    have h4 : 0 ≤ D := by linarith [hG.2.1]
    have h5 : 0 ≤ |Real.log c₀| := abs_nonneg _
    have h6 : 0 ≤ (Real.log C + D * Real.log (1 + Γ) + D * |Real.log c₀| + D) / Γ := by positivity
    linarith
  by_cases hM0 : M = 0
  · subst hM0
    simp only [Nat.cast_zero, Real.log_zero, zero_div]
    have hF0 := costEnvelope_nonneg hG hx₀ hr_pos hr_lt1 hΓ.le
    nlinarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM0)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  -- Round each coordinate cost upward to a multiple `k / L` of `1 / L`.
  set K : ℕ := Nat.floor ((n : ℝ) * (L * Γ + 1))
  let lvl (i : Fin M) (k : Fin n) : ℕ := Nat.ceil (L * c (code i k))
  have hlvl_sum : ∀ i : Fin M, ∑ k : Fin n, lvl i k ≤ K := by
    intro i
    refine Nat.le_floor ?_
    have hstep : ∀ k : Fin n, (lvl i k : ℝ) ≤ L * c (code i k) + 1 := fun k =>
      le_of_lt (Nat.ceil_lt_add_one (mul_nonneg hL_pos.le (hc_nonneg _)))
    calc
      ((∑ k : Fin n, lvl i k : ℕ) : ℝ)
        = ∑ k : Fin n, (lvl i k : ℝ) := by push_cast; rfl
      _ ≤ ∑ k : Fin n, (L * c (code i k) + 1) := Finset.sum_le_sum fun k _ => hstep k
      _ = L * (∑ k : Fin n, c (code i k)) + (n : ℝ) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, mul_one]
      _ ≤ L * ((n : ℝ) * Γ) + (n : ℝ) := by
            linarith [mul_le_mul_of_nonneg_left (hcost i) hL_pos.le]
      _ = (n : ℝ) * (L * Γ + 1) := by ring
  let lvlFin (i : Fin M) : Fin n → Fin (K + 1) := fun k =>
    ⟨lvl i k, Nat.lt_succ_of_le (le_trans
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)) (hlvl_sum i))⟩
  let validLvls : Finset (Fin n → Fin (K + 1)) :=
    Finset.univ.filter fun f => ∑ k : Fin n, (f k : ℕ) ≤ K
  have hlvlFin_mem : ∀ i : Fin M, lvlFin i ∈ validLvls := fun i =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlvl_sum i⟩
  -- For each valid level sequence `f ∈ validLvls`, bound the fiber size `|{i | lvlFin i = f}|`.
  have hfiber_le : ∀ f ∈ validLvls,
      Real.log (((Finset.univ.filter fun i : Fin M => lvlFin i = f).card : ℕ) : ℝ) ≤
        (n : ℝ) * costEnvelope h c r (Γ + 1 / L) := by
    intro f hf
    set Fset := Finset.univ.filter fun i : Fin M => lvlFin i = f
    by_cases hF0 : Fset.card = 0
    · rw [hF0]; simp only [Nat.cast_zero, Real.log_zero]
      exact mul_nonneg hn_pos.le (costEnvelope_nonneg hG hx₀ hr_pos hr_lt1 (by positivity))
    -- Construct a maximal `r`-packing `S k` for letters of cost `≤ (f k : ℝ) / L`.
    have hexS : ∀ k : Fin n, ∃ S : Finset X,
        IsCostPacking h c r ((f k : ℝ) / L) S ∧
        ∀ x : X, c x ≤ (f k : ℝ) / L → ∃ y ∈ S, h x y ≤ r := by
      intro k
      have hb0 : 0 ≤ (f k : ℝ) / L := by positivity
      have hlt := costPackingNumber_lt_top_of_growth hG hr_pos hr_lt1 hb0
      set Pk := (costPackingNumber h c r ((f k : ℝ) / L)).toNat
      have hfin : ∀ S : Finset X, IsPacking h r S → (∀ x ∈ S, c x ≤ (f k : ℝ) / L) → S.card ≤ Pk := by
        intro S hSp hSc
        have hle : (S.card : ENat) ≤ (Pk : ENat) := by
          rw [ENat.natCast_toNat hlt.ne]
          exact le_iSup₂_of_le S ⟨hSp, hSc⟩ le_rfl
        exact Nat.cast_le.mp hle
      rcases exists_maximal_packing_subset h hself hsymm (fun x => c x ≤ (f k : ℝ) / L) hr_pos.le hfin with
        ⟨S, hSp, hSc, hcov⟩
      exact ⟨S, ⟨hSp, hSc⟩, hcov⟩
    choose S hS_pack hS_cov using hexS
    -- Apply `quantization_card_le` to the subcode indexed by `Fset`.
    let eF : Fin Fset.card ≃ {i : Fin M // i ∈ Fset} := (Fintype.equivFinOfCardEq (Fintype.card_coe Fset)).symm
    have hF_card_le : Fset.card ≤ ∏ k : Fin n, (S k).card := by
      refine quantization_card_le h A hnonneg hrel htri hsymm hn hs hc₀ hκ hm_ge1
        (fun j => code (eF j).1) ?_ S ?_
      · intro i j hij
        exact haff _ _ (fun heq => hij (eF.injective (Subtype.ext heq)))
      · intro j k
        have hj : lvlFin (eF j).1 = f := (Finset.mem_filter.mp (eF j).2).2
        have hfk : lvl (eF j).1 k = (f k : ℕ) := congrArg (fun g => (g k : ℕ)) hj
        have hc_le : c (code (eF j).1 k) ≤ (f k : ℝ) / L := by
          rw [le_div_iff₀ hL_pos, mul_comm, ← hfk]
          exact Nat.le_ceil _
        exact hS_cov k (code (eF j).1 k) hc_le
    -- Each `(S k).card ≤ costPackingReal h c r ((f k : ℝ) / L)`.
    have hS_le : ∀ k : Fin n, ((S k).card : ℝ) ≤ costPackingReal h c r ((f k : ℝ) / L) := by
      intro k
      have hb0 : 0 ≤ (f k : ℝ) / L := by positivity
      have hlt := costPackingNumber_lt_top_of_growth hG hr_pos hr_lt1 hb0
      have hle : ((S k).card : ENat) ≤ ((costPackingNumber h c r ((f k : ℝ) / L)).toNat : ENat) := by
        rw [ENat.natCast_toNat hlt.ne]
        exact le_iSup₂_of_le (S k) (hS_pack k) le_rfl
      unfold costPackingReal
      exact Nat.cast_le.mpr (Nat.cast_le.mp hle)
    have hF_pos : (0 : ℝ) < (Fset.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hF0)
    have hprod_le : (Fset.card : ℝ) ≤ ∏ k : Fin n, costPackingReal h c r ((f k : ℝ) / L) :=
      le_trans (Nat.cast_le.mpr hF_card_le) (by
        rw [Nat.cast_prod]
        exact finset_prod_le_prod_of_nonneg Finset.univ (fun k _ => Nat.cast_nonneg _) (fun k _ => hS_le k))
    have hlog_le : Real.log (Fset.card : ℝ) ≤
        ∑ k : Fin n, Real.log (costPackingReal h c r ((f k : ℝ) / L)) := by
      have hpos_k : ∀ k : Fin n, costPackingReal h c r ((f k : ℝ) / L) ≠ 0 := fun k =>
        (lt_of_lt_of_le zero_lt_one (one_le_costPackingReal hG hx₀ hr_pos hr_lt1 (by positivity))).ne'
      calc
        Real.log (Fset.card : ℝ)
          ≤ Real.log (∏ k : Fin n, costPackingReal h c r ((f k : ℝ) / L)) :=
              Real.log_le_log hF_pos hprod_le
        _ = ∑ k : Fin n, Real.log (costPackingReal h c r ((f k : ℝ) / L)) :=
              Real.log_prod fun k _ => hpos_k k
    -- Bound the average by `costEnvelope h c r (Γ + 1 / L)`.
    have havg : (1 / (n : ℝ)) * ∑ k : Fin n, Real.log (costPackingReal h c r ((f k : ℝ) / L)) ≤
        costEnvelope h c r (Γ + 1 / L) := by
      have hbdd := (costEnvelope_bddAbove_and_le hG hx₀ hr_pos hr_lt1 (by positivity : 0 ≤ Γ + 1 / L)).1
      refine le_csSup hbdd ?_
      refine ⟨n, fun _ => 1 / (n : ℝ), fun k => (f k : ℝ) / L,
        fun _ => by positivity, ?_, fun _ => by positivity, ?_, ?_⟩
      · simp [hn_pos.ne']
      · have hfsum : ((∑ k : Fin n, (f k : ℕ) : ℕ) : ℝ) ≤ (K : ℝ) :=
          Nat.cast_le.mpr (Finset.mem_filter.mp hf).2
        have hK_le : (K : ℝ) ≤ (n : ℝ) * (L * Γ + 1) :=
          Nat.floor_le (by positivity)
        calc
          ∑ k : Fin n, (1 / (n : ℝ)) * ((f k : ℝ) / L)
            = ((∑ k : Fin n, (f k : ℕ) : ℕ) : ℝ) / ((n : ℝ) * L) := by
                simp only [Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
                refine Finset.sum_congr rfl fun k _ => by ring
          _ ≤ ((n : ℝ) * (L * Γ + 1)) / ((n : ℝ) * L) :=
                div_le_div_of_nonneg_right (le_trans hfsum hK_le) (by positivity)
          _ = Γ + 1 / L := by field_simp [hn_pos.ne', hL_pos.ne']
      · rw [Finset.mul_sum]
    have hmul := mul_le_mul_of_nonneg_left havg hn_pos.le
    rw [← mul_assoc, mul_one_div_cancel hn_pos.ne', one_mul] at hmul
    exact le_trans hlog_le hmul
  -- Sum over `f ∈ validLvls`: `M ≤ |validLvls| * exp(n * F(r, Γ + 1/L))`.
  have hM_sum : (M : ℝ) ≤ (validLvls.card : ℝ) * Real.exp ((n : ℝ) * costEnvelope h c r (Γ + 1 / L)) := by
    have hpart : M = ∑ f ∈ validLvls, (Finset.univ.filter fun i : Fin M => lvlFin i = f).card := by
      have h := Finset.card_eq_sum_card_fiberwise (f := lvlFin) (s := Finset.univ) (t := validLvls)
        (fun i _ => hlvlFin_mem i)
      simpa using h
    have hterm : ∀ f ∈ validLvls,
        ((Finset.univ.filter fun i : Fin M => lvlFin i = f).card : ℝ) ≤
          Real.exp ((n : ℝ) * costEnvelope h c r (Γ + 1 / L)) := by
      intro f hf
      by_cases h0 : (Finset.univ.filter fun i : Fin M => lvlFin i = f).card = 0
      · rw [h0]; simp [(Real.exp_pos _).le]
      · have hpos : (0 : ℝ) < ((Finset.univ.filter fun i : Fin M => lvlFin i = f).card : ℝ) :=
          Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
        rw [← Real.exp_log hpos]
        exact Real.exp_le_exp.mpr (hfiber_le f hf)
    calc
      (M : ℝ) = ∑ f ∈ validLvls, ((Finset.univ.filter fun i : Fin M => lvlFin i = f).card : ℝ) := by
        exact_mod_cast hpart
      _ ≤ ∑ _f ∈ validLvls, Real.exp ((n : ℝ) * costEnvelope h c r (Γ + 1 / L)) :=
        Finset.sum_le_sum hterm
      _ = (validLvls.card : ℝ) * Real.exp ((n : ℝ) * costEnvelope h c r (Γ + 1 / L)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
  -- Take logs and combine with stars-and-bars + concavity + Jensen growth bound.
  have hvalid_pos : (0 : ℝ) < (validLvls.card : ℝ) := by
    have hne : validLvls.Nonempty := ⟨lvlFin ⟨0, Nat.pos_of_ne_zero hM0⟩, hlvlFin_mem _⟩
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  have hlogM : Real.log (M : ℝ) ≤ Real.log (validLvls.card : ℝ) +
      (n : ℝ) * costEnvelope h c r (Γ + 1 / L) := by
    calc
      Real.log (M : ℝ)
        ≤ Real.log ((validLvls.card : ℝ) * Real.exp ((n : ℝ) * costEnvelope h c r (Γ + 1 / L))) :=
          Real.log_le_log hM_pos hM_sum
      _ = Real.log (validLvls.card : ℝ) + (n : ℝ) * costEnvelope h c r (Γ + 1 / L) := by
          rw [Real.log_mul hvalid_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hlog_valid : Real.log (validLvls.card : ℝ) ≤
      (n : ℝ) * (Real.log (Real.exp 1 * (2 + Γ)) + Real.log L) := by
    have h1 : Real.log (validLvls.card : ℝ) ≤ Real.log (((n + K).choose n : ℕ) : ℝ) :=
      Real.log_le_log hvalid_pos (Nat.cast_le.mpr (card_nat_tuples_sum_le n K))
    have h2 := log_choose_add_le (n := n) (K := K) hn
    have hK_div : 1 + (K : ℝ) / (n : ℝ) ≤ (2 + Γ) * L := by
      have hK_le : (K : ℝ) ≤ (n : ℝ) * (L * Γ + 1) := Nat.floor_le (by positivity)
      have hdiv : (K : ℝ) / (n : ℝ) ≤ L * Γ + 1 := (div_le_iff₀ hn_pos).mpr (by linarith)
      nlinarith
    have h3 : Real.log (Real.exp 1 * (1 + (K : ℝ) / (n : ℝ))) ≤
        Real.log (Real.exp 1 * (2 + Γ)) + Real.log L := by
      calc
        Real.log (Real.exp 1 * (1 + (K : ℝ) / (n : ℝ)))
          ≤ Real.log (Real.exp 1 * ((2 + Γ) * L)) :=
              Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left hK_div (Real.exp_pos 1).le)
        _ = Real.log ((Real.exp 1 * (2 + Γ)) * L) := by ring_nf
        _ = Real.log (Real.exp 1 * (2 + Γ)) + Real.log L :=
              Real.log_mul (by positivity) hL_pos.ne'
    exact le_trans (le_trans h1 h2) (mul_le_mul_of_nonneg_left h3 hn_pos.le)
  -- Concavity + Jensen bound on `F(r, Γ + 1/L) - F(r, Γ) ≤ F(r, Γ) / (L * Γ)`.
  have hF_add : costEnvelope h c r (Γ + 1 / L) ≤
      costEnvelope h c r Γ + (Real.log C + D * Real.log (1 + Γ) + D * |Real.log c₀| + D) / Γ := by
    have hconc := costEnvelope_add_le hG hx₀ hr_pos hr_lt1 hΓ (by positivity : 0 ≤ 1 / L)
    have hjen := (costEnvelope_bddAbove_and_le hG hx₀ hr_pos hr_lt1 hΓ.le).2
    have hlog_inv_r : Real.log (1 / r) ≤ |Real.log c₀| + L := by
      have h1 : Real.log (1 / r) = Real.log (Real.sqrt m) - Real.log c₀ := by
        simp only [r, one_div, inv_div]
        exact Real.log_div (Real.sqrt_pos.mpr hm_pos).ne' hc₀.ne'
      have h2 : Real.log (Real.sqrt m) = L / 2 := by
        rw [Real.log_sqrt hm_pos.le]
      have h3 : -Real.log c₀ ≤ |Real.log c₀| := neg_le_abs _
      linarith
    have hD : 0 ≤ D := by linarith [hG.2.1]
    have hF_le : costEnvelope h c r Γ ≤
        (Real.log C + D * Real.log (1 + Γ) + D * |Real.log c₀| + D) * L := by
      have hC0 : 0 ≤ Real.log C := Real.log_nonneg hG.1
      have hG0 : 0 ≤ Real.log (1 + Γ) := Real.log_nonneg (by linarith)
      have habs : 0 ≤ |Real.log c₀| := abs_nonneg _
      have h1 : Real.log C + D * Real.log (1 + Γ) + D * Real.log (1 / r) ≤
          Real.log C + D * Real.log (1 + Γ) + D * |Real.log c₀| + D * L := by nlinarith
      have h2 : Real.log C + D * Real.log (1 + Γ) + D * |Real.log c₀| ≤
          (Real.log C + D * Real.log (1 + Γ) + D * |Real.log c₀|) * L :=
        le_mul_of_one_le_right (by positivity) (by linarith)
      linarith
    have hdiv_le : (1 / L) / Γ * costEnvelope h c r Γ ≤
        (Real.log C + D * Real.log (1 + Γ) + D * |Real.log c₀| + D) / Γ := by
      have h1 : (1 / L) / Γ * ((Real.log C + D * Real.log (1 + Γ) + D * |Real.log c₀| + D) * L) =
          (Real.log C + D * Real.log (1 + Γ) + D * |Real.log c₀| + D) / Γ := by
        field_simp [hL_pos.ne', hΓ.ne']
      calc
        (1 / L) / Γ * costEnvelope h c r Γ
          ≤ (1 / L) / Γ * ((Real.log C + D * Real.log (1 + Γ) + D * |Real.log c₀| + D) * L) :=
            mul_le_mul_of_nonneg_left hF_le (by positivity)
        _ = (Real.log C + D * Real.log (1 + Γ) + D * |Real.log c₀| + D) / Γ := h1
    linarith
  -- Combine everything and divide by `n`.
  rw [div_le_iff₀ hn_pos]
  have h1 : Real.log (Real.exp 1 * (2 + Γ)) + Real.log L +
      (Real.log C + D * Real.log (1 + Γ) + D * |Real.log c₀| + D) / Γ ≤ C_up * Real.log L := by
    have hC1 : 0 ≤ Real.log (Real.exp 1 * (2 + Γ)) := Real.log_nonneg (by
      have he : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      nlinarith)
    have hC2 : 0 ≤ (Real.log C + D * Real.log (1 + Γ) + D * |Real.log c₀| + D) / Γ := by
      have h2 : 0 ≤ Real.log C := Real.log_nonneg hG.1
      have h3 : 0 ≤ Real.log (1 + Γ) := Real.log_nonneg (by linarith)
      have h4 : 0 ≤ D := by linarith [hG.2.1]
      positivity
    simp only [C_up]
    nlinarith
  nlinarith

end Quantization

end InfoTheory.PaperProofs.IdentificationEntropy
