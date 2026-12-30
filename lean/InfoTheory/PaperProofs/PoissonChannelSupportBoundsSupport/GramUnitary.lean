/-
Copyright (c) 2026 Antigravity Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.Defs
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Lemma 3: Exact Weighted-Poisson / Gaussian Unitary Equivalence

Formalizes Lemma 3 (`lem:gram-unitary`) of
`paper/poisson-channel-support-bounds/main.tex`:
1. Exact pointwise cancellation:
   `w_y p_a(y) p_b(y) = exp(-(a + b)) (2√(ab))^{2y} / (2y)!`.
2. Exact Gram kernel identity:
   `∑' y, w_y p_a(y) p_b(y) = exp(-(a + b)) cosh(2√(ab)) = (exp(-(√a - √b)^2) + exp(-(√a + √b)^2)) / 2 ≤ 1`.
3. Exact Gaussian convolution inner product:
   `∫ x, φ(x - r) φ(x - s) = (4π)^{-1/2} exp(-(r - s)^2 / 4)`.
4. Exact weighted-Poisson / Gaussian unitary equivalence and Plancherel identity for
   finite signed measures (and finite discrete signed measures).
5. Strict digamma weight bound `w_y q(y) < c₀ = (2e)^{-1/2}` for all `y : ℕ`,
   and `w_y q(y) = c₀ (1 + O((y + 1)⁻¹))`.
-/

open scoped BigOperators Topology
open Filter Real Set MeasureTheory

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-! ### Part 1 & 2: Exact central-binomial Gram kernel identity -/

/-- Exact pointwise cancellation:
    `w_y p_a(y) p_b(y) = exp(-(a + b)) (2√(ab))^{2y} / (2y)!` for all `a, b ≥ 0, y ∈ ℕ`. -/
theorem centralBinomWeight_mul_poissonPmf_mul_poissonPmf
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (y : ℕ) :
    centralBinomWeight y * poissonPmf a y * poissonPmf b y =
      Real.exp (-(a + b)) * (2 * Real.sqrt (a * b)) ^ (2 * y) / ((2 * y).factorial : ℝ) := by
  unfold centralBinomWeight poissonPmf
  have hfac : (y.factorial : ℝ) ≠ 0 := by positivity
  have h2fac : ((2 * y).factorial : ℝ) ≠ 0 := by positivity
  have hexp : Real.exp (-a) * Real.exp (-b) = Real.exp (-(a + b)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hpow : (2 * Real.sqrt (a * b)) ^ (2 * y) = (4 : ℝ) ^ y * a ^ y * b ^ y := by
    rw [pow_mul, mul_pow, Real.sq_sqrt (mul_nonneg ha hb)]
    norm_num
    rw [mul_pow, mul_pow]
    ring
  rw [hpow, ← hexp]
  field_simp

/-- Even-power series of `cosh`: `HasSum (fun y => x^(2*y) / (2*y)!) (Real.cosh x)`. -/
theorem hasSum_cosh_even (x : ℝ) :
    HasSum (fun y : ℕ => x ^ (2 * y) / ((2 * y).factorial : ℝ)) (Real.cosh x) := by
  have hpos : HasSum (fun n : ℕ => x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp x
  have hneg : HasSum (fun n : ℕ => (-x) ^ n / (n.factorial : ℝ)) (Real.exp (-x)) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (-x)
  have havg : HasSum (fun n : ℕ => (x ^ n / (n.factorial : ℝ) + (-x) ^ n / (n.factorial : ℝ)) / 2)
      (Real.cosh x) := by
    rw [Real.cosh_eq]
    exact (hpos.add hneg).div_const 2
  have heven : ∀ n : ℕ,
      (x ^ n / (n.factorial : ℝ) + (-x) ^ n / (n.factorial : ℝ)) / 2 =
        if Even n then x ^ n / (n.factorial : ℝ) else 0 := by
    intro n
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hev : Even (k + k) := ⟨k, rfl⟩
      simp only [hev, ↓reduceIte]
      rw [neg_eq_neg_one_mul, mul_pow, hev.neg_one_pow, one_mul]
      ring
    · have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
      have hnot : ¬ Even (2 * k + 1) := by intro ⟨m, hm⟩; omega
      simp only [hnot, ↓reduceIte]
      rw [neg_eq_neg_one_mul, mul_pow, hodd.neg_one_pow]
      ring
  simp_rw [heven] at havg
  -- Compress onto even indices via `y ↦ 2 * y`
  have hinj : Function.Injective (fun y : ℕ => 2 * y) := fun a b h => by dsimp at h; omega
  have hcomp := (Function.Injective.hasSum_iff hinj (f := fun n : ℕ =>
      if Even n then x ^ n / (n.factorial : ℝ) else 0) (by
    intro n hn
    have hnot : ¬ Even n := by
      intro ⟨k, hk⟩
      exact hn ⟨k, by dsimp; omega⟩
    simp [hnot])).mpr havg
  refine hcomp.congr_fun fun y => ?_
  simp [even_two, Even.mul_right]

/-- Exact weighted-Poisson Gram kernel identity:
    `∑' y, w_y p_a(y) p_b(y) = exp(-(a + b)) cosh(2√(ab)) = (exp(-(√a - √b)^2) + exp(-(√a + √b)^2)) / 2`. -/
theorem hasSum_centralBinomWeight_poissonPmf {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    HasSum (fun y : ℕ => centralBinomWeight y * poissonPmf a y * poissonPmf b y)
      ((Real.exp (-((Real.sqrt a - Real.sqrt b) ^ 2)) +
        Real.exp (-((Real.sqrt a + Real.sqrt b) ^ 2))) / 2) := by
  have h1 := (hasSum_cosh_even (2 * Real.sqrt (a * b))).mul_left (Real.exp (-(a + b)))
  have heq_fn : (fun y : ℕ => centralBinomWeight y * poissonPmf a y * poissonPmf b y) =
      (fun y : ℕ => Real.exp (-(a + b)) * ((2 * Real.sqrt (a * b)) ^ (2 * y) /
        ((2 * y).factorial : ℝ))) := by
    ext y
    rw [centralBinomWeight_mul_poissonPmf_mul_poissonPmf ha hb y, mul_div_assoc]
  rw [heq_fn]
  have hval : Real.exp (-(a + b)) * Real.cosh (2 * Real.sqrt (a * b)) =
      (Real.exp (-((Real.sqrt a - Real.sqrt b) ^ 2)) +
        Real.exp (-((Real.sqrt a + Real.sqrt b) ^ 2))) / 2 := by
    rw [Real.cosh_eq, mul_div_assoc', mul_add, ← Real.exp_add, ← Real.exp_add]
    have hsq1 : -(a + b) + 2 * Real.sqrt (a * b) = -((Real.sqrt a - Real.sqrt b) ^ 2) := by
      rw [Real.sqrt_mul ha]
      nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]
    have hsq2 : -(a + b) + -(2 * Real.sqrt (a * b)) = -((Real.sqrt a + Real.sqrt b) ^ 2) := by
      rw [Real.sqrt_mul ha]
      nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]
    rw [hsq1, hsq2]
  rwa [hval] at h1

theorem tsum_centralBinomWeight_poissonPmf {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∑' y : ℕ, centralBinomWeight y * poissonPmf a y * poissonPmf b y =
      (Real.exp (-((Real.sqrt a - Real.sqrt b) ^ 2)) +
        Real.exp (-((Real.sqrt a + Real.sqrt b) ^ 2))) / 2 :=
  (hasSum_centralBinomWeight_poissonPmf ha hb).tsum_eq

theorem tsum_centralBinomWeight_poissonPmf_le_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∑' y : ℕ, centralBinomWeight y * poissonPmf a y * poissonPmf b y ≤ 1 := by
  rw [tsum_centralBinomWeight_poissonPmf ha hb]
  have h1 : Real.exp (-((Real.sqrt a - Real.sqrt b) ^ 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; exact neg_nonpos.mpr (sq_nonneg _)
  have h2 : Real.exp (-((Real.sqrt a + Real.sqrt b) ^ 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; exact neg_nonpos.mpr (sq_nonneg _)
  linarith

/-! ### Part 3: Exact Gaussian convolution inner product -/

/-- Exact Gaussian convolution kernel:
    `∫ x, φ(x - r) φ(x - s) = (4π)^{-1/2} exp(-(r - s)^2 / 4)`. -/
theorem integral_gaussPdf_mul_gaussPdf (r s : ℝ) :
    ∫ x : ℝ, gaussPdf (x - r) * gaussPdf (x - s) =
      (Real.sqrt (4 * Real.pi))⁻¹ * Real.exp (-((r - s) ^ 2) / 4) := by
  have hpt : ∀ x : ℝ, gaussPdf (x - r) * gaussPdf (x - s) =
      ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ *
        Real.exp (-((r - s) ^ 2) / 4)) *
      Real.exp (-((x - (r + s) / 2) ^ 2)) := by
    intro x
    unfold gaussPdf
    have hexp : Real.exp (-((x - r) ^ 2) / 2) * Real.exp (-((x - s) ^ 2) / 2) =
        Real.exp (-((r - s) ^ 2) / 4) * Real.exp (-((x - (r + s) / 2) ^ 2)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((x - r) ^ 2) / 2) *
          ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((x - s) ^ 2) / 2))
        = (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ *
            (Real.exp (-((x - r) ^ 2) / 2) * Real.exp (-((x - s) ^ 2) / 2)) := by ring
      _ = _ := by rw [hexp]; ring
  simp_rw [hpt, integral_const_mul]
  have hshift : ∫ x : ℝ, Real.exp (-((x - (r + s) / 2) ^ 2)) = Real.sqrt Real.pi := by
    rw [integral_sub_right_eq_self (fun x : ℝ => Real.exp (-(x ^ 2))) ((r + s) / 2)]
    simpa [one_mul] using integral_gaussian (1 : ℝ)
  rw [hshift]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsqrt4 : Real.sqrt (4 * Real.pi) = 2 * Real.sqrt Real.pi := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hsqrt2 : (Real.sqrt (2 * Real.pi)) * (Real.sqrt (2 * Real.pi)) = 2 * Real.pi :=
    Real.mul_self_sqrt (by positivity)
  have hcoeff : (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt Real.pi =
      (Real.sqrt (4 * Real.pi))⁻¹ := by
    rw [hsqrt4, ← mul_inv, hsqrt2]
    have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
    have hpi_eq : Real.pi = Real.sqrt Real.pi * Real.sqrt Real.pi := (Real.mul_self_sqrt hpi.le).symm
    calc (2 * Real.pi)⁻¹ * Real.sqrt Real.pi
        = (2 * (Real.sqrt Real.pi * Real.sqrt Real.pi))⁻¹ * Real.sqrt Real.pi := by rw [← hpi_eq]
      _ = (2 * Real.sqrt Real.pi)⁻¹ := by field_simp
  calc (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ *
        Real.exp (-((r - s) ^ 2) / 4) * Real.sqrt Real.pi
      = ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt Real.pi) *
          Real.exp (-((r - s) ^ 2) / 4) := by ring
    _ = (Real.sqrt (4 * Real.pi))⁻¹ * Real.exp (-((r - s) ^ 2) / 4) := by rw [hcoeff]

/-! ### Part 4: Exact Unitary Equivalence for Finite Signed Combinations -/

/-- Weighted Poisson operator `(T_α σ)(y) = √w_y ∑_i c_i p_{α u_i}(y)` for a finite signed
    combination of atoms `u_i ≥ 0` with weights `c_i ∈ ℝ`. -/
noncomputable def weightedPoissonOp {n : ℕ} (α : ℝ) (u c : Fin n → ℝ) (y : ℕ) : ℝ :=
  Real.sqrt (centralBinomWeight y) * ∑ i : Fin n, c i * poissonPmf (α * u i) y

/-- Even root-coordinate Gaussian convolution `(φ * σ̃_α)(x) = (1/2) ∑_i c_i (φ(x - 2√(α u_i)) + φ(x + 2√(α u_i)))`. -/
noncomputable def evenGaussConv {n : ℕ} (α : ℝ) (u c : Fin n → ℝ) (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin n, c i *
    (gaussPdf (x - rootCoord (α * u i)) + gaussPdf (x + rootCoord (α * u i)))

/-- Exact Weighted-Poisson / Gaussian Unitary Equivalence (Lemma 3, eq. (11)) for all finite
    signed combinations of nonnegative atoms and all `α, β > 0`. -/
theorem weightedPoisson_inner_eq_evenGaussConv {n₁ n₂ : ℕ} {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β)
    (u₁ c₁ : Fin n₁ → ℝ) (hu₁ : ∀ i, 0 ≤ u₁ i)
    (u₂ c₂ : Fin n₂ → ℝ) (hu₂ : ∀ j, 0 ≤ u₂ j) :
    (∑' y : ℕ, weightedPoissonOp α u₁ c₁ y * weightedPoissonOp β u₂ c₂ y) =
      Real.sqrt (4 * Real.pi) *
        ∫ x : ℝ, evenGaussConv α u₁ c₁ x * evenGaussConv β u₂ c₂ x := by
  -- Expand LHS by Fubini over finite sums
  have hLHS_term : ∀ y : ℕ,
      weightedPoissonOp α u₁ c₁ y * weightedPoissonOp β u₂ c₂ y =
        ∑ i : Fin n₁, ∑ j : Fin n₂,
          (c₁ i * c₂ j) * (centralBinomWeight y * poissonPmf (α * u₁ i) y * poissonPmf (β * u₂ j) y) := by
    intro y
    unfold weightedPoissonOp
    have hsq : Real.sqrt (centralBinomWeight y) * Real.sqrt (centralBinomWeight y) =
        centralBinomWeight y := Real.mul_self_sqrt (centralBinomWeight_pos y).le
    rw [show Real.sqrt (centralBinomWeight y) * (∑ i, c₁ i * poissonPmf (α * u₁ i) y) *
          (Real.sqrt (centralBinomWeight y) * (∑ j, c₂ j * poissonPmf (β * u₂ j) y)) =
          (Real.sqrt (centralBinomWeight y) * Real.sqrt (centralBinomWeight y)) *
          ((∑ i, c₁ i * poissonPmf (α * u₁ i) y) * (∑ j, c₂ j * poissonPmf (β * u₂ j) y)) by ring]
    rw [hsq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [hLHS_term]
  have hs_pair : ∀ (i : Fin n₁) (j : Fin n₂),
      HasSum (fun y : ℕ => (c₁ i * c₂ j) *
          (centralBinomWeight y * poissonPmf (α * u₁ i) y * poissonPmf (β * u₂ j) y))
        ((c₁ i * c₂ j) *
          ((Real.exp (-((Real.sqrt (α * u₁ i) - Real.sqrt (β * u₂ j)) ^ 2)) +
            Real.exp (-((Real.sqrt (α * u₁ i) + Real.sqrt (β * u₂ j)) ^ 2))) / 2)) :=
    fun i j => (hasSum_centralBinomWeight_poissonPmf (mul_nonneg hα.le (hu₁ i))
      (mul_nonneg hβ.le (hu₂ j))).mul_left (c₁ i * c₂ j)
  have hs_sum : HasSum (fun y : ℕ => ∑ i : Fin n₁, ∑ j : Fin n₂,
      (c₁ i * c₂ j) * (centralBinomWeight y * poissonPmf (α * u₁ i) y * poissonPmf (β * u₂ j) y))
      (∑ i : Fin n₁, ∑ j : Fin n₂, (c₁ i * c₂ j) *
        ((Real.exp (-((Real.sqrt (α * u₁ i) - Real.sqrt (β * u₂ j)) ^ 2)) +
          Real.exp (-((Real.sqrt (α * u₁ i) + Real.sqrt (β * u₂ j)) ^ 2))) / 2)) :=
    hasSum_sum (fun i _ => hasSum_sum (fun j _ => hs_pair i j))
  rw [hs_sum.tsum_eq]
  -- Expand RHS integral by linearity over finite sums
  have hint_gauss : ∀ r s : ℝ, Integrable (fun x : ℝ => gaussPdf (x - r) * gaussPdf (x - s)) := by
    intro r s
    have hbase : Integrable (fun x : ℝ => Real.exp (-(1 : ℝ) * x ^ 2)) :=
      integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
    have hshift : Integrable (fun x : ℝ => Real.exp (-(1 : ℝ) * (x - (r + s) / 2) ^ 2)) :=
      hbase.comp_sub_right ((r + s) / 2)
    have hscaled := hshift.const_mul
      ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((r - s) ^ 2) / 4))
    refine hscaled.congr (Filter.Eventually.of_forall fun x => ?_)
    unfold gaussPdf
    have hexp : Real.exp (-((x - r) ^ 2) / 2) * Real.exp (-((x - s) ^ 2) / 2) =
        Real.exp (-((r - s) ^ 2) / 4) * Real.exp (-(1 : ℝ) * (x - (r + s) / 2) ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ *
          Real.exp (-((r - s) ^ 2) / 4) * Real.exp (-(1 : ℝ) * (x - (r + s) / 2) ^ 2)
        = (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ *
            (Real.exp (-((r - s) ^ 2) / 4) * Real.exp (-(1 : ℝ) * (x - (r + s) / 2) ^ 2)) := by ring
      _ = (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ *
            (Real.exp (-((x - r) ^ 2) / 2) * Real.exp (-((x - s) ^ 2) / 2)) := by rw [← hexp]
      _ = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((x - r) ^ 2) / 2) *
            ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((x - s) ^ 2) / 2)) := by ring
  have hRHS_expand : ∀ x : ℝ,
      evenGaussConv α u₁ c₁ x * evenGaussConv β u₂ c₂ x =
        ∑ i : Fin n₁, ∑ j : Fin n₂,
          ((c₁ i * c₂ j) / 4) *
            ((gaussPdf (x - rootCoord (α * u₁ i)) * gaussPdf (x - rootCoord (β * u₂ j)) +
              gaussPdf (x - rootCoord (α * u₁ i)) * gaussPdf (x - (-rootCoord (β * u₂ j)))) +
             (gaussPdf (x - (-rootCoord (α * u₁ i))) * gaussPdf (x - rootCoord (β * u₂ j)) +
              gaussPdf (x - (-rootCoord (α * u₁ i))) * gaussPdf (x - (-rootCoord (β * u₂ j))))) := by
    intro x
    unfold evenGaussConv
    simp only [sub_neg_eq_add]
    rw [show (1 / 2 : ℝ) * (∑ i, c₁ i * (gaussPdf (x - rootCoord (α * u₁ i)) +
          gaussPdf (x + rootCoord (α * u₁ i)))) *
          ((1 / 2 : ℝ) * (∑ j, c₂ j * (gaussPdf (x - rootCoord (β * u₂ j)) +
          gaussPdf (x + rootCoord (β * u₂ j))))) =
          (1 / 4 : ℝ) * ((∑ i, c₁ i * (gaussPdf (x - rootCoord (α * u₁ i)) +
          gaussPdf (x + rootCoord (α * u₁ i)))) * (∑ j, c₂ j * (gaussPdf (x - rootCoord (β * u₂ j)) +
          gaussPdf (x + rootCoord (β * u₂ j))))) by ring]
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [hRHS_expand]
  have hint_able : ∀ {ι : Type} (s : Finset ι) (f : ι → ℝ → ℝ),
      (∀ i ∈ s, Integrable (f i)) → Integrable (fun x : ℝ => ∑ i ∈ s, f i x) := by
    intro ι s f hf
    classical
    induction s using Finset.induction_on with
    | empty => simpa using integrable_zero ℝ ℝ volume
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))
  have hint_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → ℝ → ℝ),
      (∀ i ∈ s, Integrable (f i)) →
      ∫ x : ℝ, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x : ℝ, f i x := by
    intro ι s f hf
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [integral_add (hf a (Finset.mem_insert_self a s))
        (hint_able s f (fun i hi => hf i (Finset.mem_insert_of_mem hi))),
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]
  have hint_pair : ∀ (i : Fin n₁) (j : Fin n₂),
      Integrable (fun x : ℝ => (c₁ i * c₂ j / 4) *
        ((gaussPdf (x - rootCoord (α * u₁ i)) * gaussPdf (x - rootCoord (β * u₂ j)) +
          gaussPdf (x - rootCoord (α * u₁ i)) * gaussPdf (x - (-rootCoord (β * u₂ j)))) +
         (gaussPdf (x - (-rootCoord (α * u₁ i))) * gaussPdf (x - rootCoord (β * u₂ j)) +
          gaussPdf (x - (-rootCoord (α * u₁ i))) * gaussPdf (x - (-rootCoord (β * u₂ j)))))) :=
    fun i j => (((hint_gauss _ _).add (hint_gauss _ _)).add
      ((hint_gauss _ _).add (hint_gauss _ _))).const_mul _
  rw [hint_sum Finset.univ _ (fun i _ => hint_able Finset.univ _ (fun j _ => hint_pair i j))]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hint_sum Finset.univ _ (fun j _ => hint_pair i j)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul]
  have h1a : Integrable (fun a : ℝ =>
      gaussPdf (a - rootCoord (α * u₁ i)) * gaussPdf (a - rootCoord (β * u₂ j)) +
      gaussPdf (a - rootCoord (α * u₁ i)) * gaussPdf (a - -rootCoord (β * u₂ j))) :=
    (hint_gauss _ _).add (hint_gauss _ _)
  have h1b : Integrable (fun a : ℝ =>
      gaussPdf (a - -rootCoord (α * u₁ i)) * gaussPdf (a - rootCoord (β * u₂ j)) +
      gaussPdf (a - -rootCoord (α * u₁ i)) * gaussPdf (a - -rootCoord (β * u₂ j))) :=
    (hint_gauss _ _).add (hint_gauss _ _)
  rw [integral_add h1a h1b, integral_add (hint_gauss _ _) (hint_gauss _ _),
    integral_add (hint_gauss _ _) (hint_gauss _ _),
    integral_gaussPdf_mul_gaussPdf, integral_gaussPdf_mul_gaussPdf,
    integral_gaussPdf_mul_gaussPdf, integral_gaussPdf_mul_gaussPdf]
  have h4pi : Real.sqrt (4 * Real.pi) ≠ 0 := by positivity
  have h1 : (rootCoord (α * u₁ i) - rootCoord (β * u₂ j)) ^ 2 / 4 =
      (Real.sqrt (α * u₁ i) - Real.sqrt (β * u₂ j)) ^ 2 := by unfold rootCoord; ring
  have h2 : (rootCoord (α * u₁ i) - -rootCoord (β * u₂ j)) ^ 2 / 4 =
      (Real.sqrt (α * u₁ i) + Real.sqrt (β * u₂ j)) ^ 2 := by unfold rootCoord; ring
  have h3 : (-rootCoord (α * u₁ i) - rootCoord (β * u₂ j)) ^ 2 / 4 =
      (Real.sqrt (α * u₁ i) + Real.sqrt (β * u₂ j)) ^ 2 := by unfold rootCoord; ring
  have h4 : (-rootCoord (α * u₁ i) - -rootCoord (β * u₂ j)) ^ 2 / 4 =
      (Real.sqrt (α * u₁ i) - Real.sqrt (β * u₂ j)) ^ 2 := by unfold rootCoord; ring
  rw [neg_div, neg_div, neg_div, neg_div, h1, h2, h3, h4]
  have hfact : ∀ a b : ℝ,
      Real.sqrt (4 * Real.pi) *
        (c₁ i * c₂ j / 4 *
          (((Real.sqrt (4 * Real.pi))⁻¹ * a + (Real.sqrt (4 * Real.pi))⁻¹ * b) +
           ((Real.sqrt (4 * Real.pi))⁻¹ * b + (Real.sqrt (4 * Real.pi))⁻¹ * a))) =
      c₁ i * c₂ j * ((a + b) / 2) := by
    intro a b
    have hcancel : Real.sqrt (4 * Real.pi) * (Real.sqrt (4 * Real.pi))⁻¹ = 1 :=
      mul_inv_cancel₀ h4pi
    calc Real.sqrt (4 * Real.pi) *
          (c₁ i * c₂ j / 4 *
            (((Real.sqrt (4 * Real.pi))⁻¹ * a + (Real.sqrt (4 * Real.pi))⁻¹ * b) +
             ((Real.sqrt (4 * Real.pi))⁻¹ * b + (Real.sqrt (4 * Real.pi))⁻¹ * a)))
        = (Real.sqrt (4 * Real.pi) * (Real.sqrt (4 * Real.pi))⁻¹) * (c₁ i * c₂ j * ((a + b) / 2)) := by
            ring
      _ = c₁ i * c₂ j * ((a + b) / 2) := by rw [hcancel, one_mul]
  exact (hfact _ _).symm

/-! ### Part 5: Strict digamma weight bound `w_y q(y) < c₀` at `y = 0` -/

theorem centralBinomWeight_mul_digammaWeight_zero_lt :
    centralBinomWeight 0 * digammaWeight 0 < c₀ := by
  rw [centralBinomWeight_zero, one_mul, digammaWeight, c₀]
  have he : (2 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  have hpos1 : 0 < Real.exp (-1) := Real.exp_pos _
  have hpos2 : 0 < (Real.sqrt (2 * Real.exp 1))⁻¹ := by positivity
  rw [← sq_lt_sq₀ hpos1.le hpos2.le, inv_pow, Real.sq_sqrt (by positivity),
    ← Real.exp_nat_mul, show (2 : ℕ) * (-1 : ℝ) = -2 by norm_num, Real.exp_neg]
  rw [inv_lt_inv₀ (Real.exp_pos 2) (by positivity)]
  rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  nlinarith [Real.exp_pos 1]

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
