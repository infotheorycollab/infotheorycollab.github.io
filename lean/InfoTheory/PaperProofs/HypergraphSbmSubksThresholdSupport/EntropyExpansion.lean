import InfoTheory.PaperProofs.HypergraphSbmSubksThresholdSupport.GaussianBox
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Sum

/-! A lower bound for the Gaussian softmax entropy near zero signal, by exact moments of
lognormal averages. -/

open Finset MeasureTheory ProbabilityTheory BigOperators

namespace InfoTheory.PaperProofs.HypergraphSbmSubksThreshold

instance : IsProbabilityMeasure standardGaussian := by unfold standardGaussian; infer_instance

/-- Taylor polynomial of `x log x` at one, of degree seven, in `y = x - 1`. -/
noncomputable def xlogxPoly (y : ℝ) : ℝ :=
  y + y ^ 2 / 2 - y ^ 3 / 6 + y ^ 4 / 12 - y ^ 5 / 20 + y ^ 6 / 30 - y ^ 7 / 42

theorem xlogxPoly_le {x : ℝ} (hx : 0 < x) : xlogxPoly (x - 1) ≤ x * Real.log x := by
  let f : ℝ → ℝ := fun x => x * Real.log x - xlogxPoly (x - 1)
  let g : ℝ → ℝ := fun x => Real.log x + 1 - (1 + (x - 1) - (x - 1) ^ 2 / 2 + (x - 1) ^ 3 / 3 -
    (x - 1) ^ 4 / 4 + (x - 1) ^ 5 / 5 - (x - 1) ^ 6 / 6)
  have hg (x : ℝ) (hx : 0 < x) : HasDerivAt g ((x - 1) ^ 6 / x) x := by
    have h1 := (hasDerivAt_id x).sub_const 1
    have h := ((Real.hasDerivAt_log hx.ne').add_const 1).sub
      ((((((h1.const_add 1).sub ((h1.pow 2).div_const 2)).add ((h1.pow 3).div_const 3)).sub
        ((h1.pow 4).div_const 4)).add ((h1.pow 5).div_const 5)).sub ((h1.pow 6).div_const 6))
    have h' : HasDerivAt g _ x := h
    refine h'.congr_deriv ?_
    simp only [id]
    field_simp
    ring
  have hf (x : ℝ) (hx : 0 < x) : HasDerivAt f (g x) x := by
    have h1 := (hasDerivAt_id x).sub_const 1
    have h := ((hasDerivAt_id x).mul (Real.hasDerivAt_log hx.ne')).sub
      ((((((h1.add ((h1.pow 2).div_const 2)).sub ((h1.pow 3).div_const 6)).add
        ((h1.pow 4).div_const 12)).sub ((h1.pow 5).div_const 20)).add
        ((h1.pow 6).div_const 30)).sub ((h1.pow 7).div_const 42))
    have h' : HasDerivAt f _ x := h
    refine h'.congr_deriv ?_
    simp only [id, g]
    field_simp
    ring
  have hgmono : MonotoneOn g (Set.Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun x hx => (hg x hx).continuousAt.continuousWithinAt) ?_ ?_ <;>
      rw [interior_Ioi] <;> intro x hx
    · exact (hg x hx).differentiableAt.differentiableWithinAt
    · rw [(hg x hx).deriv]
      have : (0 : ℝ) < x := hx
      positivity
  have hg1 : g 1 = 0 := by simp [g]
  have hf1 : f 1 = 0 := by simp [f, xlogxPoly]
  have h0 : 0 ≤ f x := by
    rcases le_total x 1 with h | h
    · have : AntitoneOn f (Set.Icc x 1) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc x 1)
          (fun z hz => (hf z (hx.trans_le hz.1)).continuousAt.continuousWithinAt) ?_ ?_ <;>
          rw [interior_Icc] <;> intro z hz
        · exact (hf z (hx.trans hz.1)).differentiableAt.differentiableWithinAt
        · rw [(hf z (hx.trans hz.1)).deriv, ← hg1]
          exact hgmono (hx.trans hz.1) (Set.mem_Ioi.mpr one_pos) hz.2.le
      rw [← hf1]
      exact this ⟨le_rfl, h⟩ ⟨h, le_rfl⟩ h
    · have : MonotoneOn f (Set.Icc 1 x) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 1 x)
          (fun z hz => (hf z (one_pos.trans_le hz.1)).continuousAt.continuousWithinAt) ?_ ?_ <;>
          rw [interior_Icc] <;> intro z hz
        · exact (hf z (one_pos.trans hz.1)).differentiableAt.differentiableWithinAt
        · rw [(hf z (one_pos.trans hz.1)).deriv, ← hg1]
          exact hgmono (Set.mem_Ioi.mpr one_pos) (one_pos.trans hz.1) hz.1.le
      rw [← hf1]
      exact this ⟨le_rfl, h⟩ ⟨h, le_rfl⟩ h
  simpa [f] using h0

/-! ### One-dimensional facts -/

/-- Lognormal weight with mean one. -/
noncomputable def lognormal (μ x : ℝ) : ℝ := Real.exp (Real.sqrt μ * x - μ / 2)

theorem lognormal_pos (μ x : ℝ) : 0 < lognormal μ x := Real.exp_pos _

theorem lognormal_pow {μ : ℝ} (i : ℕ) (x : ℝ) :
    lognormal μ x ^ i = Real.exp (-(i * μ / 2)) * Real.exp (i * Real.sqrt μ * x) := by
  unfold lognormal
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 1; ring

theorem lognormal_moment {μ : ℝ} (hμ : 0 ≤ μ) (i : ℕ) :
    Integrable (fun x => lognormal μ x ^ i) standardGaussian ∧
      ∫ x, lognormal μ x ^ i ∂standardGaussian = Real.exp μ ^ i.choose 2 := by
  simp only [lognormal_pow]
  constructor
  · exact (integrable_exp_mul_gaussianReal _).const_mul _
  · rw [integral_const_mul]
    have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) (i * Real.sqrt μ)
    unfold mgf at h
    simp only [id] at h
    unfold standardGaussian
    rw [h, ← Real.exp_add, ← Real.exp_nat_mul]
    congr 1
    have hc : ((i.choose 2 : ℕ) : ℝ) = i * (i - 1) / 2 := Nat.cast_choose_two ℝ i
    rw [hc, mul_pow, Real.sq_sqrt hμ]
    push_cast
    ring

/-- Change of measure for a shift of the standard normal law. -/
theorem gaussian_shift {μ : ℝ} (hμ : 0 ≤ μ) (f : ℝ → ℝ) :
    ∫ x, f (x + Real.sqrt μ) ∂standardGaussian =
      ∫ x, lognormal μ x * f x ∂standardGaussian := by
  unfold standardGaussian
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero,
    ← integral_add_right_eq_self (fun x => gaussianPDFReal 0 1 x • (lognormal μ x * f x))
      (Real.sqrt μ)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [smul_eq_mul, ← mul_assoc]
  congr 1
  unfold gaussianPDFReal lognormal
  rw [mul_assoc (Real.sqrt _)⁻¹, ← Real.exp_add]
  congr 2
  have := Real.sq_sqrt hμ
  simp only [NNReal.coe_one]
  linear_combination (-(1 : ℝ) / 2) * this

/-! ### Moments of lognormal sums -/

/-- The recursion for `E (X_1 + ... + X_m)^k`, with `r = exp μ`. -/
def sumMoment {R : Type*} [CommSemiring R] (r : R) : ℕ → ℕ → R
  | 0, k => if k = 0 then 1 else 0
  | m + 1, k => ∑ i ∈ range (k + 1), r ^ i.choose 2 * sumMoment r m (k - i) * (k.choose i : R)

theorem lognormalSum_moment {μ : ℝ} (hμ : 0 ≤ μ) (m k : ℕ) :
    Integrable (fun g : Fin m → ℝ => (∑ j, lognormal μ (g j)) ^ k)
        (Measure.pi fun _ => standardGaussian) ∧
      ∫ g : Fin m → ℝ, (∑ j, lognormal μ (g j)) ^ k ∂(Measure.pi fun _ => standardGaussian) =
        sumMoment (Real.exp μ) m k := by
  induction m generalizing k with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty, sumMoment]
    refine ⟨integrable_const _, ?_⟩
    rw [integral_const]
    by_cases hk : k = 0 <;> simp [hk]
  | succ m ih =>
    have hmp := measurePreserving_piFinSuccAbove (α := fun _ : Fin (m + 1) => ℝ)
      (fun _ => standardGaussian) 0
    let F : ℝ × (Fin m → ℝ) → ℝ := fun p => ∑ i ∈ range (k + 1),
      lognormal μ p.1 ^ i * (∑ j, lognormal μ (p.2 j)) ^ (k - i) * (k.choose i : ℝ)
    have hF : (fun g : Fin (m + 1) → ℝ => (∑ j, lognormal μ (g j)) ^ k) =
        F ∘ MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0 := by
      funext g
      simp only [F, Function.comp_apply, Fin.sum_univ_succ]
      rw [add_pow]
      rfl
    have hterm (i : ℕ) : Integrable (fun p : ℝ × (Fin m → ℝ) =>
        lognormal μ p.1 ^ i * (∑ j, lognormal μ (p.2 j)) ^ (k - i))
        (standardGaussian.prod (Measure.pi fun _ => standardGaussian)) :=
      (lognormal_moment hμ i).1.mul_prod (ih (k - i)).1
    have hFi : Integrable F (standardGaussian.prod (Measure.pi fun _ => standardGaussian)) :=
      integrable_finsetSum _ fun i _ => (hterm i).mul_const _
    rw [hF]
    refine ⟨(hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hFi, ?_⟩
    have h2 := hmp.integral_comp (MeasurableEquiv.measurableEmbedding _) F
    refine h2.trans ?_
    rw [integral_finsetSum _ fun i _ => (hterm i).mul_const _, sumMoment]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_mul_const, integral_prod_mul (fun x => lognormal μ x ^ i)
      (fun g : Fin m → ℝ => (∑ j, lognormal μ (g j)) ^ (k - i)),
      (lognormal_moment hμ i).2, (ih (k - i)).2]

/-! ### Tilting the entropy integral -/

theorem softmaxEntropy_perm {q : ℕ} (z : Fin q → ℝ) (π : Equiv.Perm (Fin q)) :
    softmaxEntropy (z ∘ π) = softmaxEntropy z := by
  unfold softmaxEntropy softmax
  simp only [Function.comp_apply]
  rw [Equiv.sum_comp π (fun j => Real.exp (z j)),
    Equiv.sum_comp π (fun i => Real.negMulLog (Real.exp (z i) / ∑ j, Real.exp (z j)))]

/-- Weighted entropy of the softmax law in terms of the weights. -/
theorem sum_mul_softmaxEntropy {q : ℕ} (hq : 0 < q) (z : Fin q → ℝ) (c : ℝ) :
    (∑ i, Real.exp (z i - c)) * softmaxEntropy z =
      (∑ i, Real.exp (z i - c)) * Real.log (∑ i, Real.exp (z i - c)) -
        ∑ i, Real.exp (z i - c) * (z i - c) := by
  have hS : 0 < ∑ i, Real.exp (z i - c) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨⟨0, hq⟩, mem_univ _⟩
  have hp (i : Fin q) : softmax z i = Real.exp (z i - c) / ∑ j, Real.exp (z j - c) := by
    unfold softmax
    simp only [Real.exp_sub, ← Finset.sum_div]
    have := (Real.exp_pos c).ne'
    field_simp
  unfold softmaxEntropy
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hp, Real.negMulLog, Real.log_div (Real.exp_pos _).ne' hS.ne', Real.log_exp]
  field_simp
  ring

/-- The law of the scores is a tilt of the pure noise law; by symmetry any color can carry
the tilt. -/
theorem gaussianEntropy_tilt {q : ℕ} (hq : 0 < q) {μ : ℝ} (hμ : 0 ≤ μ) (i : Fin q) :
    gaussianEntropy q μ = ∫ g : Fin q → ℝ, lognormal μ (g i) *
      softmaxEntropy (fun j => Real.sqrt μ * g j) ∂(Measure.pi fun _ => standardGaussian) := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  -- reduction to color zero
  have hsym : ∫ g : Fin (m + 1) → ℝ, lognormal μ (g i) *
      softmaxEntropy (fun j => Real.sqrt μ * g j) ∂(Measure.pi fun _ => standardGaussian) =
      ∫ g : Fin (m + 1) → ℝ, lognormal μ (g 0) *
        softmaxEntropy (fun j => Real.sqrt μ * g j) ∂(Measure.pi fun _ => standardGaussian) := by
    let π : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 i
    have hmp := measurePreserving_piCongrLeft (α := fun _ : Fin (m + 1) => ℝ)
      (fun _ => standardGaussian) π
    rw [← hmp.integral_comp (MeasurableEquiv.measurableEmbedding _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    have e (j : Fin (m + 1)) :
        (MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 1) => ℝ) π) g j = g (π.symm j) := by
      have := Equiv.piCongrLeft_apply_apply (fun _ : Fin (m + 1) => ℝ) π g (π.symm j)
      rw [Equiv.apply_symm_apply] at this
      exact this
    simp only [e]
    rw [show π.symm i = 0 by simp [π],
      show (fun j => Real.sqrt μ * g (π.symm j)) = (fun j => Real.sqrt μ * g j) ∘ π.symm from rfl,
      softmaxEntropy_perm]
  rw [hsym]
  have hmp := measurePreserving_piFinSuccAbove (α := fun _ : Fin (m + 1) => ℝ)
    (fun _ => standardGaussian) 0
  let φ : ℝ × (Fin m → ℝ) → ℝ := fun p =>
    softmaxEntropy (fun j => Real.sqrt μ * (Fin.cons p.1 p.2 : Fin (m + 1) → ℝ) j)
  have hφc : Continuous φ := by
    refine continuous_softmaxEntropy fun j => continuous_const.mul ?_
    refine Fin.cases ?_ (fun j => ?_) j
    · simp only [Fin.cons_zero]; exact continuous_fst
    · simp only [Fin.cons_succ]; exact (continuous_apply j).comp continuous_snd
  have hφb (p) : ‖φ p‖ ≤ ((m + 1 : ℕ) : ℝ) := by
    rw [Real.norm_of_nonneg (softmaxEntropy_nonneg _)]; exact softmaxEntropy_le_card _
  have hsm : Measurable fun p : ℝ × (Fin m → ℝ) => (p.1 + Real.sqrt μ, p.2) := by fun_prop
  have h1 : gaussianEntropy (m + 1) μ = ∫ p, φ (p.1 + Real.sqrt μ, p.2)
      ∂(standardGaussian.prod (Measure.pi fun _ : Fin m => standardGaussian)) := by
    unfold gaussianEntropy
    rw [← hmp.integral_comp (MeasurableEquiv.measurableEmbedding _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    change softmaxEntropy (gaussianLogits μ g) =
      softmaxEntropy fun j => Real.sqrt μ * (Fin.cons (g 0 + Real.sqrt μ) (fun k => g k.succ) :
        Fin (m + 1) → ℝ) j
    congr 1
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp only [gaussianLogits, Fin.val_zero, if_true, Fin.cons_zero]
      rw [mul_add, Real.mul_self_sqrt hμ]; ring
    · simp [gaussianLogits]
  have h2 : ∫ g : Fin (m + 1) → ℝ, lognormal μ (g 0) *
        softmaxEntropy (fun j => Real.sqrt μ * g j) ∂(Measure.pi fun _ => standardGaussian) =
      ∫ p, lognormal μ p.1 * φ p
        ∂(standardGaussian.prod (Measure.pi fun _ : Fin m => standardGaussian)) := by
    rw [← hmp.integral_comp (MeasurableEquiv.measurableEmbedding _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    change _ = lognormal μ (g 0) * softmaxEntropy fun j => Real.sqrt μ *
      (Fin.cons (g 0) (fun k => g k.succ) : Fin (m + 1) → ℝ) j
    congr 2
    funext j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp
  rw [h1, h2, integral_prod_symm, integral_prod_symm]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    exact gaussian_shift hμ fun x => φ (x, y)
  · have hl : Integrable (fun p : ℝ × (Fin m → ℝ) => lognormal μ p.1)
        (standardGaussian.prod (Measure.pi fun _ : Fin m => standardGaussian)) := by
      have := (lognormal_moment hμ 1).1
      simp only [pow_one] at this
      exact this.comp_fst _
    exact hl.mul_bdd (c := ((m + 1 : ℕ) : ℝ)) hφc.aestronglyMeasurable
      (Filter.Eventually.of_forall hφb)
  · exact Integrable.of_bound (hφc.measurable.comp hsm).aestronglyMeasurable _
      (Filter.Eventually.of_forall fun p => hφb _)

/-- Relative entropy of the shifted normal law. -/
theorem lognormal_mul_log {μ : ℝ} (hμ : 0 ≤ μ) :
    Integrable (fun x => lognormal μ x * (Real.sqrt μ * x - μ / 2)) standardGaussian ∧
      ∫ x, lognormal μ x * (Real.sqrt μ * x - μ / 2) ∂standardGaussian = μ / 2 := by
  constructor
  · have h1 : Integrable (fun x : ℝ => x * Real.exp (Real.sqrt μ * x)) standardGaussian := by
      unfold standardGaussian
      simpa using ProbabilityTheory.integrable_pow_mul_exp_of_mem_interior_integrableExpSet
        (X := id) (μ := gaussianReal 0 1) (v := Real.sqrt μ) (by simp) 1
    have h2 := (lognormal_moment hμ 1).1
    simp only [pow_one] at h2
    refine ((h1.const_mul (Real.sqrt μ * Real.exp (-(μ / 2)))).sub (h2.mul_const (μ / 2))).congr
      (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply, lognormal]
    rw [sub_eq_add_neg (Real.sqrt μ * x), Real.exp_add]
    ring
  · rw [← gaussian_shift hμ fun x => Real.sqrt μ * x - μ / 2]
    have hi : Integrable (fun x : ℝ => x) standardGaussian := by
      have h : Integrable id (gaussianReal 0 1) := by
        simpa using (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
      exact h
    have h0 : ∫ x, x ∂standardGaussian = 0 := by
      unfold standardGaussian; exact integral_id_gaussianReal
    have e : (fun x => Real.sqrt μ * (x + Real.sqrt μ) - μ / 2) =
        fun x => Real.sqrt μ * x + μ / 2 := by
      funext x
      have := Real.mul_self_sqrt hμ
      linear_combination this
    rw [e, integral_add (hi.const_mul _) (integrable_const _), integral_const_mul, h0]
    simp

/-- Central moments of the average of `q` lognormal weights combined as in `xlogxPoly`. -/
def expansionValue {K : Type*} [Field K] (r : K) (q : ℕ) : K :=
  let c : ℕ → K := fun j => sumMoment r q j / (q : K) ^ j
  let y : ℕ → K := fun k => ∑ j ∈ range (k + 1), c j * (-1) ^ (k - j) * (k.choose j : K)
  y 1 + y 2 / 2 - y 3 / 6 + y 4 / 12 - y 5 / 20 + y 6 / 30 - y 7 / 42

set_option maxHeartbeats 1600000 in
/-- **Lower bound for the Gaussian entropy by exact moments.** -/
theorem gaussianEntropy_ge {q : ℕ} (hq : 0 < q) {μ : ℝ} (hμ : 0 ≤ μ) :
    Real.log q - μ / 2 + expansionValue (Real.exp μ) q ≤ gaussianEntropy q μ := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  set Q : Measure (Fin q → ℝ) := Measure.pi fun _ => standardGaussian with hQ
  let S : (Fin q → ℝ) → ℝ := fun g => ∑ j, lognormal μ (g j)
  have hScont : Continuous S := continuous_finsetSum _ fun j _ => by
    unfold lognormal; fun_prop
  have hSi (k : ℕ) : Integrable (fun g => S g ^ k) Q := (lognormalSum_moment hμ q k).1
  have hSm (k : ℕ) : ∫ g, S g ^ k ∂Q = sumMoment (Real.exp μ) q k := (lognormalSum_moment hμ q k).2
  let φ : (Fin q → ℝ) → ℝ := fun g => softmaxEntropy fun j => Real.sqrt μ * g j
  have hφc : Continuous φ := continuous_softmaxEntropy fun j => by fun_prop
  have hev (i : Fin q) : MeasurePreserving (Function.eval i) Q standardGaussian :=
    measurePreserving_eval (fun _ => standardGaussian) i
  have hXi (i : Fin q) : Integrable (fun g => lognormal μ (g i) * φ g) Q := by
    have h1 : Integrable (fun g : Fin q → ℝ => lognormal μ (g i)) Q := by
      have := (lognormal_moment hμ 1).1
      simp only [pow_one] at this
      exact (hev i).integrable_comp_of_integrable this
    refine h1.mul_bdd (c := (q : ℝ)) hφc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun g => ?_)
    rw [Real.norm_of_nonneg (softmaxEntropy_nonneg _)]; exact softmaxEntropy_le_card _
  have havg : (q : ℝ) * gaussianEntropy q μ = ∫ g, S g * φ g ∂Q := by
    have h1 : ∫ g, S g * φ g ∂Q = ∑ i : Fin q, ∫ g, lognormal μ (g i) * φ g ∂Q := by
      rw [← integral_finsetSum _ fun i _ => hXi i]
      exact integral_congr_ae (Filter.Eventually.of_forall fun g => Finset.sum_mul _ _ _)
    rw [h1, Finset.sum_congr rfl fun i _ => (gaussianEntropy_tilt hq hμ i).symm]
    simp
  let R : (Fin q → ℝ) → ℝ := fun g => ∑ i, lognormal μ (g i) * (Real.sqrt μ * g i - μ / 2)
  have hRi : Integrable R Q := integrable_finsetSum _ fun i _ =>
    (hev i).integrable_comp_of_integrable (lognormal_mul_log hμ).1
  have hRm : ∫ g, R g ∂Q = q * (μ / 2) := by
    have hi (i : Fin q) : Integrable
        (fun g : Fin q → ℝ => lognormal μ (g i) * (Real.sqrt μ * g i - μ / 2)) Q :=
      (hev i).integrable_comp_of_integrable (lognormal_mul_log hμ).1
    simp only [R]
    rw [integral_finsetSum _ fun i _ => hi i]
    have (i : Fin q) : ∫ g : Fin q → ℝ, lognormal μ (g i) * (Real.sqrt μ * g i - μ / 2) ∂Q =
        μ / 2 := by
      have h2 := (lognormal_mul_log hμ).2
      rw [← (hev i).map_eq, integral_map (hev i).measurable.aemeasurable] at h2
      · exact h2
      · unfold lognormal; fun_prop
    simp [this]
  -- the polynomial lower bound
  let c : ℕ → ℝ := fun j => sumMoment (Real.exp μ) q j / (q : ℝ) ^ j
  let Λ : (Fin q → ℝ) → ℝ := fun g => S g / q
  have hΛi (j : ℕ) : Integrable (fun g => Λ g ^ j) Q := by
    simp only [Λ, div_pow]; exact (hSi j).div_const _
  have hΛm (j : ℕ) : ∫ g, Λ g ^ j ∂Q = c j := by
    simp only [Λ, div_pow]; rw [integral_div, hSm]
  have hexp (k : ℕ) (g) : (Λ g - 1) ^ k =
      ∑ j ∈ range (k + 1), Λ g ^ j * (-1) ^ (k - j) * (k.choose j : ℝ) := by
    rw [sub_eq_add_neg, add_pow]
  have hYi (k : ℕ) : Integrable (fun g => (Λ g - 1) ^ k) Q := by
    simp only [hexp]
    exact integrable_finsetSum _ fun j _ => ((hΛi j).mul_const _).mul_const _
  have hYm (k : ℕ) : ∫ g, (Λ g - 1) ^ k ∂Q =
      ∑ j ∈ range (k + 1), c j * (-1) ^ (k - j) * (k.choose j : ℝ) := by
    simp only [hexp]
    rw [integral_finsetSum _ fun j _ => ((hΛi j).mul_const _).mul_const _]
    exact Finset.sum_congr rfl fun j _ => by rw [integral_mul_const, integral_mul_const, hΛm]
  have hY1 : Integrable (fun g => Λ g - 1) Q := by simpa using hYi 1
  have hY1m : ∫ g, (Λ g - 1) ∂Q =
      ∑ j ∈ range (1 + 1), c j * (-1) ^ (1 - j) * ((1 : ℕ).choose j : ℝ) := by
    simpa only [pow_one] using hYm 1
  have hPi : Integrable (fun g => xlogxPoly (Λ g - 1)) Q ∧
      ∫ g, xlogxPoly (Λ g - 1) ∂Q = expansionValue (Real.exp μ) q := by
    unfold xlogxPoly expansionValue
    have a2 := hY1.add ((hYi 2).div_const 2)
    have a3 := a2.sub ((hYi 3).div_const 6)
    have a4 := a3.add ((hYi 4).div_const 12)
    have a5 := a4.sub ((hYi 5).div_const 20)
    have a6 := a5.add ((hYi 6).div_const 30)
    refine ⟨a6.sub ((hYi 7).div_const 42), ?_⟩
    dsimp only
    erw [integral_sub a6 ((hYi 7).div_const 42), integral_add a5 ((hYi 6).div_const 30),
      integral_sub a4 ((hYi 5).div_const 20), integral_add a3 ((hYi 4).div_const 12),
      integral_sub a2 ((hYi 3).div_const 6), integral_add hY1 ((hYi 2).div_const 2)]
    simp only [integral_div, hYm, hY1m]
    rfl
  have hc1 : c 1 = 1 := by
    have h1 : ∫ g, S g ^ 1 ∂Q = q := by
      simp only [pow_one, S]
      rw [integral_finsetSum _ fun i _ => ?_]
      · have (i : Fin q) : ∫ g : Fin q → ℝ, lognormal μ (g i) ∂Q = 1 := by
          have h2 := (lognormal_moment hμ 1).2
          simp only [pow_one] at h2
          rw [← (hev i).map_eq, integral_map (hev i).measurable.aemeasurable] at h2
          · simpa using h2
          · unfold lognormal; fun_prop
        simp [this]
      · have := (lognormal_moment hμ 1).1
        simp only [pow_one] at this
        exact (hev i).integrable_comp_of_integrable this
    rw [hSm] at h1
    simp only [c, h1, pow_one]
    exact div_self hqR.ne'
  have hpoint (g) : (q : ℝ) * (Λ g ^ 1 * Real.log q + xlogxPoly (Λ g - 1)) - R g ≤ S g * φ g := by
    have hSpos : 0 < S g := Finset.sum_pos (fun _ _ => lognormal_pos _ _) ⟨⟨0, hq⟩, mem_univ _⟩
    have hΛ : 0 < Λ g := div_pos hSpos hqR
    have h1 := sum_mul_softmaxEntropy hq (fun j => Real.sqrt μ * g j) (μ / 2)
    have h2 : S g * φ g = S g * Real.log (S g) - R g := h1
    have h3 : S g = q * Λ g := by simp only [Λ]; field_simp
    have h4 := xlogxPoly_le hΛ
    rw [h2, h3, Real.log_mul hqR.ne' hΛ.ne']
    nlinarith [mul_le_mul_of_nonneg_left h4 hqR.le]
  have hint := integral_mono
    ((((hΛi 1).mul_const (Real.log q)).add hPi.1).const_mul (q : ℝ) |>.sub hRi)
    ((integrable_finsetSum _ fun i _ => hXi i).congr
      (Filter.Eventually.of_forall fun g => (Finset.sum_mul _ _ _).symm)) hpoint
  have hL : ∫ g, ((q : ℝ) * (Λ g ^ 1 * Real.log q + xlogxPoly (Λ g - 1)) - R g) ∂Q =
      q * (Real.log q + expansionValue (Real.exp μ) q) - q * (μ / 2) := by
    have h1 : Integrable (fun g => Λ g ^ 1 * Real.log q + xlogxPoly (Λ g - 1)) Q :=
      ((hΛi 1).mul_const (Real.log q)).add hPi.1
    rw [integral_sub (h1.const_mul (q : ℝ)) hRi, hRm,
      integral_const_mul, integral_add ((hΛi 1).mul_const _) hPi.1, integral_mul_const, hΛm,
      hc1, one_mul, hPi.2]
  have hfin : q * (Real.log q + expansionValue (Real.exp μ) q) - q * (μ / 2) ≤
      (q : ℝ) * gaussianEntropy q μ := by
    rw [havg, ← hL]; exact hint
  have : (q : ℝ) * (Real.log q - μ / 2 + expansionValue (Real.exp μ) q) ≤
      q * gaussianEntropy q μ := by linarith
  exact le_of_mul_le_mul_left this hqR

theorem sumMoment_cast (r : ℚ) (m k : ℕ) :
    ((sumMoment r m k : ℚ) : ℝ) = sumMoment (r : ℝ) m k := by
  induction m generalizing k with
  | zero => simp only [sumMoment]; split_ifs <;> simp
  | succ m ih => simp only [sumMoment]; push_cast; simp only [ih]

theorem expansionValue_cast (r : ℚ) (q : ℕ) :
    ((expansionValue r q : ℚ) : ℝ) = expansionValue (r : ℝ) q := by
  simp only [expansionValue]; push_cast; simp only [sumMoment_cast]

/-- A rational certificate for the entropy gap: `r = exp μ` and `u ≥ μ`. -/
theorem gaussian_gap_of_certificate {q : ℕ} {r u : ℚ} (hq : 0 < q) (hr : 1 < r) (hu : 0 ≤ u)
    (h1 : r ≤ ∑ i ∈ range 9, u ^ i / (i.factorial : ℚ))
    (h2 : u / (2 * q) + (q - 1) * u ^ 2 / (4 * q ^ 2) < expansionValue r q) :
    ∃ t : ℝ, 0 < t ∧
      Real.log q - gaussianEntropy q (q * t) < (q - 1) * t / 2 - (q - 1) * t ^ 2 / 4 := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hrR : (1 : ℝ) < r := by exact_mod_cast hr
  have huR : (0 : ℝ) ≤ u := by exact_mod_cast hu
  set μ := Real.log r with hμ
  have hμ0 : 0 < μ := Real.log_pos hrR
  have hμu : μ ≤ u := by
    rw [hμ, Real.log_le_iff_le_exp (by linarith)]
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg huR 9)
    exact_mod_cast h1
  have h2R : (u : ℝ) / (2 * q) + (q - 1) * (u : ℝ) ^ 2 / (4 * q ^ 2) < expansionValue (r : ℝ) q := by
    rw [← expansionValue_cast]; exact_mod_cast h2
  have hge := gaussianEntropy_ge hq hμ0.le
  rw [hμ, Real.exp_log (by linarith), ← hμ] at hge
  refine ⟨μ / q, by positivity, ?_⟩
  have e : (q : ℝ) * (μ / q) = μ := by field_simp
  rw [e]
  have h3 : μ / (2 * q) + (q - 1) * μ ^ 2 / (4 * q ^ 2) ≤
      (u : ℝ) / (2 * q) + (q - 1) * (u : ℝ) ^ 2 / (4 * q ^ 2) := by
    have : (0 : ℝ) ≤ q - 1 := by linarith
    gcongr
  have h4 : (q - 1) * (μ / q) / 2 - (q - 1) * (μ / q) ^ 2 / 4 =
      μ / 2 - (μ / (2 * q) + (q - 1) * μ ^ 2 / (4 * q ^ 2)) := by field_simp; ring
  rw [h4]
  linarith

end InfoTheory.PaperProofs.HypergraphSbmSubksThreshold
