import InfoTheory.PaperProofs.UniversalPolarCodesCompoundGapSupport.ToeplitzAchievability
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Radix selection for irrational entropies

Weyl's theorem on polynomial exponential sums is the only cited input. The
passage from exponential sums to boxes in the torus (Weyl's criterion) is
proved here from the density of trigonometric polynomials.
-/

open scoped BigOperators
open Filter Topology MeasureTheory

namespace InfoTheory.PaperProofs.UniversalPolarCodesCompoundGap
namespace Weyl

open Toeplitz

/-! ### From exponential sums to continuous functions on the torus -/

section Torus

variable {J : ℕ}

/-- The torus `𝕋^J`. -/
abbrev Tor (J : ℕ) := UnitAddTorus (Fin J)

/-- Normalized Haar measure on the torus. -/
noncomputable def haarT (J : ℕ) : Measure (Tor J) := Measure.addHaarMeasure ⊤

instance : (haarT J).IsAddHaarMeasure := by unfold haarT; infer_instance

instance : IsProbabilityMeasure (haarT J) := ⟨by
  have := Measure.addHaarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (Tor J)))
  simpa [haarT] using this⟩

theorem integral_mFourier {m : Fin J → ℤ} (hm : m ≠ 0) :
    ∫ x, UnitAddTorus.mFourier m x ∂haarT J = 0 := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hm
  let y : Tor J := Pi.single i ((1 / 2 / (m i : ℝ) : ℝ) : UnitAddCircle)
  have hy : ∀ x, UnitAddTorus.mFourier m (x + y) = -UnitAddTorus.mFourier m x := by
    intro x
    simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ (fun j => fourier (m j) (x j)) (Finset.mem_univ i), ← neg_mul]
    congr 1
    · have := fourier_add_half_inv_index (T := (1 : ℝ)) hi one_pos (x i)
      simpa [y] using this
    · refine Finset.prod_congr rfl fun j hj => ?_
      have : y j = 0 := by simp [y, (Finset.mem_erase.1 hj).1]
      rw [Pi.add_apply, this, add_zero]
  have h := integral_add_right_eq_self (μ := haarT J) (fun x => UnitAddTorus.mFourier m x) y
  simp_rw [hy] at h
  rw [integral_neg] at h
  exact self_eq_neg.1 h.symm

/-- Averages of `f` along a sequence. -/
noncomputable def av (v : ℕ → Tor J) (f : C(Tor J, ℂ)) (N : ℕ) : ℂ :=
  (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, f (v n)

theorem av_norm_le (v : ℕ → Tor J) (f : C(Tor J, ℂ)) (N : ℕ) : ‖av v f N‖ ≤ ‖f‖ := by
  unfold av
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hN']
  calc ‖∑ n ∈ Finset.range N, f (v n)‖ ≤ ∑ n ∈ Finset.range N, ‖f (v n)‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.range N, ‖f‖ := Finset.sum_le_sum fun n _ => f.norm_coe_le_norm _
    _ = N * ‖f‖ := by simp

/-- **Weyl's criterion** (the direction needed here): if all nontrivial
exponential averages vanish, averages of continuous functions converge to the
Haar integral. -/
theorem av_tendsto {v : ℕ → Tor J}
    (h : ∀ m : Fin J → ℤ, m ≠ 0 → Tendsto (av v (UnitAddTorus.mFourier m)) atTop (𝓝 0))
    (f : C(Tor J, ℂ)) : Tendsto (av v f) atTop (𝓝 (∫ x, f x ∂haarT J)) := by
  have hint : ∀ g : C(Tor J, ℂ), Integrable (fun x => g x) (haarT J) := fun g =>
    g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hspan : ∀ g ∈ Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin J))),
      Tendsto (av v g) atTop (𝓝 (∫ x, g x ∂haarT J)) := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨m, rfl⟩ := hg
      by_cases hm : m = 0
      · subst hm
        rw [UnitAddTorus.mFourier_zero]
        simp only [ContinuousMap.one_apply, integral_const, probReal_univ, one_smul]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with N hN
        have : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
        simp [av, this]
      · rw [integral_mFourier hm]; exact h m hm
    | zero =>
      have e : av v (0 : C(Tor J, ℂ)) = fun _ => 0 := by funext N; simp [av]
      have e2 : ∫ x, (0 : C(Tor J, ℂ)) x ∂haarT J = 0 := by simp
      rw [e, e2]; exact tendsto_const_nhds
    | add g₁ g₂ _ _ h1 h2 =>
      have e : av v (g₁ + g₂) = fun N => av v g₁ N + av v g₂ N := by
        funext N; simp [av, Finset.sum_add_distrib, mul_add]
      have e2 : ∫ x, (g₁ + g₂) x ∂haarT J = ∫ x, g₁ x ∂haarT J + ∫ x, g₂ x ∂haarT J := by
        simp only [ContinuousMap.add_apply]; exact integral_add (hint _) (hint _)
      rw [e, e2]; exact h1.add h2
    | smul c g _ h1 =>
      have e : av v (c • g) = fun N => c * av v g N := by
        funext N
        simp only [av, ContinuousMap.smul_apply, smul_eq_mul, ← Finset.mul_sum]; ring
      have e2 : ∫ x, (c • g) x ∂haarT J = c * ∫ x, g x ∂haarT J := by
        simp only [ContinuousMap.smul_apply, smul_eq_mul]; exact integral_const_mul _ _
      rw [e, e2]; exact h1.const_mul c
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hf : f ∈ closure (Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin J))) :
      Set C(Tor J, ℂ)) := by
    have := UnitAddTorus.span_mFourier_closure_eq_top (d := Fin J)
    rw [← Submodule.topologicalClosure_coe, this]; trivial
  obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.1 hf (ε / 3) (by positivity)
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 (hspan g hg) (ε / 3) (by positivity)
  refine ⟨N₀, fun N hN => ?_⟩
  have h1 := hN₀ N hN
  rw [dist_eq_norm] at h1 hfg ⊢
  have e1 : av v f N - av v g N = av v (f - g) N := by
    simp [av, Finset.sum_sub_distrib, mul_sub]
  have e2 : ‖∫ x, g x ∂haarT J - ∫ x, f x ∂haarT J‖ ≤ ‖f - g‖ := by
    rw [← integral_sub (hint _) (hint _)]
    have := norm_integral_le_of_norm_le_const (μ := haarT J) (f := fun x => g x - f x)
      (C := ‖f - g‖) (Eventually.of_forall fun x => by
        rw [← norm_neg, neg_sub]; exact (f - g).norm_coe_le_norm x)
    simpa using this
  have e3 := av_norm_le v (f - g) N
  rw [← e1] at e3
  calc ‖av v f N - ∫ x, f x ∂haarT J‖ = ‖(av v f N - av v g N) + (av v g N - ∫ x, g x ∂haarT J) +
        (∫ x, g x ∂haarT J - ∫ x, f x ∂haarT J)‖ := by congr 1; ring
    _ ≤ ‖av v f N - av v g N‖ + ‖av v g N - ∫ x, g x ∂haarT J‖ +
        ‖∫ x, g x ∂haarT J - ∫ x, f x ∂haarT J‖ := norm_add₃_le
    _ < ε := by linarith

end Torus

/-! ### Radix selection -/

theorem dnorm_of_cos_neg {y : ℝ} (h : Real.cos (2 * Real.pi * y) < 0) : 1 / 4 ≤ dnorm y := by
  by_contra hlt
  push Not at hlt
  have h1 : Real.cos (2 * Real.pi * y) = Real.cos (2 * Real.pi * (y - round y)) := by
    rw [show 2 * Real.pi * (y - round y) = 2 * Real.pi * y - (round y : ℝ) * (2 * Real.pi) by ring,
      Real.cos_sub_int_mul_two_pi]
  have h2 := abs_lt.1 (show |y - round y| < 1 / 4 from hlt)
  have hpi := Real.pi_pos
  have : 0 < Real.cos (2 * Real.pi * (y - round y)) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩
  rw [h1] at h
  linarith

/-- The orbit `(n H, n² H, …, n^J H)` in the torus. -/
noncomputable def orbit (H : ℝ) (J : ℕ) (n : ℕ) : Tor J :=
  fun j => (((n : ℝ) ^ (j.val + 1) * H : ℝ) : UnitAddCircle)

theorem orbit_exponential (hW : WeylPolynomial) {H : ℝ} (hH : Irrational H) {J : ℕ}
    {m : Fin J → ℤ} (hm : m ≠ 0) :
    Tendsto (av (orbit H J) (UnitAddTorus.mFourier m)) atTop (𝓝 0) := by
  let P : Polynomial ℝ := ∑ j : Fin J, Polynomial.C ((m j : ℝ) * H) * Polynomial.X ^ (j.val + 1)
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hm
  have hcoeff : P.coeff (i.val + 1) = (m i : ℝ) * H := by
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      rw [if_neg]
      intro h
      exact hj (Fin.ext (by omega))
    · simp
  have h := hW P ⟨i.val + 1, by omega, by
    rw [hcoeff]; exact hH.intCast_mul hi⟩
  refine h.congr fun N => ?_
  unfold av
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, orbit, fourier_coe_apply]
  rw [← Complex.exp_sum]
  congr 1
  simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  push_cast
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **Radix selection.** For irrational `H` and every depth `J`, every large
dyadic window `(B, 2B]` contains a radix `b` with `‖b^j H‖ ≥ 1/4` for all
`1 ≤ j ≤ J`. -/
theorem exists_radix (hW : WeylPolynomial) {H : ℝ} (hH : Irrational H) (J : ℕ) :
    ∃ B₀ : ℕ, ∀ B, B₀ ≤ B → ∃ b, B < b ∧ b ≤ 2 * B ∧
      ∀ j, 1 ≤ j → j ≤ J → 1 / 4 ≤ dnorm ((b : ℝ) ^ j * H) := by
  -- a nonnegative bump supported in the box
  let φ : Tor J → ℝ := fun x => ∏ j, max 0 (-(fourier 1 (x j) : ℂ).re)
  have hφc : Continuous φ := by
    refine continuous_finsetProd _ fun j _ => continuous_const.max ?_
    exact (Complex.continuous_re.comp ((fourier 1).continuous.comp (continuous_apply j))).neg
  have hφ0 : ∀ x, 0 ≤ φ x := fun x => Finset.prod_nonneg fun j _ => le_max_left _ _
  have hre : ∀ y : ℝ, (fourier 1 ((y : ℝ) : UnitAddCircle) : ℂ).re = Real.cos (2 * Real.pi * y) := by
    intro y
    rw [fourier_coe_apply, show (2 * Real.pi * Complex.I * (1 : ℤ) * (y : ℂ) / (1 : ℝ) : ℂ) =
      ((2 * Real.pi * y : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_re]
  have hφ1 : φ (fun _ => ((1 / 2 : ℝ) : UnitAddCircle)) ≠ 0 := by
    simp only [φ, hre, show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi]
    norm_num
  have hI : 0 < ∫ x, φ x ∂haarT J :=
    hφc.integral_pos_of_hasCompactSupport_nonneg_ne_zero (HasCompactSupport.of_compactSpace _) hφ0 hφ1
  set I := ∫ x, φ x ∂haarT J with hIdef
  let f : C(Tor J, ℂ) := ⟨fun x => (φ x : ℂ), Complex.continuous_ofReal.comp hφc⟩
  have hlim := av_tendsto (fun m hm => orbit_exponential hW hH (J := J) hm) f
  have hfI : ∫ x, f x ∂haarT J = (I : ℂ) := by
    rw [hIdef]; exact integral_ofReal
  rw [hfI] at hlim
  let S : ℕ → ℝ := fun N => ∑ n ∈ Finset.range N, φ (orbit H J n)
  have havS : ∀ N, av (orbit H J) f N = (((N : ℝ)⁻¹ * S N : ℝ) : ℂ) := by
    intro N; simp only [av, S, f, ContinuousMap.coe_mk]; push_cast; rfl
  have hlim2 : Tendsto (fun N : ℕ => (((N : ℝ)⁻¹ * S N : ℝ) : ℂ)) atTop (𝓝 (I : ℂ)) :=
    hlim.congr havS
  have hlimR : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * S N) atTop (𝓝 I) := by
    have := (Complex.continuous_re.tendsto _).comp hlim2
    simpa only [Function.comp_def, Complex.ofReal_re] using this
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 hlimR (I / 8) (by positivity)
  refine ⟨N₀ + 1, fun B hB => ?_⟩
  have hB1 : 1 ≤ B := by omega
  by_contra hne
  push Not at hne
  -- no good radix: the partial sums do not grow over the window
  have hzero : ∀ n, B < n → n ≤ 2 * B → φ (orbit H J n) = 0 := by
    intro n h1 h2
    obtain ⟨j, hj1, hj2, hj3⟩ := hne n h1 h2
    refine Finset.prod_eq_zero (Finset.mem_univ (⟨j - 1, by omega⟩ : Fin J)) ?_
    refine max_eq_left (neg_nonpos.2 ?_)
    by_contra hc
    push Not at hc
    have : orbit H J n ⟨j - 1, by omega⟩ = (((n : ℝ) ^ j * H : ℝ) : UnitAddCircle) := by
      simp only [orbit]; rw [Nat.sub_add_cancel hj1]
    rw [this, hre] at hc
    exact absurd (dnorm_of_cos_neg hc) (not_le.2 hj3)
  have hSS : S (2 * B + 1) = S (B + 1) := by
    simp only [S]
    symm
    refine Finset.sum_subset (fun n hn => ?_) fun n hn hn' => ?_
    · rw [Finset.mem_range] at hn ⊢; omega
    · rw [Finset.mem_range] at hn hn'
      exact hzero n (by omega) (by omega)
  have h1 := hN₀ (2 * B + 1) (by omega)
  have h2 := hN₀ (B + 1) (by omega)
  rw [Real.dist_eq, abs_lt] at h1 h2
  have hBR : (1 : ℝ) ≤ B := by exact_mod_cast hB1
  have p1 : (0 : ℝ) < ((2 * B + 1 : ℕ) : ℝ) := by positivity
  have p2 : (0 : ℝ) < ((B + 1 : ℕ) : ℝ) := by positivity
  have h3 : 7 / 8 * I * ((2 * B + 1 : ℕ) : ℝ) < S (2 * B + 1) := by
    have : 7 / 8 * I < ((2 * B + 1 : ℕ) : ℝ)⁻¹ * S (2 * B + 1) := by linarith [h1.1]
    rwa [inv_mul_eq_div, lt_div_iff₀ p1] at this
  have h4 : S (B + 1) < 9 / 8 * I * ((B + 1 : ℕ) : ℝ) := by
    have : ((B + 1 : ℕ) : ℝ)⁻¹ * S (B + 1) < 9 / 8 * I := by linarith [h2.2]
    rwa [inv_mul_eq_div, div_lt_iff₀ p2] at this
  rw [hSS] at h3
  push_cast at h3 h4
  nlinarith

end Weyl
end InfoTheory.PaperProofs.UniversalPolarCodesCompoundGap
