import InfoTheory.PaperProofs.PrivateGaussianLogconcaveReleaseBarrierSupport.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Proposition 2: Structural Obstructions and Heavy-Tailed Contrast

Formalizes all four inequalities of Proposition~\ref{prop:obstructions}:
1. Gronwall cutoff lower bound (`gronwall_cutoff_bound`, eq.~\eqref{eq:gronwall});
2. Block-chaining optimization (`block_chaining_opt`, eq.~\eqref{eq:block-opt});
3. One-dimensional Cauchy tail ratio (`cauchy_1d_tail_ratio`, eq.~\eqref{eq:cauchy-1d});
4. Multivariate Cauchy fixed-center covariance sensitivity (`cauchy_mv_sensitivity`, eq.~\eqref{eq:cauchy-mv}).
-/

open scoped BigOperators NNReal Real Matrix
open MeasureTheory Set

namespace InfoTheory.PaperProofs.PrivateGaussianLogconcaveReleaseBarrier

/-! ### Part 1a: Gronwall cutoff bound -/

/-- **Proposition 2, Part 1 (Gronwall cutoff bound, eq. (12))**:
Any `C¹` cutoff `f : [-L/8, 0] → [0, 1]` with `f(-L/8) = 0`, `f(0) ≥ 1/2`, and
`f'(x) ≤ λ (f(x) + τ)` on `[-L/8, 0]` must satisfy `λ ≥ (8/L) * log(1 + 1/(2τ))`. -/
theorem gronwall_cutoff_bound {L τ lam : ℝ} {f f' : ℝ → ℝ}
    (hL : 64 ≤ L) (hτ_pos : 0 < τ) (_hτ_lt : τ < 1 / 2)
    (hf_nonneg : ∀ x ∈ Icc (-L / 8) 0, 0 ≤ f x)
    (hf_left : f (-L / 8) = 0) (hf_right : 1 / 2 ≤ f 0)
    (hf_deriv : ∀ x ∈ Icc (-L / 8) 0, HasDerivAt f (f' x) x)
    (hf_ineq : ∀ x ∈ Icc (-L / 8) 0, f' x ≤ lam * (f x + τ)) :
    (8 / L) * Real.log (1 + 1 / (2 * τ)) ≤ lam := by
  have hL_pos : 0 < L := by linarith
  let g : ℝ → ℝ := fun x => Real.log (f x + τ) - lam * x
  have hg_deriv : ∀ x ∈ Icc (-L / 8) 0,
      HasDerivAt g (f' x / (f x + τ) - lam) x := by
    intro x hx
    have hpos : 0 < f x + τ := by linarith [hf_nonneg x hx]
    have h1 : HasDerivAt (fun t => f t + τ) (f' x) x := (hf_deriv x hx).add_const τ
    have h2 : HasDerivAt (fun t => Real.log (f t + τ)) (f' x / (f x + τ)) x :=
      h1.log hpos.ne'
    have h3 : HasDerivAt (fun t => lam * t) lam x := by
      simpa using (hasDerivAt_id x).const_mul lam
    exact h2.sub h3
  have hg_nonpos : ∀ x ∈ Ioo (-L / 8) 0, f' x / (f x + τ) - lam ≤ 0 := by
    intro x hx
    have hx' : x ∈ Icc (-L / 8) 0 := Ioo_subset_Icc_self hx
    have hpos : 0 < f x + τ := by linarith [hf_nonneg x hx']
    have hdiv : f' x / (f x + τ) ≤ lam := (div_le_iff₀ hpos).mpr (hf_ineq x hx')
    linarith
  have hg_cont : ContinuousOn g (Icc (-L / 8) 0) :=
    fun x hx => (hg_deriv x hx).continuousAt.continuousWithinAt
  have hlt : -L / 8 < (0 : ℝ) := by linarith
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun x => f' x / (f x + τ) - lam)
    hlt hg_cont (fun x hx => hg_deriv x (Ioo_subset_Icc_self hx))
  have hc_nonpos : f' c / (f c + τ) - lam ≤ 0 := hg_nonpos c hc
  rw [hslope] at hc_nonpos
  have hdenom : 0 < (0 : ℝ) - (-L / 8) := by linarith
  have hg_le : g 0 ≤ g (-L / 8) := by
    have := mul_nonpos_of_nonpos_of_nonneg hc_nonpos hdenom.le
    rw [div_mul_cancel₀ _ hdenom.ne'] at this
    linarith
  dsimp only [g] at hg_le
  rw [hf_left] at hg_le
  have hlog_le : Real.log (1 / 2 + τ) ≤ Real.log (f 0 + τ) :=
    Real.log_le_log (by linarith) (by linarith)
  have hlog_ratio : Real.log (1 + 1 / (2 * τ)) = Real.log (1 / 2 + τ) - Real.log τ := by
    rw [← Real.log_div (by linarith) hτ_pos.ne']
    congr 1
    field_simp
    ring
  have hbound : Real.log (1 + 1 / (2 * τ)) ≤ lam * (L / 8) := by
    rw [hlog_ratio]
    rw [zero_add, mul_zero, sub_zero] at hg_le
    have h2 : -(lam * (-L / 8)) = lam * (L / 8) := by ring
    linarith
  have h8L : (8 / L) * Real.log (1 + 1 / (2 * τ)) ≤ (8 / L) * (lam * (L / 8)) :=
    mul_le_mul_of_nonneg_left hbound (by positivity)
  have hsimp : (8 / L) * (lam * (L / 8)) = lam := by field_simp
  linarith

/-! ### Part 1b: Block-chaining optimization -/

/-- **Proposition 2, Part 1 (Block-chaining optimization, eq. (13))**:
For all `k ≥ 2` and `L > 1`, `k * L^(1 / (2 * (k - 1))) ≥ (e / 2) * log L`. -/
theorem block_chaining_opt {k : ℕ} {L : ℝ} (hk : 2 ≤ k) (hL : 1 < L) :
    (Real.exp 1 / 2) * Real.log L ≤ (k : ℝ) * L ^ (1 / (2 * ((k : ℝ) - 1))) := by
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hL_pos : 0 < L := by linarith
  have hlogL : 0 < Real.log L := Real.log_pos hL
  set x : ℝ := (k : ℝ) - 1
  set a : ℝ := (1 / 2) * Real.log L
  have ha_pos : 0 < a := by positivity
  -- e^u ≥ e * u for all u ∈ ℝ (from 1 + (u - 1) ≤ e^(u - 1))
  have hexp_ge : Real.exp 1 * (a / x) ≤ Real.exp (a / x) := by
    have h1 := Real.add_one_le_exp (a / x - 1)
    have h2 : a / x ≤ Real.exp (a / x) / Real.exp 1 := by
      rw [← Real.exp_sub]; linarith
    have h3 := (le_div_iff₀ (Real.exp_pos 1)).mp h2
    linarith
  have hpow : L ^ (1 / (2 * x)) = Real.exp (a / x) := by
    rw [Real.rpow_def_of_pos hL_pos]
    congr 1
    dsimp only [a]
    field_simp [hk1.ne']
  rw [hpow]
  have hstep1 : Real.exp 1 * a ≤ x * Real.exp (a / x) := by
    have := mul_le_mul_of_nonneg_left hexp_ge hk1.le
    have hcancel : x * (Real.exp 1 * (a / x)) = Real.exp 1 * a := by
      field_simp [hk1.ne']
    linarith
  have hstep2 : x * Real.exp (a / x) ≤ (k : ℝ) * Real.exp (a / x) := by
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    dsimp only [x]; linarith
  have hlhs : (Real.exp 1 / 2) * Real.log L = Real.exp 1 * a := by
    dsimp only [a]; ring
  linarith

/-! ### Part 2a: One-dimensional Cauchy tail ratio -/

/-- One-dimensional standard Cauchy upper tail `Q₁(t) = (1/π) * arctan(1/t)`. -/
noncomputable def cauchyTail1D (t : ℝ) : ℝ :=
  (1 / Real.pi) * Real.arctan (1 / t)

lemma arctan_div_strictAntiOn :
    StrictAntiOn (fun u : ℝ => Real.arctan u / u) (Ioi 0) := by
  have hsub : ∀ u : ℝ, 0 < u → u / (1 + u ^ 2) < Real.arctan u := by
    intro u hu
    let h : ℝ → ℝ := fun x => Real.arctan x - x / (1 + x ^ 2)
    have hh_deriv : ∀ x : ℝ, HasDerivAt h (2 * x ^ 2 / (1 + x ^ 2) ^ 2) x := by
      intro x
      have hpos : (1 + x ^ 2 : ℝ) ≠ 0 := by positivity
      have h1 : HasDerivAt Real.arctan (1 / (1 + x ^ 2)) x := by
        simpa [one_div] using Real.hasDerivAt_arctan x
      have h2 : HasDerivAt (fun t : ℝ => t / (1 + t ^ 2))
          ((1 * (1 + x ^ 2) - x * (2 * x)) / (1 + x ^ 2) ^ 2) x := by
        have hd : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * x) x := by
          simpa using (hasDerivAt_pow 2 x).const_add 1
        exact (hasDerivAt_id x).div hd hpos
      convert h1.sub h2 using 1
      field_simp [hpos]
      ring
    have hh_cont : ContinuousOn h (Icc 0 u) :=
      fun x _ => (hh_deriv x).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h
      (fun x => 2 * x ^ 2 / (1 + x ^ 2) ^ 2) hu hh_cont (fun x _ => hh_deriv x)
    have hc_pos : 0 < c := hc.1
    have hderiv_pos : 0 < 2 * c ^ 2 / (1 + c ^ 2) ^ 2 := by positivity
    rw [hslope] at hderiv_pos
    have h0 : h 0 = 0 := by simp [h]
    rw [h0, sub_zero, sub_zero, div_pos_iff_of_pos_right hu] at hderiv_pos
    dsimp only [h] at hderiv_pos
    linarith
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ ?_
  · exact (Real.continuous_arctan.continuousOn).div continuousOn_id
      (fun x hx => (mem_Ioi.mp hx).ne')
  · intro x hx
    rw [interior_Ioi] at hx
    have hx_pos : 0 < x := mem_Ioi.mp hx
    have hd : HasDerivAt (fun u : ℝ => Real.arctan u / u)
        ((1 / (1 + x ^ 2) * x - Real.arctan x * 1) / x ^ 2) x := by
      have h1 : HasDerivAt Real.arctan (1 / (1 + x ^ 2)) x := by
        simpa [one_div] using Real.hasDerivAt_arctan x
      exact h1.div (hasDerivAt_id x) hx_pos.ne'
    rw [hd.deriv]
    have hlt := hsub x hx_pos
    have hnum : 1 / (1 + x ^ 2) * x - Real.arctan x * 1 < 0 := by
      have : 1 / (1 + x ^ 2) * x = x / (1 + x ^ 2) := by ring
      linarith
    exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos hx_pos)

/-- **Proposition 2, Part 2 (1D Cauchy tail ratio, eq. (14))**:
For every `t > 0` and `η > 0`, `Q₁(t) / Q₁((1 + η) * t) < 1 + η`. -/
theorem cauchy_1d_tail_ratio {t η : ℝ} (ht : 0 < t) (hη : 0 < η) :
    cauchyTail1D t / cauchyTail1D ((1 + η) * t) < 1 + η := by
  have h1η : 0 < 1 + η := by linarith
  have hu1 : 0 < 1 / ((1 + η) * t) := by positivity
  have hu2 : 0 < 1 / t := by positivity
  have hlt : 1 / ((1 + η) * t) < 1 / t := by
    rw [div_lt_div_iff₀ (by positivity) ht]
    nlinarith
  have hanti := arctan_div_strictAntiOn hu1 hu2 hlt
  have ha1 : 0 < Real.arctan (1 / ((1 + η) * t)) :=
    Real.arctan_pos.mpr hu1
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcancel : cauchyTail1D t / cauchyTail1D ((1 + η) * t) =
      Real.arctan (1 / t) / Real.arctan (1 / ((1 + η) * t)) := by
    unfold cauchyTail1D
    field_simp [hpi.ne', ha1.ne']
  rw [hcancel, div_lt_iff₀ ha1]
  have h1 : Real.arctan (1 / t) * (1 / ((1 + η) * t)) <
      Real.arctan (1 / ((1 + η) * t)) * (1 / t) := by
    have hanti' : Real.arctan (1 / t) / (1 / t) <
        Real.arctan (1 / ((1 + η) * t)) / (1 / ((1 + η) * t)) := hanti
    rwa [div_lt_div_iff₀ hu2 hu1] at hanti'
  have h2 : Real.arctan (1 / t) < (1 + η) * Real.arctan (1 / ((1 + η) * t)) := by
    have hm := mul_lt_mul_of_pos_right h1 (show (0 : ℝ) < (1 + η) * t by positivity)
    have hlhs : Real.arctan (1 / t) * (1 / ((1 + η) * t)) * ((1 + η) * t) =
        Real.arctan (1 / t) := by field_simp [h1η.ne', ht.ne']
    have hrhs : Real.arctan (1 / ((1 + η) * t)) * (1 / t) * ((1 + η) * t) =
        (1 + η) * Real.arctan (1 / ((1 + η) * t)) := by field_simp [ht.ne']
    linarith
  linarith

/-! ### Part 2b: Multivariate Cauchy fixed-center covariance sensitivity -/

/-- Unnormalized density of `𝒯₁(0, diag(1 + η, 1, ..., 1))` on `ℝᵈ` (with `d ≥ 1`). -/
noncomputable def cauchyUnnormPdf {d : ℕ} [NeZero d] (η : ℝ) (y : Vec d) : ℝ :=
  (1 + η) ^ (-(1 / 2 : ℝ)) *
    (1 + (y ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩) ^ 2 / (1 + η) +
      ∑ i ∈ Finset.univ.erase ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩, (y i) ^ 2) ^
      (-((d : ℝ) + 1) / 2)

/-- Normalization constant `Z_d = ∫ (1 + ‖y‖²)^(-(d+1)/2) dy`. -/
noncomputable def cauchyNormConst (d : ℕ) [NeZero d] : ℝ :=
  ∫ y : Vec d, cauchyUnnormPdf 0 y ∂volume

/-- Multivariate Cauchy probability measure `𝒯₁(0, diag(1 + η, 1, ..., 1))` on `ℝᵈ`. -/
noncomputable def cauchyDiagMeasure (d : ℕ) [NeZero d] (η : ℝ) : Measure (Vec d) :=
  volume.withDensity fun y => ENNReal.ofReal (cauchyUnnormPdf η y / cauchyNormConst d)

/-- The radial-angular statistic `B(y) = y₀² / (1 + ‖y‖₂²)`. -/
noncomputable def cauchyB {d : ℕ} [NeZero d] (y : Vec d) : ℝ :=
  (y ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩) ^ 2 / (1 + euclidNormSq y)

lemma cauchyUnnormPdf_pos {d : ℕ} [NeZero d] {η : ℝ} (hη : 0 ≤ η) (y : Vec d) :
    0 < cauchyUnnormPdf η y := by
  unfold cauchyUnnormPdf
  have h1 : 0 < 1 + η := by linarith
  have h2 : 0 < 1 + (y ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩) ^ 2 / (1 + η) +
      ∑ i ∈ Finset.univ.erase ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩, (y i) ^ 2 := by
    have hsum : 0 ≤ ∑ i ∈ Finset.univ.erase ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩, (y i) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    positivity
  exact mul_pos (Real.rpow_pos_of_pos h1 _) (Real.rpow_pos_of_pos h2 _)

lemma cauchyUnnormPdf_zero_eq {d : ℕ} [NeZero d] (y : Vec d) :
    cauchyUnnormPdf 0 y = (1 + euclidNormSq y) ^ (-((d : ℝ) + 1) / 2) := by
  unfold cauchyUnnormPdf euclidNormSq
  simp only [add_zero, Real.one_rpow, one_mul, div_one]
  congr 1
  have hsum : (y ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩) ^ 2 +
      ∑ i ∈ Finset.univ.erase ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩, (y i) ^ 2 =
      ∑ i : Fin d, (y i) ^ 2 :=
    Finset.add_sum_erase Finset.univ (fun i => (y i) ^ 2) (Finset.mem_univ _)
  linarith

/-- Exact density ratio `f_{0, V}(y) / f_{0, I_d}(y)` for `V = diag(1 + η, 1, ..., 1)`. -/
lemma cauchy_density_ratio {d : ℕ} [NeZero d] {η : ℝ} (hη : 0 < η) (y : Vec d) :
    cauchyUnnormPdf η y / cauchyUnnormPdf 0 y =
      (1 + η) ^ (-(1 / 2 : ℝ)) * (1 - (η / (1 + η)) * cauchyB y) ^ (-((d : ℝ) + 1) / 2) := by
  rw [cauchyUnnormPdf_zero_eq]
  unfold cauchyUnnormPdf cauchyB
  set y0 : ℝ := y ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
  set rest : ℝ := ∑ i ∈ Finset.univ.erase ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩, (y i) ^ 2
  have hnorm : euclidNormSq y = y0 ^ 2 + rest := by
    unfold euclidNormSq
    exact (Finset.add_sum_erase Finset.univ (fun i => (y i) ^ 2) (Finset.mem_univ _)).symm
  have h1η : 0 < 1 + η := by linarith
  have h1norm : 0 < 1 + euclidNormSq y := by linarith [euclidNormSq_nonneg y]
  have hrest : 0 ≤ rest := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hident : 1 + y0 ^ 2 / (1 + η) + rest =
      (1 + euclidNormSq y) * (1 - (η / (1 + η)) * (y0 ^ 2 / (1 + euclidNormSq y))) := by
    rw [hnorm]
    field_simp [h1η.ne', (show (1 + (y0 ^ 2 + rest) : ℝ) ≠ 0 by positivity)]
    ring
  have hpos_factor : 0 < 1 - (η / (1 + η)) * (y0 ^ 2 / (1 + euclidNormSq y)) := by
    have hB_le : y0 ^ 2 / (1 + euclidNormSq y) < 1 := by
      rw [div_lt_one h1norm, hnorm]; linarith
    have hfrac_lt : η / (1 + η) < 1 := by rw [div_lt_one h1η]; linarith
    have hB_nonneg : 0 ≤ y0 ^ 2 / (1 + euclidNormSq y) := by positivity
    nlinarith
  rw [hident, Real.mul_rpow h1norm.le hpos_factor.le]
  have hne : (1 + euclidNormSq y) ^ (-((d : ℝ) + 1) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos h1norm _).ne'
  field_simp [hne]

/-- Lower bound on the log density ratio:
`log(f_{0,V}(y) / f_{0,I_d}(y)) ≥ (η / (2(1+η))) * (d+1) * B(y) - η / 2`. -/
lemma cauchy_log_density_ratio_ge {d : ℕ} [NeZero d] {η : ℝ} (hη : 0 < η) (y : Vec d) :
    (η / (2 * (1 + η))) * ((d : ℝ) + 1) * cauchyB y - η / 2 ≤
      Real.log (cauchyUnnormPdf η y / cauchyUnnormPdf 0 y) := by
  rw [cauchy_density_ratio hη y]
  have h1η : 0 < 1 + η := by linarith
  have h1norm : 0 < 1 + euclidNormSq y := by linarith [euclidNormSq_nonneg y]
  have hB_nonneg : 0 ≤ cauchyB y := by
    unfold cauchyB; positivity
  have hB_lt : cauchyB y < 1 := by
    unfold cauchyB
    rw [div_lt_one h1norm]
    have hle : (y ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩) ^ 2 ≤ euclidNormSq y :=
      Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
    linarith
  set z : ℝ := (η / (1 + η)) * cauchyB y
  have hz_nonneg : 0 ≤ z := by positivity
  have hz_lt : z < 1 := by
    have hfrac : η / (1 + η) < 1 := by rw [div_lt_one h1η]; linarith
    nlinarith
  have h1z_pos : 0 < 1 - z := by linarith
  rw [Real.log_mul (Real.rpow_pos_of_pos h1η _).ne' (Real.rpow_pos_of_pos h1z_pos _).ne',
      Real.log_rpow h1η, Real.log_rpow h1z_pos]
  -- log(1 + η) ≤ η and log(1 - z) ≤ -z
  have hlog1 : Real.log (1 + η) ≤ η := by
    have := Real.log_le_sub_one_of_pos h1η
    linarith
  have hlog2 : Real.log (1 - z) ≤ -z := by
    have := Real.log_le_sub_one_of_pos h1z_pos
    linarith
  have hd_pos : 0 < ((d : ℝ) + 1) / 2 := by positivity
  have hterm1 : -η / 2 ≤ -(1 / 2 : ℝ) * Real.log (1 + η) := by linarith
  have hterm2 : (((d : ℝ) + 1) / 2) * z ≤ (-((d : ℝ) + 1) / 2) * Real.log (1 - z) := by
    have := mul_le_mul_of_nonneg_left hlog2 hd_pos.le
    linarith
  have hrewrite : (((d : ℝ) + 1) / 2) * z = (η / (2 * (1 + η))) * ((d : ℝ) + 1) * cauchyB y := by
    dsimp only [z]; field_simp [h1η.ne']
  linarith

set_option maxHeartbeats 400000 in
/-- One-dimensional integral upper bound:
`∫_{s ∈ [0, ∞)} (1 + s²)^(-(d+1)/2) ds ≤ 3 / √(d + 1)` for `d ≥ 41`. -/
lemma integral_one_add_sq_rpow_le {d : ℕ} (hd : 41 ≤ d) :
    ∫ s in Ici (0 : ℝ), (1 + s ^ 2) ^ (-((d : ℝ) + 1) / 2) ≤ 3 / Real.sqrt ((d : ℝ) + 1) := by
  have hd_real : (41 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  -- Bound on [0, 1] by exp(-(d+1) s² / 4) and on [1, ∞) by 2^(-(d-1)/2) * s^(-2)
  let g : ℝ → ℝ := fun s =>
    if s ≤ 1 then Real.exp (-((d : ℝ) + 1) / 4 * s ^ 2)
    else (2 : ℝ) ^ (-((d : ℝ) - 1) / 2) * s ^ (-2 : ℝ)
  have h_le : ∀ s ∈ Ici (0 : ℝ), (1 + s ^ 2) ^ (-((d : ℝ) + 1) / 2) ≤ g s := by
    intro s hs
    have hs0 : 0 ≤ s := mem_Ici.mp hs
    dsimp only [g]
    split_ifs with h1
    · -- On [0, 1]: exp(s²/2) ≤ 1 + s² (since s² ∈ [0, 1] and exp(1/2) ≤ 2)
      have hs2_le : s ^ 2 ≤ 1 := by nlinarith
      have hexp_le : Real.exp (s ^ 2 / 2) ≤ 1 + s ^ 2 := by
        -- e^u ≤ 1 + 2u for u ∈ [0, 1/2] since e^u ≤ 1/(1-u) ≤ 1 + 2u
        have hu0 : 0 ≤ s ^ 2 / 2 := by positivity
        have hu1 : s ^ 2 / 2 ≤ 1 / 2 := by linarith
        have hinv : Real.exp (s ^ 2 / 2) ≤ (1 - s ^ 2 / 2)⁻¹ := by
          have h1m : 0 < 1 - s ^ 2 / 2 := by linarith
          have h1 := Real.add_one_le_exp (-(s ^ 2 / 2))
          rw [Real.exp_neg] at h1
          exact (le_inv_comm₀ (Real.exp_pos _) h1m).mpr (by linarith)
        have hfrac : (1 - s ^ 2 / 2)⁻¹ ≤ 1 + s ^ 2 := by
          have h1m : 0 < 1 - s ^ 2 / 2 := by linarith
          rw [inv_le_iff_one_le_mul₀ h1m]
          nlinarith
        linarith
      have hpow_le : (1 + s ^ 2) ^ (-((d : ℝ) + 1) / 2) ≤
          (Real.exp (s ^ 2 / 2)) ^ (-((d : ℝ) + 1) / 2) := by
        rw [neg_div, Real.rpow_neg (by positivity), Real.rpow_neg (Real.exp_pos _).le]
        exact inv_anti₀ (Real.rpow_pos_of_pos (Real.exp_pos _) _)
          (Real.rpow_le_rpow (Real.exp_pos _).le hexp_le (by positivity))
      rw [← Real.exp_mul] at hpow_le
      convert hpow_le using 2
      ring
    · -- On (1, ∞): 1 + s² ≥ 2 and 1 + s² ≥ s²
      have h1 : 1 < s := lt_of_not_ge h1
      have hs_pos : 0 < s := by linarith
      have h2_le : (2 : ℝ) ≤ 1 + s ^ 2 := by nlinarith
      have hs2_le : s ^ 2 ≤ 1 + s ^ 2 := by linarith
      have hprod : (2 : ℝ) ^ (((d : ℝ) - 1) / 2) * s ^ 2 ≤ (1 + s ^ 2) ^ (((d : ℝ) + 1) / 2) := by
        have hA : (2 : ℝ) ^ (((d : ℝ) - 1) / 2) ≤ (1 + s ^ 2) ^ (((d : ℝ) - 1) / 2) :=
          Real.rpow_le_rpow (by positivity) h2_le (by linarith)
        have hB : s ^ 2 ≤ (1 + s ^ 2) ^ (1 : ℝ) := by simp [hs2_le]
        have hmul := mul_le_mul hA hB (sq_nonneg s) (Real.rpow_nonneg (by positivity) _)
        rw [← Real.rpow_add (by positivity)] at hmul
        convert hmul using 2
        ring
      have hinv : (1 + s ^ 2) ^ (-((d : ℝ) + 1) / 2) ≤
          ((2 : ℝ) ^ (((d : ℝ) - 1) / 2) * s ^ 2)⁻¹ := by
        rw [neg_div, Real.rpow_neg (by positivity)]
        exact inv_anti₀ (by positivity) hprod
      have hrhs : ((2 : ℝ) ^ (((d : ℝ) - 1) / 2) * s ^ 2)⁻¹ =
          (2 : ℝ) ^ (-((d : ℝ) - 1) / 2) * s ^ (-2 : ℝ) := by
        rw [mul_inv, neg_div, Real.rpow_neg (by positivity), Real.rpow_neg hs_pos.le,
            show s ^ (2 : ℝ) = s ^ (2 : ℕ) from Real.rpow_two s]
      linarith
  -- Now integrate the two pieces on [0, 1] and [1, ∞)
  have hint_g1 : IntegrableOn (fun s : ℝ => Real.exp (-((d : ℝ) + 1) / 4 * s ^ 2)) (Ici 0) := by
    have heq : (fun s : ℝ => Real.exp (-((d : ℝ) + 1) / 4 * s ^ 2)) =
        (fun s : ℝ => Real.exp (-(((d : ℝ) + 1) / 4) * s ^ 2)) := by
      ext s; congr 1; ring
    rw [heq]
    exact (integrable_exp_neg_mul_sq (show (0 : ℝ) < ((d : ℝ) + 1) / 4 by positivity)).integrableOn
  have hint_g2 : IntegrableOn (fun s : ℝ => (2 : ℝ) ^ (-((d : ℝ) - 1) / 2) * s ^ (-2 : ℝ)) (Ioi 1) := by
    exact (integrableOn_Ioi_rpow_of_lt (show (-2 : ℝ) < -1 by norm_num) zero_lt_one).const_mul _
  have hsplit : Ici (0 : ℝ) = Icc 0 1 ∪ Ioi 1 := by
    ext x; simp only [mem_Ici, mem_union, mem_Icc, mem_Ioi]; constructor
    · intro hx; by_cases h : x ≤ 1; exact Or.inl ⟨hx, h⟩; exact Or.inr (lt_of_not_ge h)
    · rintro (⟨hx, _⟩ | hx); exact hx; linarith
  have hdisj : Disjoint (Icc (0 : ℝ) 1) (Ioi 1) := by
    rw [Set.disjoint_left]; intro x hx1 hx2; linarith [hx1.2, mem_Ioi.mp hx2]
  have hint_f1 : IntegrableOn (fun s : ℝ => (1 + s ^ 2) ^ (-((d : ℝ) + 1) / 2)) (Icc 0 1) := by
    refine ContinuousOn.integrableOn_Icc ?_
    exact (continuousOn_const.add (continuousOn_id.pow 2)).rpow_const fun s _ =>
      Or.inl (show (0 : ℝ) < 1 + s ^ 2 by positivity).ne'
  have hint_f2 : IntegrableOn (fun s : ℝ => (1 + s ^ 2) ^ (-((d : ℝ) + 1) / 2)) (Ioi 1) := by
    refine hint_g2.mono' ?_ ?_
    · exact ((continuous_const.add (continuous_id.pow 2)).rpow_const fun s =>
        Or.inl (show (0 : ℝ) < 1 + s ^ 2 by positivity).ne').aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      have hle := h_le s (le_of_lt (lt_trans zero_lt_one (mem_Ioi.mp hs)))
      dsimp only [g] at hle
      rw [if_neg (not_le.mpr (mem_Ioi.mp hs))] at hle
      exact hle
  rw [hsplit, setIntegral_union hdisj measurableSet_Ioi hint_f1 hint_f2]
  -- Bound piece 1: ∫_{Icc 0 1} ≤ ∫_{Ici 0} exp(-((d+1)/4) s²) = √(π / ((d+1)/4)) / 2 = √π / √(d+1)
  have hpiece1 : ∫ s in Icc (0 : ℝ) 1, (1 + s ^ 2) ^ (-((d : ℝ) + 1) / 2) ≤
      Real.sqrt Real.pi / Real.sqrt ((d : ℝ) + 1) := by
    calc ∫ s in Icc (0 : ℝ) 1, (1 + s ^ 2) ^ (-((d : ℝ) + 1) / 2)
        ≤ ∫ s in Icc (0 : ℝ) 1, Real.exp (-((d : ℝ) + 1) / 4 * s ^ 2) := by
          refine setIntegral_mono_on hint_f1 (hint_g1.mono_set Icc_subset_Ici_self) measurableSet_Icc ?_
          intro s hs
          have hle := h_le s hs.1
          dsimp only [g] at hle
          rwa [if_pos hs.2] at hle
      _ ≤ ∫ s in Ici (0 : ℝ), Real.exp (-((d : ℝ) + 1) / 4 * s ^ 2) := by
          exact setIntegral_mono_set hint_g1 (ae_of_all _ fun s => (Real.exp_pos _).le)
            (Filter.Eventually.of_forall Icc_subset_Ici_self)
      _ = Real.sqrt Real.pi / Real.sqrt ((d : ℝ) + 1) := by
          have hgauss := integral_gaussian_Ioi (((d : ℝ) + 1) / 4)
          have heq : (∫ s in Ici (0 : ℝ), Real.exp (-((d : ℝ) + 1) / 4 * s ^ 2)) =
              ∫ s in Ioi (0 : ℝ), Real.exp (-(((d : ℝ) + 1) / 4) * s ^ 2) := by
            rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
            congr 1; ext s; congr 1; ring
          rw [heq, hgauss]
          rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_div hd1_pos.le,
              show Real.sqrt (4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]]
          field_simp
  -- Bound piece 2: ∫_{Ioi 1} ≤ 2^(-(d-1)/2) * ∫_{Ioi 1} s^(-2) = 2^(-(d-1)/2) ≤ 1 / √(d+1)
  have hpiece2 : ∫ s in Ioi (1 : ℝ), (1 + s ^ 2) ^ (-((d : ℝ) + 1) / 2) ≤
      1 / Real.sqrt ((d : ℝ) + 1) := by
    calc ∫ s in Ioi (1 : ℝ), (1 + s ^ 2) ^ (-((d : ℝ) + 1) / 2)
        ≤ ∫ s in Ioi (1 : ℝ), (2 : ℝ) ^ (-((d : ℝ) - 1) / 2) * s ^ (-2 : ℝ) := by
          refine setIntegral_mono_on hint_f2 hint_g2 measurableSet_Ioi ?_
          intro s hs
          have hle := h_le s (le_of_lt (lt_trans zero_lt_one (mem_Ioi.mp hs)))
          dsimp only [g] at hle
          rwa [if_neg (not_le.mpr (mem_Ioi.mp hs))] at hle
      _ = (2 : ℝ) ^ (-((d : ℝ) - 1) / 2) * ∫ s in Ioi (1 : ℝ), s ^ (-2 : ℝ) :=
          integral_const_mul _ _
      _ = (2 : ℝ) ^ (-((d : ℝ) - 1) / 2) := by
          rw [integral_Ioi_rpow_of_lt (show (-2 : ℝ) < -1 by norm_num) zero_lt_one]
          norm_num
      _ ≤ 1 / Real.sqrt ((d : ℝ) + 1) := by
          rw [neg_div, Real.rpow_neg (by positivity), one_div]
          refine inv_anti₀ (Real.sqrt_pos.mpr hd1_pos) ?_
          -- √(d + 1) ≤ 2^((d-1)/2) ↔ d + 1 ≤ 2^(d-1)
          have h2pow : (d : ℝ) + 1 ≤ (2 : ℝ) ^ ((d : ℝ) - 1) := by
            have hnat : d + 1 ≤ 2 ^ (d - 1) := by
              have h4 : ∀ m : ℕ, 4 ≤ m → m + 1 ≤ 2 ^ (m - 1) := by
                intro m hm
                induction m, hm using Nat.le_induction with
                | base => norm_num
                | succ k hk ih =>
                  have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel (by omega)
                  have : 2 ^ (k + 1 - 1) = 2 * 2 ^ (k - 1) := by
                    rw [show k + 1 - 1 = k - 1 + 1 by omega, pow_succ]; ring
                  omega
              exact h4 d (by omega)
            have hcast : ((d + 1 : ℕ) : ℝ) ≤ ((2 ^ (d - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
            rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] at hcast
            rw [show ((d : ℝ) - 1) = ((d - 1 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega)]; simp,
                Real.rpow_natCast]
            exact hcast
          have hsq : (Real.sqrt ((d : ℝ) + 1)) ^ 2 ≤ ((2 : ℝ) ^ (((d : ℝ) - 1) / 2)) ^ 2 := by
            rw [Real.sq_sqrt hd1_pos.le, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            convert h2pow using 2; ring
          nlinarith [Real.sqrt_nonneg ((d : ℝ) + 1), Real.rpow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (((d : ℝ) - 1) / 2)]
  -- √π < 2 since π < 4
  have hsqrtpi : Real.sqrt Real.pi ≤ 2 := by
    have hpi4 : Real.pi ≤ 4 := by linarith [Real.pi_lt_d4]
    calc Real.sqrt Real.pi ≤ Real.sqrt 4 := Real.sqrt_le_sqrt hpi4
      _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]
  have hcomb : Real.sqrt Real.pi / Real.sqrt ((d : ℝ) + 1) + 1 / Real.sqrt ((d : ℝ) + 1) ≤
      3 / Real.sqrt ((d : ℝ) + 1) := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  linarith

/-- One-dimensional tail ratio lower bound for `B(Y') = y₀² / (1 + ‖y‖₂²)`:
for `d ≥ 41`, `L ≥ 320`, `u = min((d - 1)/2, L/16)`,
`∫_{s ≥ √(u/(d+1-u))} (1 + s²)^(-(d+1)/2) ds / ∫_{s ≥ 0} (1 + s²)^(-(d+1)/2) ds ≥ exp(-L/8)`. -/
lemma cauchy_1d_proj_tail_lower {d : ℕ} {L : ℝ} (hd : 41 ≤ d) (hL : 320 ≤ L) :
    let u := min (((d : ℝ) - 1) / 2) (L / 16)
    Real.exp (-L / 8) ≤
      (∫ s in Ici (Real.sqrt (u / ((d : ℝ) + 1 - u))), (1 + s ^ 2) ^ (-((d : ℝ) + 1) / 2)) /
      (∫ s in Ici (0 : ℝ), (1 + s ^ 2) ^ (-((d : ℝ) + 1) / 2)) := by
  intro u
  have hd_real : (41 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hu_ge : 20 ≤ u := le_min (by linarith) (by linarith)
  have hu_le_d : u ≤ ((d : ℝ) - 1) / 2 := min_le_left _ _
  have hu_le_L : u ≤ L / 16 := min_le_right _ _
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  have hdenom_pos : 0 < (d : ℝ) + 1 - u := by linarith
  have hdenom_ge : ((d : ℝ) + 3) / 2 ≤ (d : ℝ) + 1 - u := by linarith
  set s0 : ℝ := Real.sqrt (u / ((d : ℝ) + 1 - u))
  set s1 : ℝ := Real.sqrt ((u + 1) / ((d : ℝ) + 1 - u))
  have hs0_nonneg : 0 ≤ s0 := Real.sqrt_nonneg _
  have hs0_lt_s1 : s0 < s1 := by
    refine Real.sqrt_lt_sqrt (by positivity) ?_
    exact div_lt_div_of_pos_right (by linarith) hdenom_pos
  -- Lower bound integrand on [s0, s1] by exp(-(u + 1))
  have h_integrand_ge : ∀ s ∈ Icc s0 s1,
      Real.exp (-(u + 1)) ≤ (1 + s ^ 2) ^ (-((d : ℝ) + 1) / 2) := by
    intro s hs
    have hs2_le : s ^ 2 ≤ (u + 1) / ((d : ℝ) + 1 - u) := by
      have h1 : s ^ 2 ≤ s1 ^ 2 := sq_le_sq' (by linarith [hs.1]) hs.2
      rwa [Real.sq_sqrt (by positivity)] at h1
    have hlog_le : Real.log (1 + s ^ 2) ≤ (u + 1) / ((d : ℝ) + 1 - u) := by
      have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + s ^ 2 by positivity)
      linarith
    have hexp_bound : -((d : ℝ) + 1) / 2 * Real.log (1 + s ^ 2) ≥ -(u + 1) := by
      have hratio : ((d : ℝ) + 1) / (2 * ((d : ℝ) + 1 - u)) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      have hmul : (((d : ℝ) + 1) / 2) * ((u + 1) / ((d : ℝ) + 1 - u)) ≤ u + 1 := by
        have : (((d : ℝ) + 1) / 2) * ((u + 1) / ((d : ℝ) + 1 - u)) =
            (((d : ℝ) + 1) / (2 * ((d : ℝ) + 1 - u))) * (u + 1) := by
          field_simp [hdenom_pos.ne']
        rw [this]
        nlinarith
      have hmul2 : (((d : ℝ) + 1) / 2) * Real.log (1 + s ^ 2) ≤
          (((d : ℝ) + 1) / 2) * ((u + 1) / ((d : ℝ) + 1 - u)) :=
        mul_le_mul_of_nonneg_left hlog_le (by positivity)
      linarith
    rw [Real.rpow_def_of_pos (by positivity)]
    exact Real.exp_le_exp.mpr (by linarith)
  -- Lower bound length s1 - s0 ≥ 1 / (2 * √(u + 1) * √(d + 1))
  have hlen : 1 / (2 * Real.sqrt (u + 1) * Real.sqrt ((d : ℝ) + 1)) ≤ s1 - s0 := by
    have hdiff_sq : (s1 - s0) * (s1 + s0) = 1 / ((d : ℝ) + 1 - u) := by
      have h1 : (s1 - s0) * (s1 + s0) = s1 ^ 2 - s0 ^ 2 := by ring
      rw [h1, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      field_simp [hdenom_pos.ne']
      ring
    have hsum_pos : 0 < s1 + s0 := by linarith
    have hsum_le : s1 + s0 ≤ 2 * Real.sqrt (u + 1) / Real.sqrt ((d : ℝ) + 1 - u) := by
      have hs1_eq : s1 = Real.sqrt (u + 1) / Real.sqrt ((d : ℝ) + 1 - u) :=
        Real.sqrt_div (by positivity) _
      have h2s1 : 2 * s1 = 2 * Real.sqrt (u + 1) / Real.sqrt ((d : ℝ) + 1 - u) := by
        rw [hs1_eq]; ring
      linarith
    have hsqrt_le : Real.sqrt ((d : ℝ) + 1 - u) ≤ Real.sqrt ((d : ℝ) + 1) :=
      Real.sqrt_le_sqrt (by linarith)
    have hstep : s1 - s0 = (1 / ((d : ℝ) + 1 - u)) / (s1 + s0) := by
      rw [eq_div_iff hsum_pos.ne']; exact hdiff_sq
    rw [hstep]
    have hlow : (1 / ((d : ℝ) + 1 - u)) / (2 * Real.sqrt (u + 1) / Real.sqrt ((d : ℝ) + 1 - u)) ≤
        (1 / ((d : ℝ) + 1 - u)) / (s1 + s0) :=
      div_le_div_of_nonneg_left (by positivity) hsum_pos hsum_le
    have hsimp : (1 / ((d : ℝ) + 1 - u)) / (2 * Real.sqrt (u + 1) / Real.sqrt ((d : ℝ) + 1 - u)) =
        1 / (2 * Real.sqrt (u + 1) * Real.sqrt ((d : ℝ) + 1 - u)) := by
      have hsq : Real.sqrt ((d : ℝ) + 1 - u) * Real.sqrt ((d : ℝ) + 1 - u) = (d : ℝ) + 1 - u :=
        Real.mul_self_sqrt hdenom_pos.le
      have hne : Real.sqrt ((d : ℝ) + 1 - u) ≠ 0 := (Real.sqrt_pos.mpr hdenom_pos).ne'
      field_simp [hne, hdenom_pos.ne']
      linarith
    have hmono : 1 / (2 * Real.sqrt (u + 1) * Real.sqrt ((d : ℝ) + 1)) ≤
        1 / (2 * Real.sqrt (u + 1) * Real.sqrt ((d : ℝ) + 1 - u)) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      exact mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
    linarith
  -- Integrability of f on Ici 0
  have hint_full : IntegrableOn (fun s : ℝ => (1 + s ^ 2) ^ (-((d : ℝ) + 1) / 2)) (Ici 0) := by
    have hsplit : Ici (0 : ℝ) = Icc 0 1 ∪ Ioi 1 := by
      ext x; simp only [mem_Ici, mem_union, mem_Icc, mem_Ioi]; constructor
      · intro hx; by_cases h : x ≤ 1; exact Or.inl ⟨hx, h⟩; exact Or.inr (lt_of_not_ge h)
      · rintro (⟨hx, _⟩ | hx); exact hx; linarith
    rw [hsplit]
    refine IntegrableOn.union ?_ ?_
    · exact ((continuousOn_const.add (continuousOn_id.pow 2)).rpow_const
        fun s _ => Or.inl (show (0 : ℝ) < 1 + s ^ 2 by positivity).ne').integrableOn_Icc
    · refine ((integrableOn_Ioi_rpow_of_lt (show (-2 : ℝ) < -1 by norm_num) zero_lt_one).const_mul
        ((2 : ℝ) ^ (-((d : ℝ) - 1) / 2))).mono' ?_ ?_
      · exact ((continuous_const.add (continuous_id.pow 2)).rpow_const
          fun s => Or.inl (show (0 : ℝ) < 1 + s ^ 2 by positivity).ne').aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
        have hs1 : 1 < s := mem_Ioi.mp hs
        have hprod : (2 : ℝ) ^ (((d : ℝ) - 1) / 2) * s ^ 2 ≤ (1 + s ^ 2) ^ (((d : ℝ) + 1) / 2) := by
          have hA : (2 : ℝ) ^ (((d : ℝ) - 1) / 2) ≤ (1 + s ^ 2) ^ (((d : ℝ) - 1) / 2) :=
            Real.rpow_le_rpow (by positivity) (by nlinarith) (by linarith)
          have hB : s ^ 2 ≤ (1 + s ^ 2) ^ (1 : ℝ) := by simp
          have hmul := mul_le_mul hA hB (sq_nonneg s) (Real.rpow_nonneg (by positivity) _)
          rw [← Real.rpow_add (by positivity)] at hmul
          convert hmul using 2; ring
        have hinv : (1 + s ^ 2) ^ (-((d : ℝ) + 1) / 2) ≤
            ((2 : ℝ) ^ (((d : ℝ) - 1) / 2) * s ^ 2)⁻¹ := by
          rw [neg_div, Real.rpow_neg (by positivity)]
          exact inv_anti₀ (by positivity) hprod
        have hrhs : ((2 : ℝ) ^ (((d : ℝ) - 1) / 2) * s ^ 2)⁻¹ =
            (2 : ℝ) ^ (-((d : ℝ) - 1) / 2) * s ^ (-2 : ℝ) := by
          rw [mul_inv, neg_div, Real.rpow_neg (by positivity), Real.rpow_neg (by linarith),
              show s ^ (2 : ℝ) = s ^ (2 : ℕ) from Real.rpow_two s]
        linarith
  -- Lower bound numerator
  have hnum_ge : Real.exp (-(u + 1)) / (2 * Real.sqrt (u + 1) * Real.sqrt ((d : ℝ) + 1)) ≤
      ∫ s in Ici s0, (1 + s ^ 2) ^ (-((d : ℝ) + 1) / 2) := by
    have hsub_s0 : Icc s0 s1 ⊆ Ici s0 := fun x hx => hx.1
    have hsub_0 : Ici s0 ⊆ Ici (0 : ℝ) := fun x hx => le_trans hs0_nonneg hx
    have h1 : (s1 - s0) * Real.exp (-(u + 1)) ≤
        ∫ s in Icc s0 s1, (1 + s ^ 2) ^ (-((d : ℝ) + 1) / 2) := by
      have hconst : (s1 - s0) * Real.exp (-(u + 1)) =
          ∫ _ in Icc s0 s1, Real.exp (-(u + 1)) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
            ENNReal.toReal_ofReal (by linarith)]
      rw [hconst]
      exact setIntegral_mono_on (integrableOn_const (by simp))
        (hint_full.mono_set (Subset.trans hsub_s0 hsub_0)) measurableSet_Icc h_integrand_ge
    have h2 : ∫ s in Icc s0 s1, (1 + s ^ 2) ^ (-((d : ℝ) + 1) / 2) ≤
        ∫ s in Ici s0, (1 + s ^ 2) ^ (-((d : ℝ) + 1) / 2) :=
      setIntegral_mono_set (hint_full.mono_set hsub_0)
        (ae_of_all _ fun s => Real.rpow_nonneg (by positivity) _) (Filter.Eventually.of_forall hsub_s0)
    have h3 : Real.exp (-(u + 1)) / (2 * Real.sqrt (u + 1) * Real.sqrt ((d : ℝ) + 1)) ≤
        (s1 - s0) * Real.exp (-(u + 1)) := by
      have hm := mul_le_mul_of_nonneg_right hlen (Real.exp_pos (-(u + 1))).le
      have hrew : 1 / (2 * Real.sqrt (u + 1) * Real.sqrt ((d : ℝ) + 1)) * Real.exp (-(u + 1)) =
          Real.exp (-(u + 1)) / (2 * Real.sqrt (u + 1) * Real.sqrt ((d : ℝ) + 1)) := by ring
      linarith
    linarith
  -- Denominator is strictly positive and ≤ 3 / √(d + 1)
  have hden_pos : 0 < ∫ s in Ici (0 : ℝ), (1 + s ^ 2) ^ (-((d : ℝ) + 1) / 2) := by
    have hpos_num : 0 < Real.exp (-(u + 1)) / (2 * Real.sqrt (u + 1) * Real.sqrt ((d : ℝ) + 1)) := by
      positivity
    have hmono : ∫ s in Ici s0, (1 + s ^ 2) ^ (-((d : ℝ) + 1) / 2) ≤
        ∫ s in Ici (0 : ℝ), (1 + s ^ 2) ^ (-((d : ℝ) + 1) / 2) :=
      setIntegral_mono_set hint_full (ae_of_all _ fun s => Real.rpow_nonneg (by positivity) _)
        (Filter.Eventually.of_forall fun x hx => le_trans hs0_nonneg hx)
    linarith
  have hden_le := integral_one_add_sq_rpow_le hd
  -- Combine: ratio ≥ exp(-(u + 1)) / (6 * √(u + 1)) ≥ exp(-L/8)
  have hratio_ge : Real.exp (-(u + 1)) / (6 * Real.sqrt (u + 1)) ≤
      (∫ s in Ici s0, (1 + s ^ 2) ^ (-((d : ℝ) + 1) / 2)) /
      (∫ s in Ici (0 : ℝ), (1 + s ^ 2) ^ (-((d : ℝ) + 1) / 2)) := by
    have h1 : (Real.exp (-(u + 1)) / (2 * Real.sqrt (u + 1) * Real.sqrt ((d : ℝ) + 1))) /
        (3 / Real.sqrt ((d : ℝ) + 1)) ≤
        (∫ s in Ici s0, (1 + s ^ 2) ^ (-((d : ℝ) + 1) / 2)) /
        (∫ s in Ici (0 : ℝ), (1 + s ^ 2) ^ (-((d : ℝ) + 1) / 2)) := by
      exact div_le_div₀ (by positivity) hnum_ge hden_pos hden_le
    have hsimp : (Real.exp (-(u + 1)) / (2 * Real.sqrt (u + 1) * Real.sqrt ((d : ℝ) + 1))) /
        (3 / Real.sqrt ((d : ℝ) + 1)) = Real.exp (-(u + 1)) / (6 * Real.sqrt (u + 1)) := by
      have hne : Real.sqrt ((d : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr hd1_pos).ne'
      field_simp [hne]
      ring
    linarith
  -- Show exp(-L/8) ≤ exp(-(u + 1)) / (6 * √(u + 1)), i.e. 6 * √(u + 1) ≤ exp(L/8 - u - 1)
  have hfinal : Real.exp (-L / 8) ≤ Real.exp (-(u + 1)) / (6 * Real.sqrt (u + 1)) := by
    rw [le_div_iff₀ (by positivity)]
    have h6 : 6 * Real.sqrt (u + 1) ≤ Real.exp (L / 8 - u - 1) := by
      -- Since u ≤ L / 16 and L ≥ 320, L/8 - u - 1 ≥ L/16 - 1 ≥ 19.
      -- Also 6 * √(u + 1) ≤ 6 * (1 + u / 2) = 6 + 3u ≤ 6 + 3L/16, while exp(t) ≥ 1 + t + t²/2 + t³/6
      set t : ℝ := L / 8 - u - 1
      have ht_ge : 19 ≤ t := by dsimp only [t]; linarith
      have ht_ge_u : u ≤ t + 1 := by dsimp only [t]; linarith
      have hsqrt_le : Real.sqrt (u + 1) ≤ (u + 1) / 2 + 1 / 2 := by
        have hsq : (Real.sqrt (u + 1)) ^ 2 ≤ ((u + 1) / 2 + 1 / 2) ^ 2 := by
          rw [Real.sq_sqrt (by linarith)]
          nlinarith
        nlinarith [Real.sqrt_nonneg (u + 1)]
      -- Use exp(t) ≥ (1 + t/2)² * ... or simply exp(t) ≥ t² / 2 for t ≥ 0
      have hexp_ge : 1 + t + t ^ 2 / 2 ≤ Real.exp t := by
        have h := Real.sum_le_exp_of_nonneg (show 0 ≤ t by linarith) 3
        simp [Finset.sum_range_succ, Nat.factorial] at h
        linarith
      nlinarith
    calc Real.exp (-L / 8) * (6 * Real.sqrt (u + 1))
        ≤ Real.exp (-L / 8) * Real.exp (L / 8 - u - 1) :=
          mul_le_mul_of_nonneg_left h6 (Real.exp_pos _).le
      _ = Real.exp (-(u + 1)) := by
          rw [← Real.exp_add]; congr 1; ring
  linarith

set_option maxHeartbeats 400000 in
/-- Fubini factorization of the unnormalized multivariate Cauchy integral along coordinate `0`:
`∫⁻ y : Vec (m+1), 1_{B(y) ≥ x₀} (1 + ‖y‖²)^(-(m+2)/2)
 = (∫⁻ y⊥ : Vec m, (1 + ‖y⊥‖²)^(-(m+1)/2)) * (∫⁻ s : ℝ, 1_{s²/(1+s²) ≥ x₀} (1 + s²)^(-(m+2)/2))`. -/
lemma cauchy_lintegral_factor (m : ℕ) (x0 : ℝ) :
    (∫⁻ y : Vec (m + 1),
      (if x0 ≤ cauchyB y then ENNReal.ofReal ((1 + euclidNormSq y) ^ (-(((m + 1 : ℕ) : ℝ) + 1) / 2))
       else 0) ∂volume) =
    (∫⁻ yp : Vec m, ENNReal.ofReal ((1 + euclidNormSq yp) ^ (-((m : ℝ) + 1) / 2)) ∂volume) *
    (∫⁻ s : ℝ, (if x0 ≤ s ^ 2 / (1 + s ^ 2)
      then ENNReal.ofReal ((1 + s ^ 2) ^ (-(((m + 1 : ℕ) : ℝ) + 1) / 2)) else 0) ∂volume) := by
  -- Use MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0 : Vec (m + 1) ≃ᵐ ℝ × Vec m
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
  have hnorm_e : ∀ p : ℝ × Vec m, euclidNormSq (e.symm p) = p.1 ^ 2 + euclidNormSq p.2 := by
    intro ⟨y0, yp⟩
    simp only [euclidNormSq, Fin.sum_univ_succ, e]
    simp [MeasurableEquiv.piFinSuccAbove]
  have hB_e : ∀ p : ℝ × Vec m, cauchyB (e.symm p) = p.1 ^ 2 / (1 + p.1 ^ 2 + euclidNormSq p.2) := by
    intro ⟨y0, yp⟩
    unfold cauchyB
    rw [hnorm_e]
    have h0 : e.symm (y0, yp) ⟨0, Nat.pos_of_ne_zero (NeZero.ne (m + 1))⟩ = y0 := by
      simp [e, MeasurableEquiv.piFinSuccAbove]
    rw [h0]
    ring_nf
  -- Transfer integral via e.symm
  have htransf :
      (∫⁻ y : Vec (m + 1),
        (if x0 ≤ cauchyB y then ENNReal.ofReal ((1 + euclidNormSq y) ^ (-(((m + 1 : ℕ) : ℝ) + 1) / 2))
         else 0) ∂volume) =
      ∫⁻ p : ℝ × Vec m,
        (if x0 ≤ p.1 ^ 2 / (1 + p.1 ^ 2 + euclidNormSq p.2)
         then ENNReal.ofReal ((1 + (p.1 ^ 2 + euclidNormSq p.2)) ^ (-(((m + 1 : ℕ) : ℝ) + 1) / 2))
         else 0) ∂(volume.prod volume) := by
    rw [← hmp.symm.lintegral_comp_emb e.symm.measurableEmbedding]
    congr 1; ext p
    rw [hB_e, hnorm_e]
  rw [htransf, lintegral_prod_symm]
  · -- For each yp : Vec m, scale y0 = r * s where r = √(1 + ‖yp‖²) > 0
    have hinner : ∀ yp : Vec m,
        (∫⁻ y0 : ℝ,
          (if x0 ≤ y0 ^ 2 / (1 + y0 ^ 2 + euclidNormSq yp)
           then ENNReal.ofReal ((1 + (y0 ^ 2 + euclidNormSq yp)) ^ (-(((m + 1 : ℕ) : ℝ) + 1) / 2))
           else 0) ∂volume) =
        ENNReal.ofReal ((1 + euclidNormSq yp) ^ (-((m : ℝ) + 1) / 2)) *
        (∫⁻ s : ℝ, (if x0 ≤ s ^ 2 / (1 + s ^ 2)
          then ENNReal.ofReal ((1 + s ^ 2) ^ (-(((m + 1 : ℕ) : ℝ) + 1) / 2)) else 0) ∂volume) := by
      intro yp
      set r : ℝ := Real.sqrt (1 + euclidNormSq yp)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith [euclidNormSq_nonneg yp])
      have hr2 : r ^ 2 = 1 + euclidNormSq yp := Real.sq_sqrt (by linarith [euclidNormSq_nonneg yp])
      -- Change of variable y0 = r * s
      have hmul_eq :
          (∫⁻ y0 : ℝ,
            (if x0 ≤ y0 ^ 2 / (1 + y0 ^ 2 + euclidNormSq yp)
             then ENNReal.ofReal ((1 + (y0 ^ 2 + euclidNormSq yp)) ^ (-(((m + 1 : ℕ) : ℝ) + 1) / 2))
             else 0) ∂volume) =
          ENNReal.ofReal r *
          (∫⁻ s : ℝ,
            (if x0 ≤ (r * s) ^ 2 / (1 + (r * s) ^ 2 + euclidNormSq yp)
             then ENNReal.ofReal ((1 + ((r * s) ^ 2 + euclidNormSq yp)) ^ (-(((m + 1 : ℕ) : ℝ) + 1) / 2))
             else 0) ∂volume) := by
        refine real_lintegral_eq_mul_comp_mul_left hr_pos _ ?_
        have hB_cont : Continuous (fun y0 : ℝ => y0 ^ 2 / (1 + y0 ^ 2 + euclidNormSq yp)) :=
          (continuous_id.pow 2).div
            ((continuous_const.add (continuous_id.pow 2)).add continuous_const)
            fun y0 => (show (0 : ℝ) < 1 + y0 ^ 2 + euclidNormSq yp by linarith [sq_nonneg y0, euclidNormSq_nonneg yp]).ne'
        have hcond : MeasurableSet {y0 : ℝ | x0 ≤ y0 ^ 2 / (1 + y0 ^ 2 + euclidNormSq yp)} :=
          measurableSet_le measurable_const hB_cont.measurable
        refine Measurable.ite hcond ?_ measurable_const
        exact ENNReal.measurable_ofReal.comp
          ((continuous_const.add ((continuous_id.pow 2).add continuous_const)).rpow_const
            fun y0 => Or.inl (show (0 : ℝ) < 1 + (y0 ^ 2 + euclidNormSq yp) by linarith [sq_nonneg y0, euclidNormSq_nonneg yp]).ne').measurable
      rw [hmul_eq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1; ext s
      have hB_eq : (r * s) ^ 2 / (1 + (r * s) ^ 2 + euclidNormSq yp) = s ^ 2 / (1 + s ^ 2) := by
        have h1 : 1 + (r * s) ^ 2 + euclidNormSq yp = r ^ 2 * (1 + s ^ 2) := by
          rw [mul_pow, hr2]; ring
        rw [h1, mul_pow]
        have hr2_ne : r ^ 2 ≠ 0 := (sq_pos_of_pos hr_pos).ne'
        field_simp [hr2_ne, (show (1 + s ^ 2 : ℝ) ≠ 0 by positivity)]
      rw [hB_eq]
      split_ifs
      · rw [← ENNReal.ofReal_mul hr_pos.le,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg (by linarith [euclidNormSq_nonneg yp]) _)]
        congr 1
        have h1 : 1 + ((r * s) ^ 2 + euclidNormSq yp) = r ^ 2 * (1 + s ^ 2) := by
          rw [mul_pow, hr2]; ring
        rw [h1, Real.mul_rpow (sq_nonneg r) (by positivity)]
        have hrpow : r * (r ^ 2) ^ (-(((m + 1 : ℕ) : ℝ) + 1) / 2) =
            (1 + euclidNormSq yp) ^ (-((m : ℝ) + 1) / 2) := by
          rw [hr2]
          have h1p : 0 < 1 + euclidNormSq yp := by linarith [euclidNormSq_nonneg yp]
          rw [show r = (1 + euclidNormSq yp) ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow _,
              ← Real.rpow_add h1p]
          congr 1; push_cast; ring
        calc r * ((r ^ 2) ^ (-(((m + 1 : ℕ) : ℝ) + 1) / 2) *
                (1 + s ^ 2) ^ (-(((m + 1 : ℕ) : ℝ) + 1) / 2))
            = (r * (r ^ 2) ^ (-(((m + 1 : ℕ) : ℝ) + 1) / 2)) *
                (1 + s ^ 2) ^ (-(((m + 1 : ℕ) : ℝ) + 1) / 2) := by ring
          _ = (1 + euclidNormSq yp) ^ (-((m : ℝ) + 1) / 2) *
                (1 + s ^ 2) ^ (-(((m + 1 : ℕ) : ℝ) + 1) / 2) := by rw [hrpow]
      · simp
    simp_rw [hinner]
    refine lintegral_mul_const _ ?_
    refine ENNReal.measurable_ofReal.comp ?_
    refine Measurable.pow_const ?_ _
    refine measurable_const.add ?_
    exact Finset.measurable_sum (s := Finset.univ) (f := fun i (x : Vec m) => (x i) ^ 2)
      fun i _ => (measurable_pi_apply i).pow_const 2
  · refine Measurable.aemeasurable ?_
    have hnorm_m : Measurable (fun p : ℝ × Vec m => euclidNormSq p.2) :=
      (Finset.measurable_sum (s := Finset.univ) (f := fun i (x : Vec m) => (x i) ^ 2)
        fun i _ => (measurable_pi_apply i).pow_const 2).comp measurable_snd
    have hcond : MeasurableSet {p : ℝ × Vec m | x0 ≤ p.1 ^ 2 / (1 + p.1 ^ 2 + euclidNormSq p.2)} := by
      refine measurableSet_le measurable_const ?_
      exact (measurable_fst.pow_const 2).div
        ((measurable_const.add (measurable_fst.pow_const 2)).add hnorm_m)
    refine Measurable.ite hcond ?_ measurable_const
    refine ENNReal.measurable_ofReal.comp ?_
    exact (measurable_const.add ((measurable_fst.pow_const 2).add hnorm_m)).pow_const _

/-- Integrability of `(1 + s²)^(-(k+1)/2)` on `ℝ` for every `k ≥ 1`. -/
lemma integrable_one_add_sq_rpow_real {k : ℕ} (hk : 1 ≤ k) :
    Integrable (fun s : ℝ => (1 + s ^ 2) ^ (-((k : ℝ) + 1) / 2)) volume := by
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hle : ∀ s : ℝ, (1 + s ^ 2) ^ (-((k : ℝ) + 1) / 2) ≤ (1 + s ^ 2)⁻¹ := by
    intro s
    have h1 : (1 : ℝ) ≤ 1 + s ^ 2 := by linarith [sq_nonneg s]
    rw [neg_div, Real.rpow_neg (by positivity), ← Real.rpow_one (1 + s ^ 2)]
    refine inv_anti₀ (by positivity) ?_
    rw [Real.rpow_one]
    have h1' : (1 : ℝ) ≤ ((k : ℝ) + 1) / 2 := by linarith
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h1 h1'
  have hint_inv : Integrable (fun s : ℝ => (1 + s ^ 2)⁻¹) volume := by
    simpa [one_div] using integrable_inv_one_add_sq
  refine hint_inv.mono' ?_ (ae_of_all _ fun s => ?_)
  · exact ((continuous_const.add (continuous_id.pow 2)).rpow_const
      fun s => Or.inl (show (0 : ℝ) < 1 + s ^ 2 by positivity).ne').aestronglyMeasurable
  · rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    exact hle s

/-- Finiteness and positivity of the unnormalized `d`-dimensional Cauchy integral for all `d`. -/
lemma cauchy_lintegral_pos_lt_top (d : ℕ) :
    0 < (∫⁻ y : Vec d, ENNReal.ofReal ((1 + euclidNormSq y) ^ (-((d : ℝ) + 1) / 2)) ∂volume) ∧
    (∫⁻ y : Vec d, ENNReal.ofReal ((1 + euclidNormSq y) ^ (-((d : ℝ) + 1) / 2)) ∂volume) < ⊤ := by
  induction d with
  | zero =>
    have h1 : (∫⁻ y : Vec 0, ENNReal.ofReal ((1 + euclidNormSq y) ^ (-(((0 : ℕ) : ℝ) + 1) / 2)) ∂volume) = 1 := by
      simp [euclidNormSq, volume_pi, Measure.pi_univ]
    rw [h1]; exact ⟨zero_lt_one, ENNReal.one_lt_top⟩
  | succ m ih =>
    have hcond_all : ∀ y : Vec (m + 1), (0 : ℝ) ≤ cauchyB y := fun y => by
      unfold cauchyB; exact div_nonneg (sq_nonneg _) (by linarith [euclidNormSq_nonneg y])
    have hcond_s : ∀ s : ℝ, (0 : ℝ) ≤ s ^ 2 / (1 + s ^ 2) := fun s => by positivity
    have hfac' : (∫⁻ y : Vec (m + 1), ENNReal.ofReal ((1 + euclidNormSq y) ^ (-(((m + 1 : ℕ) : ℝ) + 1) / 2)) ∂volume) =
        (∫⁻ yp : Vec m, ENNReal.ofReal ((1 + euclidNormSq yp) ^ (-((m : ℝ) + 1) / 2)) ∂volume) *
        (∫⁻ s : ℝ, ENNReal.ofReal ((1 + s ^ 2) ^ (-(((m + 1 : ℕ) : ℝ) + 1) / 2)) ∂volume) := by
      simpa [hcond_all, hcond_s] using cauchy_lintegral_factor m 0
    rw [hfac']
    have h1d_lt : (∫⁻ s : ℝ, ENNReal.ofReal ((1 + s ^ 2) ^ (-(((m + 1 : ℕ) : ℝ) + 1) / 2)) ∂volume) < ⊤ := by
      have hint := integrable_one_add_sq_rpow_real (show 1 ≤ m + 1 by omega)
      have hhas := hint.2
      refine lt_of_le_of_lt (lintegral_mono fun s => ?_) hhas
      rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    have h1d_pos : 0 < (∫⁻ s : ℝ, ENNReal.ofReal ((1 + s ^ 2) ^ (-(((m + 1 : ℕ) : ℝ) + 1) / 2)) ∂volume) := by
      have hsub : ∫⁻ s in Icc (0 : ℝ) 1,
          ENNReal.ofReal ((2 : ℝ) ^ (-(((m + 1 : ℕ) : ℝ) + 1) / 2)) ≤
          ∫⁻ s : ℝ, ENNReal.ofReal ((1 + s ^ 2) ^ (-(((m + 1 : ℕ) : ℝ) + 1) / 2)) ∂volume := by
        calc ∫⁻ s in Icc (0 : ℝ) 1, ENNReal.ofReal ((2 : ℝ) ^ (-(((m + 1 : ℕ) : ℝ) + 1) / 2))
            ≤ ∫⁻ s in Icc (0 : ℝ) 1,
                ENNReal.ofReal ((1 + s ^ 2) ^ (-(((m + 1 : ℕ) : ℝ) + 1) / 2)) := by
              refine setLIntegral_mono' measurableSet_Icc fun s hs => ENNReal.ofReal_le_ofReal ?_
              rw [neg_div, Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
              exact inv_anti₀ (by positivity)
                (Real.rpow_le_rpow (by positivity) (by nlinarith [hs.1, hs.2]) (by positivity))
          _ ≤ ∫⁻ s : ℝ, ENNReal.ofReal ((1 + s ^ 2) ^ (-(((m + 1 : ℕ) : ℝ) + 1) / 2)) ∂volume :=
              setLIntegral_le_lintegral _ _
      rw [setLIntegral_const, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one] at hsub
      exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos two_pos _)) hsub
    exact ⟨ENNReal.mul_pos ih.1.ne' h1d_pos.ne', ENNReal.mul_lt_top ih.2 h1d_lt⟩

set_option maxHeartbeats 600000 in
/-- **Proposition 2, Part 2 (Multivariate Cauchy fixed-center sensitivity, eq. (15))**:
For `d ≥ 41`, `L ≥ 320`, `exp(-L/16) ≤ ε ≤ 1`, and `η > 0`, if `𝒯₁(0, diag(1+η, 1, ..., 1))`
and `𝒯₁(0, I_d)` are two-sided `(3ε, exp(-L/3))`-indistinguishable, then
`η ≤ 320 * ε / min(d, L)`. -/
theorem cauchy_mv_sensitivity {d : ℕ} [NeZero d] {L ε η : ℝ}
    (hd : 41 ≤ d) (hL : 320 ≤ L) (hε_lo : Real.exp (-L / 16) ≤ ε) (hε_hi : ε ≤ 1)
    (hη_pos : 0 < η)
    (hind : TwoSidedIndist (3 * ε) (Real.exp (-L / 3))
      (cauchyDiagMeasure d η) (cauchyDiagMeasure d 0)) :
    η ≤ 320 * ε / min (d : ℝ) L := by
  have hd_real : (41 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hε_pos : 0 < ε := lt_of_lt_of_le (Real.exp_pos _) hε_lo
  set u : ℝ := min (((d : ℝ) - 1) / 2) (L / 16)
  have hu_ge : 20 ≤ u := le_min (by linarith) (by linarith)
  have hu_ge_min : (1 / 16) * min (d : ℝ) L ≤ u := by
    refine le_min ?_ ?_
    · have h1 : min (d : ℝ) L ≤ (d : ℝ) := min_le_left _ _
      linarith
    · have h2 : min (d : ℝ) L ≤ L := min_le_right _ _
      linarith
  set x0 : ℝ := u / ((d : ℝ) + 1)
  have hx0_pos : 0 < x0 := by positivity
  have hx0_lt_one : x0 < 1 := by
    dsimp only [x0]
    rw [div_lt_one (by positivity)]
    have : u ≤ ((d : ℝ) - 1) / 2 := min_le_left _ _
    linarith
  have hnorm_meas : Measurable (euclidNormSq (d := d)) := by
    unfold euclidNormSq
    exact Finset.measurable_sum (s := Finset.univ) (f := fun i (x : Vec d) => (x i) ^ 2)
      fun i _ => (measurable_pi_apply i).pow_const 2
  set E_u : Set (Vec d) := {y : Vec d | x0 ≤ cauchyB y}
  have hEu_meas : MeasurableSet E_u := by
    refine measurableSet_le measurable_const ?_
    unfold cauchyB
    exact ((measurable_pi_apply _).pow_const 2).div (measurable_const.add hnorm_meas)
  -- Normalization constant Z_d is strictly positive and finite
  have hZ_lint := cauchy_lintegral_pos_lt_top d
  have hZ_eq : cauchyNormConst d =
      (∫⁻ y : Vec d, ENNReal.ofReal ((1 + euclidNormSq y) ^ (-((d : ℝ) + 1) / 2)) ∂volume).toReal := by
    unfold cauchyNormConst
    simp_rw [cauchyUnnormPdf_zero_eq]
    rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun y => Real.rpow_nonneg (by linarith [euclidNormSq_nonneg y]) _)]
    exact ((measurable_const.add hnorm_meas).pow_const _).aestronglyMeasurable
  have hZ_pos : 0 < cauchyNormConst d := by
    rw [hZ_eq]
    exact ENNReal.toReal_pos hZ_lint.1.ne' hZ_lint.2.ne
  -- Compute p0 = (cauchyDiagMeasure d 0).real E_u ≥ exp(-L/8)
  have hp0_ge : Real.exp (-L / 8) ≤ (cauchyDiagMeasure d 0).real E_u := by
    -- Express (cauchyDiagMeasure d 0).real E_u via lintegral ratio
    have hmeas_E : (cauchyDiagMeasure d 0) E_u =
        (∫⁻ y in E_u, ENNReal.ofReal ((1 + euclidNormSq y) ^ (-((d : ℝ) + 1) / 2)) ∂volume) /
        ENNReal.ofReal (cauchyNormConst d) := by
      unfold cauchyDiagMeasure
      rw [withDensity_apply _ hEu_meas]
      have hrew : ∀ y : Vec d,
          ENNReal.ofReal (cauchyUnnormPdf 0 y / cauchyNormConst d) =
          ENNReal.ofReal ((1 + euclidNormSq y) ^ (-((d : ℝ) + 1) / 2)) *
            (ENNReal.ofReal (cauchyNormConst d))⁻¹ := by
        intro y
        rw [cauchyUnnormPdf_zero_eq, div_eq_mul_inv,
            ENNReal.ofReal_mul (Real.rpow_nonneg (by linarith [euclidNormSq_nonneg y]) _),
            ENNReal.ofReal_inv_of_pos hZ_pos]
      simp_rw [hrew]
      rw [lintegral_mul_const'' (μ := volume.restrict E_u) (ENNReal.ofReal (cauchyNormConst d))⁻¹
            (f := fun y => ENNReal.ofReal ((1 + euclidNormSq y) ^ (-((d : ℝ) + 1) / 2)))
            (ENNReal.measurable_ofReal.comp ((measurable_const.add hnorm_meas).pow_const _)).aemeasurable,
          ENNReal.div_eq_inv_mul, mul_comm]
    -- Use cauchy_lintegral_factor with d = (d - 1) + 1
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = m + 1 := ⟨d - 1, by omega⟩
    have hfac_num := cauchy_lintegral_factor m x0
    have hcond_all : ∀ y : Vec (m + 1), (0 : ℝ) ≤ cauchyB y := fun y => by
      unfold cauchyB; exact div_nonneg (sq_nonneg _) (by linarith [euclidNormSq_nonneg y])
    have hcond_s : ∀ s : ℝ, (0 : ℝ) ≤ s ^ 2 / (1 + s ^ 2) := fun s => by positivity
    have hfac_den : (∫⁻ y : Vec (m + 1), ENNReal.ofReal ((1 + euclidNormSq y) ^ (-(((m + 1 : ℕ) : ℝ) + 1) / 2)) ∂volume) =
        (∫⁻ yp : Vec m, ENNReal.ofReal ((1 + euclidNormSq yp) ^ (-((m : ℝ) + 1) / 2)) ∂volume) *
        (∫⁻ s : ℝ, ENNReal.ofReal ((1 + s ^ 2) ^ (-(((m + 1 : ℕ) : ℝ) + 1) / 2)) ∂volume) := by
      simpa [hcond_all, hcond_s] using cauchy_lintegral_factor m 0
    have hnum_eq : (∫⁻ y in E_u, ENNReal.ofReal ((1 + euclidNormSq y) ^ (-(((m + 1 : ℕ) : ℝ) + 1) / 2)) ∂volume) =
        ∫⁻ y : Vec (m + 1),
          (if x0 ≤ cauchyB y then ENNReal.ofReal ((1 + euclidNormSq y) ^ (-(((m + 1 : ℕ) : ℝ) + 1) / 2))
           else 0) ∂volume := by
      rw [← lintegral_indicator hEu_meas]
      refine lintegral_congr fun y => ?_
      simp [E_u, Set.indicator]
    have hZ_enn : ENNReal.ofReal (cauchyNormConst (m + 1)) =
        ∫⁻ y : Vec (m + 1), ENNReal.ofReal ((1 + euclidNormSq y) ^ (-(((m + 1 : ℕ) : ℝ) + 1) / 2)) ∂volume := by
      rw [hZ_eq, ENNReal.ofReal_toReal hZ_lint.2.ne]
    rw [Measure.real_def, hmeas_E, hnum_eq, hZ_enn, hfac_num, hfac_den]
    have hZm := cauchy_lintegral_pos_lt_top m
    rw [ENNReal.mul_div_mul_left _ _ hZm.1.ne' hZm.2.ne]
    -- Convert 1D ENNReal ratio to ℝ ratio over Ici 0 (using evenness of s ↦ 1 + s²)
    set s0 : ℝ := Real.sqrt (u / (((m + 1 : ℕ) : ℝ) + 1 - u))
    have hs0_nonneg : 0 ≤ s0 := Real.sqrt_nonneg _
    have hiff : ∀ s : ℝ, x0 ≤ s ^ 2 / (1 + s ^ 2) ↔ s0 ≤ |s| := by
      intro s
      have h1s : 0 < 1 + s ^ 2 := by positivity
      have hd_sub : 0 < ((m + 1 : ℕ) : ℝ) + 1 - u := by
        have : u ≤ (((m + 1 : ℕ) : ℝ) - 1) / 2 := min_le_left _ _
        linarith
      rw [le_div_iff₀ h1s]
      constructor
      · intro h
        have hsq : u / (((m + 1 : ℕ) : ℝ) + 1 - u) ≤ s ^ 2 := by
          rw [div_le_iff₀ hd_sub]
          dsimp only [x0] at h
          have hd1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) + 1 := by positivity
          have hm := mul_le_mul_of_nonneg_right h hd1_pos.le
          have hsimp : u / (((m + 1 : ℕ) : ℝ) + 1) * (1 + s ^ 2) * (((m + 1 : ℕ) : ℝ) + 1) =
              u * (1 + s ^ 2) := by field_simp [hd1_pos.ne']
          linarith
        have hsq2 : s0 ^ 2 ≤ |s| ^ 2 := by
          rw [sq_abs, Real.sq_sqrt (by positivity)]; exact hsq
        nlinarith [abs_nonneg s, hs0_nonneg]
      · intro h
        have hsq : u / (((m + 1 : ℕ) : ℝ) + 1 - u) ≤ s ^ 2 := by
          have h1 : s0 ^ 2 ≤ |s| ^ 2 := sq_le_sq' (by linarith) h
          rwa [sq_abs, Real.sq_sqrt (by positivity)] at h1
        rw [div_le_iff₀ hd_sub] at hsq
        dsimp only [x0]
        rw [div_mul_eq_mul_div, div_le_iff₀ (show (0 : ℝ) < ((m + 1 : ℕ) : ℝ) + 1 by positivity)]
        linarith
    have hint1d := integrable_one_add_sq_rpow_real (show 1 ≤ m + 1 by omega)
    -- Symmetry of ∫⁻ over ℝ = 2 * ∫⁻ over Ici 0
    have heven_split : ∀ t : ℝ, 0 ≤ t →
        (∫⁻ s : ℝ, (if t ≤ |s| then ENNReal.ofReal ((1 + s ^ 2) ^ (-(((m + 1 : ℕ) : ℝ) + 1) / 2))
         else 0) ∂volume) =
        2 * ∫⁻ s in Ici t, ENNReal.ofReal ((1 + s ^ 2) ^ (-(((m + 1 : ℕ) : ℝ) + 1) / 2)) ∂volume := by
      intro t ht
      have hdecomp : (∫⁻ s : ℝ, (if t ≤ |s| then ENNReal.ofReal ((1 + s ^ 2) ^ (-(((m + 1 : ℕ) : ℝ) + 1) / 2))
           else 0) ∂volume) =
          (∫⁻ s in Ici (0 : ℝ), (if t ≤ |s| then ENNReal.ofReal ((1 + s ^ 2) ^ (-(((m + 1 : ℕ) : ℝ) + 1) / 2))
           else 0) ∂volume) +
          (∫⁻ s in Iio (0 : ℝ), (if t ≤ |s| then ENNReal.ofReal ((1 + s ^ 2) ^ (-(((m + 1 : ℕ) : ℝ) + 1) / 2))
           else 0) ∂volume) := by
        rw [← lintegral_union measurableSet_Iio (Set.disjoint_left.mpr fun x hx1 hx2 =>
              not_lt.mpr (mem_Ici.mp hx1) (mem_Iio.mp hx2))]
        have hun : Ici (0 : ℝ) ∪ Iio 0 = univ := by ext x; simp [le_or_gt]
        rw [hun, Measure.restrict_univ]
      rw [hdecomp]
      have hpos_part : (∫⁻ s in Ici (0 : ℝ),
            (if t ≤ |s| then ENNReal.ofReal ((1 + s ^ 2) ^ (-(((m + 1 : ℕ) : ℝ) + 1) / 2))
             else 0) ∂volume) =
          ∫⁻ s in Ici t, ENNReal.ofReal ((1 + s ^ 2) ^ (-(((m + 1 : ℕ) : ℝ) + 1) / 2)) ∂volume := by
        rw [← lintegral_indicator measurableSet_Ici, ← lintegral_indicator measurableSet_Ici]
        congr 1; ext s
        by_cases h0 : 0 ≤ s
        · simp only [Set.indicator, mem_Ici, h0, ite_true, abs_of_nonneg h0]
        · have hnot : ¬ t ≤ s := by linarith
          simp [Set.indicator, h0, hnot]
      have hneg_part : (∫⁻ s in Iio (0 : ℝ),
            (if t ≤ |s| then ENNReal.ofReal ((1 + s ^ 2) ^ (-(((m + 1 : ℕ) : ℝ) + 1) / 2))
             else 0) ∂volume) =
          ∫⁻ s in Ici t, ENNReal.ofReal ((1 + s ^ 2) ^ (-(((m + 1 : ℕ) : ℝ) + 1) / 2)) ∂volume := by
        -- Substitute s ↦ -s
        have hneg := MeasureTheory.lintegral_neg_eq_self (μ := (volume : Measure ℝ))
          (fun s : ℝ => Set.indicator (Iio (0 : ℝ))
            (fun x => if t ≤ |x| then ENNReal.ofReal ((1 + x ^ 2) ^ (-(((m + 1 : ℕ) : ℝ) + 1) / 2)) else 0) s)
        rw [← lintegral_indicator measurableSet_Iio, ← hneg]
        have hIoi : (∫⁻ s : ℝ, Set.indicator (Iio (0 : ℝ))
              (fun x => if t ≤ |x| then ENNReal.ofReal ((1 + x ^ 2) ^ (-(((m + 1 : ℕ) : ℝ) + 1) / 2)) else 0) (-s) ∂volume) =
            ∫⁻ s in Ioi (0 : ℝ), (if t ≤ s then ENNReal.ofReal ((1 + s ^ 2) ^ (-(((m + 1 : ℕ) : ℝ) + 1) / 2)) else 0) ∂volume := by
          rw [← lintegral_indicator measurableSet_Ioi]
          congr 1; ext s
          by_cases h0 : 0 < s
          · have hneg0 : -s < 0 := by linarith
            simp [Set.indicator, h0, hneg0, abs_of_pos h0]
          · have hnot : ¬ (-s < 0) := by linarith
            simp [Set.indicator, h0, hnot]
        rw [hIoi]
        have hIci_Ioi : (Measure.restrict (volume : Measure ℝ) (Ioi (0 : ℝ))) =
            Measure.restrict (volume : Measure ℝ) (Ici (0 : ℝ)) :=
          Measure.restrict_congr_set Ioi_ae_eq_Ici
        rw [hIci_Ioi]
        rw [← lintegral_indicator measurableSet_Ici, ← lintegral_indicator measurableSet_Ici]
        congr 1; ext s
        by_cases h0 : 0 ≤ s
        · by_cases hts : t ≤ s <;> simp [Set.indicator, h0, hts]
        · have hnot : ¬ t ≤ s := by linarith
          simp [Set.indicator, h0, hnot]
      rw [hpos_part, hneg_part, two_mul]
    have hnum_rw : (∫⁻ s : ℝ, (if x0 ≤ s ^ 2 / (1 + s ^ 2)
        then ENNReal.ofReal ((1 + s ^ 2) ^ (-(((m + 1 : ℕ) : ℝ) + 1) / 2)) else 0) ∂volume) =
        2 * ∫⁻ s in Ici s0, ENNReal.ofReal ((1 + s ^ 2) ^ (-(((m + 1 : ℕ) : ℝ) + 1) / 2)) ∂volume := by
      simp_rw [hiff]
      exact heven_split s0 hs0_nonneg
    have hden_rw : (∫⁻ s : ℝ, ENNReal.ofReal ((1 + s ^ 2) ^ (-(((m + 1 : ℕ) : ℝ) + 1) / 2)) ∂volume) =
        2 * ∫⁻ s in Ici (0 : ℝ), ENNReal.ofReal ((1 + s ^ 2) ^ (-(((m + 1 : ℕ) : ℝ) + 1) / 2)) ∂volume := by
      have h0 : ∀ s : ℝ, (0 : ℝ) ≤ |s| := fun s => abs_nonneg s
      have hev := heven_split 0 le_rfl
      simp_rw [if_pos (h0 _)] at hev
      exact hev
    rw [hnum_rw, hden_rw, ENNReal.mul_div_mul_left _ _ two_ne_zero ENNReal.ofNat_ne_top]
    -- Convert ENNReal.toReal of division to division of ℝ integrals
    have hfin_den : (∫⁻ s in Ici (0 : ℝ), ENNReal.ofReal ((1 + s ^ 2) ^ (-(((m + 1 : ℕ) : ℝ) + 1) / 2)) ∂volume) ≠ ⊤ := by
      refine ne_top_of_le_ne_top hint1d.2.ne (setLIntegral_le_lintegral _ _ |>.trans (lintegral_mono fun s => ?_))
      rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    have hfin_num : (∫⁻ s in Ici s0, ENNReal.ofReal ((1 + s ^ 2) ^ (-(((m + 1 : ℕ) : ℝ) + 1) / 2)) ∂volume) ≠ ⊤ := by
      refine ne_top_of_le_ne_top hfin_den (lintegral_mono_set fun s hs => le_trans hs0_nonneg hs)
    rw [ENNReal.toReal_div]
    have hreal_num : (∫⁻ s in Ici s0, ENNReal.ofReal ((1 + s ^ 2) ^ (-(((m + 1 : ℕ) : ℝ) + 1) / 2)) ∂volume).toReal =
        ∫ s in Ici s0, (1 + s ^ 2) ^ (-(((m + 1 : ℕ) : ℝ) + 1) / 2) := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun s => Real.rpow_nonneg (by positivity) _)]
      exact ((continuous_const.add (continuous_id.pow 2)).rpow_const fun s =>
        Or.inl (show (0 : ℝ) < 1 + s ^ 2 by positivity).ne').aestronglyMeasurable
    have hreal_den : (∫⁻ s in Ici (0 : ℝ), ENNReal.ofReal ((1 + s ^ 2) ^ (-(((m + 1 : ℕ) : ℝ) + 1) / 2)) ∂volume).toReal =
        ∫ s in Ici (0 : ℝ), (1 + s ^ 2) ^ (-(((m + 1 : ℕ) : ℝ) + 1) / 2) := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun s => Real.rpow_nonneg (by positivity) _)]
      exact ((continuous_const.add (continuous_id.pow 2)).rpow_const fun s =>
        Or.inl (show (0 : ℝ) < 1 + s ^ 2 by positivity).ne').aestronglyMeasurable
    rw [hreal_num, hreal_den]
    exact cauchy_1d_proj_tail_lower hd hL
  -- Helper: for any η' > 0, (cauchyDiagMeasure d η').real E_u ≥ exp(η'/(2(1+η')) * u - η'/2) * p0
  have hlower_eta : ∀ η' : ℝ, 0 < η' →
      Real.exp ((η' / (2 * (1 + η'))) * u - η' / 2) * (cauchyDiagMeasure d 0).real E_u ≤
      (cauchyDiagMeasure d η').real E_u := by
    intro η' hη'
    set c : ℝ := Real.exp ((η' / (2 * (1 + η'))) * u - η' / 2)
    have hc_pos : 0 < c := Real.exp_pos _
    have hpt : ∀ y ∈ E_u, c * cauchyUnnormPdf 0 y ≤ cauchyUnnormPdf η' y := by
      intro y hy
      have hlog := cauchy_log_density_ratio_ge hη' y
      have hBy : u ≤ ((d : ℝ) + 1) * cauchyB y := by
        have hy' : u / ((d : ℝ) + 1) ≤ cauchyB y := hy
        rwa [div_le_iff₀ (show (0 : ℝ) < (d : ℝ) + 1 by positivity), mul_comm] at hy'
      have hmono : (η' / (2 * (1 + η'))) * u - η' / 2 ≤
          (η' / (2 * (1 + η'))) * ((d : ℝ) + 1) * cauchyB y - η' / 2 := by
        have hpos_coeff : 0 < η' / (2 * (1 + η')) := by positivity
        nlinarith
      have hexp : c ≤ cauchyUnnormPdf η' y / cauchyUnnormPdf 0 y := by
        have hdiv_pos : 0 < cauchyUnnormPdf η' y / cauchyUnnormPdf 0 y :=
          div_pos (cauchyUnnormPdf_pos hη'.le y) (cauchyUnnormPdf_pos le_rfl y)
        calc c = Real.exp ((η' / (2 * (1 + η'))) * u - η' / 2) := rfl
          _ ≤ Real.exp (Real.log (cauchyUnnormPdf η' y / cauchyUnnormPdf 0 y)) :=
              Real.exp_le_exp.mpr (le_trans hmono hlog)
          _ = cauchyUnnormPdf η' y / cauchyUnnormPdf 0 y := Real.exp_log hdiv_pos
      exact (le_div_iff₀ (cauchyUnnormPdf_pos le_rfl y)).mp hexp
    have henn : ENNReal.ofReal c * (cauchyDiagMeasure d 0) E_u ≤ (cauchyDiagMeasure d η') E_u := by
      unfold cauchyDiagMeasure
      rw [withDensity_apply _ hEu_meas, withDensity_apply _ hEu_meas,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' hEu_meas fun y hy => ?_
      rw [← ENNReal.ofReal_mul hc_pos.le]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right (hpt y hy) hZ_pos.le
    -- Both measures on E_u are finite (since they are bounded by their total mass = 1, or directly ≤ Z_d)
    have hfin_eta : (cauchyDiagMeasure d η') E_u ≠ ⊤ := by
      -- Change of variable y0 = √(1+η') * z0 shows total integral of cauchyUnnormPdf η' equals Z_d
      -- Even simpler: cauchyUnnormPdf η' y ≤ (1+η')^(-1/2) * (1 + ‖y‖²/(1+η'))^(-(d+1)/2) ≤ (1+η')^(d/2) * cauchyUnnormPdf 0 y
      have hbound : ∀ y : Vec d, cauchyUnnormPdf η' y ≤ (1 + η') ^ (((d : ℝ) + 1) / 2) * cauchyUnnormPdf 0 y := by
        intro y
        rw [cauchyUnnormPdf_zero_eq]
        unfold cauchyUnnormPdf
        have h1η' : 0 < 1 + η' := by linarith
        set y0 := y ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
        set rest := ∑ i ∈ Finset.univ.erase ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩, (y i) ^ 2
        have hnorm : euclidNormSq y = y0 ^ 2 + rest := by
          unfold euclidNormSq
          exact (Finset.add_sum_erase Finset.univ (fun i => (y i) ^ 2) (Finset.mem_univ _)).symm
        have hrest : 0 ≤ rest := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hbase : (1 + euclidNormSq y) / (1 + η') ≤ 1 + y0 ^ 2 / (1 + η') + rest := by
          rw [hnorm, div_le_iff₀ h1η']
          have hmul : (1 + y0 ^ 2 / (1 + η') + rest) * (1 + η') = (1 + η') + y0 ^ 2 + rest * (1 + η') := by
            field_simp [h1η'.ne']
          rw [hmul]; nlinarith
        have hrpow : (1 + y0 ^ 2 / (1 + η') + rest) ^ (-((d : ℝ) + 1) / 2) ≤
            ((1 + euclidNormSq y) / (1 + η')) ^ (-((d : ℝ) + 1) / 2) := by
          rw [neg_div, Real.rpow_neg (by positivity), Real.rpow_neg (by linarith [euclidNormSq_nonneg y] |> fun h => div_nonneg h h1η'.le)]
          exact inv_anti₀ (Real.rpow_pos_of_pos (div_pos (by linarith [euclidNormSq_nonneg y]) h1η') _)
            (Real.rpow_le_rpow (div_nonneg (by linarith [euclidNormSq_nonneg y]) h1η'.le) hbase (by positivity))
        rw [Real.div_rpow (by linarith [euclidNormSq_nonneg y]) h1η'.le] at hrpow
        have hpow_neg : ((1 + η') ^ (-((d : ℝ) + 1) / 2))⁻¹ = (1 + η') ^ (((d : ℝ) + 1) / 2) := by
          rw [neg_div, Real.rpow_neg h1η'.le, inv_inv]
        have hfac_le : (1 + η') ^ (-(1 / 2 : ℝ)) ≤ 1 := by
          rw [Real.rpow_neg h1η'.le]
          exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith) (by norm_num))
        calc (1 + η') ^ (-(1 / 2 : ℝ)) * (1 + y0 ^ 2 / (1 + η') + rest) ^ (-((d : ℝ) + 1) / 2)
            ≤ 1 * ((1 + euclidNormSq y) ^ (-((d : ℝ) + 1) / 2) * (1 + η') ^ (((d : ℝ) + 1) / 2)) := by
              refine mul_le_mul hfac_le ?_ (Real.rpow_nonneg (by positivity) _) zero_le_one
              calc (1 + y0 ^ 2 / (1 + η') + rest) ^ (-((d : ℝ) + 1) / 2)
                  ≤ (1 + euclidNormSq y) ^ (-((d : ℝ) + 1) / 2) / (1 + η') ^ (-((d : ℝ) + 1) / 2) := hrpow
                _ = (1 + euclidNormSq y) ^ (-((d : ℝ) + 1) / 2) * ((1 + η') ^ (-((d : ℝ) + 1) / 2))⁻¹ :=
                    div_eq_mul_inv _ _
                _ = (1 + euclidNormSq y) ^ (-((d : ℝ) + 1) / 2) * (1 + η') ^ (((d : ℝ) + 1) / 2) := by
                    rw [hpow_neg]
          _ = (1 + η') ^ (((d : ℝ) + 1) / 2) * (1 + euclidNormSq y) ^ (-((d : ℝ) + 1) / 2) := by ring
      unfold cauchyDiagMeasure
      rw [withDensity_apply _ hEu_meas]
      refine ne_top_of_le_ne_top
        (ENNReal.mul_ne_top (a := ENNReal.ofReal ((1 + η') ^ (((d : ℝ) + 1) / 2) / cauchyNormConst d))
          ENNReal.ofReal_ne_top hZ_lint.2.ne) ?_
      calc ∫⁻ y in E_u, ENNReal.ofReal (cauchyUnnormPdf η' y / cauchyNormConst d) ∂volume
          ≤ ∫⁻ y : Vec d, ENNReal.ofReal (cauchyUnnormPdf η' y / cauchyNormConst d) ∂volume :=
            setLIntegral_le_lintegral _ _
        _ ≤ ∫⁻ y : Vec d, ENNReal.ofReal (((1 + η') ^ (((d : ℝ) + 1) / 2) / cauchyNormConst d) *
              cauchyUnnormPdf 0 y) ∂volume := by
            refine lintegral_mono fun y => ENNReal.ofReal_le_ofReal ?_
            rw [div_mul_eq_mul_div]
            exact div_le_div_of_nonneg_right (hbound y) hZ_pos.le
        _ = ENNReal.ofReal ((1 + η') ^ (((d : ℝ) + 1) / 2) / cauchyNormConst d) *
              ∫⁻ y : Vec d, ENNReal.ofReal ((1 + euclidNormSq y) ^ (-((d : ℝ) + 1) / 2)) ∂volume := by
            simp_rw [ENNReal.ofReal_mul (show 0 ≤ (1 + η') ^ (((d : ℝ) + 1) / 2) / cauchyNormConst d by positivity),
                     cauchyUnnormPdf_zero_eq]
            exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    have htoReal := ENNReal.toReal_mono hfin_eta henn
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_pos.le] at htoReal
    exact htoReal
  -- Monotonicity in η: if 1 ≤ η, then (cauchyDiagMeasure d 1).real E_u ≤ (cauchyDiagMeasure d η).real E_u
  have hmono_eta : ∀ η₁ η₂ : ℝ, 0 < η₁ → η₁ ≤ η₂ →
      (cauchyDiagMeasure d η₁).real E_u ≤ (cauchyDiagMeasure d η₂).real E_u := by
    intro η₁ η₂ h1 h12
    -- Substitute y0 = √(1 + η_i) * z0 via piFinSuccAbove 0
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = m + 1 := ⟨d - 1, by omega⟩
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
    have hmp : MeasurePreserving e volume (volume.prod volume) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
    have hrep : ∀ η' : ℝ, 0 < η' →
        (cauchyDiagMeasure (m + 1) η') E_u =
        (∫⁻ p : ℝ × Vec m,
          (if x0 ≤ (1 + η') * p.1 ^ 2 / (1 + (1 + η') * p.1 ^ 2 + euclidNormSq p.2)
           then ENNReal.ofReal ((1 + (p.1 ^ 2 + euclidNormSq p.2)) ^ (-(((m + 1 : ℕ) : ℝ) + 1) / 2) /
             cauchyNormConst (m + 1))
           else 0) ∂(volume.prod volume)) := by
      intro η' hη'
      unfold cauchyDiagMeasure
      rw [withDensity_apply _ hEu_meas, ← lintegral_indicator hEu_meas]
      rw [← hmp.symm.lintegral_comp_emb e.symm.measurableEmbedding]
      rw [lintegral_prod_symm]
      · rw [lintegral_prod_symm]
        · congr 1; ext yp
          set a : ℝ := Real.sqrt (1 + η')
          have ha_pos : 0 < a := Real.sqrt_pos.mpr (by linarith)
          have ha2 : a ^ 2 = 1 + η' := Real.sq_sqrt (by linarith)
          have hmul_eq :
              (∫⁻ y0 : ℝ, Set.indicator E_u
                (fun y => ENNReal.ofReal (cauchyUnnormPdf η' y / cauchyNormConst (m + 1)))
                (e.symm (y0, yp)) ∂volume) =
              ENNReal.ofReal a *
              (∫⁻ z0 : ℝ, Set.indicator E_u
                (fun y => ENNReal.ofReal (cauchyUnnormPdf η' y / cauchyNormConst (m + 1)))
                (e.symm (a * z0, yp)) ∂volume) := by
            refine real_lintegral_eq_mul_comp_mul_left ha_pos _ ?_
            have hmeas_pdf : Measurable (cauchyUnnormPdf η' (d := m + 1)) := by
              unfold cauchyUnnormPdf
              fun_prop
            exact (ENNReal.measurable_ofReal.comp (hmeas_pdf.div_const _)).indicator hEu_meas |>.comp
              (e.symm.measurable.comp (measurable_id.prodMk measurable_const))
          rw [hmul_eq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1; ext z0
          have hnorm_e : euclidNormSq (e.symm (a * z0, yp)) = (a * z0) ^ 2 + euclidNormSq yp := by
            simp only [euclidNormSq, Fin.sum_univ_succ, e]
            simp [MeasurableEquiv.piFinSuccAbove]
          have hB_e : cauchyB (e.symm (a * z0, yp)) =
              (1 + η') * z0 ^ 2 / (1 + (1 + η') * z0 ^ 2 + euclidNormSq yp) := by
            unfold cauchyB
            rw [hnorm_e]
            have h0 : (e.symm (a * z0, yp)) ⟨0, Nat.pos_of_ne_zero (NeZero.ne (m + 1))⟩ = a * z0 := by
              simp [e, MeasurableEquiv.piFinSuccAbove]
            rw [h0, mul_pow, ha2]; ring_nf
          have hpdf_e : a * (cauchyUnnormPdf η' (e.symm (a * z0, yp)) / cauchyNormConst (m + 1)) =
              (1 + (z0 ^ 2 + euclidNormSq yp)) ^ (-(((m + 1 : ℕ) : ℝ) + 1) / 2) /
                cauchyNormConst (m + 1) := by
            unfold cauchyUnnormPdf
            have h0_eq : (e.symm (a * z0, yp)) ⟨0, Nat.pos_of_ne_zero (NeZero.ne (m + 1))⟩ = a * z0 := by
              simp [e, MeasurableEquiv.piFinSuccAbove]
            have hrest_eq : ∑ i ∈ Finset.univ.erase ⟨0, Nat.pos_of_ne_zero (NeZero.ne (m + 1))⟩,
                ((e.symm (a * z0, yp)) i) ^ 2 = euclidNormSq yp := by
              have hsum := Finset.add_sum_erase Finset.univ
                (fun i : Fin (m + 1) => ((e.symm (a * z0, yp)) i) ^ 2)
                (Finset.mem_univ (⟨0, Nat.pos_of_ne_zero (NeZero.ne (m + 1))⟩ : Fin (m + 1)))
              have hnorm2 : ∑ i : Fin (m + 1), ((e.symm (a * z0, yp)) i) ^ 2 = (a * z0) ^ 2 + euclidNormSq yp :=
                hnorm_e
              rw [h0_eq] at hsum
              linarith
            rw [h0_eq, hrest_eq, mul_pow, ha2]
            have h1η'_ne : (1 + η' : ℝ) ≠ 0 := by linarith
            have hdiv : (1 + η') * z0 ^ 2 / (1 + η') = z0 ^ 2 := by field_simp [h1η'_ne]
            rw [hdiv]
            have ha_mul : a * (1 + η') ^ (-(1 / 2 : ℝ)) = 1 := by
              rw [show a = (1 + η') ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow _,
                  ← Real.rpow_add (by linarith)]
              simp
            have hrw : a * ((1 + η') ^ (-(1 / 2 : ℝ)) *
                (1 + z0 ^ 2 + euclidNormSq yp) ^ (-(((m + 1 : ℕ) : ℝ) + 1) / 2) /
                  cauchyNormConst (m + 1)) =
                (a * (1 + η') ^ (-(1 / 2 : ℝ))) *
                ((1 + (z0 ^ 2 + euclidNormSq yp)) ^ (-(((m + 1 : ℕ) : ℝ) + 1) / 2) /
                  cauchyNormConst (m + 1)) := by ring
            rw [hrw, ha_mul, one_mul]
          by_cases hmem : e.symm (a * z0, yp) ∈ E_u
          · have hcond : x0 ≤ (1 + η') * z0 ^ 2 / (1 + (1 + η') * z0 ^ 2 + euclidNormSq yp) := by
              simpa [E_u, hB_e] using hmem
            simp only [Set.indicator_of_mem hmem, if_pos hcond]
            rw [← ENNReal.ofReal_mul ha_pos.le, hpdf_e]
          · have hcond : ¬ (x0 ≤ (1 + η') * z0 ^ 2 / (1 + (1 + η') * z0 ^ 2 + euclidNormSq yp)) := by
              simpa [E_u, hB_e] using hmem
            simp [Set.indicator_of_notMem hmem, if_neg hcond]
        · refine Measurable.aemeasurable ?_
          have hnorm_m : Measurable (fun p : ℝ × Vec m => euclidNormSq p.2) :=
            (Finset.measurable_sum (s := Finset.univ) (f := fun i (x : Vec m) => (x i) ^ 2)
              fun i _ => (measurable_pi_apply i).pow_const 2).comp measurable_snd
          have hcond : MeasurableSet {p : ℝ × Vec m |
              x0 ≤ (1 + η') * p.1 ^ 2 / (1 + (1 + η') * p.1 ^ 2 + euclidNormSq p.2)} := by
            refine measurableSet_le measurable_const ?_
            exact (measurable_const.mul (measurable_fst.pow_const 2)).div
              ((measurable_const.add (measurable_const.mul (measurable_fst.pow_const 2))).add hnorm_m)
          refine Measurable.ite hcond ?_ measurable_const
          refine ENNReal.measurable_ofReal.comp ?_
          exact ((measurable_const.add ((measurable_fst.pow_const 2).add hnorm_m)).pow_const _).div_const _
      · refine Measurable.aemeasurable ?_
        have hmeas_pdf : Measurable (cauchyUnnormPdf η' (d := m + 1)) := by
          unfold cauchyUnnormPdf
          fun_prop
        exact ((ENNReal.measurable_ofReal.comp (hmeas_pdf.div_const _)).indicator hEu_meas).comp e.symm.measurable
    have henn_le : (cauchyDiagMeasure (m + 1) η₁) E_u ≤ (cauchyDiagMeasure (m + 1) η₂) E_u := by
      rw [hrep η₁ h1, hrep η₂ (lt_of_lt_of_le h1 h12)]
      refine lintegral_mono fun ⟨z0, yp⟩ => ?_
      split_ifs with hc1 hc2
      · exact le_rfl
      · exfalso; apply hc2
        have hmono_frac : (1 + η₁) * z0 ^ 2 / (1 + (1 + η₁) * z0 ^ 2 + euclidNormSq yp) ≤
            (1 + η₂) * z0 ^ 2 / (1 + (1 + η₂) * z0 ^ 2 + euclidNormSq yp) := by
          have hd1 : 0 < 1 + (1 + η₁) * z0 ^ 2 + euclidNormSq yp := by
            linarith [euclidNormSq_nonneg yp, mul_nonneg (show 0 ≤ 1 + η₁ by linarith) (sq_nonneg z0)]
          have hd2 : 0 < 1 + (1 + η₂) * z0 ^ 2 + euclidNormSq yp := by
            linarith [euclidNormSq_nonneg yp, mul_nonneg (show 0 ≤ 1 + η₂ by linarith) (sq_nonneg z0)]
          rw [div_le_div_iff₀ hd1 hd2]
          have hnn : 0 ≤ (1 + euclidNormSq yp) * z0 ^ 2 := by
            nlinarith [euclidNormSq_nonneg yp, sq_nonneg z0]
          nlinarith
        exact le_trans hc1 hmono_frac
      · exact zero_le
      · exact le_rfl
    -- Finiteness of RHS follows from hrep (≤ Z_d / Z_d = 1)
    have hfin2 : (cauchyDiagMeasure (m + 1) η₂) E_u ≠ ⊤ := by
      rw [hrep η₂ (lt_of_lt_of_le h1 h12)]
      have hle_full : (∫⁻ p : ℝ × Vec m,
          (if x0 ≤ (1 + η₂) * p.1 ^ 2 / (1 + (1 + η₂) * p.1 ^ 2 + euclidNormSq p.2)
           then ENNReal.ofReal ((1 + (p.1 ^ 2 + euclidNormSq p.2)) ^ (-(((m + 1 : ℕ) : ℝ) + 1) / 2) /
             cauchyNormConst (m + 1))
           else 0) ∂(volume.prod volume)) ≤
          ENNReal.ofReal (cauchyNormConst (m + 1))⁻¹ *
          (∫⁻ y : Vec (m + 1), ENNReal.ofReal ((1 + euclidNormSq y) ^ (-(((m + 1 : ℕ) : ℝ) + 1) / 2)) ∂volume) := by
        rw [← hmp.symm.lintegral_comp_emb e.symm.measurableEmbedding,
            ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun ⟨z0, yp⟩ => ?_
        have hnorm_e : euclidNormSq (e.symm (z0, yp)) = z0 ^ 2 + euclidNormSq yp := by
          simp only [euclidNormSq, Fin.sum_univ_succ, e]
          simp [MeasurableEquiv.piFinSuccAbove]
        rw [hnorm_e, ← ENNReal.ofReal_mul (inv_nonneg.mpr hZ_pos.le), inv_mul_eq_div]
        split_ifs
        · exact le_rfl
        · exact zero_le
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hZ_lint.2.ne) hle_full
    exact ENNReal.toReal_mono hfin2 henn_le
  -- Now apply two-sided (3ε, exp(-L/3))-indistinguishability on E_u
  have hdp := (hind E_u hEu_meas).1
  set p0 : ℝ := (cauchyDiagMeasure d 0).real E_u
  have hp0_pos : 0 < p0 := lt_of_lt_of_le (Real.exp_pos _) hp0_ge
  -- Show exp(-L/3) / p0 ≤ exp(4ε) - exp(3ε), i.e. exp(3ε) * p0 + exp(-L/3) ≤ exp(4ε) * p0
  have hdp_exp : (cauchyDiagMeasure d η).real E_u ≤ Real.exp (4 * ε) * p0 := by
    have h1 : Real.exp (-L / 3) ≤ (Real.exp (4 * ε) - Real.exp (3 * ε)) * p0 := by
      have hdiff : ε ≤ Real.exp (4 * ε) - Real.exp (3 * ε) := by
        have h3 : 1 ≤ Real.exp (3 * ε) := Real.one_le_exp (by linarith)
        have h1e : 1 + ε ≤ Real.exp ε := by linarith [Real.add_one_le_exp ε]
        have h4 : Real.exp (4 * ε) = Real.exp (3 * ε) * Real.exp ε := by
          rw [← Real.exp_add]; congr 1; ring
        rw [h4]; nlinarith
      have hexp_le : Real.exp (-L / 3) ≤ Real.exp (-L / 16) * Real.exp (-L / 8) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
      calc Real.exp (-L / 3)
          ≤ Real.exp (-L / 16) * Real.exp (-L / 8) := hexp_le
        _ ≤ ε * p0 := mul_le_mul hε_lo hp0_ge (Real.exp_pos _).le hε_pos.le
        _ ≤ (Real.exp (4 * ε) - Real.exp (3 * ε)) * p0 :=
            mul_le_mul_of_nonneg_right hdiff hp0_pos.le
    linarith
  -- Deduce η < 1 using monotonicity at η' = 1
  have hη_lt_one : η < 1 := by
    by_contra hge
    push_neg at hge
    have h1 := hlower_eta 1 zero_lt_one
    have h2 := hmono_eta 1 η zero_lt_one hge
    have h3 : Real.exp (u / 4 - 1 / 2) * p0 ≤ Real.exp (4 * ε) * p0 := by
      have hsimp : (1 / (2 * (1 + (1 : ℝ)))) * u - 1 / 2 = u / 4 - 1 / 2 := by ring
      rw [hsimp] at h1
      linarith
    have h4 : Real.exp (u / 4 - 1 / 2) ≤ Real.exp (4 * ε) := le_of_mul_le_mul_right h3 hp0_pos
    have h5 : u / 4 - 1 / 2 ≤ 4 * ε := Real.exp_le_exp.mp h4
    linarith
  -- Now for 0 < η < 1: (η / (2(1+η))) * u - η/2 ≤ 4ε
  have hkey : (η / (2 * (1 + η))) * u - η / 2 ≤ 4 * ε := by
    have h1 := hlower_eta η hη_pos
    have h2 : Real.exp ((η / (2 * (1 + η))) * u - η / 2) * p0 ≤ Real.exp (4 * ε) * p0 :=
      le_trans h1 hdp_exp
    exact Real.exp_le_exp.mp (le_of_mul_le_mul_right h2 hp0_pos)
  -- Since η < 1, 2*(1+η) < 4 so η/(2(1+η)) ≥ η/4, hence η/4 * (u - 2) ≤ 4ε
  have h1η_le : 2 * (1 + η) ≤ 4 := by linarith
  have hfrac_ge : η / 4 ≤ η / (2 * (1 + η)) :=
    div_le_div_of_nonneg_left hη_pos.le (by positivity) h1η_le
  have hu_bound : (9 / 40) * η * u ≤ 4 * ε := by
    have hstep1 : (η / 4) * u - η / 2 ≤ (η / (2 * (1 + η))) * u - η / 2 := by
      have := mul_le_mul_of_nonneg_right hfrac_ge (by linarith : (0 : ℝ) ≤ u)
      linarith
    nlinarith
  have hmin_pos : 0 < min (d : ℝ) L := lt_min (by linarith) (by linarith)
  rw [le_div_iff₀ hmin_pos]
  nlinarith

end InfoTheory.PaperProofs.PrivateGaussianLogconcaveReleaseBarrier
