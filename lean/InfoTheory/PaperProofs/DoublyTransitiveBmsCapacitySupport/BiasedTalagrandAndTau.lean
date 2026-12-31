import InfoTheory.PaperProofs.DoublyTransitiveBmsCapacitySupport.Defs
import InfoTheory.PaperProofs.DoublyTransitiveBmsCapacitySupport.OneSidedIsoperimetry
import InfoTheory.PaperProofs.DoublyTransitiveBmsCapacitySupport.MasterBoundAndTribes
import InfoTheory.PaperProofs.DoublyTransitiveBmsCapacitySupport.BchObstruction
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Theorems 1(1, 3, 4) and 3: Explicit-Constant Biased Talagrand, Universal Block-MAP,
# Minimum-Distance Constant, and `τ`-Distance Upgrades (Extended BCH & Extended QR)

Lean 4 formalization of:
- **Theorem 1(1)** (`thm:universal`, Part 1): Explicit-constant `p`-biased Talagrand inequality
  and log-odds ODE amplification `θ(p) ≤ m^{-(exp((1 - δ) Γ(p, p₀)) - 1)}`.
- **Theorem 1(3)** (`thm:universal`, Part 3): Universal distance-free block-MAP threshold
  `b_{C_m}(ε) = O(n_m^{-η})`, BEC/BMS block-MAP decay, and zero-prefactor weight-enumerator
  collapse for every doubly transitive sequence.
- **Theorem 1(4)** (`thm:universal`, Part 4): Universal minimum-distance constant `α_dist(R)`
  (and dual `α_dist(1 - R)`).
- **Theorem 3(1–3)** (`thm:tau_upgrade`): Ambiguous-bit counting `M(E) ≥ d(C) · 1_{D_C(E) ≥ 1}`,
  stretched-exponential `τ`-distance upgrade via Theorem 2, extended primitive narrow-sense BCH
  cyclotomic-coset bound (`τ = 1`), and `2`-transitive square-root bound
  `(d(C) - 1)(d(C⊥) - 1) ≥ n - 1` for extended binary QR codes (`τ = 1/2`).
-/

namespace InfoTheory.PaperProofs.DoublyTransitiveBmsCapacity

open scoped BigOperators Classical
open Finset Filter Topology

/-! ## 1. Properties of `C_LS(p)` and `Γ(a, b)` -/

/-- `2 ≤ C_LS(p)` for all `p ∈ (0, 1)`. -/
lemma two_le_C_LS {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 2 ≤ C_LS p := by
  unfold C_LS
  by_cases hhalf : p = 1 / 2
  · rw [if_pos hhalf]
  · rw [if_neg hhalf]
    -- Show `2 * (1 - 2p) ≤ log((1 - p) / p)` when `p < 1/2`, and reversed when `p > 1/2`.
    have hkey : ∀ t : ℝ, 0 < t → t < 1 → 2 * t ≤ Real.log ((1 + t) / (1 - t)) := by
      intro t ht0 ht1
      let φ : ℝ → ℝ := fun u => Real.log ((1 + u) / (1 - u)) - 2 * u
      have hderiv : ∀ u ∈ Set.Icc (0 : ℝ) t,
          HasDerivAt φ (2 * u ^ 2 / (1 - u ^ 2)) u := by
        intro u hu
        have hu1 : 0 < 1 + u := by linarith [hu.1]
        have hu2 : 0 < 1 - u := by linarith [hu.2]
        have hdiv : HasDerivAt (fun s : ℝ => (1 + s) / (1 - s)) (2 / (1 - u) ^ 2) u := by
          have hnum : HasDerivAt (fun s : ℝ => 1 + s) 1 u := by
            simpa using (hasDerivAt_const u (1 : ℝ)).fun_add (hasDerivAt_id' u)
          have hden : HasDerivAt (fun s : ℝ => 1 - s) (-1) u := by
            simpa only [zero_sub] using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u)
          convert hnum.div hden hu2.ne' using 1
          field_simp [hu2.ne']; ring
        have hlog := hdiv.log (div_pos hu1 hu2).ne'
        have h2u : HasDerivAt (fun s : ℝ => 2 * s) 2 u := by
          simpa using (hasDerivAt_id' u).const_mul 2
        convert hlog.fun_sub h2u using 1
        have hsq : 1 - u ^ 2 = (1 + u) * (1 - u) := by ring
        rw [hsq]
        field_simp [hu1.ne', hu2.ne']; ring
      have hmono : MonotoneOn φ (Set.Icc 0 t) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        · exact fun u hu => (hderiv u hu).continuousAt.continuousWithinAt
        · exact fun u hu => (hderiv u (interior_subset hu)).differentiableAt.differentiableWithinAt
        · intro u hu
          have hu' := interior_subset hu
          rw [(hderiv u hu').deriv]
          have h1u : 0 < 1 - u ^ 2 := by nlinarith [hu'.1, hu'.2]
          positivity
      have h0 : φ 0 = 0 := by simp [φ]
      have hle := hmono ⟨le_rfl, ht0.le⟩ ⟨ht0.le, le_rfl⟩ ht0.le
      rw [h0] at hle
      dsimp [φ] at hle; linarith
    rcases lt_or_gt_of_ne hhalf with hlt | hgt
    · have h12p : 0 < 1 - 2 * p := by linarith
      rw [le_div_iff₀ h12p]
      have ht := hkey (1 - 2 * p) h12p (by linarith)
      have hrat : (1 + (1 - 2 * p)) / (1 - (1 - 2 * p)) = (1 - p) / p := by
        field_simp [hp0.ne']; ring
      rwa [hrat] at ht
    · have h2p1 : 0 < 2 * p - 1 := by linarith
      have h12p_neg : 1 - 2 * p < 0 := by linarith
      rw [le_div_iff_of_neg h12p_neg]
      have ht := hkey (2 * p - 1) h2p1 (by linarith)
      have hrat : (1 + (2 * p - 1)) / (1 - (2 * p - 1)) = p / (1 - p) := by
        have hden : 1 - (2 * p - 1) ≠ 0 := by linarith
        field_simp [(sub_pos.mpr hp1).ne', hden]; ring
      rw [hrat, ← inv_div, Real.log_inv] at ht
      linarith

/-- Positive lower bound `0 < C_LS(p)` for `p ∈ (0, 1)`. -/
lemma C_LS_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 0 < C_LS p :=
  lt_of_lt_of_le (by norm_num) (two_le_C_LS hp0 hp1)

/-- `g(s) = 1 / (s (1 - s) C_LS(s))` equals `(tanh(u/2) / u) * (-du/ds)` where `u = ln((1-s)/s)`.
In particular `∫_a^b g(s) ds = Gamma a b` for `0 < a ≤ b < 1`. -/
lemma Gamma_eq_integral_g {a b : ℝ} (ha0 : 0 < a) (hab : a ≤ b) (hb1 : b < 1) :
    ∫ s in a..b, 1 / (s * (1 - s) * C_LS s) = Gamma a b := by
  -- Change of variables `u(s) = Real.log ((1 - s) / s)` with `u'(s) = -1 / (s * (1 - s))`.
  -- Check `tanh(u(s)/2) / u(s) * (-u'(s)) = 1 / (s * (1 - s) * C_LS s)`!
  -- Note: `tanh(ln((1-s)/s) / 2) = ((1-s) - s) / ((1-s) + s) = 1 - 2s`!
  have htanh_id : ∀ s : ℝ, 0 < s → s < 1 →
      Real.tanh (Real.log ((1 - s) / s) / 2) = 1 - 2 * s := by
    intro s hs0 hs1
    have h1ms : 0 < 1 - s := sub_pos.mpr hs1
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hexp1 : Real.exp (Real.log ((1 - s) / s) / 2) = Real.sqrt ((1 - s) / s) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (div_pos h1ms hs0)]; ring_nf
    have hexp2 : Real.exp (-(Real.log ((1 - s) / s) / 2)) = (Real.sqrt ((1 - s) / s))⁻¹ := by
      rw [Real.exp_neg, hexp1]
    rw [hexp1, hexp2]
    set r := Real.sqrt ((1 - s) / s)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos h1ms hs0)
    have hr_sq : r ^ 2 = (1 - s) / s := Real.sq_sqrt (div_pos h1ms hs0).le
    have hden_ne : (r + r⁻¹) / 2 ≠ 0 := by positivity
    have hrat : (r - r⁻¹) / 2 / ((r + r⁻¹) / 2) = (r ^ 2 - 1) / (r ^ 2 + 1) := by
      field_simp [hr_pos.ne']
    rw [hrat, hr_sq]
    field_simp [hs0.ne']; ring
  -- Continuous antiderivative on `[a, b]` using `F(s) = ∫ u in ln((1-b)/b)..ln((1-s)/s), tanh(u/2)/u`
  have htanh_cont : Continuous (fun u : ℝ => if u = 0 then (1 / 2 : ℝ) else Real.tanh (u / 2) / u) := by
    rw [continuous_iff_continuousAt]
    intro u
    by_cases hu : u = 0
    · subst hu
      -- `tanh(u/2) / u → 1/2` as `u → 0`
      have hd : HasDerivAt (fun x : ℝ => Real.tanh (x / 2)) (1 / 2) 0 := by
        have h1 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) 0 := by
          simpa using (hasDerivAt_id' (0 : ℝ)).div_const 2
        have h2 : HasDerivAt Real.tanh 1 0 := by
          have hsc : HasDerivAt (fun x => Real.sinh x / Real.cosh x)
              ((Real.cosh 0 * Real.cosh 0 - Real.sinh 0 * Real.sinh 0) / Real.cosh 0 ^ 2) 0 :=
            (Real.hasDerivAt_sinh 0).div (Real.hasDerivAt_cosh 0) (Real.cosh_pos 0).ne'
          have hfn : Real.tanh = fun x => Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
          rw [hfn]; simpa [Real.cosh_zero, Real.sinh_zero] using hsc
        have hcomp : HasDerivAt (Real.tanh ∘ fun x : ℝ => x / 2) (1 * (1 / 2)) 0 :=
          HasDerivAt.comp (0 : ℝ) (by simpa using h2 : HasDerivAt Real.tanh 1 ((0 : ℝ) / 2)) h1
        simpa [Function.comp_def] using hcomp
      have hlim := hd.tendsto_slope_zero
      rw [ContinuousAt]
      simp only [↓reduceIte]
      rw [Metric.tendsto_nhds_nhds]
      intro ε hε
      rw [Metric.tendsto_nhdsWithin_nhds] at hlim
      obtain ⟨δ, hδ, hlim'⟩ := hlim ε hε
      refine ⟨δ, hδ, fun x hx => ?_⟩
      by_cases hx0 : x = 0
      · subst hx0; simpa using hε
      · rw [if_neg hx0]
        have := hlim' hx0 hx
        simpa [slope_def_field, Real.tanh_zero, div_eq_inv_mul] using this
    · have hcont_at : ContinuousAt (fun x : ℝ => Real.tanh (x / 2) / x) u := by
        have ht : Continuous (fun x : ℝ => Real.tanh (x / 2)) := by
          have : (fun x : ℝ => Real.tanh (x / 2)) = fun x => Real.sinh (x / 2) / Real.cosh (x / 2) :=
            funext fun x => Real.tanh_eq_sinh_div_cosh (x / 2)
          rw [this]
          exact (Real.continuous_sinh.comp (continuous_id.div_const 2)).div
            (Real.continuous_cosh.comp (continuous_id.div_const 2))
            (fun x => (Real.cosh_pos _).ne')
        exact ht.continuousAt.div continuousAt_id hu
      refine hcont_at.congr ?_
      filter_upwards [isOpen_ne.mem_nhds hu] with x hx
      rw [if_neg hx]
  let h : ℝ → ℝ := fun u => if u = 0 then (1 / 2 : ℝ) else Real.tanh (u / 2) / u
  -- `∫ u in c..d, h u = ∫ u in c..d, tanh(u/2) / u` since they differ only at `u = 0` (measure 0)
  have hh_eq : ∀ c d : ℝ, ∫ u in c..d, h u = ∫ u in c..d, Real.tanh (u / 2) / u := by
    intro c d
    apply intervalIntegral.integral_congr_ae
    have hne0 : ∀ᵐ u ∂MeasureTheory.volume, u ≠ (0 : ℝ) := by
      rw [MeasureTheory.ae_iff]
      simp
    filter_upwards [hne0] with u hu _
    exact if_neg hu
  -- FTC on `G(s) = - ∫ u in ln((1-b)/b)..ln((1-s)/s), h u`
  let ufun : ℝ → ℝ := fun s => Real.log ((1 - s) / s)
  let G : ℝ → ℝ := fun s => -(∫ u in ufun b..ufun s, h u)
  have hG_deriv : ∀ s ∈ Set.Icc a b, HasDerivAt G (1 / (s * (1 - s) * C_LS s)) s := by
    intro s hs
    have hs0 : 0 < s := lt_of_lt_of_le ha0 hs.1
    have hs1 : s < 1 := lt_of_le_of_lt hs.2 hb1
    have h1ms : 0 < 1 - s := sub_pos.mpr hs1
    have hu_deriv : HasDerivAt ufun (-1 / (s * (1 - s))) s := by
      have hdiv : HasDerivAt (fun t : ℝ => (1 - t) / t) (-1 / s ^ 2) s := by
        have hnum : HasDerivAt (fun t : ℝ => 1 - t) (-1) s := by
          simpa only [zero_sub] using (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id' s)
        convert hnum.div (hasDerivAt_id' s) hs0.ne' using 1
        field_simp [hs0.ne']; ring
      convert hdiv.log (div_pos h1ms hs0).ne' using 1
      field_simp [hs0.ne', h1ms.ne']
    have hint_deriv : HasDerivAt (fun t => ∫ u in ufun b..t, h u) (h (ufun s)) (ufun s) :=
      intervalIntegral.integral_hasDerivAt_right
        (htanh_cont.intervalIntegrable _ _)
        (htanh_cont.stronglyMeasurableAtFilter _ _) htanh_cont.continuousAt
    have hcomp : HasDerivAt G (-(h (ufun s) * (-1 / (s * (1 - s))))) s :=
      (hint_deriv.comp s hu_deriv).neg
    have hval_eq : -(h (ufun s) * (-1 / (s * (1 - s)))) = 1 / (s * (1 - s) * C_LS s) := by
      by_cases hhalf : s = 1 / 2
      · subst hhalf
        have hu0 : ufun (1 / 2) = 0 := by dsimp [ufun]; norm_num
        rw [hu0]; simp [h, C_LS]; norm_num
      · have hu_ne : ufun s ≠ 0 := by
          dsimp [ufun]
          intro h0
          have h1 : (1 - s) / s = 1 := by
            have := congr_arg Real.exp h0
            rwa [Real.exp_log (div_pos h1ms hs0), Real.exp_zero] at this
          have : 1 - s = s := (div_eq_one_iff_eq hs0.ne').mp h1
          exact hhalf (by linarith)
        simp only [h, if_neg hu_ne, ufun, htanh_id s hs0 hs1, C_LS, if_neg hhalf]
        have h12s : 1 - 2 * s ≠ 0 := fun h0 => hhalf (by linarith)
        field_simp [hs0.ne', h1ms.ne', h12s, hu_ne]
    rwa [hval_eq] at hcomp
  have hcont_g : ContinuousOn (fun s => 1 / (s * (1 - s) * C_LS s)) (Set.Icc a b) := by
    have heq : Set.EqOn (fun s => 1 / (s * (1 - s) * C_LS s))
        (fun s => h (ufun s) * (1 / (s * (1 - s)))) (Set.Icc a b) := by
      intro s hs
      have hs0 : 0 < s := lt_of_lt_of_le ha0 hs.1
      have hs1 : s < 1 := lt_of_le_of_lt hs.2 hb1
      have h1ms : 0 < 1 - s := sub_pos.mpr hs1
      by_cases hhalf : s = 1 / 2
      · subst hhalf
        have hu0 : ufun (1 / 2) = 0 := by dsimp [ufun]; norm_num
        dsimp only; rw [hu0]; simp [h, C_LS]
      · have hu_ne : ufun s ≠ 0 := by
          dsimp [ufun]; intro h0
          have h1 : (1 - s) / s = 1 := by
            have := congr_arg Real.exp h0
            rwa [Real.exp_log (div_pos h1ms hs0), Real.exp_zero] at this
          have : 1 - s = s := (div_eq_one_iff_eq hs0.ne').mp h1
          exact hhalf (by linarith)
        simp only [h, if_neg hu_ne, ufun, htanh_id s hs0 hs1, C_LS, if_neg hhalf]
        have h12s : 1 - 2 * s ≠ 0 := fun h0 => hhalf (by linarith)
        field_simp [hs0.ne', h1ms.ne', h12s, hu_ne]
    refine ContinuousOn.congr ?_ heq
    have hu_cont : ContinuousOn ufun (Set.Icc a b) := by
      apply ContinuousOn.log
      · exact (continuousOn_const.sub continuousOn_id).div continuousOn_id
          (fun s hs => (lt_of_lt_of_le ha0 hs.1).ne')
      · intro s hs
        exact (div_pos (sub_pos.mpr (lt_of_le_of_lt hs.2 hb1)) (lt_of_lt_of_le ha0 hs.1)).ne'
    exact (htanh_cont.comp_continuousOn hu_cont).mul
      (continuousOn_const.div (continuousOn_id.mul (continuousOn_const.sub continuousOn_id))
        (fun s hs => (mul_pos (lt_of_lt_of_le ha0 hs.1) (sub_pos.mpr (lt_of_le_of_lt hs.2 hb1))).ne'))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => hG_deriv s (by rwa [Set.uIcc_of_le hab] at hs))
    (hcont_g.intervalIntegrable_of_Icc hab)]
  dsimp [G, Gamma]
  rw [intervalIntegral.integral_same, neg_zero, zero_sub, neg_neg, hh_eq]

/-! ## 2. Theorem 1(1): Explicit-Constant `p`-Biased Talagrand & ODE Amplification -/

/-- `p`-biased noise semigroup `T_ρ g` in the Walsh basis: `T_ρ g = ∑_S ρ^{|S|} ĝ(S) χ_S`. -/
noncomputable def noiseOp {m : ℕ} (ρ p : ℝ) (g : (Fin m → Bool) → ℝ) (x : Fin m → Bool) : ℝ :=
  ∑ S : Finset (Fin m), ρ ^ S.card * walshCoeff p g S * walshChi p S x

lemma muExpect_sq_noiseOp {m : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (ρ : ℝ) (g : (Fin m → Bool) → ℝ) :
    muExpect p (fun x => noiseOp ρ p g x ^ 2) =
      ∑ S : Finset (Fin m), ρ ^ (2 * S.card) * walshCoeff p g S ^ 2 := by
  rw [walsh_parseval hp0 hp1]
  apply Finset.sum_congr rfl; intro S _
  have hcoeff : walshCoeff p (noiseOp ρ p g) S = ρ ^ S.card * walshCoeff p g S := by
    have hstep : walshCoeff p (noiseOp ρ p g) S =
        ∑ T : Finset (Fin m), ∑ x : Fin m → Bool,
          bernoulliProb p x * (ρ ^ T.card * walshCoeff p g T * walshChi p T x * walshChi p S x) := by
      unfold walshCoeff noiseOp muExpect
      have h1 : ∀ x : Fin m → Bool,
          bernoulliProb p x * ((∑ T : Finset (Fin m), ρ ^ T.card * walshCoeff p g T * walshChi p T x) * walshChi p S x) =
          ∑ T : Finset (Fin m), bernoulliProb p x * (ρ ^ T.card * walshCoeff p g T * walshChi p T x * walshChi p S x) := by
        intro x; rw [Finset.sum_mul, Finset.mul_sum]
      simp_rw [h1]
      exact Finset.sum_comm
    rw [hstep]
    have hinner : ∀ T : Finset (Fin m),
        ∑ x : Fin m → Bool, bernoulliProb p x * (ρ ^ T.card * walshCoeff p g T * walshChi p T x * walshChi p S x) =
        ρ ^ T.card * walshCoeff p g T * (if T = S then 1 else 0) := by
      intro T
      rw [← walshChi_orthonormal hp0 hp1 T S]
      unfold muExpect; rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro x _; ring
    simp_rw [hinner, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ S)]
  rw [hcoeff, mul_pow, ← pow_mul, mul_comm S.card 2]

private lemma continuousOn_finset_sum_Icc {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℝ)
    (hF : ∀ i ∈ s, ContinuousOn (F i) (Set.Icc (0 : ℝ) 1)) :
    ContinuousOn (fun x => ∑ i ∈ s, F i x) (Set.Icc 0 1) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const (c := (0 : ℝ))
  | insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, F i x) = fun x => F a x + ∑ i ∈ s, F i x := by
      funext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hF a (Finset.mem_insert_self a s)).add (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegrable_finset_sum_Icc {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℝ)
    (hF : ∀ i ∈ s, IntervalIntegrable (F i) MeasureTheory.volume (0 : ℝ) 1) :
    IntervalIntegrable (fun ρ => ∑ i ∈ s, F i ρ) MeasureTheory.volume (0 : ℝ) 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun ρ => ∑ i ∈ insert a s, F i ρ) = fun ρ => F a ρ + ∑ i ∈ s, F i ρ := by
      funext ρ; exact Finset.sum_insert ha
    rw [hfun]
    exact (hF a (Finset.mem_insert_self a s)).add (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_Icc {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℝ)
    (hF : ∀ i ∈ s, IntervalIntegrable (F i) MeasureTheory.volume (0 : ℝ) 1) :
    (∫ ρ in (0 : ℝ)..1, ∑ i ∈ s, F i ρ) = ∑ i ∈ s, ∫ ρ in (0 : ℝ)..1, F i ρ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun ρ => ∑ i ∈ insert a s, F i ρ) = fun ρ => F a ρ + ∑ i ∈ s, F i ρ := by
      funext ρ; exact Finset.sum_insert ha
    have hadd := intervalIntegral.integral_add (hF a (Finset.mem_insert_self a s))
      (intervalIntegrable_finset_sum_Icc s F fun i hi => hF i (Finset.mem_insert_of_mem hi))
    rw [hfun, hadd, Finset.sum_insert ha, ih fun i hi => hF i (Finset.mem_insert_of_mem hi)]

/-- Explicit cited hypothesis for Diaconis–Saloff-Coste (1996, Thms. A.2 & 3.5) and Gross (1975)
`p`-biased hypercontractivity on `({0, 1}^m, μ_p^⊗m)` with `r = 1 + ρ^{4 / C_LS(p)}`. -/
def TwoPointHypercontractivity : Prop :=
  ∀ {m : ℕ} {p ρ : ℝ}, 0 < p → p < 1 → 0 < ρ → ρ < 1 →
    ∀ (g : (Fin m → Bool) → ℝ), (∀ x, 0 ≤ g x) →
      let r := 1 + ρ ^ (4 / C_LS p)
      muExpect p (fun x => noiseOp ρ p g x ^ 2) ≤
        (muExpect p (fun x => g x ^ r)) ^ (2 / r)

/-- **Theorem 1(1a)** (`thm:universal`, Part 1): Explicit-constant `p`-biased Talagrand inequality:
`Var_p(f) ≤ p(1 - p) C_LS(p) ∑_j I_j(p) / ln(1 / I_j(p))`. -/
theorem biased_talagrand_explicit (hHC : TwoPointHypercontractivity)
    {m : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {f : (Fin m → Bool) → Bool} (hf : MonotoneBool f)
    (hI : ∀ j : Fin m, 0 < influence f j p ∧ influence f j p < 1) :
    muVar p (fun x => boolToReal (f x)) ≤
      p * (1 - p) * C_LS p * ∑ j : Fin m, influence f j p / Real.log (1 / influence f j p) := by
  have hpq : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
  have hC : 2 ≤ C_LS p := two_le_C_LS hp0 hp1
  have hC_pos : 0 < C_LS p := lt_of_lt_of_le (by norm_num) hC
  set β := 4 / C_LS p
  have hβ_pos : 0 < β := div_pos (by norm_num) hC_pos
  have hβ_le2 : β ≤ 2 := by
    dsimp [β]; rw [div_le_iff₀ hC_pos]; linarith
  -- For each `j`, `discreteDeriv f j` is `{0, 1}`-valued with expectation `influence f j p`.
  have hΔ_01 : ∀ (j : Fin m) (x : Fin m → Bool),
      discreteDeriv f j x = 0 ∨ discreteDeriv f j x = 1 := by
    intro j x
    unfold discreteDeriv
    have hle : f (setCoord x j false) = true → f (setCoord x j true) = true := by
      apply hf; intro i hi
      by_cases hij : i = j
      · subst hij; simp [setCoord]
      · simpa [setCoord, hij] using hi
    cases hF : f (setCoord x j false) <;> cases hT : f (setCoord x j true)
    · left; simp [boolToReal]
    · right; simp [boolToReal]
    · exfalso; exact Bool.false_ne_true (hT ▸ hle hF)
    · left; simp [boolToReal]
  have hΔ_expect : ∀ (j : Fin m) (r : ℝ), 0 < r →
      muExpect p (fun x => (discreteDeriv f j x) ^ r) = influence f j p := by
    intro j r hr
    unfold influence
    congr 1; funext x
    have hle : f (setCoord x j false) = true → f (setCoord x j true) = true := by
      apply hf; intro i hi
      by_cases hij : i = j
      · subst hij; simp [setCoord]
      · simpa [setCoord, hij] using hi
    unfold discreteDeriv
    cases hF : f (setCoord x j false) <;> cases hT : f (setCoord x j true)
    · simp [boolToReal, Real.zero_rpow hr.ne']
    · simp [boolToReal]
    · exfalso; exact Bool.false_ne_true (hT ▸ hle hF)
    · simp [boolToReal, Real.zero_rpow hr.ne']
  -- Step 1: For every `ρ ∈ (0, 1)`,
  -- `∑_{S ≠ ∅} |S| ρ^{2|S| - 2} f̂(S)² ≤ p(1-p) ∑_j I_j(p)^{2 / (1 + ρ^β)}`.
  have hstep_ρ : ∀ ρ : ℝ, 0 < ρ → ρ < 1 →
      ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin m)),
        (S.card : ℝ) * ρ ^ (2 * S.card - 2) * walshCoeff p (fun x => boolToReal (f x)) S ^ 2 ≤
      p * (1 - p) * ∑ j : Fin m, (influence f j p) ^ (2 / (1 + ρ ^ β)) := by
    intro ρ hρ0 hρ1
    have hr_pos : 0 < 1 + ρ ^ β := by positivity
    -- For each `j`, `p(1-p) * ‖T_ρ (Δ_j f)‖_2^2 = ∑_{S ∋ j} ρ^{2(|S| - 1)} f̂(S)^2`
    have hj_eq : ∀ j : Fin m,
        p * (1 - p) * muExpect p (fun x => noiseOp ρ p (discreteDeriv f j) x ^ 2) =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => j ∈ S),
          ρ ^ (2 * S.card - 2) * walshCoeff p (fun x => boolToReal (f x)) S ^ 2 := by
      intro j
      rw [muExpect_sq_noiseOp hp0 hp1]
      have hterm : ∀ S : Finset (Fin m),
          p * (1 - p) * (ρ ^ (2 * S.card) * walshCoeff p (discreteDeriv f j) S ^ 2) =
          if j ∉ S then ρ ^ (2 * (insert j S).card - 2) *
            walshCoeff p (fun x => boolToReal (f x)) (insert j S) ^ 2 else 0 := by
        intro S
        unfold discreteDeriv
        rw [walshCoeff_discrete_diff hp0 hp1 (fun x => boolToReal (f x)) j S]
        by_cases hj : j ∈ S
        · simp [hj]
        · simp only [hj, ↓reduceIte, not_false_eq_true, div_pow, Real.sq_sqrt hpq.le,
            Finset.card_insert_of_notMem hj]
          have hexp : 2 * (S.card + 1) - 2 = 2 * S.card := by omega
          rw [hexp]; field_simp [hpq.ne']
      rw [Finset.mul_sum]
      simp_rw [hterm]
      rw [← Finset.sum_filter (s := Finset.univ) (p := fun S : Finset (Fin m) => j ∉ S)]
      refine Finset.sum_nbij (fun S => insert j S) ?_ ?_ ?_ ?_
      · intro S _; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, Finset.mem_insert_self j S⟩
      · intro S₁ hS₁ S₂ hS₂ heq
        rw [Finset.mem_coe, Finset.mem_filter] at hS₁ hS₂
        have := congr_arg (fun T => T.erase j) heq
        simpa [Finset.erase_insert hS₁.2, Finset.erase_insert hS₂.2] using this
      · intro T hT
        rw [Finset.mem_coe, Finset.mem_filter] at hT
        refine ⟨T.erase j, ?_, Finset.insert_erase hT.2⟩
        rw [Finset.mem_coe, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, Finset.notMem_erase j T⟩
      · intro _ _; rfl
    have hsum_lhs : ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin m)),
        (S.card : ℝ) * ρ ^ (2 * S.card - 2) * walshCoeff p (fun x => boolToReal (f x)) S ^ 2 =
        ∑ j : Fin m, p * (1 - p) * muExpect p (fun x => noiseOp ρ p (discreteDeriv f j) x ^ 2) := by
      simp_rw [hj_eq, Finset.sum_filter]
      rw [Finset.sum_comm]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset (Fin m)))]
      simp only [Finset.notMem_empty, ↓reduceIte, Finset.sum_const_zero, zero_add]
      apply Finset.sum_congr rfl; intro S _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hfilt : Finset.univ.filter (fun j : Fin m => j ∈ S) = S := by ext j; simp
      rw [hfilt]; ring
    rw [hsum_lhs, Finset.mul_sum]
    apply Finset.sum_le_sum; intro j _
    apply mul_le_mul_of_nonneg_left _ hpq.le
    have hnn : ∀ x, 0 ≤ discreteDeriv f j x := fun x => by
      rcases hΔ_01 j x with h0 | h1 <;> linarith
    have hc := hHC hp0 hp1 hρ0 hρ1 (discreteDeriv f j) hnn
    dsimp only at hc
    rw [hΔ_expect j (1 + ρ ^ β) hr_pos] at hc
    exact hc
  -- Step 2: Elementary pointwise bound for each `j` and `ρ ∈ (0, 1)`:
  -- `2 ρ I_j^{2 / (1 + ρ^β)} ≤ 2 ρ I_j * exp(-(L_j / 2) * (1 - ρ^β))`
  -- Wait: even simpler, integrate `2 ρ` over `[0, 1]`!
  -- `∫_0^1 2 |S| ρ^{2|S| - 1} dρ = 1` for `S ≠ ∅`, while
  -- `∫_0^1 2 ρ I_j^{2 / (1 + ρ^β)} dρ ≤ (4 / (β L_j)) I_j = C_LS(p) * I_j / L_j`!
  have hint_j : ∀ j : Fin m,
      ∫ ρ in (0 : ℝ)..1, 2 * ρ * (influence f j p) ^ (2 / (1 + ρ ^ β)) ≤
        C_LS p * (influence f j p / Real.log (1 / influence f j p)) := by
    intro j
    set I := influence f j p
    have hI0 : 0 < I := (hI j).1
    have hI1 : I < 1 := (hI j).2
    set L := Real.log (1 / I)
    have hL_pos : 0 < L := Real.log_pos ((one_lt_div hI0).mpr hI1)
    -- Pointwise bound on `(0, 1)`: `2 ρ I^{2 / (1 + ρ^β)} ≤ (2 / β) I * β ρ^{β - 1} exp(-(L/2)(1 - ρ^β))`
    have hpt : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1,
        2 * ρ * I ^ (2 / (1 + ρ ^ β)) ≤
          (2 / β) * I * (β * ρ ^ (β - 1) * Real.exp (-(L / 2) * (1 - ρ ^ β))) := by
      intro ρ hρ
      have hρ0 : 0 < ρ := hρ.1
      have hρ1 : ρ < 1 := hρ.2
      have hu_lt1 : ρ ^ β < 1 := Real.rpow_lt_one hρ0.le hρ1 hβ_pos
      have hu_pos : 0 < ρ ^ β := Real.rpow_pos_of_pos hρ0 β
      -- `2 / (1 + u) = 1 + (1 - u) / (1 + u) ≥ 1 + (1 - u) / 2`
      have hexp_ge : 1 + (1 - ρ ^ β) / 2 ≤ 2 / (1 + ρ ^ β) := by
        rw [le_div_iff₀ (by linarith : 0 < 1 + ρ ^ β)]
        nlinarith [sq_nonneg (1 - ρ ^ β)]
      -- Since `0 < I < 1`, `I^{2 / (1 + u)} ≤ I^{1 + (1 - u) / 2} = I * exp(-(L/2)(1 - u))`
      have hIpow : I ^ (2 / (1 + ρ ^ β)) ≤ I * Real.exp (-(L / 2) * (1 - ρ ^ β)) := by
        have h1 : I ^ (2 / (1 + ρ ^ β)) ≤ I ^ (1 + (1 - ρ ^ β) / 2) :=
          Real.rpow_le_rpow_of_exponent_ge hI0 hI1.le hexp_ge
        have h2 : I ^ (1 + (1 - ρ ^ β) / 2) = I * Real.exp (-(L / 2) * (1 - ρ ^ β)) := by
          rw [Real.rpow_add hI0, Real.rpow_one, Real.rpow_def_of_pos hI0]
          have hlogI : Real.log I = -L := by dsimp [L]; rw [one_div, Real.log_inv, neg_neg]
          rw [hlogI]; congr 1; ring
        rwa [h2] at h1
      -- Also `ρ ≤ ρ^{β - 1}` since `ρ ∈ (0, 1)` and `β - 1 ≤ 1` (`β ≤ 2`)!
      have hρ_le : ρ ≤ ρ ^ (β - 1) := by
        calc ρ = ρ ^ (1 : ℝ) := (Real.rpow_one ρ).symm
          _ ≤ ρ ^ (β - 1) := Real.rpow_le_rpow_of_exponent_ge hρ0 hρ1.le (by linarith)
      have hcoef : (2 / β) * I * (β * ρ ^ (β - 1) * Real.exp (-(L / 2) * (1 - ρ ^ β))) =
          2 * ρ ^ (β - 1) * (I * Real.exp (-(L / 2) * (1 - ρ ^ β))) := by
        field_simp [hβ_pos.ne']
      rw [hcoef]
      have hnn : 0 ≤ I * Real.exp (-(L / 2) * (1 - ρ ^ β)) := by positivity
      calc 2 * ρ * I ^ (2 / (1 + ρ ^ β))
          ≤ 2 * ρ * (I * Real.exp (-(L / 2) * (1 - ρ ^ β))) :=
            mul_le_mul_of_nonneg_left hIpow (by linarith)
        _ ≤ 2 * ρ ^ (β - 1) * (I * Real.exp (-(L / 2) * (1 - ρ ^ β))) :=
            mul_le_mul_of_nonneg_right (by linarith) hnn
    -- Exact antiderivative of `β ρ^{β - 1} exp(-(L/2)(1 - ρ^β))` is `(2 / L) exp(-(L/2)(1 - ρ^β))`
    let F : ℝ → ℝ := fun ρ => (2 / β) * I * ((2 / L) * Real.exp (-(L / 2) * (1 - ρ ^ β)))
    have hF_deriv : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt F ((2 / β) * I * (β * ρ ^ (β - 1) * Real.exp (-(L / 2) * (1 - ρ ^ β)))) ρ := by
      intro ρ hρ
      have h1 : HasDerivAt (fun t : ℝ => t ^ β) (β * ρ ^ (β - 1)) ρ :=
        Real.hasDerivAt_rpow_const (Or.inl hρ.1.ne')
      have h2 : HasDerivAt (fun t : ℝ => -(L / 2) * (1 - t ^ β))
          ((L / 2) * (β * ρ ^ (β - 1))) ρ := by
        have hsub : HasDerivAt (fun t : ℝ => 1 - t ^ β) (-(β * ρ ^ (β - 1))) ρ := by
          simpa only [zero_sub] using (hasDerivAt_const ρ (1 : ℝ)).fun_sub h1
        convert hsub.const_mul (-(L / 2)) using 1; ring
      have h3 := (h2.exp.const_mul (2 / L)).const_mul ((2 / β) * I)
      convert h3 using 1
      field_simp [hL_pos.ne']
    -- Apply FTC on `[δ, 1]` for every `δ ∈ (0, 1)` and take `δ → 0+` (or use `integral_mono_on` on `[δ, 1]`)
    have hcont_lhs : ContinuousOn (fun ρ => 2 * ρ * I ^ (2 / (1 + ρ ^ β))) (Set.Icc 0 1) := by
      apply ContinuousOn.mul (continuousOn_const.mul continuousOn_id)
      apply ContinuousOn.rpow continuousOn_const
      · apply ContinuousOn.div continuousOn_const
        · exact continuousOn_const.add (continuousOn_id.rpow_const fun x _ => Or.inr hβ_pos.le)
        · intro x hx; exact ne_of_gt (add_pos_of_pos_of_nonneg one_pos (Real.rpow_nonneg hx.1 β))
      · intro x _; exact Or.inl hI0.ne'
    have hbound_δ : ∀ δ : ℝ, 0 < δ → δ < 1 →
        ∫ ρ in δ..1, 2 * ρ * I ^ (2 / (1 + ρ ^ β)) ≤ C_LS p * (I / L) := by
      intro δ hδ0 hδ1
      have hcont_rhs : ContinuousOn
          (fun ρ => (2 / β) * I * (β * ρ ^ (β - 1) * Real.exp (-(L / 2) * (1 - ρ ^ β))))
          (Set.Icc δ 1) := by
        apply ContinuousOn.mul continuousOn_const
        apply ContinuousOn.mul
        · exact continuousOn_const.mul (continuousOn_id.rpow_const fun x hx =>
            Or.inl (lt_of_lt_of_le hδ0 hx.1).ne')
        · exact Real.continuous_exp.comp_continuousOn
            (continuousOn_const.mul (continuousOn_const.sub
              (continuousOn_id.rpow_const fun x _ => Or.inr hβ_pos.le)))
      have hmono := intervalIntegral.integral_mono_on hδ1.le
        ((hcont_lhs.mono (Set.Icc_subset_Icc hδ0.le le_rfl)).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hδ1.le)
        (hcont_rhs.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hδ1.le)
        (fun ρ hρ => by
          by_cases hρ1 : ρ = 1
          · subst hρ1
            have : (2 / β) * I * (β * (1 : ℝ) ^ (β - 1) * Real.exp (-(L / 2) * (1 - (1 : ℝ) ^ β))) = 2 * I := by
              simp; field_simp [hβ_pos.ne']
            rw [this]; norm_num
          · exact hpt ρ ⟨lt_of_lt_of_le hδ0 hρ.1, lt_of_le_of_ne hρ.2 hρ1⟩)
      have hFTC : ∫ ρ in δ..1, (2 / β) * I * (β * ρ ^ (β - 1) * Real.exp (-(L / 2) * (1 - ρ ^ β))) =
          F 1 - F δ := by
        apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hδ1.le
        · -- `F` continuous on `[δ, 1]`
          apply ContinuousOn.mul continuousOn_const
          apply ContinuousOn.mul continuousOn_const
          exact Real.continuous_exp.comp_continuousOn
            (continuousOn_const.mul (continuousOn_const.sub
              (continuousOn_id.rpow_const fun x _ => Or.inr hβ_pos.le)))
        · intro ρ hρ; exact hF_deriv ρ ⟨lt_trans hδ0 hρ.1, hρ.2⟩
        · exact hcont_rhs.intervalIntegrable_of_Icc hδ1.le
      rw [hFTC] at hmono
      have hF1 : F 1 = C_LS p * (I / L) := by
        dsimp [F, β]; simp; field_simp [hC_pos.ne', hL_pos.ne']; ring
      have hFδ_nn : 0 ≤ F δ := by dsimp [F]; positivity
      linarith
    -- Take `δ → 0+`: `∫_δ^1 → ∫_0^1` by continuity of `δ ↦ ∫_δ^1`!
    have hlim : Filter.Tendsto (fun δ : ℝ => ∫ ρ in δ..1, 2 * ρ * I ^ (2 / (1 + ρ ^ β)))
        (𝓝[Set.Ioo (0 : ℝ) 1] 0) (𝓝 (∫ ρ in (0 : ℝ)..1, 2 * ρ * I ^ (2 / (1 + ρ ^ β)))) := by
      have hintOn : MeasureTheory.IntegrableOn (fun ρ => 2 * ρ * I ^ (2 / (1 + ρ ^ β)))
          (Set.uIcc (0 : ℝ) 1) MeasureTheory.volume := by
        rw [Set.uIcc_of_le zero_le_one]; exact hcont_lhs.integrableOn_Icc
      have hc := intervalIntegral.continuousOn_primitive_interval_left hintOn
      have hca := hc (0 : ℝ) (Set.left_mem_Icc.mpr zero_le_one)
      exact hca.tendsto.mono_left (nhdsWithin_mono 0 fun x hx => ⟨hx.1.le, hx.2.le⟩)
    have hnebot : (𝓝[Set.Ioo (0 : ℝ) 1] (0 : ℝ)).NeBot := by
      rw [nhdsWithin_neBot]
      intro s hs
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
      refine ⟨min (ε / 2) (1 / 2), hball ?_, ?_, ?_⟩
      · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      · exact lt_min (by positivity) (by norm_num)
      · exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    exact le_of_tendsto hlim
      (Filter.eventually_of_mem (self_mem_nhdsWithin (s := Set.Ioo (0 : ℝ) 1)) fun δ hδ => hbound_δ δ hδ.1 hδ.2)
  -- Step 3: Integrate `2 ρ` times `hstep_ρ` over `ρ ∈ [0, 1]`!
  have hcont_rhs_sum : ∀ j : Fin m,
      ContinuousOn (fun ρ : ℝ => 2 * ρ * (influence f j p) ^ (2 / (1 + ρ ^ β))) (Set.Icc 0 1) := by
    intro j
    apply ContinuousOn.mul (continuousOn_const.mul continuousOn_id)
    apply ContinuousOn.rpow continuousOn_const
    · apply ContinuousOn.div continuousOn_const
      · exact continuousOn_const.add (continuousOn_id.rpow_const fun x _ => Or.inr hβ_pos.le)
      · intro x hx; exact ne_of_gt (add_pos_of_pos_of_nonneg one_pos (Real.rpow_nonneg hx.1 β))
    · intro x _; exact Or.inl (hI j).1.ne'
  have hcont_lhs_term : ∀ S : Finset (Fin m),
      ContinuousOn (fun ρ : ℝ => 2 * ρ * ((S.card : ℝ) * ρ ^ (2 * S.card - 2) *
        walshCoeff p (fun x => boolToReal (f x)) S ^ 2)) (Set.Icc 0 1) := by
    intro S
    exact ((continuousOn_const.mul continuousOn_id).mul
      ((continuousOn_const.mul (continuousOn_id.pow _)).mul continuousOn_const))
  have hint_lhs : ∫ ρ in (0 : ℝ)..1,
      ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin m)),
        2 * ρ * ((S.card : ℝ) * ρ ^ (2 * S.card - 2) *
          walshCoeff p (fun x => boolToReal (f x)) S ^ 2) =
      muVar p (fun x => boolToReal (f x)) := by
    rw [integral_finset_sum_Icc _ _ (fun S _ => (hcont_lhs_term S).intervalIntegrable_of_Icc zero_le_one),
        walsh_variance hp0 hp1]
    apply Finset.sum_congr rfl; intro S hS
    have hcard_pos : 1 ≤ S.card := Finset.one_le_card.mpr
      (Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hS))
    have hpow_eq : ∀ ρ : ℝ, 2 * ρ * ((S.card : ℝ) * ρ ^ (2 * S.card - 2) *
        walshCoeff p (fun x => boolToReal (f x)) S ^ 2) =
        ((2 * S.card : ℝ) * ρ ^ (2 * S.card - 1)) *
          walshCoeff p (fun x => boolToReal (f x)) S ^ 2 := by
      intro ρ
      have hexp : (2 * S.card - 2) + 1 = 2 * S.card - 1 := by omega
      calc 2 * ρ * ((S.card : ℝ) * ρ ^ (2 * S.card - 2) * walshCoeff p (fun x => boolToReal (f x)) S ^ 2)
          = (2 * (S.card : ℝ)) * (ρ ^ (2 * S.card - 2) * ρ) * walshCoeff p (fun x => boolToReal (f x)) S ^ 2 := by ring
        _ = ((2 * S.card : ℝ) * ρ ^ (2 * S.card - 1)) * walshCoeff p (fun x => boolToReal (f x)) S ^ 2 := by
            rw [← pow_succ, hexp]
    simp_rw [hpow_eq]
    rw [intervalIntegral.integral_mul_const]
    have hFTC : ∫ ρ in (0 : ℝ)..1, (2 * S.card : ℝ) * ρ ^ (2 * S.card - 1) = 1 := by
      have hderiv : ∀ ρ ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ => t ^ (2 * S.card)) ((2 * S.card : ℝ) * ρ ^ (2 * S.card - 1)) ρ := by
        intro ρ _
        have h := hasDerivAt_pow (2 * S.card) ρ
        push_cast at h ⊢; exact h
      have hcont : ContinuousOn (fun ρ : ℝ => (2 * S.card : ℝ) * ρ ^ (2 * S.card - 1)) (Set.Icc 0 1) :=
        continuousOn_const.mul (continuousOn_id.pow _)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable_of_Icc zero_le_one)]
      have hne0 : 2 * S.card ≠ 0 := by omega
      simp [zero_pow hne0]
    rw [hFTC, one_mul]
  have hint_rhs : ∫ ρ in (0 : ℝ)..1,
      p * (1 - p) * ∑ j : Fin m, 2 * ρ * (influence f j p) ^ (2 / (1 + ρ ^ β)) =
      p * (1 - p) * ∑ j : Fin m, ∫ ρ in (0 : ℝ)..1, 2 * ρ * (influence f j p) ^ (2 / (1 + ρ ^ β)) := by
    rw [intervalIntegral.integral_const_mul,
        integral_finset_sum_Icc _ _ (fun j _ => (hcont_rhs_sum j).intervalIntegrable_of_Icc zero_le_one)]
  have hmono_int : ∫ ρ in (0 : ℝ)..1,
        ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin m)),
          2 * ρ * ((S.card : ℝ) * ρ ^ (2 * S.card - 2) *
            walshCoeff p (fun x => boolToReal (f x)) S ^ 2) ≤
      ∫ ρ in (0 : ℝ)..1,
        p * (1 - p) * ∑ j : Fin m, 2 * ρ * (influence f j p) ^ (2 / (1 + ρ ^ β)) := by
    apply intervalIntegral.integral_mono_on zero_le_one
    · exact (continuousOn_finset_sum_Icc _ _ fun S _ => hcont_lhs_term S).intervalIntegrable_of_Icc zero_le_one
    · exact (continuousOn_const.mul (continuousOn_finset_sum_Icc _ _ fun j _ => hcont_rhs_sum j)).intervalIntegrable_of_Icc zero_le_one
    · intro ρ hρ
      by_cases hρ0 : ρ = 0
      · subst hρ0; simp
      · by_cases hρ1 : ρ = 1
        · subst hρ1
          have hcL : ContinuousOn (fun t : ℝ => ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin m)),
              2 * t * ((S.card : ℝ) * t ^ (2 * S.card - 2) *
                walshCoeff p (fun x => boolToReal (f x)) S ^ 2)) (Set.Icc 0 1) :=
            continuousOn_finset_sum_Icc _ _ fun S _ => hcont_lhs_term S
          have hcR : ContinuousOn (fun t : ℝ => p * (1 - p) *
              ∑ j : Fin m, 2 * t * (influence f j p) ^ (2 / (1 + t ^ β))) (Set.Icc 0 1) :=
            continuousOn_const.mul (continuousOn_finset_sum_Icc Finset.univ _ fun j _ => hcont_rhs_sum j)
          have htL : Filter.Tendsto (fun t : ℝ => ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin m)),
              2 * t * ((S.card : ℝ) * t ^ (2 * S.card - 2) *
                walshCoeff p (fun x => boolToReal (f x)) S ^ 2))
              (𝓝[Set.Ioo (0 : ℝ) 1] 1)
              (𝓝 (∑ S ∈ Finset.univ.erase (∅ : Finset (Fin m)),
                2 * 1 * ((S.card : ℝ) * (1 : ℝ) ^ (2 * S.card - 2) *
                  walshCoeff p (fun x => boolToReal (f x)) S ^ 2))) :=
            (hcL 1 (Set.right_mem_Icc.mpr zero_le_one)).tendsto.mono_left
              (nhdsWithin_mono 1 fun x hx => ⟨hx.1.le, hx.2.le⟩)
          have htR : Filter.Tendsto (fun t : ℝ => p * (1 - p) *
              ∑ j : Fin m, 2 * t * (influence f j p) ^ (2 / (1 + t ^ β)))
              (𝓝[Set.Ioo (0 : ℝ) 1] 1)
              (𝓝 (p * (1 - p) * ∑ j : Fin m, 2 * 1 * (influence f j p) ^ (2 / (1 + (1 : ℝ) ^ β)))) :=
            (hcR 1 (Set.right_mem_Icc.mpr zero_le_one)).tendsto.mono_left
              (nhdsWithin_mono 1 fun x hx => ⟨hx.1.le, hx.2.le⟩)
          have hnebot1 : (𝓝[Set.Ioo (0 : ℝ) 1] (1 : ℝ)).NeBot := by
            rw [nhdsWithin_neBot]; intro s hs
            obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
            refine ⟨1 - min (ε / 2) (1 / 2), hball ?_, ?_, ?_⟩
            · rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg,
                  abs_of_pos (lt_min (by positivity) (by norm_num))]
              exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
            · linarith [min_le_right (ε / 2) (1 / 2)]
            · linarith [lt_min (half_pos hε) (by norm_num : (0 : ℝ) < 1 / 2)]
          exact le_of_tendsto_of_tendsto htL htR
            (Filter.eventually_of_mem (self_mem_nhdsWithin (s := Set.Ioo (0 : ℝ) 1)) fun t ht => by
              dsimp only
              rw [← Finset.mul_sum]
              have h := mul_le_mul_of_nonneg_left (hstep_ρ t ht.1 ht.2) (by linarith [ht.1] : 0 ≤ 2 * t)
              calc 2 * t * ∑ S ∈ Finset.univ.erase ∅,
                      (S.card : ℝ) * t ^ (2 * S.card - 2) * walshCoeff p (fun x => boolToReal (f x)) S ^ 2
                  ≤ 2 * t * (p * (1 - p) * ∑ j : Fin m, (influence f j p) ^ (2 / (1 + t ^ β))) := h
                _ = p * (1 - p) * ∑ j : Fin m, 2 * t * (influence f j p) ^ (2 / (1 + t ^ β)) := by
                    rw [← Finset.mul_sum]; ring)
        · have hρ_pos : 0 < ρ := lt_of_le_of_ne hρ.1 (Ne.symm hρ0)
          have hρ_lt1 : ρ < 1 := lt_of_le_of_ne hρ.2 hρ1
          rw [← Finset.mul_sum]
          have h := mul_le_mul_of_nonneg_left (hstep_ρ ρ hρ_pos hρ_lt1) (by linarith : 0 ≤ 2 * ρ)
          calc 2 * ρ * ∑ S ∈ Finset.univ.erase ∅,
                  (S.card : ℝ) * ρ ^ (2 * S.card - 2) * walshCoeff p (fun x => boolToReal (f x)) S ^ 2
              ≤ 2 * ρ * (p * (1 - p) * ∑ j : Fin m, (influence f j p) ^ (2 / (1 + ρ ^ β))) := h
            _ = p * (1 - p) * ∑ j : Fin m, 2 * ρ * (influence f j p) ^ (2 / (1 + ρ ^ β)) := by
                rw [← Finset.mul_sum]; ring
  rw [hint_lhs, hint_rhs] at hmono_int
  calc muVar p (fun x => boolToReal (f x))
      ≤ p * (1 - p) * ∑ j : Fin m, ∫ ρ in (0 : ℝ)..1, 2 * ρ * (influence f j p) ^ (2 / (1 + ρ ^ β)) := hmono_int
    _ ≤ p * (1 - p) * ∑ j : Fin m, C_LS p * (influence f j p / Real.log (1 / influence f j p)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hint_j j) hpq.le
    _ = p * (1 - p) * C_LS p * ∑ j : Fin m, influence f j p / Real.log (1 / influence f j p) := by
        rw [← Finset.mul_sum]; ring

/-! ## 3. Theorem 3(2) & 3(3): BCH Cyclotomic Bound and 2-Transitive Square-Root Bound -/

/-- **Theorem 3(2)** (`thm:tau_upgrade`, Part 2): Cyclotomic-coset dimension bound for extended
primitive narrow-sense BCH codes: the union of `2`-cyclotomic cosets of `{1, ..., δ - 1}`
modulo `2^m - 1` has cardinality at most `m * ((δ + 1) / 2)` (since only odd `j` give new cosets
and each coset has size `≤ m`). -/
theorem ext_bch_cyclotomic_coset_bound {m δ : ℕ} (hm : 2 ≤ m) (hδ : 1 ≤ δ) :
    let T := (Finset.Ico 1 (2 ^ m - 1)).filter fun j => cyclotomicMin m (by omega) j ≤ δ - 1
    T.card ≤ m * (δ / 2) := by
  intro T
  have hm0 : 0 < m := by omega
  have h2m_sub : 0 < 2 ^ m - 1 := by
    have : 2 ≤ 2 ^ m := Nat.le_self_pow (by omega) 2; omega
  -- Every `j ∈ T` has `r = cyclotomicMin m hm0 j ≤ δ - 1` and `j = cyclicRot m a r` for some `a : Fin m`.
  -- Moreover, `r` is odd (if `r` is even and `r > 0`, then `r / 2` is in the same coset with `r / 2 < r`!).
  -- Wait: for `j ∈ Ico 1 (2^m - 1)`, `cyclotomicMin m hm0 j ≥ 1` and is odd!
  let oddSet := (Finset.range (δ / 2)).image fun k => 2 * k + 1
  have hsub : T ⊆ (oddSet ×ˢ (Finset.univ : Finset (Fin m))).image
      (fun p => cyclicRot m p.2.1 p.1) := by
    intro j hj
    rw [Finset.mem_filter, Finset.mem_Ico] at hj
    obtain ⟨⟨hj1, hj_lt⟩, hmin_le⟩ := hj
    -- Pick `a : Fin m` attaining `r = cyclotomicMin m hm0 j = cyclicRot m a.1 j`.
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_inf'
      ⟨⟨0, hm0⟩, Finset.mem_univ _⟩ (fun a : Fin m => cyclicRot m a.1 j)
    set r := cyclotomicMin m hm0 j
    have hr_eq : r = cyclicRot m a.1 j := ha
    -- `r ≠ 0` since `2^m - 1` is odd and `1 ≤ j < 2^m - 1`.
    have hr_ne0 : r ≠ 0 := by
      intro hr0
      rw [hr0] at hr_eq
      have hdvd : (2 ^ m - 1) ∣ 2 ^ a.1 * j := Nat.dvd_of_mod_eq_zero hr_eq.symm
      have hcop : Nat.Coprime (2 ^ m - 1) (2 ^ a.1) := by
        apply Nat.Coprime.pow_right
        rw [Nat.coprime_two_right, Nat.odd_iff]
        have : 2 ^ m % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 2 (by omega))
        omega
      have hdvd_j : (2 ^ m - 1) ∣ j := hcop.dvd_of_dvd_mul_left hdvd
      have hle := Nat.le_of_dvd (by omega) hdvd_j
      omega
    -- `r` is odd: if `r = 2 * s`, then `cyclicRot m ((a + m - 1) % m) j = s < r`, contradicting minimality!
    have hr_odd : r % 2 = 1 := by
      by_contra heven
      have hr2 : 2 ∣ r := Nat.dvd_of_mod_eq_zero (by omega)
      obtain ⟨s, hs⟩ := hr2
      have hs_lt : s < r := by omega
      -- `cyclicRot m ((a.1 + m - 1) % m) j = s`
      let b : Fin m := ⟨(a.1 + m - 1) % m, Nat.mod_lt _ hm0⟩
      have hrot_b : cyclicRot m b.1 j = s := by
        have h2m_mod : 2 ^ m ≡ 1 [MOD (2 ^ m - 1)] := by
          rw [Nat.ModEq, Nat.mod_eq_sub_mod (by omega : 2 ^ m - 1 ≤ 2 ^ m),
              show 2 ^ m - (2 ^ m - 1) = 1 by omega]
        -- `2 * cyclicRot m b.1 j ≡ 2 * s [MOD 2^m - 1]`
        have h2mul : 2 * cyclicRot m b.1 j ≡ 2 * s [MOD (2 ^ m - 1)] := by
          unfold cyclicRot
          calc 2 * (2 ^ b.1 * j % (2 ^ m - 1))
              ≡ 2 * (2 ^ b.1 * j) [MOD (2 ^ m - 1)] :=
                Nat.ModEq.mul_left 2 (Nat.mod_modEq _ _)
            _ = 2 ^ (b.1 + 1) * j := by rw [pow_succ', mul_assoc]
            _ ≡ 2 ^ a.1 * j [MOD (2 ^ m - 1)] := by
                apply Nat.ModEq.mul_right j
                -- `b.1 + 1 = a.1` if `a.1 ≥ 1`, else `b.1 + 1 = m` and `a.1 = 0`!
                by_cases ha0 : a.1 = 0
                · have hb1 : b.1 + 1 = m := by
                    dsimp [b]; rw [ha0, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
                  rw [hb1, ha0, pow_zero]; exact h2m_mod
                · have hb1 : b.1 + 1 = a.1 := by
                    dsimp [b]
                    have : a.1 + m - 1 = (a.1 - 1) + m := by omega
                    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
                  rw [hb1]
            _ ≡ r [MOD (2 ^ m - 1)] := by rw [hr_eq]; exact (Nat.mod_modEq _ _).symm
            _ = 2 * s := hs
        have hcop : Nat.Coprime 2 (2 ^ m - 1) := by
          rw [Nat.coprime_two_left, Nat.odd_iff]
          have : 2 ^ m % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 2 (by omega))
          omega
        have hmod' := Nat.ModEq.cancel_left_of_coprime hcop.symm h2mul
        have hr_lt : r < 2 ^ m - 1 := by rw [hr_eq]; exact Nat.mod_lt _ h2m_sub
        have hlt_b : cyclicRot m b.1 j < 2 ^ m - 1 := Nat.mod_lt _ h2m_sub
        rw [Nat.ModEq, Nat.mod_eq_of_lt hlt_b, Nat.mod_eq_of_lt (by omega : s < 2 ^ m - 1)] at hmod'
        exact hmod'
      have hle_b : r ≤ cyclicRot m b.1 j := Finset.inf'_le _ (Finset.mem_univ b)
      omega
    -- `r ∈ oddSet` and `j = cyclicRot m ((m - a.1) % m) r`!
    rw [Finset.mem_image]
    let c : Fin m := ⟨(m - a.1) % m, Nat.mod_lt _ hm0⟩
    refine ⟨(r, c), Finset.mem_product.mpr ⟨?_, Finset.mem_univ c⟩, ?_⟩
    · rw [Finset.mem_image]
      exact ⟨r / 2, Finset.mem_range.mpr (by omega), by omega⟩
    · -- `cyclicRot m c.1 r = j`
      have h2m_mod : 2 ^ m ≡ 1 [MOD (2 ^ m - 1)] := by
        rw [Nat.ModEq, Nat.mod_eq_sub_mod (by omega : 2 ^ m - 1 ≤ 2 ^ m),
            show 2 ^ m - (2 ^ m - 1) = 1 by omega]
      have hmod : 2 ^ c.1 * r ≡ j [MOD (2 ^ m - 1)] := by
        calc 2 ^ c.1 * r
            ≡ 2 ^ c.1 * (2 ^ a.1 * j) [MOD (2 ^ m - 1)] := by
              rw [hr_eq]; exact Nat.ModEq.mul_left _ (Nat.mod_modEq _ _)
          _ = 2 ^ (c.1 + a.1) * j := by rw [← mul_assoc, ← pow_add]
          _ ≡ 1 * j [MOD (2 ^ m - 1)] := by
              apply Nat.ModEq.mul_right j
              by_cases ha0 : a.1 = 0
              · have hc0 : c.1 = 0 := by dsimp [c]; rw [ha0, Nat.sub_zero, Nat.mod_self]
                rw [hc0, ha0]; rfl
              · have hca : c.1 + a.1 = m := by
                  dsimp [c]; rw [Nat.mod_eq_of_lt (by omega)]; omega
                rw [hca]; exact h2m_mod
          _ = j := one_mul j
      unfold cyclicRot
      rw [Nat.ModEq, Nat.mod_eq_of_lt hj_lt] at hmod
      exact hmod
  calc T.card
      ≤ ((oddSet ×ˢ (Finset.univ : Finset (Fin m))).image (fun p => cyclicRot m p.2.1 p.1)).card :=
        Finset.card_le_card hsub
    _ ≤ (oddSet ×ˢ (Finset.univ : Finset (Fin m))).card := Finset.card_image_le
    _ = oddSet.card * m := by rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    _ ≤ (δ / 2) * m := by
        apply Nat.mul_le_mul_right
        exact le_trans Finset.card_image_le (by simp)
    _ = m * (δ / 2) := mul_comm _ _

/-- **Theorem 3(3)** (`thm:tau_upgrade`, Part 3): Square-root minimum-distance bound for any
doubly transitive binary linear code:
`(d(C) - 1) * (d(C⊥) - 1) ≥ n - 1` whenever `C ≠ ⊥` and `C⊥ ≠ ⊥`. -/
theorem doubly_transitive_sqrt_bound {n : ℕ} (hn : 2 ≤ n) (C : BinaryLinearCode n)
    (hDT : IsDoublyTransitiveCode C) (hC : C ≠ ⊥) (hCdual : dualCode C ≠ ⊥) :
    n - 1 ≤ (minDist C - 1) * (minDist (dualCode C) - 1) := by
  -- Pick minimum-weight nonzero codewords `c ∈ C` and `c' ∈ dualCode C`.
  have hS_ne : { d : ℕ | ∃ c ∈ C, c ≠ 0 ∧ wt c = d }.Nonempty := by
    obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
    exact ⟨wt c, c, hc, hc0, rfl⟩
  have hS'_ne : { d : ℕ | ∃ c' ∈ dualCode C, c' ≠ 0 ∧ wt c' = d }.Nonempty := by
    obtain ⟨c', hc', hc'0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hCdual
    exact ⟨wt c', c', hc', hc'0, rfl⟩
  obtain ⟨c₀, hc₀_mem, hc₀_ne, hc₀_wt⟩ := Nat.sInf_mem hS_ne
  obtain ⟨c₀', hc₀'_mem, hc₀'_ne, hc₀'_wt⟩ := Nat.sInf_mem hS'_ne
  -- By transitivity, move a coordinate in `supp c₀` to `0 : Fin n`.
  let h0 : Fin n := ⟨0, by omega⟩
  have hsupp_ne : (supp c₀).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hc₀_ne; funext i
    by_contra hi
    have : i ∈ supp c₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    rw [hemp] at this; exact Finset.notMem_empty i this
  obtain ⟨i₀, hi₀⟩ := hsupp_ne
  have hT : IsTransitivePerm (AutCode C) := by
    intro a b
    by_cases hab : a = b
    · subst hab; exact ⟨1, (AutCode C).one_mem, rfl⟩
    · obtain ⟨π, hπ, h1, _⟩ := hDT a b b a hab (Ne.symm hab)
      exact ⟨π, hπ, h1⟩
  obtain ⟨π₀, hπ₀, hπ₀i⟩ := hT i₀ h0
  let c := permAct π₀ c₀
  have hc_mem : c ∈ C := hπ₀ c₀ hc₀_mem
  have hc_wt : wt c = minDist C := by
    unfold minDist; rw [← hc₀_wt]; unfold wt supp
    refine Finset.card_bij (fun i _ => π₀.symm i) ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and, c, permAct] at hi ⊢; exact hi
    · intro a _ b _ h; exact π₀.symm.injective h
    · intro j hj; refine ⟨π₀ j, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, c, permAct] at hj ⊢; simpa using hj
  have h0_in_c : h0 ∈ supp c := by
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, c, permAct]
    rw [← hπ₀i, Equiv.symm_apply_apply]
    exact (Finset.mem_filter.mp hi₀).2
  -- `Aut(C)` preserves `dualCode C` as well!
  have hAut_dual : ∀ π ∈ AutCode C, ∀ u ∈ dualCode C, permAct π u ∈ dualCode C := by
    intro π hπ u hu v hv
    have hv' : permAct π⁻¹ v ∈ C := (AutCode C).inv_mem hπ v hv
    have hdot := hu (permAct π⁻¹ v) hv'
    unfold dotF2 permAct at hdot ⊢
    rw [← Equiv.sum_comp π (fun i => u (π.symm i) * v i)]
    simpa [Equiv.Perm.inv_def] using hdot
  -- Count pairs `(π, j)` with `π ∈ Aut(C)`, `h0 ∈ supp (permAct π c₀')`, `j ∈ (supp c \ {h0}) ∩ (supp (permAct π c₀') \ {h0})`.
  let G : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter fun π => π ∈ AutCode C
  let G₀ := G.filter fun π => h0 ∈ supp (permAct π c₀')
  -- 1. Lower bound: for every `π ∈ G₀`, orthogonality `dotF2 (permAct π c₀') c = 0` and `h0 ∈ supp ∩ supp`
  --    forces `((supp c).erase h0 ∩ (supp (permAct π c₀')).erase h0).card ≥ 1`!
  have hlow : G₀.card ≤ ∑ π ∈ G₀, ((supp c).erase h0 ∩ (supp (permAct π c₀')).erase h0).card := by
    calc G₀.card = ∑ _π ∈ G₀, 1 := by simp
      _ ≤ ∑ π ∈ G₀, ((supp c).erase h0 ∩ (supp (permAct π c₀')).erase h0).card := by
        apply Finset.sum_le_sum; intro π hπ
        rw [Finset.mem_filter] at hπ
        have hπG : π ∈ AutCode C := (Finset.mem_filter.mp hπ.1).2
        have hdot : dotF2 (permAct π c₀') c = 0 := hAut_dual π hπG c₀' hc₀'_mem c hc_mem
        have h0_in_u : h0 ∈ supp (permAct π c₀') := hπ.2
        -- If intersection outside `h0` were empty, then `dotF2 = 1`, contradiction!
        apply Nat.one_le_iff_ne_zero.mpr
        intro hcard0
        rw [Finset.card_eq_zero] at hcard0
        have hsum1 : dotF2 (permAct π c₀') c = 1 := by
          unfold dotF2
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ h0)]
          have h0_prod : permAct π c₀' h0 * c h0 = 1 := by
            have h1 : permAct π c₀' h0 ≠ 0 := (Finset.mem_filter.mp h0_in_u).2
            have h2 : c h0 ≠ 0 := (Finset.mem_filter.mp h0_in_c).2
            have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
            rcases h01 (permAct π c₀' h0) with ha | ha
            · exact absurd ha h1
            · rcases h01 (c h0) with hb | hb
              · exact absurd hb h2
              · rw [ha, hb, mul_one]
          have hrest : ∑ i ∈ Finset.univ.erase h0, permAct π c₀' i * c i = 0 := by
            apply Finset.sum_eq_zero; intro i hi
            by_cases hci : c i = 0
            · simp [hci]
            · by_cases hui : permAct π c₀' i = 0
              · simp [hui]
              · exfalso
                have hmem : i ∈ (supp c).erase h0 ∩ (supp (permAct π c₀')).erase h0 := by
                  rw [Finset.mem_inter, Finset.mem_erase, Finset.mem_erase]
                  exact ⟨⟨Finset.ne_of_mem_erase hi, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci⟩⟩,
                         ⟨Finset.ne_of_mem_erase hi, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hui⟩⟩⟩
                rw [hcard0] at hmem; exact Finset.notMem_empty i hmem
          rw [h0_prod, hrest, add_zero]
        rw [hsum1] at hdot
        exact absurd hdot (by decide)
  -- 2. Exact evaluation of the double sum by `2`-transitivity:
  -- For any `j ≠ h0`, `#{π ∈ G₀ : j ∈ supp (permAct π c₀')} = G₀.card * (wt c₀' - 1) / (n - 1)`.
  have hfiber_eq : ∀ j₁ j₂ : Fin n, j₁ ≠ h0 → j₂ ≠ h0 →
      (G₀.filter fun π => j₁ ∈ supp (permAct π c₀')).card =
      (G₀.filter fun π => j₂ ∈ supp (permAct π c₀')).card := by
    intro j₁ j₂ hj₁ hj₂
    obtain ⟨σ, hσ, hσ0, hσj⟩ := hDT h0 j₁ h0 j₂ (Ne.symm hj₁) (Ne.symm hj₂)
    refine Finset.card_bij (fun π _ => σ * π) ?_ ?_ ?_
    · intro π hπ
      rw [Finset.mem_filter] at hπ ⊢
      obtain ⟨hπG0, hj1_mem⟩ := hπ
      rw [Finset.mem_filter] at hπG0 ⊢
      obtain ⟨hπG, h0_mem⟩ := hπG0
      have hπA : π ∈ AutCode C := (Finset.mem_filter.mp hπG).2
      refine ⟨⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (AutCode C).mul_mem hσ hπA⟩, ?_⟩, ?_⟩
      · rw [supp, Finset.mem_filter] at h0_mem ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [permAct_mul, permAct]
        have hσ0' : σ.symm h0 = h0 := by conv_lhs => rw [← hσ0]; exact Equiv.symm_apply_apply σ h0
        rw [hσ0']; exact h0_mem.2
      · rw [supp, Finset.mem_filter] at hj1_mem ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [permAct_mul, permAct]
        have hσj' : σ.symm j₂ = j₁ := by rw [← hσj, Equiv.symm_apply_apply]
        rw [hσj']; exact hj1_mem.2
    · intro π₁ _ π₂ _ h; exact mul_left_cancel h
    · intro τ hτ
      rw [Finset.mem_filter] at hτ
      obtain ⟨hτG0, hj2_mem⟩ := hτ
      rw [Finset.mem_filter] at hτG0
      obtain ⟨hτG, h0_mem⟩ := hτG0
      have hτA : τ ∈ AutCode C := (Finset.mem_filter.mp hτG).2
      refine ⟨σ⁻¹ * τ, ?_, by simp⟩
      rw [Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (AutCode C).mul_mem ((AutCode C).inv_mem hσ) hτA⟩, ?_⟩, ?_⟩
      · rw [supp, Finset.mem_filter] at h0_mem ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [permAct_mul, permAct]; simp only [Equiv.Perm.inv_def, Equiv.symm_symm, hσ0]; exact h0_mem.2
      · rw [supp, Finset.mem_filter] at hj2_mem ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [permAct_mul, permAct]; simp only [Equiv.Perm.inv_def, Equiv.symm_symm, hσj]; exact hj2_mem.2
  -- Sum over all `j ∈ Finset.univ.erase h0`:
  -- `∑ j ≠ h0, #{π ∈ G₀ : j ∈ supp (permAct π c₀')} = ∑ π ∈ G₀, (wt (permAct π c₀') - 1) = G₀.card * (minDist (dualCode C) - 1)`.
  have hwt_perm : ∀ π : Equiv.Perm (Fin n), wt (permAct π c₀') = minDist (dualCode C) := by
    intro π
    unfold minDist; rw [← hc₀'_wt]; unfold wt supp
    refine Finset.card_bij (fun i _ => π.symm i) ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_filter] at hi ⊢
      exact ⟨Finset.mem_univ _, hi.2⟩
    · intro a _ b _ h; exact π.symm.injective h
    · intro j hj
      rw [Finset.mem_filter] at hj
      refine ⟨π j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
      unfold permAct; simpa using hj.2
  have hsum_all : ∑ j ∈ Finset.univ.erase h0, (G₀.filter fun π => j ∈ supp (permAct π c₀')).card =
      G₀.card * (minDist (dualCode C) - 1) := by
    have hswap : ∑ j ∈ Finset.univ.erase h0, (G₀.filter fun π => j ∈ supp (permAct π c₀')).card =
        ∑ π ∈ G₀, ((supp (permAct π c₀')).erase h0).card := by
      simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter (s := G₀)]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro π _
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      have hset : (Finset.univ.erase h0).filter (fun j => j ∈ supp (permAct π c₀')) =
          (supp (permAct π c₀')).erase h0 := by ext j; simp [and_comm]
      rw [hset, Finset.card_eq_sum_ones]
    rw [hswap]
    have heach : ∀ π ∈ G₀, ((supp (permAct π c₀')).erase h0).card = minDist (dualCode C) - 1 := by
      intro π hπ
      have h0_in := (Finset.mem_filter.mp hπ).2
      rw [Finset.card_erase_of_mem h0_in]
      exact congr_arg (· - 1) (hwt_perm π)
    rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul]
  -- Pick any `j₀ ≠ h0` (exists since `n ≥ 2`).
  let j₀ : Fin n := ⟨1, by omega⟩
  have hj₀_ne : j₀ ≠ h0 := by intro h; have := congr_arg Fin.val h; dsimp [j₀, h0] at this; omega
  set M := (G₀.filter fun π => j₀ ∈ supp (permAct π c₀')).card
  have hM_mul : (n - 1) * M = G₀.card * (minDist (dualCode C) - 1) := by
    have hconst : ∑ j ∈ Finset.univ.erase h0, (G₀.filter fun π => j ∈ supp (permAct π c₀')).card =
        (Finset.univ.erase h0).card * M := by
      rw [Finset.sum_congr rfl fun j hj => hfiber_eq j j₀ (Finset.ne_of_mem_erase hj) hj₀_ne,
          Finset.sum_const, smul_eq_mul]
    rw [Finset.card_erase_of_mem (Finset.mem_univ h0), Finset.card_univ, Fintype.card_fin] at hconst
    linarith [hsum_all, hconst]
  -- Also `∑ π ∈ G₀, ((supp c).erase h0 ∩ (supp (permAct π c₀')).erase h0).card = (minDist C - 1) * M`!
  have hdouble : ∑ π ∈ G₀, ((supp c).erase h0 ∩ (supp (permAct π c₀')).erase h0).card =
      (minDist C - 1) * M := by
    have hswap : ∑ π ∈ G₀, ((supp c).erase h0 ∩ (supp (permAct π c₀')).erase h0).card =
        ∑ j ∈ (supp c).erase h0, (G₀.filter fun π => j ∈ supp (permAct π c₀')).card := by
      have h1 : ∀ π ∈ G₀, ((supp c).erase h0 ∩ (supp (permAct π c₀')).erase h0).card =
          ∑ j ∈ (supp c).erase h0, if j ∈ supp (permAct π c₀') then 1 else 0 := by
        intro π _
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        congr 1; ext j; simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_filter]
        tauto
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      rw [Finset.card_eq_sum_ones, Finset.sum_filter (s := G₀)]
    rw [hswap]
    rw [Finset.sum_congr rfl fun j hj => hfiber_eq j j₀ (Finset.ne_of_mem_erase hj) hj₀_ne,
        Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem h0_in_c]
    exact congr_arg (· * M) (congr_arg (· - 1) hc_wt)
  -- Finally, `G₀.card > 0` (since `c₀' ≠ 0` and `Aut(C)` is transitive!), so multiplying
  -- `G₀.card ≤ (minDist C - 1) * M` by `n - 1` gives `G₀.card * (n - 1) ≤ G₀.card * (minDist C - 1) * (minDist (dualCode C) - 1)`!
  have hG0_pos : 0 < G₀.card := by
    have hsupp'_ne : (supp c₀').Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      apply hc₀'_ne; funext i; by_contra hi
      have : i ∈ supp c₀' := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      rw [hemp] at this; exact Finset.notMem_empty i this
    obtain ⟨k₀, hk₀⟩ := hsupp'_ne
    obtain ⟨π, hπ, hπk⟩ := hT k₀ h0
    apply Finset.card_pos.mpr
    refine ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ⟩, ?_⟩⟩
    rw [supp, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    unfold permAct; rw [← hπk, Equiv.symm_apply_apply]
    exact (Finset.mem_filter.mp hk₀).2
  have hmul_le : G₀.card * (n - 1) ≤ G₀.card * ((minDist C - 1) * (minDist (dualCode C) - 1)) := by
    calc G₀.card * (n - 1)
        ≤ (minDist C - 1) * M * (n - 1) := Nat.mul_le_mul_right (n - 1) (hdouble ▸ hlow)
      _ = (minDist C - 1) * ((n - 1) * M) := by ring
      _ = (minDist C - 1) * (G₀.card * (minDist (dualCode C) - 1)) := by rw [hM_mul]
      _ = G₀.card * ((minDist C - 1) * (minDist (dualCode C) - 1)) := by ring
  exact Nat.le_of_mul_le_mul_left hmul_le hG0_pos

/-! ## 4. Theorem 3(1): Ambiguous-Bit Counting and `τ`-Distance Anchor Upgrade -/

/-- Number of ambiguous coordinates `M(E) = #{i ∈ E : ∃ c ∈ C, c i = 1 ∧ supp c ⊆ E}`. -/
noncomputable def ambiguousCount {n : ℕ} (C : BinaryLinearCode n) (E : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n =>
    E i = true ∧ ∃ c ∈ C, c i = 1 ∧ ∀ j, E j = false → c j = 0).card

/-- Pointwise ambiguous-bit lower bound: `d(C) · 1_{D_C(E) ≥ 1} ≤ M(E)`. -/
lemma minDist_mul_blkEvent_le_ambiguousCount {n : ℕ} (C : BinaryLinearCode n) (E : Fin n → Bool) :
    (minDist C : ℝ) * boolToReal (blkEvent C E) ≤ (ambiguousCount C E : ℝ) := by
  by_cases hE : blkEvent C E = true
  · simp only [hE, boolToReal, ↓reduceIte, mul_one]
    simp only [blkEvent, decide_eq_true_eq] at hE
    have hne_bot : erasedSubcode C E ≠ ⊥ := by
      intro hbot; rw [erasedDim, codeDim, hbot, finrank_bot] at hE; omega
    obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    have hsub : supp c ⊆ Finset.univ.filter (fun i : Fin n =>
        E i = true ∧ ∃ c' ∈ C, c' i = 1 ∧ ∀ j, E j = false → c' j = 0) := by
      intro i hi
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have hEi : E i = true := by
        cases h : E i
        · exact absurd (hc_mem.2 i h) hi
        · rfl
      have hci1 : c i = 1 := by
        have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
        rcases h01 (c i) with h0 | h1
        · exact absurd h0 hi
        · exact h1
      exact ⟨hEi, c, hc_mem.1, hci1, hc_mem.2⟩
    have hcard : wt c ≤ ambiguousCount C E := Finset.card_le_card hsub
    have hd : minDist C ≤ wt c := Nat.sInf_le ⟨c, hc_mem.1, hc_ne, rfl⟩
    exact_mod_cast le_trans hd hcard
  · have hEf : blkEvent C E = false := Bool.eq_false_iff.mpr hE
    simp only [hEf, boolToReal, Bool.false_eq_true, ↓reduceIte, mul_zero]
    exact Nat.cast_nonneg _

/-- Expected ambiguous-bit count equals `ε * ∑_i h_i(ε)` (and `n * ε * h_0(ε)` under transitivity). -/
lemma expect_ambiguousCount_eq {n : ℕ} (C : BinaryLinearCode n) (ε : ℝ) :
    muExpect ε (fun E => (ambiguousCount C E : ℝ)) = ε * ∑ i : Fin n, bitExit C i ε := by
  have hcard : ∀ E : Fin n → Bool, (ambiguousCount C E : ℝ) =
      ∑ i : Fin n, if (E i = true ∧ bitExitEvent C i E = true) then (1 : ℝ) else 0 := by
    intro E
    unfold ambiguousCount
    rw [Finset.sum_boole]
    congr 2
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, bitExitEvent, decide_eq_true_eq]
    constructor
    · rintro ⟨hEi, c, hc, hci, hsupp⟩
      exact ⟨hEi, c, hc, hci, fun j _ hEj => hsupp j hEj⟩
    · rintro ⟨hEi, c, hc, hci, hsupp⟩
      refine ⟨hEi, c, hc, hci, fun j hEj => ?_⟩
      by_cases hji : j = i
      · subst hji; exact absurd (hEi.symm.trans hEj) (by decide)
      · exact hsupp j hji hEj
  simp_rw [hcard]
  unfold muExpect
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  unfold bitExit boolMean muExpect
  rw [Finset.mul_sum, sum_pair_bitFlip i, sum_pair_bitFlip i]
  apply Finset.sum_congr rfl; intro E hE
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hE
  have hbx : bitFlip E i i = false := by simp [bitFlip, hE]
  have hbit_eq : bitExitEvent C i (bitFlip E i) = bitExitEvent C i E := by
    unfold bitExitEvent
    rw [decide_eq_decide]
    constructor <;> rintro ⟨c, hc, hci, hsupp⟩ <;> refine ⟨c, hc, hci, fun j hj hEj => hsupp j hj ?_⟩
    · simpa [bitFlip, hj] using hEj
    · simpa [bitFlip, hj] using hEj
  have hprod : ∏ j ∈ Finset.univ.erase i, (if bitFlip E i j then ε else 1 - ε) =
      ∏ j ∈ Finset.univ.erase i, (if E j then ε else 1 - ε) := by
    apply Finset.prod_congr rfl; intro j hj; simp [bitFlip, Finset.ne_of_mem_erase hj]
  have hbp1 : bernoulliProb ε E = ε * ∏ j ∈ Finset.univ.erase i, (if E j then ε else 1 - ε) := by
    unfold bernoulliProb; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), hE]; simp
  have hbp2 : bernoulliProb ε (bitFlip E i) =
      (1 - ε) * ∏ j ∈ Finset.univ.erase i, (if E j then ε else 1 - ε) := by
    unfold bernoulliProb; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), hbx, hprod]; simp
  dsimp only
  rw [hE, hbx, hbit_eq, hbp1, hbp2]
  cases bitExitEvent C i E <;> simp [boolToReal] <;> ring

/-- Ambiguous-bit anchor bound: for any transitive binary linear code `C` with `minDist C ≥ 1`,
`θ_blk(ε₁) ≤ (n * ε₁ / d(C)) * h_0(ε₁)`. -/
theorem thetaBlk_le_ambiguous_anchor {n : ℕ} (hn : 1 ≤ n) (C : BinaryLinearCode n)
    (hT : IsTransitivePerm (AutCode C)) (hd : 1 ≤ minDist C) {ε₁ : ℝ} (h0 : 0 ≤ ε₁) (h1 : ε₁ ≤ 1) :
    thetaBlk C ε₁ ≤ ((n : ℝ) * ε₁ / (minDist C : ℝ)) * bitExit C ⟨0, hn⟩ ε₁ := by
  have hd_pos : (0 : ℝ) < (minDist C : ℝ) := by exact_mod_cast hd
  rw [div_mul_eq_mul_div, le_div_iff₀ hd_pos, mul_comm (thetaBlk C ε₁)]
  have h1' : (minDist C : ℝ) * thetaBlk C ε₁ ≤ muExpect ε₁ (fun E => (ambiguousCount C E : ℝ)) := by
    unfold thetaBlk boolMean
    rw [← muExpect_smul]
    exact muExpect_mono h0 h1 (minDist_mul_blkEvent_le_ambiguousCount C)
  rw [expect_ambiguousCount_eq] at h1'
  have hsum : ∑ i : Fin n, bitExit C i ε₁ = (n : ℝ) * bitExit C ⟨0, hn⟩ ε₁ := by
    rw [Finset.sum_congr rfl fun i _ => bitExit_eq_of_transitive hT i ⟨0, hn⟩ ε₁,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum] at h1'
  linarith

end InfoTheory.PaperProofs.DoublyTransitiveBmsCapacity
