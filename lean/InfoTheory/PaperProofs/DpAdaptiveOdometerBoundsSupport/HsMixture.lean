import InfoTheory.PaperProofs.DpAdaptiveOdometerBoundsSupport.Model
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Section IV (Part 1): Pure-DP CGF Dominance (Lemma 1) and
Hockey-Stick Mixture Odometer + Hellinger Zero-Region (Theorem 3)

Formalizes:
- **Lemma 1 (`lem:cgf`)**: exact pure-DP CGF bound
  `log E_P[e^{λ ℓ}] ≤ ψ_ε(λ) := log(cosh((λ + 1/2) ε) / cosh(ε / 2)) ≤ λ ε tanh(ε/2) + (λ²/2) ε² sech²(ε/2) ≤ λ(λ+1)/2 * ε²`.
- **Theorem 3(a) (`thm:hs-mixture`)**: supermartingale property of `M_t^{(μ)}`, finiteness,
  attainment `g_t(U^{HS,full,μ}) ≤ δ_g`, `(D2)` validity of `U^{HS,full,μ}`, sharp conversion
  `(1 - e^{U - x})_+ ≤ c(λ) e^{λ(x - U)}`, domination `U^{HS,full,μ} ≤ U^{HS,μ}`, and `(D2)`
  validity of the closed-form Discrete Hockey-Stick Odometer `U^{HS,μ}`.
- **Theorem 3(b)**: stopped Hellinger submartingale and Le Cam TV bound
  `TV(P|_{F_{τ ∧ σ_V}}, Q|_{F_{τ ∧ σ_V}}) ≤ √(1 - e^{-V/4}) ≤ √V / 2`, and `(D2)` validity
  of the zero-region glued odometer `U_t = 0` on `v_t ≤ 4 δ₁²`.
-/

namespace InfoTheory.PaperProofs.DpAdaptiveOdometerBounds

open scoped BigOperators Classical

/-! ## Lemma 1: Pure-DP CGF Dominance -/

/-- Exact pure-DP CGF upper bound `ψ_ε(λ) = log(cosh((λ + 1/2) ε) / cosh(ε / 2))`. -/
noncomputable def psi (ε lam : ℝ) : ℝ :=
  Real.log (Real.cosh ((lam + 1 / 2) * ε) / Real.cosh (ε / 2))

lemma psi_zero_left (lam : ℝ) : psi 0 lam = 0 := by
  simp [psi]

lemma psi_zero_right (ε : ℝ) : psi ε 0 = 0 := by
  unfold psi
  have : ((0 : ℝ) + 1 / 2) * ε = ε / 2 := by ring
  rw [this, div_self (ne_of_gt (Real.cosh_pos _)), Real.log_one]

lemma cosh_ge_one (x : ℝ) : 1 ≤ Real.cosh x := by
  rw [Real.cosh_eq]
  have h1 : 0 < Real.exp x := Real.exp_pos x
  have h2 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h3 : 0 ≤ (Real.exp x - 1) ^ 2 := sq_nonneg _
  nlinarith

lemma cosh_le_cosh_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.cosh a ≤ Real.cosh b := by
  rw [Real.cosh_eq, Real.cosh_eq]
  have hea : 1 ≤ Real.exp a := Real.one_le_exp ha
  have heb : Real.exp a ≤ Real.exp b := Real.exp_le_exp.mpr hab
  have hpa : Real.exp a * Real.exp (-a) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hpb : Real.exp b * Real.exp (-b) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hdiff : (Real.exp b - Real.exp a) * (Real.exp a * Real.exp b - 1) ≥ 0 :=
    mul_nonneg (by linarith) (by nlinarith)
  have hmul : 0 < Real.exp a * Real.exp b := mul_pos (Real.exp_pos _) (Real.exp_pos _)
  have hkey : Real.exp a + Real.exp (-a) ≤ Real.exp b + Real.exp (-b) := by
    nlinarith
  linarith

lemma psi_nonneg {ε lam : ℝ} (hε : 0 ≤ ε) (hlam : 0 ≤ lam) : 0 ≤ psi ε lam := by
  unfold psi
  apply Real.log_nonneg
  rw [one_le_div (Real.cosh_pos _)]
  exact cosh_le_cosh_of_nonneg (by linarith) (by nlinarith)

/-- **Lemma 1 (Exact CGF bound, exponential form):** for any `(ε, 0)`-DP pair `(p, q)`
with `ε ≥ 0` and any `lam ≥ 0`, `∑_y p(y) * (p(y) / q(y))^lam ≤ cosh((lam + 1/2) ε) / cosh(ε / 2)`. -/
theorem pure_dp_cgf_exp_bound {ε lam : ℝ} (hε : 0 ≤ ε) (hlam : 0 ≤ lam)
    {p q : FinDist} (hdp : IsDP ε 0 p q) :
    ∑ y ∈ p.supp, p.pmf y * (p.pmf y / q.pmf y) ^ lam ≤
      Real.cosh ((lam + 1 / 2) * ε) / Real.cosh (ε / 2) := by
  have hpt := (isDP_zero_iff ε p q).mp hdp
  by_cases hε0 : ε = 0
  · subst hε0
    have heq : ∀ y, p.pmf y = q.pmf y := fun y => by
      have := hpt y; simp only [Real.exp_zero, one_mul] at this; linarith
    have hsum : ∑ y ∈ p.supp, p.pmf y * (p.pmf y / q.pmf y) ^ lam = 1 := by
      rw [← p.sum_eq_one]
      apply Finset.sum_congr rfl
      intro y _
      by_cases hp : p.pmf y = 0
      · simp [hp]
      · rw [heq y, div_self (by rwa [← heq y]), Real.one_rpow, mul_one]
    simp [hsum]
  · have hεpos : 0 < ε := lt_of_le_of_ne hε (Ne.symm hε0)
    have ha_pos : 0 < Real.exp (-ε) := Real.exp_pos _
    have hb_pos : 0 < Real.exp ε := Real.exp_pos _
    have hden_pos : 0 < Real.exp ε - Real.exp (-ε) := by
      have : Real.exp (-ε) < Real.exp ε := Real.exp_lt_exp.mpr (by linarith)
      linarith
    -- Convexity of `u ↦ u^{-lam}` on `(0, ∞)` gives the secant bound on `[e^{-ε}, e^ε]`
    have hconv : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun u : ℝ => u ^ (-lam)) := by
      have hd1 : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun x : ℝ => x ^ (-lam)) ((-lam) * u ^ (-lam - 1)) u :=
        fun u hu => Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hu))
      have hd2 : ∀ u ∈ Set.Ioi (0 : ℝ),
          HasDerivAt (fun x : ℝ => (-lam) * x ^ (-lam - 1)) ((-lam) * ((-lam - 1) * u ^ (-lam - 1 - 1))) u :=
        fun u hu => (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hu))).const_mul (-lam)
      refine convexOn_of_deriv2_nonneg (convex_Ioi 0) ?_ ?_ ?_ ?_
      · exact fun u hu => (hd1 u hu).continuousAt.continuousWithinAt
      · exact fun u hu => (hd1 u (interior_subset hu)).differentiableAt.differentiableWithinAt
      · intro u hu
        have hu' : u ∈ Set.Ioi (0 : ℝ) := interior_subset hu
        have heq : deriv (fun x : ℝ => x ^ (-lam)) =ᶠ[nhds u] (fun x : ℝ => (-lam) * x ^ (-lam - 1)) := by
          filter_upwards [isOpen_Ioi.mem_nhds hu'] with x hx
          exact (hd1 x hx).deriv
        exact ((hd2 u hu').congr_of_eventuallyEq heq).differentiableAt.differentiableWithinAt
      · intro u hu
        have hu' : u ∈ Set.Ioi (0 : ℝ) := interior_subset hu
        have heq : deriv (fun x : ℝ => x ^ (-lam)) =ᶠ[nhds u] (fun x : ℝ => (-lam) * x ^ (-lam - 1)) := by
          filter_upwards [isOpen_Ioi.mem_nhds hu'] with x hx
          exact (hd1 x hx).deriv
        change 0 ≤ deriv (deriv (fun x : ℝ => x ^ (-lam))) u
        rw [((hd2 u hu').congr_of_eventuallyEq heq).deriv]
        have hpos : 0 ≤ u ^ (-lam - 1 - 1) := Real.rpow_nonneg (le_of_lt hu') _
        have hcoef : 0 ≤ (-lam) * (-lam - 1) := by nlinarith
        nlinarith
    have hsec : ∀ u : ℝ, Real.exp (-ε) ≤ u → u ≤ Real.exp ε →
        u ^ (-lam) ≤ ((Real.exp ε - u) * Real.exp (lam * ε) +
          (u - Real.exp (-ε)) * Real.exp (-lam * ε)) / (Real.exp ε - Real.exp (-ε)) := by
      intro u hu1 hu2
      let α := (Real.exp ε - u) / (Real.exp ε - Real.exp (-ε))
      let β := (u - Real.exp (-ε)) / (Real.exp ε - Real.exp (-ε))
      have hα : 0 ≤ α := div_nonneg (by linarith) (le_of_lt hden_pos)
      have hβ : 0 ≤ β := div_nonneg (by linarith) (le_of_lt hden_pos)
      have hαβ : α + β = 1 := by
        simp only [α, β, ← add_div]; field_simp [ne_of_gt hden_pos]; ring
      have hu_eq : α * Real.exp (-ε) + β * Real.exp ε = u := by
        simp only [α, β]; field_simp [ne_of_gt hden_pos]; ring
      have hr1 : (Real.exp (-ε)) ^ (-lam) = Real.exp (lam * ε) := by
        rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; congr 1; ring
      have hr2 : (Real.exp ε) ^ (-lam) = Real.exp (-lam * ε) := by
        rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; congr 1; ring
      have hcv : (α * Real.exp (-ε) + β * Real.exp ε) ^ (-lam) ≤
          α * (Real.exp (-ε)) ^ (-lam) + β * (Real.exp ε) ^ (-lam) :=
        hconv.2 ha_pos hb_pos hα hβ hαβ
      rw [hu_eq, hr1, hr2] at hcv
      calc u ^ (-lam) ≤ α * Real.exp (lam * ε) + β * Real.exp (-lam * ε) := hcv
        _ = ((Real.exp ε - u) * Real.exp (lam * ε) +
              (u - Real.exp (-ε)) * Real.exp (-lam * ε)) / (Real.exp ε - Real.exp (-ε)) := by
            simp only [α, β]; ring
    -- Apply `hsec` pointwise at `u = q(y) / p(y)` and sum over `y ∈ p.supp`
    have hpt_bound : ∀ y ∈ p.supp,
        p.pmf y * (p.pmf y / q.pmf y) ^ lam ≤
          ((Real.exp ε * p.pmf y - q.pmf y) * Real.exp (lam * ε) +
            (q.pmf y - Real.exp (-ε) * p.pmf y) * Real.exp (-lam * ε)) / (Real.exp ε - Real.exp (-ε)) := by
      intro y _
      by_cases hp : p.pmf y = 0
      · have hq : q.pmf y = 0 := by
          have := (hpt y).2; rw [hp, mul_zero] at this; exact le_antisymm this (q.nonneg y)
        simp [hp, hq]
      · have hppos : 0 < p.pmf y := lt_of_le_of_ne (p.nonneg y) (Ne.symm hp)
        have hqpos : 0 < q.pmf y := by
          have := (hpt y).1
          by_contra hle; have hq0 : q.pmf y = 0 := le_antisymm (not_lt.mp hle) (q.nonneg y)
          rw [hq0, mul_zero] at this; linarith
        let u := q.pmf y / p.pmf y
        have hu1 : Real.exp (-ε) ≤ u := by
          simp only [u, le_div_iff₀ hppos, Real.exp_neg]
          have h1 := (hpt y).1
          have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt (inv_pos.mpr (Real.exp_pos ε)))
          rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt (Real.exp_pos ε)), one_mul] at h2
          linarith
        have hu2 : u ≤ Real.exp ε := by
          simp only [u, div_le_iff₀ hppos]; exact (hpt y).2
        have hpow_eq : (p.pmf y / q.pmf y) ^ lam = u ^ (-lam) := by
          simp only [u]
          rw [Real.rpow_neg (le_of_lt (div_pos hqpos hppos)), ← Real.inv_rpow (le_of_lt (div_pos hqpos hppos)), inv_div]
        rw [hpow_eq]
        have h1 := mul_le_mul_of_nonneg_left (hsec u hu1 hu2) (le_of_lt hppos)
        have h2 : p.pmf y * (((Real.exp ε - u) * Real.exp (lam * ε) +
            (u - Real.exp (-ε)) * Real.exp (-lam * ε)) / (Real.exp ε - Real.exp (-ε))) =
            ((Real.exp ε * p.pmf y - q.pmf y) * Real.exp (lam * ε) +
            (q.pmf y - Real.exp (-ε) * p.pmf y) * Real.exp (-lam * ε)) / (Real.exp ε - Real.exp (-ε)) := by
          simp only [u]; field_simp [ne_of_gt hppos, ne_of_gt hden_pos]
        linarith
    have hq_supp_eq : ∑ y ∈ p.supp, q.pmf y = 1 := by
      have hsub : q.supp ⊆ p.supp ∪ q.supp := Finset.subset_union_right
      have hzero : ∀ y, y ∉ p.supp → q.pmf y = 0 := by
        intro y hy
        have := (hpt y).2; rw [p.zero_of_not_mem y hy, mul_zero] at this
        exact le_antisymm this (q.nonneg y)
      calc ∑ y ∈ p.supp, q.pmf y
          = ∑ y ∈ p.supp ∪ q.supp, q.pmf y :=
            Finset.sum_subset Finset.subset_union_left (fun y _ hy => hzero y hy)
        _ = 1 := q.sum_of_subset hsub
    calc ∑ y ∈ p.supp, p.pmf y * (p.pmf y / q.pmf y) ^ lam
        ≤ ∑ y ∈ p.supp, (((Real.exp ε * p.pmf y - q.pmf y) * Real.exp (lam * ε) +
            (q.pmf y - Real.exp (-ε) * p.pmf y) * Real.exp (-lam * ε)) / (Real.exp ε - Real.exp (-ε))) :=
          Finset.sum_le_sum hpt_bound
      _ = ((Real.exp ε - 1) * Real.exp (lam * ε) + (1 - Real.exp (-ε)) * Real.exp (-lam * ε)) /
            (Real.exp ε - Real.exp (-ε)) := by
          rw [← Finset.sum_div, Finset.sum_add_distrib]
          simp only [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
            p.sum_eq_one, hq_supp_eq, mul_one]
      _ = Real.cosh ((lam + 1 / 2) * ε) / Real.cosh (ε / 2) := by
          rw [Real.cosh_eq, Real.cosh_eq]
          have h1 : Real.exp (ε / 2) * Real.exp (ε / 2) = Real.exp ε := by
            rw [← Real.exp_add, add_halves]
          have h2 : Real.exp (-(ε / 2)) * Real.exp (-(ε / 2)) = Real.exp (-ε) := by
            rw [← Real.exp_add]; congr 1; ring
          have h3 : Real.exp (ε / 2) * Real.exp (-(ε / 2)) = 1 := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          have h4 : Real.exp ((lam + 1 / 2) * ε) = Real.exp (lam * ε) * Real.exp (ε / 2) := by
            rw [← Real.exp_add]; congr 1; ring
          have h5 : Real.exp (-((lam + 1 / 2) * ε)) = Real.exp (-lam * ε) * Real.exp (-(ε / 2)) := by
            rw [← Real.exp_add]; congr 1; ring
          have hcosh_ne : Real.exp (ε / 2) + Real.exp (-(ε / 2)) ≠ 0 := by positivity
          rw [h4, h5]
          have h2ne : (2 : ℝ) ≠ 0 := two_ne_zero
          rw [div_div_div_cancel_right₀ h2ne, div_eq_div_iff (ne_of_gt hden_pos) hcosh_ne]
          rw [← h1, ← h2]
          set E := Real.exp (ε / 2)
          set E' := Real.exp (-(ε / 2))
          set L := Real.exp (lam * ε)
          set L' := Real.exp (-lam * ε)
          have hEE : E * E' = 1 := h3
          calc ((E * E - 1) * L + (1 - E' * E') * L') * (E + E')
              = L * E * (E * E) + L * (E * E') * E - L * E - L * E' +
                L' * E + L' * E' - L' * (E * E') * E' - L' * E' * (E' * E') := by ring
            _ = L * E * (E * E) + L * 1 * E - L * E - L * E' +
                L' * E + L' * E' - L' * 1 * E' - L' * E' * (E' * E') := by rw [hEE]
            _ = (L * E + L' * E') * (E * E - E' * E') + (L * E' * (E * E' - 1) - L' * E * (E * E' - 1)) := by ring
            _ = (L * E + L' * E') * (E * E - E' * E') := by rw [hEE]; ring

/-- **Lemma 1 (Logarithmic CGF bound):** `log(∑ p(y) (p(y)/q(y))^lam) ≤ ψ_ε(lam)`. -/
theorem pure_dp_cgf_log_bound {ε lam : ℝ} (hε : 0 ≤ ε) (hlam : 0 ≤ lam)
    {p q : FinDist} (hdp : IsDP ε 0 p q) :
    Real.log (∑ y ∈ p.supp, p.pmf y * (p.pmf y / q.pmf y) ^ lam) ≤ psi ε lam := by
  have hsum_pos : 0 < ∑ y ∈ p.supp, p.pmf y * (p.pmf y / q.pmf y) ^ lam := by
    -- Since `∑ p(y) = 1`, there is some `y ∈ p.supp` with `p(y) > 0`, and `q(y) > 0` by pure DP
    have hex : ∃ y ∈ p.supp, 0 < p.pmf y := by
      by_contra h
      push Not at h
      have hz : ∑ y ∈ p.supp, p.pmf y = 0 :=
        Finset.sum_eq_zero (fun y hy => le_antisymm (h y hy) (p.nonneg y))
      rw [p.sum_eq_one] at hz; norm_num at hz
    rcases hex with ⟨y₀, hy₀, hp0⟩
    have hq0 : 0 < q.pmf y₀ := by
      have h1 := ((isDP_zero_iff ε p q).mp hdp y₀).1
      by_contra hle; have hqz : q.pmf y₀ = 0 := le_antisymm (not_lt.mp hle) (q.nonneg y₀)
      rw [hqz, mul_zero] at h1; linarith
    have hterm_pos : 0 < p.pmf y₀ * (p.pmf y₀ / q.pmf y₀) ^ lam :=
      mul_pos hp0 (Real.rpow_pos_of_pos (div_pos hp0 hq0) _)
    exact lt_of_lt_of_le hterm_pos
      (Finset.single_le_sum (fun y _ => mul_nonneg (p.nonneg y) (Real.rpow_nonneg (div_nonneg (p.nonneg y) (q.nonneg y)) _)) hy₀)
  exact Real.log_le_log hsum_pos (pure_dp_cgf_exp_bound hε hlam hdp)

lemma hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh ((Real.cosh x)⁻¹ ^ 2) x := by
  have hq := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (ne_of_gt (Real.cosh_pos x))
  have heq : Real.tanh = fun r => Real.sinh r / Real.cosh r := by
    ext r; exact Real.tanh_eq_sinh_div_cosh r
  rw [heq]
  convert hq using 1
  have hsq := Real.cosh_sq_sub_sinh_sq x
  field_simp [ne_of_gt (Real.cosh_pos x)]
  linarith

/-- **Lemma 1 (Tight tanh/sech quadratic bound):**
`ψ_ε(λ) ≤ λ ε tanh(ε/2) + (λ²/2) ε² sech²(ε/2)` for `ε ≥ 0, λ ≥ 0`. -/
theorem psi_le_tanh_sech {ε lam : ℝ} (hε : 0 ≤ ε) (hlam : 0 ≤ lam) :
    psi ε lam ≤ lam * ε * Real.tanh (ε / 2) + (lam ^ 2 / 2) * ε ^ 2 * (Real.cosh (ε / 2))⁻¹ ^ 2 := by
  -- Prove for all `t ≥ 0`: `log(cosh(a + t)) - log(cosh a) ≤ t tanh a + (t^2 / 2) sech^2 a` with `a = ε / 2`, `t = lam * ε`
  let a := ε / 2
  have ha : 0 ≤ a := div_nonneg hε (by norm_num)
  let t := lam * ε
  have ht : 0 ≤ t := mul_nonneg hlam hε
  have hkey : ∀ x ≥ 0, Real.log (Real.cosh (a + x)) - Real.log (Real.cosh a) ≤
      x * Real.tanh a + (x ^ 2 / 2) * (Real.cosh a)⁻¹ ^ 2 := by
    intro x hx
    let g : ℝ → ℝ := fun s =>
      x * Real.tanh a + (x ^ 2 / 2) * (Real.cosh a)⁻¹ ^ 2 -
      (Real.log (Real.cosh (a + x)) - Real.log (Real.cosh a))
    -- Actually define `f(s) = s * tanh a + (s^2 / 2) * (cosh a)⁻¹^2 - (log(cosh(a+s)) - log(cosh a))`
    let f : ℝ → ℝ := fun s =>
      s * Real.tanh a + (s ^ 2 / 2) * (Real.cosh a)⁻¹ ^ 2 - (Real.log (Real.cosh (a + s)) - Real.log (Real.cosh a))
    let f' : ℝ → ℝ := fun s =>
      Real.tanh a + s * (Real.cosh a)⁻¹ ^ 2 - Real.tanh (a + s)
    -- Step 1: `f'(s) ≥ 0` for `s ≥ 0` since `f'(0) = 0` and `f''(s) = sech^2(a) - sech^2(a + s) ≥ 0`!
    have hf'_nonneg : ∀ s ≥ 0, 0 ≤ f' s := by
      intro s hs
      have hderiv' : ∀ u ∈ Set.Icc (0 : ℝ) s,
          HasDerivAt f' ((Real.cosh a)⁻¹ ^ 2 - (Real.cosh (a + u))⁻¹ ^ 2) u := by
        intro u _
        have h1 : HasDerivAt (fun r => Real.tanh a + r * (Real.cosh a)⁻¹ ^ 2) ((Real.cosh a)⁻¹ ^ 2) u := by
          have hd := ((hasDerivAt_id u).mul_const ((Real.cosh a)⁻¹ ^ 2)).const_add (Real.tanh a)
          rwa [one_mul] at hd
        have h2 : HasDerivAt (fun r => Real.tanh (a + r)) ((Real.cosh (a + u))⁻¹ ^ 2) u := by
          have hlin : HasDerivAt (fun r => a + r) 1 u := (hasDerivAt_id u).const_add a
          have hc := (hasDerivAt_tanh (a + u)).comp u hlin
          rwa [mul_one] at hc
        exact h1.sub h2
      have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
        (fun u hu => (hderiv' u hu).continuousAt.continuousWithinAt)
        (fun u hu => (hderiv' u (interior_subset hu)).differentiableAt.differentiableWithinAt)
        (fun u hu => by
          have hu' : u ∈ Set.Icc (0 : ℝ) s := interior_subset hu
          rw [(hderiv' u hu').deriv]
          have hle : Real.cosh a ≤ Real.cosh (a + u) :=
            cosh_le_cosh_of_nonneg ha (by linarith [hu'.1])
          have hinv : (Real.cosh (a + u))⁻¹ ≤ (Real.cosh a)⁻¹ :=
            inv_anti₀ (Real.cosh_pos a) hle
          have hnn : 0 ≤ (Real.cosh (a + u))⁻¹ := inv_nonneg.mpr (le_of_lt (Real.cosh_pos _))
          nlinarith)
      have h0 : f' 0 = 0 := by simp [f']
      have hle := hmono ⟨le_rfl, hs⟩ ⟨hs, le_rfl⟩ hs
      linarith
    -- Step 2: `f(x) ≥ f(0) = 0` since `f' ≥ 0` on `[0, x]`!
    have hderiv : ∀ u ∈ Set.Icc (0 : ℝ) x, HasDerivAt f (f' u) u := by
      intro u _
      have h1 : HasDerivAt (fun r => r * Real.tanh a) (Real.tanh a) u := by
        have hd := (hasDerivAt_id u).mul_const (Real.tanh a)
        rwa [one_mul] at hd
      have h2 : HasDerivAt (fun r => (r ^ 2 / 2) * (Real.cosh a)⁻¹ ^ 2) (u * (Real.cosh a)⁻¹ ^ 2) u := by
        have hsq : HasDerivAt (fun r => r ^ 2 / 2) u u := by
          have hd := (hasDerivAt_pow 2 u).div_const 2
          convert hd using 1; ring
        exact hsq.mul_const _
      have h3 : HasDerivAt (fun r => Real.log (Real.cosh (a + r)) - Real.log (Real.cosh a))
          (Real.tanh (a + u)) u := by
        have hlin : HasDerivAt (fun r => a + r) 1 u := (hasDerivAt_id u).const_add a
        have hc : HasDerivAt (fun r => Real.cosh (a + r)) (Real.sinh (a + u)) u := by
          have hcomp := (Real.hasDerivAt_cosh (a + u)).comp u hlin
          rwa [mul_one] at hcomp
        have hlog := hc.log (ne_of_gt (Real.cosh_pos (a + u)))
        rw [← Real.tanh_eq_sinh_div_cosh] at hlog
        exact hlog.sub_const _
      exact (h1.add h2).sub h3
    have hmono_f := monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      (fun u hu => (hderiv u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hderiv u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        have hu' : u ∈ Set.Icc (0 : ℝ) x := interior_subset hu
        rw [(hderiv u hu').deriv]
        exact hf'_nonneg u hu'.1)
    have hf0 : f 0 = 0 := by simp [f]
    have hle := hmono_f ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
    rw [hf0] at hle
    simp only [f] at hle
    linarith
  have h1 := hkey t ht
  have heq : psi ε lam = Real.log (Real.cosh (a + t)) - Real.log (Real.cosh a) := by
    unfold psi
    rw [Real.log_div (ne_of_gt (Real.cosh_pos _)) (ne_of_gt (Real.cosh_pos _))]
    congr 2; simp only [a, t]; ring
  rw [heq]
  have hrhs : t * Real.tanh a + (t ^ 2 / 2) * (Real.cosh a)⁻¹ ^ 2 =
      lam * ε * Real.tanh (ε / 2) + (lam ^ 2 / 2) * ε ^ 2 * (Real.cosh (ε / 2))⁻¹ ^ 2 := by
    simp only [a, t]; ring
  linarith

lemma tanh_le_self {x : ℝ} (hx : 0 ≤ x) : Real.tanh x ≤ x := by
  have hderiv : ∀ u ∈ Set.Icc (0 : ℝ) x,
      HasDerivAt (fun r => r - Real.tanh r) (1 - (Real.cosh u)⁻¹ ^ 2) u := by
    intro u _
    exact (hasDerivAt_id u).sub (hasDerivAt_tanh u)
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
    (fun u hu => (hderiv u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hderiv u (interior_subset hu)).differentiableAt.differentiableWithinAt)
    (fun u hu => by
      rw [(hderiv u (interior_subset hu)).deriv]
      have hinv : (Real.cosh u)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (cosh_ge_one u)
      have hnn : 0 ≤ (Real.cosh u)⁻¹ := inv_nonneg.mpr (le_of_lt (Real.cosh_pos u))
      nlinarith)
  have hle := hmono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
  simp only [Real.tanh_zero, sub_zero] at hle
  linarith

/-- **Lemma 1 (Quadratic CGF bound):** `ψ_ε(λ) ≤ λ (λ + 1) / 2 * ε²` for `ε ≥ 0, λ ≥ 0`. -/
theorem psi_le_quad {ε lam : ℝ} (hε : 0 ≤ ε) (hlam : 0 ≤ lam) :
    psi ε lam ≤ lam * (lam + 1) / 2 * ε ^ 2 := by
  have h1 := psi_le_tanh_sech hε hlam
  have htanh : Real.tanh (ε / 2) ≤ ε / 2 := tanh_le_self (by linarith)
  have hsech : (Real.cosh (ε / 2))⁻¹ ^ 2 ≤ 1 := by
    have hinv : (Real.cosh (ε / 2))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (cosh_ge_one _)
    have hnn : 0 ≤ (Real.cosh (ε / 2))⁻¹ := inv_nonneg.mpr (le_of_lt (Real.cosh_pos _))
    nlinarith
  have hterm1 : lam * ε * Real.tanh (ε / 2) ≤ lam * ε * (ε / 2) :=
    mul_le_mul_of_nonneg_left htanh (mul_nonneg hlam hε)
  have hterm2 : (lam ^ 2 / 2) * ε ^ 2 * (Real.cosh (ε / 2))⁻¹ ^ 2 ≤ (lam ^ 2 / 2) * ε ^ 2 * 1 :=
    mul_le_mul_of_nonneg_left hsech (by positivity)
  linarith

/-! ## Theorem 3(a): Hockey-Stick Mixture Odometers (`U^{HS,full,μ}` and `U^{HS,μ}`) -/

/-- A nonzero discrete sub-probability mixture `μ = ∑_{k ∈ ℤ} w_k δ_{λ_k}` on `(0, ∞)`. -/
structure DiscreteMixture where
  lam : ℤ → ℝ
  w : ℤ → ℝ
  lam_pos : ∀ k, 0 < lam k
  w_nonneg : ∀ k, 0 ≤ w k
  w_summable : Summable w
  w_sum_le_one : ∑' k, w k ≤ 1
  w_pos_exists : ∃ k, 0 < w k

/-- Cumulative exact CGF along schedule `s` at tilt `λ`: `Ψ_s(λ) = ∑_{p ∈ s} ψ_{p.eps}(λ)`. -/
noncomputable def schedPsi (s : Schedule) (lam : ℝ) : ℝ :=
  (s.map (fun p => psi p.eps lam)).sum

lemma schedPsi_nil (lam : ℝ) : schedPsi [] lam = 0 := rfl

lemma schedPsi_append (s₁ s₂ : Schedule) (lam : ℝ) :
    schedPsi (s₁ ++ s₂) lam = schedPsi s₁ lam + schedPsi s₂ lam := by
  simp [schedPsi]

lemma schedPsi_le_quad (s : Schedule) {lam : ℝ} (hlam : 0 ≤ lam) :
    schedPsi s lam ≤ lam * (lam + 1) / 2 * schedV s := by
  induction s with
  | nil => simp [schedPsi, schedV]
  | cons p ps ih =>
    simp only [schedPsi, schedV, List.map_cons, List.sum_cons]
    have hp := psi_le_quad p.eps_nonneg hlam
    change psi p.eps lam + schedPsi ps lam ≤ lam * (lam + 1) / 2 * (p.eps ^ 2 + schedV ps)
    have hdist : lam * (lam + 1) / 2 * (p.eps ^ 2 + schedV ps) =
        lam * (lam + 1) / 2 * p.eps ^ 2 + lam * (lam + 1) / 2 * schedV ps := by ring
    linarith

/-- Mixture supermartingale value `M_s^{(μ)}(x) = ∑' k, w_k exp(λ_k x - Ψ_s(λ_k)) ∈ ENNReal`. -/
noncomputable def mixM (μ : DiscreteMixture) (s : Schedule) (x : ℝ) : ENNReal :=
  ∑' k : ℤ, ENNReal.ofReal (μ.w k * Real.exp (μ.lam k * x - schedPsi s (μ.lam k)))

/-- Stopped optional-stopping supermartingale bound for a single tilt `λ > 0`:
`∑_{h ∈ leaves} P(h) * (P(h)/Q(h))^λ * exp(-Ψ_{s_h}(λ)) ≤ 1`. -/
lemma single_tilt_optional_stopping {A : AdaptiveAdversary} (hA : A.IsPure)
    (lam : ℝ) (hlam : 0 ≤ lam) (stop : StoppingRule) (T : ℕ) :
    ∑ h ∈ stoppedLeaves A stop T,
      transP A h * (transP A h / transQ A h) ^ lam * Real.exp (-schedPsi (sched A h) lam) ≤ 1 := by
  induction T with
  | zero =>
    simp [stoppedLeaves, transP, transQ, sched, schedPsi]
  | succ T ih =>
    unfold stoppedLeaves
    rw [Finset.sum_biUnion (stoppedLeaves_disjoint_step A stop T)]
    have hstep : ∀ h ∈ stoppedLeaves A stop T,
        ∑ x ∈ (if stop h then {h} else ((A.p h).supp ∪ (A.q h).supp).image (fun y => y :: h)),
          transP A x * (transP A x / transQ A x) ^ lam * Real.exp (-schedPsi (sched A x) lam) ≤
        transP A h * (transP A h / transQ A h) ^ lam * Real.exp (-schedPsi (sched A h) lam) := by
      intro h _
      by_cases hs : stop h = true
      · simp [hs]
      · simp only [hs, Bool.false_eq_true, ↓reduceIte]
        rw [Finset.sum_image (fun a _ b _ hab => (List.cons.inj hab).1)]
        have hd0 : (A.param h).delta = 0 := hA h
        have hdp0 : IsDP (A.param h).eps 0 (A.p h) (A.q h) := hd0 ▸ A.isDP h
        have hcgf := pure_dp_cgf_exp_bound (A.param h).eps_nonneg hlam hdp0
        -- Factor out the prefix term and sum over `y ∈ (A.p h).supp`
        have hsub : ∑ y ∈ (A.p h).supp ∪ (A.q h).supp,
            transP A (y :: h) * (transP A (y :: h) / transQ A (y :: h)) ^ lam *
              Real.exp (-schedPsi (sched A (y :: h)) lam) =
            (transP A h * (transP A h / transQ A h) ^ lam * Real.exp (-schedPsi (sched A h) lam)) *
              (Real.exp (-psi (A.param h).eps lam) *
                ∑ y ∈ (A.p h).supp, (A.p h).pmf y * ((A.p h).pmf y / (A.q h).pmf y) ^ lam) := by
          have hsum_supp : ∑ y ∈ (A.p h).supp ∪ (A.q h).supp,
              transP A (y :: h) * (transP A (y :: h) / transQ A (y :: h)) ^ lam *
                Real.exp (-schedPsi (sched A (y :: h)) lam) =
              ∑ y ∈ (A.p h).supp,
              transP A (y :: h) * (transP A (y :: h) / transQ A (y :: h)) ^ lam *
                Real.exp (-schedPsi (sched A (y :: h)) lam) := by
            symm
            apply Finset.sum_subset Finset.subset_union_left
            intro y _ hy
            simp [transP, (A.p h).zero_of_not_mem y hy]
          rw [hsum_supp, Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro y _
          simp only [transP, transQ, sched, schedPsi_append, neg_add, Real.exp_add]
          have hpsi1 : schedPsi [A.param h] lam = psi (A.param h).eps lam := by simp [schedPsi]
          rw [hpsi1]
          have hdiv : (transP A h * (A.p h).pmf y) / (transQ A h * (A.q h).pmf y) =
              (transP A h / transQ A h) * ((A.p h).pmf y / (A.q h).pmf y) := by ring
          rw [hdiv, Real.mul_rpow (div_nonneg (transP_nonneg A h) (transQ_nonneg A h))
              (div_nonneg ((A.p h).nonneg y) ((A.q h).nonneg y))]
          ring
        rw [hsub]
        have hexp_psi : Real.exp (-psi (A.param h).eps lam) *
            (Real.cosh ((lam + 1 / 2) * (A.param h).eps) / Real.cosh ((A.param h).eps / 2)) = 1 := by
          rw [Real.exp_neg, psi, Real.exp_log (div_pos (Real.cosh_pos _) (Real.cosh_pos _)),
              inv_mul_cancel₀ (ne_of_gt (div_pos (Real.cosh_pos _) (Real.cosh_pos _)))]
        have hfac_le : Real.exp (-psi (A.param h).eps lam) *
            ∑ y ∈ (A.p h).supp, (A.p h).pmf y * ((A.p h).pmf y / (A.q h).pmf y) ^ lam ≤ 1 := by
          calc _ ≤ Real.exp (-psi (A.param h).eps lam) *
                  (Real.cosh ((lam + 1 / 2) * (A.param h).eps) / Real.cosh ((A.param h).eps / 2)) :=
                mul_le_mul_of_nonneg_left hcgf (Real.exp_nonneg _)
            _ = 1 := hexp_psi
        have hpref_nn : 0 ≤ transP A h * (transP A h / transQ A h) ^ lam * Real.exp (-schedPsi (sched A h) lam) :=
          mul_nonneg (mul_nonneg (transP_nonneg A h) (Real.rpow_nonneg (div_nonneg (transP_nonneg A h) (transQ_nonneg A h)) _))
            (Real.exp_nonneg _)
        calc _ ≤ (transP A h * (transP A h / transQ A h) ^ lam * Real.exp (-schedPsi (sched A h) lam)) * 1 :=
              mul_le_mul_of_nonneg_left hfac_le hpref_nn
          _ = _ := mul_one _
    exact le_trans (Finset.sum_le_sum hstep) ih

/-- **Mixture supermartingale optional stopping:** for any pure-DP adversary `A`,
stopping rule `stop`, and horizon `T`:
`∑_{h ∈ leaves, P(h) > 0} P(h) * M_{s_h}^{(μ)}(log(P(h)/Q(h))) ≤ 1`. -/
theorem hs_mixture_optional_stopping (μ : DiscreteMixture) {A : AdaptiveAdversary} (hA : A.IsPure)
    (stop : StoppingRule) (T : ℕ) :
    ∑ h ∈ (stoppedLeaves A stop T).filter (fun h => 0 < transP A h),
      ENNReal.ofReal (transP A h) * mixM μ (sched A h) (Real.log (transP A h / transQ A h)) ≤ 1 := by
  let S := (stoppedLeaves A stop T).filter (fun h => 0 < transP A h)
  -- Swap finite sum over `S` with `∑' k : ℤ`
  have hswap : ∑ h ∈ S, ENNReal.ofReal (transP A h) * mixM μ (sched A h) (Real.log (transP A h / transQ A h)) =
      ∑' k : ℤ, ∑ h ∈ S,
        ENNReal.ofReal (transP A h) *
          ENNReal.ofReal (μ.w k * Real.exp (μ.lam k * Real.log (transP A h / transQ A h) - schedPsi (sched A h) (μ.lam k))) := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, ih]
      simp only [mixM]
      rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
      congr 1; funext k; rw [Finset.sum_insert ha]
  rw [hswap]
  have hterm : ∀ k : ℤ,
      ∑ h ∈ S, ENNReal.ofReal (transP A h) *
        ENNReal.ofReal (μ.w k * Real.exp (μ.lam k * Real.log (transP A h / transQ A h) - schedPsi (sched A h) (μ.lam k))) ≤
      ENNReal.ofReal (μ.w k) := by
    intro k
    have hsum_real : ∑ h ∈ S,
        transP A h * (μ.w k * Real.exp (μ.lam k * Real.log (transP A h / transQ A h) - schedPsi (sched A h) (μ.lam k))) ≤
        μ.w k := by
      have heq_rpow : ∀ h ∈ S,
          transP A h * (μ.w k * Real.exp (μ.lam k * Real.log (transP A h / transQ A h) - schedPsi (sched A h) (μ.lam k))) =
          μ.w k * (transP A h * (transP A h / transQ A h) ^ (μ.lam k) * Real.exp (-schedPsi (sched A h) (μ.lam k))) := by
        intro h hh
        have hppos : 0 < transP A h := (Finset.mem_filter.mp hh).2
        have hqpos : 0 < transQ A h := by
          have hbound : ∀ h', transP A h' ≤ Real.exp (schedE (sched A h')) * transQ A h' := by
            intro h'; induction h' with
            | nil => simp [transP, transQ, sched, schedE]
            | cons y t iht =>
              have hpt := (isDP_zero_iff _ _ _).mp (hA t ▸ A.isDP t) y
              simp only [transP, transQ, sched, schedE_append, Real.exp_add]
              have hE1 : schedE [A.param t] = (A.param t).eps := by simp [schedE]
              rw [hE1]
              calc transP A t * (A.p t).pmf y
                  ≤ (Real.exp (schedE (sched A t)) * transQ A t) * (Real.exp (A.param t).eps * (A.q t).pmf y) :=
                    mul_le_mul iht hpt.1 ((A.p t).nonneg y) (mul_nonneg (Real.exp_nonneg _) (transQ_nonneg A t))
                _ = Real.exp (schedE (sched A t)) * Real.exp (A.param t).eps * (transQ A t * (A.q t).pmf y) := by ring
          have := hbound h
          by_contra hle0; have hqz : transQ A h = 0 := le_antisymm (not_lt.mp hle0) (transQ_nonneg A h)
          rw [hqz, mul_zero] at this; linarith
        rw [sub_eq_add_neg, Real.exp_add, mul_comm (μ.lam k), ← Real.rpow_def_of_pos (div_pos hppos hqpos)]
        ring
      rw [Finset.sum_congr rfl heq_rpow, ← Finset.mul_sum]
      have hsub_le : ∑ h ∈ S, transP A h * (transP A h / transQ A h) ^ (μ.lam k) * Real.exp (-schedPsi (sched A h) (μ.lam k)) ≤ 1 := by
        calc ∑ h ∈ S, _ ≤ ∑ h ∈ stoppedLeaves A stop T, _ :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun h _ _ =>
                mul_nonneg (mul_nonneg (transP_nonneg A h) (Real.rpow_nonneg (div_nonneg (transP_nonneg A h) (transQ_nonneg A h)) _))
                  (Real.exp_nonneg _))
          _ ≤ 1 := single_tilt_optional_stopping hA (μ.lam k) (le_of_lt (μ.lam_pos k)) stop T
      calc μ.w k * ∑ h ∈ S, _ ≤ μ.w k * 1 := mul_le_mul_of_nonneg_left hsub_le (μ.w_nonneg k)
        _ = μ.w k := mul_one _
    calc ∑ h ∈ S, ENNReal.ofReal (transP A h) *
            ENNReal.ofReal (μ.w k * Real.exp (μ.lam k * Real.log (transP A h / transQ A h) - schedPsi (sched A h) (μ.lam k)))
        = ∑ h ∈ S, ENNReal.ofReal (transP A h *
            (μ.w k * Real.exp (μ.lam k * Real.log (transP A h / transQ A h) - schedPsi (sched A h) (μ.lam k)))) := by
          apply Finset.sum_congr rfl; intro h _; exact (ENNReal.ofReal_mul (transP_nonneg A h)).symm
      _ = ENNReal.ofReal (∑ h ∈ S, transP A h *
            (μ.w k * Real.exp (μ.lam k * Real.log (transP A h / transQ A h) - schedPsi (sched A h) (μ.lam k)))) := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun h _ => mul_nonneg (transP_nonneg A h) (mul_nonneg (μ.w_nonneg k) (Real.exp_nonneg _)))]
      _ ≤ ENNReal.ofReal (μ.w k) := ENNReal.ofReal_le_ofReal hsum_real
  calc ∑' k : ℤ, ∑ h ∈ S, _ ≤ ∑' k : ℤ, ENNReal.ofReal (μ.w k) := ENNReal.tsum_le_tsum hterm
    _ = ENNReal.ofReal (∑' k : ℤ, μ.w k) := (ENNReal.ofReal_tsum_of_nonneg μ.w_nonneg μ.w_summable).symm
    _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal μ.w_sum_le_one
    _ = 1 := ENNReal.ofReal_one

/-- Worst-case hockey-stick ratio `g_s(U) = sup_{x : ℝ} (1 - e^{U - x})_+ / M_s^{(μ)}(x)`. -/
noncomputable def hsRatio (μ : DiscreteMixture) (s : Schedule) (U : ℝ) : ENNReal :=
  ⨆ x : ℝ, ENNReal.ofReal (max (1 - Real.exp (U - x)) 0) / mixM μ s x

/-- **Full Hockey-Stick Mixture Odometer** `U_{δ_g}^{HS,full,μ}(s)` (Equation (8) of `main.tex`). -/
noncomputable def hsFullOdomReal (μ : DiscreteMixture) (δ_g : ℝ) (s : Schedule) : ℝ :=
  sInf {U : ℝ | 0 ≤ U ∧ hsRatio μ s U ≤ ENNReal.ofReal δ_g}

noncomputable def hsFullOdom (μ : DiscreteMixture) (δ_g : ℝ) : Odometer :=
  fun s => ENNReal.ofReal (hsFullOdomReal μ δ_g s)

/-- Sharp hockey-stick conversion constant `c(λ) = λ^λ / (λ + 1)^{λ + 1}`. -/
noncomputable def cHS (lam : ℝ) : ℝ :=
  lam ^ lam / (lam + 1) ^ (lam + 1)

lemma cHS_pos {lam : ℝ} (hlam : 0 < lam) : 0 < cHS lam :=
  div_pos (Real.rpow_pos_of_pos hlam _) (Real.rpow_pos_of_pos (by linarith) _)

/-- **Sharp hockey-stick conversion inequality:** for all `λ > 0` and `U, x : ℝ`,
`max (1 - e^{U - x}) 0 ≤ c(λ) e^{λ(x - U)}`. -/
lemma hs_conversion_ineq {lam : ℝ} (hlam : 0 < lam) (U x : ℝ) :
    max (1 - Real.exp (U - x)) 0 ≤ cHS lam * Real.exp (lam * (x - U)) := by
  by_cases hle : x ≤ U
  · have h1 : 1 - Real.exp (U - x) ≤ 0 := by
      have : 1 ≤ Real.exp (U - x) := Real.one_le_exp (by linarith); linarith
    rw [max_eq_right h1]
    exact mul_nonneg (le_of_lt (cHS_pos hlam)) (Real.exp_nonneg _)
  · push Not at hle
    have h1 : 0 ≤ 1 - Real.exp (U - x) := by
      have : Real.exp (U - x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith); linarith
    rw [max_eq_left h1]
    -- Put `y := e^{U - x} ∈ (0, 1)`; we want `1 - y ≤ c(λ) * y^{-λ}`, i.e. `y^λ * (1 - y) ≤ λ^λ / (λ + 1)^{λ + 1}`!
    -- By Weighted AM-GM (`Real.geom_mean_le_arith_mean2_weighted`), with weights `λ/(λ+1)` and `1/(λ+1)` on `y / (λ/(λ+1))` and `(1-y) / (1/(λ+1))`:
    -- `(y / (λ/(λ+1)))^{λ/(λ+1)} * ((1-y) / (1/(λ+1)))^{1/(λ+1)} ≤ y + (1 - y) = 1`!
    -- Raising to power `λ + 1` gives `y^λ * (1 - y) ≤ (λ/(λ+1))^λ * (1/(λ+1)) = λ^λ / (λ+1)^{λ+1}`!!
    let y := Real.exp (U - x)
    have hy0 : 0 < y := Real.exp_pos _
    have hy1 : y < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hlp1 : 0 < lam + 1 := by linarith
    have hw1 : 0 ≤ lam / (lam + 1) := div_nonneg (le_of_lt hlam) (le_of_lt hlp1)
    have hw2 : 0 ≤ 1 / (lam + 1) := div_nonneg zero_le_one (le_of_lt hlp1)
    have hwsum : lam / (lam + 1) + 1 / (lam + 1) = 1 := by field_simp [ne_of_gt hlp1]
    let a := y / (lam / (lam + 1))
    let b := (1 - y) / (1 / (lam + 1))
    have ha : 0 ≤ a := div_nonneg (le_of_lt hy0) hw1
    have hb : 0 ≤ b := div_nonneg (by linarith) hw2
    have hamgm := Real.geom_mean_le_arith_mean2_weighted hw1 hw2 ha hb hwsum
    have hrhs_eq : lam / (lam + 1) * a + 1 / (lam + 1) * b = 1 := by
      simp only [a, b]; field_simp [ne_of_gt hlam, ne_of_gt hlp1]; ring
    rw [hrhs_eq] at hamgm
    have hpow := Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _))
      hamgm (le_of_lt hlp1)
    rw [Real.one_rpow, Real.mul_rpow (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _),
        ← Real.rpow_mul ha, ← Real.rpow_mul hb,
        div_mul_cancel₀ lam (ne_of_gt hlp1), div_mul_cancel₀ 1 (ne_of_gt hlp1), Real.rpow_one] at hpow
    -- Now simplify `a ^ lam * b ≤ 1` to `y^lam * (1 - y) ≤ cHS lam`!
    have hab_eq : a ^ lam * b = (y ^ lam * (1 - y)) / cHS lam := by
      simp only [a, b, cHS]
      rw [Real.div_rpow (le_of_lt hy0) hw1, Real.div_rpow (le_of_lt hlam) (le_of_lt hlp1),
          Real.rpow_add hlp1, Real.rpow_one]
      field_simp [ne_of_gt (Real.rpow_pos_of_pos hlam lam), ne_of_gt (Real.rpow_pos_of_pos hlp1 lam), ne_of_gt hlp1]
    rw [hab_eq, div_le_one (cHS_pos hlam)] at hpow
    have hylam : y ^ lam = Real.exp (-(lam * (x - U))) := by
      simp only [y, ← Real.exp_mul]; ring_nf
    rw [hylam, Real.exp_neg] at hpow
    have hmul := mul_le_mul_of_nonneg_left hpow (Real.exp_nonneg (lam * (x - U)))
    rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt (Real.exp_pos _)), one_mul, mul_comm] at hmul
    exact hmul

/-- **Closed-form Discrete Hockey-Stick Odometer** `U_{δ_g}^{HS,μ}(s)` (Equation (9) of `main.tex`). -/
noncomputable def hsDiscOdomReal (μ : DiscreteMixture) (δ_g : ℝ) (s : Schedule) : ℝ :=
  max 0 (sInf {u : ℝ | ∃ k : ℤ, 0 < μ.w k ∧
    u = (schedPsi s (μ.lam k) + Real.log (cHS (μ.lam k) / (μ.w k * δ_g))) / μ.lam k})

noncomputable def hsDiscOdom (μ : DiscreteMixture) (δ_g : ℝ) : Odometer :=
  fun s => ENNReal.ofReal (hsDiscOdomReal μ δ_g s)

/-- Helper: `hsRatio μ s U ≤ ENNReal.ofReal δ_g` whenever `U ≥ hsDiscOdomReal μ δ_g s`. -/
lemma hsRatio_le_of_ge_term (μ : DiscreteMixture) {δ_g : ℝ} (hδ0 : 0 < δ_g) (s : Schedule)
    {k : ℤ} (hwk : 0 < μ.w k) {U : ℝ}
    (hU : (schedPsi s (μ.lam k) + Real.log (cHS (μ.lam k) / (μ.w k * δ_g))) / μ.lam k ≤ U) :
    hsRatio μ s U ≤ ENNReal.ofReal δ_g := by
  unfold hsRatio
  apply iSup_le
  intro x
  -- Bound `mixM μ s x ≥ ENNReal.ofReal (w_k * exp(lam_k * x - Ψ_s(lam_k)))`
  have hM_ge : ENNReal.ofReal (μ.w k * Real.exp (μ.lam k * x - schedPsi s (μ.lam k))) ≤ mixM μ s x := by
    unfold mixM; exact le_tsum (f := fun j => ENNReal.ofReal (μ.w j * Real.exp (μ.lam j * x - schedPsi s (μ.lam j)))) k
  have hterm_pos : 0 < μ.w k * Real.exp (μ.lam k * x - schedPsi s (μ.lam k)) :=
    mul_pos hwk (Real.exp_pos _)
  have hM_pos : mixM μ s x ≠ 0 := ne_of_gt (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hterm_pos) hM_ge)
  by_cases htop : mixM μ s x = ⊤
  · rw [htop, ENNReal.div_top]; exact bot_le
  · rw [ENNReal.div_le_iff hM_pos htop]
    have hpt : max (1 - Real.exp (U - x)) 0 ≤
        δ_g * (μ.w k * Real.exp (μ.lam k * x - schedPsi s (μ.lam k))) := by
      have hconv := hs_conversion_ineq (μ.lam_pos k) U x
      have hU' : schedPsi s (μ.lam k) + Real.log (cHS (μ.lam k) / (μ.w k * δ_g)) ≤ μ.lam k * U := by
        have := (div_le_iff₀ (μ.lam_pos k)).mp hU; linarith
      have hexp : cHS (μ.lam k) / (μ.w k * δ_g) * Real.exp (schedPsi s (μ.lam k)) ≤ Real.exp (μ.lam k * U) := by
        calc cHS (μ.lam k) / (μ.w k * δ_g) * Real.exp (schedPsi s (μ.lam k))
            = Real.exp (Real.log (cHS (μ.lam k) / (μ.w k * δ_g)) + schedPsi s (μ.lam k)) := by
              rw [Real.exp_add, Real.exp_log (div_pos (cHS_pos (μ.lam_pos k)) (mul_pos hwk hδ0))]
          _ ≤ Real.exp (μ.lam k * U) := Real.exp_le_exp.mpr (by linarith)
      have hmul : cHS (μ.lam k) * Real.exp (μ.lam k * (x - U)) ≤
          δ_g * (μ.w k * Real.exp (μ.lam k * x - schedPsi s (μ.lam k))) := by
        have hpos1 : 0 < μ.w k * δ_g := mul_pos hwk hδ0
        have h1 : cHS (μ.lam k) * Real.exp (schedPsi s (μ.lam k)) ≤
            (μ.w k * δ_g) * Real.exp (μ.lam k * U) := by
          have := mul_le_mul_of_nonneg_left hexp (le_of_lt hpos1)
          rwa [← mul_assoc, mul_div_cancel₀ _ (ne_of_gt hpos1)] at this
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg (μ.lam k * (x - U) - schedPsi s (μ.lam k)))
        have hlhs : cHS (μ.lam k) * Real.exp (schedPsi s (μ.lam k)) *
            Real.exp (μ.lam k * (x - U) - schedPsi s (μ.lam k)) =
            cHS (μ.lam k) * Real.exp (μ.lam k * (x - U)) := by
          rw [mul_assoc, ← Real.exp_add]; ring_nf
        have hrhs : μ.w k * δ_g * Real.exp (μ.lam k * U) *
            Real.exp (μ.lam k * (x - U) - schedPsi s (μ.lam k)) =
            δ_g * (μ.w k * Real.exp (μ.lam k * x - schedPsi s (μ.lam k))) := by
          rw [mul_assoc (μ.w k * δ_g), ← Real.exp_add]
          have : μ.lam k * U + (μ.lam k * (x - U) - schedPsi s (μ.lam k)) =
              μ.lam k * x - schedPsi s (μ.lam k) := by ring
          rw [this]; ring
        linarith
      exact le_trans hconv hmul
    calc ENNReal.ofReal (max (1 - Real.exp (U - x)) 0)
        ≤ ENNReal.ofReal (δ_g * (μ.w k * Real.exp (μ.lam k * x - schedPsi s (μ.lam k)))) :=
          ENNReal.ofReal_le_ofReal hpt
      _ = ENNReal.ofReal δ_g * ENNReal.ofReal (μ.w k * Real.exp (μ.lam k * x - schedPsi s (μ.lam k))) :=
          ENNReal.ofReal_mul (le_of_lt hδ0)
      _ ≤ ENNReal.ofReal δ_g * mixM μ s x := by gcongr

/-- **Theorem 3(a) (Attainment):** `hsRatio μ s (hsFullOdomReal μ δ_g s) ≤ ENNReal.ofReal δ_g`,
and `0 ≤ hsFullOdomReal μ δ_g s`. -/
theorem hs_full_attains (μ : DiscreteMixture) {δ_g : ℝ} (hδ0 : 0 < δ_g) (s : Schedule) :
    0 ≤ hsFullOdomReal μ δ_g s ∧ hsRatio μ s (hsFullOdomReal μ δ_g s) ≤ ENNReal.ofReal δ_g := by
  let S := {U : ℝ | 0 ≤ U ∧ hsRatio μ s U ≤ ENNReal.ofReal δ_g}
  have hS_ne : S.Nonempty := by
    rcases μ.w_pos_exists with ⟨k₀, hwk₀⟩
    let U0 := max 0 ((schedPsi s (μ.lam k₀) + Real.log (cHS (μ.lam k₀) / (μ.w k₀ * δ_g))) / μ.lam k₀)
    exact ⟨U0, le_max_left _ _, hsRatio_le_of_ge_term μ hδ0 s hwk₀ (le_max_right _ _)⟩
  have hS_bdd : BddBelow S := ⟨0, fun U hU => hU.1⟩
  have hnn : 0 ≤ hsFullOdomReal μ δ_g s := le_csInf hS_ne (fun U hU => hU.1)
  refine ⟨hnn, ?_⟩
  unfold hsRatio
  apply iSup_le
  intro x
  -- For fixed `x`, `U ↦ ENNReal.ofReal (max (1 - e^{U - x}) 0) / mixM μ s x` is continuous in `U`,
  -- and bounded by `ENNReal.ofReal δ_g` for every `U ∈ S`, so it is `≤ ENNReal.ofReal δ_g` at `sInf S`!
  by_cases htop : mixM μ s x = ⊤
  · rw [htop, ENNReal.div_top]; exact bot_le
  · rcases μ.w_pos_exists with ⟨k₀, hwk₀⟩
    have hM_pos : mixM μ s x ≠ 0 := by
      have hle : ENNReal.ofReal (μ.w k₀ * Real.exp (μ.lam k₀ * x - schedPsi s (μ.lam k₀))) ≤ mixM μ s x := by
        unfold mixM; exact le_tsum (f := fun j => ENNReal.ofReal (μ.w j * Real.exp (μ.lam j * x - schedPsi s (μ.lam j)))) k₀
      exact ne_of_gt (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (mul_pos hwk₀ (Real.exp_pos _))) hle)
    rw [ENNReal.div_le_iff hM_pos htop]
    set Ustar := hsFullOdomReal μ δ_g s
    -- Prove `max (1 - e^{Ustar - x}) 0 ≤ δ_g * (mixM μ s x).toReal` by taking `U ∈ S` arbitrarily close to `Ustar`
    have hle_real : max (1 - Real.exp (Ustar - x)) 0 ≤ δ_g * (mixM μ s x).toReal := by
      by_contra hlt
      push Not at hlt
      -- `U ↦ max (1 - e^{U - x}) 0` is continuous at `Ustar`, so for `ε > 0` small enough,
      -- `Ustar + ε` still satisfies `max (1 - e^{Ustar + ε - x}) 0 > δ_g * (mixM μ s x).toReal`
      have hcont : Continuous (fun U : ℝ => max (1 - Real.exp (U - x)) 0) :=
        ((continuous_const.sub (Real.continuous_exp.comp (continuous_id.sub continuous_const))).max continuous_const)
      have hopen : IsOpen {U : ℝ | δ_g * (mixM μ s x).toReal < max (1 - Real.exp (U - x)) 0} :=
        isOpen_lt continuous_const hcont
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen Ustar hlt
      -- Since `Ustar = sInf S`, there exists `U ∈ S` with `U < Ustar + r`
      obtain ⟨U, hU_mem, hU_lt⟩ := exists_lt_of_csInf_lt hS_ne (show Ustar < Ustar + r by linarith)
      have hU_ge : Ustar ≤ U := csInf_le hS_bdd hU_mem
      have hdist : dist U Ustar < r := by
        rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
      have hgt : δ_g * (mixM μ s x).toReal < max (1 - Real.exp (U - x)) 0 := hr_sub hdist
      -- Contradicts `hsRatio μ s U ≤ ENNReal.ofReal δ_g`!
      have hU_ratio : ENNReal.ofReal (max (1 - Real.exp (U - x)) 0) / mixM μ s x ≤ ENNReal.ofReal δ_g :=
        le_trans (le_iSup (fun y => ENNReal.ofReal (max (1 - Real.exp (U - y)) 0) / mixM μ s y) x) hU_mem.2
      rw [ENNReal.div_le_iff hM_pos htop, ← ENNReal.ofReal_toReal htop,
          ← ENNReal.ofReal_mul (le_of_lt hδ0)] at hU_ratio
      have hle' := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (le_of_lt hδ0) ENNReal.toReal_nonneg)).mp hU_ratio
      linarith
    calc ENNReal.ofReal (max (1 - Real.exp (Ustar - x)) 0)
        ≤ ENNReal.ofReal (δ_g * (mixM μ s x).toReal) := ENNReal.ofReal_le_ofReal hle_real
      _ = ENNReal.ofReal δ_g * ENNReal.ofReal (mixM μ s x).toReal := ENNReal.ofReal_mul (le_of_lt hδ0)
      _ = ENNReal.ofReal δ_g * mixM μ s x := by rw [ENNReal.ofReal_toReal htop]

/-- **Theorem 3(a) (`(D2)` validity of Full Hockey-Stick Mixture Odometer):**
`U_{δ_g}^{HS,full,μ}` is a valid pure-DP `(D2)` odometer. -/
theorem hs_full_d2_valid (μ : DiscreteMixture) {δ_g : ℝ} (hδ0 : 0 < δ_g) :
    D2ValidPure δ_g (hsFullOdom μ δ_g) := by
  intro A hA stop T S hsub _
  -- Pointwise bound on each `h ∈ S`: `transP A h - e^{U_h} transQ A h ≤ δ_g * transP A h * M_h`
  let Spos := S.filter (fun h => 0 < transP A h)
  have hsum_le_pos : ∑ h ∈ S, transP A h - ∑ h ∈ S, Real.exp (hsFullOdom μ δ_g (sched A h)).toReal * transQ A h ≤
      ∑ h ∈ Spos, max (transP A h - Real.exp (hsFullOdom μ δ_g (sched A h)).toReal * transQ A h) 0 := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_filter_add_sum_filter_not S (fun h => 0 < transP A h)]
    have hnonpos : ∑ h ∈ S.filter (fun h => ¬ 0 < transP A h),
        (transP A h - Real.exp (hsFullOdom μ δ_g (sched A h)).toReal * transQ A h) ≤ 0 := by
      calc ∑ h ∈ S.filter (fun h => ¬ 0 < transP A h), _
          ≤ ∑ _h ∈ S.filter (fun h => ¬ 0 < transP A h), (0 : ℝ) := by
            apply Finset.sum_le_sum; intro h hh
            have hp0 : transP A h = 0 := le_antisymm (not_lt.mp (Finset.mem_filter.mp hh).2) (transP_nonneg A h)
            rw [hp0]; linarith [mul_nonneg (Real.exp_nonneg (hsFullOdom μ δ_g (sched A h)).toReal) (transQ_nonneg A h)]
        _ = 0 := by simp
    have hpos_le : ∑ h ∈ Spos, (transP A h - Real.exp (hsFullOdom μ δ_g (sched A h)).toReal * transQ A h) ≤
        ∑ h ∈ Spos, max (transP A h - Real.exp (hsFullOdom μ δ_g (sched A h)).toReal * transQ A h) 0 :=
      Finset.sum_le_sum (fun _ _ => le_max_left _ _)
    linarith
  -- Bound the ENNReal sum over `Spos` by `ENNReal.ofReal δ_g * ∑ P(h) M_h ≤ ENNReal.ofReal δ_g`!
  have henn : ENNReal.ofReal (∑ h ∈ Spos, max (transP A h - Real.exp (hsFullOdom μ δ_g (sched A h)).toReal * transQ A h) 0) ≤
      ENNReal.ofReal δ_g := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => le_max_right _ _)]
    have hpt : ∀ h ∈ Spos,
        ENNReal.ofReal (max (transP A h - Real.exp (hsFullOdom μ δ_g (sched A h)).toReal * transQ A h) 0) ≤
        ENNReal.ofReal δ_g * (ENNReal.ofReal (transP A h) * mixM μ (sched A h) (Real.log (transP A h / transQ A h))) := by
      intro h hh
      have hppos : 0 < transP A h := (Finset.mem_filter.mp hh).2
      have hqpos : 0 < transQ A h := by
        have hbound : ∀ h', transP A h' ≤ Real.exp (schedE (sched A h')) * transQ A h' := by
          intro h'; induction h' with
          | nil => simp [transP, transQ, sched, schedE]
          | cons y t iht =>
            have hpt' := (isDP_zero_iff _ _ _).mp (hA t ▸ A.isDP t) y
            simp only [transP, transQ, sched, schedE_append, Real.exp_add]
            have hE1 : schedE [A.param t] = (A.param t).eps := by simp [schedE]
            rw [hE1]
            calc transP A t * (A.p t).pmf y
                ≤ (Real.exp (schedE (sched A t)) * transQ A t) * (Real.exp (A.param t).eps * (A.q t).pmf y) :=
                  mul_le_mul iht hpt'.1 ((A.p t).nonneg y) (mul_nonneg (Real.exp_nonneg _) (transQ_nonneg A t))
              _ = Real.exp (schedE (sched A t)) * Real.exp (A.param t).eps * (transQ A t * (A.q t).pmf y) := by ring
        have := hbound h
        by_contra hle0; have hqz : transQ A h = 0 := le_antisymm (not_lt.mp hle0) (transQ_nonneg A h)
        rw [hqz, mul_zero] at this; linarith
      set U := hsFullOdomReal μ δ_g (sched A h)
      have hatt := hs_full_attains μ hδ0 (sched A h)
      have hU_toReal : (hsFullOdom μ δ_g (sched A h)).toReal = U := ENNReal.toReal_ofReal hatt.1
      rw [hU_toReal]
      set x := Real.log (transP A h / transQ A h)
      have hfactor : max (transP A h - Real.exp U * transQ A h) 0 =
          transP A h * max (1 - Real.exp (U - x)) 0 := by
        rw [mul_max_of_nonneg _ _ (le_of_lt hppos), mul_zero]
        congr 1
        have hexp_eq : Real.exp (U - x) = Real.exp U * (transQ A h / transP A h) := by
          rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_log (div_pos hppos hqpos), inv_div]
        rw [hexp_eq]; field_simp [ne_of_gt hppos]
      rw [hfactor, ENNReal.ofReal_mul (le_of_lt hppos)]
      have hrat : ENNReal.ofReal (max (1 - Real.exp (U - x)) 0) / mixM μ (sched A h) x ≤ ENNReal.ofReal δ_g :=
        le_trans (le_iSup (fun y => ENNReal.ofReal (max (1 - Real.exp (U - y)) 0) / mixM μ (sched A h) y) x) hatt.2
      have hM_pos : mixM μ (sched A h) x ≠ 0 := by
        rcases μ.w_pos_exists with ⟨k₀, hwk₀⟩
        have hle : ENNReal.ofReal (μ.w k₀ * Real.exp (μ.lam k₀ * x - schedPsi (sched A h) (μ.lam k₀))) ≤ mixM μ (sched A h) x := by
          unfold mixM; exact le_tsum (f := fun j => ENNReal.ofReal (μ.w j * Real.exp (μ.lam j * x - schedPsi (sched A h) (μ.lam j)))) k₀
        exact ne_of_gt (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (mul_pos hwk₀ (Real.exp_pos _))) hle)
      have hle_mul : ENNReal.ofReal (max (1 - Real.exp (U - x)) 0) ≤ ENNReal.ofReal δ_g * mixM μ (sched A h) x := by
        by_cases htop : mixM μ (sched A h) x = ⊤
        · rw [htop, ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr hδ0))]; exact le_top
        · exact (ENNReal.div_le_iff hM_pos htop).mp hrat
      calc ENNReal.ofReal (transP A h) * ENNReal.ofReal (max (1 - Real.exp (U - x)) 0)
          ≤ ENNReal.ofReal (transP A h) * (ENNReal.ofReal δ_g * mixM μ (sched A h) x) := by gcongr
        _ = ENNReal.ofReal δ_g * (ENNReal.ofReal (transP A h) * mixM μ (sched A h) x) := by ring
    have hSpos_sub : Spos ⊆ (stoppedLeaves A stop T).filter (fun h => 0 < transP A h) :=
      Finset.filter_subset_filter _ hsub
    calc ∑ h ∈ Spos, ENNReal.ofReal (max (transP A h - Real.exp (hsFullOdom μ δ_g (sched A h)).toReal * transQ A h) 0)
        ≤ ∑ h ∈ Spos, ENNReal.ofReal δ_g * (ENNReal.ofReal (transP A h) * mixM μ (sched A h) (Real.log (transP A h / transQ A h))) :=
          Finset.sum_le_sum hpt
      _ = ENNReal.ofReal δ_g * ∑ h ∈ Spos, ENNReal.ofReal (transP A h) * mixM μ (sched A h) (Real.log (transP A h / transQ A h)) := by
          rw [Finset.mul_sum]
      _ ≤ ENNReal.ofReal δ_g * ∑ h ∈ (stoppedLeaves A stop T).filter (fun h => 0 < transP A h),
            ENNReal.ofReal (transP A h) * mixM μ (sched A h) (Real.log (transP A h / transQ A h)) := by
          gcongr
      _ ≤ ENNReal.ofReal δ_g * 1 := by gcongr; exact hs_mixture_optional_stopping μ hA stop T
      _ = ENNReal.ofReal δ_g := mul_one _
  have hreal_le := (ENNReal.ofReal_le_ofReal_iff (le_of_lt hδ0)).mp henn
  linarith

/-- **Theorem 3(a) (Domination):** `U_{δ_g}^{HS,full,μ}(s) ≤ U_{δ_g}^{HS,μ}(s)` and
`U_{δ_g}^{HS,μ}` is a valid pure-DP `(D2)` odometer. -/
theorem hs_full_le_hs_disc (μ : DiscreteMixture) {δ_g : ℝ} (hδ0 : 0 < δ_g) (s : Schedule) :
    hsFullOdomReal μ δ_g s ≤ hsDiscOdomReal μ δ_g s := by
  let Tset := {u : ℝ | ∃ k : ℤ, 0 < μ.w k ∧
    u = (schedPsi s (μ.lam k) + Real.log (cHS (μ.lam k) / (μ.w k * δ_g))) / μ.lam k}
  have hT_ne : Tset.Nonempty := by
    rcases μ.w_pos_exists with ⟨k₀, hwk₀⟩
    exact ⟨_, k₀, hwk₀, rfl⟩
  let S := {U : ℝ | 0 ≤ U ∧ hsRatio μ s U ≤ ENNReal.ofReal δ_g}
  have hS_bdd : BddBelow S := ⟨0, fun U hU => hU.1⟩
  unfold hsFullOdomReal hsDiscOdomReal
  -- If `Tset` is not bounded below, `sInf Tset = 0`, wait: `sInf` of an unbounded-below set in ℝ is 0;
  -- even better: show `hsFullOdomReal μ δ_g s ≤ max 0 u` for every `u ∈ Tset`, AND if `¬BddBelow Tset`
  -- then `∀ ε > 0, ∃ u ∈ Tset, u < 0`, so `hsFullOdomReal = 0 ≤ max 0 (sInf Tset)`!
  by_cases hbdd : BddBelow Tset
  · have hle_all : ∀ u ∈ Tset, hsFullOdomReal μ δ_g s ≤ max 0 u := by
      rintro u ⟨k, hwk, rfl⟩
      apply csInf_le hS_bdd
      exact ⟨le_max_left _ _, hsRatio_le_of_ge_term μ hδ0 s hwk (le_max_right _ _)⟩
    -- Since `sInf Tset` is the greatest lower bound of `Tset`, `max 0 (sInf Tset) = sInf (max 0 '' Tset)`!
    by_cases hpos : 0 ≤ sInf Tset
    · rw [max_eq_right hpos]
      apply le_csInf hT_ne
      intro u hu
      have h1 := hle_all u hu
      have hu_nn : 0 ≤ u := le_trans hpos (csInf_le hbdd hu)
      rwa [max_eq_right hu_nn] at h1
    · push Not at hpos
      rw [max_eq_left (le_of_lt hpos)]
      obtain ⟨u, hu, hu_lt⟩ := exists_lt_of_csInf_lt hT_ne hpos
      have h1 := hle_all u hu
      rwa [max_eq_left (le_of_lt hu_lt)] at h1
  · -- `Tset` is unbounded below: there exists `u ∈ Tset` with `u ≤ 0`, so `0 ∈ S`, hence `sInf S = 0 ≤ max 0 _`!
    have hex_neg : ∃ u ∈ Tset, u ≤ 0 := by
      by_contra h; push Not at h
      exact hbdd ⟨0, fun u hu => le_of_lt (h u hu)⟩
    rcases hex_neg with ⟨u, ⟨k, hwk, rfl⟩, hu0⟩
    have h0S : (0 : ℝ) ∈ S := ⟨le_rfl, hsRatio_le_of_ge_term μ hδ0 s hwk hu0⟩
    have hle0 : sInf S ≤ 0 := csInf_le hS_bdd h0S
    exact le_trans hle0 (le_max_left _ _)

theorem hs_disc_d2_valid (μ : DiscreteMixture) {δ_g : ℝ} (hδ0 : 0 < δ_g) :
    D2ValidPure δ_g (hsDiscOdom μ δ_g) := by
  intro A hA stop T S hsub hfin
  have hfull := hs_full_d2_valid μ hδ0 A hA stop T S hsub (fun h _ => ENNReal.ofReal_ne_top)
  have hexp_ge : ∑ h ∈ S, Real.exp (hsFullOdom μ δ_g (sched A h)).toReal * transQ A h ≤
      ∑ h ∈ S, Real.exp (hsDiscOdom μ δ_g (sched A h)).toReal * transQ A h := by
    apply Finset.sum_le_sum; intro h _
    apply mul_le_mul_of_nonneg_right _ (transQ_nonneg A h)
    apply Real.exp_le_exp.mpr
    rw [hsFullOdom, hsDiscOdom, ENNReal.toReal_ofReal (hs_full_attains μ hδ0 _).1,
        ENNReal.toReal_ofReal (show 0 ≤ hsDiscOdomReal μ δ_g (sched A h) from le_max_left _ _)]
    exact hs_full_le_hs_disc μ hδ0 _
  linarith

/-! ## Theorem 3(b): Hellinger Submartingale, Le Cam TV Bound, and Zero-Region Gluing -/

/-- Elementary bound `cosh(x) ≤ exp(x² / 2)` for all `x ∈ ℝ`. -/
lemma cosh_le_exp_sq_div_two (x : ℝ) : Real.cosh x ≤ Real.exp (x ^ 2 / 2) := by
  -- Suffices for `x ≥ 0` by symmetry of `cosh` and `x^2`
  wlog hx : 0 ≤ x generalizing x
  · have := this (-x) (by linarith)
    simpa [Real.cosh_neg] using this
  -- Compare derivatives of `f(t) = exp(t^2/2) - cosh(t)`? Easier: `log(cosh t) ≤ t^2 / 2`!
  -- Derivative of `t^2 / 2 - log(cosh t)` is `t - tanh(t) ≥ 0` by `tanh_le_self`!
  have hlog : Real.log (Real.cosh x) ≤ x ^ 2 / 2 := by
    have hderiv : ∀ u ∈ Set.Icc (0 : ℝ) x,
        HasDerivAt (fun r => r ^ 2 / 2 - Real.log (Real.cosh r)) (u - Real.tanh u) u := by
      intro u _
      have h1 : HasDerivAt (fun r => r ^ 2 / 2) u u := by simpa using (hasDerivAt_pow 2 u).div_const 2
      have h2 : HasDerivAt (fun r => Real.log (Real.cosh r)) (Real.tanh u) u := by
        have hc := (Real.hasDerivAt_cosh u).log (ne_of_gt (Real.cosh_pos u))
        rwa [← Real.tanh_eq_sinh_div_cosh] at hc
      exact h1.sub h2
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      (fun u hu => (hderiv u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hderiv u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        have hu' : u ∈ Set.Icc (0 : ℝ) x := interior_subset hu
        rw [(hderiv u hu').deriv]
        linarith [tanh_le_self hu'.1])
    have hle := hmono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
    simp only [zero_pow (by decide : 2 ≠ 0), zero_div, Real.cosh_zero, Real.log_one, sub_zero] at hle
    linarith
  calc Real.cosh x = Real.exp (Real.log (Real.cosh x)) := (Real.exp_log (Real.cosh_pos x)).symm
    _ ≤ Real.exp (x ^ 2 / 2) := Real.exp_le_exp.mpr hlog

/-- Single-step Hellinger affinity lower bound for pure `(ε, 0)`-DP:
`∑_y √(p(y) q(y)) ≥ (cosh(ε / 2))⁻¹ ≥ exp(-ε² / 8)`. -/
lemma hellinger_step_lower_bound {ε : ℝ} (hε : 0 ≤ ε) {p q : FinDist} (hdp : IsDP ε 0 p q) :
    (Real.cosh (ε / 2))⁻¹ ≤ ∑ y ∈ p.supp ∪ q.supp, Real.sqrt (p.pmf y * q.pmf y) := by
  have hpt := (isDP_zero_iff ε p q).mp hdp
  -- Pointwise: `2 * cosh(ε/2) * √(p(y) q(y)) ≥ p(y) + q(y)` because `(e^{ε/2} √p - √q)(√q - e^{-ε/2} √p) ≥ 0`!
  have hpw : ∀ y, p.pmf y + q.pmf y ≤ 2 * Real.cosh (ε / 2) * Real.sqrt (p.pmf y * q.pmf y) := by
    intro y
    have hp := p.nonneg y
    have hq := q.nonneg y
    have h1 : Real.sqrt (q.pmf y) ≤ Real.exp (ε / 2) * Real.sqrt (p.pmf y) := by
      have hsq : q.pmf y ≤ (Real.exp (ε / 2)) ^ 2 * p.pmf y := by
        rw [← Real.exp_nat_mul]; ring_nf; exact (hpt y).2
      calc Real.sqrt (q.pmf y) ≤ Real.sqrt ((Real.exp (ε / 2)) ^ 2 * p.pmf y) := Real.sqrt_le_sqrt hsq
        _ = Real.exp (ε / 2) * Real.sqrt (p.pmf y) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_nonneg _)]
    have h2 : Real.sqrt (p.pmf y) ≤ Real.exp (ε / 2) * Real.sqrt (q.pmf y) := by
      have hsq : p.pmf y ≤ (Real.exp (ε / 2)) ^ 2 * q.pmf y := by
        rw [← Real.exp_nat_mul]; ring_nf; exact (hpt y).1
      calc Real.sqrt (p.pmf y) ≤ Real.sqrt ((Real.exp (ε / 2)) ^ 2 * q.pmf y) := Real.sqrt_le_sqrt hsq
        _ = Real.exp (ε / 2) * Real.sqrt (q.pmf y) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_nonneg _)]
    have hprod_nn : 0 ≤ (Real.exp (ε / 2) * Real.sqrt (p.pmf y) - Real.sqrt (q.pmf y)) *
        (Real.sqrt (q.pmf y) - Real.exp (-(ε / 2)) * Real.sqrt (p.pmf y)) := by
      apply mul_nonneg (by linarith)
      have hmul := mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg (-(ε / 2)))
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul
      linarith
    have h2cosh : 2 * Real.cosh (ε / 2) = Real.exp (ε / 2) + Real.exp (-(ε / 2)) := by
      rw [Real.cosh_eq]; ring
    rw [h2cosh, Real.sqrt_mul hp]
    have hsp : Real.sqrt (p.pmf y) * Real.sqrt (p.pmf y) = p.pmf y := Real.mul_self_sqrt hp
    have hsq : Real.sqrt (q.pmf y) * Real.sqrt (q.pmf y) = q.pmf y := Real.mul_self_sqrt hq
    have hexp_cancel : Real.exp (ε / 2) * Real.exp (-(ε / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith [hsp, hsq, hexp_cancel]
  have hsum : 2 ≤ 2 * Real.cosh (ε / 2) * ∑ y ∈ p.supp ∪ q.supp, Real.sqrt (p.pmf y * q.pmf y) := by
    calc (2 : ℝ) = ∑ y ∈ p.supp ∪ q.supp, p.pmf y + ∑ y ∈ p.supp ∪ q.supp, q.pmf y := by
          rw [p.sum_of_subset Finset.subset_union_left, q.sum_of_subset Finset.subset_union_right]; ring
      _ = ∑ y ∈ p.supp ∪ q.supp, (p.pmf y + q.pmf y) := (Finset.sum_add_distrib).symm
      _ ≤ ∑ y ∈ p.supp ∪ q.supp, (2 * Real.cosh (ε / 2) * Real.sqrt (p.pmf y * q.pmf y)) :=
          Finset.sum_le_sum (fun y _ => hpw y)
      _ = 2 * Real.cosh (ε / 2) * ∑ y ∈ p.supp ∪ q.supp, Real.sqrt (p.pmf y * q.pmf y) :=
          (Finset.mul_sum _ _ _).symm
  rw [inv_le_iff_one_le_mul₀' (Real.cosh_pos _)]
  linarith

/-- Stopped Hellinger affinity lower bound: for any pure-DP `A`, `V > 0`, and stopping rule `stop`
keeping `v_t ≤ V` on every stopped leaf:
`exp(-V / 8) ≤ ∑_{h ∈ leaves} √(P(h) Q(h))`. -/
lemma hellinger_stopped_lower_bound {A : AdaptiveAdversary} (hA : A.IsPure)
    {V : ℝ} (stop : StoppingRule) (T : ℕ)
    (hV : ∀ h ∈ stoppedLeaves A stop T, schedV (sched A h) ≤ V) :
    Real.exp (-V / 8) ≤ ∑ h ∈ stoppedLeaves A stop T, Real.sqrt (transP A h * transQ A h) := by
  -- Prove the exact submartingale invariant: `1 ≤ ∑_h √(P(h) Q(h)) * exp(v(h) / 8)`!
  have hsubmart : ∀ n, 1 ≤ ∑ h ∈ stoppedLeaves A stop n,
      Real.sqrt (transP A h * transQ A h) * Real.exp (schedV (sched A h) / 8) := by
    intro n
    induction n with
    | zero => simp [stoppedLeaves, transP, transQ, sched, schedV]
    | succ n ih =>
      unfold stoppedLeaves
      rw [Finset.sum_biUnion (stoppedLeaves_disjoint_step A stop n)]
      have hstep : ∀ h ∈ stoppedLeaves A stop n,
          Real.sqrt (transP A h * transQ A h) * Real.exp (schedV (sched A h) / 8) ≤
          ∑ x ∈ (if stop h then {h} else ((A.p h).supp ∪ (A.q h).supp).image (fun y => y :: h)),
            Real.sqrt (transP A x * transQ A x) * Real.exp (schedV (sched A x) / 8) := by
        intro h _
        by_cases hs : stop h = true
        · simp [hs]
        · simp only [hs, Bool.false_eq_true, ↓reduceIte]
          rw [Finset.sum_image (fun a _ b _ hab => (List.cons.inj hab).1)]
          have hdp0 : IsDP (A.param h).eps 0 (A.p h) (A.q h) := hA h ▸ A.isDP h
          have hhel := hellinger_step_lower_bound (A.param h).eps_nonneg hdp0
          have hcosh : Real.exp (-((A.param h).eps ^ 2 / 8)) ≤ (Real.cosh ((A.param h).eps / 2))⁻¹ := by
            rw [Real.exp_neg]
            apply inv_anti₀ (Real.cosh_pos _)
            have := cosh_le_exp_sq_div_two ((A.param h).eps / 2)
            convert this using 2; ring
          have h1 : 1 ≤ Real.exp ((A.param h).eps ^ 2 / 8) *
              ∑ y ∈ (A.p h).supp ∪ (A.q h).supp, Real.sqrt ((A.p h).pmf y * (A.q h).pmf y) := by
            have := mul_le_mul_of_nonneg_left (le_trans hcosh hhel) (Real.exp_nonneg ((A.param h).eps ^ 2 / 8))
            rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
          have hfactor : ∑ y ∈ (A.p h).supp ∪ (A.q h).supp,
              Real.sqrt (transP A (y :: h) * transQ A (y :: h)) * Real.exp (schedV (sched A (y :: h)) / 8) =
              (Real.sqrt (transP A h * transQ A h) * Real.exp (schedV (sched A h) / 8)) *
              (Real.exp ((A.param h).eps ^ 2 / 8) *
                ∑ y ∈ (A.p h).supp ∪ (A.q h).supp, Real.sqrt ((A.p h).pmf y * (A.q h).pmf y)) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro y _
            simp only [transP, transQ, sched, schedV_append]
            have hV1 : schedV [A.param h] = (A.param h).eps ^ 2 := by simp [schedV]
            rw [hV1, add_div, Real.exp_add]
            have hmul : transP A h * (A.p h).pmf y * (transQ A h * (A.q h).pmf y) =
                (transP A h * transQ A h) * ((A.p h).pmf y * (A.q h).pmf y) := by ring
            rw [hmul, Real.sqrt_mul (mul_nonneg (transP_nonneg A h) (transQ_nonneg A h))]
            ring
          rw [hfactor]
          have hpref_nn : 0 ≤ Real.sqrt (transP A h * transQ A h) * Real.exp (schedV (sched A h) / 8) :=
            mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _)
          calc _ = (Real.sqrt (transP A h * transQ A h) * Real.exp (schedV (sched A h) / 8)) * 1 := (mul_one _).symm
            _ ≤ _ := mul_le_mul_of_nonneg_left h1 hpref_nn
      exact le_trans ih (Finset.sum_le_sum hstep)
  have h1 := hsubmart T
  have h2 : ∑ h ∈ stoppedLeaves A stop T,
      Real.sqrt (transP A h * transQ A h) * Real.exp (schedV (sched A h) / 8) ≤
      Real.exp (V / 8) * ∑ h ∈ stoppedLeaves A stop T, Real.sqrt (transP A h * transQ A h) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro h hh
    rw [mul_comm (Real.exp (V / 8))]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hV h hh])) (Real.sqrt_nonneg _)
  have h3 := mul_le_mul_of_nonneg_left (le_trans h1 h2) (Real.exp_nonneg (-V / 8))
  rw [mul_one, ← mul_assoc, ← Real.exp_add, show -V / 8 + V / 8 = 0 by ring, Real.exp_zero, one_mul] at h3
  exact h3

/-- **Theorem 3(b) (Le Cam TV bound, Equation (10) of `main.tex`):**
For any pure-DP adversary `A`, `V ≥ 0`, stopping rule `stop` keeping `v_t ≤ V`, and any event `S`:
`P(S) - Q(S) ≤ √(1 - exp(-V / 4)) ≤ √V / 2`. -/
theorem hellinger_le_cam_tv_bound {A : AdaptiveAdversary} (hA : A.IsPure)
    {V : ℝ} (hV0 : 0 ≤ V) (stop : StoppingRule) (T : ℕ)
    (hV : ∀ h ∈ stoppedLeaves A stop T, schedV (sched A h) ≤ V)
    {S : Finset (List ℕ)} (hS : S ⊆ stoppedLeaves A stop T) :
    ∑ h ∈ S, transP A h - ∑ h ∈ S, transQ A h ≤ Real.sqrt (1 - Real.exp (-V / 4)) ∧
      Real.sqrt (1 - Real.exp (-V / 4)) ≤ Real.sqrt V / 2 := by
  let L := stoppedLeaves A stop T
  let H := ∑ h ∈ L, Real.sqrt (transP A h * transQ A h)
  have hH_ge : Real.exp (-V / 8) ≤ H := hellinger_stopped_lower_bound hA stop T hV
  have hH_le1 : H ≤ 1 := by
    have hpw : ∀ h ∈ L, Real.sqrt (transP A h * transQ A h) ≤ (transP A h + transQ A h) / 2 := by
      intro h _
      have hp := transP_nonneg A h
      have hq := transQ_nonneg A h
      have hsq : 0 ≤ (Real.sqrt (transP A h) - Real.sqrt (transQ A h)) ^ 2 := sq_nonneg _
      rw [Real.sqrt_mul hp]
      have h1 := Real.mul_self_sqrt hp
      have h2 := Real.mul_self_sqrt hq
      nlinarith
    calc H ≤ ∑ h ∈ L, (transP A h + transQ A h) / 2 := Finset.sum_le_sum hpw
      _ = (∑ h ∈ L, transP A h + ∑ h ∈ L, transQ A h) / 2 := by
          rw [← Finset.sum_div, Finset.sum_add_distrib]
      _ = 1 := by rw [sum_stoppedLeaves_transP, sum_stoppedLeaves_transQ]; norm_num
  -- Le Cam: `2 * (P(S) - Q(S)) ≤ ∑_{h ∈ L} |P(h) - Q(h)| ≤ 2 √(1 - H²)`
  have hle_abs : 2 * (∑ h ∈ S, transP A h - ∑ h ∈ S, transQ A h) ≤ ∑ h ∈ L, |transP A h - transQ A h| := by
    have hcomp : ∑ h ∈ S, (transP A h - transQ A h) + ∑ h ∈ L \ S, (transP A h - transQ A h) = 0 := by
      rw [add_comm, Finset.sum_sdiff hS, Finset.sum_sub_distrib, sum_stoppedLeaves_transP, sum_stoppedLeaves_transQ, sub_self]
    have h1 : ∑ h ∈ S, (transP A h - transQ A h) ≤ ∑ h ∈ S, |transP A h - transQ A h| :=
      Finset.sum_le_sum (fun _ _ => le_abs_self _)
    have h2 : -(∑ h ∈ L \ S, (transP A h - transQ A h)) ≤ ∑ h ∈ L \ S, |transP A h - transQ A h| := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum (fun _ _ => neg_le_abs _)
    have htot_abs : ∑ h ∈ S, |transP A h - transQ A h| + ∑ h ∈ L \ S, |transP A h - transQ A h| =
        ∑ h ∈ L, |transP A h - transQ A h| := by rw [add_comm]; exact Finset.sum_sdiff hS
    rw [← Finset.sum_sub_distrib]
    linarith
  -- Cauchy-Schwarz: `(∑ |P - Q|)² ≤ (∑ (√P - √Q)²) * (∑ (√P + √Q)²) = (2 - 2H)(2 + 2H) = 4(1 - H²)`
  have hcs : (∑ h ∈ L, |transP A h - transQ A h|) ^ 2 ≤ 4 * (1 - H ^ 2) := by
    have hfact : ∀ h ∈ L, |transP A h - transQ A h| =
        |Real.sqrt (transP A h) - Real.sqrt (transQ A h)| * (Real.sqrt (transP A h) + Real.sqrt (transQ A h)) := by
      intro h _
      have hp := transP_nonneg A h
      have hq := transQ_nonneg A h
      rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg (transP A h)) (Real.sqrt_nonneg (transQ A h))),
          ← abs_mul]
      congr 1
      have h1 := Real.mul_self_sqrt hp
      have h2 := Real.mul_self_sqrt hq
      nlinarith
    rw [Finset.sum_congr rfl hfact]
    have hcs_raw := Finset.sum_mul_sq_le_sq_mul_sq L
      (fun h => |Real.sqrt (transP A h) - Real.sqrt (transQ A h)|)
      (fun h => Real.sqrt (transP A h) + Real.sqrt (transQ A h))
    have hsum1 : ∑ h ∈ L, |Real.sqrt (transP A h) - Real.sqrt (transQ A h)| ^ 2 = 2 - 2 * H := by
      have hpw : ∀ h ∈ L, |Real.sqrt (transP A h) - Real.sqrt (transQ A h)| ^ 2 =
          transP A h + transQ A h - 2 * Real.sqrt (transP A h * transQ A h) := by
        intro h _
        rw [sq_abs, Real.sqrt_mul (transP_nonneg A h)]
        have h1 := Real.mul_self_sqrt (transP_nonneg A h)
        have h2 := Real.mul_self_sqrt (transQ_nonneg A h)
        nlinarith
      rw [Finset.sum_congr rfl hpw, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          sum_stoppedLeaves_transP, sum_stoppedLeaves_transQ]
      ring
    have hsum2 : ∑ h ∈ L, (Real.sqrt (transP A h) + Real.sqrt (transQ A h)) ^ 2 = 2 + 2 * H := by
      have hpw : ∀ h ∈ L, (Real.sqrt (transP A h) + Real.sqrt (transQ A h)) ^ 2 =
          transP A h + transQ A h + 2 * Real.sqrt (transP A h * transQ A h) := by
        intro h _
        rw [Real.sqrt_mul (transP_nonneg A h)]
        have h1 := Real.mul_self_sqrt (transP_nonneg A h)
        have h2 := Real.mul_self_sqrt (transQ_nonneg A h)
        nlinarith
      rw [Finset.sum_congr rfl hpw, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          sum_stoppedLeaves_transP, sum_stoppedLeaves_transQ]
      ring
    rw [hsum1, hsum2] at hcs_raw
    linarith
  have hH2 : Real.exp (-V / 4) ≤ H ^ 2 := by
    have heq : Real.exp (-V / 4) = (Real.exp (-V / 8)) ^ 2 := by
      rw [sq, ← Real.exp_add]; ring_nf
    rw [heq]
    nlinarith [Real.exp_pos (-V / 8)]
  have h1 : ∑ h ∈ S, transP A h - ∑ h ∈ S, transQ A h ≤ Real.sqrt (1 - Real.exp (-V / 4)) := by
    by_cases hneg : ∑ h ∈ S, transP A h - ∑ h ∈ S, transQ A h ≤ 0
    · exact le_trans hneg (Real.sqrt_nonneg _)
    · push Not at hneg
      have hsq : (∑ h ∈ S, transP A h - ∑ h ∈ S, transQ A h) ^ 2 ≤ 1 - Real.exp (-V / 4) := by
        have habs_nn : 0 ≤ ∑ h ∈ L, |transP A h - transQ A h| :=
          Finset.sum_nonneg (fun _ _ => abs_nonneg _)
        have hsq1 : (2 * (∑ h ∈ S, transP A h - ∑ h ∈ S, transQ A h)) ^ 2 ≤ (∑ h ∈ L, |transP A h - transQ A h|) ^ 2 :=
          pow_le_pow_left₀ (by linarith) hle_abs 2
        nlinarith
      calc ∑ h ∈ S, transP A h - ∑ h ∈ S, transQ A h
          = Real.sqrt ((∑ h ∈ S, transP A h - ∑ h ∈ S, transQ A h) ^ 2) := (Real.sqrt_sq (le_of_lt hneg)).symm
        _ ≤ Real.sqrt (1 - Real.exp (-V / 4)) := Real.sqrt_le_sqrt hsq
  have h2 : Real.sqrt (1 - Real.exp (-V / 4)) ≤ Real.sqrt V / 2 := by
    have hexp : 1 - Real.exp (-V / 4) ≤ V / 4 := by
      have := Real.add_one_le_exp (-V / 4); linarith
    calc Real.sqrt (1 - Real.exp (-V / 4)) ≤ Real.sqrt (V / 4) := Real.sqrt_le_sqrt hexp
      _ = Real.sqrt V / 2 := by rw [Real.sqrt_div hV0]; norm_num
  exact ⟨h1, h2⟩

/-- Glued zero-region Hockey-Stick Mixture Odometer: `0` on `v(s) ≤ 4 δ₁²`,
and `U_{δ_g - δ₁}^{HS,full,μ}(s)` on `v(s) > 4 δ₁²`. -/
noncomputable def hsGluedOdom (μ : DiscreteMixture) (δ_g δ₁ : ℝ) : Odometer :=
  fun s => if schedV s ≤ 4 * δ₁ ^ 2 then 0 else hsFullOdom μ (δ_g - δ₁) s

/-- **Theorem 3(b) (Zero-region glued `(D2)` validity):** for any `δ₁ ∈ (0, δ_g)`,
outputting `0` on `v_t ≤ 4 δ₁²` and `U_{δ_g - δ₁}^{HS,full,μ}` on `v_t > 4 δ₁²`
yields a valid pure-DP `(D2)` odometer. -/
theorem hs_glued_zero_region_d2_valid (μ : DiscreteMixture) {δ_g δ₁ : ℝ}
    (hδ₁0 : 0 < δ₁) (hδ₁g : δ₁ < δ_g) :
    D2ValidPure δ_g (hsGluedOdom μ δ_g δ₁) := by
  intro A hA stop T S hsub _
  let V := 4 * δ₁ ^ 2
  have hV0 : 0 ≤ V := by positivity
  let S1 := S.filter (fun h => schedV (sched A h) ≤ V)
  let S2 := S.filter (fun h => ¬ schedV (sched A h) ≤ V)
  -- Split `S = S1 ∪ S2`
  have hsplitP : ∑ h ∈ S, transP A h = ∑ h ∈ S1, transP A h + ∑ h ∈ S2, transP A h :=
    (Finset.sum_filter_add_sum_filter_not S (fun h => schedV (sched A h) ≤ V) (transP A)).symm
  have hsplitQ : ∑ h ∈ S, Real.exp (hsGluedOdom μ δ_g δ₁ (sched A h)).toReal * transQ A h =
      ∑ h ∈ S1, transQ A h +
      ∑ h ∈ S2, Real.exp (hsFullOdom μ (δ_g - δ₁) (sched A h)).toReal * transQ A h := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun h => schedV (sched A h) ≤ V)]
    congr 1
    · apply Finset.sum_congr rfl; intro h hh
      simp [hsGluedOdom, V, (Finset.mem_filter.mp hh).2]
    · apply Finset.sum_congr rfl; intro h hh
      simp [hsGluedOdom, V, (Finset.mem_filter.mp hh).2]
  rw [hsplitP, hsplitQ]
  -- Bound `S1` by `δ₁` via `hellinger_le_cam_tv_bound` on `stopV h := stop h || decide (schedV (sched A h ++ [A.param h]) > V)`!
  let stopV : StoppingRule := fun h => stop h || decide (schedV (sched A h ++ [A.param h]) > V)
  have hV_cap : ∀ n, ∀ h ∈ stoppedLeaves A stopV n, schedV (sched A h) ≤ V := by
    intro n; induction n with
    | zero => intro h hh; simp [stoppedLeaves] at hh; rw [hh, sched, schedV_nil]; exact hV0
    | succ n ih =>
      intro h hh
      simp only [stoppedLeaves, Finset.mem_biUnion] at hh
      rcases hh with ⟨h', hh', hh⟩
      by_cases hs : stopV h' = true
      · simp [hs] at hh; rw [hh]; exact ih h' hh'
      · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hh
        rcases Finset.mem_image.mp hh with ⟨y, _, rfl⟩
        simp only [stopV, Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hs
        simpa [sched] using hs.2
  have hS1_sub : S1 ⊆ stoppedLeaves A stopV T := by
    have hgen : ∀ n, ∀ h ∈ stoppedLeaves A stop n, schedV (sched A h) ≤ V →
        h ∈ stoppedLeaves A stopV n := by
      intro n; induction n with
      | zero => intro h hh _; simpa [stoppedLeaves] using hh
      | succ n ihn =>
        intro h hh hVh
        simp only [stoppedLeaves, Finset.mem_biUnion] at hh ⊢
        rcases hh with ⟨h', hh', hh⟩
        by_cases hs : stop h' = true
        · simp [hs] at hh; rw [hh] at hVh ⊢
          exact ⟨h', ihn h' hh' hVh, by simp [stopV, hs]⟩
        · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hh
          rcases Finset.mem_image.mp hh with ⟨y, hy, rfl⟩
          have hVh' : schedV (sched A h') ≤ V := by
            have h1 : schedV (sched A h') ≤ schedV (sched A h' ++ [A.param h']) := by
              rw [schedV_append]; simp [schedV]; exact sq_nonneg _
            linarith [show schedV (sched A (y :: h')) = schedV (sched A h' ++ [A.param h']) from rfl]
          refine ⟨h', ihn h' hh' hVh', ?_⟩
          have hs' : stopV h' = false := by
            simp only [stopV, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt]
            exact ⟨by cases h : stop h' <;> simp_all, by simpa [sched] using hVh⟩
          simp only [hs', Bool.false_eq_true, ↓reduceIte, Finset.mem_image]
          exact ⟨y, hy, rfl⟩
    intro h hh
    exact hgen T h (hsub (Finset.mem_filter.mp hh).1) (Finset.mem_filter.mp hh).2
  have htv := hellinger_le_cam_tv_bound hA hV0 stopV T (hV_cap T) hS1_sub
  have hsqrtV : Real.sqrt V / 2 = δ₁ := by
    simp only [V]
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), Real.sqrt_sq (le_of_lt hδ₁0)]
    norm_num
  have hS1_le : ∑ h ∈ S1, transP A h - ∑ h ∈ S1, transQ A h ≤ δ₁ := by
    have := le_trans htv.1 htv.2; rwa [hsqrtV] at this
  -- Bound `S2` by `δ_g - δ₁` via `hs_full_d2_valid`!
  have hS2_le : ∑ h ∈ S2, transP A h -
      ∑ h ∈ S2, Real.exp (hsFullOdom μ (δ_g - δ₁) (sched A h)).toReal * transQ A h ≤ δ_g - δ₁ :=
    hs_full_d2_valid μ (by linarith) A hA stop T S2
      ((Finset.filter_subset _ _).trans hsub) (fun _ _ => ENNReal.ofReal_ne_top)
  linarith

end InfoTheory.PaperProofs.DpAdaptiveOdometerBounds
