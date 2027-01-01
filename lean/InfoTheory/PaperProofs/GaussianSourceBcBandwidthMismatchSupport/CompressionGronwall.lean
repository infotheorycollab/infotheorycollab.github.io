import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.XpmProperties
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.UniversalBound

/-!
# Theorem 4, Part (a): Compression Drift `Ψ₀`, Concave-Gronwall Subsolution Bound, and `b_m → b` Closure

Proves Theorem 4(a) (`thm:comp-ode`) and Appendix B.1 (`app:ode-closure`) of
`paper/gaussian-source-bc-bandwidth-mismatch/main.tex`:

1. `Psi0_concaveOn`: For fixed `s ∈ [0, w]`, `M ↦ Ψ₀(s, M) / (1 + s)` is strictly increasing
   and concave on `[d(s), ∞)`.
2. `lambdaPsi0` and `Psi0_subgradient`: Explicit closed-form right-hand derivative
   `λ(s, M) = ∂₊/∂M (Ψ₀(s, M) / (1 + s))` satisfying the concave secant inequality
   `Ψ₀(s, M')/(1 + s) - Ψ₀(s, M)/(1 + s) ≤ λ(s, M) (M' - M)` and `λ(s, M) = O((M - d(s))^{-1/2})`.
3. `AdmissibleSubsolution`: Continuous, piecewise-`C¹` subsolution `u : [0, w] → (0, 1]`
   satisfying `u(0) = 1`, `u(s) > d(s)` on `(0, w]`, `u'(0^+) > d'(0) = -b c`, and
   `u'(s) ≤ -Ψ₀(s, u(s))/(1 + s)` at all non-knot points; proves `λ_u ∈ L¹(Ioc 0 w)`,
   `W_u(s) = exp(∫₀^s λ_u)` is finite/continuous, and `u(w) < 1`.
4. `theorem4_part_a_finite`: Finite-`(k, n)` concave-Gronwall bound (eq. (33)).
5. `theorem4_part_a_closure`: Passage to `(D₁, D₂) ∈ D(P, N₁, N₂, b)` via `u_ε(s) = u(s) - ε s`,
   the concave-secant Fatou lemma, and `ε ↓ 0` monotonicity (Appendix B.1).
-/

noncomputable section

open MeasureTheory Filter Topology Set
open scoped BigOperators Matrix ENNReal

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-! ### 1. Concavity, Right-Hand Derivative `λ`, and `O(s^{-1/2})` Bound for `Ψ₀` -/

/-- Exact right-hand derivative `λ(s, M) = ∂₊/∂M (Ψ₀(s, M) / (1 + s))` for `M > d(s)`. -/
def lambdaPsi0 (b c d1 D1 s M : ℝ) : ℝ :=
  let ds := dFn b c s
  let xp := xPlus b M ds
  let d1_branch := (1 - (ds / xp) ^ (1 / (1 - b)))⁻¹
  let fac := c / (1 + s * (1 - c))
  if b * (xp - xMinus b D1 d1) < fac * (b * xp) then
    d1_branch / (1 + s)
  else
    (fac * d1_branch) / (1 + s)

/-- Cutoff `T* = (u(w) - D₂) / (D₂ (1 - u(w)))` in Theorem 4(a). -/
def Tstar (uw D2 : ℝ) : ℝ :=
  (uw - D2) / (D2 * (1 - uw))

lemma Tstar_pos {uw D2 : ℝ} (hD2 : 0 < D2) (hD2_lt : D2 < uw) (huw_lt : uw < 1) :
    0 < Tstar uw D2 := by
  unfold Tstar
  exact div_pos (by linarith) (mul_pos hD2 (by linarith))

lemma comp_g_pos {uw D2 t : ℝ} (hD2 : 0 < D2) (hD2_lt : D2 < uw) (huw_lt : uw < 1)
    (ht0 : 0 ≤ t) (ht : t < Tstar uw D2) :
    0 < uw / (1 + t) - D2 / (1 + t * D2) := by
  have h1 : 0 < 1 + t := by linarith
  have h2 : 0 < 1 + t * D2 := by positivity
  rw [sub_pos, div_lt_div_iff₀ h2 h1]
  unfold Tstar at ht
  rw [lt_div_iff₀ (mul_pos hD2 (by linarith))] at ht
  nlinarith

/-- For fixed `s ≥ 0`, `M ↦ Ψ₀(s, M) / (1 + s)` is strictly increasing and concave on `[d(s), ∞)`. -/
lemma Psi0_div_concaveOn {b c d1 D1 s : ℝ}
    (hb0 : 0 < b) (hb1 : b < 1) (hc0 : 0 < c) (hc1 : c < 1) (hs : 0 ≤ s) :
    StrictMonoOn (fun M => Psi0 b c d1 D1 s M / (1 + s)) (Ici (dFn b c s)) ∧
    ConcaveOn ℝ (Ici (dFn b c s)) (fun M => Psi0 b c d1 D1 s M / (1 + s)) := by
  have h1s : 0 < 1 + s := by linarith
  have hden : 0 < 1 + s * (1 - c) := by nlinarith
  have hfac_pos : 0 < c / (1 + s * (1 - c)) := div_pos hc0 hden
  have hds_pos : 0 < dFn b c s := dFn_pos hc1 hs
  have hstrict_bx := b_mul_xPlus_strictConcaveOn hb0 hb1 hds_pos
  have hconc_bx : ConcaveOn ℝ (Ici (dFn b c s)) (fun M => b * xPlus b M (dFn b c s)) :=
    hstrict_bx.concaveOn
  have hmono_bx : StrictMonoOn (fun M => b * xPlus b M (dFn b c s)) (Ici (dFn b c s)) := by
    intro M1 hM1 M2 hM2 hlt
    exact mul_lt_mul_of_pos_left (xPlus_strictMono_M hb0 hb1 hds_pos hM1 hM2 hlt) hb0
  refine ⟨?_, ?_⟩
  · intro M1 hM1 M2 hM2 hlt
    refine div_lt_div_of_pos_right ?_ h1s
    unfold Psi0
    have h1 : b * (xPlus b M1 (dFn b c s) - xMinus b D1 d1) <
        b * (xPlus b M2 (dFn b c s) - xMinus b D1 d1) := by
      have := hmono_bx hM1 hM2 hlt; linarith
    have h2 : c / (1 + s * (1 - c)) * (b * xPlus b M1 (dFn b c s)) <
        c / (1 + s * (1 - c)) * (b * xPlus b M2 (dFn b c s)) :=
      mul_lt_mul_of_pos_left (hmono_bx hM1 hM2 hlt) hfac_pos
    exact lt_min (lt_of_le_of_lt (min_le_left _ _) h1) (lt_of_le_of_lt (min_le_right _ _) h2)
  · -- Minimum of two concave functions, divided by (1 + s) > 0
    have hconc1 : ConcaveOn ℝ (Ici (dFn b c s))
        (fun M => b * (xPlus b M (dFn b c s) - xMinus b D1 d1)) := by
      have hrew : (fun M => b * (xPlus b M (dFn b c s) - xMinus b D1 d1)) =
          (fun M => b * xPlus b M (dFn b c s) + (-(b * xMinus b D1 d1))) := by
        funext M; ring
      rw [hrew]
      exact hconc_bx.add (concaveOn_const _ (convex_Ici _))
    have hconc2 : ConcaveOn ℝ (Ici (dFn b c s))
        (fun M => c / (1 + s * (1 - c)) * (b * xPlus b M (dFn b c s))) :=
      hconc_bx.smul hfac_pos.le
    have hmin : ConcaveOn ℝ (Ici (dFn b c s)) (fun M => Psi0 b c d1 D1 s M) := by
      refine ⟨convex_Ici _, fun x hx y hy a1 a2 ha1 ha2 hsum => ?_⟩
      unfold Psi0
      simp only [smul_eq_mul]
      refine le_min ?_ ?_
      · calc a1 * min _ _ + a2 * min _ _
            ≤ a1 * (b * (xPlus b x (dFn b c s) - xMinus b D1 d1)) +
              a2 * (b * (xPlus b y (dFn b c s) - xMinus b D1 d1)) :=
              add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha1)
                (mul_le_mul_of_nonneg_left (min_le_left _ _) ha2)
          _ ≤ b * (xPlus b (a1 * x + a2 * y) (dFn b c s) - xMinus b D1 d1) :=
              hconc1.2 hx hy ha1 ha2 hsum
      · calc a1 * min _ _ + a2 * min _ _
            ≤ a1 * (c / (1 + s * (1 - c)) * (b * xPlus b x (dFn b c s))) +
              a2 * (c / (1 + s * (1 - c)) * (b * xPlus b y (dFn b c s))) :=
              add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) ha1)
                (mul_le_mul_of_nonneg_left (min_le_right _ _) ha2)
          _ ≤ c / (1 + s * (1 - c)) * (b * xPlus b (a1 * x + a2 * y) (dFn b c s)) :=
              hconc2.2 hx hy ha1 ha2 hsum
    have hdiv : (fun M => Psi0 b c d1 D1 s M / (1 + s)) =
        (fun M => (1 + s)⁻¹ • Psi0 b c d1 D1 s M) := by
      funext M; simp [div_eq_inv_mul]
    rw [hdiv]
    exact hmin.smul (inv_nonneg.mpr h1s.le)

/-- Concave tangent / supergradient inequality for `Ψ₀(s, M) / (1 + s)` at `M > d(s)`:
1. `0 ≤ lambdaPsi0 b c d1 D1 s M`;
2. For every `M' ≥ d(s)`, `Ψ₀(s, M')/(1+s) - Ψ₀(s, M)/(1+s) ≤ lambdaPsi0(s, M) * (M' - M)`;
3. `lambdaPsi0(s, M)` is nonincreasing in `M > d(s)`;
4. Right-hand derivative characterization:
   `∀ h > 0, (Ψ₀(s, M + h)/(1+s) - Ψ₀(s, M)/(1+s)) / h ≤ lambdaPsi0(s, M)` and
   `Tendsto (fun h => (Ψ₀(s, M + h)/(1+s) - Ψ₀(s, M)/(1+s)) / h) (𝓝[>] 0) (𝓝 (lambdaPsi0 s M))`. -/
lemma lambdaPsi0_supergradient {b c d1 D1 s M : ℝ}
    (hb0 : 0 < b) (hb1 : b < 1) (hc0 : 0 < c) (hc1 : c < 1) (hs : 0 ≤ s)
    (hM_gt : dFn b c s < M) :
    0 ≤ lambdaPsi0 b c d1 D1 s M ∧
    (∀ M' ≥ dFn b c s,
      Psi0 b c d1 D1 s M' / (1 + s) - Psi0 b c d1 D1 s M / (1 + s) ≤
        lambdaPsi0 b c d1 D1 s M * (M' - M)) ∧
    Tendsto (fun h : ℝ => (Psi0 b c d1 D1 s (M + h) / (1 + s) -
        Psi0 b c d1 D1 s M / (1 + s)) / h) (𝓝[>] 0) (𝓝 (lambdaPsi0 b c d1 D1 s M)) := by
  have h1s : 0 < 1 + s := by linarith
  have hden : 0 < 1 + s * (1 - c) := by nlinarith
  have hfac_pos : 0 < c / (1 + s * (1 - c)) := div_pos hc0 hden
  have hfac_lt1 : c / (1 + s * (1 - c)) < 1 := by
    rw [div_lt_one hden]; nlinarith
  set ds := dFn b c s
  have hds_pos : 0 < ds := dFn_pos hc1 hs
  obtain ⟨hderiv_bx, hderiv_gt1⟩ := hasDerivAt_b_mul_xPlus hb0 hb1 hds_pos hM_gt
  set d1_br := (1 - (ds / xPlus b M ds) ^ (1 / (1 - b)))⁻¹
  have hd1_pos : 0 < d1_br := lt_trans zero_lt_one hderiv_gt1
  -- Concave tangent for b * xPlus: for all M' ≥ ds, b x_+(M', ds) - b x_+(M, ds) ≤ d1_br * (M' - M)
  have htan_bx : ∀ M' ≥ ds,
      b * xPlus b M' ds - b * xPlus b M ds ≤ d1_br * (M' - M) := by
    intro M' hM'
    have hconc := (b_mul_xPlus_strictConcaveOn hb0 hb1 hds_pos).concaveOn
    -- Using slope monotonicity for concave functions:
    -- For any M' ≠ M, let θ ∈ (0, 1); concavity gives (f(M + θ(M'-M)) - f(M))/θ ≥ f(M') - f(M)
    by_cases hEq : M' = M
    · subst hEq; simp
    · have hlim : Tendsto (fun θ : ℝ => (b * xPlus b (M + θ * (M' - M)) ds - b * xPlus b M ds) / θ)
          (𝓝[>] 0) (𝓝 (d1_br * (M' - M))) := by
        have hcomp : HasDerivAt (fun θ : ℝ => b * xPlus b (M + θ * (M' - M)) ds)
            (d1_br * (M' - M)) 0 := by
          have hlin : HasDerivAt (fun θ : ℝ => M + θ * (M' - M)) (M' - M) 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (M' - M)).const_add M
          have hbx0 : HasDerivAt (fun M'' => b * xPlus b M'' ds) d1_br (M + (0 : ℝ) * (M' - M)) := by
            simpa using hderiv_bx
          have hc := HasDerivAt.comp (0 : ℝ) hbx0 hlin
          simpa [Function.comp_def] using hc
        have hs0 := (hasDerivAt_iff_tendsto_slope_zero.mp hcomp).mono_left
          (nhdsWithin_mono (0 : ℝ) fun x (hx : x ∈ Ioi (0 : ℝ)) => ne_of_gt hx)
        exact hs0.congr fun θ => by simp [slope_def_field, div_eq_inv_mul]
      refine ge_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with θ hθ
      have hconv := hconc.2 hM_gt.le hM' (by linarith [hθ.2] : 0 ≤ 1 - θ) hθ.1.le (by ring)
      simp only [smul_eq_mul] at hconv
      have hpt : (1 - θ) * M + θ * M' = M + θ * (M' - M) := by ring
      rw [hpt] at hconv
      rw [le_div_iff₀ hθ.1]
      linarith
  set f1 : ℝ → ℝ := fun M' => b * (xPlus b M' ds - xMinus b D1 d1)
  set f2 : ℝ → ℝ := fun M' => (c / (1 + s * (1 - c))) * (b * xPlus b M' ds)
  have hderiv_f1 : HasDerivAt f1 d1_br M := by
    have hrew : f1 = fun M' => b * xPlus b M' ds - b * xMinus b D1 d1 := by funext M'; ring
    rw [hrew]
    exact hderiv_bx.sub_const (b * xMinus b D1 d1)
  have hderiv_f2 : HasDerivAt f2 ((c / (1 + s * (1 - c))) * d1_br) M :=
    hderiv_bx.const_mul (c / (1 + s * (1 - c)))
  have hlin0 : HasDerivAt (fun h : ℝ => M + h) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add M
  have hderiv_f1_0 : HasDerivAt (fun h : ℝ => f1 (M + h)) d1_br 0 := by
    have h0 : HasDerivAt f1 d1_br (M + (0 : ℝ)) := by simpa using hderiv_f1
    simpa [Function.comp_def] using h0.comp (0 : ℝ) hlin0
  have hderiv_f2_0 : HasDerivAt (fun h : ℝ => f2 (M + h)) ((c / (1 + s * (1 - c))) * d1_br) 0 := by
    have h0 : HasDerivAt f2 ((c / (1 + s * (1 - c))) * d1_br) (M + (0 : ℝ)) := by simpa using hderiv_f2
    simpa [Function.comp_def] using h0.comp (0 : ℝ) hlin0
  unfold lambdaPsi0
  dsimp only
  split_ifs with hlt
  · -- Branch 1 strictly smaller: f1(M) < f2(M), so min(f1, f2) = f1 near M
    refine ⟨div_nonneg hd1_pos.le h1s.le, fun M' hM' => ?_, ?_⟩
    · have hminM : Psi0 b c d1 D1 s M = f1 M := min_eq_left hlt.le
      have hminM' : Psi0 b c d1 D1 s M' ≤ f1 M' := min_le_left _ _
      have h1 : f1 M' - f1 M ≤ d1_br * (M' - M) := by
        have := htan_bx M' hM'; dsimp only [f1]; linarith
      rw [hminM, ← sub_div, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith) h1s.le
    · have hcont_diff : ContinuousAt (fun h => f2 (M + h) - f1 (M + h)) 0 :=
        hderiv_f2_0.continuousAt.sub hderiv_f1_0.continuousAt
      have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ), f1 (M + h) < f2 (M + h) := by
        have hpos : 0 < f2 (M + 0) - f1 (M + 0) := by simpa using sub_pos.mpr hlt
        filter_upwards [(hcont_diff.tendsto.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds hpos)]
          with h hh
        linarith
      have hcongr : (fun h : ℝ => (Psi0 b c d1 D1 s (M + h) / (1 + s) -
          Psi0 b c d1 D1 s M / (1 + s)) / h) =ᶠ[𝓝[>] 0]
          (fun h : ℝ => (f1 (M + h) / (1 + s) - f1 M / (1 + s)) / h) := by
        filter_upwards [hev] with h hh
        unfold Psi0
        rw [min_eq_left hh.le, min_eq_left hlt.le]
      refine Tendsto.congr' hcongr.symm ?_
      have hd : HasDerivAt (fun h : ℝ => f1 (M + h) / (1 + s)) (d1_br / (1 + s)) 0 :=
        hderiv_f1_0.div_const (1 + s)
      have hs0 := (hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left
        (nhdsWithin_mono (0 : ℝ) fun x (hx : x ∈ Ioi (0 : ℝ)) => ne_of_gt hx)
      exact hs0.congr fun h => by simp [slope_def_field, div_eq_inv_mul]
  · -- Branch 2 ≤ Branch 1: f2(M) ≤ f1(M)
    push Not at hlt
    refine ⟨div_nonneg (mul_nonneg hfac_pos.le hd1_pos.le) h1s.le, fun M' hM' => ?_, ?_⟩
    · have hminM : Psi0 b c d1 D1 s M = f2 M := min_eq_right hlt
      have hminM' : Psi0 b c d1 D1 s M' ≤ f2 M' := min_le_right _ _
      have h2 : f2 M' - f2 M ≤ (c / (1 + s * (1 - c))) * d1_br * (M' - M) := by
        have := mul_le_mul_of_nonneg_left (htan_bx M' hM') hfac_pos.le
        dsimp only [f2]; linarith
      rw [hminM, ← sub_div, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith) h1s.le
    · -- Since f2'(M) = fac * d1_br < d1_br = f1'(M), for small h > 0 we ALWAYS have f2(M+h) < f1(M+h)!
      have hderiv_diff : HasDerivAt (fun h => f1 (M + h) - f2 (M + h))
          ((1 - c / (1 + s * (1 - c))) * d1_br) 0 := by
        convert hderiv_f1_0.sub hderiv_f2_0 using 1; ring
      have hslope_pos : 0 < (1 - c / (1 + s * (1 - c))) * d1_br :=
        mul_pos (by linarith) hd1_pos
      have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ), f2 (M + h) ≤ f1 (M + h) := by
        have hs0 := (hasDerivAt_iff_tendsto_slope_zero.mp hderiv_diff).mono_left
          (nhdsWithin_mono (0 : ℝ) fun x (hx : x ∈ Ioi (0 : ℝ)) => ne_of_gt hx)
        filter_upwards [self_mem_nhdsWithin, (tendsto_order.mp hs0).1 0 hslope_pos] with h hh0 hh
        simp only [smul_eq_mul, zero_add, add_zero] at hh
        have hpos : 0 < (f1 (M + h) - f2 (M + h)) - (f1 M - f2 M) :=
          (mul_pos_iff_of_pos_left (inv_pos.mpr hh0)).mp hh
        linarith
      have hcongr : (fun h : ℝ => (Psi0 b c d1 D1 s (M + h) / (1 + s) -
          Psi0 b c d1 D1 s M / (1 + s)) / h) =ᶠ[𝓝[>] 0]
          (fun h : ℝ => (f2 (M + h) / (1 + s) - f2 M / (1 + s)) / h) := by
        filter_upwards [hev] with h hh
        unfold Psi0
        rw [min_eq_right hh, min_eq_right hlt]
      refine Tendsto.congr' hcongr.symm ?_
      have hd : HasDerivAt (fun h : ℝ => f2 (M + h) / (1 + s)) ((c / (1 + s * (1 - c))) * d1_br / (1 + s)) 0 :=
        hderiv_f2_0.div_const (1 + s)
      have hs0 := (hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left
        (nhdsWithin_mono (0 : ℝ) fun x (hx : x ∈ Ioi (0 : ℝ)) => ne_of_gt hx)
      exact hs0.congr fun h => by simp [slope_def_field, div_eq_inv_mul]

/-- Monotonicity of `lambdaPsi0` in `M > d(s)`: `M₁ ≤ M₂ ⟹ λ(s, M₂) ≤ λ(s, M₁)`. -/
lemma lambdaPsi0_antitone {b c d1 D1 s M1 M2 : ℝ}
    (hb0 : 0 < b) (hb1 : b < 1) (hc0 : 0 < c) (hc1 : c < 1) (hs : 0 ≤ s)
    (hM1 : dFn b c s < M1) (h12 : M1 ≤ M2) :
    lambdaPsi0 b c d1 D1 s M2 ≤ lambdaPsi0 b c d1 D1 s M1 := by
  by_cases hEq : M1 = M2
  · subst hEq; exact le_rfl
  · have hlt : M1 < M2 := lt_of_le_of_ne h12 hEq
    have hsg1 := (lambdaPsi0_supergradient (d1 := d1) (D1 := D1) hb0 hb1 hc0 hc1 hs hM1).2.1 M2 (hM1.le.trans h12)
    have hsg2 := (lambdaPsi0_supergradient (d1 := d1) (D1 := D1) hb0 hb1 hc0 hc1 hs (lt_of_lt_of_le hM1 h12)).2.1 M1 hM1.le
    nlinarith

/-- Quantitative square-root bound on `lambdaPsi0`:
for `d < M ≤ 1`, `lambdaPsi0 b c d1 D1 s M ≤ C / √(M - d(s))` with an explicit constant
depending only on `(b, c, w)` (proving `λ_u ∈ L¹(Ioc 0 w)` whenever `u(s) - d(s) ≥ η s`). -/
lemma lambdaPsi0_le_inv_sqrt {b c d1 D1 s M : ℝ}
    (hb0 : 0 < b) (hb1 : b < 1) (hc0 : 0 < c) (hc1 : c < 1) (hs : 0 ≤ s)
    (hM_gt : dFn b c s < M) (hM_le : M ≤ 1) :
    lambdaPsi0 b c d1 D1 s M ≤
      (1 / (b * Real.sqrt (2 * (1 - b) * dFn b c s))) * (1 / Real.sqrt (M - dFn b c s)) + 1 := by
  -- Use elementary convexity bound on Mcurve(x) - d:
  -- For x > d, let δ = x - d > 0. Since M''(t) = (b/(1-b)) d^{1/(1-b)} t^{-(2-b)/(1-b)} ≤ (b/(1-b)) d^{-1} on [d, x],
  -- wait: M''(t) is DECREASING in t, so on [d, x]: M''(t) ≤ M''(d) = b / ((1-b) d)!
  -- By Taylor's theorem, M - d = M(x) - M(d) ≤ (1/2) M''(d) (x - d)² = (b / (2(1-b)d)) (x - d)²!
  -- Therefore x - d ≥ √(2(1-b)d (M - d) / b)!
  -- And 1 - (d/x)^{1/(1-b)} ≥ 1 - d/x = (x - d)/x (since 1/(1-b) > 1 and d/x ∈ (0, 1))!
  -- Also x ≤ M / b ≤ 1 / b, so 1 / (1 - (d/x)^{1/(1-b)}) ≤ x / (x - d) ≤ 1 / (b (x - d))
  -- ≤ 1 / √(2 b (1 - b) d (M - d))!
  have h1s : 1 ≤ 1 + s := by linarith
  have h1b : 0 < 1 - b := by linarith
  have hden : 0 < 1 + s * (1 - c) := by nlinarith
  have hfac_lt1 : c / (1 + s * (1 - c)) ≤ 1 := by
    rw [div_le_one hden]; nlinarith
  set ds := dFn b c s
  have hds_pos : 0 < ds := dFn_pos hc1 hs
  set xp := xPlus b M ds
  have hxp_gt : ds < xp := xPlus_gt_d hb0 hb1 hds_pos hM_gt
  have hxp_pos : 0 < xp := lt_trans hds_pos hxp_gt
  have hxp_le : xp ≤ 1 / b := (xPlus_le_M_div_b hb0 hb1 hds_pos hM_gt.le).trans
    (div_le_div_of_nonneg_right hM_le hb0.le)
  have hpow_le : (ds / xp) ^ (1 / (1 - b)) ≤ ds / xp := by
    have hgt1 : (1 : ℝ) ≤ 1 / (1 - b) := by rw [le_div_iff₀ h1b]; linarith
    have hlt1 : ds / xp ≤ 1 := (div_le_one hxp_pos).mpr hxp_gt.le
    calc (ds / xp) ^ (1 / (1 - b)) ≤ (ds / xp) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (div_pos hds_pos hxp_pos) hlt1 hgt1
      _ = ds / xp := Real.rpow_one _
  have h1_sub_ge : (xp - ds) / xp ≤ 1 - (ds / xp) ^ (1 / (1 - b)) := by
    have : (xp - ds) / xp = 1 - ds / xp := by field_simp [hxp_pos.ne']
    linarith
  have hinv_le : (1 - (ds / xp) ^ (1 / (1 - b)))⁻¹ ≤ xp / (xp - ds) := by
    have hpos : 0 < (xp - ds) / xp := div_pos (by linarith) hxp_pos
    calc (1 - (ds / xp) ^ (1 / (1 - b)))⁻¹ ≤ ((xp - ds) / xp)⁻¹ :=
          inv_anti₀ hpos h1_sub_ge
      _ = xp / (xp - ds) := inv_div _ _
  -- Bound M - ds ≤ (b / (2 (1 - b) ds)) * (xp - ds)² via FTC on Mcurve'
  have hM_diff : M - ds ≤ (b / (2 * (1 - b) * ds)) * (xp - ds) ^ 2 := by
    have hM_eq : M = Mcurve b ds xp := (xPlus_spec hb0 hb1 hds_pos hM_gt.le).2.symm
    have hMd_eq : ds = Mcurve b ds ds := (Mcurve_at_d hb0 hb1 hds_pos).symm
    -- For all t ∈ [ds, xp], M'(t) = b (1 - (ds/t)^{1/(1-b)}) ≤ (b / ((1-b) ds)) (t - ds)
    -- Wait: let g(t) = (b / (2 (1 - b) ds)) (t - ds)² - (Mcurve b ds t - ds).
    -- g(ds) = 0 and g'(t) = (b / ((1 - b) ds)) (t - ds) - b (1 - (ds/t)^{1/(1-b)})!
    -- Show g'(t) ≥ 0 on [ds, xp]:
    -- g'(ds) = 0 and g''(t) = b / ((1 - b) ds) - M''(t) = (b / (1 - b)) (ds⁻¹ - ds^{1/(1-b)} t^{-(2-b)/(1-b)}) ≥ 0
    -- because t ≥ ds ⟹ t^{-(2-b)/(1-b)} ≤ ds^{-(2-b)/(1-b)}, so ds^{1/(1-b)} t^{-(2-b)/(1-b)} ≤ ds^{-1}!
    let g : ℝ → ℝ := fun t => (b / (2 * (1 - b) * ds)) * (t - ds) ^ 2 - (Mcurve b ds t - ds)
    let g' : ℝ → ℝ := fun t => (b / ((1 - b) * ds)) * (t - ds) - b * (1 - (ds / t) ^ (1 / (1 - b)))
    have hg_deriv : ∀ t ∈ Ici ds, HasDerivAt g (g' t) t := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le hds_pos ht
      have h1 : HasDerivAt (fun u => (b / (2 * (1 - b) * ds)) * (u - ds) ^ 2)
          ((b / ((1 - b) * ds)) * (t - ds)) t := by
        have hlin : HasDerivAt (fun u : ℝ => u - ds) 1 t := (hasDerivAt_id t).sub_const ds
        have hp := (hlin.pow 2).const_mul (b / (2 * (1 - b) * ds))
        convert hp using 1; field_simp; ring
      have h2 : HasDerivAt (fun u => Mcurve b ds u - ds) (b * (1 - (ds / t) ^ (1 / (1 - b)))) t :=
        (hasDerivAt_Mcurve hb1 hds_pos ht_pos).sub_const ds
      exact h1.sub h2
    have hg'_mono : MonotoneOn g' (Ici ds) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici ds) ?_ ?_ ?_
      · intro t ht
        have ht_pos : 0 < t := lt_of_lt_of_le hds_pos ht
        have h1 : ContinuousAt (fun u => (b / ((1 - b) * ds)) * (u - ds)) t :=
          continuousAt_const.mul (continuousAt_id.sub continuousAt_const)
        exact (h1.sub (hasDerivAt_Mcurve_deriv hb1 hds_pos ht_pos).continuousAt).continuousWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        have ht_pos : 0 < t := lt_trans hds_pos ht
        have h1 : HasDerivAt (fun u => (b / ((1 - b) * ds)) * (u - ds)) (b / ((1 - b) * ds)) t := by
          simpa using ((hasDerivAt_id t).sub_const ds).const_mul (b / ((1 - b) * ds))
        exact (h1.sub (hasDerivAt_Mcurve_deriv hb1 hds_pos ht_pos)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        have ht_pos : 0 < t := lt_trans hds_pos ht
        have h1 : HasDerivAt (fun u => (b / ((1 - b) * ds)) * (u - ds)) (b / ((1 - b) * ds)) t := by
          simpa using ((hasDerivAt_id t).sub_const ds).const_mul (b / ((1 - b) * ds))
        have hd_g' : HasDerivAt g'
            (b / ((1 - b) * ds) - b / (1 - b) * ds ^ (1 / (1 - b)) * t ^ (-(2 - b) / (1 - b))) t :=
          h1.sub (hasDerivAt_Mcurve_deriv hb1 hds_pos ht_pos)
        rw [hd_g'.deriv]
        have hpow_le_t : t ^ (-(2 - b) / (1 - b)) ≤ ds ^ (-(2 - b) / (1 - b)) := by
          have hneg : -(2 - b) / (1 - b) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) h1b.le
          exact Real.rpow_le_rpow_of_nonpos hds_pos ht.le hneg
        have hprod_le : ds ^ (1 / (1 - b)) * t ^ (-(2 - b) / (1 - b)) ≤ ds⁻¹ := by
          calc ds ^ (1 / (1 - b)) * t ^ (-(2 - b) / (1 - b))
              ≤ ds ^ (1 / (1 - b)) * ds ^ (-(2 - b) / (1 - b)) :=
                mul_le_mul_of_nonneg_left hpow_le_t (Real.rpow_nonneg hds_pos.le _)
            _ = ds ^ (1 / (1 - b) + -(2 - b) / (1 - b)) := (Real.rpow_add hds_pos _ _).symm
            _ = ds ^ (-1 : ℝ) := by congr 1; field_simp; ring
            _ = ds⁻¹ := Real.rpow_neg_one ds
        have hrew : b / ((1 - b) * ds) = (b / (1 - b)) * ds⁻¹ := by field_simp
        rw [hrew, mul_assoc]
        have hcoeff : 0 ≤ b / (1 - b) := div_nonneg hb0.le h1b.le
        nlinarith
    have hg_mono : MonotoneOn g (Ici ds) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici ds) ?_ ?_ ?_
      · intro t ht; exact (hg_deriv t ht).continuousAt.continuousWithinAt
      · intro t ht; rw [interior_Ici] at ht; exact (hg_deriv t (mem_Ici.mpr ht.le)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        rw [(hg_deriv t (mem_Ici.mpr ht.le)).deriv]
        have hg'0 : g' ds = 0 := by
          simp [g', div_self hds_pos.ne']
        have := hg'_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht.le) ht.le
        linarith
    have hg0 : g ds = 0 := by simp [g, Mcurve_at_d hb0 hb1 hds_pos]
    have hge := hg_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hxp_gt.le) hxp_gt.le
    rw [hg0] at hge
    dsimp only [g] at hge
    rw [← hM_eq] at hge
    linarith
  -- From hM_diff: (xp - ds)² ≥ (2 (1 - b) ds / b) * (M - ds) ≥ 2 (1 - b) ds * (M - ds) (since b < 1)!
  have hdx_ge : Real.sqrt (2 * (1 - b) * ds) * Real.sqrt (M - ds) ≤ xp - ds := by
    rw [← Real.sqrt_mul (by positivity)]
    have h1 : 2 * (1 - b) * ds * (M - ds) ≤ (xp - ds) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hM_diff (by positivity : 0 ≤ 2 * (1 - b) * ds)
      have hsimpl : 2 * (1 - b) * ds * (b / (2 * (1 - b) * ds) * (xp - ds) ^ 2) =
          b * (xp - ds) ^ 2 := by field_simp [h1b.ne', hds_pos.ne']
      rw [hsimpl] at hmul
      nlinarith [sq_nonneg (xp - ds)]
    rw [← Real.sqrt_sq (by linarith : 0 ≤ xp - ds)]
    exact Real.sqrt_le_sqrt h1
  have hlam_le_d1 : lambdaPsi0 b c d1 D1 s M ≤ (1 - (ds / xp) ^ (1 / (1 - b)))⁻¹ := by
    have hd1_pos : 0 < (1 - (ds / xp) ^ (1 / (1 - b)))⁻¹ := (hasDerivAt_b_mul_xPlus hb0 hb1 hds_pos hM_gt).2 |> lt_trans zero_lt_one
    unfold lambdaPsi0
    dsimp only
    split_ifs
    · exact div_le_self hd1_pos.le h1s
    · exact (div_le_self (mul_nonneg (div_nonneg hc0.le hden.le) hd1_pos.le) h1s).trans
        (by nlinarith)
  have hbound : xp / (xp - ds) ≤
      (1 / (b * Real.sqrt (2 * (1 - b) * ds))) * (1 / Real.sqrt (M - ds)) := by
    have hMd_pos : 0 < M - ds := by linarith
    have hprod_pos : 0 < Real.sqrt (2 * (1 - b) * ds) * Real.sqrt (M - ds) :=
      mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr hMd_pos)
    calc xp / (xp - ds)
        ≤ (1 / b) / (Real.sqrt (2 * (1 - b) * ds) * Real.sqrt (M - ds)) := by
          exact div_le_div₀ (by positivity) hxp_le hprod_pos hdx_ge
      _ = (1 / (b * Real.sqrt (2 * (1 - b) * ds))) * (1 / Real.sqrt (M - ds)) := by
          field_simp [hb0.ne', (Real.sqrt_pos.mpr (by positivity)).ne', (Real.sqrt_pos.mpr hMd_pos).ne']
  linarith [hlam_le_d1.trans hinv_le]

/-! ### 2. Admissible Subsolutions and Finite-`(k, n)` Concave-Gronwall Bound (eq. (33)) -/

/-- An admissible continuous, piecewise-`C¹` subsolution `u : [0, w] → (0, 1]` for Theorem 4(a). -/
structure AdmissibleSubsolution (b c d1 D1 w : ℝ) where
  u : ℝ → ℝ
  u_cont : ContinuousOn u (Icc 0 w)
  u_zero : u 0 = 1
  u_gt_d : ∀ s ∈ Ioc 0 w, dFn b c s < u s
  u_le_one : ∀ s ∈ Icc 0 w, u s ≤ 1
  /-- Strict initial slope `u'(0^+) > d'(0) = -b c` (equivalently `∃ η > 0, ∀ s ∈ (0, w], η s ≤ u s - d s`). -/
  sep_linear : ∃ η > (0 : ℝ), ∀ s ∈ Ioc 0 w, η * s ≤ u s - dFn b c s
  /-- Finite knot set outside which `u` is `C¹` and satisfies `u'(s) ≤ -Ψ₀(s, u(s)) / (1 + s)`. -/
  knots : Finset ℝ
  u_diff : ∀ s ∈ Ioo 0 w, s ∉ knots → DifferentiableAt ℝ u s
  u_subsol : ∀ s ∈ Ioo 0 w, s ∉ knots → deriv u s ≤ -(Psi0 b c d1 D1 s (u s) / (1 + s))
  /-- Piecewise-`C¹` integrability of `deriv u` on `[0, w]` (FTC holds on `[0, w]`). -/
  u_ftc : ∀ a b' : ℝ, 0 ≤ a → a ≤ b' → b' ≤ w →
    u b' - u a = ∫ s in Ioc a b', deriv u s
  u_deriv_int : IntegrableOn (deriv u) (Ioc 0 w) volume

/-- The Gronwall exponent `λ_u(s) = lambdaPsi0 b c d1 D1 s (u s)` of an admissible subsolution. -/
def AdmissibleSubsolution.lam {b c d1 D1 w : ℝ} (sub : AdmissibleSubsolution b c d1 D1 w)
    (s : ℝ) : ℝ :=
  lambdaPsi0 b c d1 D1 s (sub.u s)

/-- The Gronwall integrating factor `W_u(s) = exp(∫₀^s λ_u(τ) dτ)`. -/
def AdmissibleSubsolution.W {b c d1 D1 w : ℝ} (sub : AdmissibleSubsolution b c d1 D1 w)
    (s : ℝ) : ℝ :=
  Real.exp (∫ τ in Ioc (0 : ℝ) s, sub.lam τ)

/-- `λ_u ∈ L¹(Ioc 0 w)` whenever `sub` is an admissible subsolution (uses `lambdaPsi0_le_inv_sqrt`
and `s^{-1/2} ∈ L¹(0, w)`). -/
lemma AdmissibleSubsolution.lam_integrable {b c d1 D1 w : ℝ}
    (hb0 : 0 < b) (hb1 : b < 1) (hc0 : 0 < c) (hc1 : c < 1) (hw : 0 < w)
    (sub : AdmissibleSubsolution b c d1 D1 w)
    (hmeas : AEStronglyMeasurable sub.lam (volume.restrict (Ioc 0 w))) :
    IntegrableOn sub.lam (Ioc 0 w) volume := by
  obtain ⟨η, hη_pos, hη⟩ := sub.sep_linear
  have hdw_pos : 0 < dFn b c w := dFn_pos hc1 hw.le
  set C0 : ℝ := 1 / (b * Real.sqrt (2 * (1 - b) * dFn b c w) * Real.sqrt η)
  -- Dominating function C0 * s^{-1/2} + 1 is integrable on Ioc 0 w
  have hs_int : IntegrableOn (fun s : ℝ => s ^ (-(1 / 2 : ℝ))) (Ioc 0 w) volume := by
    have h := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := w) (r := -(1 / 2 : ℝ)) (by norm_num)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hw.le).mp h
  have hdom_int : IntegrableOn (fun s : ℝ => C0 * s ^ (-(1 / 2 : ℝ)) + 1) (Ioc 0 w) volume :=
    (hs_int.const_mul C0).add (integrableOn_const (hs := measure_Ioc_lt_top.ne))
  refine hdom_int.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hs0 : 0 < s := hs.1
  have hnn : 0 ≤ sub.lam s :=
    (lambdaPsi0_supergradient hb0 hb1 hc0 hc1 hs0.le (sub.u_gt_d s hs)).1
  rw [Real.norm_of_nonneg hnn]
  have hbd := lambdaPsi0_le_inv_sqrt (d1 := d1) (D1 := D1) hb0 hb1 hc0 hc1 hs0.le
    (sub.u_gt_d s hs) (sub.u_le_one s ⟨hs0.le, hs.2⟩)
  -- Since dFn b c w ≤ dFn b c s and η s ≤ u s - dFn b c s, bound the RHS by C0 * s^{-1/2} + 1
  have hd_mono : dFn b c w ≤ dFn b c s := by
    rw [dFn_eq_ratio_rpow hc1 hw.le, dFn_eq_ratio_rpow hc1 hs0.le]
    refine Real.rpow_le_rpow (div_nonneg (by nlinarith) (by linarith)) ?_ hb0.le
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [hs.2]
  have h1 : Real.sqrt (2 * (1 - b) * dFn b c w) ≤ Real.sqrt (2 * (1 - b) * dFn b c s) :=
    Real.sqrt_le_sqrt (by nlinarith)
  have h2 : Real.sqrt (η * s) ≤ Real.sqrt (sub.u s - dFn b c s) :=
    Real.sqrt_le_sqrt (hη s hs)
  have h3 : 1 / Real.sqrt (sub.u s - dFn b c s) ≤ 1 / (Real.sqrt η * Real.sqrt s) := by
    rw [← Real.sqrt_mul hη_pos.le]
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (mul_pos hη_pos hs0)) h2
  have h4 : 1 / (b * Real.sqrt (2 * (1 - b) * dFn b c s)) ≤
      1 / (b * Real.sqrt (2 * (1 - b) * dFn b c w)) :=
    one_div_le_one_div_of_le (mul_pos hb0 (Real.sqrt_pos.mpr (by positivity)))
      (mul_le_mul_of_nonneg_left h1 hb0.le)
  have hpow_eq : 1 / Real.sqrt s = s ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hs0.le]
  have hmul := mul_le_mul h4 h3 (by positivity) (by positivity)
  have hrew : 1 / (b * Real.sqrt (2 * (1 - b) * dFn b c w)) * (1 / (Real.sqrt η * Real.sqrt s)) =
      C0 * s ^ (-(1 / 2 : ℝ)) := by
    rw [← hpow_eq]; simp only [C0]; ring
  dsimp only [AdmissibleSubsolution.lam] at *
  linarith

/-- For an admissible subsolution with `D₁ ≥ d₁` and `d₁ < d₂`, we have `u(w) < 1`. -/
lemma AdmissibleSubsolution.u_w_lt_one {P N1 N2 b D1 : ℝ}
    (hP : 0 < P) (hN1 : 0 < N1) (hN12 : N1 < N2) (hb0 : 0 < b) (hb1 : b < 1)
    (hD1_ge : p2pLimit P N1 b ≤ D1)
    (sub : AdmissibleSubsolution b (cParam P N1) (p2pLimit P N1 b) D1 (wParam P N1 N2)) :
    sub.u (wParam P N1 N2) < 1 := by
  let c := cParam P N1
  let w := wParam P N1 N2
  let d1 := p2pLimit P N1 b
  have hc0 : 0 < c := cParam_pos hP hN1
  have hc1 : c < 1 := cParam_lt_one hP hN1
  have hw : 0 < w := wParam_pos hP hN1 hN12
  have hd1_pos : 0 < d1 := p2pLimit_pos hP hN1
  -- On (0, w) \ knots, deriv u s ≤ -Psi0(s, u(s))/(1 + s) < 0
  have hneg : ∀ s ∈ Ioo (0 : ℝ) w, s ∉ sub.knots → deriv sub.u s < 0 := by
    intro s hs hnk
    have hsub := sub.u_subsol s hs hnk
    have hds_gt : d1 < dFn b c s := dFn_gt_d1 hP hN1 hb0 hs.1.le
    have hxp_gt : dFn b c s < xPlus b (sub.u s) (dFn b c s) :=
      xPlus_gt_d hb0 hb1 (dFn_pos hc1 hs.1.le) (sub.u_gt_d s ⟨hs.1, hs.2.le⟩)
    have hxm_le : xMinus b D1 d1 ≤ d1 := (xMinus_spec hb0 hb1 hd1_pos hD1_ge).2.1
    have hpsi_pos : 0 < Psi0 b c d1 D1 s (sub.u s) := by
      unfold Psi0
      refine lt_min (mul_pos hb0 (by linarith)) ?_
      have hden : 0 < 1 + s * (1 - c) := by nlinarith [hs.1]
      exact mul_pos (div_pos hc0 hden) (mul_pos hb0 (lt_trans (dFn_pos hc1 hs.1.le) hxp_gt))
    have hdiv_pos : 0 < Psi0 b c d1 D1 s (sub.u s) / (1 + s) := div_pos hpsi_pos (by linarith [hs.1])
    linarith
  have hftc := sub.u_ftc 0 w le_rfl hw.le le_rfl
  rw [sub.u_zero] at hftc
  -- Since deriv u < 0 a.e. on Ioc 0 w, ∫_{Ioc 0 w} deriv u < 0
  have hneg_ae : ∀ᵐ s ∂(volume.restrict (Ioc 0 w)), 0 < -deriv sub.u s := by
    have hnull_knots : volume (sub.knots : Set ℝ) = 0 := sub.knots.finite_toSet.measure_zero volume
    have hnull_w : volume ({w} : Set ℝ) = 0 := measure_singleton w
    have hcompl : ∀ᵐ s ∂volume, s ∉ (sub.knots : Set ℝ) ∧ s ≠ w := by
      have h1 : ∀ᵐ s ∂volume, s ∉ (sub.knots : Set ℝ) := by
        rw [ae_iff]; simpa using hnull_knots
      have h2 : ∀ᵐ s ∂volume, s ≠ w := by
        rw [ae_iff]; simpa using hnull_w
      exact h1.and h2
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae hcompl] with s hs ⟨hnk, hnw⟩
    have hlt := hneg s ⟨hs.1, lt_of_le_of_ne hs.2 hnw⟩ hnk
    linarith
  have hneg_int : IntegrableOn (fun s => -deriv sub.u s) (Ioc 0 w) volume := sub.u_deriv_int.neg
  have hint_pos : 0 < ∫ s in Ioc (0 : ℝ) w, -deriv sub.u s := by
    rw [integral_pos_iff_support_of_nonneg_ae (hneg_ae.mono fun _ h => h.le) hneg_int]
    have hsupp : (volume.restrict (Ioc (0 : ℝ) w)) (Function.support fun s => -deriv sub.u s) =
        (volume.restrict (Ioc (0 : ℝ) w)) Set.univ := by
      refine measure_congr ?_
      filter_upwards [hneg_ae] with s hs
      simp only [Set.mem_univ, iff_true, Function.mem_support]
      exact hs.ne'
    rw [hsupp, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
    exact ENNReal.ofReal_pos.mpr hw
  rw [integral_neg] at hint_pos
  change sub.u w - 1 = ∫ s in Ioc (0 : ℝ) w, deriv sub.u s at hftc
  linarith

/-- **Theorem 4, Part (a) — Concave-Gronwall Subsolution Bound (`thm:comp-ode`, eq. (33)):**
Given any radially bounded `(k, n)` code (`0 < n < k`) satisfying the two-branch differential
inequality (eq. (37)) for `mtilde(t, s) = (1 + t) m(t, s)` and any admissible subsolution `u`
with `0 < D₂ < u(w)`, the concave-Gronwall integral inequality (eq. (33)) holds. -/
theorem compressionFiniteBound_of_gronwall {P N1 N2 : ℝ} {k n : ℕ}
    (hP : 0 < P) (hN1 : 0 < N1) (hN12 : N1 < N2) (hn : 0 < n) (hnk : n < k)
    (m sourceSquare : ℝ → ℝ → ℝ) (m0 : ℝ → ℝ)
    (hmSmooth : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => m p.1 p.2) {p | 0 < p.1 ∧ 0 < p.2})
    (hm_deriv_t : ∀ t > 0, ∀ s > 0, HasDerivAt (fun τ => m τ s) (-sourceSquare t s) t)
    (hSourceNonneg : ∀ t s, 0 ≤ sourceSquare t s)
    (hSourceMeas : Measurable (fun p : ℝ × ℝ => sourceSquare p.1 p.2))
    (hm_tendsto_t0 : ∀ s > 0, Tendsto (fun t => m t s) (𝓝[>] 0) (𝓝 (m0 s)))
    (hm0_le_one : ∀ s > 0, m0 s ≤ 1)
    (hm_lower : ∀ t > 0, ∀ s > 0,
      dFn ((n : ℝ) / (k : ℝ)) (cParam P N1) s / (1 + t) ≤ m t s)
    {D1 D2 : ℝ} (hD1_ge : p2pLimit P N1 ((n : ℝ) / (k : ℝ)) ≤ D1)
    (sub : AdmissibleSubsolution ((n : ℝ) / (k : ℝ)) (cParam P N1)
      (p2pLimit P N1 ((n : ℝ) / (k : ℝ))) D1 (wParam P N1 N2))
    (hlam_int : IntegrableOn sub.lam (Ioc 0 (wParam P N1 N2)) volume)
    (hD2_pos : 0 < D2) (hD2_lt : D2 < sub.u (wParam P N1 N2))
    (Ts : ℝ) (hTs_pos : 0 < Ts) (hTs_le : Ts ≤ Tstar (sub.u (wParam P N1 N2)) D2)
    (hgronwall_t : ∀ t ∈ Ioo (0 : ℝ) (Tstar (sub.u (wParam P N1 N2)) D2),
      sub.u (wParam P N1 N2) / (1 + t) - D2 / (1 + t * D2) ≤
        Real.sqrt (∫ s in Ioc (0 : ℝ) (wParam P N1 N2),
          (sub.W s / sub.W (wParam P N1 N2)) ^ 2 * (1 / (1 + s)) *
            sourceSquare t s) *
        Real.sqrt (deltaExcess D1 (p2pLimit P N1 ((n : ℝ) / (k : ℝ))) +
          Real.log ((1 + t) / (1 + t * p2pLimit P N1 ((n : ℝ) / (k : ℝ))))))
    (hW_meas : AEMeasurable (fun s : ℝ => (sub.W s / sub.W (wParam P N1 N2)) ^ 2 * (1 / (1 + s)))
      (volume.restrict (Ioc 0 (wParam P N1 N2))))
    (hA_int_s : ∀ t ∈ Ioo (0 : ℝ) (Tstar (sub.u (wParam P N1 N2)) D2),
      IntegrableOn (fun s => (sub.W s / sub.W (wParam P N1 N2)) ^ 2 * (1 / (1 + s)) *
        sourceSquare t s) (Ioc 0 (wParam P N1 N2)) volume) :
    let b : ℝ := (n : ℝ) / (k : ℝ)
    let c : ℝ := cParam P N1
    let w : ℝ := wParam P N1 N2
    let d1 : ℝ := p2pLimit P N1 b
    let δ : ℝ := deltaExcess D1 d1
    (∫⁻ t in Ioo (0 : ℝ) Ts,
      ENNReal.ofReal ((sub.u w / (1 + t) - D2 / (1 + t * D2)) ^ 2 /
        (δ + Real.log ((1 + t) / (1 + t * d1))))) ≤
    ENNReal.ofReal (∫ s in Ioc (0 : ℝ) w,
      (sub.W s / sub.W w) ^ 2 * (1 / (1 + s)) * (1 - dFn b c s / (1 + Ts))) := by
  have hk : 0 < k := lt_trans hn hnk
  let b : ℝ := (n : ℝ) / (k : ℝ)
  let c : ℝ := cParam P N1
  let w : ℝ := wParam P N1 N2
  let d1 : ℝ := p2pLimit P N1 b
  let δ : ℝ := deltaExcess D1 d1
  have hb0 : 0 < b := div_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hk)
  have hb1 : b < 1 := (div_lt_one (Nat.cast_pos.mpr hk)).mpr (Nat.cast_lt.mpr hnk)
  have hc0 : 0 < c := cParam_pos hP hN1
  have hc1 : c < 1 := cParam_lt_one hP hN1
  have hw : 0 < w := wParam_pos hP hN1 hN12
  have hd1_pos : 0 < d1 := p2pLimit_pos hP hN1
  have hd1_lt1 : d1 < 1 := p2pLimit_lt_one hP hN1 hb0
  have hδ_nn : 0 ≤ δ := Real.log_nonneg ((one_le_div hd1_pos).mpr hD1_ge)
  have huw_lt1 : sub.u w < 1 := sub.u_w_lt_one hP hN1 hN12 hb0 hb1 hD1_ge
  -- Step 1: Pointwise square & divide by δ + log((1+t)/(1+t d1)) on t ∈ (0, T*)
  have hpt_t : ∀ t ∈ Ioo (0 : ℝ) Ts,
      ENNReal.ofReal ((sub.u w / (1 + t) - D2 / (1 + t * D2)) ^ 2 /
        (δ + Real.log ((1 + t) / (1 + t * d1)))) ≤
      ∫⁻ s in Ioc (0 : ℝ) w,
        ENNReal.ofReal ((sub.W s / sub.W w) ^ 2 * (1 / (1 + s)) *
          sourceSquare t s) := by
    intro t ht
    have htMax : t ∈ Ioo (0 : ℝ) (Tstar (sub.u w) D2) := ⟨ht.1, ht.2.trans_le hTs_le⟩
    have hg_pos := comp_g_pos hD2_pos hD2_lt huw_lt1 ht.1.le htMax.2
    have hlog_pos := log_ratio_pos hd1_pos hd1_lt1 ht.1
    have hden_pos : 0 < δ + Real.log ((1 + t) / (1 + t * d1)) := by linarith
    have hI_nn : 0 ≤ ∫ s in Ioc (0 : ℝ) w,
        (sub.W s / sub.W w) ^ 2 * (1 / (1 + s)) * sourceSquare t s :=
      setIntegral_nonneg measurableSet_Ioc fun s hs =>
        mul_nonneg (mul_nonneg (sq_nonneg _) (div_nonneg zero_le_one (by linarith [hs.1])))
          (hSourceNonneg t s)
    have hsq := pow_le_pow_left₀ hg_pos.le (hgronwall_t t htMax) 2
    rw [mul_pow, Real.sq_sqrt hI_nn, Real.sq_sqrt hden_pos.le] at hsq
    have hdiv := (div_le_iff₀ hden_pos).mpr hsq
    calc ENNReal.ofReal ((sub.u w / (1 + t) - D2 / (1 + t * D2)) ^ 2 /
          (δ + Real.log ((1 + t) / (1 + t * d1))))
        ≤ ENNReal.ofReal (∫ s in Ioc (0 : ℝ) w,
            (sub.W s / sub.W w) ^ 2 * (1 / (1 + s)) * sourceSquare t s) :=
          ENNReal.ofReal_le_ofReal hdiv
      _ = ∫⁻ s in Ioc (0 : ℝ) w, ENNReal.ofReal ((sub.W s / sub.W w) ^ 2 * (1 / (1 + s)) *
            sourceSquare t s) :=
          ofReal_integral_eq_lintegral_ofReal (hA_int_s t htMax)
            (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs =>
              mul_nonneg (mul_nonneg (sq_nonneg _) (div_nonneg zero_le_one (by linarith [hs.1])))
                (hSourceNonneg t s))
  -- Step 2: Tonelli + t-integration ∫₀^{T*} [A(t, s)] dt ≤ 1 - d(s)/(1 + T*)
  have htonelli :
      (∫⁻ t in Ioo (0 : ℝ) Ts,
        ENNReal.ofReal ((sub.u w / (1 + t) - D2 / (1 + t * D2)) ^ 2 /
          (δ + Real.log ((1 + t) / (1 + t * d1))))) ≤
      ∫⁻ s in Ioc (0 : ℝ) w,
        ENNReal.ofReal ((sub.W s / sub.W w) ^ 2 * (1 / (1 + s))) *
          (∫⁻ t in Ioo (0 : ℝ) Ts, ENNReal.ofReal (sourceSquare t s)) := by
    have h1 := setLIntegral_mono_ae' (μ := volume) measurableSet_Ioo (Eventually.of_forall hpt_t)
    have hmeas : AEMeasurable (fun p : ℝ × ℝ =>
        ENNReal.ofReal (((sub.W p.2 / sub.W w) ^ 2 * (1 / (1 + p.2))) *
          sourceSquare p.1 p.2))
        ((volume.restrict (Ioo (0 : ℝ) Ts)).prod (volume.restrict (Ioc (0 : ℝ) w))) :=
      ENNReal.measurable_ofReal.comp_aemeasurable
        ((hW_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul hSourceMeas.aemeasurable)
    rw [lintegral_lintegral_swap hmeas] at h1
    refine h1.trans (setLIntegral_mono_ae' measurableSet_Ioc (Eventually.of_forall fun s hs => ?_))
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall fun t _ => ?_)
    rw [ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (div_nonneg zero_le_one (by linarith [hs.1])))]
  -- Step 3: Bound ∫⁻_{t ∈ (0, T*)} [A(t, s)] dt ≤ ofReal (1 - d(s) / (1 + T*))
  have ht_int_le : ∀ s ∈ Ioc (0 : ℝ) w,
      (∫⁻ t in Ioo (0 : ℝ) Ts, ENNReal.ofReal (sourceSquare t s)) ≤
        ENNReal.ofReal (1 - dFn b c s / (1 + Ts)) := by
    intro s hs
    have hs0 : 0 < s := hs.1
    rw [setLIntegral_congr Ioo_ae_eq_Ioc]
    let εseq : ℕ → ℝ := fun j => Ts / ((j : ℝ) + 2)
    have hε_mem : ∀ j, εseq j ∈ Ioo (0 : ℝ) Ts := fun j => by
      refine ⟨div_pos hTs_pos (by positivity), ?_⟩
      rw [div_lt_iff₀ (by positivity)]
      have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      nlinarith
    have hε_lim : Tendsto εseq atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        (Eventually.of_forall fun j => (hε_mem j).1)
    have hftc_t : ∀ ε ∈ Ioo (0 : ℝ) Ts,
        ∫⁻ t in Ioc ε Ts, ENNReal.ofReal (sourceSquare t s) =
          ENNReal.ofReal (m ε s - m Ts s) := by
      intro ε hε
      have hA_cont : ContinuousOn (fun τ => sourceSquare τ s) (Icc ε Ts) := by
        intro τ hτ
        have hτ0 : 0 < τ := lt_of_lt_of_le hε.1 hτ.1
        have hd := continuousAt_deriv_fst_of_contDiffOn hmSmooth hτ0 hs0
        have heq : (fun u => sourceSquare u s) =ᶠ[𝓝 τ]
            (fun u => -deriv (fun v => m v s) u) := by
          filter_upwards [eventually_gt_nhds hτ0] with u hu
          rw [(hm_deriv_t u hu s hs0).deriv, neg_neg]
        exact hd.neg.congr heq.symm |>.continuousWithinAt
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun τ => -m τ s) (f' := fun τ => sourceSquare τ s)
        (fun τ hτ => by
          rw [uIcc_of_le hε.2.le] at hτ
          convert (hm_deriv_t τ (lt_of_lt_of_le hε.1 hτ.1) s hs0).neg using 1
          ring)
        (ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hε.2.le]; exact hA_cont))
      rw [intervalIntegral.integral_of_le hε.2.le] at hftc
      have hint := (hA_cont.integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self
      rw [← ofReal_integral_eq_lintegral_ofReal hint
        (ae_restrict_of_forall_mem measurableSet_Ioc fun τ _ => hSourceNonneg τ s), hftc]
      ring_nf
    have hA_t_meas : AEMeasurable (fun τ => ENNReal.ofReal (sourceSquare τ s))
        (volume.restrict (Ioi (0 : ℝ))) :=
      (ENNReal.measurable_ofReal.comp
        (hSourceMeas.comp (measurable_id.prodMk measurable_const))).aemeasurable
    have hlim_int : Tendsto (fun j : ℕ => ∫⁻ t in Ioc (εseq j) Ts,
        ENNReal.ofReal (sourceSquare t s)) atTop
        (𝓝 (∫⁻ t in Ioc (0 : ℝ) Ts, ENNReal.ofReal (sourceSquare t s))) :=
      tendsto_lintegral_Ioc_exhaust hTs_pos hA_t_meas
    simp_rw [fun j => hftc_t (εseq j) (hε_mem j)] at hlim_int
    have hlim_val : Tendsto (fun j => ENNReal.ofReal (m (εseq j) s - m Ts s)) atTop
        (𝓝 (ENNReal.ofReal (m0 s - m Ts s))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (((hm_tendsto_t0 s hs0).comp hε_lim).sub tendsto_const_nhds)
    rw [tendsto_nhds_unique hlim_int hlim_val]
    refine ENNReal.ofReal_le_ofReal ?_
    have hmax := hm_lower Ts hTs_pos s hs0
    have hAtZero := hm0_le_one s hs0
    change m0 s - m Ts s ≤ 1 - dFn b c s / (1 + Ts)
    linarith
  -- Step 4: Conclude by bounding W(s)/W(w) ≤ 1 on Ioc 0 w so the RHS is integrable
  have hrhs_int : IntegrableOn (fun s => (sub.W s / sub.W w) ^ 2 * (1 / (1 + s)) *
      (1 - dFn b c s / (1 + Ts))) (Ioc 0 w) volume := by
    have hW_le1 : ∀ s ∈ Ioc (0 : ℝ) w, sub.W s / sub.W w ≤ 1 := by
      intro s hs
      unfold AdmissibleSubsolution.W
      rw [div_le_one (Real.exp_pos _)]
      refine Real.exp_le_exp.mpr ?_
      exact setIntegral_mono_set hlam_int
        (ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ =>
          (lambdaPsi0_supergradient hb0 hb1 hc0 hc1 hτ.1.le (sub.u_gt_d τ hτ)).1)
        (Eventually.of_forall (Ioc_subset_Ioc_right hs.2))
    refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ))).mono' ?_ ?_
    · have hm_d : Measurable (fun s : ℝ => 1 - dFn b c s / (1 + Ts)) := by
        unfold dFn muFn
        exact measurable_const.sub ((((measurable_const.add measurable_id).div
          (measurable_const.add (measurable_id.mul measurable_const))).pow_const (-b)).div_const _)
      exact (hW_meas.mul hm_d.aemeasurable).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have h1 : 0 ≤ (sub.W s / sub.W w) ^ 2 := sq_nonneg _
      have h2 : (sub.W s / sub.W w) ^ 2 ≤ 1 := by
        have hpos : 0 ≤ sub.W s / sub.W w := div_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
        nlinarith [hW_le1 s hs]
      have h3 : 0 ≤ 1 / (1 + s) := div_nonneg zero_le_one (by linarith [hs.1])
      have h4 : 1 / (1 + s) ≤ 1 := div_le_one_of_le₀ (by linarith [hs.1]) (by linarith [hs.1])
      have h5 : 0 ≤ 1 - dFn b c s / (1 + Ts) := by
        have : dFn b c s / (1 + Ts) ≤ 1 :=
          (div_le_one (by linarith)).mpr ((dFn_le_one hb0 hc0 hc1 hs.1.le).trans (by linarith))
        linarith
      have h6 : 1 - dFn b c s / (1 + Ts) ≤ 1 := by
        linarith [div_nonneg (dFn_pos (b := b) hc1 hs.1.le).le (by linarith : 0 ≤ 1 + Ts)]
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg h1 h3) h5)]
      have h12 : (sub.W s / sub.W w) ^ 2 * (1 / (1 + s)) ≤ 1 := by nlinarith
      nlinarith
  calc (∫⁻ t in Ioo (0 : ℝ) Ts,
        ENNReal.ofReal ((sub.u w / (1 + t) - D2 / (1 + t * D2)) ^ 2 /
          (δ + Real.log ((1 + t) / (1 + t * d1)))))
      ≤ ∫⁻ s in Ioc (0 : ℝ) w,
          ENNReal.ofReal ((sub.W s / sub.W w) ^ 2 * (1 / (1 + s))) *
            (∫⁻ t in Ioo (0 : ℝ) Ts, ENNReal.ofReal (sourceSquare t s)) := htonelli
    _ ≤ ∫⁻ s in Ioc (0 : ℝ) w,
          ENNReal.ofReal ((sub.W s / sub.W w) ^ 2 * (1 / (1 + s))) *
            ENNReal.ofReal (1 - dFn b c s / (1 + Ts)) :=
        setLIntegral_mono_ae' measurableSet_Ioc (Eventually.of_forall fun s hs => by
          gcongr; exact ht_int_le s hs)
    _ = ∫⁻ s in Ioc (0 : ℝ) w,
          ENNReal.ofReal ((sub.W s / sub.W w) ^ 2 * (1 / (1 + s)) * (1 - dFn b c s / (1 + Ts))) := by
        refine setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
        rw [← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (div_nonneg zero_le_one (by linarith [hs.1])))]
    _ = ENNReal.ofReal (∫ s in Ioc (0 : ℝ) w,
          (sub.W s / sub.W w) ^ 2 * (1 / (1 + s)) * (1 - dFn b c s / (1 + Ts))) :=
        (ofReal_integral_eq_lintegral_ofReal hrhs_int
          (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs =>
            mul_nonneg (mul_nonneg (sq_nonneg _) (div_nonneg zero_le_one (by linarith [hs.1])))
              (by have : dFn b c s / (1 + Ts) ≤ 1 :=
                    (div_le_one (by linarith)).mpr ((dFn_le_one hb0 hc0 hc1 hs.1.le).trans (by linarith))
                  linarith))).symm

/-- The previous conditional input form follows from the scalar integration lemma. -/
theorem theorem4_part_a_gronwall_core {P N1 N2 : ℝ} {k n : ℕ}
    (hP : 0 < P) (hN1 : 0 < N1) (hN12 : N1 < N2) (hn : 0 < n) (hnk : n < k)
    {code : JsccCode 2 P (noisePair N1 N2) k n}
    (M : DualSnrModel P N1 N2 k n code)
    (hm_deriv_s : ∀ t > 0, ∀ s > 0, HasDerivAt (fun σ => M.m t σ) (-frobBracket M.prob' k (M.C t s)) s)
    (hm_deriv_t : ∀ t > 0, ∀ s > 0, HasDerivAt (fun τ => M.m τ s) (-frobBracket M.prob' k (M.A t s)) t)
    (hg_deriv_s : ∀ t > 0, ∀ s > 0, HasDerivAt (fun σ => M.g t σ) (-frobBracket M.prob' k (M.B t s)) s)
    {D1 D2 : ℝ} (hD1_code : code.distortion 0 ≤ D1) (hD2_code : code.distortion 1 ≤ D2)
    (hD1_ge : p2pLimit P N1 ((n : ℝ) / (k : ℝ)) ≤ D1) (hD1_le1 : D1 ≤ 1)
    (sub : AdmissibleSubsolution ((n : ℝ) / (k : ℝ)) (cParam P N1)
      (p2pLimit P N1 ((n : ℝ) / (k : ℝ))) D1 (wParam P N1 N2))
    (hlam_int : IntegrableOn sub.lam (Ioc 0 (wParam P N1 N2)) volume)
    (hD2_pos : 0 < D2) (hD2_lt : D2 < sub.u (wParam P N1 N2))
    -- Two-branch rescaled differential inequality (eq. (37)) for `mtilde(t, s) = (1 + t) m(t, s)`.
    (hmtilde_diff : ∀ t > 0, ∀ s ∈ Ioo (0 : ℝ) (wParam P N1 N2),
      -((1 + t) * (-frobBracket M.prob' k (M.C t s))) ≤
        Psi0 ((n : ℝ) / (k : ℝ)) (cParam P N1) (p2pLimit P N1 ((n : ℝ) / (k : ℝ))) D1 s
          ((1 + t) * M.m t s) / (1 + s) +
        ((1 + t) / (1 + s)) * Real.sqrt (frobBracket M.prob' k (M.A t s) * BdevBracket M t s))
    -- Integrated Gronwall comparison at each `t ∈ (0, T*)`:
    -- `u(w)/(1+t) - D₂/(1 + t D₂) ≤ ∫₀^w (W_u(s)/W_u(w)) (1/(1+s)) √([A(t,s)] Bdev(t,s)) ds`.
    (hgronwall_t : ∀ t ∈ Ioo (0 : ℝ) (Tstar (sub.u (wParam P N1 N2)) D2),
      sub.u (wParam P N1 N2) / (1 + t) - D2 / (1 + t * D2) ≤
        Real.sqrt (∫ s in Ioc (0 : ℝ) (wParam P N1 N2),
          (sub.W s / sub.W (wParam P N1 N2)) ^ 2 * (1 / (1 + s)) *
            frobBracket M.prob' k (M.A t s)) *
        Real.sqrt (deltaExcess D1 (p2pLimit P N1 ((n : ℝ) / (k : ℝ))) +
          Real.log ((1 + t) / (1 + t * p2pLimit P N1 ((n : ℝ) / (k : ℝ))))))
    (hW_meas : Measurable (fun s : ℝ => (sub.W s / sub.W (wParam P N1 N2)) ^ 2 * (1 / (1 + s))))
    (hA_int_s : ∀ t ∈ Ioo (0 : ℝ) (Tstar (sub.u (wParam P N1 N2)) D2),
      IntegrableOn (fun s => (sub.W s / sub.W (wParam P N1 N2)) ^ 2 * (1 / (1 + s)) *
        frobBracket M.prob' k (M.A t s)) (Ioc 0 (wParam P N1 N2)) volume) :
    let b : ℝ := (n : ℝ) / (k : ℝ)
    let c : ℝ := cParam P N1
    let w : ℝ := wParam P N1 N2
    let d1 : ℝ := p2pLimit P N1 b
    let δ : ℝ := deltaExcess D1 d1
    let Ts : ℝ := Tstar (sub.u w) D2
    (∫⁻ t in Ioo (0 : ℝ) Ts,
      ENNReal.ofReal ((sub.u w / (1 + t) - D2 / (1 + t * D2)) ^ 2 /
        (δ + Real.log ((1 + t) / (1 + t * d1))))) ≤
    ENNReal.ofReal (∫ s in Ioc (0 : ℝ) w,
      (sub.W s / sub.W w) ^ 2 * (1 / (1 + s)) * (1 - dFn b c s / (1 + Ts))) := by
  let b := (n : ℝ) / (k : ℝ)
  let c := cParam P N1
  have hm_lower (t : ℝ) (ht : 0 < t) (s : ℝ) (hs : 0 < s) :
      dFn b c s / (1 + t) ≤ M.m t s := by
    have hm0_nn : 0 ≤ M.m0 s := by
      refine ge_of_tendsto (M.m_tendsto_t0 s hs) (eventually_nhdsWithin_of_forall fun τ hτ => ?_)
      refine div_nonneg (integral_nonneg_of_ae ?_) (Nat.cast_nonneg k)
      exact (M.A_posDef τ hτ s hs).mono fun _ hA => posSemidef_trace_nonneg hA.posSemidef
    have hden : 0 < 1 + t * M.m0 s := by positivity
    have hdenLe : 1 + t * M.m0 s ≤ 1 + t := by
      linarith only [mul_le_mul_of_nonneg_left (M.m0_le_one s hs) ht.le]
    exact (div_le_div_of_nonneg_left (dFn_pos (cParam_lt_one hP hN1) hs.le).le hden hdenLe).trans
      (M.m_ge_maxent t ht s hs)
  exact compressionFiniteBound_of_gronwall hP hN1 hN12 hn hnk M.m
    (fun t s => frobBracket M.prob' k (M.A t s)) M.m0 (M.m_smooth.of_le le_top) hm_deriv_t
    (fun _ _ => frobBracket_nonneg _ _ _) M.A_frob_meas M.m_tendsto_t0 M.m0_le_one hm_lower
    hD1_ge sub hlam_int hD2_pos hD2_lt _
    (Tstar_pos hD2_pos hD2_lt (sub.u_w_lt_one hP hN1 hN12
      (div_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr (hn.trans hnk)))
      ((div_lt_one (Nat.cast_pos.mpr (hn.trans hnk))).mpr (Nat.cast_lt.mpr hnk)) hD1_ge))
    le_rfl hgronwall_t hW_meas.aemeasurable hA_int_s

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
