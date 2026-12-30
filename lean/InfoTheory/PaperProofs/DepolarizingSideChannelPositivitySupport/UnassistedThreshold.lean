import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.BkmOrderEquiv
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.ClosedBkm

/-!
# Module 2b: Exact Unassisted Less-Noisy Threshold of `D_p` (Theorem 1)

Formalizes **Theorem 1 (`thm:unassisted-ln`)** of `depolarizing-side-channel-positivity`:
1. `unassistedF p = η^2 - 2b - 2 L*(a, b)` is strictly decreasing on `(0, 1/4]`
   (`unassistedF_strictAntiOn`) and admits a unique root `p_ln ∈ (0, 1/4)` (`existsUnique_p_ln`),
   certified via exact Taylor bounds on `psiFn` (`psiFn_taylor_bounds`) to lie in
   `[0.2116781309425629, 0.2116781309425630]` (`p_ln_bracket`).
2. Necessity on `(0, p_ln)`: `J_B(Z; 0) - J_E(Z; 0) = 4 F(p) > 0` (`bkm_depol_Z_sub_comp_zero`).
3. Sufficiency on `[p_ln, 1)`: exact longitudinal (`bkm_depol_Z_le_comp`) and transverse
   (`bkm_depol_X_le_comp`) BKM inequalities for all `r ∈ [0, 1)`.
4. Full qubit BKM dominance (`depol_bkm_le_comp`) and unassisted less-noisy characterization
   (`thm_unassisted_ln`), including `P^{(1)}(D_p) = 0` (`holevo_depol_le_comp`).
-/

open scoped BigOperators Matrix ComplexOrder
open Filter Topology MeasureTheory intervalIntegral

namespace InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

open InfoTheory InfoTheory.PaperProofs.RegularizedReeAdditivityBounds

noncomputable section

private lemma one_sub_sq_mul_pos' {x s : ℝ} (hx1 : x < 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 < 1 - s ^ 2 * x := by
  have hs2 : s ^ 2 ≤ 1 := by nlinarith
  rcases le_total x 0 with h | h <;> nlinarith [sq_nonneg s]

private lemma continuousOn_sum_range {f : ℕ → ℝ → ℝ} {S : Set ℝ}
    (hf : ∀ k, ContinuousOn (f k) S) (N : ℕ) :
    ContinuousOn (fun x => ∑ k ∈ Finset.range N, f k x) S := by
  induction N with
  | zero => simpa using continuousOn_const
  | succ n ih =>
    exact (ih.add (hf n)).congr fun x _ => by simp [Finset.sum_range_succ]

private lemma intervalIntegral_sum_range {f : ℕ → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ k, IntervalIntegrable (f k) volume a b) (N : ℕ) :
    ∫ x in a..b, (∑ k ∈ Finset.range N, f k x) = ∑ k ∈ Finset.range N, ∫ x in a..b, f k x := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hsum_int : IntervalIntegrable (fun x => ∑ k ∈ Finset.range n, f k x) volume a b := by
      clear ih
      induction n with
      | zero => simpa using intervalIntegrable_const (μ := volume)
      | succ m ihm => simpa [Finset.sum_range_succ] using ihm.add (hf m)
    simp only [Finset.sum_range_succ]
    rw [intervalIntegral.integral_add hsum_int (hf n), ih]

/-! ### Section 1: Exact Taylor Bounds for `ψ` and `log` -/

/-- Exact two-sided rational Taylor bound for `ψ(x) = ∫_0^1 (1 - s^2 x)⁻¹ ds` on `x ∈ [0, 1)`:
`∑_{k < N} x^k / (2k + 1) ≤ ψ(x) ≤ ∑_{k < N} x^k / (2k + 1) + x^N / ((2N + 1)(1 - x))`. -/
lemma psiFn_taylor_bounds (N : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    (∑ k ∈ Finset.range N, x ^ k / (2 * (k : ℝ) + 1)) ≤ psiFn x ∧
    psiFn x ≤ (∑ k ∈ Finset.range N, x ^ k / (2 * (k : ℝ) + 1)) +
      x ^ N / ((2 * (N : ℝ) + 1) * (1 - x)) := by
  have hint_pow : ∀ k : ℕ, ∫ s in (0 : ℝ)..1, (s ^ (2 * k) : ℝ) = (2 * (k : ℝ) + 1)⁻¹ := fun k => by
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun u : ℝ => u ^ (2 * k + 1) / (2 * (k : ℝ) + 1)) (s ^ (2 * k)) s := fun s _ => by
      have hpos : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
      convert (hasDerivAt_pow (2 * k + 1) s).div_const (2 * (k : ℝ) + 1) using 1
      push_cast; field_simp [hpos]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuousOn_pow (2 * k)).intervalIntegrable_of_Icc (μ := volume) zero_le_one)]
    simp [one_div]
  have hsum_int :
      ∫ s in (0 : ℝ)..1, (∑ k ∈ Finset.range N, (s ^ 2 * x) ^ k) =
        ∑ k ∈ Finset.range N, x ^ k / (2 * (k : ℝ) + 1) := by
    rw [intervalIntegral_sum_range (f := fun k s => (s ^ 2 * x) ^ k) (fun k =>
      (((continuousOn_pow 2).mul continuousOn_const).pow k).intervalIntegrable_of_Icc (μ := volume) zero_le_one)]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hfun : (fun s : ℝ => (s ^ 2 * x) ^ k) = fun s => x ^ k * s ^ (2 * k) := by
      ext s; rw [mul_pow, ← pow_mul]; ring
    rw [hfun, intervalIntegral.integral_const_mul, hint_pow k, div_eq_mul_inv]
  have hident : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (1 - s ^ 2 * x)⁻¹ = (∑ k ∈ Finset.range N, (s ^ 2 * x) ^ k) +
        (s ^ 2 * x) ^ N * (1 - s ^ 2 * x)⁻¹ := fun s hs => by
    have hpos := one_sub_sq_mul_pos' hx1 hs.1 hs.2
    have hgeom := geom_sum_mul (s ^ 2 * x) N
    have h1 : (∑ k ∈ Finset.range N, (s ^ 2 * x) ^ k) * (1 - s ^ 2 * x) = 1 - (s ^ 2 * x) ^ N := by
      linarith
    field_simp [hpos.ne']
    linarith
  have hcont_psi : ContinuousOn (fun s : ℝ => (1 - s ^ 2 * x)⁻¹) (Set.Icc 0 1) :=
    ContinuousOn.inv₀ (continuousOn_const.sub ((continuousOn_pow 2).mul continuousOn_const))
      fun s hs => (one_sub_sq_mul_pos' hx1 hs.1 hs.2).ne'
  have hcont_sum : ContinuousOn (fun s : ℝ => ∑ k ∈ Finset.range N, (s ^ 2 * x) ^ k) (Set.Icc 0 1) :=
    continuousOn_sum_range (fun k => ((continuousOn_pow 2).mul continuousOn_const).pow k) N
  have hcont_ub : ContinuousOn (fun s : ℝ => (∑ k ∈ Finset.range N, (s ^ 2 * x) ^ k) +
      (s ^ 2 * x) ^ N * (1 - x)⁻¹) (Set.Icc 0 1) :=
    hcont_sum.add ((((continuousOn_pow 2).mul continuousOn_const).pow N).mul continuousOn_const)
  constructor
  · rw [← hsum_int, psiFn]
    refine intervalIntegral.integral_mono_on zero_le_one
      (hcont_sum.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
      (hcont_psi.intervalIntegrable_of_Icc (μ := volume) zero_le_one) fun s hs => ?_
    rw [hident s hs]
    have hpos := one_sub_sq_mul_pos' hx1 hs.1 hs.2
    have hnn : 0 ≤ (s ^ 2 * x) ^ N * (1 - s ^ 2 * x)⁻¹ :=
      mul_nonneg (pow_nonneg (mul_nonneg (sq_nonneg s) hx0) N) (inv_nonneg.mpr hpos.le)
    linarith
  · have hub_int : ∫ s in (0 : ℝ)..1, ((∑ k ∈ Finset.range N, (s ^ 2 * x) ^ k) +
        (s ^ 2 * x) ^ N * (1 - x)⁻¹) =
        (∑ k ∈ Finset.range N, x ^ k / (2 * (k : ℝ) + 1)) +
          x ^ N / ((2 * (N : ℝ) + 1) * (1 - x)) := by
      have hi_sum : IntervalIntegrable (fun s : ℝ => ∑ k ∈ Finset.range N, (s ^ 2 * x) ^ k) volume 0 1 :=
        hcont_sum.intervalIntegrable_of_Icc (μ := volume) zero_le_one
      have hi_rem : IntervalIntegrable (fun s : ℝ => (s ^ 2 * x) ^ N * (1 - x)⁻¹) volume 0 1 :=
        ((((continuousOn_pow 2).mul continuousOn_const).pow N).mul continuousOn_const).intervalIntegrable_of_Icc (μ := volume) zero_le_one
      rw [intervalIntegral.integral_add hi_sum hi_rem, hsum_int]
      congr 1
      have hfun : (fun s : ℝ => (s ^ 2 * x) ^ N * (1 - x)⁻¹) =
          fun s => (x ^ N * (1 - x)⁻¹) * s ^ (2 * N) := by
        ext s; rw [mul_pow, ← pow_mul]; ring
      rw [hfun, intervalIntegral.integral_const_mul, hint_pow N]
      have h1x : 1 - x ≠ 0 := by linarith
      have h2N : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
      field_simp [h1x, h2N]
    rw [← hub_int, psiFn]
    refine intervalIntegral.integral_mono_on zero_le_one
      (hcont_psi.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
      (hcont_ub.intervalIntegrable_of_Icc (μ := volume) zero_le_one) fun s hs => ?_
    rw [hident s hs]
    have h1x : 0 < 1 - x := by linarith
    have hs2 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
    have hle : 1 - x ≤ 1 - s ^ 2 * x := by nlinarith
    have hinv : (1 - s ^ 2 * x)⁻¹ ≤ (1 - x)⁻¹ := inv_anti₀ h1x hle
    have hmul := mul_le_mul_of_nonneg_left hinv (pow_nonneg (mul_nonneg (sq_nonneg s) hx0) N)
    linarith

/-- Exact identity `Real.log r = 2 y ψ(y^2)` where `y = (r - 1) / (r + 1)`, for `r > 0`. -/
lemma log_eq_two_mul_psiFn {r : ℝ} (hr : 0 < r) :
    Real.log r = 2 * ((r - 1) / (r + 1)) * psiFn (((r - 1) / (r + 1)) ^ 2) := by
  set y := (r - 1) / (r + 1)
  have hy_abs : |y| < 1 := by
    rw [abs_lt]
    constructor
    · rw [lt_div_iff₀ (by linarith : 0 < r + 1)]; linarith
    · rw [div_lt_iff₀ (by linarith : 0 < r + 1)]; linarith
  have hy2_lt : y ^ 2 < 1 := by
    have h1 := abs_lt.mp hy_abs
    nlinarith
  by_cases hy0 : y = 0
  · have hr1 : r = 1 := by
      have h1 : (r - 1) / (r + 1) = 0 := hy0
      have h2 := (div_eq_zero_iff.mp h1).resolve_right (by linarith)
      linarith
    subst hr1; simp [y]
  · have hy2_pos : 0 < y ^ 2 := sq_pos_of_ne_zero hy0
    rw [psiFn_eq_log hy2_pos hy2_lt, Real.sqrt_sq_eq_abs]
    rcases lt_or_gt_of_ne hy0 with hlt | hgt
    · rw [abs_of_neg hlt]
      have hrat : (1 + -y) / (1 - -y) = r⁻¹ := by
        dsimp only [y]
        have h1 : 1 + -((r - 1) / (r + 1)) = 2 / (r + 1) := by field_simp [(by linarith : r + 1 ≠ 0)]; ring
        have h2 : 1 - -((r - 1) / (r + 1)) = 2 * r / (r + 1) := by field_simp [(by linarith : r + 1 ≠ 0)]; ring
        rw [h1, h2]; field_simp [hr.ne', (by linarith : r + 1 ≠ 0)]
      rw [hrat, Real.log_inv]
      field_simp [hlt.ne]
    · rw [abs_of_pos hgt]
      have hrat : (1 + y) / (1 - y) = r := by
        dsimp only [y]
        have h1 : 1 + (r - 1) / (r + 1) = 2 * r / (r + 1) := by field_simp [(by linarith : r + 1 ≠ 0)]; ring
        have h2 : 1 - (r - 1) / (r + 1) = 2 / (r + 1) := by field_simp [(by linarith : r + 1 ≠ 0)]; ring
        rw [h1, h2]; field_simp [(by linarith : r + 1 ≠ 0)]
      rw [hrat]
      field_simp [hgt.ne']

/-- Two-sided rational bound for `Real.log r` when `r ≥ 1`, via `y = (r - 1) / (r + 1) ≥ 0`. -/
lemma log_taylor_bounds_ge_one (N : ℕ) {r : ℝ} (hr : 1 ≤ r) :
    let y := (r - 1) / (r + 1)
    2 * y * (∑ k ∈ Finset.range N, (y ^ 2) ^ k / (2 * (k : ℝ) + 1)) ≤ Real.log r ∧
    Real.log r ≤ 2 * y * ((∑ k ∈ Finset.range N, (y ^ 2) ^ k / (2 * (k : ℝ) + 1)) +
      (y ^ 2) ^ N / ((2 * (N : ℝ) + 1) * (1 - y ^ 2))) := by
  intro y
  have hr0 : 0 < r := by linarith
  have hy0 : 0 ≤ y := div_nonneg (by linarith) (by linarith)
  have hy1 : y < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hy2_lt : y ^ 2 < 1 := by nlinarith
  have hb := psiFn_taylor_bounds N (sq_nonneg y) hy2_lt
  rw [log_eq_two_mul_psiFn hr0]
  exact ⟨mul_le_mul_of_nonneg_left hb.1 (by linarith), mul_le_mul_of_nonneg_left hb.2 (by linarith)⟩

/-- Two-sided rational bound for `Real.log r` when `0 < r ≤ 1`, via `r⁻¹ ≥ 1`. -/
lemma log_taylor_bounds_le_one (N : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    let y := (1 - r) / (1 + r);
    -(2 * y * ((∑ k ∈ Finset.range N, (y ^ 2) ^ k / (2 * (k : ℝ) + 1)) +
      (y ^ 2) ^ N / ((2 * (N : ℝ) + 1) * (1 - y ^ 2)))) ≤ Real.log r ∧
    Real.log r ≤ -(2 * y * (∑ k ∈ Finset.range N, (y ^ 2) ^ k / (2 * (k : ℝ) + 1))) := by
  intro y
  have hinv : 1 ≤ r⁻¹ := (one_le_inv₀ hr0).mpr hr1
  have hb := log_taylor_bounds_ge_one N hinv
  have hy_eq : (r⁻¹ - 1) / (r⁻¹ + 1) = y := by
    dsimp only [y]
    have h1 : 1 + r ≠ 0 := by linarith
    field_simp [hr0.ne', h1]
  rw [hy_eq, Real.log_inv] at hb
  exact ⟨by linarith [hb.2], by linarith [hb.1]⟩

/-! ### Section 2: Unassisted Function `F(p)`, Monotonicity, and Certified Root `p_ln` -/

/-- The unassisted less-noisy function `F(p) = η^2 - 2b - 2 L*(a, b)` of Theorem 1. -/
def unassistedF (p : ℝ) : ℝ :=
  depolEta p ^ 2 - 2 * depolB p - 2 * logMeanStar (depolA p) (depolB p)

/-- Elementary inequality `2(u - 1)/(u + 1) < log u` for all `u > 1`. -/
lemma two_mul_sub_div_add_lt_log {u : ℝ} (hu : 1 < u) :
    2 * (u - 1) / (u + 1) < Real.log u := by
  let g : ℝ → ℝ := fun t => Real.log t - 2 * (t - 1) / (t + 1)
  have hg_deriv : ∀ t ∈ Set.Ici (1 : ℝ),
      HasDerivAt g ((t - 1) ^ 2 / (t * (t + 1) ^ 2)) t := fun t ht => by
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
    have hlog := Real.hasDerivAt_log ht0.ne'
    have hnum : HasDerivAt (fun z : ℝ => 2 * (z - 1)) 2 t := by
      have h1 := ((hasDerivAt_id t).sub_const 1).const_mul (2 : ℝ)
      simpa using h1
    have hden : HasDerivAt (fun z : ℝ => z + 1) 1 t := (hasDerivAt_id t).add_const 1
    have hq := hnum.div hden (by linarith : t + 1 ≠ 0)
    convert hlog.sub hq using 1
    field_simp [ht0.ne', (by linarith : t + 1 ≠ 0)]; ring
  have hstrict : StrictMonoOn g (Set.Ici 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 1)
      (fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt) fun t ht => ?_
    have ht' : 1 < t := by simpa [interior_Ici] using ht
    rw [(hg_deriv t ht'.le).deriv]
    exact div_pos (sq_pos_of_pos (by linarith)) (mul_pos (by linarith) (sq_pos_of_pos (by linarith)))
  have h0 : g 1 = 0 := by simp [g]
  have hgt := hstrict (Set.mem_Ici.mpr (le_refl (1 : ℝ))) (Set.mem_Ici.mpr hu.le) hu
  rw [h0] at hgt
  dsimp only [g] at hgt; linarith

/-- `L*(a, b)` is strictly increasing on `(0, 1/2]`. -/
lemma logMeanStar_depol_strictMonoOn :
    StrictMonoOn (fun p => logMeanStar (depolA p) (depolB p)) (Set.Ioc 0 (1 / 2)) := by
  -- Express `L*(a, b) = (a * b) / L(a, b) = u * log u / ((u + 3) * (u - 1))` where `u = (3 - 3p)/p ≥ 3`.
  let h : ℝ → ℝ := fun u => u * Real.log u / ((u + 3) * (u - 1))
  have heq : ∀ p ∈ Set.Ioc (0 : ℝ) (1 / 2),
      logMeanStar (depolA p) (depolB p) = h ((3 - 3 * p) / p) := fun p hp => by
    have ha : 0 < depolA p := by simp [depolA]; linarith [hp.2]
    have hb : 0 < depolB p := by simp [depolB]; linarith [hp.1]
    have hab : depolA p ≠ depolB p := by simp [depolA, depolB]; linarith [hp.2]
    rw [logMeanStar_eq ha hb hab]
    have hrat : depolA p / depolB p = (3 - 3 * p) / p := by
      simp only [depolA, depolB]; field_simp [hp.1.ne']
    rw [hrat]
    dsimp only [h]
    set u := (3 - 3 * p) / p
    have hu1 : 1 < u := by dsimp only [u]; rw [one_lt_div hp.1]; linarith [hp.2]
    have hsub : depolA p - depolB p = (u - 1) * (p / 3) := by
      dsimp only [u, depolA, depolB]; field_simp [hp.1.ne']
    have hu3 : u + 3 = 3 / p := by
      dsimp only [u]; field_simp [hp.1.ne']; ring
    have ha' : depolA p = u * (p / 3) := by
      dsimp only [u, depolA]; field_simp [hp.1.ne']
    rw [hsub, ha']
    simp only [depolB]
    have hlog_ne : Real.log u ≠ 0 := (Real.log_pos hu1).ne'
    have hp_ne : p ≠ 0 := hp.1.ne'
    have hu3_ne : u + 3 ≠ 0 := by linarith
    have hu1_ne : u - 1 ≠ 0 := by linarith
    field_simp [hp_ne, hlog_ne, hu3_ne, hu1_ne]
    rw [hu3]; field_simp [hp_ne]
  have hh_anti : StrictAntiOn h (Set.Ici 3) := by
    have hderiv : ∀ u ∈ Set.Ici (3 : ℝ),
        HasDerivAt h (((u + 3) * (u - 1) - (u ^ 2 + 3) * Real.log u) /
          (((u + 3) * (u - 1)) ^ 2)) u := fun u hu => by
      have hu0 : 0 < u := by linarith [Set.mem_Ici.mp hu]
      have hden_ne : (u + 3) * (u - 1) ≠ 0 := by
        have := Set.mem_Ici.mp hu; nlinarith
      have hnum : HasDerivAt (fun z : ℝ => z * Real.log z) (1 * Real.log u + u * u⁻¹) u :=
        (hasDerivAt_id u).mul (Real.hasDerivAt_log hu0.ne')
      have hden : HasDerivAt (fun z : ℝ => (z + 3) * (z - 1)) (1 * (u - 1) + (u + 3) * 1) u :=
        ((hasDerivAt_id u).add_const 3).mul ((hasDerivAt_id u).sub_const 1)
      convert hnum.div hden hden_ne using 1
      field_simp [hu0.ne', hden_ne]; ring
    refine strictAntiOn_of_deriv_neg (convex_Ici 3)
      (fun u hu => (hderiv u hu).continuousAt.continuousWithinAt) fun u hu => ?_
    have hu' : 3 < u := by simpa [interior_Ici] using hu
    rw [(hderiv u hu'.le).deriv]
    refine div_neg_of_neg_of_pos ?_ (sq_pos_of_pos (by nlinarith))
    have hlog := two_mul_sub_div_add_lt_log (by linarith : 1 < u)
    have h1 : (u ^ 2 + 3) * (2 * (u - 1) / (u + 1)) < (u ^ 2 + 3) * Real.log u :=
      mul_lt_mul_of_pos_left hlog (by positivity)
    have h2 : (u + 3) * (u - 1) ≤ (u ^ 2 + 3) * (2 * (u - 1) / (u + 1)) := by
      rw [← mul_div_assoc, le_div_iff₀ (by linarith : 0 < u + 1)]
      have hfac : (u ^ 2 + 3) * (2 * (u - 1)) - (u + 3) * (u - 1) * (u + 1) = (u - 1) ^ 2 * (u - 3) := by ring
      have hnn : 0 ≤ (u - 1) ^ 2 * (u - 3) := mul_nonneg (sq_nonneg _) (by linarith)
      linarith
    linarith
  intro p1 hp1 p2 hp2 hlt
  dsimp only
  rw [heq p1 hp1, heq p2 hp2]
  have hu1 : 3 ≤ (3 - 3 * p1) / p1 := by rw [le_div_iff₀ hp1.1]; linarith [hp1.2]
  have hu2 : 3 ≤ (3 - 3 * p2) / p2 := by rw [le_div_iff₀ hp2.1]; linarith [hp2.2]
  have hult : (3 - 3 * p2) / p2 < (3 - 3 * p1) / p1 := by
    rw [div_lt_div_iff₀ hp2.1 hp1.1]; nlinarith
  exact hh_anti hu2 hu1 hult

/-- **Theorem 1 (monotonicity)**: `F(p) = η^2 - 2b - 2 L*(a, b)` is strictly decreasing on `(0, 1/4]`. -/
theorem unassistedF_strictAntiOn : StrictAntiOn unassistedF (Set.Ioc 0 (1 / 4)) := by
  intro p1 hp1 p2 hp2 hlt
  unfold unassistedF
  have hη : depolEta p2 ^ 2 < depolEta p1 ^ 2 := by
    have h1 : 0 < depolEta p2 := by simp [depolEta]; linarith [hp2.2]
    have h2 : depolEta p2 < depolEta p1 := by simp [depolEta]; linarith
    nlinarith
  have hb : depolB p1 < depolB p2 := by simp [depolB]; linarith
  have hL : logMeanStar (depolA p1) (depolB p1) < logMeanStar (depolA p2) (depolB p2) :=
    logMeanStar_depol_strictMonoOn ⟨hp1.1, by linarith [hp1.2]⟩ ⟨hp2.1, by linarith [hp2.2]⟩ hlt
  linarith

/-- Continuity of `unassistedF` on `(0, 1/2]`. -/
lemma unassistedF_continuousOn : ContinuousOn unassistedF (Set.Ioc 0 (1 / 2)) := by
  unfold unassistedF
  have hη : ContinuousOn (fun p => depolEta p ^ 2) (Set.Ioc 0 (1 / 2)) :=
    (continuousOn_const.sub ((continuousOn_const.mul continuousOn_id).div_const 3)).pow 2
  have hb : ContinuousOn (fun p => 2 * depolB p) (Set.Ioc 0 (1 / 2)) :=
    continuousOn_const.mul (continuousOn_id.div_const 3)
  have hL : ContinuousOn (fun p => logMeanStar (depolA p) (depolB p)) (Set.Ioc 0 (1 / 2)) := by
    have heq : Set.EqOn (fun p => logMeanStar (depolA p) (depolB p))
        (fun p => depolA p * depolB p * Real.log (depolA p / depolB p) / (depolA p - depolB p))
        (Set.Ioc 0 (1 / 2)) := fun p hp => by
      have ha : 0 < depolA p := by simp [depolA]; linarith [hp.2]
      have hb' : 0 < depolB p := by simp [depolB]; linarith [hp.1]
      have hab : depolA p ≠ depolB p := by simp [depolA, depolB]; linarith [hp.2]
      exact logMeanStar_eq ha hb' hab
    refine ContinuousOn.congr ?_ heq
    have hcA : ContinuousOn depolA (Set.Ioc 0 (1 / 2)) := continuousOn_const.sub continuousOn_id
    have hcB : ContinuousOn depolB (Set.Ioc 0 (1 / 2)) := continuousOn_id.div_const 3
    have hcDiv : ContinuousOn (fun p => depolA p / depolB p) (Set.Ioc 0 (1 / 2)) :=
      hcA.div hcB fun p hp => by simp [depolB]; linarith [hp.1]
    have hcLog : ContinuousOn (fun p => Real.log (depolA p / depolB p)) (Set.Ioc 0 (1 / 2)) :=
      ContinuousOn.log hcDiv fun p hp => by
        have ha : 0 < depolA p := by simp [depolA]; linarith [hp.2]
        have hb' : 0 < depolB p := by simp [depolB]; linarith [hp.1]
        exact (div_pos ha hb').ne'
    exact ((hcA.mul hcB).mul hcLog).div (hcA.sub hcB) fun p hp => by
      simp [depolA, depolB]; linarith [hp.2]
  exact (hη.sub hb).sub (continuousOn_const.mul hL)

/-! ### Section 3: Certified Rational Bracket for `p_ln` (Eq. (12)) -/

/-- Certified lower and upper endpoints of Eq. (12). -/
def pLnLo : ℝ := 2116781309425629 / 10000000000000000
def pLnHi : ℝ := 2116781309425630 / 10000000000000000

/-- Tight rational bracket for `Real.log (3 / 2)` via `log_taylor_bounds_ge_one` with `N = 14`. -/
lemma log_three_halves_bounds :
    (4054651081081643819 / 10000000000000000000 : ℝ) ≤ Real.log (3 / 2) ∧
    Real.log (3 / 2) ≤ (4054651081081643820 / 10000000000000000000 : ℝ) := by
  have hb := log_taylor_bounds_ge_one 14 (r := (3 / 2 : ℝ)) (by norm_num)
  dsimp only at hb
  constructor
  · refine le_trans ?_ hb.1
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num
  · refine le_trans hb.2 ?_
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num

/-- Helper: `unassistedF p = η^2 - 2b - 2ab * log(a/b) / (a - b)` for `p ∈ (0, 3/4)`. -/
lemma unassistedF_eq_log {p : ℝ} (hp0 : 0 < p) (hp34 : p < 3 / 4) :
    unassistedF p = depolEta p ^ 2 - 2 * depolB p -
      2 * (depolA p * depolB p * Real.log (depolA p / depolB p) / (depolA p - depolB p)) := by
  have ha : 0 < depolA p := by simp [depolA]; linarith
  have hb : 0 < depolB p := by simp [depolB]; linarith
  have hab : depolA p ≠ depolB p := by simp [depolA, depolB]; linarith
  unfold unassistedF
  rw [logMeanStar_eq ha hb hab]

/-- `unassistedF pLnLo > 0` (certified via exact rational Taylor bounds). -/
theorem unassistedF_pLnLo_pos : 0 < unassistedF pLnLo := by
  rw [unassistedF_eq_log (by unfold pLnLo; norm_num) (by unfold pLnLo; norm_num)]
  set u := depolA pLnLo / depolB pLnLo
  have hu_pos : 0 < u := by dsimp only [u, depolA, depolB, pLnLo]; norm_num
  -- Factor `u = (3/2)^6 * (u / (729/64))` where `u / (729/64) ∈ (0.98, 1)`
  have hlog_split : Real.log u = 6 * Real.log (3 / 2) + Real.log (u / (729 / 64)) := by
    have h1 : u = (3 / 2 : ℝ) ^ 6 * (u / (729 / 64)) := by ring
    conv_lhs => rw [h1]
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast; ring
  have hq0 : 0 < u / (729 / 64) := by positivity
  have hq1 : u / (729 / 64) ≤ 1 := by dsimp only [u, depolA, depolB, pLnLo]; norm_num
  have hq_ub := (log_taylor_bounds_le_one 5 hq0 hq1).2
  have hq_num : Real.log (u / (729 / 64)) ≤ -193387609417961128 / 10000000000000000000 := by
    refine le_trans hq_ub ?_
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    dsimp only [u, depolA, depolB, pLnLo]
    norm_num
  have hlog_ub : Real.log u ≤ 6 * (4054651081081643820 / 10000000000000000000) +
      (-193387609417961128 / 10000000000000000000) := by
    linarith [hlog_split, log_three_halves_bounds.2, hq_num]
  have hcoeff_pos : 0 < 2 * depolA pLnLo * depolB pLnLo / (depolA pLnLo - depolB pLnLo) := by
    simp only [depolA, depolB, pLnLo]; norm_num
  have hrew : 2 * (depolA pLnLo * depolB pLnLo * Real.log u / (depolA pLnLo - depolB pLnLo)) =
      (2 * depolA pLnLo * depolB pLnLo / (depolA pLnLo - depolB pLnLo)) * Real.log u := by ring
  rw [hrew]
  have hmul := mul_le_mul_of_nonneg_left hlog_ub hcoeff_pos.le
  have hfinal : 0 < depolEta pLnLo ^ 2 - 2 * depolB pLnLo -
      (2 * depolA pLnLo * depolB pLnLo / (depolA pLnLo - depolB pLnLo)) *
        (6 * (4054651081081643820 / 10000000000000000000) +
         (-193387609417961128 / 10000000000000000000)) := by
    simp only [depolEta, depolA, depolB, pLnLo]; norm_num
  linarith

/-- `unassistedF pLnHi < 0` (certified via exact rational Taylor bounds). -/
theorem unassistedF_pLnHi_neg : unassistedF pLnHi < 0 := by
  rw [unassistedF_eq_log (by unfold pLnHi; norm_num) (by unfold pLnHi; norm_num)]
  set u := depolA pLnHi / depolB pLnHi
  have hu_pos : 0 < u := by dsimp only [u, depolA, depolB, pLnHi]; norm_num
  have hlog_split : Real.log u = 6 * Real.log (3 / 2) + Real.log (u / (729 / 64)) := by
    have h1 : u = (3 / 2 : ℝ) ^ 6 * (u / (729 / 64)) := by ring
    conv_lhs => rw [h1]
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast; ring
  have hq0 : 0 < u / (729 / 64) := by positivity
  have hq1 : u / (729 / 64) ≤ 1 := by dsimp only [u, depolA, depolB, pLnHi]; norm_num
  have hq_lb := (log_taylor_bounds_le_one 5 hq0 hq1).1
  have hq_num : (-193387609417967122 / 10000000000000000000 : ℝ) ≤ Real.log (u / (729 / 64)) := by
    refine le_trans ?_ hq_lb
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    dsimp only [u, depolA, depolB, pLnHi]
    norm_num
  have hlog_lb : 6 * (4054651081081643819 / 10000000000000000000) +
      (-193387609417967122 / 10000000000000000000) ≤ Real.log u := by
    linarith [hlog_split, log_three_halves_bounds.1, hq_num]
  have hcoeff_pos : 0 < 2 * depolA pLnHi * depolB pLnHi / (depolA pLnHi - depolB pLnHi) := by
    simp only [depolA, depolB, pLnHi]; norm_num
  have hrew : 2 * (depolA pLnHi * depolB pLnHi * Real.log u / (depolA pLnHi - depolB pLnHi)) =
      (2 * depolA pLnHi * depolB pLnHi / (depolA pLnHi - depolB pLnHi)) * Real.log u := by ring
  rw [hrew]
  have hmul := mul_le_mul_of_nonneg_left hlog_lb hcoeff_pos.le
  have hfinal : depolEta pLnHi ^ 2 - 2 * depolB pLnHi -
      (2 * depolA pLnHi * depolB pLnHi / (depolA pLnHi - depolB pLnHi)) *
        (6 * (4054651081081643819 / 10000000000000000000) +
         (-193387609417967122 / 10000000000000000000)) < 0 := by
    simp only [depolEta, depolA, depolB, pLnHi]; norm_num
  linarith

/-- **Theorem 1 (existence, uniqueness, and certified bracket of `p_ln`, Eq. (12))**:
There exists a unique root `p_ln ∈ (0, 1/4]` of `F(p) = 0`, and it lies in `[pLnLo, pLnHi]`. -/
theorem existsUnique_p_ln :
    ∃! p_ln : ℝ, p_ln ∈ Set.Ioc (0 : ℝ) (1 / 4) ∧ unassistedF p_ln = 0 := by
  have hle : pLnLo ≤ pLnHi := by unfold pLnLo pLnHi; norm_num
  have hsub : Set.Icc pLnLo pLnHi ⊆ Set.Ioc (0 : ℝ) (1 / 2) := fun x hx =>
    ⟨by unfold pLnLo at hx; linarith [hx.1], by unfold pLnHi at hx; linarith [hx.2]⟩
  have hcont : ContinuousOn unassistedF (Set.Icc pLnLo pLnHi) :=
    unassistedF_continuousOn.mono hsub
  have h0 : (0 : ℝ) ∈ Set.Icc (unassistedF pLnHi) (unassistedF pLnLo) :=
    ⟨unassistedF_pLnHi_neg.le, unassistedF_pLnLo_pos.le⟩
  obtain ⟨p0, hp0_mem, hp0_eq⟩ := intermediate_value_Icc' hle hcont h0
  refine ⟨p0, ⟨⟨by unfold pLnLo at hp0_mem; linarith [hp0_mem.1],
                by unfold pLnHi at hp0_mem; linarith [hp0_mem.2]⟩, hp0_eq⟩, ?_⟩
  intro q ⟨hq_mem, hq_eq⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := unassistedF_strictAntiOn hq_mem
      ⟨by unfold pLnLo at hp0_mem; linarith [hp0_mem.1],
       by unfold pLnHi at hp0_mem; linarith [hp0_mem.2]⟩ hlt
    linarith
  · have := unassistedF_strictAntiOn
      ⟨by unfold pLnLo at hp0_mem; linarith [hp0_mem.1],
       by unfold pLnHi at hp0_mem; linarith [hp0_mem.2]⟩ hq_mem hgt
    linarith

/-- The exact unassisted less-noisy threshold `p_ln ∈ (0, 1/4)`. -/
def pLn : ℝ := existsUnique_p_ln.choose

lemma pLn_mem : pLn ∈ Set.Ioc (0 : ℝ) (1 / 4) := existsUnique_p_ln.choose_spec.1.1
lemma unassistedF_pLn : unassistedF pLn = 0 := existsUnique_p_ln.choose_spec.1.2

/-- **Theorem 1 (certified bracket, Eq. (12))**: `p_ln ∈ [0.2116781309425629, 0.2116781309425630]`. -/
theorem pLn_bracket : pLnLo ≤ pLn ∧ pLn ≤ pLnHi := by
  have hlo_mem : pLnLo ∈ Set.Ioc (0 : ℝ) (1 / 4) := by unfold pLnLo; norm_num
  have hhi_mem : pLnHi ∈ Set.Ioc (0 : ℝ) (1 / 4) := by unfold pLnHi; norm_num
  constructor
  · by_contra hlt; push_neg at hlt
    have := unassistedF_strictAntiOn pLn_mem hlo_mem hlt
    linarith [unassistedF_pLn, unassistedF_pLnLo_pos]
  · by_contra hgt; push_neg at hgt
    have := unassistedF_strictAntiOn hhi_mem pLn_mem hgt
    linarith [unassistedF_pLn, unassistedF_pLnHi_neg]

/-! ### Section 4: Necessity on `(0, p_ln)` -/

/-- **Theorem 1 (necessity at `r = 0`)**:
For `p ∈ (0, 3/4)`, `J_B(Z; 0) - J_E(Z; 0) = 4 F(p)`. In particular, for `p ∈ (0, p_ln)`,
`J_E(Z; 0) < J_B(Z; 0)`. -/
theorem bkm_depol_Z_sub_comp_zero {p : ℝ} (hp0 : 0 < p) (hp34 : p < 3 / 4) :
    bkmMetric (depolApply p pauliZ) (depolApply p (blochStateZ 0)) -
      bkmMetric (depolCompApply p pauliZ) (depolCompApply p (blochStateZ 0)) =
      4 * unassistedF p := by
  have hp1 : p < 1 := by linarith
  have hη : 0 < depolEta p := by simp [depolEta]; linarith
  have hΔ : depolDelta p 0 = depolEta p := by
    simp only [depolDelta, zero_pow two_ne_zero, mul_zero, add_zero]
    exact Real.sqrt_sq hη.le
  have hlp : depolLamP p 0 = depolA p := by
    simp only [depolLamP, hΔ, depolA, depolB, depolEta]; ring
  have hlm : depolLamM p 0 = depolB p := by
    simp only [depolLamM, hΔ, depolA, depolB, depolEta]; ring
  rw [bkm_depol_Z hp0 hp1 le_rfl zero_lt_one,
      bkm_depolComp_Z hp0 hp1 le_rfl zero_lt_one (by rw [hΔ]; exact hη),
      hΔ, hlp, hlm]
  have ha : 0 < depolA p := by simp [depolA]; linarith
  have hb : 0 < depolB p := by simp [depolB]; linarith
  have hL : depolA p * depolB p / logMean (depolA p) (depolB p) =
      logMeanStar (depolA p) (depolB p) := rfl
  unfold unassistedF
  rw [← hL]
  field_simp [hη.ne']
  ring

theorem bkm_depol_Z_gt_comp_of_lt_pLn {p : ℝ} (hp0 : 0 < p) (hp : p < pLn) :
    bkmMetric (depolCompApply p pauliZ) (depolCompApply p (blochStateZ 0)) <
      bkmMetric (depolApply p pauliZ) (depolApply p (blochStateZ 0)) := by
  have hp14 : p < 1 / 4 := lt_of_lt_of_le hp pLn_mem.2
  have hF : 0 < unassistedF p := by
    have := unassistedF_strictAntiOn ⟨hp0, hp14.le⟩ pLn_mem hp
    linarith [unassistedF_pLn]
  linarith [bkm_depol_Z_sub_comp_zero hp0 (by linarith)]

/-! ### Section 5: Sufficiency on `[p_ln, 1)` (Longitudinal & Transverse BKM Inequalities) -/

/-- `unassistedF p ≤ 0` for all `p ∈ [p_ln, 3/8]`. -/
lemma unassistedF_nonpos_of_ge_pLn {p : ℝ} (hp1 : pLn ≤ p) (hp2 : p ≤ 3 / 8) :
    unassistedF p ≤ 0 := by
  have hp0 : 0 < p := lt_of_lt_of_le pLn_mem.1 hp1
  rcases le_or_gt p (1 / 4) with hle | hgt
  · rcases eq_or_lt_of_le hp1 with rfl | hlt
    · exact unassistedF_pLn.le
    · have := unassistedF_strictAntiOn pLn_mem ⟨hp0, hle⟩ hlt
      linarith [unassistedF_pLn]
  · -- On `(1/4, 3/8]`, `η^2` and `-2b` decrease and `L*(a, b)` increases on `(0, 1/2]`
    have hη : depolEta p ^ 2 < depolEta pLn ^ 2 := by
      have h1 : 0 < depolEta p := by simp [depolEta]; linarith
      have h2 : depolEta p < depolEta pLn := by simp [depolEta]; linarith [pLn_mem.2]
      nlinarith
    have hb : depolB pLn < depolB p := by simp [depolB]; linarith [pLn_mem.2]
    have hL : logMeanStar (depolA pLn) (depolB pLn) < logMeanStar (depolA p) (depolB p) :=
      logMeanStar_depol_strictMonoOn ⟨pLn_mem.1, by linarith [pLn_mem.2]⟩
        ⟨hp0, by linarith⟩ (lt_of_le_of_lt pLn_mem.2 hgt)
    have hFpLn := unassistedF_pLn
    unfold unassistedF at *
    linarith

/-- Polynomial concavity helper for the longitudinal bound:
on `η ∈ [1/2, 18/25]`, `(1/64) * (1 + η)^4 * (1 + 3η) * (1 - η) ≥ 625 / 5184` (for `η ∈ [2/3, 18/25]`)
and `≥ 405 / 4096` (for `η ∈ [1/2, 2/3]`). -/
lemma long_poly_lb {η : ℝ} (hlo : 1 / 2 ≤ η) (hhi : η ≤ 18 / 25) :
    (4 * ((1 + 3 * η) / 4) * ((1 - η) / 4) + η ^ 4) ^ 3 ≤
      (1 / 64 : ℝ) * (1 + η) ^ 4 * ((1 + 3 * η) * (1 - η)) := by
  let P : ℝ → ℝ := fun x => (1 + x) ^ 4 * ((1 + 3 * x) * (1 - x))
  have hP_d1 : ∀ x : ℝ, HasDerivAt P ((1 + x) ^ 3 * (6 + 4 * x - 18 * x ^ 2)) x := fun x => by
    have h1 : HasDerivAt (fun z : ℝ => (1 + z) ^ 4) (4 * (1 + x) ^ 3 * 1) x :=
      ((hasDerivAt_id x).const_add 1).pow 4
    have h2 : HasDerivAt (fun z : ℝ => (1 + 3 * z) * (1 - z)) (3 * (1 - x) + (1 + 3 * x) * (-1)) x := by
      have ha : HasDerivAt (fun z : ℝ => 1 + 3 * z) 3 x := by
        simpa using ((hasDerivAt_id x).const_mul 3).const_add 1
      have hb : HasDerivAt (fun z : ℝ => 1 - z) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub 1
      exact ha.mul hb
    convert h1.mul h2 using 1; ring
  have hP_d2 : ∀ x : ℝ, HasDerivAt (fun z => (1 + z) ^ 3 * (6 + 4 * z - 18 * z ^ 2))
      ((1 + x) ^ 2 * (22 - 20 * x - 90 * x ^ 2)) x := fun x => by
    have h1 : HasDerivAt (fun z : ℝ => (1 + z) ^ 3) (3 * (1 + x) ^ 2 * 1) x :=
      ((hasDerivAt_id x).const_add 1).pow 3
    have h2 : HasDerivAt (fun z : ℝ => 6 + 4 * z - 18 * z ^ 2) (4 - 36 * x) x := by
      have ha : HasDerivAt (fun z : ℝ => 6 + 4 * z) 4 x := by
        simpa using ((hasDerivAt_id x).const_mul 4).const_add 6
      have hb : HasDerivAt (fun z : ℝ => 18 * z ^ 2) (36 * x) x := by
        convert (hasDerivAt_pow 2 x).const_mul 18 using 1; ring
      exact ha.sub hb
    convert h1.mul h2 using 1; ring
  have hP_concave : ConcaveOn ℝ (Set.Icc (1 / 2 : ℝ) (18 / 25)) P := by
    refine concaveOn_of_deriv2_nonpos (convex_Icc _ _)
      (fun x _ => (hP_d1 x).continuousAt.continuousWithinAt)
      (fun x _ => (hP_d1 x).differentiableAt.differentiableWithinAt)
      (fun x _ => by
        have hderiv : deriv P = fun z => (1 + z) ^ 3 * (6 + 4 * z - 18 * z ^ 2) := by
          ext z; exact (hP_d1 z).deriv
        rw [hderiv]; exact (hP_d2 x).differentiableAt.differentiableWithinAt) fun x hx => by
      have hx' : x ∈ Set.Ioo (1 / 2 : ℝ) (18 / 25) := by simpa [interior_Icc] using hx
      have hderiv : deriv P = fun z => (1 + z) ^ 3 * (6 + 4 * z - 18 * z ^ 2) := by
        ext z; exact (hP_d1 z).deriv
      change deriv (deriv P) x ≤ 0
      rw [hderiv, (hP_d2 x).deriv]
      have hneg : 22 - 20 * x - 90 * x ^ 2 ≤ 0 := by nlinarith [hx'.1]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hneg
  -- Split `[1/2, 18/25]` at `2/3`
  rcases le_or_gt η (2 / 3) with hle | hgt
  · -- On `[1/2, 2/3]`: `f(η) ≤ f(2/3) = 145/324` and `P(η) ≥ min(P(1/2), P(2/3)) = P(1/2) = 405/64`
    have hf : 4 * ((1 + 3 * η) / 4) * ((1 - η) / 4) + η ^ 4 ≤ 145 / 324 := by
      have hf_mono : MonotoneOn (fun x : ℝ => (1 + 2 * x - 3 * x ^ 2) / 4 + x ^ 4) (Set.Icc (1 / 2) (2 / 3)) := by
        have hd : ∀ x : ℝ, HasDerivAt (fun z : ℝ => (1 + 2 * z - 3 * z ^ 2) / 4 + z ^ 4)
            ((1 - 3 * x) / 2 + 4 * x ^ 3) x := fun x => by
          have h1 : HasDerivAt (fun z : ℝ => 1 + 2 * z - 3 * z ^ 2) (2 - 6 * x) x := by
            have ha : HasDerivAt (fun z : ℝ => 1 + 2 * z) 2 x := by
              simpa using ((hasDerivAt_id x).const_mul 2).const_add 1
            have hb : HasDerivAt (fun z : ℝ => 3 * z ^ 2) (6 * x) x := by
              convert (hasDerivAt_pow 2 x).const_mul 3 using 1; ring
            exact ha.sub hb
          convert (h1.div_const 4).add (hasDerivAt_pow 4 x) using 1; ring
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
          (fun x _ => (hd x).continuousAt.continuousWithinAt)
          (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => by
          have hx' : x ∈ Set.Ioo (1 / 2 : ℝ) (2 / 3) := by simpa [interior_Icc] using hx
          rw [(hd x).deriv]; nlinarith [hx'.1, hx'.2, sq_nonneg x]
      have h1 := hf_mono ⟨hlo, hle⟩ ⟨by norm_num, le_rfl⟩ hle
      have h2 : 4 * ((1 + 3 * η) / 4) * ((1 - η) / 4) + η ^ 4 =
          (1 + 2 * η - 3 * η ^ 2) / 4 + η ^ 4 := by ring
      rw [h2]; linarith [show ((1 + 2 * (2 / 3 : ℝ) - 3 * (2 / 3) ^ 2) / 4 + (2 / 3) ^ 4) = 145 / 324 by norm_num]
    have hf_nn : 0 ≤ 4 * ((1 + 3 * η) / 4) * ((1 - η) / 4) + η ^ 4 := by nlinarith [sq_nonneg (η ^ 2)]
    have hP_lb : 405 / 64 ≤ P η := by
      have hcomb := hP_concave.2 (by constructor <;> norm_num : (1 / 2 : ℝ) ∈ Set.Icc (1 / 2) (18 / 25))
        (by constructor <;> norm_num : (2 / 3 : ℝ) ∈ Set.Icc (1 / 2) (18 / 25))
        (div_nonneg (by linarith : 0 ≤ 2 / 3 - η) (by norm_num : (0 : ℝ) ≤ 1 / 6))
        (div_nonneg (by linarith : 0 ≤ η - 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 6))
        (by ring : (2 / 3 - η) / (1 / 6) + (η - 1 / 2) / (1 / 6) = 1)
      have harg : (2 / 3 - η) / (1 / 6) * (1 / 2 : ℝ) + (η - 1 / 2) / (1 / 6) * (2 / 3 : ℝ) = η := by ring
      simp only [smul_eq_mul] at hcomb
      rw [harg] at hcomb
      have hP1 : P (1 / 2) = 405 / 64 := by dsimp only [P]; norm_num
      have hP2 : P (2 / 3) = 625 / 81 := by dsimp only [P]; norm_num
      rw [hP1, hP2] at hcomb
      nlinarith
    calc (4 * ((1 + 3 * η) / 4) * ((1 - η) / 4) + η ^ 4) ^ 3
        ≤ (145 / 324 : ℝ) ^ 3 := pow_le_pow_left₀ hf_nn hf 3
      _ ≤ (1 / 64 : ℝ) * (405 / 64) := by norm_num
      _ ≤ (1 / 64 : ℝ) * P η := by linarith
      _ = (1 / 64 : ℝ) * (1 + η) ^ 4 * ((1 + 3 * η) * (1 - η)) := by dsimp only [P]; ring
  · -- On `[2/3, 18/25]`: `f(η) ≤ f(18/25) < 0.49` and `P(η) ≥ P(2/3) = 625/81`
    have hf : 4 * ((1 + 3 * η) / 4) * ((1 - η) / 4) + η ^ 4 ≤ 49 / 100 := by
      have hf_mono : MonotoneOn (fun x : ℝ => (1 + 2 * x - 3 * x ^ 2) / 4 + x ^ 4) (Set.Icc (2 / 3) (18 / 25)) := by
        have hd : ∀ x : ℝ, HasDerivAt (fun z : ℝ => (1 + 2 * z - 3 * z ^ 2) / 4 + z ^ 4)
            ((1 - 3 * x) / 2 + 4 * x ^ 3) x := fun x => by
          have h1 : HasDerivAt (fun z : ℝ => 1 + 2 * z - 3 * z ^ 2) (2 - 6 * x) x := by
            have ha : HasDerivAt (fun z : ℝ => 1 + 2 * z) 2 x := by
              simpa using ((hasDerivAt_id x).const_mul 2).const_add 1
            have hb : HasDerivAt (fun z : ℝ => 3 * z ^ 2) (6 * x) x := by
              convert (hasDerivAt_pow 2 x).const_mul 3 using 1; ring
            exact ha.sub hb
          convert (h1.div_const 4).add (hasDerivAt_pow 4 x) using 1; ring
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
          (fun x _ => (hd x).continuousAt.continuousWithinAt)
          (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => by
          have hx' : x ∈ Set.Ioo (2 / 3 : ℝ) (18 / 25) := by simpa [interior_Icc] using hx
          rw [(hd x).deriv]; nlinarith [hx'.1, hx'.2, sq_nonneg x]
      have h1 := hf_mono ⟨hgt.le, hhi⟩ ⟨by norm_num, le_rfl⟩ hhi
      have h2 : 4 * ((1 + 3 * η) / 4) * ((1 - η) / 4) + η ^ 4 =
          (1 + 2 * η - 3 * η ^ 2) / 4 + η ^ 4 := by ring
      rw [h2]; linarith [show ((1 + 2 * (18 / 25 : ℝ) - 3 * (18 / 25) ^ 2) / 4 + (18 / 25) ^ 4) ≤ 49 / 100 by norm_num]
    have hf_nn : 0 ≤ 4 * ((1 + 3 * η) / 4) * ((1 - η) / 4) + η ^ 4 := by nlinarith [sq_nonneg (η ^ 2)]
    have hP_lb : 625 / 81 ≤ P η := by
      have hcomb := hP_concave.2 (by constructor <;> norm_num : (2 / 3 : ℝ) ∈ Set.Icc (1 / 2) (18 / 25))
        (by constructor <;> norm_num : (18 / 25 : ℝ) ∈ Set.Icc (1 / 2) (18 / 25))
        (div_nonneg (by linarith : 0 ≤ 18 / 25 - η) (by norm_num : (0 : ℝ) ≤ 4 / 75))
        (div_nonneg (by linarith : 0 ≤ η - 2 / 3) (by norm_num : (0 : ℝ) ≤ 4 / 75))
        (by ring : (18 / 25 - η) / (4 / 75) + (η - 2 / 3) / (4 / 75) = 1)
      have harg : (18 / 25 - η) / (4 / 75) * (2 / 3 : ℝ) + (η - 2 / 3) / (4 / 75) * (18 / 25 : ℝ) = η := by ring
      simp only [smul_eq_mul] at hcomb
      rw [harg] at hcomb
      have hP1 : P (2 / 3) = 625 / 81 := by dsimp only [P]; norm_num
      have hP2 : 625 / 81 ≤ P (18 / 25) := by dsimp only [P]; norm_num
      rw [hP1] at hcomb
      nlinarith
    calc (4 * ((1 + 3 * η) / 4) * ((1 - η) / 4) + η ^ 4) ^ 3
        ≤ (49 / 100 : ℝ) ^ 3 := pow_le_pow_left₀ hf_nn hf 3
      _ ≤ (1 / 64 : ℝ) * (625 / 81) := by norm_num
      _ ≤ (1 / 64 : ℝ) * P η := by linarith
      _ = (1 / 64 : ℝ) * (1 + η) ^ 4 * ((1 + 3 * η) * (1 - η)) := by dsimp only [P]; ring

/-- **Theorem 1 (longitudinal sufficiency)**:
For all `p ∈ [p_ln, 1)` and `r ∈ [0, 1)`, `J_B(Z; r) ≤ J_E(Z; r)`. -/
theorem bkm_depol_Z_le_comp {p r : ℝ} (hp1 : pLn ≤ p) (hp2 : p < 1) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    bkmMetric (depolApply p pauliZ) (depolApply p (blochStateZ r)) ≤
      bkmMetric (depolCompApply p pauliZ) (depolCompApply p (blochStateZ r)) := by
  have hp0 : 0 < p := lt_of_lt_of_le pLn_mem.1 hp1
  by_cases h38 : 3 / 8 ≤ p
  · -- Easy regime `p ∈ [3/8, 1)`: `4 η^2 ≤ 1 ≤ 8 b`!
    by_cases h34 : p = 3 / 4 ∧ r = 0
    · rcases h34 with ⟨rfl, rfl⟩
      rw [bkm_depol_Z (by norm_num) (by norm_num) le_rfl zero_lt_one, bkm_depolComp_three_quarters.1]
      simp [depolEta]; norm_num
    · have hΔ_pos : 0 < depolDelta p r := by
        refine Real.sqrt_pos.mpr ?_
        have ha : 0 < depolA p := by simp [depolA]; linarith
        have hb : 0 < depolB p := by simp [depolB]; linarith
        by_cases hr : r = 0
        · subst hr
          have hp_ne : p ≠ 3 / 4 := fun h => h34 ⟨h, rfl⟩
          have hη_ne : depolEta p ≠ 0 := by simp [depolEta]; intro h; apply hp_ne; linarith
          nlinarith [sq_pos_of_ne_zero hη_ne]
        · have hr_pos : 0 < r ^ 2 := sq_pos_of_ne_zero hr
          nlinarith [sq_nonneg (depolEta p), mul_pos ha hb]
      rw [bkm_depol_Z hp0 hp2 hr0 hr1, bkm_depolComp_Z hp0 hp2 hr0 hr1 hΔ_pos]
      have hη_le : 4 * depolEta p ^ 2 ≤ 8 * depolB p := by
        simp only [depolEta, depolB]
        have h1 : depolEta p ^ 2 ≤ 1 / 4 := by
          simp only [depolEta]; nlinarith
        nlinarith [show (1 - 4 * p / 3) ^ 2 ≤ 1 / 4 by nlinarith]
      have hη_abs : depolEta p ^ 2 ≤ 1 := by simp only [depolEta]; nlinarith
      have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
      have h1ηr2 : 1 - r ^ 2 ≤ 1 - depolEta p ^ 2 * r ^ 2 := by nlinarith [sq_nonneg r]
      have hterm1 : 4 * depolEta p ^ 2 / (1 - depolEta p ^ 2 * r ^ 2) ≤ 8 * depolB p / (1 - r ^ 2) :=
        calc 4 * depolEta p ^ 2 / (1 - depolEta p ^ 2 * r ^ 2)
            ≤ 4 * depolEta p ^ 2 / (1 - r ^ 2) := div_le_div_of_nonneg_left (by positivity) h1r2 h1ηr2
          _ ≤ 8 * depolB p / (1 - r ^ 2) := div_le_div_of_nonneg_right hη_le h1r2.le
      have hnonneg2 : 0 ≤ 16 * depolA p * depolB p * (depolA p + depolB p) * r ^ 2 /
          (depolDelta p r ^ 2 * (1 - r ^ 2)) := by
        have ha : 0 < depolA p := by simp [depolA]; linarith
        have hb : 0 < depolB p := by simp [depolB]; linarith
        positivity
      have hnonneg3 : 0 ≤ 8 * depolA p * depolB p * depolEta p ^ 2 /
          (depolDelta p r ^ 2 * logMean (depolLamP p r) (depolLamM p r)) := by
        have ha : 0 < depolA p := by simp [depolA]; linarith
        have hb : 0 < depolB p := by simp [depolB]; linarith
        have hL : 0 < logMean (depolLamP p r) (depolLamM p r) :=
          logMean_pos (depolLamP_pos hp0 hp2 hr0 hr1) (depolLamM_pos hp0 hp2 hr0 hr1)
        positivity
      linarith
  · -- Core regime `p ∈ [p_ln, 3/8)` so `η ∈ (1/2, 18/25]`
    push_neg at h38
    have hη_lo : 1 / 2 ≤ depolEta p := by simp [depolEta]; linarith
    have hη_hi : depolEta p ≤ 18 / 25 := by
      simp only [depolEta]
      have := pLn_bracket.1; unfold pLnLo at this; linarith
    have hη_pos : 0 < depolEta p := by linarith
    have ha : 0 < depolA p := by simp [depolA]; linarith
    have hb : 0 < depolB p := by simp [depolB]; linarith
    have hΔ_sq : depolDelta p r ^ 2 = depolEta p ^ 2 + 4 * depolA p * depolB p * r ^ 2 :=
      depolDelta_sq hp0.le hp2.le
    have hΔ_pos : 0 < depolDelta p r := Real.sqrt_pos.mpr (by positivity)
    rw [bkm_depol_Z hp0 hp2 hr0 hr1, bkm_depolComp_Z hp0 hp2 hr0 hr1 hΔ_pos]
    set a := depolA p; set b := depolB p; set η := depolEta p
    set Δ := depolDelta p r; set lp := depolLamP p r; set lm := depolLamM p r
    have hF : unassistedF p ≤ 0 := unassistedF_nonpos_of_ge_pLn hp1 h38.le
    have hF_ineq : 4 * η ^ 2 ≤ 8 * b + 8 * a * b / logMean a b := by
      unfold unassistedF logMeanStar at hF
      have h1 : η ^ 2 - 2 * b - 2 * (a * b / logMean a b) ≤ 0 := hF
      have h2 : 4 * (2 * (a * b / logMean a b)) = 8 * a * b / logMean a b := by ring
      linarith
    have hLab_pos : 0 < logMean a b := logMean_pos ha hb
    have hLlm_pos : 0 < logMean lp lm :=
      logMean_pos (depolLamP_pos hp0 hp2 hr0 hr1) (depolLamM_pos hp0 hp2 hr0 hr1)
    -- `L(λ_+, λ_-) ≤ L(a, b)` since `λ_+ + λ_- = a + b` and `Δ ≥ η`
    have hL_le : logMean lp lm ≤ logMean a b := by
      rw [logMean_eq_div_psiFn (depolLamP_pos hp0 hp2 hr0 hr1) (depolLamM_pos hp0 hp2 hr0 hr1),
          logMean_eq_div_psiFn ha hb, depolLamP_add_depolLamM, depolLamP_sub_depolLamM]
      have hψ_mono : psiFn (((a - b) / (a + b)) ^ 2) ≤ psiFn ((Δ / (a + b)) ^ 2) := by
        have hc1_lt : ((a - b) / (a + b)) ^ 2 < 1 := by
          rw [div_pow, div_lt_one (sq_pos_of_pos (by linarith))]; nlinarith
        have hc2_lt : (Δ / (a + b)) ^ 2 < 1 := by
          rw [div_pow, div_lt_one (sq_pos_of_pos (by linarith))]
          have h1 : (a + b) ^ 2 - Δ ^ 2 = 4 * a * b * (1 - r ^ 2) := by
            rw [hΔ_sq]; simp only [a, b, η, depolA, depolB, depolEta]; ring
          have h2 : 0 < 4 * a * b * (1 - r ^ 2) := mul_pos (by positivity) (by nlinarith)
          linarith
        have hcle : ((a - b) / (a + b)) ^ 2 ≤ (Δ / (a + b)) ^ 2 := by
          rw [div_pow, div_pow]
          refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
          have hsub : a - b = η := by simp only [a, b, η, depolA, depolB, depolEta]; ring
          rw [hsub, hΔ_sq]; nlinarith [mul_pos ha hb, sq_nonneg r]
        -- `ψ` is nondecreasing on `[0, 1)` directly from its integral definition
        have hci : ∀ u < 1, ContinuousOn (fun s : ℝ => (1 - s ^ 2 * u)⁻¹) (Set.Icc 0 1) := fun u hu =>
          ContinuousOn.inv₀ (continuousOn_const.sub ((continuousOn_pow 2).mul continuousOn_const))
            fun s hs => (one_sub_sq_mul_pos' hu hs.1 hs.2).ne'
        exact intervalIntegral.integral_mono_on zero_le_one
          ((hci _ hc1_lt).intervalIntegrable_of_Icc (μ := volume) zero_le_one)
          ((hci _ hc2_lt).intervalIntegrable_of_Icc (μ := volume) zero_le_one) fun s hs =>
          inv_anti₀ (one_sub_sq_mul_pos' hc2_lt hs.1 hs.2) (by nlinarith [sq_nonneg s])
      have hψ1_pos : 0 < psiFn (((a - b) / (a + b)) ^ 2) := by
        refine psiFn_pos ?_; rw [div_pow, div_lt_one (sq_pos_of_pos (by linarith))]; nlinarith
      exact div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)
    -- Step 1: `2(a+b) L(a,b) ≥ 4ab + η^4` via `logMean_ge_rpow` and `long_poly_lb`
    have hkey : 4 * a * b + η ^ 4 ≤ 2 * (a + b) * logMean a b := by
      have hLge := logMean_ge_rpow ha hb
      have h1 : 2 * (a + b) * ((a * b) ^ (1 / 3 : ℝ) * ((a + b) / 2) ^ (1 / 3 : ℝ)) ≤
          2 * (a + b) * logMean a b := mul_le_mul_of_nonneg_left hLge (by linarith)
      refine le_trans ?_ h1
      have ha_eq : a = (1 + 3 * η) / 4 := by simp only [a, η, depolA, depolEta]; ring
      have hb_eq : b = (1 - η) / 4 := by simp only [b, η, depolB, depolEta]; ring
      have hpoly := long_poly_lb hη_lo hη_hi
      rw [← ha_eq, ← hb_eq] at hpoly
      have hrhs_cube : (2 * (a + b) * ((a * b) ^ (1 / 3 : ℝ) * ((a + b) / 2) ^ (1 / 3 : ℝ))) ^ 3 =
          (1 / 64 : ℝ) * (1 + η) ^ 4 * ((1 + 3 * η) * (1 - η)) := by
        have hab3 : ((a * b) ^ (1 / 3 : ℝ)) ^ 3 = a * b := by
          rw [← Real.rpow_natCast ((a * b) ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul (mul_pos ha hb).le]; norm_num
        have havg3 : (((a + b) / 2) ^ (1 / 3 : ℝ)) ^ 3 = (a + b) / 2 := by
          rw [← Real.rpow_natCast (((a + b) / 2) ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul (by linarith : 0 ≤ (a + b) / 2)]; norm_num
        rw [mul_pow, mul_pow, mul_pow, hab3, havg3, ha_eq, hb_eq]; ring
      have hnn1 : 0 ≤ 4 * a * b + η ^ 4 := by positivity
      have hnn2 : 0 ≤ 2 * (a + b) * ((a * b) ^ (1 / 3 : ℝ) * ((a + b) / 2) ^ (1 / 3 : ℝ)) := by positivity
      rw [← hrhs_cube] at hpoly
      by_contra hlt; push_neg at hlt
      have := pow_lt_pow_left₀ hlt hnn2 (by norm_num : 3 ≠ 0)
      linarith
    -- Step 2: Combine with `F(p) ≤ 0` and `L(λ_+, λ_-) ≤ L(a, b)`
    have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
    have hη2_lt : η ^ 2 < 1 := by nlinarith
    have h1ηr2 : 0 < 1 - η ^ 2 * r ^ 2 := by nlinarith [sq_nonneg r]
    have h1_le : 1 - r ^ 2 ≤ 1 - η ^ 2 * r ^ 2 := by nlinarith [sq_nonneg r]
    have hJB_ub : 4 * η ^ 2 / (1 - η ^ 2 * r ^ 2) ≤
        8 * b / (1 - r ^ 2) + 8 * a * b / (logMean a b * (1 - η ^ 2 * r ^ 2)) := by
      have h1 : 4 * η ^ 2 / (1 - η ^ 2 * r ^ 2) ≤ (8 * b + 8 * a * b / logMean a b) / (1 - η ^ 2 * r ^ 2) :=
        div_le_div_of_nonneg_right hF_ineq h1ηr2.le
      have h2 : 8 * b / (1 - η ^ 2 * r ^ 2) ≤ 8 * b / (1 - r ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) h1r2 h1_le
      have h3 : (8 * b + 8 * a * b / logMean a b) / (1 - η ^ 2 * r ^ 2) =
          8 * b / (1 - η ^ 2 * r ^ 2) + 8 * a * b / (logMean a b * (1 - η ^ 2 * r ^ 2)) := by
        field_simp [h1ηr2.ne', hLab_pos.ne']
      linarith
    have hrem : 8 * a * b / (logMean a b * (1 - η ^ 2 * r ^ 2)) ≤
        16 * a * b * (a + b) * r ^ 2 / (Δ ^ 2 * (1 - r ^ 2)) +
        8 * a * b * η ^ 2 / (Δ ^ 2 * logMean a b) := by
      have hdiff_eq : 8 * a * b / (logMean a b * (1 - η ^ 2 * r ^ 2)) -
          8 * a * b * η ^ 2 / (Δ ^ 2 * logMean a b) =
          8 * a * b * r ^ 2 * (4 * a * b + η ^ 4) / (Δ ^ 2 * logMean a b * (1 - η ^ 2 * r ^ 2)) := by
        field_simp [hLab_pos.ne', h1ηr2.ne', hΔ_pos.ne']
        linear_combination hΔ_sq
      have hle1 : 8 * a * b * r ^ 2 * (4 * a * b + η ^ 4) / (Δ ^ 2 * logMean a b * (1 - η ^ 2 * r ^ 2)) ≤
          8 * a * b * r ^ 2 * (2 * (a + b) * logMean a b) / (Δ ^ 2 * logMean a b * (1 - η ^ 2 * r ^ 2)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hkey (by positivity)) (by positivity)
      have hsimp : 8 * a * b * r ^ 2 * (2 * (a + b) * logMean a b) / (Δ ^ 2 * logMean a b * (1 - η ^ 2 * r ^ 2)) =
          16 * a * b * (a + b) * r ^ 2 / (Δ ^ 2 * (1 - η ^ 2 * r ^ 2)) := by
        field_simp [hLab_pos.ne', hΔ_pos.ne', h1ηr2.ne']; ring
      have hle2 : 16 * a * b * (a + b) * r ^ 2 / (Δ ^ 2 * (1 - η ^ 2 * r ^ 2)) ≤
          16 * a * b * (a + b) * r ^ 2 / (Δ ^ 2 * (1 - r ^ 2)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left h1_le (sq_nonneg Δ))
      linarith
    have hL_term : 8 * a * b * η ^ 2 / (Δ ^ 2 * logMean a b) ≤
        8 * a * b * η ^ 2 / (Δ ^ 2 * logMean lp lm) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hL_le (sq_nonneg Δ))
    linarith

/-- **Eq. (14) (transverse log-derivative inequality)**:
For `η ∈ [1/2, 18/25]`, `c ∈ [2/3, 36/43]`, and `t ∈ [0, 1)`,
`η^2 φ(η^2 t) ≤ (1 - c^2) φ(c^2 + (1 - c^2) t)`. -/
private lemma transverse_deriv_ineq {η c t : ℝ}
    (hη_lo : 1 / 2 ≤ η) (hη_hi : η ≤ 18 / 25)
    (hc2_lo : 4 / 9 ≤ c ^ 2) (hc2_hi : c ^ 2 ≤ (36 / 43 : ℝ) ^ 2)
    (ht0 : 0 ≤ t) (ht1 : t < 1) :
    η ^ 2 * phiFn (η ^ 2 * t) ≤ (1 - c ^ 2) * phiFn (c ^ 2 + (1 - c ^ 2) * t) := by
  have h1c2_lo : 553 / 1849 ≤ 1 - c ^ 2 := by linarith [show (36 / 43 : ℝ) ^ 2 = 1296 / 1849 by norm_num]
  have h1c2_hi : 1 - c ^ 2 ≤ 5 / 9 := by linarith
  have h1c2_pos : 0 < 1 - c ^ 2 := by linarith
  have hη2_le : η ^ 2 ≤ (18 / 25 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hη_hi 2
  have hη2_lt : η ^ 2 < 1 := by linarith [show (18 / 25 : ℝ) ^ 2 < 1 by norm_num]
  have harg_lt : c ^ 2 + (1 - c ^ 2) * t < 1 := by nlinarith
  have hηt_lt : η ^ 2 * t < 1 := by nlinarith
  have hηt_nn : 0 ≤ η ^ 2 * t := mul_nonneg (sq_nonneg _) ht0
  set v : ℝ := (1 - c ^ 2) ^ (1 / 3 : ℝ)
  have hv_pos : 0 < v := Real.rpow_pos_of_pos h1c2_pos _
  have hv3 : v ^ 3 = 1 - c ^ 2 := by
    dsimp only [v]
    rw [← Real.rpow_natCast ((1 - c ^ 2) ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul h1c2_pos.le]; norm_num
  have hv_lo : 668 / 1000 ≤ v := by
    by_contra hlt; push Not at hlt
    have := pow_lt_pow_left₀ hlt hv_pos.le (by norm_num : 3 ≠ 0)
    linarith [show (668 / 1000 : ℝ) ^ 3 < 553 / 1849 by norm_num]
  have hv_hi : v ≤ 823 / 1000 := by
    by_contra hgt; push Not at hgt
    have := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num : 3 ≠ 0)
    linarith [show 5 / 9 < (823 / 1000 : ℝ) ^ 3 by norm_num]
  rcases le_or_gt t (1 / 2) with ht12 | ht12
  · -- Case `t ∈ [0, 1/2]`
    have hphi_ub : η ^ 2 * phiFn (η ^ 2 * t) ≤ 234 / 1000 := by
      have h1 := phiFn_le hηt_nn hηt_lt
      have h2 : η ^ 2 * phiFn (η ^ 2 * t) ≤ η ^ 2 / (3 * (1 - η ^ 2 * t)) := by
        have := mul_le_mul_of_nonneg_left h1 (sq_nonneg η)
        linarith [show η ^ 2 * (1 / (3 * (1 - η ^ 2 * t))) = η ^ 2 / (3 * (1 - η ^ 2 * t)) by ring]
      have h4 : 1 - (18 / 25 : ℝ) ^ 2 * (1 / 2) ≤ 1 - η ^ 2 * t := by
        have hmul : η ^ 2 * t ≤ (18 / 25 : ℝ) ^ 2 * (1 / 2) :=
          mul_le_mul hη2_le ht12 ht0 (by positivity)
        linarith
      have h5 : η ^ 2 / (3 * (1 - η ^ 2 * t)) ≤ (18 / 25 : ℝ) ^ 2 / (3 * (1 - (18 / 25 : ℝ) ^ 2 * (1 / 2))) :=
        calc η ^ 2 / (3 * (1 - η ^ 2 * t))
            ≤ (18 / 25 : ℝ) ^ 2 / (3 * (1 - η ^ 2 * t)) := div_le_div_of_nonneg_right hη2_le (by linarith)
          _ ≤ (18 / 25 : ℝ) ^ 2 / (3 * (1 - (18 / 25 : ℝ) ^ 2 * (1 / 2))) :=
              div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
      have hnum : (18 / 25 : ℝ) ^ 2 / (3 * (1 - (18 / 25 : ℝ) ^ 2 * (1 / 2))) ≤ 234 / 1000 := by norm_num
      linarith
    have hphi_lb : 263 / 1000 ≤ (1 - c ^ 2) * phiFn (c ^ 2 + (1 - c ^ 2) * t) := by
      have harg_nn : 0 ≤ c ^ 2 + (1 - c ^ 2) * t := add_nonneg (sq_nonneg c) (mul_nonneg h1c2_pos.le ht0)
      have harg_ge : c ^ 2 ≤ c ^ 2 + (1 - c ^ 2) * t := le_add_of_nonneg_right (mul_nonneg h1c2_pos.le ht0)
      have hmono : phiFn (c ^ 2) ≤ phiFn (c ^ 2 + (1 - c ^ 2) * t) :=
        phiFn_strictMonoOn.monotoneOn ⟨sq_nonneg c, by linarith⟩ ⟨harg_nn, harg_lt⟩ harg_ge
      have hge := phiFn_ge (by linarith : 0 < c ^ 2) (by linarith : c ^ 2 < 1)
      have hpow : (1 - c ^ 2) ^ (-(2 / 3 : ℝ)) = v⁻¹ ^ 2 := by
        have hv2 : v ^ 2 = (1 - c ^ 2) ^ (2 / 3 : ℝ) := by
          dsimp only [v]
          rw [← Real.rpow_natCast ((1 - c ^ 2) ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul h1c2_pos.le]
          norm_num
        rw [Real.rpow_neg h1c2_pos.le, ← hv2, inv_pow]
      have halg : (1 - c ^ 2) * (((1 - c ^ 2) ^ (-(2 / 3 : ℝ)) - 1) / (2 * c ^ 2)) =
          (1 / 2) * (1 - (1 + v + v ^ 2)⁻¹) := by
        rw [hpow, show c ^ 2 = 1 - v ^ 3 by linarith [hv3]]
        have h1v3 : 1 - v ^ 3 ≠ 0 := by linarith [hv3]
        have h1vv2 : 1 + v + v ^ 2 ≠ 0 := by positivity
        field_simp [hv_pos.ne', h1v3, h1vv2]; ring
      have hv_bound : 263 / 1000 ≤ (1 / 2 : ℝ) * (1 - (1 + v + v ^ 2)⁻¹) := by
        have hv2_lo : (668 / 1000 : ℝ) ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ (by norm_num) hv_lo 2
        have hden : 1 + (668 / 1000 : ℝ) + (668 / 1000) ^ 2 ≤ 1 + v + v ^ 2 := by linarith
        have hinv : (1 + v + v ^ 2)⁻¹ ≤ (1 + (668 / 1000 : ℝ) + (668 / 1000) ^ 2)⁻¹ :=
          inv_anti₀ (by norm_num) hden
        have hnum : (263 / 1000 : ℝ) ≤ (1 / 2) * (1 - (1 + (668 / 1000 : ℝ) + (668 / 1000) ^ 2)⁻¹) := by norm_num
        linarith
      have hstep := mul_le_mul_of_nonneg_left (le_trans hge hmono) h1c2_pos.le
      linarith
    linarith
  · -- Case `t ∈ (1/2, 1)`
    have hphi_ub : η ^ 2 * phiFn (η ^ 2 * t) ≤ 359 / 1000 := by
      have h1 := phiFn_le hηt_nn hηt_lt
      have h2 : η ^ 2 * phiFn (η ^ 2 * t) ≤ η ^ 2 / (3 * (1 - η ^ 2 * t)) := by
        have := mul_le_mul_of_nonneg_left h1 (sq_nonneg η)
        linarith [show η ^ 2 * (1 / (3 * (1 - η ^ 2 * t))) = η ^ 2 / (3 * (1 - η ^ 2 * t)) by ring]
      have h4 : 1 - (18 / 25 : ℝ) ^ 2 ≤ 1 - η ^ 2 * t := by
        have hmul : η ^ 2 * t ≤ (18 / 25 : ℝ) ^ 2 * 1 := mul_le_mul hη2_le ht1.le ht0 (by positivity)
        linarith
      have h5 : η ^ 2 / (3 * (1 - η ^ 2 * t)) ≤ (18 / 25 : ℝ) ^ 2 / (3 * (1 - (18 / 25 : ℝ) ^ 2)) :=
        calc η ^ 2 / (3 * (1 - η ^ 2 * t))
            ≤ (18 / 25 : ℝ) ^ 2 / (3 * (1 - η ^ 2 * t)) := div_le_div_of_nonneg_right hη2_le (by linarith)
          _ ≤ (18 / 25 : ℝ) ^ 2 / (3 * (1 - (18 / 25 : ℝ) ^ 2)) :=
              div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
      have hnum : (18 / 25 : ℝ) ^ 2 / (3 * (1 - (18 / 25 : ℝ) ^ 2)) ≤ 359 / 1000 := by norm_num
      linarith
    have hphi_lb : 360 / 1000 ≤ (1 - c ^ 2) * phiFn (c ^ 2 + (1 - c ^ 2) * t) := by
      have hmid_lt : (1 + c ^ 2) / 2 < 1 := by linarith
      have hmid_pos : 0 < (1 + c ^ 2) / 2 := by linarith
      have harg_nn : 0 ≤ c ^ 2 + (1 - c ^ 2) * t := add_nonneg (sq_nonneg c) (mul_nonneg h1c2_pos.le ht0)
      have harg_ge : (1 + c ^ 2) / 2 ≤ c ^ 2 + (1 - c ^ 2) * t := by
        have : (1 - c ^ 2) * (1 / 2) ≤ (1 - c ^ 2) * t := mul_le_mul_of_nonneg_left ht12.le h1c2_pos.le
        linarith
      have hmono : phiFn ((1 + c ^ 2) / 2) ≤ phiFn (c ^ 2 + (1 - c ^ 2) * t) :=
        phiFn_strictMonoOn.monotoneOn ⟨hmid_pos.le, hmid_lt⟩ ⟨harg_nn, harg_lt⟩ harg_ge
      have hge := phiFn_ge hmid_pos hmid_lt
      have h1mid : 1 - (1 + c ^ 2) / 2 = (1 - c ^ 2) / 2 := by ring
      have hpow2 : ((1 - c ^ 2) / 2) ^ (-(2 / 3 : ℝ)) = (2 : ℝ) ^ (2 / 3 : ℝ) * v⁻¹ ^ 2 := by
        have hv2 : v ^ 2 = (1 - c ^ 2) ^ (2 / 3 : ℝ) := by
          dsimp only [v]
          rw [← Real.rpow_natCast ((1 - c ^ 2) ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul h1c2_pos.le]
          norm_num
        rw [Real.div_rpow h1c2_pos.le zero_le_two, Real.rpow_neg h1c2_pos.le, Real.rpow_neg zero_le_two,
            div_inv_eq_mul, ← hv2, inv_pow]
        ring
      have h2rpow : (15874 / 10000 : ℝ) ≤ (2 : ℝ) ^ (2 / 3 : ℝ) := by
        by_contra hlt; push Not at hlt
        have h3 := pow_lt_pow_left₀ hlt (Real.rpow_nonneg zero_le_two _) (by norm_num : 3 ≠ 0)
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (2 / 3 : ℝ)) 3, ← Real.rpow_mul zero_le_two] at h3
        norm_num at h3
      have halg : (1 - c ^ 2) * ((((1 - c ^ 2) / 2) ^ (-(2 / 3 : ℝ)) - 1) / (2 * ((1 + c ^ 2) / 2))) =
          ((2 : ℝ) ^ (2 / 3 : ℝ) * v - v ^ 3) / (2 - v ^ 3) := by
        rw [hpow2, show 1 + c ^ 2 = 2 - v ^ 3 by linarith [hv3], ← hv3]
        have h2v3 : 2 - v ^ 3 ≠ 0 := by linarith [hv3]
        field_simp [hv_pos.ne', h2v3]
      have hv_bound : 360 / 1000 ≤ ((2 : ℝ) ^ (2 / 3 : ℝ) * v - v ^ 3) / (2 - v ^ 3) := by
        rw [le_div_iff₀ (by linarith [hv3])]
        have h1 : (15874 / 10000 : ℝ) * v ≤ (2 : ℝ) ^ (2 / 3 : ℝ) * v :=
          mul_le_mul_of_nonneg_right h2rpow hv_pos.le
        have hv3_le : v ^ 3 ≤ (823 / 1000 : ℝ) ^ 2 * v := by
          have hsq : v ^ 2 ≤ (823 / 1000 : ℝ) ^ 2 := pow_le_pow_left₀ hv_pos.le hv_hi 2
          calc v ^ 3 = v ^ 2 * v := by ring
            _ ≤ (823 / 1000 : ℝ) ^ 2 * v := mul_le_mul_of_nonneg_right hsq hv_pos.le
        linarith
      have hstep := mul_le_mul_of_nonneg_left (le_trans hge hmono) h1c2_pos.le
      rw [h1mid, halg] at hstep
      linarith
    linarith

private lemma transverse_log_ineq {η c u : ℝ}
    (hη_lo : 1 / 2 ≤ η) (hη_hi : η ≤ 18 / 25)
    (hc2_lo : 4 / 9 ≤ c ^ 2) (hc2_hi : c ^ 2 ≤ (36 / 43 : ℝ) ^ 2)
    (hu0 : 0 ≤ u) (hu1 : u < 1) :
    Real.log (psiFn (η ^ 2 * u)) ≤
      Real.log (psiFn (c ^ 2 + (1 - c ^ 2) * u)) - Real.log (psiFn (c ^ 2)) := by
  have h1c2_pos : 0 < 1 - c ^ 2 := by linarith [show (36 / 43 : ℝ) ^ 2 < 1 by norm_num]
  have hη2_lt : η ^ 2 < 1 := by nlinarith
  let G : ℝ → ℝ := fun t =>
    Real.log (psiFn (c ^ 2 + (1 - c ^ 2) * t)) - Real.log (psiFn (c ^ 2)) -
      Real.log (psiFn (η ^ 2 * t))
  have hG_deriv : ∀ t ∈ Set.Icc (0 : ℝ) u,
      HasDerivAt G ((1 - c ^ 2) * phiFn (c ^ 2 + (1 - c ^ 2) * t) - η ^ 2 * phiFn (η ^ 2 * t)) t := by
    intro t ht
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 hu1
    have harg1_lt : c ^ 2 + (1 - c ^ 2) * t < 1 := by nlinarith
    have harg2_lt : η ^ 2 * t < 1 := by nlinarith [ht.1]
    have hlin1 : HasDerivAt (fun z : ℝ => c ^ 2 + (1 - c ^ 2) * z) (1 - c ^ 2) t := by
      simpa using ((hasDerivAt_id t).const_mul (1 - c ^ 2)).const_add (c ^ 2)
    have hlin2 : HasDerivAt (fun z : ℝ => η ^ 2 * z) (η ^ 2) t := by
      simpa using (hasDerivAt_id t).const_mul (η ^ 2)
    have hd1 : HasDerivAt (fun z : ℝ => Real.log (psiFn (c ^ 2 + (1 - c ^ 2) * z)))
        ((1 - c ^ 2) * phiFn (c ^ 2 + (1 - c ^ 2) * t)) t := by
      have h1 := ((psiFn_hasDerivAt harg1_lt).log (psiFn_pos harg1_lt).ne').comp t hlin1
      simpa [Function.comp_def, phiFn, mul_comm] using h1
    have hd2 : HasDerivAt (fun z : ℝ => Real.log (psiFn (η ^ 2 * z)))
        (η ^ 2 * phiFn (η ^ 2 * t)) t := by
      have h2 := ((psiFn_hasDerivAt harg2_lt).log (psiFn_pos harg2_lt).ne').comp t hlin2
      simpa [Function.comp_def, phiFn, mul_comm] using h2
    exact (hd1.sub_const _).sub hd2
  have hG_mono : MonotoneOn G (Set.Icc 0 u) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht => (hG_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hG_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt) fun t ht => by
      have ht' : t ∈ Set.Icc (0 : ℝ) u := interior_subset ht
      rw [(hG_deriv t ht').deriv]
      linarith [transverse_deriv_ineq hη_lo hη_hi hc2_lo hc2_hi ht'.1 (lt_of_le_of_lt ht'.2 hu1)]
  have hG0 : G 0 = 0 := by simp [G, psiFn_zero]
  have hle := hG_mono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
  rw [hG0] at hle; dsimp only [G] at hle; linarith

/-- **Theorem 1 (transverse sufficiency)**:
For all `p ∈ [p_ln, 1)` and `r ∈ [0, 1)`, `J_B(X; r) ≤ J_E(X; r)`. -/
theorem bkm_depol_X_le_comp {p r : ℝ} (hp1 : pLn ≤ p) (hp2 : p < 1) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    bkmMetric (depolApply p pauliX) (depolApply p (blochStateZ r)) ≤
      bkmMetric (depolCompApply p pauliX) (depolCompApply p (blochStateZ r)) := by
  have hp0 : 0 < p := lt_of_lt_of_le pLn_mem.1 hp1
  rw [bkm_depol_X hp0 hp2 hr0 hr1, bkm_depolComp_X hp0 hp2 hr0 hr1]
  have hψ_mono : ∀ {x y : ℝ}, x ≤ y → y < 1 → psiFn x ≤ psiFn y := fun {x y} hxy hy1 => by
    have hci : ∀ u < 1, ContinuousOn (fun s : ℝ => (1 - s ^ 2 * u)⁻¹) (Set.Icc 0 1) := fun u hu =>
      ContinuousOn.inv₀ (continuousOn_const.sub ((continuousOn_pow 2).mul continuousOn_const))
        fun s hs => (one_sub_sq_mul_pos' hu hs.1 hs.2).ne'
    exact intervalIntegral.integral_mono_on zero_le_one
      ((hci x (lt_of_le_of_lt hxy hy1)).intervalIntegrable_of_Icc (μ := volume) zero_le_one)
      ((hci y hy1).intervalIntegrable_of_Icc (μ := volume) zero_le_one) fun s hs =>
      inv_anti₀ (one_sub_sq_mul_pos' hy1 hs.1 hs.2) (by nlinarith [sq_nonneg s])
  by_cases h38 : 3 / 8 ≤ p
  · -- Easy regime `p ∈ [3/8, 1)`: `4 η^2 ≤ 8 b` and `ψ(η^2 r^2) ≤ ψ(r^2)`!
    have hη_le : 4 * depolEta p ^ 2 ≤ 8 * depolB p := by
      simp only [depolEta, depolB]; nlinarith
    have hη_abs : depolEta p ^ 2 ≤ 1 := by simp only [depolEta]; nlinarith
    have hr2_lt : r ^ 2 < 1 := by nlinarith
    have hψ1 : psiFn (depolEta p ^ 2 * r ^ 2) ≤ psiFn (r ^ 2) :=
      hψ_mono (by nlinarith [sq_nonneg r]) hr2_lt
    have hψ_nn : 0 ≤ psiFn (r ^ 2) := (psiFn_pos hr2_lt).le
    have hterm1 : 4 * depolEta p ^ 2 * psiFn (depolEta p ^ 2 * r ^ 2) ≤ 8 * depolB p * psiFn (r ^ 2) :=
      calc 4 * depolEta p ^ 2 * psiFn (depolEta p ^ 2 * r ^ 2)
          ≤ 4 * depolEta p ^ 2 * psiFn (r ^ 2) := mul_le_mul_of_nonneg_left hψ1 (by positivity)
        _ ≤ 8 * depolB p * psiFn (r ^ 2) := mul_le_mul_of_nonneg_right hη_le hψ_nn
    have hnonneg2 : 0 ≤ 8 * depolA p * depolB p / logMean (depolLamP p r) (depolLamM p r) := by
      have ha : 0 < depolA p := by simp [depolA]; linarith
      have hb : 0 < depolB p := by simp [depolB]; linarith
      have hL : 0 < logMean (depolLamP p r) (depolLamM p r) :=
        logMean_pos (depolLamP_pos hp0 hp2 hr0 hr1) (depolLamM_pos hp0 hp2 hr0 hr1)
      positivity
    linarith
  · -- Core regime `p ∈ [p_ln, 3/8)` so `η ∈ (1/2, 18/25]`
    push_neg at h38
    set a := depolA p; set b := depolB p; set η := depolEta p
    set lp := depolLamP p r; set lm := depolLamM p r
    have ha : 0 < a := by simp [a, depolA]; linarith
    have hb : 0 < b := by simp [b, depolB]; linarith
    have hη_lo : 1 / 2 ≤ η := by simp [η, depolEta]; linarith
    have hη_hi : η ≤ 18 / 25 := by
      simp only [η, depolEta]; have := pLn_bracket.1; unfold pLnLo at this; linarith
    have hF : unassistedF p ≤ 0 := unassistedF_nonpos_of_ge_pLn hp1 h38.le
    have hF_ineq : 4 * η ^ 2 ≤ 8 * b + 8 * a * b / logMean a b := by
      unfold unassistedF logMeanStar at hF
      have h1 : η ^ 2 - 2 * b - 2 * (a * b / logMean a b) ≤ 0 := hF
      have h2 : 4 * (2 * (a * b / logMean a b)) = 8 * a * b / logMean a b := by ring
      linarith
    have hr2_lt : r ^ 2 < 1 := by nlinarith
    have hη2_lt : η ^ 2 < 1 := by nlinarith
    have hηr2_lt : η ^ 2 * r ^ 2 < 1 := by nlinarith [sq_nonneg r]
    have hψ_r : psiFn (η ^ 2 * r ^ 2) ≤ psiFn (r ^ 2) :=
      hψ_mono (by nlinarith [sq_nonneg r]) hr2_lt
    -- It suffices to show `psiFn (η^2 r^2) ≤ logMean a b / logMean lp lm = psiFn (c^2 + (1-c^2) r^2) / psiFn (c^2)`
    set c : ℝ := (a - b) / (a + b)
    have hc_eq : c = 2 * η / (1 + η) := by
      simp only [c, a, b, η, depolA, depolB, depolEta]
      have h1 : 1 - p + p / 3 ≠ 0 := by linarith
      have h2 : 1 + (1 - 4 * p / 3) ≠ 0 := by linarith
      rw [div_eq_div_iff h1 h2]; ring
    have hc2_lo : 4 / 9 ≤ c ^ 2 := by
      have hc_lo : 2 / 3 ≤ c := by rw [hc_eq, le_div_iff₀ (by linarith)]; linarith
      nlinarith
    have hc2_hi : c ^ 2 ≤ (36 / 43 : ℝ) ^ 2 := by
      have hc_hi : c ≤ 36 / 43 := by rw [hc_eq, div_le_iff₀ (by linarith)]; linarith
      have hc_nn : 0 ≤ c := by rw [hc_eq]; positivity
      nlinarith
    have h1c2_lo : 553 / 1849 ≤ 1 - c ^ 2 := by linarith [show (36 / 43 : ℝ) ^ 2 = 1296 / 1849 by norm_num]
    have h1c2_hi : 1 - c ^ 2 ≤ 5 / 9 := by linarith
    have h1c2_pos : 0 < 1 - c ^ 2 := by linarith
    -- Integrate Eq. (14) from `0` to `r^2`: `log ψ(η^2 r^2) ≤ log ψ(c^2 + (1-c^2) r^2) - log ψ(c^2)`
    have hlog_ineq : Real.log (psiFn (η ^ 2 * r ^ 2)) ≤
        Real.log (psiFn (c ^ 2 + (1 - c ^ 2) * r ^ 2)) - Real.log (psiFn (c ^ 2)) :=
      transverse_log_ineq hη_lo hη_hi hc2_lo hc2_hi (sq_nonneg r) hr2_lt
    -- Exponentiate to get `psiFn (η^2 r^2) ≤ logMean a b / logMean lp lm`
    have hψ_ratio : psiFn (η ^ 2 * r ^ 2) ≤ logMean a b / logMean lp lm := by
      have hc2_arg : ((depolLamP p r - depolLamM p r) / (depolLamP p r + depolLamM p r)) ^ 2 =
          c ^ 2 + (1 - c ^ 2) * r ^ 2 := by
        rw [depolLamP_sub_depolLamM, depolLamP_add_depolLamM, div_pow, depolDelta_sq hp0.le hp2.le]
        dsimp only [c, a, b, η]
        have hab_ne : depolA p + depolB p ≠ 0 := by linarith
        field_simp [hab_ne]
        simp only [depolA, depolB, depolEta]; ring
      have hL_ratio : logMean a b / logMean lp lm =
          psiFn (c ^ 2 + (1 - c ^ 2) * r ^ 2) / psiFn (c ^ 2) := by
        rw [logMean_eq_div_psiFn ha hb,
            logMean_eq_div_psiFn (depolLamP_pos hp0 hp2 hr0 hr1) (depolLamM_pos hp0 hp2 hr0 hr1),
            hc2_arg, depolLamP_add_depolLamM]
        have hc_def : (a - b) / (a + b) = c := rfl
        rw [hc_def]
        have hψ1 : psiFn (c ^ 2) ≠ 0 := (psiFn_pos (by linarith)).ne'
        have hψ2 : psiFn (c ^ 2 + (1 - c ^ 2) * r ^ 2) ≠ 0 := (psiFn_pos (by nlinarith)).ne'
        have hab_ne : a + b ≠ 0 := by linarith
        change (a + b) / (2 * psiFn (c ^ 2)) / ((a + b) / (2 * psiFn (c ^ 2 + (1 - c ^ 2) * r ^ 2))) =
          psiFn (c ^ 2 + (1 - c ^ 2) * r ^ 2) / psiFn (c ^ 2)
        field_simp [hab_ne, hψ1, hψ2]
      rw [hL_ratio]
      have h1 : Real.log (psiFn (η ^ 2 * r ^ 2)) ≤
          Real.log (psiFn (c ^ 2 + (1 - c ^ 2) * r ^ 2) / psiFn (c ^ 2)) := by
        rw [Real.log_div (psiFn_pos (by nlinarith)).ne' (psiFn_pos (by linarith)).ne']
        exact hlog_ineq
      exact (Real.log_le_log_iff (psiFn_pos hηr2_lt)
        (div_pos (psiFn_pos (by nlinarith)) (psiFn_pos (by linarith)))).mp h1
    -- Combine `4 η^2 ≤ 8 b + 8 a b / L(a, b)` with `ψ(η^2 r^2) ≤ ψ(r^2)` and `ψ(η^2 r^2) ≤ L(a,b)/L(λ_+,λ_-)`
    have hLab_pos : 0 < logMean a b := logMean_pos ha hb
    have hLlm_pos : 0 < logMean lp lm :=
      logMean_pos (depolLamP_pos hp0 hp2 hr0 hr1) (depolLamM_pos hp0 hp2 hr0 hr1)
    have hstep1 : 4 * η ^ 2 * psiFn (η ^ 2 * r ^ 2) ≤
        (8 * b + 8 * a * b / logMean a b) * psiFn (η ^ 2 * r ^ 2) :=
      mul_le_mul_of_nonneg_right hF_ineq (psiFn_pos hηr2_lt).le
    have hstep2 : 8 * b * psiFn (η ^ 2 * r ^ 2) ≤ 8 * b * psiFn (r ^ 2) :=
      mul_le_mul_of_nonneg_left hψ_r (by positivity)
    have hstep3 : (8 * a * b / logMean a b) * psiFn (η ^ 2 * r ^ 2) ≤ 8 * a * b / logMean lp lm := by
      calc (8 * a * b / logMean a b) * psiFn (η ^ 2 * r ^ 2)
          ≤ (8 * a * b / logMean a b) * (logMean a b / logMean lp lm) :=
            mul_le_mul_of_nonneg_left hψ_ratio (by positivity)
        _ = 8 * a * b / logMean lp lm := by field_simp [hLab_pos.ne', hLlm_pos.ne']
    linarith

/-! ### Section 6: Full Qubit BKM Dominance & Unassisted Less-Noisy Threshold (Theorem 1) -/

/-- Alternative depolarizing formula `D_p(ρ) = η ρ + ((1 - η)/2) Tr(ρ) I_2`. -/
lemma depolApply_eq_eta_add_trace (p : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    depolApply p ρ = (depolEta p : ℂ) • ρ + (((1 - depolEta p) / 2 : ℝ) : ℂ) • (ρ.trace • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [depolApply, depolA, depolB, depolEta, pauliX, pauliY, pauliZ, Matrix.trace, Matrix.diag,
      Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, neg_mul, mul_neg] <;>
    push_cast <;> ring_nf <;> simp [Complex.I_sq] <;> ring

/-- Unitary covariance of `D_p`: `D_p(U ρ Uᴴ) = U D_p(ρ) Uᴴ` for `U ∈ U(2)`. -/
lemma depolApply_unitary_conj (p : ℝ) {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    depolApply p (U * ρ * Uᴴ) = U * depolApply p ρ * Uᴴ := by
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hU' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have htr : (U * ρ * Uᴴ).trace = ρ.trace := by
    rw [Matrix.trace_mul_cycle, hU', Matrix.one_mul]
  rw [depolApply_eq_eta_add_trace, depolApply_eq_eta_add_trace, htr]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]

/-- Cross-term vanishing of BKM for `x X + z Z` at `σ(r)`:
`J_BKM(D_p(x X + z Z) ‖ D_p(σ(r))) = x^2 J_B(X; r) + z^2 J_B(Z; r)` and
`J_BKM(D_p^c(x X + z Z) ‖ D_p^c(σ(r))) = x^2 J_E(X; r) + z^2 J_E(Z; r)`. -/
lemma bkm_depol_lincomb_XZ {p r x z : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    bkmMetric (depolApply p ((x : ℂ) • pauliX + (z : ℂ) • pauliZ)) (depolApply p (blochStateZ r)) =
      x ^ 2 * bkmMetric (depolApply p pauliX) (depolApply p (blochStateZ r)) +
      z ^ 2 * bkmMetric (depolApply p pauliZ) (depolApply p (blochStateZ r)) := by
  have hlin : depolApply p ((x : ℂ) • pauliX + (z : ℂ) • pauliZ) =
      (depolEta p : ℂ) • ((x : ℂ) • pauliX + (z : ℂ) • pauliZ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [depolApply_eq_eta_add_trace, pauliX, pauliZ, Matrix.trace, Matrix.diag] <;> ring
  rw [hlin, depolApply_pauliX, depolApply_pauliZ, depolApply_blochStateZ,
      bkmMetric_smul_left, bkmMetric_smul_left, bkmMetric_smul_left]
  set u := depolEta p * r
  have hu_abs : |u| < 1 := by
    have hη : |depolEta p| < 1 := by rw [depolEta, abs_lt]; constructor <;> linarith
    calc |depolEta p * r| = |depolEta p| * |r| := abs_mul _ _
      _ ≤ |depolEta p| * 1 := mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg hr0]; exact hr1.le) (abs_nonneg _)
      _ < 1 := by linarith
  have hup : 0 < (1 + u) / 2 := by linarith [(abs_lt.mp hu_abs).1]
  have hum : 0 < (1 - u) / 2 := by linarith [(abs_lt.mp hu_abs).2]
  have hσ : IsStrictlyPos (blochStateZ u) := isStrictlyPos_diag2 hup hum
  have hXH : pauliX.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, Matrix.conjTranspose_apply]
  have hZH : pauliZ.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.conjTranspose_apply]
  have hXZH : ((x : ℂ) • pauliX + (z : ℂ) • pauliZ).IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, pauliZ, Matrix.conjTranspose_apply]
  rw [bkmMetric_eq_resolvent_integral hXZH hσ, bkmMetric_eq_resolvent_integral hXH hσ,
      bkmMetric_eq_resolvent_integral hZH hσ]
  have hres : ∀ t : ℝ, 0 ≤ t → posResolvent (blochStateZ u) t =
      !![((((1 + u) / 2 + t)⁻¹ : ℝ) : ℂ), 0; 0, ((((1 - u) / 2 + t)⁻¹ : ℝ) : ℂ)] := fun t ht => by
    refine posResolvent_eq_of_mul_right hσ ht ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [blochStateZ, Matrix.mul_apply, Fin.sum_univ_two]
    · have h1 : ((1 + (u : ℂ)) / 2 + (t : ℂ)) = (((1 + u) / 2 + t : ℝ) : ℂ) := by push_cast; ring
      rw [h1, ← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_inv_cancel₀ (by linarith), Complex.ofReal_one]
    · have h2 : ((1 - (u : ℂ)) / 2 + (t : ℂ)) = (((1 - u) / 2 + t : ℝ) : ℂ) := by push_cast; ring
      rw [h2, ← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_inv_cancel₀ (by linarith), Complex.ofReal_one]
  have htr : ∀ t ∈ Set.Ioi (0 : ℝ),
      (((x : ℂ) • pauliX + (z : ℂ) • pauliZ) * posResolvent (blochStateZ u) t *
        ((x : ℂ) • pauliX + (z : ℂ) • pauliZ) * posResolvent (blochStateZ u) t).trace.re =
      x ^ 2 * (pauliX * posResolvent (blochStateZ u) t * pauliX * posResolvent (blochStateZ u) t).trace.re +
      z ^ 2 * (pauliZ * posResolvent (blochStateZ u) t * pauliZ * posResolvent (blochStateZ u) t).trace.re := fun t ht => by
    rw [hres t (Set.mem_Ioi.mp ht).le]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply,
      Fin.sum_univ_two, pauliX, pauliZ, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, neg_mul, mul_neg,
      neg_neg, neg_zero]
    set a1 : ℝ := ((1 + u) / 2 + t)⁻¹
    set a2 : ℝ := ((1 - u) / 2 + t)⁻¹
    have h1 : (((x : ℂ) * (a2 : ℂ) * (x : ℂ) + (z : ℂ) * (a1 : ℂ) * (z : ℂ)) * (a1 : ℂ) +
        ((z : ℂ) * (a2 : ℂ) * (z : ℂ) + (x : ℂ) * (a1 : ℂ) * (x : ℂ)) * (a2 : ℂ)) =
        ((x ^ 2 * (2 * (a1 * a2)) + z ^ 2 * (a1 * a1 + a2 * a2) : ℝ) : ℂ) := by push_cast; ring
    have h2 : ((a2 : ℂ) * (a1 : ℂ) + (a1 : ℂ) * (a2 : ℂ)).re = 2 * (a1 * a2) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re]; ring
    have h3 : ((a1 : ℂ) * (a1 : ℂ) + (a2 : ℂ) * (a2 : ℂ)).re = a1 * a1 + a2 * a2 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re]
    rw [h2, h3, ← Complex.ofReal_re (x ^ 2 * (2 * (a1 * a2)) + z ^ 2 * (a1 * a1 + a2 * a2))]
    congr 1; push_cast; ring
  rw [setIntegral_congr_fun measurableSet_Ioi htr]
  have hiX : IntegrableOn (fun t : ℝ =>
      (pauliX * posResolvent (blochStateZ u) t * pauliX * posResolvent (blochStateZ u) t).trace.re) (Set.Ioi 0) := by
    have hcongr : Set.EqOn (fun t : ℝ => 2 * (((1 + u) / 2 + t) * ((1 - u) / 2 + t))⁻¹)
        (fun t : ℝ => (pauliX * posResolvent (blochStateZ u) t * pauliX * posResolvent (blochStateZ u) t).trace.re)
        (Set.Ioi 0) := fun t ht => by
      dsimp only
      rw [hres t (Set.mem_Ioi.mp ht).le]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, pauliX,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_mul,
        add_zero, zero_add, one_mul, mul_one, Complex.add_re, ← Complex.ofReal_mul,
        Complex.ofReal_re, mul_inv]; ring
    exact IntegrableOn.congr_fun ((integrableOn_Ioi_inv_mul hup hum).const_mul 2) hcongr measurableSet_Ioi
  have hiZ : IntegrableOn (fun t : ℝ =>
      (pauliZ * posResolvent (blochStateZ u) t * pauliZ * posResolvent (blochStateZ u) t).trace.re) (Set.Ioi 0) := by
    have hcongr : Set.EqOn
        (fun t : ℝ => (((1 + u) / 2 + t) * ((1 + u) / 2 + t))⁻¹ + (((1 - u) / 2 + t) * ((1 - u) / 2 + t))⁻¹)
        (fun t : ℝ => (pauliZ * posResolvent (blochStateZ u) t * pauliZ * posResolvent (blochStateZ u) t).trace.re)
        (Set.Ioi 0) := fun t ht => by
      dsimp only
      rw [hres t (Set.mem_Ioi.mp ht).le]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, pauliZ,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_mul,
        add_zero, zero_add, one_mul, mul_one, neg_mul, mul_neg, neg_neg, neg_zero, Complex.add_re,
        ← Complex.ofReal_mul, Complex.ofReal_re, mul_inv]
    exact IntegrableOn.congr_fun ((integrableOn_Ioi_inv_mul hup hup).add (integrableOn_Ioi_inv_mul hum hum))
      hcongr measurableSet_Ioi
  rw [MeasureTheory.integral_add (hiX.const_mul _) (hiZ.const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  ring

/-- **Theorem 1 (axial BKM dominance for all `p ∈ [p_ln, 1)`)**:
At every axial state `σ(r)` (`r ∈ [0, 1)`) and every traceless direction in the `XZ`-plane
(which exhausts all traceless qubit directions up to `Z`-rotation), `J_B ≤ J_E`. -/
theorem thm_unassisted_ln_axial {p r x z : ℝ}
    (hp1 : pLn ≤ p) (hp2 : p < 1) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    x ^ 2 * bkmMetric (depolApply p pauliX) (depolApply p (blochStateZ r)) +
    z ^ 2 * bkmMetric (depolApply p pauliZ) (depolApply p (blochStateZ r)) ≤
    x ^ 2 * bkmMetric (depolCompApply p pauliX) (depolCompApply p (blochStateZ r)) +
    z ^ 2 * bkmMetric (depolCompApply p pauliZ) (depolCompApply p (blochStateZ r)) := by
  have hX := bkm_depol_X_le_comp hp1 hp2 hr0 hr1
  have hZ := bkm_depol_Z_le_comp hp1 hp2 hr0 hr1
  nlinarith [sq_nonneg x, sq_nonneg z]

end

end InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
