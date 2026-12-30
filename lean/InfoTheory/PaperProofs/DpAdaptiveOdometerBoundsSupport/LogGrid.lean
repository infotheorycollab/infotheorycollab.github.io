import InfoTheory.PaperProofs.DpAdaptiveOdometerBoundsSupport.GaussianProfile

/-!
# Heavy-Tailed Log-Grid Mixture and Grid Regularity (Theorem 4, Step 2)

Defines the heavy-tailed log-grid mixture `logGridMixture α hα δ_g` of Theorem 4
(`λ_k = e^{u_k}`, `u_k = sgn(k) * |k| / (m + (log(e + |k|))^2)`,
`w_k ∝ 1 / ((e + |k|)(log(e + |k|))^{1+α})`) and proves:
* `logGridRawW_summable`: summability of the heavy-tailed weights for all `α > 0`.
* `logGrid_strict_mono`: `(u_k)_{k ∈ ℤ}` is strictly increasing for `m ≥ 2`.
* `logGrid_spacing_bound`: `u_{k+1} - u_k ≤ 1 / (m + (log(e + min(|k|, |k+1|)))^2) ≤ 1 / m`.
* `logGrid_exists_close`: every `u ∈ ℝ` is bracketed by `[u_j, u_{j+1}]` with `|u_k - u| ≤ 1/(2m)`.
* `logGridMixture_neg_log_w_bound` and `logGridMixture_neg_log_w_sharp`.
* `UbarHS_quad_bound` and `cosh_le_one_add_sq`.
-/

namespace InfoTheory.PaperProofs.DpAdaptiveOdometerBounds

open MeasureTheory Set Filter
open scoped BigOperators Classical

/-! ## Elementary Helpers -/

lemma one_le_log_exp_add {x : ℝ} (hx : 0 ≤ x) : 1 ≤ Real.log (Real.exp 1 + x) :=
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (Real.exp 1 + x) := Real.log_le_log (Real.exp_pos 1) (by linarith)

lemma log_exp_add_pos {x : ℝ} (hx : 0 ≤ x) : 0 < Real.log (Real.exp 1 + x) :=
  lt_of_lt_of_le zero_lt_one (one_le_log_exp_add hx)

lemma log_le_four_rpow_quarter {y : ℝ} (hy : 0 < y) : Real.log y ≤ 4 * y ^ (1 / 4 : ℝ) := by
  have h1 : Real.log (y ^ (1 / 4 : ℝ)) ≤ y ^ (1 / 4 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy _)
  rw [Real.log_rpow hy] at h1
  linarith

lemma cosh_le_one_add_sq {x : ℝ} (hx : |x| ≤ 1) : Real.cosh x ≤ 1 + x ^ 2 := by
  have h1 : Real.cosh x ≤ Real.exp (x ^ 2 / 2) := cosh_le_exp_sq_div_two x
  have h2 : x ^ 2 / 2 ≤ 1 / 2 := by
    have : x ^ 2 ≤ 1 := by
      have := pow_le_pow_left₀ (abs_nonneg x) hx 2
      rwa [sq_abs, one_pow] at this
    linarith
  have h3 : Real.exp (x ^ 2 / 2) ≤ 1 + 2 * (x ^ 2 / 2) := by
    set t := x ^ 2 / 2
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 / 2 := h2
    have hinv : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
    have hexp_le : Real.exp t ≤ 1 / (1 - t) := by
      rw [le_div_iff₀ (by linarith)]
      have := mul_le_mul_of_nonneg_left hinv (Real.exp_nonneg t)
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
    have hrat : 1 / (1 - t) ≤ 1 + 2 * t := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  linarith

/-! ## Heavy-Tailed Log-Grid Mixture Construction -/

/-- The positive half of the log-grid map `f(x) = x / (m + (log(e + x))^2)`. -/
noncomputable def logGridF (m : ℕ) (x : ℝ) : ℝ :=
  x / ((m : ℝ) + (Real.log (Real.exp 1 + x)) ^ 2)

/-- Signed log-grid points `u_k = sgn(k) * |k| / (m + (log(e + |k|))^2)`. -/
noncomputable def logGridU (m : ℕ) (k : ℤ) : ℝ :=
  if 0 ≤ k then logGridF m (k : ℝ) else -logGridF m ((-k : ℤ) : ℝ)

/-- Grid tilt parameters `λ_k = e^{u_k} > 0`. -/
noncomputable def logGridLam (m : ℕ) (k : ℤ) : ℝ :=
  Real.exp (logGridU m k)

/-- Unnormalized heavy-tailed weights `(e + |k|)^{-1} (log(e + |k|))^{-(1 + α)}`. -/
noncomputable def logGridRawW (α : ℝ) (k : ℤ) : ℝ :=
  1 / ((Real.exp 1 + (k.natAbs : ℝ)) * (Real.log (Real.exp 1 + (k.natAbs : ℝ))) ^ (1 + α))

/-- Grid resolution parameter `m = max(2, ⌈√(log(e + 1/δ_g))⌉)`. -/
noncomputable def logGridM (δ_g : ℝ) : ℕ :=
  max 2 ⌈Real.sqrt (Real.log (Real.exp 1 + 1 / δ_g))⌉₊

lemma logGridRawW_pos {α : ℝ} (k : ℤ) : 0 < logGridRawW α k := by
  unfold logGridRawW
  have hlog := log_exp_add_pos (Nat.cast_nonneg (α := ℝ) k.natAbs)
  have hpow : 0 < (Real.log (Real.exp 1 + (k.natAbs : ℝ))) ^ (1 + α) :=
    Real.rpow_pos_of_pos hlog _
  positivity

lemma logGridRawW_nat_summable {α : ℝ} (hα : 0 < α) :
    Summable (fun n : ℕ => logGridRawW α (n : ℤ)) := by
  let g : ℝ → ℝ := fun x => 1 / ((Real.exp 1 + x) * (Real.log (Real.exp 1 + x)) ^ (1 + α))
  let G : ℝ → ℝ := fun x => -(1 / α) * (Real.log (Real.exp 1 + x)) ^ (-α)
  have hg_anti : AntitoneOn g (Ici 0) := by
    intro x hx y hy hxy
    simp only [Set.mem_Ici] at hx hy
    have hex : 0 < Real.exp 1 + x := by positivity
    have hey : 0 < Real.exp 1 + y := by positivity
    have hlx := log_exp_add_pos hx
    have hlxy : Real.log (Real.exp 1 + x) ≤ Real.log (Real.exp 1 + y) :=
      Real.log_le_log hex (by linarith)
    have hpow : (Real.log (Real.exp 1 + x)) ^ (1 + α) ≤ (Real.log (Real.exp 1 + y)) ^ (1 + α) :=
      Real.rpow_le_rpow (le_of_lt hlx) hlxy (by linarith)
    unfold g
    exact div_le_div_of_nonneg_left zero_le_one
      (mul_pos hex (Real.rpow_pos_of_pos hlx _))
      (mul_le_mul (by linarith) hpow (le_of_lt (Real.rpow_pos_of_pos hlx _)) (le_of_lt hey))
  have hG_deriv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt G (g x) x := by
    intro x hx
    simp only [Set.mem_Ici] at hx
    have hex : 0 < Real.exp 1 + x := by positivity
    have hlx := log_exp_add_pos hx
    have h1 : HasDerivAt (fun t => Real.exp 1 + t) 1 x := by
      simpa using (hasDerivAt_id x).const_add (Real.exp 1)
    have h2 : HasDerivAt (fun t => Real.log (Real.exp 1 + t)) (1 / (Real.exp 1 + x)) x := by
      simpa using h1.log (ne_of_gt hex)
    have h3 : HasDerivAt (fun t => (Real.log (Real.exp 1 + t)) ^ (-α))
        ((-α) * (Real.log (Real.exp 1 + x)) ^ (-α - 1) * (1 / (Real.exp 1 + x))) x := by
      convert h2.rpow_const (p := -α) (Or.inl (ne_of_gt hlx)) using 1; ring
    have h4 := h3.const_mul (-(1 / α))
    convert h4 using 1
    unfold g
    have hpow : (Real.log (Real.exp 1 + x)) ^ (-α - 1) =
        ((Real.log (Real.exp 1 + x)) ^ (1 + α))⁻¹ := by
      rw [← Real.rpow_neg (le_of_lt hlx)]; congr 1; ring
    rw [hpow]
    field_simp [ne_of_gt hα, ne_of_gt hex, ne_of_gt (Real.rpow_pos_of_pos hlx (1 + α))]
  apply summable_of_sum_range_le (c := logGridRawW α 0 + 1 / α)
  · intro n; exact le_of_lt (logGridRawW_pos _)
  · intro N
    cases N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      linarith [logGridRawW_pos (α := α) 0, div_pos one_pos hα]
    | succ N =>
      rw [Finset.sum_range_succ']
      suffices htail : ∑ k ∈ Finset.range N, logGridRawW α ((k + 1 : ℕ) : ℤ) ≤ 1 / α by linarith
      have hstep : ∀ k : ℕ, logGridRawW α ((k + 1 : ℕ) : ℤ) ≤
          ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), g x := by
        intro k
        have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
        have hconst : ∫ _x in (k : ℝ)..((k + 1 : ℕ) : ℝ), g ((k + 1 : ℕ) : ℝ) =
            g ((k + 1 : ℕ) : ℝ) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          push_cast; ring
        have heq : logGridRawW α ((k + 1 : ℕ) : ℤ) = g ((k + 1 : ℕ) : ℝ) := by
          simp only [logGridRawW, g, Int.natAbs_natCast]
        rw [heq, ← hconst]
        apply intervalIntegral.integral_mono_on hle intervalIntegrable_const
        · exact (hg_anti.mono (fun x hx => by
            rw [Set.uIcc_of_le hle] at hx
            exact le_trans (Nat.cast_nonneg k) hx.1)).intervalIntegrable
        · intro x hx
          exact hg_anti (le_trans (Nat.cast_nonneg k) hx.1)
            (Set.mem_Ici.mpr (Nat.cast_nonneg (α := ℝ) (k + 1))) hx.2
      have hsum_int : ∑ k ∈ Finset.range N, ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), g x =
          ∫ x in (0 : ℝ)..(N : ℝ), g x := by
        induction N with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, ih]
          have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
          have hint1 : IntervalIntegrable g volume 0 n :=
            (hg_anti.mono (fun x hx => by
              rw [Set.uIcc_of_le (Nat.cast_nonneg n)] at hx; exact hx.1)).intervalIntegrable
          have hint2 : IntervalIntegrable g volume n (n + 1 : ℕ) :=
            (hg_anti.mono (fun x hx => by
              rw [Set.uIcc_of_le hle] at hx
              exact le_trans (Nat.cast_nonneg n) hx.1)).intervalIntegrable
          exact intervalIntegral.integral_add_adjacent_intervals hint1 hint2
      have hftc : ∫ x in (0 : ℝ)..(N : ℝ), g x = G N - G 0 := by
        apply intervalIntegral.integral_eq_sub_of_hasDerivAt
        · intro x hx
          rw [Set.uIcc_of_le (Nat.cast_nonneg N)] at hx
          exact hG_deriv x hx.1
        · exact (hg_anti.mono (fun x hx => by
            rw [Set.uIcc_of_le (Nat.cast_nonneg N)] at hx; exact hx.1)).intervalIntegrable
      have hG0 : G 0 = -(1 / α) := by simp [G]
      have hGN : G N ≤ 0 := by
        unfold G
        have h1 : 0 ≤ (Real.log (Real.exp 1 + (N : ℝ))) ^ (-α) :=
          Real.rpow_nonneg (le_of_lt (log_exp_add_pos (Nat.cast_nonneg N))) _
        have h2 : 0 ≤ 1 / α := div_nonneg zero_le_one (le_of_lt hα)
        nlinarith
      calc ∑ k ∈ Finset.range N, logGridRawW α ((k + 1 : ℕ) : ℤ)
          ≤ ∑ k ∈ Finset.range N, ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), g x :=
            Finset.sum_le_sum (fun k _ => hstep k)
        _ = ∫ x in (0 : ℝ)..(N : ℝ), g x := hsum_int
        _ = G N - G 0 := hftc
        _ ≤ 1 / α := by linarith

lemma logGridRawW_summable {α : ℝ} (hα : 0 < α) : Summable (logGridRawW α) := by
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨logGridRawW_nat_summable hα, ?_⟩
  have heq : (fun n : ℕ => logGridRawW α (-(n : ℤ))) = fun n : ℕ => logGridRawW α (n : ℤ) := by
    ext n; simp [logGridRawW]
  rw [heq]
  exact logGridRawW_nat_summable hα

lemma logGridZ_pos {α : ℝ} (hα : 0 < α) : 0 < ∑' k : ℤ, logGridRawW α k := by
  calc (0 : ℝ) < logGridRawW α 0 := logGridRawW_pos 0
    _ ≤ ∑' k : ℤ, logGridRawW α k :=
        (logGridRawW_summable hα).le_tsum 0 (fun j _ => le_of_lt (logGridRawW_pos j))

/-- The heavy-tailed log-grid discrete mixture of Theorem 4 (`thm:asymptotic`). -/
noncomputable def logGridMixture (α : ℝ) (hα : 0 < α) (δ_g : ℝ) : DiscreteMixture where
  lam := logGridLam (logGridM δ_g)
  w k := logGridRawW α k / ∑' j : ℤ, logGridRawW α j
  lam_pos k := Real.exp_pos _
  w_nonneg k := div_nonneg (le_of_lt (logGridRawW_pos k)) (le_of_lt (logGridZ_pos hα))
  w_summable := (logGridRawW_summable hα).div_const _
  w_sum_le_one := by
    rw [tsum_div_const, div_self (ne_of_gt (logGridZ_pos hα))]
  w_pos_exists := ⟨0, div_pos (logGridRawW_pos 0) (logGridZ_pos hα)⟩

lemma logGridMixture_w_pos {α : ℝ} (hα : 0 < α) (δ_g : ℝ) (k : ℤ) :
    0 < (logGridMixture α hα δ_g).w k :=
  div_pos (logGridRawW_pos k) (logGridZ_pos hα)

/-! ## Step 2: Grid Regularity -/

lemma logGridF_hasDerivAt {m : ℕ} (hm : 2 ≤ m) {x : ℝ} (hx : 0 ≤ x) :
    let t := Real.log (Real.exp 1 + x)
    HasDerivAt (logGridF m)
      (((m : ℝ) + t ^ 2 - 2 * x * t / (Real.exp 1 + x)) / ((m : ℝ) + t ^ 2) ^ 2) x := by
  intro t
  have hex : 0 < Real.exp 1 + x := by positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hden : 0 < (m : ℝ) + t ^ 2 := by positivity
  have hlog : HasDerivAt (fun y => Real.log (Real.exp 1 + y)) (1 / (Real.exp 1 + x)) x := by
    simpa using ((hasDerivAt_id x).const_add (Real.exp 1)).log (ne_of_gt hex)
  have hsq : HasDerivAt (fun y => (Real.log (Real.exp 1 + y)) ^ 2)
      (2 * t * (1 / (Real.exp 1 + x))) x := by
    have hmul := hlog.mul hlog
    have hfn : (fun y => (Real.log (Real.exp 1 + y)) ^ 2) =
        fun y => Real.log (Real.exp 1 + y) * Real.log (Real.exp 1 + y) := by
      ext y; ring
    rw [hfn]
    convert hmul using 1; ring
  have hbot : HasDerivAt (fun y => (m : ℝ) + (Real.log (Real.exp 1 + y)) ^ 2)
      (2 * t * (1 / (Real.exp 1 + x))) x := by
    simpa using hsq.const_add (m : ℝ)
  have hdiv := (hasDerivAt_id x).div hbot (ne_of_gt hden)
  convert hdiv using 1
  · ext y; rfl
  · simp only [t, id_eq]
    field_simp [ne_of_gt hex, ne_of_gt hden]

lemma logGridF_deriv_bounds {m : ℕ} (hm : 2 ≤ m) {x : ℝ} (hx : 0 ≤ x) :
    let t := Real.log (Real.exp 1 + x)
    0 < ((m : ℝ) + t ^ 2 - 2 * x * t / (Real.exp 1 + x)) / ((m : ℝ) + t ^ 2) ^ 2 ∧
    ((m : ℝ) + t ^ 2 - 2 * x * t / (Real.exp 1 + x)) / ((m : ℝ) + t ^ 2) ^ 2 ≤
      1 / ((m : ℝ) + t ^ 2) := by
  intro t
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hex : 0 < Real.exp 1 + x := by positivity
  have ht1 : 1 ≤ t := one_le_log_exp_add hx
  have hden : 0 < (m : ℝ) + t ^ 2 := by positivity
  have hfrac_lt : 2 * x * t / (Real.exp 1 + x) ≤ 2 * t := by
    rw [div_le_iff₀ hex]
    have : 0 < Real.exp 1 := Real.exp_pos 1
    nlinarith
  have hnum_pos : 0 < (m : ℝ) + t ^ 2 - 2 * x * t / (Real.exp 1 + x) := by
    have hsq : 0 ≤ (t - 1) ^ 2 := sq_nonneg _
    nlinarith
  refine ⟨div_pos hnum_pos (sq_pos_of_pos hden), ?_⟩
  have hnum_le : (m : ℝ) + t ^ 2 - 2 * x * t / (Real.exp 1 + x) ≤ (m : ℝ) + t ^ 2 := by
    have : 0 ≤ 2 * x * t / (Real.exp 1 + x) := by positivity
    linarith
  calc ((m : ℝ) + t ^ 2 - 2 * x * t / (Real.exp 1 + x)) / ((m : ℝ) + t ^ 2) ^ 2
      ≤ ((m : ℝ) + t ^ 2) / ((m : ℝ) + t ^ 2) ^ 2 :=
        div_le_div_of_nonneg_right hnum_le (sq_nonneg _)
    _ = 1 / ((m : ℝ) + t ^ 2) := by field_simp [ne_of_gt hden]

lemma logGridF_strictMono {m : ℕ} (hm : 2 ≤ m) : StrictMonoOn (logGridF m) (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 0)
  · intro x hx
    exact (logGridF_hasDerivAt hm hx).continuousAt.continuousWithinAt
  · intro x hx
    have hx' : 0 ≤ x := interior_subset hx
    rw [(logGridF_hasDerivAt hm hx').deriv]
    exact (logGridF_deriv_bounds hm hx').1

lemma logGridF_zero (m : ℕ) : logGridF m 0 = 0 := by simp [logGridF]

lemma logGridU_neg (m : ℕ) (k : ℤ) : logGridU m (-k) = -logGridU m k := by
  unfold logGridU
  by_cases hk : 0 ≤ k
  · rcases eq_or_lt_of_le hk with rfl | hpos
    · simp [logGridF_zero]
    · have hnot : ¬ (0 ≤ -k) := by omega
      simp only [hk, hnot, ↓reduceIte, neg_neg]
  · have hpos : 0 ≤ -k := by omega
    simp only [hk, hpos, ↓reduceIte, neg_neg]

/-- **Step 2 (`StrictMono`):** `(u_k)_{k ∈ ℤ}` is strictly increasing for `m ≥ 2`. -/
theorem logGrid_strict_mono {m : ℕ} (hm : 2 ≤ m) : StrictMono (logGridU m) := by
  intro a b hab
  by_cases ha : 0 ≤ a
  · have hb : 0 ≤ b := by omega
    simp only [logGridU, ha, hb, ↓reduceIte]
    exact logGridF_strictMono hm (by exact_mod_cast ha : (0 : ℝ) ≤ (a : ℝ))
      (by exact_mod_cast hb : (0 : ℝ) ≤ (b : ℝ)) (Int.cast_lt.mpr hab)
  · by_cases hb : 0 ≤ b
    · simp only [logGridU, ha, hb, ↓reduceIte]
      have h1 : 0 < logGridF m ((-a : ℤ) : ℝ) := by
        rw [← logGridF_zero m]
        exact logGridF_strictMono hm (le_refl (0 : ℝ))
          (by exact_mod_cast (by omega : (0 : ℤ) ≤ -a) : (0 : ℝ) ≤ ((-a : ℤ) : ℝ))
          (Int.cast_pos.mpr (by omega))
      have h2 : 0 ≤ logGridF m (b : ℝ) := by
        rcases eq_or_lt_of_le hb with rfl | hbpos
        · simp [logGridF_zero]
        · rw [← logGridF_zero m]
          exact le_of_lt (logGridF_strictMono hm (le_refl (0 : ℝ))
            (by exact_mod_cast hb : (0 : ℝ) ≤ (b : ℝ)) (Int.cast_pos.mpr hbpos))
      linarith
    · simp only [logGridU, ha, hb, ↓reduceIte]
      have hlt : logGridF m ((-b : ℤ) : ℝ) < logGridF m ((-a : ℤ) : ℝ) :=
        logGridF_strictMono hm
          (by exact_mod_cast (by omega : (0 : ℤ) ≤ -b) : (0 : ℝ) ≤ ((-b : ℤ) : ℝ))
          (by exact_mod_cast (by omega : (0 : ℤ) ≤ -a) : (0 : ℝ) ≤ ((-a : ℤ) : ℝ))
          (Int.cast_lt.mpr (by omega))
      linarith

/-- **Step 2 (Spacing bound):** For all `k ∈ ℤ` and `m ≥ 2`,
`u_{k+1} - u_k ≤ 1 / (m + (log(e + min(|k|, |k+1|)))^2) ≤ 1 / m`. -/
theorem logGrid_spacing_bound {m : ℕ} (hm : 2 ≤ m) (k : ℤ) :
    logGridU m (k + 1) - logGridU m k ≤
      1 / ((m : ℝ) + (Real.log (Real.exp 1 + (min k.natAbs (k + 1).natAbs : ℝ))) ^ 2) := by
  have hstep_pos : ∀ x : ℝ, 0 ≤ x →
      logGridF m (x + 1) - logGridF m x ≤ 1 / ((m : ℝ) + (Real.log (Real.exp 1 + x)) ^ 2) := by
    intro x hx
    have hcont : ContinuousOn (logGridF m) (Icc x (x + 1)) := fun y hy =>
      (logGridF_hasDerivAt hm (le_trans hx hy.1)).continuousAt.continuousWithinAt
    have hdiff : ∀ y ∈ Ioo x (x + 1), HasDerivAt (logGridF m)
        (((m : ℝ) + (Real.log (Real.exp 1 + y)) ^ 2 -
          2 * y * Real.log (Real.exp 1 + y) / (Real.exp 1 + y)) /
          ((m : ℝ) + (Real.log (Real.exp 1 + y)) ^ 2) ^ 2) y :=
      fun y hy => logGridF_hasDerivAt hm (le_trans hx (le_of_lt hy.1))
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (logGridF m) _ (by linarith) hcont hdiff
    have hsub : (x + 1) - x = 1 := by ring
    rw [hsub, div_one] at hslope
    rw [← hslope]
    have hbd := (logGridF_deriv_bounds hm (le_trans hx (le_of_lt hc.1))).2
    have hlog_mono : Real.log (Real.exp 1 + x) ≤ Real.log (Real.exp 1 + c) :=
      Real.log_le_log (by positivity) (by linarith [hc.1])
    have hlog_nn : 0 ≤ Real.log (Real.exp 1 + x) := le_of_lt (log_exp_add_pos hx)
    have hsq_mono : (Real.log (Real.exp 1 + x)) ^ 2 ≤ (Real.log (Real.exp 1 + c)) ^ 2 :=
      pow_le_pow_left₀ hlog_nn hlog_mono 2
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    exact le_trans hbd (div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith))
  by_cases hk : 0 ≤ k
  · have hk1 : 0 ≤ k + 1 := by omega
    have hmin : min (k.natAbs : ℝ) ((k + 1).natAbs : ℝ) = (k.natAbs : ℝ) :=
      min_eq_left (by exact_mod_cast (by omega : k.natAbs ≤ (k + 1).natAbs))
    have hcast : (k.natAbs : ℝ) = (k : ℝ) := by
      have : (k.natAbs : ℤ) = k := Int.natAbs_of_nonneg hk
      rw [← this]; simp
    rw [hmin]
    simp only [logGridU, hk, hk1, ↓reduceIte, hcast]
    push_cast
    exact hstep_pos (k : ℝ) (by exact_mod_cast hk)
  · have hneg1 : 0 ≤ -(k + 1) := by omega
    have hmin : min (k.natAbs : ℝ) ((k + 1).natAbs : ℝ) = ((k + 1).natAbs : ℝ) :=
      min_eq_right (by exact_mod_cast (by omega : (k + 1).natAbs ≤ k.natAbs))
    have hcast : ((k + 1).natAbs : ℝ) = ((-(k + 1) : ℤ) : ℝ) := by
      have : ((k + 1).natAbs : ℤ) = -(k + 1) := by
        rw [← Int.natAbs_neg]; exact Int.natAbs_of_nonneg hneg1
      rw [← this]; simp
    rw [hmin, show logGridU m (k + 1) - logGridU m k = logGridU m (-k) - logGridU m (-(k + 1)) by
      rw [logGridU_neg, logGridU_neg]; ring]
    have hneg : 0 ≤ -k := by omega
    simp only [logGridU, hneg, hneg1, ↓reduceIte, hcast]
    have heq : ((-k : ℤ) : ℝ) = ((-(k + 1) : ℤ) : ℝ) + 1 := by push_cast; ring
    rw [heq]
    exact hstep_pos _ (by exact_mod_cast hneg1)

/-- Growth bound: `x ≤ 2 * f(x) * m + 1024 * (f(x)^2 + 1)` for all `x ≥ 0`, `m ≥ 2`. -/
lemma logGridF_inv_poly_bound {m : ℕ} (hm : 2 ≤ m) {x : ℝ} (hx : 0 ≤ x) :
    x ≤ 2 * logGridF m x * (m : ℝ) + 1024 * ((logGridF m x) ^ 2 + 1) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hden : 0 < (m : ℝ) + (Real.log (Real.exp 1 + x)) ^ 2 := by positivity
  have hx_eq : x = logGridF m x * ((m : ℝ) + (Real.log (Real.exp 1 + x)) ^ 2) := by
    unfold logGridF; field_simp [ne_of_gt hden]
  have hlog_nn : 0 ≤ Real.log (Real.exp 1 + x) := le_of_lt (log_exp_add_pos hx)
  have hlog_le : (Real.log (Real.exp 1 + x)) ^ 2 ≤ 16 * Real.sqrt (Real.exp 1 + x) := by
    have h1 := log_le_four_rpow_quarter (by positivity : 0 < Real.exp 1 + x)
    have h2 : (Real.log (Real.exp 1 + x)) ^ 2 ≤ (4 * (Real.exp 1 + x) ^ (1 / 4 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hlog_nn h1 2
    have h3 : ((Real.exp 1 + x) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt (Real.exp 1 + x) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1; norm_num
    rw [mul_pow, h3] at h2; linarith
  have hf_nn : 0 ≤ logGridF m x := div_nonneg hx (le_of_lt hden)
  have h1 : x ≤ logGridF m x * (m : ℝ) + 16 * logGridF m x * Real.sqrt (Real.exp 1 + x) := by
    have hmul := mul_le_mul_of_nonneg_left hlog_le hf_nn
    linarith
  have hamgm : 16 * logGridF m x * Real.sqrt (Real.exp 1 + x) ≤
      256 * (logGridF m x) ^ 2 + (Real.exp 1 + x) / 4 := by
    have hsq : 0 ≤ (16 * logGridF m x - Real.sqrt (Real.exp 1 + x) / 2) ^ 2 := sq_nonneg _
    have hsqrt_sq : (Real.sqrt (Real.exp 1 + x)) ^ 2 = Real.exp 1 + x :=
      Real.sq_sqrt (by positivity)
    nlinarith
  have he_lt : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hfm_nn : 0 ≤ logGridF m x * (m : ℝ) := mul_nonneg hf_nn (le_of_lt hm_pos)
  nlinarith

/-- **Step 2 (Grid approximation):** For every `m ≥ 2` and `u : ℝ`, there exists `k : ℤ` with
`|u_k - u| ≤ 1 / (2 * m)` and `k` is an endpoint of the unique grid interval bracketing `u`. -/
theorem logGrid_exists_close {m : ℕ} (hm : 2 ≤ m) (u : ℝ) :
    ∃ k : ℤ, |logGridU m k - u| ≤ 1 / (2 * (m : ℝ)) ∧
      logGridU m k ≤ u + 1 / (2 * (m : ℝ)) ∧
      ∃ j : ℤ, logGridU m j ≤ u ∧ u < logGridU m (j + 1) ∧ (k = j ∨ k = j + 1) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hunb_above : ∃ N : ℕ, u < logGridU m (N : ℤ) := by
    let B := 2 * (|u| + 1) * (m : ℝ) + 1024 * ((|u| + 1) ^ 2 + 1) + 1
    obtain ⟨N, hN⟩ := exists_nat_gt B
    refine ⟨N, ?_⟩
    have h0 : (0 : ℤ) ≤ (N : ℤ) := Int.natCast_nonneg N
    simp only [logGridU, h0, ↓reduceIte, Int.cast_natCast]
    by_contra hle; push Not at hle
    have hf_le : logGridF m (N : ℝ) ≤ |u| + 1 := by linarith [le_abs_self u]
    have hf_nn : 0 ≤ logGridF m (N : ℝ) := by
      unfold logGridF; exact div_nonneg (Nat.cast_nonneg N) (by positivity)
    have hpoly := logGridF_inv_poly_bound hm (Nat.cast_nonneg N)
    have hsq : (logGridF m (N : ℝ)) ^ 2 ≤ (|u| + 1) ^ 2 := pow_le_pow_left₀ hf_nn hf_le 2
    nlinarith
  have hunb_below : ∃ M : ℕ, logGridU m (-(M : ℤ)) ≤ u := by
    let B := 2 * (|u| + 1) * (m : ℝ) + 1024 * ((|u| + 1) ^ 2 + 1) + 1
    obtain ⟨M, hM⟩ := exists_nat_gt B
    refine ⟨M, ?_⟩
    rw [logGridU_neg]
    have h0 : (0 : ℤ) ≤ (M : ℤ) := Int.natCast_nonneg M
    simp only [logGridU, h0, ↓reduceIte, Int.cast_natCast]
    by_contra hgt; push Not at hgt
    have hf_le : logGridF m (M : ℝ) ≤ |u| + 1 := by linarith [neg_le_abs u]
    have hf_nn : 0 ≤ logGridF m (M : ℝ) := by
      unfold logGridF; exact div_nonneg (Nat.cast_nonneg M) (by positivity)
    have hpoly := logGridF_inv_poly_bound hm (Nat.cast_nonneg M)
    have hsq : (logGridF m (M : ℝ)) ^ 2 ≤ (|u| + 1) ^ 2 := pow_le_pow_left₀ hf_nn hf_le 2
    nlinarith
  obtain ⟨N, hN⟩ := hunb_above
  obtain ⟨M, hM⟩ := hunb_below
  have hbracket : ∃ j : ℤ, logGridU m j ≤ u ∧ u < logGridU m (j + 1) := by
    suffices h : ∀ d : ℕ, ∀ a : ℤ, logGridU m a ≤ u → u < logGridU m (a + d) →
        ∃ j : ℤ, logGridU m j ≤ u ∧ u < logGridU m (j + 1) by
      refine h (N + M) (-(M : ℤ)) hM ?_
      have : (-(M : ℤ)) + ((N + M : ℕ) : ℤ) = (N : ℤ) := by push_cast; ring
      rw [this]; exact hN
    intro d
    induction d with
    | zero => intro a ha hlt; simp at hlt; linarith
    | succ d ih =>
      intro a ha hlt
      by_cases h1 : u < logGridU m (a + 1)
      · exact ⟨a, ha, h1⟩
      · push Not at h1
        refine ih (a + 1) h1 ?_
        have : a + 1 + (d : ℤ) = a + ((d + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [this]; exact hlt
  obtain ⟨j, hj1, hj2⟩ := hbracket
  have hsp : logGridU m (j + 1) - logGridU m j ≤ 1 / (m : ℝ) := by
    calc logGridU m (j + 1) - logGridU m j
        ≤ 1 / ((m : ℝ) + (Real.log (Real.exp 1 + (min j.natAbs (j + 1).natAbs : ℝ))) ^ 2) :=
          logGrid_spacing_bound hm j
      _ ≤ 1 / (m : ℝ) := div_le_div_of_nonneg_left zero_le_one hm_pos
          (le_add_of_nonneg_right (sq_nonneg _))
  by_cases hmid : u - logGridU m j ≤ 1 / (2 * (m : ℝ))
  · refine ⟨j, ?_, by linarith, ⟨j, hj1, hj2, Or.inl rfl⟩⟩
    rw [abs_le]; constructor <;> linarith
  · refine ⟨j + 1, ?_, ?_, ⟨j, hj1, hj2, Or.inr rfl⟩⟩
    · rw [abs_le]
      have : 1 / (m : ℝ) - 1 / (2 * (m : ℝ)) = 1 / (2 * (m : ℝ)) := by
        field_simp [ne_of_gt hm_pos]; ring
      constructor <;> linarith
    · have : 1 / (m : ℝ) - 1 / (2 * (m : ℝ)) = 1 / (2 * (m : ℝ)) := by
        field_simp [ne_of_gt hm_pos]; ring
      linarith

lemma logGridF_natAbs_eq_abs_U {m : ℕ} (k : ℤ) :
    logGridF m (k.natAbs : ℝ) = |logGridU m k| := by
  unfold logGridU
  by_cases hk : 0 ≤ k
  · simp only [hk, ↓reduceIte]
    have hcast : (k.natAbs : ℝ) = (k : ℝ) := by
      have : (k.natAbs : ℤ) = k := Int.natAbs_of_nonneg hk; rw [← this]; simp
    rw [hcast, abs_of_nonneg (div_nonneg (by exact_mod_cast hk) (by positivity))]
  · simp only [hk, ↓reduceIte]
    have hk' : 0 ≤ -k := by omega
    have hcast : (k.natAbs : ℝ) = ((-k : ℤ) : ℝ) := by
      have : (k.natAbs : ℤ) = -k := by rw [← Int.natAbs_neg]; exact Int.natAbs_of_nonneg hk'
      rw [← this]; simp
    rw [hcast, abs_neg, abs_of_nonneg (div_nonneg (by exact_mod_cast hk') (by positivity))]

/-- Bound on `log(1 / w_k)` for `logGridMixture α hα δ_g` in terms of `|u_k|` and `m`. -/
lemma logGridMixture_neg_log_w_bound {α : ℝ} (hα : 0 < α) (δ_g : ℝ) (k : ℤ) :
    let m := logGridM δ_g
    let Z := ∑' j : ℤ, logGridRawW α j
    let u := |logGridU m k|
    Real.log (1 / (logGridMixture α hα δ_g).w k) ≤
      Real.log Z + Real.log (Real.exp 1 + 2 * u * (m : ℝ) + 1024 * (u ^ 2 + 1)) +
      (1 + α) * Real.log (Real.log (Real.exp 1 + 2 * u * (m : ℝ) + 1024 * (u ^ 2 + 1))) := by
  intro m Z u
  have hm : 2 ≤ m := le_max_left _ _
  have hZ : 0 < Z := logGridZ_pos hα
  have hlog1 : 1 ≤ Real.log (Real.exp 1 + (k.natAbs : ℝ)) :=
    one_le_log_exp_add (Nat.cast_nonneg k.natAbs)
  have hlog_pos : 0 < Real.log (Real.exp 1 + (k.natAbs : ℝ)) := lt_of_lt_of_le zero_lt_one hlog1
  have hk_poly : (k.natAbs : ℝ) ≤ 2 * u * (m : ℝ) + 1024 * (u ^ 2 + 1) := by
    have := logGridF_inv_poly_bound hm (Nat.cast_nonneg k.natAbs)
    rwa [logGridF_natAbs_eq_abs_U] at this
  have h1 : 1 / (logGridMixture α hα δ_g).w k =
      Z * ((Real.exp 1 + (k.natAbs : ℝ)) * (Real.log (Real.exp 1 + (k.natAbs : ℝ))) ^ (1 + α)) := by
    simp only [logGridMixture, logGridRawW, Z]; field_simp [ne_of_gt hZ]
  have hpow_pos : 0 < (Real.log (Real.exp 1 + (k.natAbs : ℝ))) ^ (1 + α) :=
    Real.rpow_pos_of_pos hlog_pos _
  rw [h1, Real.log_mul (ne_of_gt hZ) (ne_of_gt (mul_pos (by positivity) hpow_pos)),
    Real.log_mul (by positivity) (ne_of_gt hpow_pos), Real.log_rpow hlog_pos]
  have hlog_le : Real.log (Real.exp 1 + (k.natAbs : ℝ)) ≤
      Real.log (Real.exp 1 + 2 * u * (m : ℝ) + 1024 * (u ^ 2 + 1)) :=
    Real.log_le_log (by positivity) (by linarith)
  have hloglog_le : Real.log (Real.log (Real.exp 1 + (k.natAbs : ℝ))) ≤
      Real.log (Real.log (Real.exp 1 + 2 * u * (m : ℝ) + 1024 * (u ^ 2 + 1))) :=
    Real.log_le_log hlog_pos hlog_le
  have hα_pos : 0 < 1 + α := by linarith
  nlinarith

/-- Sharp `log(1 / w_k)` bound using `|k| = |u_k| * (m + (log(e + |k|))^2)` (for Theorem 4(b)). -/
lemma logGridMixture_neg_log_w_sharp {α : ℝ} (hα : 0 < α) (δ_g : ℝ) (k : ℤ) :
    let m := logGridM δ_g
    let Z := ∑' j : ℤ, logGridRawW α j
    let u := |logGridU m k|
    let Lpoly := Real.log (Real.exp 1 + 2 * u * (m : ℝ) + 1024 * (u ^ 2 + 1))
    Real.log (1 / (logGridMixture α hα δ_g).w k) ≤
      Real.log Z + Real.log (Real.exp 1 + u * ((m : ℝ) + Lpoly ^ 2)) +
      (1 + α) * Real.log Lpoly := by
  intro m Z u Lpoly
  have hm : 2 ≤ m := le_max_left _ _
  have hZ : 0 < Z := logGridZ_pos hα
  have hlog1 : 1 ≤ Real.log (Real.exp 1 + (k.natAbs : ℝ)) :=
    one_le_log_exp_add (Nat.cast_nonneg k.natAbs)
  have hlog_pos : 0 < Real.log (Real.exp 1 + (k.natAbs : ℝ)) := lt_of_lt_of_le zero_lt_one hlog1
  have hk_poly : (k.natAbs : ℝ) ≤ 2 * u * (m : ℝ) + 1024 * (u ^ 2 + 1) := by
    have := logGridF_inv_poly_bound hm (Nat.cast_nonneg k.natAbs)
    rwa [logGridF_natAbs_eq_abs_U] at this
  have hlog_le : Real.log (Real.exp 1 + (k.natAbs : ℝ)) ≤ Lpoly :=
    Real.log_le_log (by positivity) (by linarith)
  have hk_exact : (k.natAbs : ℝ) = u * ((m : ℝ) + (Real.log (Real.exp 1 + (k.natAbs : ℝ))) ^ 2) := by
    dsimp only [u]
    rw [← logGridF_natAbs_eq_abs_U (m := m) k]; unfold logGridF
    have hden : 0 < (m : ℝ) + (Real.log (Real.exp 1 + (k.natAbs : ℝ))) ^ 2 := by positivity
    field_simp [ne_of_gt hden]
  have hk_sharp : (k.natAbs : ℝ) ≤ u * ((m : ℝ) + Lpoly ^ 2) := by
    rw [hk_exact]
    have hsq : (Real.log (Real.exp 1 + (k.natAbs : ℝ))) ^ 2 ≤ Lpoly ^ 2 :=
      pow_le_pow_left₀ (le_of_lt hlog_pos) hlog_le 2
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have h1 : 1 / (logGridMixture α hα δ_g).w k =
      Z * ((Real.exp 1 + (k.natAbs : ℝ)) * (Real.log (Real.exp 1 + (k.natAbs : ℝ))) ^ (1 + α)) := by
    simp only [logGridMixture, logGridRawW, Z]; field_simp [ne_of_gt hZ]
  have hpow_pos : 0 < (Real.log (Real.exp 1 + (k.natAbs : ℝ))) ^ (1 + α) :=
    Real.rpow_pos_of_pos hlog_pos _
  rw [h1, Real.log_mul (ne_of_gt hZ) (ne_of_gt (mul_pos (by positivity) hpow_pos)),
    Real.log_mul (by positivity) (ne_of_gt hpow_pos), Real.log_rpow hlog_pos]
  have hlog_sharp : Real.log (Real.exp 1 + (k.natAbs : ℝ)) ≤
      Real.log (Real.exp 1 + u * ((m : ℝ) + Lpoly ^ 2)) :=
    Real.log_le_log (by positivity) (by linarith)
  have hloglog : Real.log (Real.log (Real.exp 1 + (k.natAbs : ℝ))) ≤ Real.log Lpoly :=
    Real.log_le_log hlog_pos hlog_le
  have hα_pos : 0 < 1 + α := by linarith
  nlinarith

/-- Helper: `UbarHS` single-term evaluation with AM-GM / `cosh` distortion. -/
lemma UbarHS_quad_bound (μ : DiscreteMixture) {δ_g v : ℝ} (_hδ0 : 0 < δ_g) (hv : 0 < v)
    (k : ℤ) {A : ℝ} (hA : 0 < A)
    (hlog : Real.log (cHS (μ.lam k) / (μ.w k * δ_g)) ≤ A) :
    let lam_star := Real.sqrt (2 * A / v)
    let δu := Real.log (μ.lam k) - Real.log lam_star
    UbarHS μ δ_g v ≤ v / 2 + Real.cosh δu * Real.sqrt (2 * v * A) := by
  intro lam_star δu
  have hlam := μ.lam_pos k
  have hls : 0 < lam_star := Real.sqrt_pos.mpr (by positivity)
  have hterm := UbarHS_le_term μ δ_g v k
  have hcosh_pos : 0 < Real.cosh δu := Real.cosh_pos _
  have hrhs_nn : 0 ≤ v / 2 + Real.cosh δu * Real.sqrt (2 * v * A) := by positivity
  refine le_trans hterm (max_le hrhs_nn ?_)
  have h1 : (μ.lam k + 1) / 2 * v + (1 / μ.lam k) * Real.log (cHS (μ.lam k) / (μ.w k * δ_g)) ≤
      v / 2 + (μ.lam k / 2 * v + A / μ.lam k) := by
    have : (1 / μ.lam k) * Real.log (cHS (μ.lam k) / (μ.w k * δ_g)) ≤ A / μ.lam k := by
      rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right hlog (le_of_lt hlam)
    linarith
  have hratio : μ.lam k / lam_star = Real.exp δu := by
    simp only [δu, Real.exp_sub, Real.exp_log hlam, Real.exp_log hls]
  have hratio_inv : lam_star / μ.lam k = Real.exp (-δu) := by
    rw [Real.exp_neg, ← hratio, inv_div]
  have h2 : μ.lam k / 2 * v + A / μ.lam k = Real.cosh δu * Real.sqrt (2 * v * A) := by
    have hprod1 : lam_star * v = Real.sqrt (2 * v * A) := by
      have : lam_star * v = Real.sqrt (2 * A / v) * Real.sqrt (v ^ 2) := by
        rw [Real.sqrt_sq (le_of_lt hv)]
      rw [this, ← Real.sqrt_mul (by positivity)]
      congr 1; field_simp [ne_of_gt hv]
    have hprod2 : A / lam_star = Real.sqrt (2 * v * A) / 2 := by
      rw [div_eq_iff (ne_of_gt hls)]
      have : Real.sqrt (2 * v * A) / 2 * lam_star =
          Real.sqrt (2 * v * A * (2 * A / v)) / 2 := by
        rw [div_mul_eq_mul_div, ← Real.sqrt_mul (by positivity)]
      rw [this]
      have hsimp : 2 * v * A * (2 * A / v) = (2 * A) ^ 2 := by
        field_simp [ne_of_gt hv]
      rw [hsimp, Real.sqrt_sq (by linarith)]; ring
    calc μ.lam k / 2 * v + A / μ.lam k
        = (μ.lam k / lam_star) * (lam_star * v) / 2 + (lam_star / μ.lam k) * (A / lam_star) := by
          field_simp [ne_of_gt hlam, ne_of_gt hls]
      _ = Real.exp δu * Real.sqrt (2 * v * A) / 2 + Real.exp (-δu) * (Real.sqrt (2 * v * A) / 2) := by
          rw [hratio, hratio_inv, hprod1, hprod2]
      _ = ((Real.exp δu + Real.exp (-δu)) / 2) * Real.sqrt (2 * v * A) := by ring
      _ = Real.cosh δu * Real.sqrt (2 * v * A) := by rw [Real.cosh_eq]
  linarith

end InfoTheory.PaperProofs.DpAdaptiveOdometerBounds
