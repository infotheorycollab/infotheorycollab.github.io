import InfoTheory.PaperProofs.CqChannelLowRateReliabilitySupport.PairEnergy
import InfoTheory.PaperProofs.CqChannelLowRateReliabilitySupport.Transfer

/-!
# Lemma 2(a): finiteness, monotonicity, the regularity inequality (F-cont) and continuity of `F_±`

Assumptions: `X` nonempty and `z_{xy} > 0` for all `x, y` (`C₀(W) = 0`).  Valid for every rate
`R > 0` (no upper restriction on the rate is needed).

* `Fminus_ge_random`: `F_-(R) ≥ -ln Q(P) - R` for every probability vector `P`
  (so `F_-(R) ≥ a - R`).
* `Fplus_le`: `F_+(R) ≤ d_max - R`.
* `F_finite`: `F_±(R)` are finite.
* `Fminus_anti`, `Fplus_anti`, `Fminus_cont_lower`, `Fplus_cont_lower`: eq. (F-cont).
* `Fminus_continuousOn`, `Fplus_continuousOn`: continuity on `(0, ∞)`.
-/

open scoped BigOperators Topology
open Filter

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.CqChannelLowRateReliability

variable {X : Type*} [Fintype X] [DecidableEq X] {d : ℕ} (W : CQChannel X d)

/-- `z_min = min_{x,y} z_{xy}`. -/
noncomputable def zmin : ℝ := ⨅ p : X × X, affinity W p.1 p.2

/-- `d_max = max_{x,y} d_{xy} = -ln z_min`. -/
noncomputable def dmax : ℝ := -Real.log (zmin W)

lemma zmin_le (x y : X) : zmin W ≤ affinity W x y :=
  ciInf_le ⟨0, by rintro _ ⟨p, rfl⟩; exact affinity_nonneg W _ _⟩ (x, y)

lemma zmin_pos [Nonempty X] (hz : ∀ x y, 0 < affinity W x y) : 0 < zmin W := by
  obtain ⟨p, -, hp⟩ := Finset.exists_min_image Finset.univ (fun p : X × X => affinity W p.1 p.2)
    Finset.univ_nonempty
  have : zmin W = affinity W p.1 p.2 :=
    le_antisymm (zmin_le W _ _) (le_ciInf fun q => hp q (Finset.mem_univ _))
  rw [this]; exact hz _ _

/-- The real exponent sequence `-(1/n) ln S^*(n, ⌈e^{nR}⌉)`. -/
noncomputable def ys (R : ℝ) (n : ℕ) : ℝ := -Real.log (SStar W n (msgSize R n)) / n

omit [DecidableEq X] in
lemma uniform_prob [Nonempty X] : (∀ x : X, 0 ≤ (fun _ => 1 / (Fintype.card X : ℝ)) x) ∧
    ∑ x : X, (fun _ => 1 / (Fintype.card X : ℝ)) x = 1 := by
  refine ⟨fun x => by positivity, ?_⟩
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

theorem Fminus_le_Fplus (R : ℝ) : Fminus W R ≤ Fplus W R := liminf_le_limsup

/-- An antitone function satisfying the (F-cont) lower bound is continuous on `(0, ∞)`. -/
lemma continuousOn_of_cont_bounds (f : ℝ → ℝ) (D : ℝ)
    (hmono : ∀ r R, 0 < r → r < R → f R ≤ f r)
    (hlow : ∀ r R, 0 < r → r < R → (R / r) * f r - (R / r - 1) * D ≤ f R)
    (hD : ∀ R, 0 < R → f R ≤ D) : ContinuousOn f (Set.Ioi 0) := by
  intro R0 hR0
  have hR0 : 0 < R0 := hR0
  refine (ContinuousAt.continuousWithinAt ?_)
  set K := D - f R0
  have hK : 0 ≤ K := by simp only [K]; linarith [hD R0 hR0]
  set h : ℝ → ℝ := fun x => K * (|R0 / x - 1| + |x / R0 - 1|)
  have hcont : ContinuousAt h R0 := by
    refine continuousAt_const.mul ((((continuousAt_const.div continuousAt_id hR0.ne').sub
      continuousAt_const).abs).add (((continuousAt_id.div continuousAt_const hR0.ne').sub
      continuousAt_const).abs))
  have hh0 : h R0 = 0 := by simp [h, div_self hR0.ne']
  have hbound : ∀ x, 0 < x → |f x - f R0| ≤ h x := by
    intro x hx
    rcases lt_trichotomy x R0 with hlt | heq | hgt
    · have h1 := hmono x R0 hx hlt
      have h2 := hlow x R0 hx hlt
      have hq : 0 ≤ R0 / x - 1 := by rw [sub_nonneg, le_div_iff₀ hx]; linarith
      have h3 : f x - f R0 ≤ (R0 / x - 1) * K := by
        simp only [K]; nlinarith
      rw [abs_of_nonneg (by linarith)]
      calc f x - f R0 ≤ (R0 / x - 1) * K := h3
        _ ≤ K * (|R0 / x - 1| + |x / R0 - 1|) := by
          rw [abs_of_nonneg hq]; nlinarith [abs_nonneg (x / R0 - 1)]
    · rw [heq, sub_self, abs_zero, hh0]
    · have h1 := hmono R0 x hR0 hgt
      have h2 := hlow R0 x hR0 hgt
      have hq : 0 ≤ x / R0 - 1 := by rw [sub_nonneg, le_div_iff₀ hR0]; linarith
      have h3 : f R0 - f x ≤ (x / R0 - 1) * K := by
        simp only [K]; nlinarith
      rw [abs_of_nonpos (by linarith)]
      calc -(f x - f R0) = f R0 - f x := by ring
        _ ≤ (x / R0 - 1) * K := h3
        _ ≤ K * (|R0 / x - 1| + |x / R0 - 1|) := by
          rw [abs_of_nonneg hq]; nlinarith [abs_nonneg (R0 / x - 1)]
  rw [ContinuousAt, ← sub_zero (f R0)]
  have htend : Tendsto h (𝓝 R0) (𝓝 0) := by rw [← hh0]; exact hcont
  have hpos : ∀ᶠ x in 𝓝 R0, 0 < x := lt_mem_nhds hR0
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine squeeze_zero' (Eventually.of_forall fun x => norm_nonneg _) ?_ htend
  filter_upwards [hpos] with x hx
  rw [Real.norm_eq_abs, sub_zero]
  exact hbound x hx

section Pos

variable [Nonempty X] (hz : ∀ x y, 0 < affinity W x y)
include hz

lemma SStar_pos {R : ℝ} (hR : 0 < R) {n : ℕ} (hn : 0 < n) : 0 < SStar W n (msgSize R n) := by
  have h2 := two_le_msgSize hR hn
  have hlo := SStar_ge W (zmin_pos W hz).le (zmin_le W) (n := n) (M := msgSize R n) (by omega)
  refine lt_of_lt_of_le ?_ hlo
  have : (2 : ℝ) ≤ msgSize R n := by exact_mod_cast h2
  have := pow_pos (zmin_pos W hz) n
  nlinarith

lemma expo_SStar {R : ℝ} (hR : 0 < R) {n : ℕ} (hn : 0 < n) :
    expo (SStar W n (msgSize R n)) n = (ys W R n : EReal) :=
  expo_of_pos (SStar_pos W hz hR hn) n

lemma Fminus_eq {R : ℝ} (hR : 0 < R) :
    Fminus W R = liminf (fun n => (ys W R n : EReal)) atTop :=
  liminf_congr (by filter_upwards [eventually_gt_atTop 0] with n hn using expo_SStar W hz hR hn)

lemma Fplus_eq {R : ℝ} (hR : 0 < R) :
    Fplus W R = limsup (fun n => (ys W R n : EReal)) atTop :=
  limsup_congr (by filter_upwards [eventually_gt_atTop 0] with n hn using expo_SStar W hz hR hn)

/-- Finite-blocklength random-coding bound `ys ≥ -ln Q(P) - R`. -/
lemma ys_ge_random {R : ℝ} (hR : 0 < R) {n : ℕ} (hn : 0 < n) (P : X → ℝ) (hP0 : ∀ x, 0 ≤ P x)
    (hP : ∑ x, P x = 1) :
    -Real.log (∑ x, ∑ x', P x * P x' * affinity W x x') - R ≤ ys W R n := by
  set Q := ∑ x, ∑ x', P x * P x' * affinity W x x'
  have hQ := Q_pos W P hP0 hP
  have hS := SStar_le_random W (n := n) (M := msgSize R n) (msgSize_pos R n) P hP0 hP
  have hM := msgSize_lt R n
  have hpos := SStar_pos W hz hR hn
  have h1 : SStar W n (msgSize R n) ≤ Real.exp (n * R) * Q ^ n := by
    refine hS.trans ?_
    have : ((msgSize R n : ℝ) - 1) / 2 ≤ Real.exp (n * R) := by
      have := Real.exp_pos (n * R); linarith
    exact mul_le_mul_of_nonneg_right this (pow_nonneg hQ.le _)
  have h2 := Real.log_le_log hpos h1
  rw [Real.log_mul (Real.exp_pos _).ne' (pow_pos hQ n).ne', Real.log_exp, Real.log_pow] at h2
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  unfold ys
  rw [le_div_iff₀ hn']
  nlinarith

/-- `ys ≤ d_max - R + ln 4 / n`. -/
lemma ys_le {R : ℝ} (hR : 0 < R) {n : ℕ} (hn : 0 < n) :
    ys W R n ≤ dmax W - R + Real.log 4 / n := by
  have hzp := zmin_pos W hz
  have hlo := SStar_ge W hzp.le (zmin_le W) (n := n) (M := msgSize R n) (msgSize_pos R n)
  have h2 : (2 : ℝ) ≤ msgSize R n := by exact_mod_cast two_le_msgSize hR hn
  have hM := le_msgSize R n
  have h3 : Real.exp (n * R) / 4 * zmin W ^ n ≤ SStar W n (msgSize R n) := by
    refine le_trans ?_ hlo
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hzp.le _)
    linarith
  have h4 := Real.log_le_log (by positivity) h3
  rw [Real.log_mul (by positivity) (pow_pos hzp n).ne', Real.log_div (Real.exp_pos _).ne'
    (by norm_num), Real.log_exp, Real.log_pow] at h4
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  unfold ys dmax
  rw [div_le_iff₀ hn', add_mul, sub_mul, div_mul_cancel₀ _ hn'.ne']
  nlinarith

/-- **Lemma 2(a)**: `F_-(R) ≥ -ln Q(P) - R` for every probability vector `P`
(hence `F_-(R) ≥ a - R`). -/
theorem Fminus_ge_random {R : ℝ} (hR : 0 < R) (P : X → ℝ) (hP0 : ∀ x, 0 ≤ P x)
    (hP : ∑ x, P x = 1) :
    ((-Real.log (∑ x, ∑ x', P x * P x' * affinity W x x') - R : ℝ) : EReal) ≤ Fminus W R := by
  rw [Fminus_eq W hz hR]
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact EReal.coe_le_coe_iff.mpr (ys_ge_random W hz hR hn P hP0 hP)

/-- `F_+(R) ≤ d_max - R`. -/
theorem Fplus_le {R : ℝ} (hR : 0 < R) : Fplus W R ≤ ((dmax W - R : ℝ) : EReal) := by
  rw [Fplus_eq W hz hR]
  have hlim : Tendsto (fun n : ℕ => ((dmax W - R + Real.log 4 / n : ℝ) : EReal)) atTop
      (𝓝 ((dmax W - R : ℝ) : EReal)) := by
    refine EReal.tendsto_coe.mpr ?_
    have := (tendsto_const_div_atTop_nhds_zero_nat (Real.log 4)).const_add (dmax W - R)
    simpa using this
  rw [← hlim.limsup_eq]
  refine limsup_le_limsup ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact EReal.coe_le_coe_iff.mpr (ys_le W hz hR hn)

/-- **Lemma 2(a)**: `F_-(R)` and `F_+(R)` are finite. -/
theorem F_finite {R : ℝ} (hR : 0 < R) :
    Fminus W R ≠ ⊥ ∧ Fminus W R ≠ ⊤ ∧ Fplus W R ≠ ⊥ ∧ Fplus W R ≠ ⊤ := by
  obtain ⟨h0, h1⟩ := uniform_prob (X := X)
  have hlo := Fminus_ge_random W hz hR _ h0 h1
  have hhi := Fplus_le W hz hR
  have hmid := Fminus_le_Fplus W R
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hlo
  · exact ne_top_of_le_ne_top (EReal.coe_ne_top _) (hmid.trans hhi)
  · exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (hlo.trans hmid)
  · exact ne_top_of_le_ne_top (EReal.coe_ne_top _) hhi

lemma Fminus_coe {R : ℝ} (hR : 0 < R) : Fminus W R = ((Fminus W R).toReal : EReal) := by
  obtain ⟨h1, h2, -, -⟩ := F_finite W hz hR
  exact (EReal.coe_toReal h2 h1).symm

lemma Fplus_coe {R : ℝ} (hR : 0 < R) : Fplus W R = ((Fplus W R).toReal : EReal) := by
  obtain ⟨-, -, h1, h2⟩ := F_finite W hz hR
  exact (EReal.coe_toReal h2 h1).symm

/-! ### Monotonicity -/

lemma SStar_rate_mono {r R : ℝ} (hrR : r ≤ R) (n : ℕ) :
    SStar W n (msgSize r n) ≤ SStar W n (msgSize R n) :=
  SStar_mono W (msgSize_pos r n)
    (msgSize_mono (mul_le_mul_of_nonneg_left hrR (Nat.cast_nonneg n)))

/-- **Lemma 2(a)**, eq. (F-cont), left inequality for `F_-`: `F_-(R) ≤ F_-(r)` for `r < R`. -/
theorem Fminus_anti {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) : Fminus W R ≤ Fminus W r := by
  refine liminf_le_liminf ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact expo_anti (SStar_pos W hz (hr.trans_le hrR) hn) (SStar_rate_mono W hz hrR n) n

/-- **Lemma 2(a)**, eq. (F-cont), left inequality for `F_+`. -/
theorem Fplus_anti {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) : Fplus W R ≤ Fplus W r := by
  refine limsup_le_limsup ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact expo_anti (SStar_pos W hz (hr.trans_le hrR) hn) (SStar_rate_mono W hz hrR n) n

/-! ### The regularity inequality -/

/-- Finite form: for `1 ≤ n ≤ m` with `n R ≤ m r`,
`ys_R(n) ≥ (m/n) ys_r(m) - (m/n - 1) d_max`. -/
lemma ys_shift {r R : ℝ} (hr : 0 < r) (hR : 0 < R) {n m : ℕ} (hn : 0 < n) (hnm : n ≤ m)
    (hrate : (n : ℝ) * R ≤ m * r) :
    (m : ℝ) / n * ys W r m - ((m : ℝ) / n - 1) * dmax W ≤ ys W R n := by
  have hzp := zmin_pos W hz
  have hm : 0 < m := lt_of_lt_of_le hn hnm
  have hsh := SStar_shift W hzp.le (zmin_le W) (n := n) (k := m - n) (msgSize_pos R n)
    (msgSize_mono hrate)
  rw [Nat.add_sub_cancel' hnm] at hsh
  have hSn := SStar_pos W hz hR hn
  have hSm := SStar_pos W hz hr hm
  have h1 := Real.log_le_log (by positivity) hsh
  rw [Real.log_mul hSn.ne' (pow_pos hzp _).ne', Real.log_pow, Nat.cast_sub hnm] at h1
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  unfold ys dmax
  rw [div_mul_div_comm, mul_comm (m : ℝ) (-Real.log _), ← div_mul_div_comm,
    div_self hm'.ne', mul_one]
  rw [show (m : ℝ) / n - 1 = ((m : ℝ) - n) / n by field_simp]
  have hre : -Real.log (SStar W m (msgSize r m)) / n - ((m : ℝ) - n) / n * -Real.log (zmin W) =
      (-Real.log (SStar W m (msgSize r m)) + ((m : ℝ) - n) * Real.log (zmin W)) / n := by ring
  rw [hre, div_le_div_iff_of_pos_right hn']
  linarith

/-- **Lemma 2(a)**, eq. (F-cont), right inequality for `F_-`:
`F_-(R) ≥ (R/r) F_-(r) - (R/r - 1) d_max` for `0 < r < R`. -/
theorem Fminus_cont_lower {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    (((R / r) * (Fminus W r).toReal - (R / r - 1) * dmax W : ℝ) : EReal) ≤ Fminus W R := by
  have hR : 0 < R := hr.trans hrR
  refine affine_le_of_forall_lt (div_pos hR hr) fun c hc => ?_
  have hc' : (c : EReal) < liminf (fun n => (ys W r n : EReal)) atTop := by
    rw [← Fminus_eq W hz hr, Fminus_coe W hz hr]; exact EReal.coe_lt_coe_iff.mpr hc
  set mm : ℕ → ℕ := fun n => ⌈(R / r) * n⌉₊
  refine liminf_transfer (ys W r) _ (fun n => (mm n : ℝ) / n) (R / r) (dmax W) mm (fun _ => 0)
    (tendsto_ceil_div (div_pos hR hr).le) (Eventually.of_forall fun n => by positivity)
    (tendsto_ceil_atTop (div_pos hR hr)) tendsto_const_nhds ?_ hc'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [expo_SStar W hz hR hn, sub_zero, EReal.coe_le_coe_iff]
  have hle : (R / r) * n ≤ mm n := Nat.le_ceil _
  have hnm : n ≤ mm n := by
    have : (n : ℝ) ≤ mm n := by
      have : (n : ℝ) ≤ (R / r) * n := by
        have : 1 ≤ R / r := (one_le_div hr).mpr hrR.le
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      linarith
    exact_mod_cast this
  refine ys_shift W hz hr hR hn hnm ?_
  have : (R / r) * n * r = n * R := by field_simp
  nlinarith

/-- **Lemma 2(a)**, eq. (F-cont), right inequality for `F_+`. -/
theorem Fplus_cont_lower {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    (((R / r) * (Fplus W r).toReal - (R / r - 1) * dmax W : ℝ) : EReal) ≤ Fplus W R := by
  have hR : 0 < R := hr.trans hrR
  have hβ : 0 < r / R := div_pos hr hR
  refine affine_le_of_forall_lt (div_pos hR hr) fun c hc => ?_
  have hc' : (c : EReal) < limsup (fun n => (ys W r n : EReal)) atTop := by
    rw [← Fplus_eq W hz hr, Fplus_coe W hz hr]; exact EReal.coe_lt_coe_iff.mpr hc
  set nn : ℕ → ℕ := fun m => ⌊(r / R) * m⌋₊
  have hθ : Tendsto (fun m : ℕ => (m : ℝ) / nn m) atTop (𝓝 (R / r)) := by
    have := tendsto_div_floor hβ; rwa [inv_div] at this
  refine limsup_transfer (ys W r) _ (fun m => (m : ℝ) / nn m) (R / r) (dmax W) nn (fun _ => 0)
    hθ (Eventually.of_forall fun n => by positivity) (tendsto_floor_atTop hβ)
    tendsto_const_nhds ?_ hc'
  have hev := (tendsto_floor_atTop hβ).eventually (eventually_gt_atTop 0)
  filter_upwards [hev] with m hm
  rw [expo_SStar W hz hR hm, sub_zero, EReal.coe_le_coe_iff]
  have hfl : (nn m : ℝ) ≤ (r / R) * m := Nat.floor_le (by positivity)
  have hnm : nn m ≤ m := by
    have : (nn m : ℝ) ≤ m := by
      have : (r / R) * m ≤ m := by
        have : r / R ≤ 1 := (div_le_one hR).mpr hrR.le
        nlinarith [Nat.cast_nonneg (α := ℝ) m]
      linarith
    exact_mod_cast this
  refine ys_shift W hz hr hR hm hnm ?_
  have : (r / R) * m * R = m * r := by field_simp
  nlinarith

/-! ### Continuity -/

/-- **Lemma 2(a)**: `F_-` is continuous on `(0, ∞)`. -/
theorem Fminus_continuousOn : ContinuousOn (fun R => (Fminus W R).toReal) (Set.Ioi 0) := by
  refine continuousOn_of_cont_bounds _ (dmax W) (fun r R hr hrR => ?_) (fun r R hr hrR => ?_)
    (fun R hR => ?_)
  · have := Fminus_anti W hz hr hrR.le
    rwa [Fminus_coe W hz (hr.trans hrR), Fminus_coe W hz hr, EReal.coe_le_coe_iff] at this
  · have := Fminus_cont_lower W hz hr hrR
    rwa [Fminus_coe W hz (hr.trans hrR), EReal.coe_le_coe_iff] at this
  · have := (Fminus_le_Fplus W R).trans (Fplus_le W hz hR)
    rw [Fminus_coe W hz hR, EReal.coe_le_coe_iff] at this
    linarith

/-- **Lemma 2(a)**: `F_+` is continuous on `(0, ∞)`. -/
theorem Fplus_continuousOn : ContinuousOn (fun R => (Fplus W R).toReal) (Set.Ioi 0) := by
  refine continuousOn_of_cont_bounds _ (dmax W) (fun r R hr hrR => ?_) (fun r R hr hrR => ?_)
    (fun R hR => ?_)
  · have := Fplus_anti W hz hr hrR.le
    rwa [Fplus_coe W hz (hr.trans hrR), Fplus_coe W hz hr, EReal.coe_le_coe_iff] at this
  · have := Fplus_cont_lower W hz hr hrR
    rwa [Fplus_coe W hz (hr.trans hrR), EReal.coe_le_coe_iff] at this
  · have := Fplus_le W hz hR
    rw [Fplus_coe W hz hR, EReal.coe_le_coe_iff] at this
    linarith

end Pos

end InfoTheory.PaperProofs.CqChannelLowRateReliability
