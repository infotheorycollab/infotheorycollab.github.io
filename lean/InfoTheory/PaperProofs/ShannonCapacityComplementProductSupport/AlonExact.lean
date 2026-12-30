import InfoTheory.PaperProofs.ShannonCapacityComplementProductSupport.ProjectiveDeletion
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Data.Nat.Choose.Lucas

/-!
# Theorem 4(b) and Theorem 5: Uniform Deletion Barrier & Alon's Canonical Layers

This module formalizes:
- **Theorem 4(b)** (`thm:proj-deletion` part b, Appendix C-B): Uniform
  `(√2 - o(1)) T₂(N) - ln(1/δ)` single-density vertex-deletion barrier across all
  integer moduli `p ≥ 2` and `1 ≤ k ≤ r/2`.
- **Theorem 5** (`thm:alon-exact`): Exact `(2 + o(1)) p ln p` complementary capacities
  `ln α(G)`, `ln Θ(G)`, `ln α(Gᶜ)`, `ln Θ(Gᶜ)`, exact `(2√2 + o(1)) T₂(N)` product,
  and uniform `(2√2 - o(1)) T₂(N) - ln(1/δ)` deletion barrier on Alon's canonical layers.
-/

namespace InfoTheory.PaperProofs.ShannonCapacityComplementProduct

open InfoTheory InfoTheory.Known

/-! ## Elementary Analytic Helpers for Appendix C-B -/

/-- For all `h ≥ 1`, `ln(1 + (h - 1)/4) ≥ (1/4) ln h`. -/
lemma log_one_add_div_four_ge {h : ℝ} (hh : 1 ≤ h) :
    (1 / 4 : ℝ) * Real.log h ≤ Real.log (1 + (h - 1) / 4) := by
  have hpos : 0 < h := by linarith
  have h1 : 0 < 1 + (h - 1) / 4 := by linarith
  set t := h ^ ((1 : ℝ) / 4)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hpos _
  have ht4 : t ^ 4 = h := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]; norm_num
  have hineq : t ≤ 1 + (h - 1) / 4 := by
    have hpoly : 0 ≤ (t - 1) ^ 2 * (t ^ 2 + 2 * t + 3) := by positivity
    nlinarith [ht4]
  calc (1 / 4 : ℝ) * Real.log h = Real.log t := by
        rw [Real.log_rpow hpos]
    _ ≤ Real.log (1 + (h - 1) / 4) := Real.log_le_log ht_pos hineq

/-- Binary entropy proxy `E(v, z) = v ln v - z ln z - (v - z) ln(v - z)`. -/
noncomputable def binEntropy (v z : ℝ) : ℝ :=
  v * Real.log v - z * Real.log z - (v - z) * Real.log (v - z)

/-- Upper bound `ln C(v, z) ≤ E(v, z)` via the binomial theorem at `q = z / v`. -/
lemma log_choose_le_binEntropy {v z : ℕ} (hz : 0 < z) (hzv : z < v) :
    Real.log (Nat.choose v z : ℝ) ≤ binEntropy (v : ℝ) (z : ℝ) := by
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr (by omega)
  have hz_pos : (0 : ℝ) < z := Nat.cast_pos.mpr hz
  have hvz_pos : (0 : ℝ) < (v : ℝ) - (z : ℝ) := by
    have : (z : ℝ) < v := by exact_mod_cast hzv
    linarith
  set q : ℝ := (z : ℝ) / (v : ℝ)
  have hq_pos : 0 < q := div_pos hz_pos hv_pos
  have h1q_pos : 0 < 1 - q := by
    dsimp only [q]; rw [sub_pos, div_lt_one hv_pos]; exact_mod_cast hzv
  have hterm_le_one : (Nat.choose v z : ℝ) * q ^ z * (1 - q) ^ (v - z) ≤ 1 := by
    have hsum : ∑ i ∈ Finset.range (v + 1), q ^ i * (1 - q) ^ (v - i) * (Nat.choose v i : ℝ) = 1 := by
      rw [← add_pow]; simp
    have hmem : z ∈ Finset.range (v + 1) := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum (f := fun i => q ^ i * (1 - q) ^ (v - i) * (Nat.choose v i : ℝ))
      (fun i _ => by positivity) hmem
    linarith [hsum, hle]
  have hch_pos : (0 : ℝ) < (Nat.choose v z : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hlog_le : Real.log ((Nat.choose v z : ℝ) * q ^ z * (1 - q) ^ (v - z)) ≤ 0 := by
    simpa [Real.log_one] using Real.log_le_log (by positivity) hterm_le_one
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hch_pos.ne' (by positivity),
    Real.log_pow, Real.log_pow] at hlog_le
  have h1q_eq : 1 - q = ((v : ℝ) - (z : ℝ)) / (v : ℝ) := by
    dsimp only [q]; field_simp [hv_pos.ne']
  rw [h1q_eq, Real.log_div hvz_pos.ne' hv_pos.ne'] at hlog_le
  dsimp only [q] at hlog_le
  rw [Real.log_div hz_pos.ne' hv_pos.ne'] at hlog_le
  have hcast : ((v - z : ℕ) : ℝ) = (v : ℝ) - (z : ℝ) := Nat.cast_sub (by omega)
  rw [hcast] at hlog_le
  dsimp only [binEntropy]; linarith

/-- Lower bound `E(v, z) - ln(v + 1) ≤ ln C(v, z)` via the mode of `Bin(v, z/v)`. -/
lemma binEntropy_sub_log_le_log_choose {v z : ℕ} (hz : 0 < z) (hzv : z < v) :
    binEntropy (v : ℝ) (z : ℝ) - Real.log ((v : ℝ) + 1) ≤ Real.log (Nat.choose v z : ℝ) := by
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr (by omega)
  have hz_pos : (0 : ℝ) < z := Nat.cast_pos.mpr hz
  have hvz_pos : (0 : ℝ) < (v : ℝ) - (z : ℝ) := by
    have : (z : ℝ) < v := by exact_mod_cast hzv
    linarith
  set q : ℝ := (z : ℝ) / (v : ℝ)
  have hq_pos : 0 < q := div_pos hz_pos hv_pos
  have h1q_pos : 0 < 1 - q := by
    dsimp only [q]; rw [sub_pos, div_lt_one hv_pos]; exact_mod_cast hzv
  let T : ℕ → ℝ := fun i => (Nat.choose v i : ℝ) * q ^ i * (1 - q) ^ (v - i)
  have hsum : ∑ i ∈ Finset.range (v + 1), T i = 1 := by
    have h := add_pow q (1 - q) v
    simp only [add_sub_cancel, one_pow] at h
    rw [h]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [T]; ring
  -- Step ratios: T(i) ≤ T(i+1) for i < z, and T(i+1) ≤ T(i) for z ≤ i < v
  have hstep_inc : ∀ i, i < z → T i ≤ T (i + 1) := by
    intro i hi
    have hrel : (Nat.choose v (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ) =
        (Nat.choose v i : ℝ) * ((v - i : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq v i
    have hvi : v - i = (v - (i + 1)) + 1 := by omega
    have hpow_sub : (1 - q) ^ (v - i) = (1 - q) ^ (v - (i + 1)) * (1 - q) := by
      rw [hvi, pow_succ]
    have hT_eq : T (i + 1) * ((i + 1 : ℕ) : ℝ) * (1 - q) = T i * ((v - i : ℕ) : ℝ) * q := by
      dsimp only [T]
      rw [pow_succ q i, hpow_sub]
      calc (Nat.choose v (i + 1) : ℝ) * (q ^ i * q) * (1 - q) ^ (v - (i + 1)) * ((i + 1 : ℕ) : ℝ) * (1 - q)
          = ((Nat.choose v (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ)) * q ^ i * (1 - q) ^ (v - (i + 1)) * (1 - q) * q := by ring
        _ = ((Nat.choose v i : ℝ) * ((v - i : ℕ) : ℝ)) * q ^ i * (1 - q) ^ (v - (i + 1)) * (1 - q) * q := by rw [hrel]
        _ = (Nat.choose v i : ℝ) * q ^ i * ((1 - q) ^ (v - (i + 1)) * (1 - q)) * ((v - i : ℕ) : ℝ) * q := by ring
    have hcmp : ((i + 1 : ℕ) : ℝ) * (1 - q) ≤ ((v - i : ℕ) : ℝ) * q := by
      have h1q' : 1 - q = ((v : ℝ) - (z : ℝ)) / (v : ℝ) := by dsimp only [q]; field_simp [hv_pos.ne']
      rw [h1q']; dsimp only [q]
      rw [mul_div_assoc', mul_div_assoc', div_le_div_iff_of_pos_right hv_pos]
      have hsub : ((v - i : ℕ) : ℝ) = (v : ℝ) - (i : ℝ) := Nat.cast_sub (by omega)
      rw [hsub]; push_cast
      have hi1 : (i : ℝ) + 1 ≤ (z : ℝ) := by exact_mod_cast hi
      nlinarith
    have hTi_nn : 0 ≤ T i := by dsimp only [T]; positivity
    have hden_pos : 0 < ((i + 1 : ℕ) : ℝ) * (1 - q) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hcmp hTi_nn]
  have hstep_dec : ∀ i, z ≤ i → i < v → T (i + 1) ≤ T i := by
    intro i hzi hiv
    have hrel : (Nat.choose v (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ) =
        (Nat.choose v i : ℝ) * ((v - i : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq v i
    have hvi : v - i = (v - (i + 1)) + 1 := by omega
    have hpow_sub : (1 - q) ^ (v - i) = (1 - q) ^ (v - (i + 1)) * (1 - q) := by
      rw [hvi, pow_succ]
    have hT_eq : T (i + 1) * ((i + 1 : ℕ) : ℝ) * (1 - q) = T i * ((v - i : ℕ) : ℝ) * q := by
      dsimp only [T]
      rw [pow_succ q i, hpow_sub]
      calc (Nat.choose v (i + 1) : ℝ) * (q ^ i * q) * (1 - q) ^ (v - (i + 1)) * ((i + 1 : ℕ) : ℝ) * (1 - q)
          = ((Nat.choose v (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ)) * q ^ i * (1 - q) ^ (v - (i + 1)) * (1 - q) * q := by ring
        _ = ((Nat.choose v i : ℝ) * ((v - i : ℕ) : ℝ)) * q ^ i * (1 - q) ^ (v - (i + 1)) * (1 - q) * q := by rw [hrel]
        _ = (Nat.choose v i : ℝ) * q ^ i * ((1 - q) ^ (v - (i + 1)) * (1 - q)) * ((v - i : ℕ) : ℝ) * q := by ring
    have hcmp : ((v - i : ℕ) : ℝ) * q ≤ ((i + 1 : ℕ) : ℝ) * (1 - q) := by
      have h1q' : 1 - q = ((v : ℝ) - (z : ℝ)) / (v : ℝ) := by dsimp only [q]; field_simp [hv_pos.ne']
      rw [h1q']; dsimp only [q]
      rw [mul_div_assoc', mul_div_assoc', div_le_div_iff_of_pos_right hv_pos]
      have hsub : ((v - i : ℕ) : ℝ) = (v : ℝ) - (i : ℝ) := Nat.cast_sub (by omega)
      rw [hsub]; push_cast
      have hziR : (z : ℝ) ≤ (i : ℝ) := by exact_mod_cast hzi
      nlinarith
    have hTi_nn : 0 ≤ T i := by dsimp only [T]; positivity
    have hden_pos : 0 < ((i + 1 : ℕ) : ℝ) * (1 - q) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hcmp hTi_nn]
  have hmode : ∀ i ∈ Finset.range (v + 1), T i ≤ T z := by
    intro i hi
    have hiv : i ≤ v := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rcases le_or_gt i z with hle | hgt
    · -- Induction upward from i to z
      have hup : ∀ d, i + d ≤ z → T i ≤ T (i + d) := by
        intro d; induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hle'
          exact (ih (by omega)).trans (hstep_inc (i + d) (by omega))
      simpa [Nat.add_sub_of_le hle] using hup (z - i) (by omega)
    · -- Induction downward from i to z
      have hdn : ∀ d, z + d ≤ v → T (z + d) ≤ T z := by
        intro d; induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hle'
          exact (hstep_dec (z + d) (by omega) (by omega)).trans (ih (by omega))
      simpa [Nat.add_sub_of_le (le_of_lt hgt)] using hdn (i - z) (by omega)
  have hTz_ge : 1 ≤ ((v : ℝ) + 1) * T z := by
    calc (1 : ℝ) = ∑ i ∈ Finset.range (v + 1), T i := hsum.symm
      _ ≤ ∑ _i ∈ Finset.range (v + 1), T z := Finset.sum_le_sum hmode
      _ = ((v + 1 : ℕ) : ℝ) * T z := by simp
      _ = ((v : ℝ) + 1) * T z := by push_cast; rfl
  have hch_pos : (0 : ℝ) < (Nat.choose v z : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hTz_pos : 0 < T z := by dsimp only [T]; positivity
  have hlog_ge : 0 ≤ Real.log (((v : ℝ) + 1) * T z) := by
    simpa [Real.log_one] using Real.log_le_log one_pos hTz_ge
  rw [Real.log_mul (by positivity) hTz_pos.ne'] at hlog_ge
  dsimp only [T] at hlog_ge
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hch_pos.ne' (by positivity),
    Real.log_pow, Real.log_pow] at hlog_ge
  have h1q_eq : 1 - q = ((v : ℝ) - (z : ℝ)) / (v : ℝ) := by dsimp only [q]; field_simp [hv_pos.ne']
  rw [h1q_eq, Real.log_div hvz_pos.ne' hv_pos.ne'] at hlog_ge
  dsimp only [q] at hlog_ge
  rw [Real.log_div hz_pos.ne' hv_pos.ne'] at hlog_ge
  have hcast : ((v - z : ℕ) : ℝ) = (v : ℝ) - (z : ℝ) := Nat.cast_sub (by omega)
  rw [hcast] at hlog_ge
  dsimp only [binEntropy]; linarith

/-- Homogeneity of `binEntropy`: `E(v / c, z / c) = E(v, z) / c`. -/
lemma binEntropy_homog {v z c : ℝ} (hc : 0 < c) (hz : 0 < z) (hzv : z < v) :
    binEntropy (v / c) (z / c) = binEntropy v z / c := by
  dsimp only [binEntropy]
  have hv : 0 < v := lt_trans hz hzv
  have hvz : 0 < v - z := by linarith
  have hsub : v / c - z / c = (v - z) / c := by ring
  rw [hsub, Real.log_div hv.ne' hc.ne', Real.log_div hz.ne' hc.ne', Real.log_div hvz.ne' hc.ne']
  ring

/-- Lipschitz bound in the second coordinate: for `1 ≤ z₁ ≤ z₂ ≤ v / 2`,
`E(v, z₂) - E(v, z₁) ≤ (z₂ - z₁) * ln v`. -/
lemma binEntropy_sub_z_le {v z₁ z₂ : ℝ} (hz₁ : 1 ≤ z₁) (hz12 : z₁ ≤ z₂) (hv : 2 * z₂ ≤ v) :
    binEntropy v z₂ - binEntropy v z₁ ≤ (z₂ - z₁) * Real.log v := by
  rcases eq_or_lt_of_le hz12 with rfl | hlt
  · simp
  have hv_pos : 0 < v := by linarith
  let f : ℝ → ℝ := fun z => binEntropy v z
  have hderiv : ∀ z ∈ Set.Icc z₁ z₂,
      HasDerivAt f (Real.log ((v - z) / z)) z := by
    intro z hz
    have hz_pos : 0 < z := by linarith [hz.1]
    have hvz_pos : 0 < v - z := by linarith [hz.2]
    have h1 : HasDerivAt (fun x => x * Real.log x) (Real.log z + 1) z := by
      have := (hasDerivAt_id' z).mul (Real.hasDerivAt_log hz_pos.ne')
      convert this using 1; field_simp [hz_pos.ne']
    have h2 : HasDerivAt (fun x => (v - x) * Real.log (v - x)) (-(Real.log (v - z) + 1)) z := by
      have hsub : HasDerivAt (fun x => v - x) (-1) z := (hasDerivAt_id' z).const_sub v
      have hlog : HasDerivAt (fun x => Real.log (v - x)) ((v - z)⁻¹ * (-1)) z :=
        (Real.hasDerivAt_log hvz_pos.ne').comp z hsub
      have := hsub.mul hlog
      convert this using 1; field_simp [hvz_pos.ne']; ring
    have h3 : HasDerivAt f (0 - (Real.log z + 1) - (-(Real.log (v - z) + 1))) z :=
      ((hasDerivAt_const z (v * Real.log v)).sub h1).sub h2
    convert h3 using 1
    rw [Real.log_div hvz_pos.ne' hz_pos.ne']; ring
  have hcont : ContinuousOn f (Set.Icc z₁ z₂) := fun z hz => (hderiv z hz).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (Set.Ioo z₁ z₂) := fun z hz =>
    (hderiv z (Set.Ioo_subset_Icc_self hz)).differentiableAt.differentiableWithinAt
  obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope f hlt hcont hdiff
  have hc_icc : c ∈ Set.Icc z₁ z₂ := Set.Ioo_subset_Icc_self hc
  have hderiv_c : deriv f c = Real.log ((v - c) / c) := (hderiv c hc_icc).deriv
  have hbd : Real.log ((v - c) / c) ≤ Real.log v := by
    have hc_pos : 0 < c := by linarith [hc_icc.1]
    have hvc_pos : 0 < v - c := by linarith [hc_icc.2]
    refine Real.log_le_log (div_pos hvc_pos hc_pos) ?_
    rw [div_le_iff₀ hc_pos]
    nlinarith [hc_icc.1]
  have hslope : f z₂ - f z₁ = deriv f c * (z₂ - z₁) := by
    rw [hmv, div_mul_cancel₀ _ (by linarith)]
  dsimp only [f] at hslope
  rw [hslope, hderiv_c]
  exact mul_le_mul_of_nonneg_right hbd (by linarith) |>.trans_eq (mul_comm _ _)

/-- Lipschitz bound in the first coordinate: for `1 ≤ z`, `2 * z ≤ v₁ ≤ v₂`,
`E(v₂, z) - E(v₁, z) ≤ (v₂ - v₁) * ln 2`. -/
lemma binEntropy_sub_v_le {z v₁ v₂ : ℝ} (hz : 1 ≤ z) (hv₁ : 2 * z ≤ v₁) (hv12 : v₁ ≤ v₂) :
    binEntropy v₂ z - binEntropy v₁ z ≤ (v₂ - v₁) * Real.log 2 := by
  rcases eq_or_lt_of_le hv12 with rfl | hlt
  · simp
  let f : ℝ → ℝ := fun v => binEntropy v z
  have hderiv : ∀ v ∈ Set.Icc v₁ v₂,
      HasDerivAt f (Real.log (v / (v - z))) v := by
    intro v hv
    have hv_pos : 0 < v := by linarith [hv.1]
    have hvz_pos : 0 < v - z := by linarith [hv.1]
    have h1 : HasDerivAt (fun x => x * Real.log x) (Real.log v + 1) v := by
      have := (hasDerivAt_id' v).mul (Real.hasDerivAt_log hv_pos.ne')
      convert this using 1; field_simp [hv_pos.ne']
    have h2 : HasDerivAt (fun x => (x - z) * Real.log (x - z)) (Real.log (v - z) + 1) v := by
      have hsub : HasDerivAt (fun x => x - z) 1 v := (hasDerivAt_id' v).sub_const z
      have hlog : HasDerivAt (fun x => Real.log (x - z)) ((v - z)⁻¹ * 1) v := by
        simpa [div_eq_mul_inv, mul_comm] using hsub.log hvz_pos.ne'
      have := hsub.mul hlog
      convert this using 1; field_simp [hvz_pos.ne']
    have h3 : HasDerivAt f ((Real.log v + 1) - 0 - (Real.log (v - z) + 1)) v :=
      (h1.sub (hasDerivAt_const v (z * Real.log z))).sub h2
    convert h3 using 1
    rw [Real.log_div hv_pos.ne' hvz_pos.ne']; ring
  have hcont : ContinuousOn f (Set.Icc v₁ v₂) := fun v hv => (hderiv v hv).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (Set.Ioo v₁ v₂) := fun v hv =>
    (hderiv v (Set.Ioo_subset_Icc_self hv)).differentiableAt.differentiableWithinAt
  obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope f hlt hcont hdiff
  have hc_icc : c ∈ Set.Icc v₁ v₂ := Set.Ioo_subset_Icc_self hc
  have hderiv_c : deriv f c = Real.log (c / (c - z)) := (hderiv c hc_icc).deriv
  have hbd : Real.log (c / (c - z)) ≤ Real.log 2 := by
    have hc_pos : 0 < c := by linarith [hc_icc.1]
    have hcz_pos : 0 < c - z := by linarith [hc_icc.1]
    refine Real.log_le_log (div_pos hc_pos hcz_pos) ?_
    rw [div_le_iff₀ hcz_pos]
    linarith [hc_icc.1]
  have hslope : f v₂ - f v₁ = deriv f c * (v₂ - v₁) := by
    rw [hmv, div_mul_cancel₀ _ (by linarith)]
  dsimp only [f] at hslope
  rw [hslope, hderiv_c]
  exact mul_le_mul_of_nonneg_right hbd (by linarith) |>.trans_eq (mul_comm _ _)

/-- Ratio comparison of binomial coefficients: for `j ≤ d ≤ d₀`,
`((d - j + 1) / (d₀ - j + 1))^j * C(d₀, j) ≤ C(d, j)`. -/
lemma choose_ratio_ge_pow {j d d₀ : ℕ} (hjd : j ≤ d) (hdd : d ≤ d₀) :
    (((d - j + 1 : ℕ) : ℝ) / ((d₀ - j + 1 : ℕ) : ℝ)) ^ j * (Nat.choose d₀ j : ℝ) ≤
      (Nat.choose d j : ℝ) := by
  have hprod : ∀ n : ℕ, n ≤ j →
      (((d - j + 1 : ℕ) : ℝ) / ((d₀ - j + 1 : ℕ) : ℝ)) ^ n * (Nat.choose d₀ n : ℝ) ≤
        (Nat.choose d n : ℝ) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have hih := ih (by omega)
      have hrel_d : (Nat.choose d (n + 1) : ℝ) * ((n + 1 : ℕ) : ℝ) =
          (Nat.choose d n : ℝ) * ((d - n : ℕ) : ℝ) := by exact_mod_cast Nat.choose_succ_right_eq d n
      have hrel_d0 : (Nat.choose d₀ (n + 1) : ℝ) * ((n + 1 : ℕ) : ℝ) =
          (Nat.choose d₀ n : ℝ) * ((d₀ - n : ℕ) : ℝ) := by exact_mod_cast Nat.choose_succ_right_eq d₀ n
      have hfac_le : ((d - j + 1 : ℕ) : ℝ) / ((d₀ - j + 1 : ℕ) : ℝ) ≤
          ((d - n : ℕ) : ℝ) / ((d₀ - n : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))]
        have h1 : ((d - j + 1 : ℕ) : ℝ) = (d : ℝ) - (j : ℝ) + 1 := by
          rw [Nat.cast_add, Nat.cast_sub hjd, Nat.cast_one]
        have h2 : ((d₀ - j + 1 : ℕ) : ℝ) = (d₀ : ℝ) - (j : ℝ) + 1 := by
          rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_one]
        have h3 : ((d - n : ℕ) : ℝ) = (d : ℝ) - (n : ℝ) := Nat.cast_sub (by omega)
        have h4 : ((d₀ - n : ℕ) : ℝ) = (d₀ : ℝ) - (n : ℝ) := Nat.cast_sub (by omega)
        rw [h1, h2, h3, h4]
        have hddR : (d : ℝ) ≤ (d₀ : ℝ) := by exact_mod_cast hdd
        have hnjR : (n : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hn
        nlinarith
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [← mul_le_mul_iff_left₀ hn1_pos]
      calc (((d - j + 1 : ℕ) : ℝ) / ((d₀ - j + 1 : ℕ) : ℝ)) ^ (n + 1) * (Nat.choose d₀ (n + 1) : ℝ) *
              ((n + 1 : ℕ) : ℝ)
          = ((((d - j + 1 : ℕ) : ℝ) / ((d₀ - j + 1 : ℕ) : ℝ)) ^ n * (Nat.choose d₀ n : ℝ)) *
              ((((d - j + 1 : ℕ) : ℝ) / ((d₀ - j + 1 : ℕ) : ℝ)) * ((d₀ - n : ℕ) : ℝ)) := by
              rw [pow_succ, mul_assoc, hrel_d0]; ring
        _ ≤ (Nat.choose d n : ℝ) * ((d - n : ℕ) : ℝ) := by
              have hstep : (((d - j + 1 : ℕ) : ℝ) / ((d₀ - j + 1 : ℕ) : ℝ)) * ((d₀ - n : ℕ) : ℝ) ≤
                  ((d - n : ℕ) : ℝ) := by
                have := mul_le_mul_of_nonneg_right hfac_le (Nat.cast_nonneg (d₀ - n))
                rwa [div_mul_cancel₀ _ (Nat.cast_pos.mpr (by omega : 0 < d₀ - n)).ne'] at this
              exact mul_le_mul hih hstep (by positivity) (Nat.cast_nonneg _)
        _ = (Nat.choose d (n + 1) : ℝ) * ((n + 1 : ℕ) : ℝ) := hrel_d.symm
  exact hprod j le_rfl

/-- Elementary bound `ln(1 - t) ≥ -2 * t` for `0 ≤ t ≤ 1/2`. -/
lemma log_one_sub_ge_neg_two_mul {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    -2 * t ≤ Real.log (1 - t) := by
  have h1t : 0 < 1 - t := by linarith
  have h1 : 1 - 1 / (1 - t) ≤ Real.log (1 - t) := by
    rw [one_div]; exact Real.one_sub_inv_le_log_of_pos h1t
  have h2 : -2 * t ≤ 1 - 1 / (1 - t) := by
    have : 1 - 1 / (1 - t) = -t / (1 - t) := by field_simp [h1t.ne']; ring
    rw [this, le_div_iff₀ h1t]
    nlinarith
  exact h2.trans h1

/-! ## Theorem 4(b): Uniform Single-Density Deletion Barrier -/

set_option maxHeartbeats 3200000 in
/-- **Theorem 4(b) (`thm:proj-deletion` part b)**:
Uniformly over all integers `p ≥ 2`, `1 ≤ k ≤ r/2`, and nonempty `W ⊆ V(G(r, k, p))`
as `N = choose r k → ∞`,
`(√2 - ε) T₂(N) - ln(N / |W|) ≤ ln(α(G[W]) α(G[W]ᶜ)) ≤ ln(Θ(G[W]) Θ(G[W]ᶜ))`. -/
theorem uniform_deletion_barrier :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ r k p : ℕ,
      2 ≤ p → 1 ≤ k → 2 * k ≤ r → N₀ ≤ Nat.choose r k →
      ∀ (W : Finset (JohnsonVertex r k)), W.Nonempty →
        let N := Nat.choose r k
        let GW := inducedSubgraph (modIntGraph r k p) W
        (Real.sqrt 2 - ε) * T2 N - Real.log ((N : ℝ) / (W.card : ℝ)) ≤
          Real.log ((indepNumber GW : ℝ) * (indepNumber GWᶜ : ℝ)) ∧
        (Real.sqrt 2 - ε) * T2 N - Real.log ((N : ℝ) / (W.card : ℝ)) ≤
          Real.log (shannonCapacity GW * shannonCapacity GWᶜ) := by
  intro ε hε
  -- Choose small δ ∈ (0, 1/8) such that √(2 * (1 - 2δ) * (1 - δ)) ≥ √2 - ε
  set δ := min (1 / 8 : ℝ) (ε / (4 * Real.sqrt 2))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le : δ ≤ 1 / 8 := min_le_left _ _
  have hδ_eps : 4 * Real.sqrt 2 * δ ≤ ε := by
    have : δ ≤ ε / (4 * Real.sqrt 2) := min_le_right _ _
    have h4 : (0 : ℝ) < 4 * Real.sqrt 2 := by positivity
    exact (le_div_iff₀' h4).mp this
  have hsqrt_gap : Real.sqrt 2 - ε ≤ Real.sqrt (2 * (1 - 2 * δ) * (1 - δ)) := by
    by_cases hneg : Real.sqrt 2 - ε ≤ 0
    · exact hneg.trans (Real.sqrt_nonneg _)
    · push_neg at hneg
      rw [← Real.sqrt_sq hneg.le]
      refine Real.sqrt_le_sqrt ?_
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      -- (√2 - ε)^2 = 2 - 2√2 ε + ε^2 ≤ 2 - 2√2 ε + ... wait: if ε ≤ √2, then
      -- (√2 - ε)^2 ≤ 2 - √2 ε ≤ 2 - 8 δ ≤ 2 * (1 - 3δ + 2δ^2) = 2(1 - 2δ)(1 - δ)!
      nlinarith [hsq, hδ_eps, Real.sqrt_nonneg 2]
  -- Asymptotic thresholds on S = ln N → ∞
  have hevS : ∀ᶠ S : ℝ in Filter.atTop,
      100 ≤ S ∧
      -- (1) S ≥ 60 * T2(e^S) (kills k < p and m = 1)
      60 * Real.sqrt (S * Real.log S) ≤ S ∧
      -- (2) p ≥ (1/60) * √(S / log S) ≥ 2 / δ (gives (p-1)/p ≥ 1 - δ/2 and 1/m ≤ δ/8)
      2 / δ ≤ (1 / 60) * Real.sqrt (S / Real.log S) ∧
      -- (3) log(√S / (480 * (log S)^(3/2))) ≥ (1/2 - δ/2) * log S
      (1 / 2 - δ / 2) * Real.log S ≤ Real.log (Real.sqrt S / (480 * (Real.log S) ^ ((3 : ℝ) / 2))) ∧
      -- (4) log(2 * 289 * S * log S) ≤ 5 * log S (so log r ≤ 705 * log S)
      Real.log (578 * S * Real.log S) ≤ 5 * Real.log S ∧
      -- (5) w bounds: log((1/60) * √(S / log S)) / log 2 ≥ (1/4) * log S and
      --     log(17 * √(S * log S) + 2) / log 2 + 2 ≤ 2 * log S
      (1 / 4) * Real.log S ≤ Real.log ((1 / 60) * Real.sqrt (S / Real.log S)) / Real.log 2 ∧
      Real.log (17 * Real.sqrt (S * Real.log S) + 2) / Real.log 2 + 2 ≤ 2 * Real.log S ∧
      -- (6) B error terms: 50000 * √(S * log S) * log S ≤ (δ / 2) * S and 12 / (Real.log 2 * Real.log S) ≤ δ / 2
      50000 * Real.sqrt (S * Real.log S) * Real.log S ≤ (δ / 2) * S ∧
      12 / (Real.log 2 * Real.log S) ≤ δ / 2 := by
    have hlog_div : Filter.Tendsto (fun S : ℝ => Real.log S / S) Filter.atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hlog3_div : Filter.Tendsto (fun S : ℝ => (Real.log S) ^ 3 / S) Filter.atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero
    have h1 : ∀ᶠ S : ℝ in Filter.atTop, (100 : ℝ) ≤ S := Filter.eventually_ge_atTop 100
    have h2 : ∀ᶠ S : ℝ in Filter.atTop, 60 * Real.sqrt (S * Real.log S) ≤ S := by
      filter_upwards [hlog_div.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3600)),
        Filter.eventually_ge_atTop (10 : ℝ)] with S hlt hS
      have hlog_nn : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
      have hsq : 3600 * (S * Real.log S) ≤ S ^ 2 := by
        have hlt' : Real.log S < S / 3600 := by
          have := (div_lt_iff₀ (by linarith : (0 : ℝ) < S)).mp hlt; linarith
        nlinarith
      calc 60 * Real.sqrt (S * Real.log S)
          = Real.sqrt (60 ^ 2) * Real.sqrt (S * Real.log S) := by rw [Real.sqrt_sq (by norm_num)]
        _ = Real.sqrt (3600 * (S * Real.log S)) := by rw [← Real.sqrt_mul (by norm_num)]; norm_num
        _ ≤ Real.sqrt (S ^ 2) := Real.sqrt_le_sqrt hsq
        _ = S := Real.sqrt_sq (by linarith)
    have h3 : ∀ᶠ S : ℝ in Filter.atTop, 2 / δ ≤ (1 / 60) * Real.sqrt (S / Real.log S) := by
      have hpos : 0 < δ ^ 2 / 14400 := by positivity
      filter_upwards [hlog_div.eventually (gt_mem_nhds hpos),
        Filter.eventually_ge_atTop (10 : ℝ)] with S hlt hS
      have hlog_pos : 0 < Real.log S := Real.log_pos (by linarith)
      have hsq : (120 / δ) ^ 2 ≤ S / Real.log S := by
        rw [le_div_iff₀ hlog_pos]
        have hlt' : Real.log S < (δ ^ 2 / 14400) * S := (div_lt_iff₀ (by linarith)).mp hlt
        have h1 : (120 / δ) ^ 2 * (δ ^ 2 / 14400) = 1 := by field_simp [hδ_pos.ne']; norm_num
        nlinarith [mul_le_mul_of_nonneg_left hlt'.le (sq_nonneg (120 / δ))]
      have hsq' : 120 / δ ≤ Real.sqrt (S / Real.log S) := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 120 / δ)]
        exact Real.sqrt_le_sqrt hsq
      have : 2 / δ = (1 / 60) * (120 / δ) := by ring
      linarith
    have h4 : ∀ᶠ S : ℝ in Filter.atTop,
        (1 / 2 - δ / 2) * Real.log S ≤ Real.log (Real.sqrt S / (480 * (Real.log S) ^ ((3 : ℝ) / 2))) := by
      have hll : Filter.Tendsto (fun S : ℝ => Real.log (Real.log S) / Real.log S) Filter.atTop (nhds 0) :=
        hlog_div.comp Real.tendsto_log_atTop
      have hinv : Filter.Tendsto (fun S : ℝ => Real.log 480 / Real.log S) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
      filter_upwards [hll.eventually (gt_mem_nhds (by positivity : 0 < δ / 6)),
        hinv.eventually (gt_mem_nhds (by positivity : 0 < δ / 4)),
        Filter.eventually_ge_atTop (10 : ℝ)] with S h1' h2' hS
      have hS_pos : 0 < S := by linarith
      have hlog_pos : 0 < Real.log S := Real.log_pos (by linarith)
      rw [Real.log_div (Real.sqrt_pos.mpr hS_pos).ne' (by positivity),
        Real.log_sqrt hS_pos.le,
        Real.log_mul (by norm_num) (by positivity),
        Real.log_rpow hlog_pos]
      have ha : Real.log (Real.log S) < (δ / 6) * Real.log S := (div_lt_iff₀ hlog_pos).mp h1'
      have hb : Real.log 480 < (δ / 4) * Real.log S := (div_lt_iff₀ hlog_pos).mp h2'
      linarith
    have h5 : ∀ᶠ S : ℝ in Filter.atTop, Real.log (578 * S * Real.log S) ≤ 5 * Real.log S := by
      filter_upwards [Filter.eventually_ge_atTop (1000 : ℝ)] with S hS
      have hS_pos : 0 < S := by linarith
      have hlog_pos : 0 < Real.log S := Real.log_pos (by linarith)
      have hlog_le : Real.log S ≤ S := (Real.log_le_sub_one_of_pos hS_pos).trans (by linarith)
      have h578 : 578 * S * Real.log S ≤ S ^ 5 := by
        have h1 : 578 * S * Real.log S ≤ 578 * S ^ 2 := by nlinarith
        have h2 : (578 : ℝ) ≤ S ^ 3 := by nlinarith
        nlinarith [sq_nonneg S]
      calc Real.log (578 * S * Real.log S) ≤ Real.log (S ^ 5) := Real.log_le_log (by positivity) h578
        _ = 5 * Real.log S := by rw [Real.log_pow]; norm_num
    have h6 : ∀ᶠ S : ℝ in Filter.atTop,
        (1 / 4) * Real.log S ≤ Real.log ((1 / 60) * Real.sqrt (S / Real.log S)) / Real.log 2 := by
      have hll : Filter.Tendsto (fun S : ℝ => Real.log (Real.log S) / Real.log S) Filter.atTop (nhds 0) :=
        hlog_div.comp Real.tendsto_log_atTop
      have hinv : Filter.Tendsto (fun S : ℝ => Real.log 60 / Real.log S) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
      filter_upwards [hll.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10)),
        hinv.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10)),
        Filter.eventually_ge_atTop (10 : ℝ)] with S h1' h2' hS
      have hS_pos : 0 < S := by linarith
      have hlog_pos : 0 < Real.log S := Real.log_pos (by linarith)
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlog2_le : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
      rw [le_div_iff₀ hlog2_pos]
      rw [Real.log_mul (by norm_num) (Real.sqrt_pos.mpr (div_pos hS_pos hlog_pos)).ne',
        Real.log_sqrt (div_pos hS_pos hlog_pos).le,
        Real.log_div hS_pos.ne' hlog_pos.ne', show (1 / 60 : ℝ) = (60 : ℝ)⁻¹ by norm_num, Real.log_inv]
      have ha : Real.log (Real.log S) < (1 / 10) * Real.log S := (div_lt_iff₀ hlog_pos).mp h1'
      have hb : Real.log 60 < (1 / 10) * Real.log S := (div_lt_iff₀ hlog_pos).mp h2'
      nlinarith
    have h7 : ∀ᶠ S : ℝ in Filter.atTop,
        Real.log (17 * Real.sqrt (S * Real.log S) + 2) / Real.log 2 + 2 ≤ 2 * Real.log S := by
      have hlog_c : Filter.Tendsto (fun S : ℝ => Real.log ((36 : ℝ) ^ 4) / Real.log S) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
      have h1_c : Filter.Tendsto (fun S : ℝ => (1 : ℝ) / Real.log S) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
      filter_upwards [Filter.eventually_ge_atTop (10000 : ℝ),
        hlog_c.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
        h1_c.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))] with S hS hc1 hc2
      have hS_pos : 0 < S := by linarith
      have hlog_pos : 0 < Real.log S := Real.log_pos (by linarith)
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have : Real.exp (1 / 2) ≤ 2 := by
          have h1 := Real.exp_one_lt_d9
          have h2 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
            rw [← Real.exp_nat_mul]; norm_num
          nlinarith [Real.exp_pos (1 / 2)]
        calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2)) := (Real.log_exp _).symm
          _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) this
      have hlog2_le : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
      have hlog_sqrt : Real.log S ≤ 2 * Real.sqrt S := by
        have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hS_pos)
        rw [Real.log_sqrt hS_pos.le] at h; linarith
      have harg2 : (17 * Real.sqrt (S * Real.log S) + 2) ^ 4 ≤ (36 : ℝ) ^ 4 * S ^ 3 := by
        have h1' : Real.sqrt (S * Real.log S) ≤ 2 * S ^ ((3 : ℝ) / 4) := by
          have h2' : S * Real.log S ≤ 4 * (S ^ ((3 : ℝ) / 4)) ^ 2 := by
            have hpow : (S ^ ((3 : ℝ) / 4)) ^ 2 = S * Real.sqrt S := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hS_pos.le,
                ← Real.rpow_one_add' hS_pos.le (by norm_num)]
              norm_num
            rw [hpow]; nlinarith
          calc Real.sqrt (S * Real.log S) ≤ Real.sqrt (4 * (S ^ ((3 : ℝ) / 4)) ^ 2) := Real.sqrt_le_sqrt h2'
            _ = 2 * S ^ ((3 : ℝ) / 4) := by
                rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]; norm_num
        have hS34 : (1 : ℝ) ≤ S ^ ((3 : ℝ) / 4) := Real.one_le_rpow (by linarith) (by norm_num)
        have h36 : 17 * Real.sqrt (S * Real.log S) + 2 ≤ 36 * S ^ ((3 : ℝ) / 4) := by linarith
        calc (17 * Real.sqrt (S * Real.log S) + 2) ^ 4
            ≤ (36 * S ^ ((3 : ℝ) / 4)) ^ 4 := pow_le_pow_left₀ (by positivity) h36 4
          _ = (36 : ℝ) ^ 4 * (S ^ ((3 : ℝ) / 4)) ^ 4 := mul_pow _ _ _
          _ = (36 : ℝ) ^ 4 * S ^ 3 := by
              congr 1; rw [← Real.rpow_natCast, ← Real.rpow_mul hS_pos.le]; norm_num
      have hlog4 : 4 * Real.log (17 * Real.sqrt (S * Real.log S) + 2) ≤ Real.log ((36 : ℝ) ^ 4) + 3 * Real.log S := by
        have h := Real.log_le_log (by positivity) harg2
        rw [Real.log_pow (17 * Real.sqrt (S * Real.log S) + 2) 4,
          Real.log_mul (by norm_num) (by positivity), Real.log_pow S 3] at h
        push_cast at h; linarith
      have hc1' : Real.log ((36 : ℝ) ^ 4) < (1 / 2) * Real.log S := (div_lt_iff₀ hlog_pos).mp hc1
      have hc2' : (16 : ℝ) < Real.log S := by
        have := (div_lt_iff₀ hlog_pos).mp hc2; linarith
      have hlog_le78 : Real.log (17 * Real.sqrt (S * Real.log S) + 2) ≤ (7 / 8) * Real.log S := by
        norm_num at hlog4 hc1'; linarith only [hlog4, hc1']
      have h2log2_le : 2 * Real.log 2 ≤ (1 / 8) * Real.log S := by linarith
      have hnum : Real.log (17 * Real.sqrt (S * Real.log S) + 2) + 2 * Real.log 2 ≤ 2 * Real.log S * Real.log 2 := by
        have : Real.log S ≤ 2 * Real.log S * Real.log 2 := by nlinarith [hlog2_ge, hlog_pos]
        linarith
      have hdiv : Real.log (17 * Real.sqrt (S * Real.log S) + 2) / Real.log 2 + 2 =
          (Real.log (17 * Real.sqrt (S * Real.log S) + 2) + 2 * Real.log 2) / Real.log 2 := by
        field_simp [hlog2_pos.ne']
      rw [hdiv, div_le_iff₀ hlog2_pos]
      exact hnum
    have h8 : ∀ᶠ S : ℝ in Filter.atTop,
        50000 * Real.sqrt (S * Real.log S) * Real.log S ≤ (δ / 2) * S := by
      filter_upwards [hlog3_div.eventually (gt_mem_nhds (by positivity : 0 < (δ / 100000) ^ 2)),
        Filter.eventually_ge_atTop (10 : ℝ)] with S hlt hS
      have hS_pos : 0 < S := by linarith
      have hlog_pos : 0 < Real.log S := Real.log_pos (by linarith)
      have hlt' : (Real.log S) ^ 3 < (δ / 100000) ^ 2 * S := (div_lt_iff₀ hS_pos).mp hlt
      have hsq : (50000 * Real.sqrt (S * Real.log S) * Real.log S) ^ 2 ≤ ((δ / 2) * S) ^ 2 := by
        have h1' : Real.sqrt (S * Real.log S) ^ 2 = S * Real.log S := Real.sq_sqrt (by positivity)
        calc (50000 * Real.sqrt (S * Real.log S) * Real.log S) ^ 2
            = 50000 ^ 2 * (Real.sqrt (S * Real.log S) ^ 2) * (Real.log S) ^ 2 := by ring
          _ = 50000 ^ 2 * S * (Real.log S) ^ 3 := by rw [h1']; ring
          _ ≤ 50000 ^ 2 * S * ((δ / 100000) ^ 2 * S) := by nlinarith
          _ = ((δ / 2) * S) ^ 2 := by ring
      exact le_of_sq_le_sq hsq (by positivity)
    have h9 : ∀ᶠ S : ℝ in Filter.atTop, 12 / (Real.log 2 * Real.log S) ≤ δ / 2 := by
      have ht : Filter.Tendsto (fun S : ℝ => 12 / (Real.log 2 * Real.log S)) Filter.atTop (nhds 0) := by
        simpa [div_mul_eq_div_div] using
          (tendsto_const_nhds (x := 12 / Real.log 2)).div_atTop Real.tendsto_log_atTop
      filter_upwards [ht.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < δ / 2))] with S hS using hS.le
    filter_upwards [h1, h2, h3, h4, h5, h6, h7, h8, h9] with S a1 a2 a3 a4 a5 a6 a7 a8 a9
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩
  -- Unpack hevS
  rw [Filter.eventually_atTop] at hevS
  obtain ⟨S₀, hS₀⟩ := hevS
  refine ⟨Nat.ceil (Real.exp (max S₀ 100)) + 1, fun r k p hp hk hr hN W hW => ?_⟩
  intro N GW
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hW_pos : (0 : ℝ) < W.card := Nat.cast_pos.mpr hW.card_pos
  have hS_ge : max S₀ 100 ≤ Real.log (N : ℝ) := by
    have hexp : Real.exp (max S₀ 100) ≤ (N : ℝ) := by
      have h1 : (Nat.ceil (Real.exp (max S₀ 100)) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : Nat.ceil (Real.exp (max S₀ 100)) ≤ N)
      exact (Nat.le_ceil _).trans h1
    rw [← Real.log_exp (max S₀ 100)]
    exact Real.log_le_log (Real.exp_pos _) hexp
  set S : ℝ := Real.log (N : ℝ)
  obtain ⟨hS100, hS_T2, hp_lb_thr, hA_log_thr, hlogr_thr, hw_lb_thr, hw_ub_thr, hB_err1, hB_err2⟩ :=
    hS₀ S (le_trans (le_max_left _ _) hS_ge)
  have hS_pos : 0 < S := by linarith
  have hlogS_pos : 0 < Real.log S := Real.log_pos (by linarith)
  have hT2_eq : T2 N = Real.sqrt (S * Real.log S) := rfl
  -- It suffices to prove the α bound, since α ≤ Θ for both GW and GWᶜ
  suffices halpha : (Real.sqrt 2 - ε) * T2 N - Real.log ((N : ℝ) / (W.card : ℝ)) ≤
      Real.log ((indepNumber GW : ℝ) * (indepNumber GWᶜ : ℝ)) by
    refine ⟨halpha, halpha.trans ?_⟩
    have ha1 : (1 : ℝ) ≤ indepNumber GW := by
      haveI : Nonempty { v : JohnsonVertex r k // v ∈ W } := ⟨⟨hW.choose, hW.choose_spec⟩⟩
      exact_mod_cast one_le_indepNumber GW
    have ha2 : (1 : ℝ) ≤ indepNumber GWᶜ := by
      haveI : Nonempty { v : JohnsonVertex r k // v ∈ W } := ⟨⟨hW.choose, hW.choose_spec⟩⟩
      exact_mod_cast one_le_indepNumber GWᶜ
    exact Real.log_le_log (by positivity)
      (mul_le_mul (le_shannonCapacity GW) (le_shannonCapacity GWᶜ)
        (by positivity) (le_trans (by positivity) (le_shannonCapacity GW)))
  -- Case 1: p > k (G is edgeless)
  by_cases hpk : k < p
  · have hedgeless : ∀ u v : { x : JohnsonVertex r k // x ∈ W }, ¬ GW.Adj u v := by
      intro u v hadj
      change (modIntGraph r k p).Adj u.1 v.1 at hadj
      obtain ⟨hne, hmem⟩ := hadj
      have hdvd : p ∣ k - (u.1.1 ∩ v.1.1).card := (Finset.mem_filter.mp hmem).2
      have hlt : (u.1.1 ∩ v.1.1).card < k := by
        by_contra hge; push_neg at hge
        have hsub : u.1.1 ∩ v.1.1 ⊆ u.1.1 := Finset.inter_subset_left
        have heq1 : u.1.1 ∩ v.1.1 = u.1.1 := Finset.eq_of_subset_of_card_le hsub (by rw [u.1.2]; omega)
        have hsub2 : u.1.1 ∩ v.1.1 ⊆ v.1.1 := Finset.inter_subset_right
        have heq2 : u.1.1 ∩ v.1.1 = v.1.1 := Finset.eq_of_subset_of_card_le hsub2 (by rw [v.1.2]; omega)
        exact hne (Subtype.ext (heq1.symm.trans heq2))
      have hpos : 0 < k - (u.1.1 ∩ v.1.1).card := by omega
      have hle := Nat.le_of_dvd hpos hdvd
      omega
    have ha_ge : W.card ≤ indepNumber GW := by
      have hindep : IsIndepSet GW Finset.univ := fun u _ v _ hadj => hedgeless u v hadj
      simpa using card_le_indepNumber hindep
    have hac_ge : 1 ≤ indepNumber GWᶜ := by
      haveI : Nonempty { v : JohnsonVertex r k // v ∈ W } := ⟨⟨hW.choose, hW.choose_spec⟩⟩
      exact one_le_indepNumber GWᶜ
    have hprod_ge : (W.card : ℝ) ≤ (indepNumber GW : ℝ) * (indepNumber GWᶜ : ℝ) := by
      have h1 : (W.card : ℝ) ≤ (indepNumber GW : ℝ) := by exact_mod_cast ha_ge
      have h2 : (1 : ℝ) ≤ (indepNumber GWᶜ : ℝ) := by exact_mod_cast hac_ge
      nlinarith
    have hlog_ge : S - Real.log ((N : ℝ) / (W.card : ℝ)) ≤
        Real.log ((indepNumber GW : ℝ) * (indepNumber GWᶜ : ℝ)) := by
      rw [Real.log_div hN_pos.ne' hW_pos.ne']
      calc S - (Real.log (N : ℝ) - Real.log (W.card : ℝ)) = Real.log (W.card : ℝ) := by ring
        _ ≤ Real.log ((indepNumber GW : ℝ) * (indepNumber GWᶜ : ℝ)) := Real.log_le_log hW_pos hprod_ge
    have hsqrt2_lt : Real.sqrt 2 - ε ≤ 60 := by
      have : Real.sqrt 2 ≤ 2 := by rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
      linarith
    have hT2_le : (Real.sqrt 2 - ε) * T2 N ≤ S := by
      rw [hT2_eq]; nlinarith [Real.sqrt_nonneg (S * Real.log S)]
    linarith
  -- Case 2: p ≤ k
  push_neg at hpk
  set m := k / p
  have hm1 : 1 ≤ m := Nat.div_pos hpk (by omega)
  set a := p - 1
  set w := max 2 (Nat.clog 2 (m + 2))
  have hw2 : 2 ≤ w := le_max_left _ _
  set u := (r - k) / w
  have hu_le : u ≤ r - k := Nat.div_le_self _ _
  have hproj := projective_clique_union_deletion r k p u 0 hp hpk hr (by omega) (by omega)
    (fun h => absurd h (lt_irrefl 0)) W hW
  simp only [zero_mul, Nat.sub_zero, pow_zero, mul_one] at hproj
  set j := (k - a) / p
  set d := j + (r - k - u) / p
  have hchA_pos : (0 : ℝ) < (Nat.choose (a + u) a : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right a u))
  have hchB_pos : (0 : ℝ) < (Nat.choose d j : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right j _))
  set A := Real.log (Nat.choose (a + u) a : ℝ)
  set B := Real.log (Nat.choose d j : ℝ)
  have hAB_to_alpha : A + B - Real.log ((N : ℝ) / (W.card : ℝ)) ≤
      Real.log ((indepNumber GW : ℝ) * (indepNumber GWᶜ : ℝ)) := by
    have hlog := Real.log_le_log (by positivity) hproj
    rw [Real.log_mul (by positivity) hchB_pos.ne', Real.log_mul (by positivity) hchA_pos.ne',
      Real.log_div hW_pos.ne' hN_pos.ne'] at hlog
    rw [Real.log_div hN_pos.ne' hW_pos.ne']
    dsimp only [A, B]; linarith
  -- Suffices to show (√2 - ε) * T2(N) ≤ A + B
  suffices hAB : (Real.sqrt 2 - ε) * T2 N ≤ A + B by linarith
  -- If √2 * T2(N) ≤ A + B we are immediately done
  by_cases hbig : Real.sqrt 2 * T2 N ≤ A + B
  · have : 0 ≤ T2 N := Real.sqrt_nonneg _
    nlinarith
  push_neg at hbig
  -- Now A + B < √2 * T2(N). Run the Appendix C-B entropy-proxy estimate!
  set h : ℝ := (r : ℝ) / (k : ℝ)
  have hh2 : 2 ≤ h := by
    dsimp only [h]; rw [le_div_iff₀ (Nat.cast_pos.mpr (by omega))]; exact_mod_cast hr
  set x : ℝ := Real.log h
  have hx_ge : Real.log 2 ≤ x := Real.log_le_log (by norm_num) hh2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have : Real.exp (1 / 2) ≤ 2 := by
      have h1 := Real.exp_one_lt_d9
      have h2 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      nlinarith [Real.exp_pos (1 / 2)]
    calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2)) := (Real.log_exp _).symm
      _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) this
  have hx_pos : 0 < x := lt_of_lt_of_le hlog2_pos hx_ge
  -- Basic bounds on k vs p*m and S vs p*m*x
  have hpm_le_k : p * m ≤ k := Nat.mul_div_le k p
  have hk_lt_pm1 : k < p * (m + 1) := by
    rw [Nat.mul_add, mul_one]; exact Nat.lt_mul_div_succ k (by omega)
  have hk_le_2pm : k ≤ 2 * p * m := by nlinarith
  have hS_le_5pmx : S ≤ 5 * (p : ℝ) * (m : ℝ) * x := by
    have hch_ub := choose_le_exp_mul_div_pow r k hk (by omega)
    have hlog_ub : S ≤ (k : ℝ) * (1 + x) := by
      have h1 := Real.log_le_log hN_pos hch_ub
      rw [Real.log_pow, Real.log_div (mul_pos (Real.exp_pos 1) (Nat.cast_pos.mpr (by omega))).ne'
        (Nat.cast_pos.mpr (by omega)).ne',
        Real.log_mul (Real.exp_pos 1).ne' (Nat.cast_pos.mpr (by omega)).ne', Real.log_exp] at h1
      have hx_eq : x = Real.log (r : ℝ) - Real.log (k : ℝ) := by
        dsimp only [x, h]
        exact Real.log_div (Nat.cast_pos.mpr (by omega)).ne' (Nat.cast_pos.mpr (by omega)).ne'
      rw [hx_eq]; linarith
    have hkR : (k : ℝ) ≤ 2 * (p : ℝ) * (m : ℝ) := by exact_mod_cast hk_le_2pm
    have hlog2_ge23 : (2 / 3 : ℝ) ≤ Real.log 2 := by
      have h1 : Real.exp (2 / 3) ^ 3 = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
      have h2 : Real.exp 2 < 8 := by
        have := Real.exp_one_lt_d9
        have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos 1]
      have h3 : Real.exp (2 / 3) ≤ 2 := by
        by_contra hc; push_neg at hc
        have : (2 : ℝ) ^ 3 < Real.exp (2 / 3) ^ 3 := pow_lt_pow_left₀ hc (by norm_num) (by norm_num)
        norm_num at this; linarith
      calc (2 / 3 : ℝ) = Real.log (Real.exp (2 / 3)) := (Real.log_exp _).symm
        _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) h3
    have h1x' : 1 + x ≤ (5 / 2 : ℝ) * x := by linarith
    calc S ≤ (k : ℝ) * (1 + x) := hlog_ub
      _ ≤ (2 * (p : ℝ) * (m : ℝ)) * ((5 / 2 : ℝ) * x) :=
          mul_le_mul hkR h1x' (by positivity) (by positivity)
      _ = 5 * (p : ℝ) * (m : ℝ) * x := by ring
  have hS_ge_pmx : (p : ℝ) * (m : ℝ) * x ≤ S := by
    have hch_lb := pow_div_le_choose r k hk (by omega)
    have hlog_lb : (k : ℝ) * x ≤ S := by
      have h1 := Real.log_le_log (by positivity) hch_lb
      rw [Real.log_pow] at h1; exact h1
    have hpmR : (p : ℝ) * (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hpm_le_k
    nlinarith
  -- Bound w ≤ 2 * m and u ≥ (r - k) / (2 * w)
  have hw_le_2m : w ≤ 2 * m := by
    dsimp only [w]
    refine max_le (by omega) ?_
    rw [Nat.clog_le_iff_le_pow (by norm_num)]
    have hpow : ∀ n : ℕ, 1 ≤ n → n + 2 ≤ 2 ^ (2 * n) := by
      intro n hn; induction n with
      | zero => omega
      | succ n ih =>
        rcases n with _ | n'
        · norm_num
        · have h1 := ih (by omega)
          have : 2 ^ (2 * (n' + 1 + 1)) = 4 * 2 ^ (2 * (n' + 1)) := by rw [Nat.mul_add, pow_add]; ring
          omega
    exact hpow m hm1
  have hrk_ge_w : w ≤ r - k := by
    have : 2 * m ≤ p * m := Nat.mul_le_mul_right m hp
    omega
  have hu_ge_half : ((r - k : ℕ) : ℝ) / (2 * (w : ℝ)) ≤ (u : ℝ) := by
    have h1 : r - k < (u + 1) * w := by
      have := Nat.lt_mul_div_succ (r - k) (by omega : 0 < w); rw [mul_comm] at this; exact this
    have hu1 : 1 ≤ u := Nat.div_pos hrk_ge_w (by omega)
    have h2 : r - k ≤ 2 * u * w := by nlinarith
    rw [div_le_iff₀ (by positivity)]
    have h2R : ((r - k : ℕ) : ℝ) ≤ 2 * (u : ℝ) * (w : ℝ) := by exact_mod_cast h2
    linarith
  -- Lower bound on A: A ≥ p * x / 8
  have hA_lb_general : (p - 1 : ℝ) * Real.log (1 + (h - 1) * (m : ℝ) / (2 * (w : ℝ))) ≤ A := by
    have ha_pos : 0 < a := by omega
    have hch := pow_div_le_choose (a + u) a ha_pos (Nat.le_add_right a u)
    have hlog := Real.log_le_log (by positivity) hch
    rw [Real.log_pow] at hlog
    have haR : (a : ℝ) = (p : ℝ) - 1 := Nat.cast_sub (by omega)
    rw [haR] at hlog
    have hh1_nn : 0 ≤ h - 1 := by linarith [hh2]
    have harg_le : 1 + (h - 1) * (m : ℝ) / (2 * (w : ℝ)) ≤ ((a + u : ℕ) : ℝ) / ((p : ℝ) - 1) := by
      have hau : ((a + u : ℕ) : ℝ) / ((p : ℝ) - 1) = 1 + (u : ℝ) / ((p : ℝ) - 1) := by
        rw [Nat.cast_add, haR, add_div, div_self (by linarith [show (2 : ℝ) ≤ p by exact_mod_cast hp])]
      rw [hau]
      refine add_le_add le_rfl ?_
      have hrk_eq : ((r - k : ℕ) : ℝ) = (h - 1) * (k : ℝ) := by
        rw [Nat.cast_sub (by omega)]; dsimp only [h]
        field_simp [(Nat.cast_pos.mpr (by omega : 0 < k)).ne']
      have hpmR : (p : ℝ) * (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hpm_le_k
      have hp1 : (p : ℝ) - 1 ≤ (p : ℝ) := by linarith
      have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ p by exact_mod_cast hp]
      calc (h - 1) * (m : ℝ) / (2 * (w : ℝ))
          = (h - 1) * ((p : ℝ) * (m : ℝ)) / (2 * (w : ℝ) * (p : ℝ)) := by
              field_simp [(Nat.cast_pos.mpr (by omega : 0 < p)).ne']
        _ ≤ (h - 1) * (k : ℝ) / (2 * (w : ℝ) * (p : ℝ)) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpmR hh1_nn) (by positivity)
        _ = ((r - k : ℕ) : ℝ) / (2 * (w : ℝ)) / (p : ℝ) := by rw [hrk_eq]; ring
        _ ≤ (u : ℝ) / (p : ℝ) := div_le_div_of_nonneg_right hu_ge_half (Nat.cast_nonneg p)
        _ ≤ (u : ℝ) / ((p : ℝ) - 1) := div_le_div_of_nonneg_left (Nat.cast_nonneg u) hp1_pos hp1
    have harg_pos : 0 < 1 + (h - 1) * (m : ℝ) / (2 * (w : ℝ)) := by
      have : 0 ≤ (h - 1) * (m : ℝ) / (2 * (w : ℝ)) := div_nonneg (mul_nonneg hh1_nn (Nat.cast_nonneg m)) (by positivity)
      linarith
    exact (mul_le_mul_of_nonneg_left (Real.log_le_log harg_pos harg_le) (by linarith [show (2 : ℝ) ≤ p by exact_mod_cast hp])).trans hlog
  have hA_px8 : (p : ℝ) * x / 8 ≤ A := by
    have hmw : (1 / 4 : ℝ) * (h - 1) ≤ (h - 1) * (m : ℝ) / (2 * (w : ℝ)) := by
      have hwR : (w : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hw_le_2m
      rw [le_div_iff₀ (by positivity)]
      nlinarith [hh2]
    have hlog1 : (1 / 4 : ℝ) * x ≤ Real.log (1 + (h - 1) * (m : ℝ) / (2 * (w : ℝ))) :=
      (log_one_add_div_four_ge (by linarith)).trans (Real.log_le_log (by linarith) (by linarith))
    have hp_half : (p : ℝ) / 2 ≤ (p : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ p by exact_mod_cast hp]
    calc (p : ℝ) * x / 8 = ((p : ℝ) / 2) * ((1 / 4 : ℝ) * x) := by ring
      _ ≤ ((p : ℝ) - 1) * Real.log (1 + (h - 1) * (m : ℝ) / (2 * (w : ℝ))) :=
          mul_le_mul hp_half hlog1 (by positivity) (by linarith [show (2 : ℝ) ≤ p by exact_mod_cast hp])
      _ ≤ A := hA_lb_general
  have hB_nn : 0 ≤ B := Real.log_nonneg (by exact_mod_cast Nat.choose_pos (Nat.le_add_right j _))
  have hA_nn : 0 ≤ A := Real.log_nonneg (by exact_mod_cast Nat.choose_pos (Nat.le_add_right a u))
  -- Eliminate m = 1!
  have hm2 : 2 ≤ m := by
    by_contra hm1'
    have hm_eq : m = 1 := by omega
    have hS40 : S ≤ 40 * A := by
      rw [hm_eq] at hS_le_5pmx; push_cast at hS_le_5pmx; linarith
    have hsqrt2_le : Real.sqrt 2 ≤ 3 / 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]; exact Real.sqrt_le_sqrt (by norm_num)
    have : S < 60 * T2 N := by nlinarith [Real.sqrt_nonneg (S * Real.log S)]
    linarith [hS_T2, hT2_eq]
  -- Now m ≥ 2, so j ≥ m - 1 ≥ m / 2 and B ≥ m * x / 8
  have hj_bounds : m - 1 ≤ j ∧ j ≤ m := by
    dsimp only [j, m, a]
    constructor
    · have h1 : p * (k / p - 1) ≤ k - (p - 1) := by
        have := Nat.mul_div_le k p
        have : p * (k / p - 1) + p = p * (k / p) := by
          rw [Nat.mul_sub, mul_one]; exact Nat.sub_add_cancel (Nat.le_mul_of_pos_right p hm1)
        omega
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
    · exact Nat.div_le_div_right (Nat.sub_le k (p - 1))
  have hj_pos : 0 < j := by omega
  have hj_half : (m : ℝ) / 2 ≤ (j : ℝ) := by
    have : (m : ℝ) - 1 ≤ (j : ℝ) := by exact_mod_cast hj_bounds.1
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    linarith
  have hB_mx8 : (m : ℝ) * x / 8 ≤ B := by
    have hch := pow_div_le_choose d j hj_pos (Nat.le_add_right j _)
    have hlog := Real.log_le_log (by positivity) hch
    rw [Real.log_pow] at hlog
    -- Show d / j ≥ 1 + (h - 1) / 4
    have hu_le_half : 2 * u ≤ r - k := by
      have : u * w ≤ r - k := Nat.div_mul_le_self (r - k) w
      nlinarith [hw2]
    have hrku_ge : (r - k) / 2 ≤ r - k - u := by omega
    have hdj_ge : ((r - k : ℕ) : ℝ) / (4 * (p : ℝ)) ≤ ((d - j : ℕ) : ℝ) := by
      have h1 : d - j = (r - k - u) / p := Nat.add_sub_cancel_left j _
      rw [h1]
      have h2 : 1 ≤ (r - k - u) / p := by
        refine Nat.div_pos ?_ (by omega)
        have : 2 * p ≤ p * m := by nlinarith
        omega
      have h3 : r - k - u < ((r - k - u) / p + 1) * p := by
        have := Nat.lt_mul_div_succ (r - k - u) (by omega : 0 < p); rw [mul_comm] at this; exact this
      have h4 : r - k - u ≤ 2 * ((r - k - u) / p) * p := by nlinarith
      have h5 : r - k ≤ 4 * ((r - k - u) / p) * p := by
        have h2u : r - k ≤ 2 * (r - k - u) := by omega
        linarith
      rw [div_le_iff₀ (by positivity)]
      have h5R : ((r - k : ℕ) : ℝ) ≤ 4 * (((r - k - u) / p : ℕ) : ℝ) * (p : ℝ) := by exact_mod_cast h5
      linarith
    have hdj_rat : 1 + (h - 1) / 4 ≤ (d : ℝ) / (j : ℝ) := by
      have hd_eq : (d : ℝ) / (j : ℝ) = 1 + ((d - j : ℕ) : ℝ) / (j : ℝ) := by
        have : (d : ℝ) = (j : ℝ) + ((d - j : ℕ) : ℝ) := by
          rw [Nat.cast_sub (Nat.le_add_right j _)]; ring
        rw [this, add_div, div_self (Nat.cast_pos.mpr hj_pos).ne']
      rw [hd_eq]
      refine add_le_add le_rfl ?_
      have hrk_eq : ((r - k : ℕ) : ℝ) = (h - 1) * (k : ℝ) := by
        rw [Nat.cast_sub (by omega)]; dsimp only [h]
        field_simp [(Nat.cast_pos.mpr (by omega : 0 < k)).ne']
      have hpmR : (p : ℝ) * (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hpm_le_k
      have hjmR : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast hj_bounds.2
      have hh1_nn : 0 ≤ h - 1 := by linarith [hh2]
      calc (h - 1) / 4 = (h - 1) * ((p : ℝ) * (m : ℝ)) / (4 * (p : ℝ) * (m : ℝ)) := by
              field_simp [(Nat.cast_pos.mpr (by omega : 0 < p)).ne', (Nat.cast_pos.mpr (by omega : 0 < m)).ne']
        _ ≤ (h - 1) * (k : ℝ) / (4 * (p : ℝ) * (m : ℝ)) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpmR hh1_nn) (by positivity)
        _ = ((r - k : ℕ) : ℝ) / (4 * (p : ℝ)) / (m : ℝ) := by rw [hrk_eq]; ring
        _ ≤ ((d - j : ℕ) : ℝ) / (m : ℝ) := div_le_div_of_nonneg_right hdj_ge (Nat.cast_nonneg m)
        _ ≤ ((d - j : ℕ) : ℝ) / (j : ℝ) := div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.mpr hj_pos) hjmR
    have hlog1 : (1 / 4 : ℝ) * x ≤ Real.log ((d : ℝ) / (j : ℝ)) :=
      (log_one_add_div_four_ge (by linarith)).trans (Real.log_le_log (by linarith) hdj_rat)
    calc (m : ℝ) * x / 8 = ((m : ℝ) / 2) * ((1 / 4 : ℝ) * x) := by ring
      _ ≤ (j : ℝ) * Real.log ((d : ℝ) / (j : ℝ)) := mul_le_mul hj_half hlog1 (by positivity) (Nat.cast_nonneg j)
      _ ≤ B := hlog
  -- Deduce quantitative bounds on p, m, x, log r, w from A + B < √2 * T2(N)
  have hsqrt2_le : Real.sqrt 2 ≤ 3 / 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]; exact Real.sqrt_le_sqrt (by norm_num)
  have hpx_ub : (p : ℝ) * x ≤ 12 * T2 N := by
    have hT2_nn : 0 ≤ T2 N := Real.sqrt_nonneg _
    nlinarith only [hA_px8, hB_nn, hbig, hsqrt2_le, hT2_nn]
  have hmx_ub : (m : ℝ) * x ≤ 12 * T2 N := by
    have hT2_nn : 0 ≤ T2 N := Real.sqrt_nonneg _
    nlinarith only [hB_mx8, hA_nn, hbig, hsqrt2_le, hT2_nn]
  have hlog2_ge23 : (2 / 3 : ℝ) ≤ Real.log 2 := by
    have h1 : Real.exp (2 / 3) ^ 3 = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
    have h2 : Real.exp 2 < 8 := by
      have he := Real.exp_one_lt_d9
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith only [he, hsq, Real.exp_pos 1]
    have h3 : Real.exp (2 / 3) ≤ 2 := by
      by_contra hc; push_neg at hc
      have hpow : (2 : ℝ) ^ 3 < Real.exp (2 / 3) ^ 3 := pow_lt_pow_left₀ hc (by norm_num) (by norm_num)
      norm_num at hpow; linarith only [h1, h2, hpow]
    calc (2 / 3 : ℝ) = Real.log (Real.exp (2 / 3)) := (Real.log_exp _).symm
      _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) h3
  have h8s2 : 8 * Real.sqrt 2 ≤ 17 * (2 / 3 : ℝ) := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq_le : (8 * Real.sqrt 2) ^ 2 ≤ (17 * (2 / 3 : ℝ)) ^ 2 := by
      rw [mul_pow, hsq]; norm_num
    exact le_of_sq_le_sq hsq_le (by norm_num)
  have hp_ub : (p : ℝ) ≤ 17 * T2 N := by
    have hpx' : (p : ℝ) * x ≤ 8 * Real.sqrt 2 * T2 N := by linarith only [hA_px8, hB_nn, hbig]
    have hx23 : (2 / 3 : ℝ) ≤ x := hlog2_ge23.trans hx_ge
    have hT2_nn : 0 ≤ T2 N := Real.sqrt_nonneg _
    nlinarith only [h8s2, hpx', hx23, hT2_nn, Nat.cast_nonneg (α := ℝ) p]
  have hm_ub : (m : ℝ) ≤ 17 * T2 N := by
    have hmx' : (m : ℝ) * x ≤ 8 * Real.sqrt 2 * T2 N := by linarith only [hB_mx8, hA_nn, hbig]
    have hx23 : (2 / 3 : ℝ) ≤ x := hlog2_ge23.trans hx_ge
    have hT2_nn : 0 ≤ T2 N := Real.sqrt_nonneg _
    nlinarith only [h8s2, hmx', hx23, hT2_nn, Nat.cast_nonneg (α := ℝ) m]
  have hp_lb : (1 / 60 : ℝ) * Real.sqrt (S / Real.log S) ≤ (p : ℝ) := by
    have h1 : S ≤ 60 * (p : ℝ) * T2 N := by
      calc S ≤ 5 * (p : ℝ) * ((m : ℝ) * x) := by linarith [hS_le_5pmx]
        _ ≤ 5 * (p : ℝ) * (12 * T2 N) := by nlinarith [show (0 : ℝ) ≤ p by positivity]
        _ = 60 * (p : ℝ) * T2 N := by ring
    have hT2_pos : 0 < T2 N := Real.sqrt_pos.mpr (mul_pos hS_pos hlogS_pos)
    have hrat : Real.sqrt (S / Real.log S) = S / T2 N := by
      rw [hT2_eq, Real.sqrt_div hS_pos.le, Real.sqrt_mul hS_pos.le]
      field_simp [(Real.sqrt_pos.mpr hS_pos).ne', (Real.sqrt_pos.mpr hlogS_pos).ne']
      rw [Real.sq_sqrt hS_pos.le]
    rw [hrat, mul_div_assoc', div_le_iff₀ hT2_pos]; linarith
  have hm_lb : (1 / 60 : ℝ) * Real.sqrt (S / Real.log S) ≤ (m : ℝ) := by
    have h1 : S ≤ 60 * (m : ℝ) * T2 N := by
      calc S ≤ 5 * (m : ℝ) * ((p : ℝ) * x) := by linarith [hS_le_5pmx]
        _ ≤ 5 * (m : ℝ) * (12 * T2 N) := by nlinarith [show (0 : ℝ) ≤ m by positivity]
        _ = 60 * (m : ℝ) * T2 N := by ring
    have hT2_pos : 0 < T2 N := Real.sqrt_pos.mpr (mul_pos hS_pos hlogS_pos)
    have hrat : Real.sqrt (S / Real.log S) = S / T2 N := by
      rw [hT2_eq, Real.sqrt_div hS_pos.le, Real.sqrt_mul hS_pos.le]
      field_simp [(Real.sqrt_pos.mpr hS_pos).ne', (Real.sqrt_pos.mpr hlogS_pos).ne']
      rw [Real.sq_sqrt hS_pos.le]
    rw [hrat, mul_div_assoc', div_le_iff₀ hT2_pos]; linarith
  have hx_ub : x ≤ 720 * Real.log S := by
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
    have hT2_pos : 0 < T2 N := Real.sqrt_pos.mpr (mul_pos hS_pos hlogS_pos)
    have h1 : (1 / 60 : ℝ) * Real.sqrt (S / Real.log S) * x ≤ 12 * T2 N :=
      (mul_le_mul_of_nonneg_right hp_lb hx_pos.le).trans hpx_ub
    have hrat : T2 N / Real.sqrt (S / Real.log S) = Real.log S := by
      rw [hT2_eq, Real.sqrt_mul hS_pos.le, Real.sqrt_div hS_pos.le]
      field_simp [(Real.sqrt_pos.mpr hS_pos).ne', (Real.sqrt_pos.mpr hlogS_pos).ne']
      rw [Real.sq_sqrt hlogS_pos.le]
    have hsq_pos : 0 < Real.sqrt (S / Real.log S) := Real.sqrt_pos.mpr (div_pos hS_pos hlogS_pos)
    have h2 : x ≤ 720 * (T2 N / Real.sqrt (S / Real.log S)) := by
      rw [mul_div_assoc', le_div_iff₀ hsq_pos]; linarith
    rwa [hrat] at h2
  have hlogr_ub : Real.log (r : ℝ) ≤ 725 * Real.log S := by
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
    have hr_eq : Real.log (r : ℝ) = x + Real.log (k : ℝ) := by
      dsimp only [x, h]; rw [Real.log_div hr_pos.ne' hk_pos.ne']; ring
    have hk_ub : (k : ℝ) ≤ 578 * S * Real.log S := by
      have hk2pm : (k : ℝ) ≤ 2 * (p : ℝ) * (m : ℝ) := by exact_mod_cast hk_le_2pm
      have hsq : T2 N ^ 2 = S * Real.log S := Real.sq_sqrt (by positivity)
      calc (k : ℝ) ≤ 2 * (p : ℝ) * (m : ℝ) := hk2pm
        _ ≤ 2 * (17 * T2 N) * (17 * T2 N) := by
            have := mul_le_mul hp_ub hm_ub (Nat.cast_nonneg m) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
            linarith only [this]
        _ = 578 * T2 N ^ 2 := by ring
        _ = 578 * S * Real.log S := by rw [hsq]; ring
    have hlogk : Real.log (k : ℝ) ≤ 5 * Real.log S :=
      (Real.log_le_log hk_pos hk_ub).trans hlogr_thr
    linarith
  -- Bounds on w: (1/4) * log S ≤ w ≤ 2 * log S
  have hw_lb : (1 / 4 : ℝ) * Real.log S ≤ (w : ℝ) := by
    have hpow : (m + 2 : ℝ) ≤ (2 : ℝ) ^ w := by
      have h1 : m + 2 ≤ 2 ^ Nat.clog 2 (m + 2) := Nat.le_pow_clog (by norm_num) (m + 2)
      have h2 : 2 ^ Nat.clog 2 (m + 2) ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
      exact_mod_cast h1.trans h2
    have hlog_le : Real.log (m : ℝ) ≤ (w : ℝ) * Real.log 2 := by
      have hm_le_m2 : (m : ℝ) ≤ (m : ℝ) + 2 := by linarith only
      have h1 := Real.log_le_log (Nat.cast_pos.mpr (by omega)) (hm_le_m2.trans hpow)
      rwa [Real.log_pow] at h1
    have h2 : Real.log ((1 / 60 : ℝ) * Real.sqrt (S / Real.log S)) / Real.log 2 ≤ (w : ℝ) := by
      rw [div_le_iff₀ hlog2_pos]
      exact (Real.log_le_log (by positivity) hm_lb).trans hlog_le
    exact hw_lb_thr.trans h2
  have hw_ub : (w : ℝ) ≤ 2 * Real.log S := by
    dsimp only [w]
    have h2le : (2 : ℝ) ≤ 2 * Real.log S := by
      have : (1 : ℝ) ≤ Real.log S := by
        have h1 : Real.exp 1 ≤ S := by linarith [Real.exp_one_lt_d9]
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log S := Real.log_le_log (Real.exp_pos 1) h1
      linarith
    have hclog_le : (Nat.clog 2 (m + 2) : ℝ) ≤ Real.log ((m : ℝ) + 2) / Real.log 2 + 1 := by
      set c := Nat.clog 2 (m + 2)
      by_cases hc0 : c = 0
      · simp only [hc0, Nat.cast_zero]
        have h1 : (1 : ℝ) ≤ (m : ℝ) + 2 := by linarith only [Nat.cast_nonneg (α := ℝ) m]
        have : 0 ≤ Real.log ((m : ℝ) + 2) / Real.log 2 :=
          div_nonneg (Real.log_nonneg h1) hlog2_pos.le
        linarith only [this]
      · have hlt : 2 ^ (c - 1) < m + 2 := Nat.pow_pred_clog_lt_self 2 (by omega : 1 < m + 2)
        have hltR : (2 : ℝ) ^ (c - 1) < (m : ℝ) + 2 := by exact_mod_cast hlt
        have hlog := Real.log_le_log (by positivity) hltR.le
        rw [Real.log_pow] at hlog
        have hc_sub : ((c - 1 : ℕ) : ℝ) = (c : ℝ) - 1 := Nat.cast_sub (by omega)
        rw [hc_sub] at hlog
        have : (c : ℝ) - 1 ≤ Real.log ((m : ℝ) + 2) / Real.log 2 :=
          (le_div_iff₀ hlog2_pos).mpr hlog
        linarith
    have hclog_ub : (Nat.clog 2 (m + 2) : ℝ) ≤ 2 * Real.log S := by
      have hm2_le : (m : ℝ) + 2 ≤ 17 * Real.sqrt (S * Real.log S) + 2 := by linarith [hm_ub, hT2_eq]
      have h1 : Real.log ((m : ℝ) + 2) / Real.log 2 + 1 ≤
          Real.log (17 * Real.sqrt (S * Real.log S) + 2) / Real.log 2 + 2 := by
        have := Real.log_le_log (by positivity) hm2_le
        have := div_le_div_of_nonneg_right this hlog2_pos.le
        linarith
      exact (hclog_le.trans h1).trans hw_ub_thr
    exact_mod_cast (show (max 2 (Nat.clog 2 (m + 2)) : ℝ) ≤ 2 * Real.log S by
      exact max_le h2le hclog_ub)
  -- Tighten A: A ≥ (1/2 - δ) * p * log S
  have hA_tight : (1 / 2 - δ) * (p : ℝ) * Real.log S ≤ A := by
    have harg_ge : Real.sqrt S / (480 * (Real.log S) ^ ((3 : ℝ) / 2)) ≤
        1 + (h - 1) * (m : ℝ) / (2 * (w : ℝ)) := by
      have h1 : Real.sqrt S / (480 * (Real.log S) ^ ((3 : ℝ) / 2)) =
          ((1 / 60 : ℝ) * Real.sqrt (S / Real.log S)) / (2 * (2 * Real.log S) * 2) := by
        rw [Real.sqrt_div hS_pos.le]
        have h32 : (Real.log S) ^ ((3 : ℝ) / 2) = Real.log S * Real.sqrt (Real.log S) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hlogS_pos.le (by norm_num)]; norm_num
        rw [h32]; ring
      have h2 : ((1 / 60 : ℝ) * Real.sqrt (S / Real.log S)) / (2 * (2 * Real.log S) * 2) ≤
          (h - 1) * (m : ℝ) / (2 * (w : ℝ)) := by
        have hh1 : (1 / 2 : ℝ) ≤ h - 1 := by linarith
        have hnum : (1 / 2 : ℝ) * ((1 / 60 : ℝ) * Real.sqrt (S / Real.log S)) ≤ (h - 1) * (m : ℝ) :=
          mul_le_mul hh1 hm_lb (by positivity) (by linarith)
        calc ((1 / 60 : ℝ) * Real.sqrt (S / Real.log S)) / (2 * (2 * Real.log S) * 2)
            = ((1 / 2 : ℝ) * ((1 / 60 : ℝ) * Real.sqrt (S / Real.log S))) / (2 * (2 * Real.log S)) := by ring
          _ ≤ ((h - 1) * (m : ℝ)) / (2 * (2 * Real.log S)) :=
              div_le_div_of_nonneg_right hnum (by positivity)
          _ ≤ ((h - 1) * (m : ℝ)) / (2 * (w : ℝ)) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      linarith
    have hlog_ge : (1 / 2 - δ / 2) * Real.log S ≤ Real.log (1 + (h - 1) * (m : ℝ) / (2 * (w : ℝ))) :=
      hA_log_thr.trans (Real.log_le_log (by positivity) harg_ge)
    have hp_fac : (1 - δ / 2) * (p : ℝ) ≤ (p : ℝ) - 1 := by
      have h1 : 2 / δ ≤ (p : ℝ) := hp_lb_thr.trans hp_lb
      have h2 : 2 ≤ (p : ℝ) * δ := (div_le_iff₀ hδ_pos).mp h1
      linarith only [h2]
    calc (1 / 2 - δ) * (p : ℝ) * Real.log S
        ≤ ((1 - δ / 2) * (p : ℝ)) * ((1 / 2 - δ / 2) * Real.log S) := by
          have : (1 / 2 - δ) ≤ (1 - δ / 2) * (1 / 2 - δ / 2) := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ (p : ℝ) * Real.log S)]
      _ ≤ ((p : ℝ) - 1) * Real.log (1 + (h - 1) * (m : ℝ) / (2 * (w : ℝ))) :=
          mul_le_mul hp_fac hlog_ge (by nlinarith) (by linarith [show (2 : ℝ) ≤ p by exact_mod_cast hp])
      _ ≤ A := hA_lb_general
  -- Tighten B: B ≥ (1 - δ) * S / p
  have hB_tight : (1 - δ) * S / (p : ℝ) ≤ B := by
    set d_star := m + (r - k) / p
    set d₀ := j + (r - k) / p
    have hd_star_le_r : d_star ≤ r := by
      have h1 : (r - k) / p ≤ r - k := Nat.div_le_self _ _
      have h2 : m ≤ k := Nat.div_le_self _ _
      omega
    have hm_lt_dstar : m < d_star := by
      have : m ≤ (r - k) / p := Nat.div_le_div_right (by omega)
      omega
    -- Step 1: log C(d₀, j) ≥ log C(d_star, m) - log r
    have hstep1 : Real.log (Nat.choose d_star m : ℝ) - Real.log (r : ℝ) ≤ Real.log (Nat.choose d₀ j : ℝ) := by
      rcases eq_or_lt_of_le hj_bounds.2 with hjeq | hjlt
      · have hd0 : d₀ = d_star := by dsimp only [d₀, d_star]; omega
        rw [hd0, hjeq]
        have : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ r))
        linarith
      · have hjeq : j = m - 1 := by omega
        have hd0 : d₀ = d_star - 1 := by dsimp only [d₀, d_star]; omega
        have hrel : d_star * Nat.choose (d_star - 1) (m - 1) = m * Nat.choose d_star m := by
          have := Nat.add_one_mul_choose_eq (d_star - 1) (m - 1)
          have h1 : d_star - 1 + 1 = d_star := by omega
          have h2 : m - 1 + 1 = m := by omega
          rw [h1, h2] at this; linarith
        have hch_ge : (Nat.choose d_star m : ℝ) ≤ (r : ℝ) * (Nat.choose d₀ j : ℝ) := by
          rw [hd0, hjeq]
          have h1 : (d_star : ℝ) * (Nat.choose (d_star - 1) (m - 1) : ℝ) =
              (m : ℝ) * (Nat.choose d_star m : ℝ) := by exact_mod_cast hrel
          have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
          have hdr : (d_star : ℝ) ≤ r := by exact_mod_cast hd_star_le_r
          nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.choose d_star m),
            Nat.cast_nonneg (α := ℝ) (Nat.choose (d_star - 1) (m - 1))]
        have hlog := Real.log_le_log (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) hch_ge
        rw [Real.log_mul (Nat.cast_pos.mpr (by omega)).ne' (Nat.cast_pos.mpr (Nat.choose_pos (by omega))).ne'] at hlog
        linarith
    -- Step 2: log C(d, j) ≥ log C(d₀, j) - 2 * m * (1/w + 1/m)
    have hstep2 : Real.log (Nat.choose d₀ j : ℝ) - 2 * (m : ℝ) * (1 / (w : ℝ) + 1 / (m : ℝ)) ≤ B := by
      have hdd0 : d ≤ d₀ := by
        dsimp only [d, d₀]; exact Nat.add_le_add_left (Nat.div_le_div_right (Nat.sub_le _ _)) j
      have hj_le_d : j ≤ d := Nat.le_add_right j _
      have hrat := choose_ratio_ge_pow hj_le_d hdd0
      have hd0_minus_d : ((d₀ - d : ℕ) : ℝ) ≤ (u : ℝ) / (p : ℝ) + 1 := by
        have h1 : d₀ - d = (r - k) / p - (r - k - u) / p := by dsimp only [d₀, d]; omega
        rw [h1]
        have h2 : (r - k) / p ≤ (r - k - u) / p + u / p + 1 := by
          have ha : p * ((r - k - u) / p) + (r - k - u) % p = r - k - u := Nat.div_add_mod _ _
          have hb : p * (u / p) + u % p = u := Nat.div_add_mod _ _
          have hc : (r - k - u) % p < p := Nat.mod_lt _ (by omega)
          have hd' : u % p < p := Nat.mod_lt _ (by omega)
          have hsub_add : r - k - u + u = r - k := Nat.sub_add_cancel hu_le
          have hsum' : r - k < p * ((r - k - u) / p + u / p + 2) := by
            rw [mul_add, mul_add]; linarith only [ha, hb, hc, hd', hsub_add]
          exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [mul_comm]; exact hsum'))
        have h2R : (((r - k) / p - (r - k - u) / p : ℕ) : ℝ) ≤ (u / p : ℕ) + 1 := by exact_mod_cast (by omega : (r - k) / p - (r - k - u) / p ≤ u / p + 1)
        have hu_div : ((u / p : ℕ) : ℝ) ≤ (u : ℝ) / (p : ℝ) := by
          rw [le_div_iff₀ (Nat.cast_pos.mpr (by omega))]; exact_mod_cast Nat.div_mul_le_self u p
        linarith
      have hden_ge : ((r - k : ℕ) : ℝ) / (p : ℝ) ≤ ((d₀ - j + 1 : ℕ) : ℝ) := by
        have h1 : d₀ - j + 1 = (r - k) / p + 1 := by dsimp only [d₀]; omega
        rw [h1, div_le_iff₀ (Nat.cast_pos.mpr (by omega))]
        have hlt := Nat.lt_mul_div_succ (r - k) (by omega : 0 < p)
        rw [mul_comm] at hlt
        exact_mod_cast le_of_lt hlt
      set t := ((d₀ - d : ℕ) : ℝ) / ((d₀ - j + 1 : ℕ) : ℝ)
      have ht_le : t ≤ 1 / (w : ℝ) + 1 / (m : ℝ) := by
        dsimp only [t]
        have hrk_pos : (0 : ℝ) < ((r - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
        calc ((d₀ - d : ℕ) : ℝ) / ((d₀ - j + 1 : ℕ) : ℝ)
            ≤ ((u : ℝ) / (p : ℝ) + 1) / (((r - k : ℕ) : ℝ) / (p : ℝ)) :=
              div_le_div₀ (by positivity) hd0_minus_d (div_pos hrk_pos hp_pos) hden_ge
          _ = (u : ℝ) / ((r - k : ℕ) : ℝ) + (p : ℝ) / ((r - k : ℕ) : ℝ) := by
              field_simp [hp_pos.ne', hrk_pos.ne']
          _ ≤ 1 / (w : ℝ) + 1 / (m : ℝ) := by
              refine add_le_add ?_ ?_
              · rw [div_le_div_iff₀ hrk_pos (Nat.cast_pos.mpr (by omega))]
                have : u * w ≤ r - k := Nat.div_mul_le_self _ _
                have : (u : ℝ) * (w : ℝ) ≤ ((r - k : ℕ) : ℝ) := by exact_mod_cast this
                linarith
              · rw [div_le_div_iff₀ hrk_pos (Nat.cast_pos.mpr (by omega))]
                have : p * m ≤ r - k := by omega
                have : (p : ℝ) * (m : ℝ) ≤ ((r - k : ℕ) : ℝ) := by exact_mod_cast this
                linarith
      have h1mt_eq : ((d - j + 1 : ℕ) : ℝ) / ((d₀ - j + 1 : ℕ) : ℝ) = 1 - t := by
        dsimp only [t]
        have hsub : ((d - j + 1 : ℕ) : ℝ) + ((d₀ - d : ℕ) : ℝ) = ((d₀ - j + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : d - j + 1 + (d₀ - d) = d₀ - j + 1)
        field_simp [(Nat.cast_pos.mpr (by omega : 0 < d₀ - j + 1)).ne']
        linarith
      have ht_le_half : t ≤ 1 / 2 := by
        have hw4 : (4 : ℝ) ≤ w := by
          have hm16 : (16 : ℝ) ≤ m := by
            have : 16 ≤ 2 / δ := by rw [le_div_iff₀ hδ_pos]; linarith only [hδ_le]
            exact this.trans (hp_lb_thr.trans hm_lb)
          have h16 : 16 ≤ m := by exact_mod_cast hm16
          have hc4 : 4 ≤ Nat.clog 2 (m + 2) := by
            by_contra hc
            have hle : Nat.clog 2 (m + 2) ≤ 3 := by omega
            have hpow := (Nat.le_pow_clog (by norm_num) (m + 2)).trans (Nat.pow_le_pow_right (by norm_num) hle)
            omega
          exact_mod_cast (hc4.trans (le_max_right 2 _))
        have hm4 : (4 : ℝ) ≤ m := by
          have : 4 ≤ 2 / δ := by rw [le_div_iff₀ hδ_pos]; linarith only [hδ_le]
          exact this.trans (hp_lb_thr.trans hm_lb)
        have h1 : 1 / (w : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hw4
        have h2 : 1 / (m : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hm4
        linarith only [ht_le, h1, h2]
      rw [h1mt_eq] at hrat
      have ht_nn : 0 ≤ t := by dsimp only [t]; positivity
      have h1mt_pos : 0 < 1 - t := by linarith only [ht_le_half]
      have hch_d0_pos : (0 : ℝ) < (Nat.choose d₀ j : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (hj_le_d.trans hdd0))
      have hlog := Real.log_le_log (mul_pos (pow_pos h1mt_pos j) hch_d0_pos) hrat
      rw [Real.log_mul (pow_pos h1mt_pos j).ne' hch_d0_pos.ne', Real.log_pow] at hlog
      have hlog1mt := log_one_sub_ge_neg_two_mul ht_nn ht_le_half
      have hjR : (j : ℝ) ≤ m := by exact_mod_cast hj_bounds.2
      have hjt : -2 * (m : ℝ) * (1 / (w : ℝ) + 1 / (m : ℝ)) ≤ (j : ℝ) * Real.log (1 - t) := by
        calc -2 * (m : ℝ) * (1 / (w : ℝ) + 1 / (m : ℝ))
            ≤ -2 * (m : ℝ) * t := by nlinarith only [ht_le, Nat.cast_nonneg (α := ℝ) m]
          _ ≤ -2 * (j : ℝ) * t := by nlinarith only [hjR, ht_nn]
          _ = (j : ℝ) * (-2 * t) := by ring
          _ ≤ (j : ℝ) * Real.log (1 - t) := mul_le_mul_of_nonneg_left hlog1mt (Nat.cast_nonneg j)
      dsimp only [B]; linarith only [hlog, hjt]
    -- Step 3: Entropy proxy log C(d_star, m) ≥ S / p - 3 * log r - 2
    have hstep3 : S / (p : ℝ) - 3 * Real.log (r : ℝ) - 2 ≤ Real.log (Nat.choose d_star m : ℝ) := by
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
      have hS_le_E : S ≤ binEntropy (r : ℝ) (k : ℝ) := log_choose_le_binEntropy (by omega) (by omega)
      have hE_hom : binEntropy ((r : ℝ) / (p : ℝ)) ((k : ℝ) / (p : ℝ)) = binEntropy (r : ℝ) (k : ℝ) / (p : ℝ) :=
        binEntropy_homog hp_pos (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (by omega : k < r))
      have hE_dstar : binEntropy (d_star : ℝ) (m : ℝ) - Real.log ((d_star : ℝ) + 1) ≤
          Real.log (Nat.choose d_star m : ℝ) :=
        binEntropy_sub_log_le_log_choose (by omega) hm_lt_dstar
      -- Compare E(r/p, k/p) to E(r/p, m) and then E(r/p, m) to E(d_star, m)
      have hm_le_kp : (m : ℝ) ≤ (k : ℝ) / (p : ℝ) := by
        rw [le_div_iff₀ hp_pos, mul_comm]; exact_mod_cast hpm_le_k
      have hkp_sub_m : (k : ℝ) / (p : ℝ) - (m : ℝ) ≤ 1 := by
        rw [sub_le_iff_le_add, div_le_iff₀ hp_pos]
        have : (k : ℝ) ≤ (p : ℝ) * ((m : ℝ) + 1) := by exact_mod_cast hk_lt_pm1.le
        linarith
      have h2kp : 2 * ((k : ℝ) / (p : ℝ)) ≤ (r : ℝ) / (p : ℝ) := by
        rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by exact_mod_cast hr) hp_pos.le
      have hdiff1 : binEntropy ((r : ℝ) / (p : ℝ)) ((k : ℝ) / (p : ℝ)) -
          binEntropy ((r : ℝ) / (p : ℝ)) (m : ℝ) ≤ Real.log (r : ℝ) := by
        have h1 := binEntropy_sub_z_le (by exact_mod_cast hm1) hm_le_kp h2kp
        have hlog_rp : Real.log ((r : ℝ) / (p : ℝ)) ≤ Real.log (r : ℝ) :=
          Real.log_le_log (div_pos (Nat.cast_pos.mpr (by omega)) hp_pos) (div_le_self (Nat.cast_nonneg r) (by exact_mod_cast (by omega : 1 ≤ p)))
        have hlog_rp_nn : 0 ≤ Real.log ((r : ℝ) / (p : ℝ)) := by
          refine Real.log_nonneg ?_
          rw [one_le_div hp_pos]; exact_mod_cast (by omega : p ≤ r)
        nlinarith only [h1, hkp_sub_m, hlog_rp, hlog_rp_nn]
      have hdstar_le_rp : (d_star : ℝ) ≤ (r : ℝ) / (p : ℝ) := by
        rw [le_div_iff₀ hp_pos]
        have : d_star * p ≤ r := by
          dsimp only [d_star]
          have h1 : m * p ≤ k := by rw [mul_comm]; exact Nat.mul_div_le k p
          have h2 : (r - k) / p * p ≤ r - k := Nat.div_mul_le_self (r - k) p
          rw [Nat.add_mul]; omega
        exact_mod_cast this
      have hrp_sub_dstar : (r : ℝ) / (p : ℝ) - (d_star : ℝ) ≤ 2 := by
        have h1 : (r - k : ℕ) < ((r - k) / p + 1) * p := by
          have := Nat.lt_mul_div_succ (r - k) (by omega : 0 < p); linarith
        have h2 : (r : ℝ) < ((d_star : ℝ) + 2) * (p : ℝ) := by
          have : r < (m + 1 + ((r - k) / p + 1)) * p := by
            have hk' : k < (m + 1) * p := by rw [mul_comm]; exact hk_lt_pm1
            rw [Nat.add_mul]; omega
          have hR : (r : ℝ) < ((m + 1 + ((r - k) / p + 1) : ℕ) : ℝ) * (p : ℝ) := by exact_mod_cast this
          have hcast : ((m + 1 + ((r - k) / p + 1) : ℕ) : ℝ) = (d_star : ℝ) + 2 := by
            dsimp only [d_star]; push_cast; ring
          rwa [hcast] at hR
        rw [sub_le_iff_le_add, div_le_iff₀ hp_pos]; linarith
      have h2m_dstar : 2 * (m : ℝ) ≤ (d_star : ℝ) := by
        have : m ≤ (r - k) / p := Nat.div_le_div_right (by omega)
        exact_mod_cast (by omega : 2 * m ≤ d_star)
      have hdiff2 : binEntropy ((r : ℝ) / (p : ℝ)) (m : ℝ) - binEntropy (d_star : ℝ) (m : ℝ) ≤ 2 := by
        have h1 := binEntropy_sub_v_le (by exact_mod_cast hm1) h2m_dstar hdstar_le_rp
        have hlog2_le : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
        nlinarith only [h1, hrp_sub_dstar, hlog2_le, hlog2_pos]
      have hlog_dstar1 : Real.log ((d_star : ℝ) + 1) ≤ 2 * Real.log (r : ℝ) := by
        have h1 : (d_star : ℝ) + 1 ≤ (r : ℝ) ^ 2 := by
          have hdr : (d_star : ℝ) ≤ r := by exact_mod_cast hd_star_le_r
          have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast (by omega : 2 ≤ r)
          nlinarith only [hdr, hr2]
        calc Real.log ((d_star : ℝ) + 1) ≤ Real.log ((r : ℝ) ^ 2) := Real.log_le_log (by positivity) h1
          _ = 2 * Real.log (r : ℝ) := by rw [Real.log_pow]; norm_num
      have hSp_le : S / (p : ℝ) ≤ binEntropy ((r : ℝ) / (p : ℝ)) ((k : ℝ) / (p : ℝ)) := by
        rw [hE_hom]; exact div_le_div_of_nonneg_right hS_le_E hp_pos.le
      linarith only [hSp_le, hdiff1, hdiff2, hE_dstar, hlog_dstar1]
    -- Combine Steps 1, 2, 3 and show total error ≤ δ * S / p
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
    have herr_total : 4 * Real.log (r : ℝ) + 2 + 2 * (m : ℝ) * (1 / (w : ℝ) + 1 / (m : ℝ)) ≤
        δ * S / (p : ℝ) := by
      rw [le_div_iff₀ hp_pos]
      have hpart1 : (4 * Real.log (r : ℝ) + 4) * (p : ℝ) ≤ (δ / 2) * S := by
        have hlogS1 : (1 : ℝ) ≤ Real.log S := by
          have h1 : Real.exp 1 ≤ S := by linarith only [Real.exp_one_lt_d9, hS100]
          calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
            _ ≤ Real.log S := Real.log_le_log (Real.exp_pos 1) h1
        have h4 : 4 * Real.log (r : ℝ) + 4 ≤ 2904 * Real.log S := by linarith only [hlogr_ub, hlogS1]
        have hprod : (4 * Real.log (r : ℝ) + 4) * (p : ℝ) ≤
            50000 * Real.sqrt (S * Real.log S) * Real.log S := by
          have hp_ub' : (p : ℝ) ≤ 17 * Real.sqrt (S * Real.log S) := by rw [← hT2_eq]; exact hp_ub
          nlinarith only [h4, hp_ub', hp_pos, hlogS_pos, Real.sqrt_nonneg (S * Real.log S)]
        exact hprod.trans hB_err1
      have hpart2 : 2 * (m : ℝ) / (w : ℝ) * (p : ℝ) ≤ (δ / 2) * S := by
        have hpm_le : (p : ℝ) * (m : ℝ) ≤ S / Real.log 2 := by
          rw [le_div_iff₀ hlog2_pos]
          exact (mul_le_mul_of_nonneg_left hx_ge (by positivity)).trans hS_ge_pmx
        calc 2 * (m : ℝ) / (w : ℝ) * (p : ℝ)
            = 2 * ((p : ℝ) * (m : ℝ)) / (w : ℝ) := by ring
          _ ≤ 2 * (S / Real.log 2) / ((1 / 4 : ℝ) * Real.log S) :=
              div_le_div₀ (by positivity) (by linarith only [hpm_le]) (by positivity) hw_lb
          _ = (8 / (Real.log 2 * Real.log S)) * S := by ring
          _ ≤ (12 / (Real.log 2 * Real.log S)) * S := by
              have h812 : 8 / (Real.log 2 * Real.log S) ≤ 12 / (Real.log 2 * Real.log S) :=
                div_le_div_of_nonneg_right (by norm_num) (by positivity)
              exact mul_le_mul_of_nonneg_right h812 hS_pos.le
          _ ≤ (δ / 2) * S := mul_le_mul_of_nonneg_right hB_err2 hS_pos.le
      have hsimp : 2 * (m : ℝ) * (1 / (w : ℝ) + 1 / (m : ℝ)) = 2 * (m : ℝ) / (w : ℝ) + 2 := by
        field_simp [(Nat.cast_pos.mpr (by omega : 0 < m)).ne']
      rw [hsimp]
      linarith only [hpart1, hpart2]
    have hsplit_S : (1 - δ) * S / (p : ℝ) = S / (p : ℝ) - δ * S / (p : ℝ) := by ring
    linarith only [hstep1, hstep2, hstep3, herr_total, hsplit_S]
  -- Final AM-GM: A + B ≥ 2 √(A * B) ≥ √(2 (1 - 2δ)(1 - δ)) * T2(N) ≥ (√2 - ε) * T2(N)
  have hAB_prod : ((1 / 2 - δ) * (1 - δ)) * (S * Real.log S) ≤ A * B := by
    have h1 := mul_le_mul hA_tight hB_tight (div_nonneg (mul_nonneg (by linarith only [hδ_le]) hS_pos.le) (Nat.cast_nonneg p)) hA_nn
    have hEq : ((1 / 2 - δ) * (p : ℝ) * Real.log S) * ((1 - δ) * S / (p : ℝ)) =
        ((1 / 2 - δ) * (1 - δ)) * (S * Real.log S) := by
      field_simp [(Nat.cast_pos.mpr (by omega : 0 < p)).ne']
    rwa [hEq] at h1
  have hamgm : 2 * Real.sqrt (A * B) ≤ A + B := by
    have hsq : 0 ≤ (Real.sqrt A - Real.sqrt B) ^ 2 := sq_nonneg _
    rw [sub_sq, Real.sq_sqrt hA_nn, Real.sq_sqrt hB_nn, mul_assoc, ← Real.sqrt_mul hA_nn] at hsq
    linarith only [hsq]
  have hsqrt_lb : Real.sqrt (2 * (1 - 2 * δ) * (1 - δ)) * T2 N ≤ 2 * Real.sqrt (A * B) := by
    rw [hT2_eq, ← Real.sqrt_mul (by nlinarith only [hδ_le] : 0 ≤ 2 * (1 - 2 * δ) * (1 - δ))]
    calc Real.sqrt (2 * (1 - 2 * δ) * (1 - δ) * (S * Real.log S))
        = Real.sqrt (4 * (((1 / 2 - δ) * (1 - δ)) * (S * Real.log S))) := by congr 1; ring
      _ = 2 * Real.sqrt (((1 / 2 - δ) * (1 - δ)) * (S * Real.log S)) := by
          rw [Real.sqrt_mul (by norm_num)]; norm_num
      _ ≤ 2 * Real.sqrt (A * B) := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hAB_prod) (by norm_num)
  exact (mul_le_mul_of_nonneg_right hsqrt_gap (Real.sqrt_nonneg _)).trans (hsqrt_lb.trans hamgm)

/-! ## Theorem 5: Exact Complementary Capacities of Alon's Canonical Layers -/

set_option maxHeartbeats 1600000 in
/-- **Theorem 5 (`thm:alon-exact`)**:
Along any sequence of primes `p n → ∞`, integers `2 ≤ q n ≤ p n` with `q n / p n → 1`,
`k n = p n * q n - 1`, and `r n` satisfying `liminf r n / (p n)^3 ≥ 1` and
`ln(r n) / ln(p n) → 3`, on `G = G(r n, k n, p n)` (`N = choose (r n) (k n)`):
1. All four of `ln α(G)`, `ln Θ(G)`, `ln α(Gᶜ)`, `ln Θ(Gᶜ)` lie in `[(2 - ε), (2 + ε)] * p ln p`;
2. `ln(α(G) α(Gᶜ))` and `ln(Θ(G) Θ(Gᶜ))` lie in `[(2√2 - ε), (2√2 + ε)] * T₂(N)`;
3. Every nonempty `W ⊆ V(G)` satisfies
   `ln(Θ(G[W]) Θ(G[W]ᶜ)) ≥ (2√2 - ε) T₂(N) - ln(N / |W|)`. -/
theorem alon_canonical_exact
    (hHA : HaemersAlonBounds)
    (p q r : ℕ → ℕ)
    (hp_prime : ∀ n, Nat.Prime (p n))
    (hp_inf : Filter.Tendsto p Filter.atTop Filter.atTop)
    (hq_bounds : ∀ n, 2 ≤ q n ∧ q n ≤ p n)
    (hq_ratio : Filter.Tendsto (fun n => (q n : ℝ) / (p n : ℝ)) Filter.atTop (nhds 1))
    (hr_liminf : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in Filter.atTop, (1 - δ) * (p n : ℝ) ^ 3 ≤ (r n : ℝ))
    (hr_log : Filter.Tendsto (fun n => Real.log (r n : ℝ) / Real.log (p n : ℝ)) Filter.atTop (nhds 3)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop,
      let k := p n * q n - 1
      let G := modIntGraph (r n) k (p n)
      let N := Nat.choose (r n) k
      (2 - ε) * (p n : ℝ) * Real.log (p n : ℝ) ≤ Real.log (indepNumber G : ℝ) ∧
      Real.log (shannonCapacity G) ≤ (2 + ε) * (p n : ℝ) * Real.log (p n : ℝ) ∧
      (2 - ε) * (p n : ℝ) * Real.log (p n : ℝ) ≤ Real.log (indepNumber Gᶜ : ℝ) ∧
      Real.log (shannonCapacity Gᶜ) ≤ (2 + ε) * (p n : ℝ) * Real.log (p n : ℝ) ∧
      (2 * Real.sqrt 2 - ε) * T2 N ≤ Real.log ((indepNumber G : ℝ) * (indepNumber Gᶜ : ℝ)) ∧
      Real.log (shannonCapacity G * shannonCapacity Gᶜ) ≤ (2 * Real.sqrt 2 + ε) * T2 N ∧
      ∀ (W : Finset (JohnsonVertex (r n) k)), W.Nonempty →
        (2 * Real.sqrt 2 - ε) * T2 N - Real.log ((N : ℝ) / (W.card : ℝ)) ≤
          Real.log (shannonCapacity (inducedSubgraph G W) *
            shannonCapacity (inducedSubgraph G W)ᶜ) := by
  intro ε hε
  -- Choose small δ ∈ (0, 1/10) so all relative errors are < ε
  set δ := min (1 / 20 : ℝ) (ε / 20)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le : δ ≤ 1 / 20 := min_le_left _ _
  have hδ_eps : 20 * δ ≤ ε := by
    have : δ ≤ ε / 20 := min_le_right _ _; linarith
  have hp_R : Filter.Tendsto (fun n => (p n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp hp_inf
  have hlogp_inf : Filter.Tendsto (fun n => Real.log (p n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp hp_R
  have hllp : Filter.Tendsto (fun n => Real.log (Real.log (p n : ℝ)) / Real.log (p n : ℝ)) Filter.atTop (nhds 0) :=
    (by simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero :
      Filter.Tendsto (fun x : ℝ => Real.log x / x) Filter.atTop (nhds 0)).comp hlogp_inf
  have hinv_logp : Filter.Tendsto (fun n => 1 / Real.log (p n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hlogp_inf
  have hinv_p : Filter.Tendsto (fun n => 1 / (p n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hp_R
  -- Gather all eventual conditions on n
  filter_upwards
    [hp_inf.eventually (Filter.eventually_ge_atTop 100),
     hq_ratio.eventually (Ioo_mem_nhds (by linarith : 1 - δ / 4 < 1) (by linarith : (1 : ℝ) < 1 + δ / 4)),
     hr_liminf (δ / 4) (by positivity),
     hr_log.eventually (Ioo_mem_nhds (by linarith : 3 - δ / 4 < 3) (by linarith : (3 : ℝ) < 3 + δ / 4)),
     hllp.eventually (gt_mem_nhds (by positivity : 0 < δ / 8)),
     hinv_logp.eventually (gt_mem_nhds (by positivity : 0 < δ / 16)),
     hinv_p.eventually (gt_mem_nhds (by positivity : 0 < δ / 20))]
    with n hp100 hq_near hr_ge hlogr_near hllp_lt hinvlog_lt hinvp_lt
  intro k G N
  have hp2 : 2 ≤ p n := by omega
  have hp_pos : (0 : ℝ) < p n := Nat.cast_pos.mpr (by omega)
  have hlogp_pos : 0 < Real.log (p n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p n))
  have hq2 : 2 ≤ q n := (hq_bounds n).1
  have hqp : q n ≤ p n := (hq_bounds n).2
  have hq_lb : (1 - δ / 4) * (p n : ℝ) ≤ (q n : ℝ) :=
    ((lt_div_iff₀ hp_pos).mp hq_near.1).le
  have hpk : p n ≤ k := by
    dsimp only [k]
    have : p n * 2 ≤ p n * q n := Nat.mul_le_mul_left (p n) hq2
    omega
  have hk_pos : 1 ≤ k := by omega
  have hr_ge_2k : 2 * k ≤ r n := by
    have hk_le : (k : ℝ) ≤ (p n : ℝ) ^ 2 := by
      have : k ≤ p n * p n := by
        dsimp only [k]; have : p n * q n ≤ p n * p n := Nat.mul_le_mul_left _ hqp; omega
      exact_mod_cast (by simpa [sq] using this)
    have h1 : (2 : ℝ) * (p n : ℝ) ^ 2 ≤ (1 - δ / 4) * (p n : ℝ) ^ 3 := by
      have hp100R : (100 : ℝ) ≤ p n := by exact_mod_cast hp100
      have : (2 : ℝ) ≤ (1 - δ / 4) * (p n : ℝ) := by nlinarith
      nlinarith [sq_nonneg (p n : ℝ)]
    exact_mod_cast (by linarith : (2 * k : ℝ) ≤ (r n : ℝ))
  have hlogr_ub : Real.log (r n : ℝ) ≤ (3 + δ / 4) * Real.log (p n : ℝ) := by
    have := (div_lt_iff₀ hlogp_pos).mp hlogr_near.2; linarith
  have hlogr_lb : (3 - δ / 4) * Real.log (p n : ℝ) ≤ Real.log (r n : ℝ) := by
    have := (lt_div_iff₀ hlogp_pos).mp hlogr_near.1; linarith
  have hinv_p' : (1 : ℝ) / (p n : ℝ) < δ / 20 := hinvp_lt
  have hinv_log' : (1 : ℝ) / Real.log (p n : ℝ) < δ / 16 := hinvlog_lt
  have hllp' : Real.log (Real.log (p n : ℝ)) < (δ / 8) * Real.log (p n : ℝ) :=
    (div_lt_iff₀ hlogp_pos).mp hllp_lt
  -- Step 1: Lower bounds via Theorem 4(a) with Desarguesian PG(2, p)
  set a := p n - 1
  set L := max 2 (Nat.clog 2 (p n))
  set u := (p n) ^ 3 / L
  set t := min ((k - a) / (p n + 1)) ((r n - k - u) / (p n) ^ 2)
  have hL_le : (L : ℝ) ≤ 2 * Real.log (p n : ℝ) := by
    dsimp only [L]
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have : Real.exp (1 / 2) ≤ 2 := by
        have h1 := Real.exp_one_lt_d9
        have h2 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
        nlinarith [Real.exp_pos (1 / 2)]
      calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2)) := (Real.log_exp _).symm
        _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) this
    have hlogp_ge : (4 : ℝ) ≤ Real.log (p n : ℝ) := by
      have : Real.exp 4 ≤ (p n : ℝ) := by
        have h1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        have h2 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
        have h3 : Real.exp 1 ^ 4 ≤ 81 := by
          calc Real.exp 1 ^ 4 ≤ 3 ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le h1 4
            _ = 81 := by norm_num
        have hp100R : (100 : ℝ) ≤ p n := by exact_mod_cast hp100
        linarith
      calc (4 : ℝ) = Real.log (Real.exp 4) := (Real.log_exp 4).symm
        _ ≤ Real.log (p n : ℝ) := Real.log_le_log (Real.exp_pos 4) this
    have hclog_le : (Nat.clog 2 (p n) : ℝ) ≤ Real.log (p n : ℝ) / Real.log 2 + 1 := by
      set c := Nat.clog 2 (p n)
      have hc1 : 1 ≤ c := Nat.clog_pos (by norm_num) (by omega)
      have hlt_nat : 2 ^ (c - 1) < p n := Nat.pow_pred_clog_lt_self 2 (by omega)
      have hlt : (2 : ℝ) ^ (c - 1) < (p n : ℝ) := by exact_mod_cast hlt_nat
      have hlog := Real.log_le_log (by positivity) hlt.le
      rw [Real.log_pow] at hlog
      have hcs : ((c - 1 : ℕ) : ℝ) = (c : ℝ) - 1 := Nat.cast_sub hc1
      rw [hcs] at hlog
      have := (le_div_iff₀ (Real.log_pos (by norm_num))).mpr hlog
      linarith
    have hlog2_ge23 : (2 / 3 : ℝ) ≤ Real.log 2 := by
      have h1 : Real.exp (2 / 3) ^ 3 = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
      have h2 : Real.exp 2 < 8 := by
        have := Real.exp_one_lt_d9
        have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos 1]
      have h3 : Real.exp (2 / 3) ≤ 2 := by
        by_contra hc; push_neg at hc
        have : (2 : ℝ) ^ 3 < Real.exp (2 / 3) ^ 3 := pow_lt_pow_left₀ hc (by norm_num) (by norm_num)
        norm_num at this; linarith
      calc (2 / 3 : ℝ) = Real.log (Real.exp (2 / 3)) := (Real.log_exp _).symm
        _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) h3
    have hdiv_le : Real.log (p n : ℝ) / Real.log 2 ≤ (3 / 2 : ℝ) * Real.log (p n : ℝ) := by
      rw [div_le_iff₀ (Real.log_pos (by norm_num))]; nlinarith
    rw [Nat.cast_max]
    exact max_le (by norm_num; linarith) (by linarith)
  have hL_ge : Real.log (p n : ℝ) ≤ (L : ℝ) := by
    have h1 : p n ≤ 2 ^ Nat.clog 2 (p n) := Nat.le_pow_clog (by norm_num) (p n)
    have h2 : 2 ^ Nat.clog 2 (p n) ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
    have h3 : (p n : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast h1.trans h2
    have hlog := Real.log_le_log hp_pos h3
    rw [Real.log_pow] at hlog
    have hlog2_le : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    nlinarith
  have hu_le : (u : ℝ) ≤ (p n : ℝ) ^ 3 / Real.log (p n : ℝ) := by
    have h1 : (u : ℝ) * (L : ℝ) ≤ (p n : ℝ) ^ 3 := by exact_mod_cast Nat.div_mul_le_self ((p n) ^ 3) L
    calc (u : ℝ) ≤ (p n : ℝ) ^ 3 / (L : ℝ) := (le_div_iff₀ (by positivity)).mpr h1
      _ ≤ (p n : ℝ) ^ 3 / Real.log (p n : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hlogp_pos hL_ge
  have hu_ge : (p n : ℝ) ^ 3 / (4 * Real.log (p n : ℝ)) ≤ (u : ℝ) := by
    have hL_lt_p3 : L ≤ (p n) ^ 3 := by
      have hlog_le : Real.log (p n : ℝ) ≤ (p n : ℝ) := (Real.log_le_sub_one_of_pos hp_pos).trans (by linarith)
      have hp100R : (100 : ℝ) ≤ p n := by exact_mod_cast hp100
      have h1 : (L : ℝ) ≤ 2 * (p n : ℝ) := by linarith
      have h2 : 2 * (p n : ℝ) ≤ (p n : ℝ) ^ 3 := by
        have : (2 : ℝ) ≤ (p n : ℝ) ^ 2 := by nlinarith only [hp100R]
        nlinarith only [this, hp_pos]
      exact_mod_cast h1.trans h2
    have hu1 : 1 ≤ u := Nat.div_pos hL_lt_p3 (by omega)
    have h1 : (p n) ^ 3 ≤ 2 * u * L := by
      have hlt : (p n) ^ 3 < L * (u + 1) := Nat.lt_mul_div_succ ((p n) ^ 3) (by omega : 0 < L)
      have : L * (u + 1) ≤ 2 * u * L := by
        have : u + 1 ≤ 2 * u := by omega
        calc L * (u + 1) = (u + 1) * L := mul_comm _ _
          _ ≤ (2 * u) * L := Nat.mul_le_mul_right L this
      omega
    have h1R : (p n : ℝ) ^ 3 ≤ 2 * (u : ℝ) * (L : ℝ) := by exact_mod_cast h1
    rw [div_le_iff₀ (by positivity)]
    have h2 : 2 * (u : ℝ) * (L : ℝ) ≤ (u : ℝ) * (4 * Real.log (p n : ℝ)) := by
      calc 2 * (u : ℝ) * (L : ℝ) = (u : ℝ) * (2 * (L : ℝ)) := by ring
        _ ≤ (u : ℝ) * (4 * Real.log (p n : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith only [hL_le]) (Nat.cast_nonneg u)
    linarith only [h1R, h2]
  have hu_le_rk : u ≤ r n - k := by
    have hp100R : (100 : ℝ) ≤ p n := by exact_mod_cast hp100
    have hk_le : (k : ℝ) ≤ (p n : ℝ) ^ 2 := by
      have hkn : k ≤ p n * p n := by dsimp only [k]; have := Nat.mul_le_mul_left (p n) hqp; omega
      simpa [sq] using (Nat.cast_le (α := ℝ).mpr hkn)
    have hu_small : (u : ℝ) ≤ (δ / 16) * (p n : ℝ) ^ 3 := by
      calc (u : ℝ) ≤ (p n : ℝ) ^ 3 * (1 / Real.log (p n : ℝ)) := by rw [mul_one_div]; exact hu_le
        _ ≤ (p n : ℝ) ^ 3 * (δ / 16) := mul_le_mul_of_nonneg_left hinv_log'.le (by positivity)
        _ = (δ / 16) * (p n : ℝ) ^ 3 := by ring
    have hsumR : (u : ℝ) + (k : ℝ) ≤ (r n : ℝ) := by
      have hp2_le : (p n : ℝ) ^ 2 ≤ (1 / 100 : ℝ) * (p n : ℝ) ^ 3 := by nlinarith only [hp100R]
      nlinarith only [hu_small, hk_le, hp2_le, hr_ge, hδ_le]
    have hsumN : u + k ≤ r n := by exact_mod_cast hsumR
    omega
  have hk_alloc : a + t * (p n + 1) ≤ k := by
    have ht1 : t ≤ (k - a) / (p n + 1) := min_le_left _ _
    have h1 : t * (p n + 1) ≤ (k - a) / (p n + 1) * (p n + 1) := Nat.mul_le_mul_right _ ht1
    have h2 : (k - a) / (p n + 1) * (p n + 1) ≤ k - a := Nat.div_mul_le_self _ _
    omega
  have hr_alloc : u + t * (p n) ^ 2 ≤ r n - k := by
    have ht2 : t ≤ (r n - k - u) / (p n) ^ 2 := min_le_right _ _
    have h1 : t * (p n) ^ 2 ≤ (r n - k - u) / (p n) ^ 2 * (p n) ^ 2 := Nat.mul_le_mul_right _ ht2
    have h2 : (r n - k - u) / (p n) ^ 2 * (p n) ^ 2 ≤ r n - k - u := Nat.div_mul_le_self _ _
    omega
  have hplane : 0 < t → Nonempty (ProjectivePlane (p n)) := fun _ =>
    haveI : Fact (Nat.Prime (p n)) := ⟨hp_prime n⟩
    ⟨desarguesianPlane (p n)⟩
  -- Lower bound on t: t ≥ (1 - δ/2) * p n
  have ht_lb : (1 - δ / 2) * (p n : ℝ) ≤ (t : ℝ) := by
    have hp100R : (100 : ℝ) ≤ p n := by exact_mod_cast hp100
    have h1 : (1 - δ / 2) * (p n : ℝ) ≤ (((k - a) / (p n + 1) : ℕ) : ℝ) := by
      have hdiv : ((k - a : ℕ) : ℝ) / ((p n + 1 : ℕ) : ℝ) - 1 ≤ (((k - a) / (p n + 1) : ℕ) : ℝ) := by
        have hlt := Nat.lt_mul_div_succ (k - a) (by omega : 0 < p n + 1)
        rw [mul_comm] at hlt
        have hR : ((k - a : ℕ) : ℝ) ≤ ((((k - a) / (p n + 1) : ℕ) : ℝ) + 1) * ((p n + 1 : ℕ) : ℝ) := by
          exact_mod_cast le_of_lt hlt
        have := (div_le_iff₀ (Nat.cast_pos.mpr (by omega : 0 < p n + 1))).mpr hR
        linarith
      refine le_trans ?_ hdiv
      rw [le_sub_iff_add_le, le_div_iff₀ (Nat.cast_pos.mpr (by omega : 0 < p n + 1))]
      have hka : ((k - a : ℕ) : ℝ) = (p n : ℝ) * (q n : ℝ) - (p n : ℝ) := by
        have : k - a = p n * q n - p n := by dsimp only [k, a]; omega
        rw [this, Nat.cast_sub (by nlinarith), Nat.cast_mul]
      rw [hka]; push_cast
      have hp_inv : (1 : ℝ) < (δ / 20) * (p n : ℝ) := (div_lt_iff₀ hp_pos).mp hinv_p'
      have hqp_prod : (1 - δ / 4) * (p n : ℝ) ^ 2 ≤ (p n : ℝ) * (q n : ℝ) := by
        calc (1 - δ / 4) * (p n : ℝ) ^ 2 = (p n : ℝ) * ((1 - δ / 4) * (p n : ℝ)) := by ring
          _ ≤ (p n : ℝ) * (q n : ℝ) := mul_le_mul_of_nonneg_left hq_lb hp_pos.le
      have hp_le_dp2 : (p n : ℝ) ≤ (δ / 20) * (p n : ℝ) ^ 2 := by nlinarith only [hp_inv, hp_pos]
      have h1_le_dp2 : (1 : ℝ) ≤ (δ / 20) * (p n : ℝ) ^ 2 := by nlinarith only [hp_inv, hp100R, hp_pos]
      have hrhs : ((1 - δ / 2) * (p n : ℝ) + 1) * ((p n : ℝ) + 1) =
          (1 - δ / 2) * (p n : ℝ) ^ 2 + (2 - δ / 2) * (p n : ℝ) + 1 := by ring
      rw [hrhs]
      have hdp_nn : 0 ≤ δ * (p n : ℝ) := by positivity
      linarith only [hqp_prod, hp_le_dp2, h1_le_dp2, hdp_nn]
    have h2 : (1 - δ / 2) * (p n : ℝ) ≤ (((r n - k - u) / (p n) ^ 2 : ℕ) : ℝ) := by
      have hdiv : ((r n - k - u : ℕ) : ℝ) / ((p n : ℝ) ^ 2) - 1 ≤ (((r n - k - u) / (p n) ^ 2 : ℕ) : ℝ) := by
        have hlt := Nat.lt_mul_div_succ (r n - k - u) (by positivity : 0 < (p n) ^ 2)
        rw [mul_comm] at hlt
        have hR : ((r n - k - u : ℕ) : ℝ) ≤ ((((r n - k - u) / (p n) ^ 2 : ℕ) : ℝ) + 1) * ((p n : ℝ) ^ 2) := by
          exact_mod_cast le_of_lt hlt
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < (p n : ℝ) ^ 2)).mpr hR
        linarith
      refine le_trans ?_ hdiv
      rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
      have hrku : ((r n - k - u : ℕ) : ℝ) = (r n : ℝ) - (k : ℝ) - (u : ℝ) := by
        rw [Nat.cast_sub hu_le_rk, Nat.cast_sub (by omega)]
      rw [hrku]
      have hk_le : (k : ℝ) ≤ (p n : ℝ) ^ 2 := by
        have hkn : k ≤ p n * p n := by dsimp only [k]; have := Nat.mul_le_mul_left (p n) hqp; omega
        simpa [sq] using (Nat.cast_le (α := ℝ).mpr hkn)
      have hu_small : (u : ℝ) ≤ (δ / 16) * (p n : ℝ) ^ 3 := by
        calc (u : ℝ) ≤ (p n : ℝ) ^ 3 * (1 / Real.log (p n : ℝ)) := by rw [mul_one_div]; exact hu_le
          _ ≤ (p n : ℝ) ^ 3 * (δ / 16) := mul_le_mul_of_nonneg_left hinv_log'.le (by positivity)
          _ = (δ / 16) * (p n : ℝ) ^ 3 := by ring
      have hp_inv : (1 : ℝ) < (δ / 20) * (p n : ℝ) := (div_lt_iff₀ hp_pos).mp hinv_p'
      have hp2_le : (p n : ℝ) ^ 2 ≤ (δ / 20) * (p n : ℝ) ^ 3 := by nlinarith only [hp_inv, sq_nonneg (p n : ℝ)]
      have hrhs : ((1 - δ / 2) * (p n : ℝ) + 1) * (p n : ℝ) ^ 2 =
          (1 - δ / 2) * (p n : ℝ) ^ 3 + (p n : ℝ) ^ 2 := by ring
      rw [hrhs]
      linarith only [hr_ge, hk_le, hu_small, hp2_le]
    dsimp only [t]
    rw [Nat.cast_min]
    exact le_min h1 h2
  -- Lower bounds on log C(a + u, a) and log((p^2 + p + 1)^t)
  have hlogA_lb : (2 - δ) * (p n : ℝ) * Real.log (p n : ℝ) ≤ Real.log (Nat.choose (a + u) a : ℝ) := by
    have hch := pow_div_le_choose (a + u) a (by omega) (Nat.le_add_right a u)
    have hlog := Real.log_le_log (pow_pos (div_pos (Nat.cast_pos.mpr (Nat.add_pos_left (by omega) u)) (Nat.cast_pos.mpr (by omega))) a) hch
    rw [Real.log_pow] at hlog
    have hau : (p n : ℝ) ^ 2 / (4 * Real.log (p n : ℝ)) ≤ ((a + u : ℕ) : ℝ) / (a : ℝ) := by
      have ha_le : (a : ℝ) ≤ p n := by exact_mod_cast (Nat.sub_le (p n) 1)
      calc (p n : ℝ) ^ 2 / (4 * Real.log (p n : ℝ))
          = ((p n : ℝ) ^ 3 / (4 * Real.log (p n : ℝ))) / (p n : ℝ) := by field_simp [hp_pos.ne']
        _ ≤ (u : ℝ) / (p n : ℝ) := div_le_div_of_nonneg_right hu_ge hp_pos.le
        _ ≤ ((a + u : ℕ) : ℝ) / (p n : ℝ) := by push_cast; gcongr; linarith
        _ ≤ ((a + u : ℕ) : ℝ) / (a : ℝ) := div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr (by omega)) ha_le
    have hlog_arg : (2 - δ / 4) * Real.log (p n : ℝ) ≤ Real.log (((a + u : ℕ) : ℝ) / (a : ℝ)) := by
      have h1 := Real.log_le_log (by positivity) hau
      rw [Real.log_div (by positivity) (by positivity), Real.log_pow,
        Real.log_mul (by norm_num) hlogp_pos.ne'] at h1
      have hlog4 : Real.log 4 ≤ 2 := by
        have : (4 : ℝ) ≤ Real.exp 2 := by
          have := Real.exp_one_gt_d9
          have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          nlinarith [Real.exp_pos 1]
        calc Real.log 4 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) this
          _ = 2 := Real.log_exp 2
      have h2_lt : (2 : ℝ) < (δ / 8) * Real.log (p n : ℝ) := by
        have := (div_lt_iff₀ hlogp_pos).mp hinv_log'; linarith
      push_cast at h1 ⊢; linarith only [h1, hlog4, h2_lt, hllp']
    have ha_ge : (1 - δ / 8) * (p n : ℝ) ≤ (a : ℝ) := by
      have haR : (a : ℝ) = (p n : ℝ) - 1 := Nat.cast_sub (by omega)
      have hp_inv : (1 : ℝ) < (δ / 20) * (p n : ℝ) := (div_lt_iff₀ hp_pos).mp hinv_p'
      linarith only [haR, hp_inv, hp_pos, hδ_pos]
    calc (2 - δ) * (p n : ℝ) * Real.log (p n : ℝ)
        ≤ ((1 - δ / 8) * (p n : ℝ)) * ((2 - δ / 4) * Real.log (p n : ℝ)) := by
          have : (2 - δ) ≤ (1 - δ / 8) * (2 - δ / 4) := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ (p n : ℝ) * Real.log (p n : ℝ))]
      _ ≤ (a : ℝ) * Real.log (((a + u : ℕ) : ℝ) / (a : ℝ)) :=
          mul_le_mul ha_ge hlog_arg (by nlinarith) (Nat.cast_nonneg a)
      _ ≤ Real.log (Nat.choose (a + u) a : ℝ) := hlog
  have hlogP_lb : (2 - δ) * (p n : ℝ) * Real.log (p n : ℝ) ≤ Real.log (((p n ^ 2 + p n + 1 : ℕ) : ℝ) ^ t) := by
    rw [Real.log_pow]
    have hbase : 2 * Real.log (p n : ℝ) ≤ Real.log ((p n ^ 2 + p n + 1 : ℕ) : ℝ) := by
      have h1 : (p n : ℝ) ^ 2 ≤ ((p n ^ 2 + p n + 1 : ℕ) : ℝ) := by push_cast; linarith
      calc 2 * Real.log (p n : ℝ) = Real.log ((p n : ℝ) ^ 2) := by rw [Real.log_pow]; norm_num
        _ ≤ Real.log ((p n ^ 2 + p n + 1 : ℕ) : ℝ) := Real.log_le_log (by positivity) h1
    calc (2 - δ) * (p n : ℝ) * Real.log (p n : ℝ)
        = ((1 - δ / 2) * (p n : ℝ)) * (2 * Real.log (p n : ℝ)) := by ring
      _ ≤ (t : ℝ) * Real.log ((p n ^ 2 + p n + 1 : ℕ) : ℝ) :=
          mul_le_mul ht_lb hbase (by positivity) (Nat.cast_nonneg t)
  -- Upper bounds on Θ(G) and Θ(Gᶜ) via HaemersAlonBounds
  have hΘG_ub : Real.log (shannonCapacity G) ≤ (2 + δ) * (p n : ℝ) * Real.log (p n : ℝ) := by
    haveI : Fact (Nat.Prime (p n)) := ⟨hp_prime n⟩
    have hmr : minrank (ZMod (p n)) G ≤ Nat.choose (r n) a := by
      refine hHA.binomial_fitting_minrank_le (r n) k (p n) a (ZMod (p n)) (by omega) hr_ge_2k ?_ ?_
      · intro s hs hsk hndvd
        have hka : k % p n = a := by
          dsimp only [k, a]
          have : p n * q n - 1 = p n * (q n - 1) + (p n - 1) := by
            rw [Nat.mul_sub, mul_one]; have : p n ≤ p n * q n := Nat.le_mul_of_pos_right _ (by omega); omega
          rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have hlt : s % p n < a := by
          have : s % p n ≠ a := by
            intro heq
            apply hndvd
            have h1 : k = p n * (k / p n) + k % p n := (Nat.div_add_mod k (p n)).symm
            have h2 : s = p n * (s / p n) + s % p n := (Nat.div_add_mod s (p n)).symm
            rw [hka] at h1; rw [heq] at h2
            refine ⟨k / p n - s / p n, ?_⟩
            have hdiv_le : s / p n ≤ k / p n := Nat.div_le_div_right hs
            rw [Nat.mul_sub]; omega
          have := Nat.mod_lt s (by omega : 0 < p n)
          omega
        -- By Lucas's theorem, choose s a ≡ choose (s/p) 0 * choose (s%p) a = 0 (mod p)
        have hluc := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p n) (n := s) (k := a)
        have ha_mod : a % p n = a := Nat.mod_eq_of_lt (by omega)
        have h0 : Nat.choose (s % p n) (a % p n) = 0 := by rw [ha_mod]; exact Nat.choose_eq_zero_of_lt hlt
        rw [h0, zero_mul] at hluc
        exact (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using hluc))
      · -- choose k a ≡ choose (q-1) 0 * choose a a = 1 ≠ 0 (mod p)
        have hka : k % p n = a := by
          dsimp only [k, a]
          have : p n * q n - 1 = p n * (q n - 1) + (p n - 1) := by
            rw [Nat.mul_sub, mul_one]; have : p n ≤ p n * q n := Nat.le_mul_of_pos_right _ (by omega); omega
          rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have hluc := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p n) (n := k) (k := a)
        have ha_mod : a % p n = a := Nat.mod_eq_of_lt (by omega)
        have ha_div : a / p n = 0 := Nat.div_eq_of_lt (by omega)
        rw [hka, ha_mod, ha_div, Nat.choose_self, Nat.choose_zero_right, mul_one] at hluc
        intro hzero
        have hdvd := (ZMod.natCast_eq_zero_iff _ _).mp hzero
        have hmod0 : Nat.choose k a % p n = 0 := Nat.mod_eq_zero_of_dvd hdvd
        have h1 : 1 % p n = 0 := by simpa [Nat.ModEq, hmod0] using hluc.symm
        rw [Nat.mod_eq_of_lt (by omega : 1 < p n)] at h1; omega
    have hΘ_le : shannonCapacity G ≤ (Nat.choose (r n) a : ℝ) :=
      (hHA.shannon_le_minrank (ZMod (p n)) G).trans (by exact_mod_cast hmr)
    have hΘ_pos : 0 < shannonCapacity G := by
      haveI : Nonempty (JohnsonVertex (r n) k) :=
        ⟨⟨(Finset.range k).attach.map ⟨fun x => ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩,
          fun x y h => Subtype.ext (by simpa using congrArg Fin.val h)⟩, by simp⟩⟩
      exact lt_of_lt_of_le one_pos (one_le_shannonCapacity G)
    have hch_ub := choose_le_exp_mul_div_pow (r n) a (by omega) (by omega)
    have hch_pos_a : (0 : ℝ) < (Nat.choose (r n) a : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hlog_ub := (Real.log_le_log hΘ_pos hΘ_le).trans (Real.log_le_log hch_pos_a hch_ub)
    rw [Real.log_pow, Real.log_div (mul_pos (Real.exp_pos 1) (Nat.cast_pos.mpr (by omega))).ne'
        (Nat.cast_pos.mpr (by omega)).ne',
      Real.log_mul (Real.exp_pos 1).ne' (Nat.cast_pos.mpr (by omega)).ne', Real.log_exp] at hlog_ub
    have ha_le : (a : ℝ) ≤ p n := by exact_mod_cast (Nat.sub_le (p n) 1)
    have hlog_a_ge : Real.log (p n : ℝ) - 1 ≤ Real.log (a : ℝ) := by
      have : (p n : ℝ) / Real.exp 1 ≤ (a : ℝ) := by
        have haR : (a : ℝ) = (p n : ℝ) - 1 := Nat.cast_sub (by omega)
        have hp100R : (100 : ℝ) ≤ p n := by exact_mod_cast hp100
        have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        rw [div_le_iff₀ (Real.exp_pos 1)]; nlinarith
      calc Real.log (p n : ℝ) - 1 = Real.log ((p n : ℝ) / Real.exp 1) := by
              rw [Real.log_div hp_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]
        _ ≤ Real.log (a : ℝ) := Real.log_le_log (by positivity) this
    have h1_lt : (2 : ℝ) < (δ / 8) * Real.log (p n : ℝ) := by
      have := (div_lt_iff₀ hlogp_pos).mp hinv_log'; linarith
    have hbr_le : 1 + (Real.log (r n : ℝ) - Real.log (a : ℝ)) ≤ (2 + δ) * Real.log (p n : ℝ) := by
      linarith [hlogr_ub, hlog_a_ge, h1_lt]
    have hbr_nn : 0 ≤ 1 + (Real.log (r n : ℝ) - Real.log (a : ℝ)) := by
      have : Real.log (a : ℝ) ≤ Real.log (p n : ℝ) := Real.log_le_log (Nat.cast_pos.mpr (by omega)) ha_le
      nlinarith only [hlogr_lb, hlogp_pos, hδ_le, this]
    calc Real.log (shannonCapacity G)
        ≤ (a : ℝ) * (1 + (Real.log (r n : ℝ) - Real.log (a : ℝ))) := by linarith [hlog_ub]
      _ ≤ (p n : ℝ) * ((2 + δ) * Real.log (p n : ℝ)) := mul_le_mul ha_le hbr_le hbr_nn hp_pos.le
      _ = (2 + δ) * (p n : ℝ) * Real.log (p n : ℝ) := by ring
  have hΘGc_ub : Real.log (shannonCapacity Gᶜ) ≤ (2 + δ) * (p n : ℝ) * Real.log (p n : ℝ) := by
    have hmr := hHA.alon_complement_minrank_le (r n) (p n) (q n) hp2 (by omega) hr_ge_2k
    have hsum_le : (∑ i ∈ Finset.range (q n), Nat.choose (r n) i) ≤ q n * Nat.choose (r n) (q n - 1) := by
      have hmono_half : ∀ i₁ i₂ : ℕ, i₁ ≤ i₂ → 2 * i₂ ≤ r n → Nat.choose (r n) i₁ ≤ Nat.choose (r n) i₂ := by
        intro i₁ i₂ hab hb
        induction i₂ with
        | zero =>
          have hi0 : i₁ = 0 := by omega
          rw [hi0]
        | succ b' ih =>
          rcases eq_or_lt_of_le hab with rfl | hlt
          · exact le_rfl
          · have h1 : Nat.choose (r n) i₁ ≤ Nat.choose (r n) b' := ih (by omega) (by omega)
            have h2 : Nat.choose (r n) b' ≤ Nat.choose (r n) (b' + 1) := by
              have hrel := Nat.choose_succ_right_eq (r n) b'
              have : b' + 1 ≤ r n - b' := by omega
              have hmul : Nat.choose (r n) b' * (b' + 1) ≤ Nat.choose (r n) (b' + 1) * (b' + 1) := by
                rw [hrel]; exact Nat.mul_le_mul_left _ this
              exact Nat.le_of_mul_le_mul_right hmul (by omega)
            exact h1.trans h2
      calc ∑ i ∈ Finset.range (q n), Nat.choose (r n) i
          ≤ ∑ _i ∈ Finset.range (q n), Nat.choose (r n) (q n - 1) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hi' : i ≤ q n - 1 := by have := Finset.mem_range.mp hi; omega
            exact hmono_half i (q n - 1) hi' (by omega)
        _ = q n * Nat.choose (r n) (q n - 1) := by simp
    have hΘ_le : shannonCapacity Gᶜ ≤ (q n : ℝ) * (Nat.choose (r n) (q n - 1) : ℝ) :=
      (hHA.shannon_le_minrank ℚ Gᶜ).trans (by exact_mod_cast hmr.trans hsum_le)
    have hΘ_pos : 0 < shannonCapacity Gᶜ := by
      haveI : Nonempty (JohnsonVertex (r n) k) :=
        ⟨⟨(Finset.range k).attach.map ⟨fun x => ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩,
          fun x y h => Subtype.ext (by simpa using congrArg Fin.val h)⟩, by simp⟩⟩
      exact lt_of_lt_of_le one_pos (one_le_shannonCapacity Gᶜ)
    have hch_ub := choose_le_exp_mul_div_pow (r n) (q n - 1) (by omega) (by omega)
    have hch_pos_q : (0 : ℝ) < (Nat.choose (r n) (q n - 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hlog_ub := (Real.log_le_log hΘ_pos hΘ_le).trans
      (Real.log_le_log (mul_pos (Nat.cast_pos.mpr (by omega)) hch_pos_q)
        (mul_le_mul_of_nonneg_left hch_ub (Nat.cast_nonneg (q n))))
    rw [Real.log_mul (Nat.cast_pos.mpr (by omega)).ne' (pow_pos (div_pos (mul_pos (Real.exp_pos 1) (Nat.cast_pos.mpr (by omega))) (Nat.cast_pos.mpr (by omega))) _).ne',
      Real.log_pow, Real.log_div (mul_pos (Real.exp_pos 1) (Nat.cast_pos.mpr (by omega))).ne' (Nat.cast_pos.mpr (by omega)).ne',
      Real.log_mul (Real.exp_pos 1).ne' (Nat.cast_pos.mpr (by omega)).ne', Real.log_exp] at hlog_ub
    have hq1_le : ((q n - 1 : ℕ) : ℝ) ≤ p n := by exact_mod_cast (by omega : q n - 1 ≤ p n)
    have hlog_q1_ge : Real.log (p n : ℝ) - 1 ≤ Real.log ((q n - 1 : ℕ) : ℝ) := by
      have : (p n : ℝ) / Real.exp 1 ≤ ((q n - 1 : ℕ) : ℝ) := by
        have hq1R : ((q n - 1 : ℕ) : ℝ) = (q n : ℝ) - 1 := Nat.cast_sub (by omega)
        have hp100R : (100 : ℝ) ≤ p n := by exact_mod_cast hp100
        have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        rw [div_le_iff₀ (Real.exp_pos 1)]; nlinarith [hq_lb]
      calc Real.log (p n : ℝ) - 1 = Real.log ((p n : ℝ) / Real.exp 1) := by
              rw [Real.log_div hp_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]
        _ ≤ Real.log ((q n - 1 : ℕ) : ℝ) := Real.log_le_log (by positivity) this
    have hlog_q_le : Real.log (q n : ℝ) ≤ Real.log (p n : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hqp)
    have h1_lt : (2 : ℝ) < (δ / 8) * Real.log (p n : ℝ) := by
      have := (div_lt_iff₀ hlogp_pos).mp hinv_log'; linarith
    have hp_inv : (1 : ℝ) < (δ / 20) * (p n : ℝ) := (div_lt_iff₀ hp_pos).mp hinv_p'
    have hbr_le : 1 + (Real.log (r n : ℝ) - Real.log ((q n - 1 : ℕ) : ℝ)) ≤ (2 + δ / 2) * Real.log (p n : ℝ) := by
      linarith [hlogr_ub, hlog_q1_ge, h1_lt]
    have hbr_nn : 0 ≤ 1 + (Real.log (r n : ℝ) - Real.log ((q n - 1 : ℕ) : ℝ)) := by
      have : Real.log ((q n - 1 : ℕ) : ℝ) ≤ Real.log (p n : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr (by omega)) hq1_le
      nlinarith only [hlogr_lb, hlogp_pos, hδ_le, this]
    calc Real.log (shannonCapacity Gᶜ)
        ≤ Real.log (p n : ℝ) + (p n : ℝ) * ((2 + δ / 2) * Real.log (p n : ℝ)) := by
          have := mul_le_mul hq1_le hbr_le hbr_nn hp_pos.le
          linarith
      _ ≤ (2 + δ) * (p n : ℝ) * Real.log (p n : ℝ) := by nlinarith [hp_inv]
  -- Step 2: Individual lower bounds on α(G) and α(Gᶜ) from Theorem 4(a) at W = Finset.univ!
  -- Wait: on W = Finset.univ, Theorem 4(a) gives choose (a+u) a * (p^2+p+1)^t * choose d j ≤ α(G) * α(Gᶜ).
  -- Combined with α(G) ≤ Θ(G) ≤ exp((2+δ) p log p) and α(Gᶜ) ≤ Θ(Gᶜ) ≤ exp((2+δ) p log p),
  -- we IMMEDIATELY get BOTH individual lower bounds:
  -- log α(G) ≥ log(α(G) α(Gᶜ)) - log α(Gᶜ) ≥ (4 - 2δ) p log p - (2 + δ) p log p = (2 - 3δ) p log p ≥ (2 - ε) p log p!
  -- AND log α(Gᶜ) ≥ (4 - 2δ) p log p - (2 + δ) p log p = (2 - 3δ) p log p ≥ (2 - ε) p log p!
  have hprod_del : ∀ (W : Finset (JohnsonVertex (r n) k)), W.Nonempty →
      (4 - 2 * δ) * (p n : ℝ) * Real.log (p n : ℝ) - Real.log ((N : ℝ) / (W.card : ℝ)) ≤
        Real.log ((indepNumber (inducedSubgraph G W) : ℝ) *
          (indepNumber (inducedSubgraph G W)ᶜ : ℝ)) := by
    intro W hW
    have hproj := projective_clique_union_deletion (r n) k (p n) u t hp2 hpk hr_ge_2k
      hk_alloc hr_alloc hplane W hW
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hW_pos : (0 : ℝ) < W.card := Nat.cast_pos.mpr hW.card_pos
    have hchA_pos : (0 : ℝ) < (Nat.choose (a + u) a : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right a u))
    have hP_pos : (0 : ℝ) < ((p n ^ 2 + p n + 1 : ℕ) : ℝ) ^ t := by positivity
    have hchD_ge1 : (1 : ℝ) ≤ (Nat.choose ((k - a - t * (p n + 1)) / p n + (r n - k - u - t * p n ^ 2) / p n)
        ((k - a - t * (p n + 1)) / p n) : ℝ) := by
      exact_mod_cast Nat.choose_pos (Nat.le_add_right _ _)
    have hproj' : ((W.card : ℝ) / (N : ℝ)) * (Nat.choose (a + u) a : ℝ) *
        ((p n ^ 2 + p n + 1 : ℕ) : ℝ) ^ t ≤
        (indepNumber (inducedSubgraph G W) : ℝ) * (indepNumber (inducedSubgraph G W)ᶜ : ℝ) := by
      calc ((W.card : ℝ) / (N : ℝ)) * (Nat.choose (a + u) a : ℝ) * ((p n ^ 2 + p n + 1 : ℕ) : ℝ) ^ t
          = ((W.card : ℝ) / (N : ℝ)) * (Nat.choose (a + u) a : ℝ) * ((p n ^ 2 + p n + 1 : ℕ) : ℝ) ^ t * 1 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hchD_ge1 (by positivity) |>.trans hproj
    have hlog := Real.log_le_log (by positivity) hproj'
    rw [Real.log_mul (by positivity) hP_pos.ne', Real.log_mul (by positivity) hchA_pos.ne',
      Real.log_div hW_pos.ne' hN_pos.ne'] at hlog
    rw [Real.log_div hN_pos.ne' hW_pos.ne']
    linarith [hlogA_lb, hlogP_lb]
  -- Apply hprod_del to W = Finset.univ (which has inducedSubgraph G univ ≃ G)
  have huniv_ne : (Finset.univ : Finset (JohnsonVertex (r n) k)).Nonempty :=
    ⟨⟨(Finset.range k).attach.map ⟨fun x => ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩,
      fun x y h => Subtype.ext (by simpa using congrArg Fin.val h)⟩, by simp⟩, Finset.mem_univ _⟩
  have hprod_full : (4 - 2 * δ) * (p n : ℝ) * Real.log (p n : ℝ) ≤
      Real.log ((indepNumber G : ℝ) * (indepNumber Gᶜ : ℝ)) := by
    have h1 := hprod_del Finset.univ huniv_ne
    have hcard : (Finset.univ : Finset (JohnsonVertex (r n) k)).card = N := by
      rw [Finset.card_univ, card_johnsonVertex]
    rw [hcard, div_self (Nat.cast_pos.mpr (Nat.choose_pos (by omega))).ne', Real.log_one, sub_zero] at h1
    have ha1 : indepNumber (inducedSubgraph G Finset.univ) ≤ indepNumber G :=
      indepNumber_inducedSubgraph_le G Finset.univ
    have ha2 : indepNumber (inducedSubgraph G Finset.univ)ᶜ ≤ indepNumber Gᶜ := by
      -- (inducedSubgraph G univ)ᶜ = inducedSubgraph Gᶜ univ
      have heq : (inducedSubgraph G Finset.univ)ᶜ = inducedSubgraph Gᶜ Finset.univ := by
        ext u v; simp only [inducedSubgraph, SimpleGraph.compl_adj, ne_eq, Subtype.ext_iff]
      rw [heq]; exact indepNumber_inducedSubgraph_le Gᶜ Finset.univ
    have hpos : (0 : ℝ) < (indepNumber (inducedSubgraph G Finset.univ) : ℝ) *
        (indepNumber (inducedSubgraph G Finset.univ)ᶜ : ℝ) := by
      haveI : Nonempty { v : JohnsonVertex (r n) k // v ∈ (Finset.univ : Finset _) } :=
        ⟨⟨huniv_ne.choose, huniv_ne.choose_spec⟩⟩
      have h1' : 1 ≤ indepNumber (inducedSubgraph G Finset.univ) := one_le_indepNumber _
      have h2' : 1 ≤ indepNumber (inducedSubgraph G Finset.univ)ᶜ := one_le_indepNumber _
      positivity
    exact h1.trans (Real.log_le_log hpos (mul_le_mul (by exact_mod_cast ha1) (by exact_mod_cast ha2)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
  have hαG_pos : (0 : ℝ) < indepNumber G := by
    haveI : Nonempty (JohnsonVertex (r n) k) := ⟨huniv_ne.choose⟩
    exact_mod_cast one_le_indepNumber G
  have hαGc_pos : (0 : ℝ) < indepNumber Gᶜ := by
    haveI : Nonempty (JohnsonVertex (r n) k) := ⟨huniv_ne.choose⟩
    exact_mod_cast one_le_indepNumber Gᶜ
  have hαG_le_Θ : Real.log (indepNumber G : ℝ) ≤ Real.log (shannonCapacity G) :=
    Real.log_le_log hαG_pos (le_shannonCapacity G)
  have hαGc_le_Θ : Real.log (indepNumber Gᶜ : ℝ) ≤ Real.log (shannonCapacity Gᶜ) :=
    Real.log_le_log hαGc_pos (le_shannonCapacity Gᶜ)
  have hαG_lb : (2 - 3 * δ) * (p n : ℝ) * Real.log (p n : ℝ) ≤ Real.log (indepNumber G : ℝ) := by
    rw [Real.log_mul hαG_pos.ne' hαGc_pos.ne'] at hprod_full
    linarith [hαGc_le_Θ, hΘGc_ub]
  have hαGc_lb : (2 - 3 * δ) * (p n : ℝ) * Real.log (p n : ℝ) ≤ Real.log (indepNumber Gᶜ : ℝ) := by
    rw [Real.log_mul hαG_pos.ne' hαGc_pos.ne'] at hprod_full
    linarith [hαG_le_Θ, hΘG_ub]
  -- Step 3: Asymptotic comparison of T2(N) with √2 * p * log p
  have hT2_bounds : (1 - δ) * Real.sqrt 2 * (p n : ℝ) * Real.log (p n : ℝ) ≤ T2 N ∧
      T2 N ≤ (1 + δ) * Real.sqrt 2 * (p n : ℝ) * Real.log (p n : ℝ) := by
    set S := Real.log (N : ℝ)
    have h1d_pos : 0 < 1 - δ := by linarith only [hδ_le]
    have hk_lb : (1 - δ / 2) * (p n : ℝ) ^ 2 ≤ (k : ℝ) := by
      have hkR : (k : ℝ) = (p n : ℝ) * (q n : ℝ) - 1 := by
        dsimp only [k]; rw [Nat.cast_sub (by nlinarith), Nat.cast_mul, Nat.cast_one]
      have hp100R : (100 : ℝ) ≤ p n := by exact_mod_cast hp100
      have hp_inv : (1 : ℝ) < (δ / 20) * (p n : ℝ) := (div_lt_iff₀ hp_pos).mp hinv_p'
      rw [hkR]; nlinarith [hq_lb]
    have hk_ub : (k : ℝ) ≤ (p n : ℝ) ^ 2 := by
      have hkn : k ≤ p n * p n := by dsimp only [k]; have := Nat.mul_le_mul_left (p n) hqp; omega
      simpa [sq] using (Nat.cast_le (α := ℝ).mpr hkn)
    have hS_lb : (1 - δ) * (p n : ℝ) ^ 2 * Real.log (p n : ℝ) ≤ S := by
      have hch := pow_div_le_choose (r n) k hk_pos (by omega)
      have hlog := Real.log_le_log (pow_pos (div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr hk_pos)) k) hch
      rw [Real.log_pow, Real.log_div (Nat.cast_pos.mpr (by omega)).ne' (Nat.cast_pos.mpr (by omega)).ne'] at hlog
      have hlogk : Real.log (k : ℝ) ≤ 2 * Real.log (p n : ℝ) := by
        calc Real.log (k : ℝ) ≤ Real.log ((p n : ℝ) ^ 2) := Real.log_le_log (Nat.cast_pos.mpr hk_pos) hk_ub
          _ = 2 * Real.log (p n : ℝ) := by rw [Real.log_pow]; norm_num
      have hdiff : (1 - δ / 4) * Real.log (p n : ℝ) ≤ Real.log (r n : ℝ) - Real.log (k : ℝ) := by linarith [hlogr_lb]
      calc (1 - δ) * (p n : ℝ) ^ 2 * Real.log (p n : ℝ)
          ≤ ((1 - δ / 2) * (p n : ℝ) ^ 2) * ((1 - δ / 4) * Real.log (p n : ℝ)) := by
            have : 1 - δ ≤ (1 - δ / 2) * (1 - δ / 4) := by nlinarith
            nlinarith [mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ (p n : ℝ) ^ 2 * Real.log (p n : ℝ))]
        _ ≤ (k : ℝ) * (Real.log (r n : ℝ) - Real.log (k : ℝ)) := mul_le_mul hk_lb hdiff (by nlinarith) (Nat.cast_nonneg k)
        _ ≤ S := hlog
    have hS_pos : 0 < S := lt_of_lt_of_le (mul_pos (mul_pos h1d_pos (pow_pos hp_pos 2)) hlogp_pos) hS_lb
    have hS_ub : S ≤ (1 + δ) * (p n : ℝ) ^ 2 * Real.log (p n : ℝ) := by
      have hch := choose_le_exp_mul_div_pow (r n) k hk_pos (by omega)
      have hlog := Real.log_le_log (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) hch
      rw [Real.log_pow, Real.log_div (mul_pos (Real.exp_pos 1) (Nat.cast_pos.mpr (by omega))).ne' (Nat.cast_pos.mpr (by omega)).ne',
        Real.log_mul (Real.exp_pos 1).ne' (Nat.cast_pos.mpr (by omega)).ne', Real.log_exp] at hlog
      have hlogk : 2 * Real.log (p n : ℝ) - 1 ≤ Real.log (k : ℝ) := by
        have : (p n : ℝ) ^ 2 / Real.exp 1 ≤ (k : ℝ) := by
          have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          rw [div_le_iff₀ (Real.exp_pos 1)]; nlinarith [hk_lb]
        calc 2 * Real.log (p n : ℝ) - 1 = Real.log ((p n : ℝ) ^ 2 / Real.exp 1) := by
                rw [Real.log_div (by positivity) (Real.exp_pos 1).ne', Real.log_pow, Real.log_exp]; norm_num
          _ ≤ Real.log (k : ℝ) := Real.log_le_log (by positivity) this
      have h2_lt : (2 : ℝ) < (δ / 8) * Real.log (p n : ℝ) := by
        have := (div_lt_iff₀ hlogp_pos).mp hinv_log'; linarith
      have hbr : 1 + (Real.log (r n : ℝ) - Real.log (k : ℝ)) ≤ (1 + δ) * Real.log (p n : ℝ) := by
        linarith [hlogr_ub, hlogk, h2_lt]
      have hbr_nn : 0 ≤ 1 + (Real.log (r n : ℝ) - Real.log (k : ℝ)) := by
        have : Real.log (k : ℝ) ≤ 2 * Real.log (p n : ℝ) := by
          calc Real.log (k : ℝ) ≤ Real.log ((p n : ℝ) ^ 2) := Real.log_le_log (Nat.cast_pos.mpr hk_pos) hk_ub
            _ = 2 * Real.log (p n : ℝ) := by rw [Real.log_pow]; norm_num
        nlinarith only [hlogr_lb, hlogp_pos, hδ_le, this]
      calc S ≤ (k : ℝ) * (1 + (Real.log (r n : ℝ) - Real.log (k : ℝ))) := by linarith [hlog]
        _ ≤ (p n : ℝ) ^ 2 * ((1 + δ) * Real.log (p n : ℝ)) := mul_le_mul hk_ub hbr hbr_nn (by positivity)
        _ = (1 + δ) * (p n : ℝ) ^ 2 * Real.log (p n : ℝ) := by ring
    have hlogS_lb : (2 - δ) * Real.log (p n : ℝ) ≤ Real.log S := by
      have h1 := Real.log_le_log (mul_pos (mul_pos h1d_pos (pow_pos hp_pos 2)) hlogp_pos) hS_lb
      rw [Real.log_mul (mul_pos h1d_pos (pow_pos hp_pos 2)).ne' hlogp_pos.ne',
        Real.log_mul h1d_pos.ne' (pow_pos hp_pos 2).ne', Real.log_pow] at h1
      have hlog1d : -1 ≤ Real.log (1 - δ) := by
        have h1' : 1 - 1 / (1 - δ) ≤ Real.log (1 - δ) := by
          rw [one_div]; exact Real.one_sub_inv_le_log_of_pos h1d_pos
        have h2' : -1 ≤ 1 - 1 / (1 - δ) := by
          rw [show (1 : ℝ) - 1 / (1 - δ) = -δ / (1 - δ) by field_simp [h1d_pos.ne']; ring,
            le_div_iff₀ h1d_pos]
          linarith only [hδ_le]
        linarith only [h1', h2']
      have hloglog_nn : 0 ≤ Real.log (Real.log (p n : ℝ)) := by
        refine Real.log_nonneg ?_
        have h1' : Real.exp 1 ≤ (p n : ℝ) := by
          have hp100R : (100 : ℝ) ≤ p n := by exact_mod_cast hp100
          linarith [Real.exp_one_lt_d9]
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log (p n : ℝ) := Real.log_le_log (Real.exp_pos 1) h1'
      have h1_lt : (1 : ℝ) < (δ / 16) * Real.log (p n : ℝ) := (div_lt_iff₀ hlogp_pos).mp hinv_log'
      push_cast at h1; linarith only [h1, hlog1d, hloglog_nn, h1_lt]
    have hlogS_ub : Real.log S ≤ (2 + δ) * Real.log (p n : ℝ) := by
      have h1 := Real.log_le_log hS_pos hS_ub
      rw [Real.log_mul (by positivity) hlogp_pos.ne', Real.log_mul (by positivity) (by positivity),
        Real.log_pow] at h1
      have hlog1d : Real.log (1 + δ) ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by linarith only [hδ_pos] : 0 < 1 + δ); linarith only [this, hδ_le]
      have h1_lt : (1 : ℝ) < (δ / 16) * Real.log (p n : ℝ) := (div_lt_iff₀ hlogp_pos).mp hinv_log'
      push_cast at h1; linarith only [h1, hlog1d, h1_lt, hllp']
    constructor
    · -- Lower bound on T2(N) = √(S * log S)
      have hprod : ((1 - δ) * Real.sqrt 2 * (p n : ℝ) * Real.log (p n : ℝ)) ^ 2 ≤ S * Real.log S := by
        have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hfac : ((1 - δ) ^ 2 * 2) ≤ (1 - δ) * (2 - δ) := by nlinarith only [hδ_pos, hδ_le]
        calc ((1 - δ) * Real.sqrt 2 * (p n : ℝ) * Real.log (p n : ℝ)) ^ 2
            = ((1 - δ) ^ 2 * Real.sqrt 2 ^ 2) * ((p n : ℝ) ^ 2 * (Real.log (p n : ℝ)) ^ 2) := by ring
          _ = ((1 - δ) ^ 2 * 2) * ((p n : ℝ) ^ 2 * (Real.log (p n : ℝ)) ^ 2) := by rw [hsq2]
          _ ≤ ((1 - δ) * (2 - δ)) * ((p n : ℝ) ^ 2 * (Real.log (p n : ℝ)) ^ 2) :=
              mul_le_mul_of_nonneg_right hfac (by positivity)
          _ = ((1 - δ) * (p n : ℝ) ^ 2 * Real.log (p n : ℝ)) * ((2 - δ) * Real.log (p n : ℝ)) := by ring
          _ ≤ S * Real.log S := mul_le_mul hS_lb hlogS_lb (mul_nonneg (by linarith only [hδ_le]) hlogp_pos.le) hS_pos.le
      have hnn_lhs : 0 ≤ (1 - δ) * Real.sqrt 2 * (p n : ℝ) * Real.log (p n : ℝ) :=
        mul_nonneg (mul_nonneg (mul_nonneg h1d_pos.le (Real.sqrt_nonneg 2)) hp_pos.le) hlogp_pos.le
      rw [← Real.sqrt_sq hnn_lhs]
      exact Real.sqrt_le_sqrt hprod
    · -- Upper bound on T2(N) = √(S * log S)
      have hprod : S * Real.log S ≤ ((1 + δ) * Real.sqrt 2 * (p n : ℝ) * Real.log (p n : ℝ)) ^ 2 := by
        have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hfac : (1 + δ) * (2 + δ) ≤ (1 + δ) ^ 2 * 2 := by nlinarith only [hδ_pos, hδ_le]
        have hlogS_nn : 0 ≤ Real.log S := (mul_nonneg (by linarith only [hδ_le]) hlogp_pos.le).trans hlogS_lb
        calc S * Real.log S
            ≤ ((1 + δ) * (p n : ℝ) ^ 2 * Real.log (p n : ℝ)) * ((2 + δ) * Real.log (p n : ℝ)) :=
              mul_le_mul hS_ub hlogS_ub hlogS_nn (by positivity)
          _ = ((1 + δ) * (2 + δ)) * ((p n : ℝ) ^ 2 * (Real.log (p n : ℝ)) ^ 2) := by ring
          _ ≤ ((1 + δ) ^ 2 * 2) * ((p n : ℝ) ^ 2 * (Real.log (p n : ℝ)) ^ 2) :=
              mul_le_mul_of_nonneg_right hfac (by positivity)
          _ = ((1 + δ) * Real.sqrt 2 * (p n : ℝ) * Real.log (p n : ℝ)) ^ 2 := by
              rw [mul_pow, mul_pow, mul_pow, hsq2]; ring
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (1 + δ) * Real.sqrt 2 * (p n : ℝ) * Real.log (p n : ℝ))]
      exact Real.sqrt_le_sqrt hprod
  -- Step 4: Assemble all 7 conclusions!
  have hplogp_nn : 0 ≤ (p n : ℝ) * Real.log (p n : ℝ) := by positivity
  have h4_le_prod : (2 * Real.sqrt 2 - ε) * T2 N ≤ (4 - 2 * δ) * (p n : ℝ) * Real.log (p n : ℝ) := by
    have h1 : (2 * Real.sqrt 2 - ε) * ((1 + δ) * Real.sqrt 2) ≤ 4 - 2 * δ := by
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hs2_ge : (1 : ℝ) ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      have hε_term : 20 * δ ≤ ε * ((1 + δ) * Real.sqrt 2) := by
        have h1' : (1 : ℝ) ≤ (1 + δ) * Real.sqrt 2 := by nlinarith only [hs2_ge, hδ_pos]
        calc 20 * δ ≤ ε := hδ_eps
          _ ≤ ε * ((1 + δ) * Real.sqrt 2) := le_mul_of_one_le_right hε.le h1'
      nlinarith only [hsq2, hε_term, hδ_pos, hδ_le]
    by_cases hneg : 2 * Real.sqrt 2 - ε ≤ 0
    · exact (mul_nonpos_of_nonpos_of_nonneg hneg (Real.sqrt_nonneg _)).trans
        (mul_nonneg (mul_nonneg (by linarith only [hδ_le]) hp_pos.le) hlogp_pos.le)
    · push_neg at hneg
      calc (2 * Real.sqrt 2 - ε) * T2 N
          ≤ (2 * Real.sqrt 2 - ε) * ((1 + δ) * Real.sqrt 2 * (p n : ℝ) * Real.log (p n : ℝ)) :=
            mul_le_mul_of_nonneg_left hT2_bounds.2 hneg.le
        _ = ((2 * Real.sqrt 2 - ε) * ((1 + δ) * Real.sqrt 2)) * ((p n : ℝ) * Real.log (p n : ℝ)) := by ring
        _ ≤ (4 - 2 * δ) * ((p n : ℝ) * Real.log (p n : ℝ)) := mul_le_mul_of_nonneg_right h1 hplogp_nn
        _ = (4 - 2 * δ) * (p n : ℝ) * Real.log (p n : ℝ) := by ring
  have hprod_le_ub : (4 + 2 * δ) * (p n : ℝ) * Real.log (p n : ℝ) ≤ (2 * Real.sqrt 2 + ε) * T2 N := by
    have h1 : 4 + 2 * δ ≤ (2 * Real.sqrt 2 + ε) * ((1 - δ) * Real.sqrt 2) := by
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hs2_ge : (1 : ℝ) ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      have hε_term : 10 * δ ≤ ε * ((1 - δ) * Real.sqrt 2) := by
        have h1' : (1 / 2 : ℝ) ≤ (1 - δ) * Real.sqrt 2 := by nlinarith only [hs2_ge, hδ_le]
        calc 10 * δ = 20 * δ * (1 / 2) := by ring
          _ ≤ ε * ((1 - δ) * Real.sqrt 2) := mul_le_mul hδ_eps h1' (by norm_num) hε.le
      nlinarith only [hsq2, hε_term, hδ_pos, hδ_le]
    calc (4 + 2 * δ) * (p n : ℝ) * Real.log (p n : ℝ)
        = (4 + 2 * δ) * ((p n : ℝ) * Real.log (p n : ℝ)) := by ring
      _ ≤ ((2 * Real.sqrt 2 + ε) * ((1 - δ) * Real.sqrt 2)) * ((p n : ℝ) * Real.log (p n : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 hplogp_nn
      _ = (2 * Real.sqrt 2 + ε) * ((1 - δ) * Real.sqrt 2 * (p n : ℝ) * Real.log (p n : ℝ)) := by ring
      _ ≤ (2 * Real.sqrt 2 + ε) * T2 N :=
          mul_le_mul_of_nonneg_left hT2_bounds.1 (by positivity)
  have hΘ_prod_ub : Real.log (shannonCapacity G * shannonCapacity Gᶜ) ≤ (2 * Real.sqrt 2 + ε) * T2 N := by
    have hΘ1 : 0 < shannonCapacity G := by
      haveI : Nonempty (JohnsonVertex (r n) k) := ⟨huniv_ne.choose⟩
      exact lt_of_lt_of_le one_pos (one_le_shannonCapacity G)
    have hΘ2 : 0 < shannonCapacity Gᶜ := by
      haveI : Nonempty (JohnsonVertex (r n) k) := ⟨huniv_ne.choose⟩
      exact lt_of_lt_of_le one_pos (one_le_shannonCapacity Gᶜ)
    rw [Real.log_mul hΘ1.ne' hΘ2.ne']
    linarith only [hΘG_ub, hΘGc_ub, hprod_le_ub]
  refine ⟨?_, ?_, ?_, ?_, ?_, hΘ_prod_ub, ?_⟩
  · nlinarith only [hαG_lb, hδ_eps, hplogp_nn, hδ_pos]
  · nlinarith only [hΘG_ub, hδ_eps, hplogp_nn, hδ_pos]
  · nlinarith only [hαGc_lb, hδ_eps, hplogp_nn, hδ_pos]
  · nlinarith only [hΘGc_ub, hδ_eps, hplogp_nn, hδ_pos]
  · exact h4_le_prod.trans hprod_full
  · intro W hW
    have h1 := hprod_del W hW
    have h2 : Real.log ((indepNumber (inducedSubgraph G W) : ℝ) *
        (indepNumber (inducedSubgraph G W)ᶜ : ℝ)) ≤
        Real.log (shannonCapacity (inducedSubgraph G W) * shannonCapacity (inducedSubgraph G W)ᶜ) := by
      haveI : Nonempty { v : JohnsonVertex (r n) k // v ∈ W } := ⟨⟨hW.choose, hW.choose_spec⟩⟩
      have ha1 : (1 : ℝ) ≤ indepNumber (inducedSubgraph G W) := by exact_mod_cast one_le_indepNumber _
      have ha2 : (1 : ℝ) ≤ indepNumber (inducedSubgraph G W)ᶜ := by exact_mod_cast one_le_indepNumber _
      exact Real.log_le_log (by positivity)
        (mul_le_mul (le_shannonCapacity _) (le_shannonCapacity _)
          (by positivity) (le_trans (by positivity) (le_shannonCapacity _)))
    linarith only [h1, h2, h4_le_prod]

end InfoTheory.PaperProofs.ShannonCapacityComplementProduct
