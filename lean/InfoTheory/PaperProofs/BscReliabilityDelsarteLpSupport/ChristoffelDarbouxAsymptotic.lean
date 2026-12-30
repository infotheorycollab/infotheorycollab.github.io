import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.BinomialEntropyBounds
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.KrawtchoukJacobi
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.IntermediateValue
import Lean.Util.CollectAxioms

/-! Entropy normalization and least-root growth for the Christoffel–Darboux converse. -/

noncomputable section

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Filter Set
open scoped Topology

private lemma cd_tendsto_floor_ratio {τ : ℝ} (hτ : 0 ≤ τ) :
    Tendsto (fun n : ℕ => (⌊τ * (n : ℝ)⌋₊ : ℝ) / (n : ℝ)) atTop (𝓝 τ) :=
  (tendsto_nat_floor_mul_div_atTop hτ).comp tendsto_natCast_atTop_atTop

private lemma cd_tendsto_log2_nat_div :
    Tendsto (fun n : ℕ => log2 (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  simpa only [Function.comp_apply, id_eq, log2, div_right_comm, zero_div] using
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop).div_const (Real.log 2)

private lemma cd_tendsto_log2_succ_div :
    Tendsto (fun n : ℕ => log2 ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 0) := by
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hSucc := tendsto_atTop_add_const_right atTop (1 : ℝ) hNat
  have h := ((Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp hSucc).div_const (Real.log 2)
  simpa only [Function.comp_apply, pow_one, one_mul, add_neg_cancel_right, zero_div,
    log2, div_right_comm] using h

private lemma cd_floor_le {τ : ℝ} (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1) (n : ℕ) :
    ⌊τ * (n : ℝ)⌋₊ ≤ n := by
  have h₁ := Nat.floor_le (mul_nonneg hτ₀ (Nat.cast_nonneg n))
  have h₂ := mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) n) hτ₁
  exact_mod_cast h₁.trans h₂

/-- The exact exponential rate of the binomial coefficient at floor degrees. -/
theorem tendsto_log2_choose_floor {τ : ℝ} (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1) :
    Tendsto (fun n : ℕ => log2 (n.choose ⌊τ * (n : ℝ)⌋₊ : ℝ) / (n : ℝ)) atTop (𝓝 (h2 τ)) := by
  have hUpper : Tendsto (fun n : ℕ => h2 ((⌊τ * (n : ℝ)⌋₊ : ℝ) / (n : ℝ))) atTop (𝓝 (h2 τ)) :=
    continuous_h2.continuousAt.tendsto.comp (cd_tendsto_floor_ratio hτ₀)
  have hLower := hUpper.sub cd_tendsto_log2_succ_div
  rw [sub_zero] at hLower
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hLower hUpper
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have h := div_le_div_of_nonneg_right (log2_choose_lower (by omega : 0 < n) (cd_floor_le hτ₀ hτ₁ n)) hn0.le
    rw [sub_div, mul_comm (n : ℝ), mul_div_cancel_right₀ _ hn0.ne'] at h
    exact h
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have h := div_le_div_of_nonneg_right (log2_choose_upper (by omega : 0 < n) (cd_floor_le hτ₀ hτ₁ n)) hn0.le
    rw [mul_comm (n : ℝ), mul_div_cancel_right₀ _ hn0.ne'] at h
    exact h

private lemma cd_delta_pos {τ : ℝ} (hτ₁ : τ < 1 / 2) :
    0 < 1 / 2 - Real.sqrt (τ * (1 - τ)) := by
  apply sub_pos.mpr
  apply (Real.sqrt_lt' (show (0 : ℝ) < 1 / 2 by norm_num)).mpr
  nlinarith [sq_pos_of_ne_zero (show τ - 1 / 2 ≠ 0 by linarith)]

/-- The least root at degree `⌊τ n⌋ + 1` is eventually bounded below by a positive multiple of `n`. -/
theorem eventually_krawtchouk_smallestRoot_linear {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ≤ krawtchoukSmallestRoot n ⌊τ * (n : ℝ)⌋₊ := by
  let t (n : ℕ) := ⌊τ * (n : ℝ)⌋₊
  let q (n : ℕ) := (t n : ℝ) / (n : ℝ)
  let δ : ℝ := 1 / 2 - Real.sqrt (τ * (1 - τ))
  let g (n : ℕ) := 1 / 2 - Real.sqrt (q n * (1 - q n + (n : ℝ)⁻¹))
  have hδ : 0 < δ := cd_delta_pos hτ₁
  have ht : Tendsto t atTop atTop := tendsto_nat_floor_mul_atTop τ hτ₀
  have hq : Tendsto q atTop (𝓝 τ) := cd_tendsto_floor_ratio hτ₀.le
  have hInv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hnotQ : Tendsto (fun n : ℕ => 1 - q n + (n : ℝ)⁻¹) atTop (𝓝 (1 - τ)) := by
    simpa only [add_zero] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hq).add hInv
  have hG : Tendsto g atTop (𝓝 δ) :=
    (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub
      (Real.continuous_sqrt.continuousAt.tendsto.comp (hq.mul hnotQ))
  refine ⟨δ / 2, by positivity, ?_⟩
  filter_upwards [hG.eventually_const_lt (show δ / 2 < δ by linarith), tendsto_atTop.1 ht 1,
    eventually_ge_atTop (1 : ℕ)] with n hgn ht1 hn1
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2t : 2 * t n ≤ n := by
    have h₁ : (t n : ℝ) ≤ τ * (n : ℝ) := Nat.floor_le (mul_nonneg hτ₀.le hn0.le)
    have h₂ := mul_le_mul_of_nonneg_right hτ₁.le hn0.le
    have h₃ : (2 : ℝ) * (t n : ℝ) ≤ n := by linarith
    exact_mod_cast h₃
  have htn : t n ≤ n := by omega
  have hs : Real.sqrt ((t n : ℝ) * ((n - t n + 1 : ℕ) : ℝ)) / (n : ℝ) =
      Real.sqrt (q n * (1 - q n + (n : ℝ)⁻¹)) := by
    calc
      _ = Real.sqrt (((t n : ℝ) * ((n - t n + 1 : ℕ) : ℝ)) / (n : ℝ) ^ 2) := by
        rw [Real.sqrt_div (by positivity), Real.sqrt_sq hn0.le]
      _ = _ := by
        congr 1
        rw [Nat.cast_add, Nat.cast_sub htn, Nat.cast_one]
        unfold q
        field_simp [hn0.ne']
  have hRay := div_le_div_of_nonneg_right (krawtchoukSmallestRoot_ge_gershgorin ht1 h2t) hn0.le
  have hhalf : (n : ℝ) / 2 / (n : ℝ) = 1 / 2 := by field_simp [hn0.ne']
  rw [sub_div, hhalf, hs] at hRay
  exact ((lt_div_iff₀ hn0).mp (hgn.trans_le hRay)).le

private def cdPrefactorConstant (r : ℝ) : ℝ :=
  max 1 (Real.log ((1 + r) / (1 - r)) + Real.pi) * (1 + r⁻¹) ^ 2 / 2

/-- The printed shell envelope evaluated at the real cutoff `δ n`. -/
def christoffelDarbouxCutoffEnvelope (r z δ : ℝ) (n t : ℕ) : ℝ :=
  (n : ℝ) * cdPrefactorConstant r / (n.choose t : ℝ) * ((1 + r) ^ (2 * n) / r ^ (2 * t)) *
    (((1 - r) ^ 2) / ((1 + r) ^ 2 * z)) ^ (δ * (n : ℝ))

private lemma cd_cutoffEnvelope_log {n t : ℕ} {r z δ : ℝ} (hn : 0 < n) (ht : t ≤ n)
    (hr₀ : 0 < r) (hr₁ : r < 1) (hz : 0 < z) :
    log2 (christoffelDarbouxCutoffEnvelope r z δ n t) / (n : ℝ) =
      log2 (n : ℝ) / (n : ℝ) + log2 (cdPrefactorConstant r) / (n : ℝ) -
        log2 (n.choose t : ℝ) / (n : ℝ) + 2 * log2 (1 + r) -
          2 * ((t : ℝ) / (n : ℝ)) * log2 r + δ * log2 (((1 - r) ^ 2) / ((1 + r) ^ 2 * z)) := by
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hm : 0 < 1 - r := sub_pos.mpr hr₁
  have hp : 0 < 1 + r := by linarith
  have hc : 0 < cdPrefactorConstant r := by
    unfold cdPrefactorConstant
    exact div_pos (mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (by positivity)) (by norm_num)
  have hcB : 0 < (n.choose t : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos ht)
  have hbase : 0 < (1 - r) ^ 2 / ((1 + r) ^ 2 * z) := by positivity
  have hfirst := div_pos (mul_pos hn0 hc) hcB
  have hsecond : 0 < (1 + r) ^ (2 * n) / r ^ (2 * t) := by positivity
  unfold christoffelDarbouxCutoffEnvelope
  rw [log2_mul (mul_pos hfirst hsecond).ne' (Real.rpow_pos_of_pos hbase _).ne',
    log2_mul hfirst.ne' hsecond.ne', log2_div (mul_pos hn0 hc).ne' hcB.ne', log2_mul hn0.ne' hc.ne',
    log2_div (pow_pos hp _).ne' (pow_pos hr₀ _).ne', log2_pow, log2_pow, log2_rpow hbase]
  push_cast
  field_simp [hn0.ne']
  ring

private lemma cd_cutoff_log_base {τ z : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1 / 2)
    (hz₀ : 0 < z) (hz₁ : z < 1) :
    let r := Real.sqrt (τ / (1 - τ))
    let δ := 1 / 2 - Real.sqrt (τ * (1 - τ))
    2 * log2 (1 + r) + δ * log2 (((1 - r) ^ 2) / ((1 + r) ^ 2 * z)) =
      Gz z δ - log2 (1 - τ) := by
  intro r δ
  obtain ⟨hr₀, hr₁, _, hm, hp, _⟩ := cauchy_circle_r_identities hτ₀ hτ₁ hz₀ hz₁
  have hδ : 0 < δ := cd_delta_pos hτ₁
  have hδ₁ : 0 < 1 - δ := by dsimp [δ]; linarith [Real.sqrt_nonneg (τ * (1 - τ))]
  have hτ : 0 < 1 - τ := by linarith
  have hmr : 0 < 1 - r := sub_pos.mpr hr₁
  have hpr : 0 < 1 + r := by linarith
  have hLogMinus : log2 ((1 - r) ^ 2) = 1 + log2 δ - log2 (1 - τ) := by
    rw [show (1 - r) ^ 2 = 2 * δ / (1 - τ) from hm,
      log2_div (by positivity) hτ.ne', log2_mul (by norm_num) hδ.ne', log2_two]
  have hLogPlus : log2 ((1 + r) ^ 2) = 1 + log2 (1 - δ) - log2 (1 - τ) := by
    rw [show (1 + r) ^ 2 = 2 * (1 - δ) / (1 - τ) from hp,
      log2_div (by positivity) hτ.ne', log2_mul (by norm_num) hδ₁.ne', log2_two]
  have hpow : 2 * log2 (1 + r) = log2 ((1 + r) ^ 2) := by
    simpa only [Nat.cast_ofNat] using (log2_pow (1 + r) 2).symm
  rw [hpow, log2_div (pow_pos hmr _).ne' (mul_pos (pow_pos hpr _) hz₀).ne',
    log2_mul (pow_pos hpr _).ne' hz₀.ne', hLogMinus, hLogPlus, Gz, bParam, h2_eq]
  ring

/-- The printed entropy exponent of the full shell envelope at its upper endpoint. -/
theorem tendsto_christoffelDarbouxCutoffEnvelope {τ τ' z : ℝ}
    (hτ₀ : 0 < τ) (hτ₁ : τ < 1 / 2) (hτ'₀ : 0 < τ') (hτ'₁ : τ' < 1 / 2)
    (hz₀ : 0 < z) (hz₁ : z < 1) :
    let r := Real.sqrt (τ' / (1 - τ'))
    let δ := 1 / 2 - Real.sqrt (τ' * (1 - τ'))
    Tendsto (fun n : ℕ => log2 (christoffelDarbouxCutoffEnvelope r z δ n ⌊τ * (n : ℝ)⌋₊) / (n : ℝ))
      atTop (𝓝 (Gz z δ - h2 τ - 2 * τ * log2 r - log2 (1 - τ'))) := by
  intro r δ
  obtain ⟨hr₀, hr₁, _, _, _, _⟩ := cauchy_circle_r_identities hτ'₀ hτ'₁ hz₀ hz₁
  let t (n : ℕ) := ⌊τ * (n : ℝ)⌋₊
  let L : ℝ := δ * log2 (((1 - r) ^ 2) / ((1 + r) ^ 2 * z))
  have hC : Tendsto (fun n : ℕ => log2 (n : ℝ) / (n : ℝ) + log2 (cdPrefactorConstant r) / (n : ℝ))
      atTop (𝓝 0) := by
    simpa only [add_zero] using cd_tendsto_log2_nat_div.add
      (tendsto_const_div_atTop_nhds_zero_nat (log2 (cdPrefactorConstant r)))
  have hChoose := tendsto_log2_choose_floor hτ₀.le (by linarith : τ ≤ 1)
  have hRate : Tendsto (fun n : ℕ => 2 * ((t n : ℝ) / (n : ℝ)) * log2 r) atTop (𝓝 (2 * τ * log2 r)) :=
    ((cd_tendsto_floor_ratio hτ₀.le).const_mul 2).mul_const (log2 r)
  have hTotal := (((hC.sub hChoose).add_const (2 * log2 (1 + r))).sub hRate).add_const L
  have hTarget : 0 - h2 τ + 2 * log2 (1 + r) - 2 * τ * log2 r + L =
      Gz z δ - h2 τ - 2 * τ * log2 r - log2 (1 - τ') := by
    have h := cd_cutoff_log_base hτ'₀ hτ'₁ hz₀ hz₁
    change 2 * log2 (1 + r) + L = Gz z δ - log2 (1 - τ') at h
    linarith only [h]
  rw [hTarget] at hTotal
  apply hTotal.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  exact (cd_cutoffEnvelope_log (by omega : 0 < n) (cd_floor_le hτ₀.le (by linarith) n) hr₀ hr₁ hz₀).symm

private def cdDistanceArg (x : ℝ) : ℝ := 1 / 2 - Real.sqrt (x * (1 - x))

private lemma cdDistanceArg_continuous : Continuous cdDistanceArg :=
  continuous_const.sub (Real.continuous_sqrt.comp (continuous_id.mul (continuous_const.sub continuous_id)))

private lemma cdDistanceArg_mem {x : ℝ} (_hx : x ∈ Icc (0 : ℝ) (1 / 2)) :
    cdDistanceArg x ∈ Icc (0 : ℝ) (1 / 2) := by
  constructor
  · have hs : Real.sqrt (x * (1 - x)) ≤ 1 / 2 := (Real.sqrt_le_left (by norm_num)).mpr (by
      nlinarith [sq_nonneg (x - 1 / 2)])
    exact sub_nonneg.mpr hs
  · exact sub_le_self _ (Real.sqrt_nonneg _)

private lemma cdDistanceArg_mem_open {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) (1 / 2)) :
    cdDistanceArg x ∈ Ioo (0 : ℝ) (1 / 2) := by
  have hpos : 0 < x * (1 - x) := mul_pos hx.1 (by linarith [hx.2])
  exact ⟨cd_delta_pos hx.2, sub_lt_self _ (Real.sqrt_pos.mpr hpos)⟩

private lemma cdDistanceArg_involution {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (1 / 2)) :
    cdDistanceArg (cdDistanceArg x) = x := by
  unfold cdDistanceArg
  have hs := Real.sq_sqrt (show 0 ≤ x * (1 - x) from mul_nonneg hx.1 (by linarith [hx.2]))
  have h : (1 / 2 - Real.sqrt (x * (1 - x))) * (1 - (1 / 2 - Real.sqrt (x * (1 - x)))) =
      (1 / 2 - x) ^ 2 := by nlinarith only [hs]
  rw [h, Real.sqrt_sq (sub_nonneg.mpr hx.2)]
  ring

private lemma cdDistanceArg_antitone : AntitoneOn cdDistanceArg (Icc (0 : ℝ) (1 / 2)) := by
  intro x hx y hy hxy
  apply sub_le_sub_left (Real.sqrt_le_sqrt ?_) _
  nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ 1 - x - y by linarith [hx.2, hy.2])]

/-- Every interior rate has an interior inverse under the increasing branch of binary entropy. -/
theorem exists_cd_entropy_inverse {R : ℝ} (hR : R ∈ Ioo (0 : ℝ) 1) :
    ∃ τR ∈ Ioo (0 : ℝ) (1 / 2), h2 τR = R := by
  have hMem : R ∈ Ioo (h2 0) (h2 (1 / 2)) := by simpa only [h2_zero, h2_half] using hR
  exact intermediate_value_Ioo (show (0 : ℝ) ≤ 1 / 2 by norm_num) continuous_h2.continuousOn hMem

/-- Applying the distance transform to the clipped entropy argument gives the printed cutoff. -/
theorem cd_identify_mrrw_cutoff {z R τR dLP : ℝ} (hz₀ : 0 < z) (hz₁ : z < 1)
    (hτR : τR ∈ Ioo (0 : ℝ) (1 / 2)) (hEnt : h2 τR = R)
    (hd : dLP ∈ Icc (0 : ℝ) (1 / 2)) (hMRRW : MRRW1 dLP = R) :
    1 / 2 - Real.sqrt (min τR (tau1 z) * (1 - min τR (tau1 z))) = max (qParam z) dLP := by
  have hEntEq : h2 (cdDistanceArg dLP) = h2 τR := hMRRW.trans hEnt.symm
  have hdτ : cdDistanceArg dLP = τR :=
    h2_strictMonoOn.injOn (cdDistanceArg_mem hd) (Ioo_subset_Icc_self hτR) hEntEq
  have hdInv : cdDistanceArg τR = dLP := by rw [← hdτ, cdDistanceArg_involution hd]
  have hq : qParam z ∈ Ioo (0 : ℝ) (1 / 2) := ⟨qParam_pos hz₀, qParam_lt_half hz₀ hz₁⟩
  have hτ₁eq : tau1 z = cdDistanceArg (qParam z) := tau1_eq_mrrw1_arg hz₀
  have hτ₁ : tau1 z ∈ Icc (0 : ℝ) (1 / 2) := by
    rw [hτ₁eq]
    exact cdDistanceArg_mem (Ioo_subset_Icc_self hq)
  have hqInv : cdDistanceArg (tau1 z) = qParam z := by
    rw [hτ₁eq, cdDistanceArg_involution (Ioo_subset_Icc_self hq)]
  change cdDistanceArg (min τR (tau1 z)) = _
  rcases le_total τR (tau1 z) with h | h
  · have hAnti := cdDistanceArg_antitone (Ioo_subset_Icc_self hτR) hτ₁ h
    rw [hqInv, hdInv] at hAnti
    rw [min_eq_left h, max_eq_right hAnti, hdInv]
  · have hAnti := cdDistanceArg_antitone hτ₁ (Ioo_subset_Icc_self hτR) h
    rw [hqInv, hdInv] at hAnti
    rw [min_eq_right h, max_eq_left hAnti, hqInv]

private lemma cd_log_radius_continuousAt {x : ℝ} (hx₀ : 0 < x) (hx₁ : x < 1) :
    ContinuousAt (fun y : ℝ => log2 (Real.sqrt (y / (1 - y)))) x := by
  have hden : 0 < 1 - x := sub_pos.mpr hx₁
  have hArg : ContinuousAt (fun y : ℝ => y / (1 - y)) x :=
    continuousAt_id.div (continuousAt_const.sub continuousAt_id) hden.ne'
  have hSqrt : ContinuousAt (fun y : ℝ => Real.sqrt (y / (1 - y))) x :=
    Real.continuous_sqrt.continuousAt.comp hArg
  have hnonzero := (Real.sqrt_pos.mpr (div_pos hx₀ hden)).ne'
  have hLog : ContinuousAt (Real.log ∘ fun y : ℝ => Real.sqrt (y / (1 - y))) x :=
    ContinuousAt.comp (f := fun y : ℝ => Real.sqrt (y / (1 - y))) (Real.continuousAt_log hnonzero) hSqrt
  exact hLog.div_const (Real.log 2)

private lemma cd_Gz_continuous (z : ℝ) : Continuous (Gz z) :=
  ((continuous_const.mul continuous_id).add continuous_const).sub continuous_h2

/-- Sending the contour rate up to the degree rate cancels the entropy-radius correction. -/
theorem cd_remove_contour_rate {U z R τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1 / 2)
    (hbound : ∀ τ' ∈ Ioo (0 : ℝ) τ,
      U ≤ Gz z (1 / 2 - Real.sqrt (τ' * (1 - τ'))) - R - h2 τ -
        2 * τ * log2 (Real.sqrt (τ' / (1 - τ'))) - log2 (1 - τ')) :
    U ≤ Gz z (1 / 2 - Real.sqrt (τ * (1 - τ))) - R := by
  let f (y : ℝ) := Gz z (cdDistanceArg y) - R - h2 τ -
    2 * τ * log2 (Real.sqrt (y / (1 - y))) - log2 (1 - y)
  have hτ₁' : τ < 1 := by linarith
  have hF₁ : ContinuousAt (fun y => Gz z (cdDistanceArg y)) τ :=
    ((cd_Gz_continuous z).comp cdDistanceArg_continuous).continuousAt
  have hF₂ : ContinuousAt (fun y : ℝ => log2 (1 - y)) τ :=
    ((Real.continuousAt_log (sub_pos.mpr hτ₁').ne').comp
      (continuousAt_const.sub continuousAt_id)).div_const (Real.log 2)
  have hF : ContinuousAt f τ :=
    (((hF₁.sub_const R).sub_const (h2 τ)).sub
      ((cd_log_radius_continuousAt hτ₀ hτ₁').const_mul (2 * τ))).sub hF₂
  have hU : U ≤ f τ := ge_of_tendsto (hF.continuousWithinAt (s := Iio τ)) (by
    filter_upwards [Ioo_mem_nhdsLT hτ₀] with y hy
    exact hbound y hy)
  have hCancel := cd_exponent_cancellation hτ₀ hτ₁'
  dsimp [f, cdDistanceArg] at hU
  linarith only [hU, hCancel]

/-- Sending the degree rate up to its clipped inverse gives the exact asymptotic scalar converse. -/
theorem cd_finish_scalar_upper_bound {U z R τR dLP : ℝ} (hz₀ : 0 < z) (hz₁ : z < 1)
    (hτR : τR ∈ Ioo (0 : ℝ) (1 / 2)) (hEnt : h2 τR = R)
    (hd : dLP ∈ Icc (0 : ℝ) (1 / 2)) (hMRRW : MRRW1 dLP = R)
    (hbound : ∀ τ ∈ Ioo (0 : ℝ) (min τR (tau1 z)), ∀ τ' ∈ Ioo (0 : ℝ) τ,
      U ≤ Gz z (1 / 2 - Real.sqrt (τ' * (1 - τ'))) - R - h2 τ -
        2 * τ * log2 (Real.sqrt (τ' / (1 - τ'))) - log2 (1 - τ')) :
    U ≤ Gz z (max (qParam z) dLP) - R := by
  let τStar := min τR (tau1 z)
  have hq : qParam z ∈ Ioo (0 : ℝ) (1 / 2) := ⟨qParam_pos hz₀, qParam_lt_half hz₀ hz₁⟩
  have hτ₁eq : tau1 z = cdDistanceArg (qParam z) := tau1_eq_mrrw1_arg hz₀
  have hτ₁ : 0 < tau1 z := by rw [hτ₁eq]; exact (cdDistanceArg_mem_open hq).1
  have hStar₀ : 0 < τStar := lt_min hτR.1 hτ₁
  have hStar₁ : τStar < 1 / 2 := (min_le_left τR (tau1 z)).trans_lt hτR.2
  have hF : Continuous (fun τ : ℝ => Gz z (cdDistanceArg τ) - R) :=
    ((cd_Gz_continuous z).comp cdDistanceArg_continuous).sub continuous_const
  have hU : U ≤ Gz z (cdDistanceArg τStar) - R := ge_of_tendsto
    (hF.continuousAt.continuousWithinAt (s := Iio τStar)) (by
      filter_upwards [Ioo_mem_nhdsLT hStar₀] with τ hτ
      exact cd_remove_contour_rate hτ.1 (hτ.2.trans hStar₁) (hbound τ hτ))
  have hCut : cdDistanceArg τStar = max (qParam z) dLP := cd_identify_mrrw_cutoff hz₀ hz₁ hτR hEnt hd hMRRW
  rwa [hCut] at hU


end InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Lean InfoTheory.PaperProofs.BscReliabilityDelsarteLp in
run_cmd do
  for decl in [``tendsto_log2_choose_floor, ``eventually_krawtchouk_smallestRoot_linear,
      ``tendsto_christoffelDarbouxCutoffEnvelope, ``exists_cd_entropy_inverse,
      ``cd_identify_mrrw_cutoff, ``cd_remove_contour_rate, ``cd_finish_scalar_upper_bound] do
    let axs ← collectAxioms decl
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
