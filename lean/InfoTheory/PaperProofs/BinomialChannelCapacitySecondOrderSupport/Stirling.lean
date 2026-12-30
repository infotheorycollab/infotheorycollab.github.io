import InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrderSupport.Elementary

/-! # Enveloping bounds for `ln s!`, `H_s`, and the sequences `d_s`, `q_s` (eq. (12)) -/

open Filter Topology
open scoped BigOperators Nat

namespace InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrder

/-! ### Bounds for `ln(1+1/s)` -/

lemma log_step_bounds {s : ℝ} (hs : 1 ≤ s) :
    2 * (1 / (2 * s + 1)) * (1 + (1 / (2 * s + 1)) ^ 2 / 3 + (1 / (2 * s + 1)) ^ 4 / 5) ≤
        Real.log (1 + s⁻¹) ∧
      Real.log (1 + s⁻¹) ≤
        2 * (1 / (2 * s + 1)) * (1 + (1 / (2 * s + 1)) ^ 2 / 3 + (1 / (2 * s + 1)) ^ 4 / 5) +
          2 / 7 * (1 / (2 * s + 1)) ^ 7 * (1 - (1 / (2 * s + 1)) ^ 2)⁻¹ := by
  have h := Real.hasSum_log_one_add_inv (by linarith : 0 < s)
  set z := 1 / (2 * s + 1) with hz
  have hz0 : 0 < z := by positivity
  have hz1 : z < 1 := by rw [hz, div_lt_one (by positivity)]; linarith
  have h3 := (hasSum_nat_add_iff' 3).2 h
  have e : ∑ i ∈ Finset.range 3, (2 : ℝ) * (1 / (2 * (i : ℝ) + 1)) * z ^ (2 * i + 1) =
      2 * z * (1 + z ^ 2 / 3 + z ^ 4 / 5) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; push_cast; ring
  rw [e] at h3
  have hgeo : HasSum (fun k : ℕ => 2 / 7 * z ^ 7 * (z ^ 2) ^ k) (2 / 7 * z ^ 7 * (1 - z ^ 2)⁻¹) :=
    (hasSum_geometric_of_lt_one (by positivity) (by nlinarith)).mul_left _
  constructor
  · have := h3.nonneg fun k => by positivity
    linarith
  · have := hasSum_le (fun k => ?_) h3 hgeo
    · linarith
    · have hk : (1 : ℝ) / (2 * ((k + 3 : ℕ) : ℝ) + 1) ≤ 1 / 7 := by
        apply one_div_le_one_div_of_le (by norm_num); push_cast
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        linarith
      calc 2 * (1 / (2 * ((k + 3 : ℕ) : ℝ) + 1)) * z ^ (2 * (k + 3) + 1)
          ≤ 2 * (1 / 7) * z ^ (2 * (k + 3) + 1) := by gcongr
        _ = 2 / 7 * z ^ 7 * (z ^ 2) ^ k := by rw [← pow_mul]; ring

lemma nonneg_of_telescope {f : ℕ → ℝ} (h : ∀ s, 1 ≤ s → f (s + 1) ≤ f s)
    (hl : Tendsto f atTop (𝓝 0)) {s : ℕ} (hs : 1 ≤ s) : 0 ≤ f s := by
  have h1 : ∀ m, f (s + m) ≤ f s := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => exact (h (s + m) (by omega)).trans ih
  refine le_of_tendsto hl ?_
  filter_upwards [eventually_ge_atTop s] with n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  exact h1 m

/-! ### Stirling remainder -/

/-- `ϱ_s = ln s! - (s ln s - s + ½ ln(2πs))`. -/
noncomputable def rho (s : ℕ) : ℝ :=
  Real.log (s ! : ℝ) - (s * Real.log s - s + Real.log (2 * Real.pi * s) / 2)

lemma rho_eq {s : ℕ} (hs : 1 ≤ s) :
    rho s = Real.log (Stirling.stirlingSeq s) - Real.log √Real.pi := by
  have h0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hpi := Real.pi_pos
  rw [Stirling.log_stirlingSeq_formula, Real.log_sqrt hpi.le, Real.log_div h0.ne'
    (Real.exp_ne_zero 1), Real.log_exp, Real.log_mul two_ne_zero h0.ne']
  unfold rho
  rw [Real.log_mul (by positivity) h0.ne', Real.log_mul two_ne_zero hpi.ne']; ring

lemma tendsto_rho : Tendsto rho atTop (𝓝 0) := by
  have h := (Stirling.tendsto_stirlingSeq_sqrt_pi.log (by positivity)).sub_const (Real.log √Real.pi)
  rw [sub_self] at h
  exact h.congr' ((eventually_ge_atTop 1).mono fun s hs => (rho_eq hs).symm)

lemma log_succ_sub {s : ℕ} (hs : 1 ≤ s) :
    Real.log ((s + 1 : ℕ) : ℝ) = Real.log s + Real.log (1 + (s : ℝ)⁻¹) := by
  have h0 : (0 : ℝ) < s := by exact_mod_cast hs
  rw [← Real.log_mul h0.ne' (by positivity)]
  congr 1; push_cast; field_simp

lemma rho_sub {s : ℕ} (hs : 1 ≤ s) :
    rho s - rho (s + 1) = ((s : ℝ) + 1 / 2) * Real.log (1 + (s : ℝ)⁻¹) - 1 := by
  have h0 : (0 : ℝ) < s := by exact_mod_cast hs
  have h1 : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := by positivity
  have hpi := Real.pi_pos
  unfold rho
  rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul h1.ne' (by positivity),
    Real.log_mul (by positivity) h1.ne', Real.log_mul (by positivity) h0.ne', log_succ_sub hs]
  push_cast; ring

/-- Rational certificate for the upper bound in `rho_le`. -/
lemma cert_rho {x : ℝ} (hx : 0 < x) :
    (x + 1 / 2) * (2 * (1 / (2 * x + 1)) * (1 + (1 / (2 * x + 1)) ^ 2 / 3 +
      (1 / (2 * x + 1)) ^ 4 / 5) + 2 / 7 * (1 / (2 * x + 1)) ^ 7 *
      (1 - (1 / (2 * x + 1)) ^ 2)⁻¹) - 1 ≤ 1 / (12 * x) - 1 / (12 * (x + 1)) := by
  have hz : (1 : ℝ) - (1 / (2 * x + 1)) ^ 2 = 4 * x * (x + 1) / (2 * x + 1) ^ 2 := by
    field_simp; ring
  have e : 1 / (12 * x) - 1 / (12 * (x + 1)) - ((x + 1 / 2) * (2 * (1 / (2 * x + 1)) *
      (1 + (1 / (2 * x + 1)) ^ 2 / 3 + (1 / (2 * x + 1)) ^ 4 / 5) +
      2 / 7 * (1 / (2 * x + 1)) ^ 7 * (4 * x * (x + 1) / (2 * x + 1) ^ 2)⁻¹) - 1) =
      (14 * x ^ 2 + 14 * x + 5) / (105 * x * (x + 1) * (2 * x + 1) ^ 4) := by
    field_simp; ring
  have h : 0 ≤ (14 * x ^ 2 + 14 * x + 5) / (105 * x * (x + 1) * (2 * x + 1) ^ 4) := by positivity
  rw [hz]; linarith

/-- Rational certificate for the upper bound in `epsH_le`. -/
lemma cert_eps {x : ℝ} (hx : 0 < x) :
    2 * (1 / (2 * x + 1)) * (1 + (1 / (2 * x + 1)) ^ 2 / 3 + (1 / (2 * x + 1)) ^ 4 / 5) +
      2 / 7 * (1 / (2 * x + 1)) ^ 7 * (1 - (1 / (2 * x + 1)) ^ 2)⁻¹ - 1 / (x + 1) ≤
    (1 / (2 * x) - 1 / (12 * x ^ 2) + 1 / (120 * x ^ 4)) -
      (1 / (2 * (x + 1)) - 1 / (12 * (x + 1) ^ 2) + 1 / (120 * (x + 1) ^ 4)) := by
  have hz : (1 : ℝ) - (1 / (2 * x + 1)) ^ 2 = 4 * x * (x + 1) / (2 * x + 1) ^ 2 := by
    field_simp; ring
  have e : (1 / (2 * x) - 1 / (12 * x ^ 2) + 1 / (120 * x ^ 4)) -
      (1 / (2 * (x + 1)) - 1 / (12 * (x + 1) ^ 2) + 1 / (120 * (x + 1) ^ 4)) -
      (2 * (1 / (2 * x + 1)) * (1 + (1 / (2 * x + 1)) ^ 2 / 3 + (1 / (2 * x + 1)) ^ 4 / 5) +
        2 / 7 * (1 / (2 * x + 1)) ^ 7 * (4 * x * (x + 1) / (2 * x + 1) ^ 2)⁻¹ - 1 / (x + 1)) =
      (640 * x ^ 6 + 1920 * x ^ 5 + 2354 * x ^ 4 + 1508 * x ^ 3 + 532 * x ^ 2 + 98 * x + 7) /
        (840 * x ^ 4 * (x + 1) ^ 4 * (2 * x + 1) ^ 5) := by
    field_simp; ring
  have h : 0 ≤ (640 * x ^ 6 + 1920 * x ^ 5 + 2354 * x ^ 4 + 1508 * x ^ 3 + 532 * x ^ 2 +
      98 * x + 7) / (840 * x ^ 4 * (x + 1) ^ 4 * (2 * x + 1) ^ 5) := by positivity
  rw [hz]; linarith

theorem rho_le {s : ℕ} (hs : 1 ≤ s) : rho s ≤ 1 / (12 * s) := by
  have hlim : Tendsto (fun s : ℕ => 1 / (12 * (s : ℝ)) - rho s) atTop (𝓝 0) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat (1 / 12 : ℝ)).sub tendsto_rho
    rw [sub_zero] at this
    exact this.congr fun s => by rw [div_div]
  have := nonneg_of_telescope (fun t ht => ?_) hlim hs
  · linarith
  · have h1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
    have h0 : (0 : ℝ) < t := by linarith
    have a := rho_sub ht
    have b := (log_step_bounds h1).2
    set L := Real.log (1 + (t : ℝ)⁻¹)
    have b2 := mul_le_mul_of_nonneg_left b (by linarith : (0 : ℝ) ≤ t + 1 / 2)
    have c := cert_rho h0
    push_cast; linarith

theorem le_rho {s : ℕ} (hs : 1 ≤ s) : 1 / (12 * s) - 1 / (360 * (s : ℝ) ^ 3) ≤ rho s := by
  have hlim : Tendsto (fun s : ℕ => rho s - (1 / (12 * (s : ℝ)) - 1 / (360 * (s : ℝ) ^ 3)))
      atTop (𝓝 0) := by
    have h1 := (tendsto_const_div_atTop_nhds_zero_nat (1 / 12 : ℝ))
    have h2 : Tendsto (fun s : ℕ => (1 / 360 : ℝ) / (s : ℝ) ^ 3) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop)
    have := tendsto_rho.sub (h1.sub h2)
    simp only [sub_zero] at this
    exact this.congr fun s => by rw [div_div, div_div]
  have := nonneg_of_telescope (fun t ht => ?_) hlim hs
  · linarith
  · have h1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
    have h0 : (0 : ℝ) < t := by linarith
    have a := rho_sub ht
    have b := (log_step_bounds h1).1
    set L := Real.log (1 + (t : ℝ)⁻¹)
    have b2 := mul_le_mul_of_nonneg_left b (by linarith : (0 : ℝ) ≤ t + 1 / 2)
    have e : (t + 1 / 2) * (2 * (1 / (2 * t + 1)) *
        (1 + (1 / (2 * t + 1)) ^ 2 / 3 + (1 / (2 * t + 1)) ^ 4 / 5)) - 1 -
        (1 / (12 * (t : ℝ)) - 1 / (360 * (t : ℝ) ^ 3) -
          (1 / (12 * (t + 1)) - 1 / (360 * ((t : ℝ) + 1) ^ 3))) =
        ((t : ℝ) ^ 2 + t + 1) * (10 * t ^ 2 + 10 * t + 1) /
          (360 * t ^ 3 * (t + 1) ^ 3 * (2 * t + 1) ^ 4) := by
      field_simp; ring
    have : 0 ≤ ((t : ℝ) ^ 2 + t + 1) * (10 * t ^ 2 + 10 * t + 1) /
          (360 * t ^ 3 * (t + 1) ^ 3 * (2 * t + 1) ^ 4) := by positivity
    push_cast; linarith

/-! ### Harmonic remainder -/

/-- `H_s - ln s - γ`. -/
noncomputable def epsH (s : ℕ) : ℝ := Hn s - Real.log s - Real.eulerMascheroniConstant

lemma tendsto_epsH : Tendsto epsH atTop (𝓝 0) := by
  have h := Real.tendsto_harmonic_sub_log.sub_const Real.eulerMascheroniConstant
  rw [sub_self] at h
  exact h.congr fun s => by unfold epsH; rw [Hn_eq_harmonic]

lemma epsH_sub {s : ℕ} (hs : 1 ≤ s) :
    epsH s - epsH (s + 1) = Real.log (1 + (s : ℝ)⁻¹) - 1 / ((s : ℝ) + 1) := by
  unfold epsH; rw [Hn_succ, log_succ_sub hs]; ring

lemma tendsto_inv_pow (c : ℝ) {k : ℕ} (hk : k ≠ 0) :
    Tendsto (fun s : ℕ => c / (s : ℝ) ^ k) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop ((tendsto_pow_atTop hk).comp tendsto_natCast_atTop_atTop)

theorem le_epsH {s : ℕ} (hs : 1 ≤ s) : 1 / (2 * s) - 1 / (12 * (s : ℝ) ^ 2) ≤ epsH s := by
  have hlim : Tendsto (fun s : ℕ => epsH s - (1 / (2 * (s : ℝ)) - 1 / (12 * (s : ℝ) ^ 2)))
      atTop (𝓝 0) := by
    have := tendsto_epsH.sub ((tendsto_inv_pow (1 / 2) one_ne_zero).sub
      (tendsto_inv_pow (1 / 12) two_ne_zero))
    simp only [sub_zero, pow_one] at this
    exact this.congr fun s => by rw [div_div, div_div]
  have := nonneg_of_telescope (fun t ht => ?_) hlim hs
  · linarith
  · have h1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
    have h0 : (0 : ℝ) < t := by linarith
    have a := epsH_sub ht
    have b := (log_step_bounds h1).1
    set L := Real.log (1 + (t : ℝ)⁻¹)
    have e : 2 * (1 / (2 * t + 1)) *
        (1 + (1 / (2 * t + 1)) ^ 2 / 3 + (1 / (2 * t + 1)) ^ 4 / 5) - 1 / (t + 1) -
        (1 / (2 * (t : ℝ)) - 1 / (12 * (t : ℝ) ^ 2) -
          (1 / (2 * (t + 1)) - 1 / (12 * ((t : ℝ) + 1) ^ 2))) =
        (64 * (t : ℝ) ^ 4 + 128 * t ^ 3 + 94 * t ^ 2 + 30 * t + 5) /
          (60 * t ^ 2 * (t + 1) ^ 2 * (2 * t + 1) ^ 5) := by
      field_simp; ring
    have : 0 ≤ (64 * (t : ℝ) ^ 4 + 128 * t ^ 3 + 94 * t ^ 2 + 30 * t + 5) /
          (60 * t ^ 2 * (t + 1) ^ 2 * (2 * t + 1) ^ 5) := by positivity
    push_cast; linarith

theorem epsH_le {s : ℕ} (hs : 1 ≤ s) :
    epsH s ≤ 1 / (2 * s) - 1 / (12 * (s : ℝ) ^ 2) + 1 / (120 * (s : ℝ) ^ 4) := by
  have hlim : Tendsto (fun s : ℕ => 1 / (2 * (s : ℝ)) - 1 / (12 * (s : ℝ) ^ 2) +
      1 / (120 * (s : ℝ) ^ 4) - epsH s) atTop (𝓝 0) := by
    have := (((tendsto_inv_pow (1 / 2) one_ne_zero).sub (tendsto_inv_pow (1 / 12) two_ne_zero)).add
      (tendsto_inv_pow (1 / 120) four_ne_zero)).sub tendsto_epsH
    simp only [sub_zero, add_zero, pow_one] at this
    exact this.congr fun s => by rw [div_div, div_div, div_div]
  have := nonneg_of_telescope (fun t ht => ?_) hlim hs
  · linarith
  · have h1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
    have h0 : (0 : ℝ) < t := by linarith
    have a := epsH_sub ht
    have b := (log_step_bounds h1).2
    set L := Real.log (1 + (t : ℝ)⁻¹)
    have c := cert_eps h0
    push_cast; linarith

/-! ### The bounds (12) -/

/-- `c_s = (2πes)^{-1/2}`. -/
noncomputable def cc (s : ℕ) : ℝ := 1 / √(2 * Real.pi * Real.exp 1 * s)

lemma cc_pos {s : ℕ} (hs : 1 ≤ s) : 0 < cc s := by
  have h0 : (0 : ℝ) < s := by exact_mod_cast hs
  have := Real.pi_pos
  unfold cc; positivity

lemma log_cc {s : ℕ} (hs : 1 ≤ s) : Real.log (cc s) = -(1 + Real.log (2 * Real.pi * s)) / 2 := by
  have h0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hpi := Real.pi_pos
  unfold cc
  rw [one_div, Real.log_inv, Real.log_sqrt (by positivity),
    show 2 * Real.pi * Real.exp 1 * s = Real.exp 1 * (2 * Real.pi * s) by ring,
    Real.log_mul (Real.exp_ne_zero 1) (by positivity), Real.log_exp]; ring

lemma log_factorial_eq (s : ℕ) :
    Real.log (s ! : ℝ) = s * Real.log s - s + Real.log (2 * Real.pi * s) / 2 + rho s := by
  unfold rho; ring

lemma log_dd {s : ℕ} (hs : 1 ≤ s) :
    Real.log (dd s / cc s) = s * epsH s - 1 / 2 - rho s := by
  rw [Real.log_div (dd_pos s).ne' (cc_pos hs).ne', log_cc hs]
  unfold dd
  rw [Real.log_div (Real.exp_ne_zero _) (by positivity), Real.log_exp, log_factorial_eq, hh_eq s hs]
  unfold epsH; ring

lemma log_qq {s : ℕ} (hs : 1 ≤ s) : Real.log (qq s / cc s) = rho (2 * s) - 2 * rho s := by
  have h0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hpi := Real.pi_pos
  have hc : (((2 * s).choose s : ℕ) : ℝ) = ((2 * s)! : ℝ) / ((s ! : ℝ) * (s ! : ℝ)) := by
    rw [Nat.cast_choose ℝ (by omega : s ≤ 2 * s), show 2 * s - s = s by omega]
  rw [Real.log_div (qq_pos s).ne' (cc_pos hs).ne', log_cc hs]
  unfold qq
  have e1 : Real.log (((2 * s)! : ℝ) / ((s ! : ℝ) * (s ! : ℝ))) =
      Real.log ((2 * s)! : ℝ) - (Real.log (s ! : ℝ) + Real.log (s ! : ℝ)) := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  have e2 : Real.log ((4 : ℝ) ^ s) = s * (2 * Real.log 2) := by
    rw [Real.log_pow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have e3 : Real.log (1 / √(2 * Real.exp 1)) = -((Real.log 2 + 1) / 2) := by
    rw [one_div, Real.log_inv, Real.log_sqrt (by positivity), Real.log_mul two_ne_zero
      (Real.exp_ne_zero 1), Real.log_exp]
  have e4 : Real.log (2 * Real.pi * ((2 * s : ℕ) : ℝ)) =
      Real.log 2 + Real.log (2 * Real.pi * (s : ℝ)) := by
    rw [← Real.log_mul two_ne_zero (by positivity)]; push_cast; congr 1; ring
  have e5 : Real.log ((2 * s : ℕ) : ℝ) = Real.log 2 + Real.log (s : ℝ) := by
    push_cast; rw [Real.log_mul two_ne_zero h0.ne']
  have e6 : Real.log (2 * Real.pi * (s : ℝ)) = Real.log (2 * Real.pi) + Real.log (s : ℝ) :=
    Real.log_mul (by positivity) h0.ne'
  rw [hc, Real.log_mul (by positivity) (by positivity), e3,
    Real.log_div (by positivity) (by positivity), e1, e2, log_factorial_eq, log_factorial_eq,
    e4, e5, e6]
  push_cast
  ring

/-- **Lemma 2, eq. (12), first pair.** -/
theorem dd_bounds {s : ℕ} (hs : 1 ≤ s) :
    -1 / (6 * (s : ℝ)) ≤ Real.log (dd s / cc s) ∧
      Real.log (dd s / cc s) ≤ -1 / (6 * (s : ℝ)) + 1 / (90 * (s : ℝ) ^ 3) := by
  have h0 : (0 : ℝ) < s := by exact_mod_cast hs
  have a := le_epsH hs
  have b := epsH_le hs
  have c := rho_le hs
  have d := le_rho hs
  rw [log_dd hs]
  have a' := mul_le_mul_of_nonneg_left a h0.le
  have b' := mul_le_mul_of_nonneg_left b h0.le
  have e1 : (s : ℝ) * (1 / (2 * s) - 1 / (12 * (s : ℝ) ^ 2)) = 1 / 2 - 1 / (12 * s) := by
    field_simp
  have e2 : (s : ℝ) * (1 / (2 * s) - 1 / (12 * (s : ℝ) ^ 2) + 1 / (120 * (s : ℝ) ^ 4)) =
      1 / 2 - 1 / (12 * s) + 1 / (120 * (s : ℝ) ^ 3) := by field_simp
  have e3 : -1 / (6 * (s : ℝ)) = -(1 / (12 * (s : ℝ))) - 1 / (12 * s) := by field_simp; norm_num
  have e4 : 1 / (90 * (s : ℝ) ^ 3) = 1 / (120 * (s : ℝ) ^ 3) + 1 / (360 * (s : ℝ) ^ 3) := by
    field_simp; norm_num
  rw [e1] at a'; rw [e2] at b'; rw [e3, e4]
  constructor <;> linarith

/-- **Lemma 2, eq. (12), second pair.** -/
theorem qq_bounds {s : ℕ} (hs : 1 ≤ s) :
    -1 / (8 * (s : ℝ)) - 1 / (2880 * (s : ℝ) ^ 3) ≤ Real.log (qq s / cc s) ∧
      Real.log (qq s / cc s) ≤ -1 / (8 * (s : ℝ)) + 1 / (180 * (s : ℝ) ^ 3) := by
  have h0 : (0 : ℝ) < s := by exact_mod_cast hs
  have a := rho_le hs
  have b := le_rho hs
  have c := rho_le (s := 2 * s) (by omega)
  have d := le_rho (s := 2 * s) (by omega)
  push_cast at c d
  rw [log_qq hs]
  have e1 : 1 / (12 * (2 * (s : ℝ))) = 1 / (24 * s) := by ring
  have e2 : 1 / (360 * (2 * (s : ℝ)) ^ 3) = 1 / (2880 * (s : ℝ) ^ 3) := by ring
  have e3 : -1 / (8 * (s : ℝ)) = 1 / (24 * s) - 2 * (1 / (12 * s)) := by field_simp; norm_num
  have e4 : 1 / (180 * (s : ℝ) ^ 3) = 2 * (1 / (360 * (s : ℝ) ^ 3)) := by field_simp; norm_num
  rw [e1] at c; rw [e1, e2] at d; rw [e3, e4]
  constructor <;> linarith

lemma qq_le_cc {s : ℕ} (hs : 1 ≤ s) : qq s ≤ cc s := by
  have h1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have h := (qq_bounds hs).2
  have h2 : -1 / (8 * (s : ℝ)) + 1 / (180 * (s : ℝ) ^ 3) ≤ 0 := by
    have : -1 / (8 * (s : ℝ)) + 1 / (180 * (s : ℝ) ^ 3) = -(45 * (s : ℝ) ^ 2 - 2) / (360 * s ^ 3) := by
      field_simp; ring
    rw [this]; apply div_nonpos_of_nonpos_of_nonneg <;> nlinarith [pow_pos (by linarith : (0 : ℝ) < s) 3]
  have h3 := (Real.log_nonpos_iff (div_pos (qq_pos s) (cc_pos hs)).le).1 (h.trans h2)
  rwa [div_le_one (cc_pos hs)] at h3

lemma dd_le_cc {s : ℕ} (hs : 1 ≤ s) : dd s ≤ cc s := by
  have h1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have h := (dd_bounds hs).2
  have h2 : -1 / (6 * (s : ℝ)) + 1 / (90 * (s : ℝ) ^ 3) ≤ 0 := by
    have : -1 / (6 * (s : ℝ)) + 1 / (90 * (s : ℝ) ^ 3) = -(15 * (s : ℝ) ^ 2 - 1) / (90 * s ^ 3) := by
      field_simp; ring
    rw [this]; apply div_nonpos_of_nonpos_of_nonneg <;> nlinarith [pow_pos (by linarith : (0 : ℝ) < s) 3]
  have h3 := (Real.log_nonpos_iff (div_pos (dd_pos s) (cc_pos hs)).le).1 (h.trans h2)
  rwa [div_le_one (cc_pos hs)] at h3

/-- **Lemma 2**: `|d_s - q_s| ≤ c_s/(24 s) + c_s/(85 s³)` for `s ≥ 1`. -/
theorem abs_dd_sub_qq_le {s : ℕ} (hs : 1 ≤ s) :
    |dd s - qq s| ≤ cc s / (24 * s) + cc s / (85 * (s : ℝ) ^ 3) := by
  have h1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have h0 : (0 : ℝ) < s := by linarith
  have hd := dd_bounds hs
  have hq := qq_bounds hs
  have hdp := dd_pos s
  have hqp := qq_pos s
  have hcp := cc_pos hs
  rw [Real.log_div hdp.ne' hcp.ne'] at hd
  rw [Real.log_div hqp.ne' hcp.ne'] at hq
  set y := Real.log (dd s / qq s) with hy
  have hy' : y = Real.log (dd s) - Real.log (qq s) := Real.log_div hdp.ne' hqp.ne'
  have hylo : -(1 / (24 * (s : ℝ)) + 1 / (180 * (s : ℝ) ^ 3)) ≤ y := by
    have e : -1 / (6 * (s : ℝ)) - -1 / (8 * (s : ℝ)) = -(1 / (24 * (s : ℝ))) := by
      field_simp; norm_num
    linarith [hd.1, hq.2]
  have hyhi : y ≤ 0 := by
    have e : -1 / (6 * (s : ℝ)) + 1 / (90 * (s : ℝ) ^ 3) -
        (-1 / (8 * (s : ℝ)) - 1 / (2880 * (s : ℝ) ^ 3)) =
        -(120 * (s : ℝ) ^ 2 - 33) / (2880 * (s : ℝ) ^ 3) := by field_simp; ring
    have : -(120 * (s : ℝ) ^ 2 - 33) / (2880 * (s : ℝ) ^ 3) ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg <;> nlinarith [pow_pos h0 3]
    linarith [hd.2, hq.1]
  have he : dd s - qq s = -(qq s * (1 - Real.exp y)) := by
    rw [hy, Real.exp_log (by positivity)]; field_simp; ring
  have h3 := Real.add_one_le_exp y
  have h4 : Real.exp y ≤ 1 := Real.exp_le_one_iff.2 hyhi
  rw [he, abs_neg, abs_of_nonneg (mul_nonneg hqp.le (by linarith))]
  calc qq s * (1 - Real.exp y) ≤ cc s * (1 / (24 * (s : ℝ)) + 1 / (180 * (s : ℝ) ^ 3)) := by
        apply mul_le_mul (qq_le_cc hs) (by linarith) (by linarith) hcp.le
    _ ≤ cc s * (1 / (24 * (s : ℝ)) + 1 / (85 * (s : ℝ) ^ 3)) := by gcongr; norm_num
    _ = _ := by ring

end InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrder
