import InfoTheory.PaperProofs.GaussianErasureFadingDispersionSupport.Achievability
import InfoTheory.PaperProofs.GaussianErasureFadingDispersionSupport.Transfer
import InfoTheory.PaperProofs.GaussianErasureFadingDispersionSupport.Truncation

/-! # Second- and third-order coding theorems for the coherent fading channel -/

namespace InfoTheory.PaperProofs.GaussianErasureFadingDispersion.Fading

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal BigOperators Topology

variable {μH : Measure ℝ} [IsProbabilityMeasure μH]

lemma Phi_decrease (z : ℝ) : ∃ p > 0, ∀ d, 0 ≤ d → d ≤ 1 → Phi (z - d) ≤ Phi z - p * d := by
  let p := gaussianPDFReal 0 1 (|z| + 1)
  refine ⟨p, gaussianPDFReal_pos _ _ _ one_ne_zero, fun d hd hd1 => ?_⟩
  have h := Phi_sub_ge_of_bound (a := z - d) (b := z) (B := p) (by linarith) fun x hx => by
    simp only [p, pdf_eq]
    gcongr ?_ * Real.exp ?_
    have h1 : |x| ≤ |z| + 1 := by
      rw [abs_le]
      constructor
      · linarith [hx.1, neg_abs_le z]
      · linarith [hx.2, le_abs_self z]
    have h2 : x ^ 2 ≤ (|z| + 1) ^ 2 := by
      rw [← sq_abs x]; gcongr
    linarith
  have h3 : z - (z - d) = d := by ring
  rw [h3] at h; linarith

lemma floor_bounds {y : ℝ} (hy : 1 ≤ y) : 1 ≤ ⌊y⌋₊ ∧ (⌊y⌋₊ : ℝ) ≤ y ∧
    Real.log y - Real.log 2 ≤ Real.log (⌊y⌋₊ : ℝ) := by
  have h1 : 1 ≤ ⌊y⌋₊ := Nat.one_le_floor_iff _ |>.2 hy
  have h1' : (1 : ℝ) ≤ ⌊y⌋₊ := by exact_mod_cast h1
  refine ⟨h1, Nat.floor_le (by linarith), ?_⟩
  rw [← Real.log_div (by linarith) two_ne_zero]
  apply Real.log_le_log (by linarith)
  have := Nat.lt_floor_add_one y
  linarith

/-- `n C` eventually dominates any combination of lower-order terms. -/
lemma eventually_linear_dominates {C : ℝ} (hC : 0 < C) (b d : ℝ) :
    ∀ᶠ n : ℕ in atTop, b * √n + d ≤ n * C := by
  have h1 : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h1.eventually_ge_atTop (max 1 ((|b| + |d|) / C))] with n hn
  have hr : 1 ≤ √(n : ℝ) := (le_max_left _ _).trans hn
  have h2 : (|b| + |d|) / C ≤ √n := (le_max_right _ _).trans hn
  rw [div_le_iff₀ hC] at h2
  have h3 : √(n : ℝ) ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  calc b * √n + d ≤ |b| * √n + |d| * √n := by
        gcongr
        · exact le_abs_self b
        · exact (le_abs_self d).trans (le_mul_of_one_le_right (abs_nonneg d) hr)
    _ = (|b| + |d|) * √n := by ring
    _ ≤ √n * C * √n := by gcongr
    _ = √n ^ 2 * C := by ring
    _ = _ := by rw [h3]

/-- Codes in the power ball with maximal error at most `ε` at third-order accuracy. -/
theorem third_code {P : ℝ} (hP : 0 < P) (hH : μH {0} < 1)
    (hc3 : Integrable (fun h => cfun P h ^ 3) μH) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    ∃ K : ℝ, ∀ᶠ n : ℕ in atTop, ∃ (M : ℕ) (enc : Fin M → Fin n → ℝ)
      (dec : (Fin n → ℝ × ℝ) → Fin M), 1 ≤ M ∧ Measurable dec ∧ Blind dec ∧
      (∀ m, ∑ i, enc m i ^ 2 ≤ n * P) ∧ (∀ m, errorProb μH enc dec m ≤ ε) ∧
      n * capacity μH P + √(n * dispersion μH P) * quantile ε + Real.log n / 2 - K ≤
        Real.log M := by
  have ht := isTrunc_self hP hc3
  set κ := ∫ h, cfun P h ^ 3 ∂μH with hκdef
  have hκ : 0 ≤ κ := integral_nonneg fun h => pow_nonneg (cfun_nonneg hP h) 3
  have hc2 := ht.int2
  obtain ⟨K, hK, N, hN4, hcode⟩ := shell_code hP hH hc2
  set z := quantile ε
  obtain ⟨p, hp, hdec⟩ := Phi_decrease z
  have hPz : Phi z = ε := Phi_quantile h0 h1
  set V := dispersion μH P
  have hV : 0 < V := dispersion_pos hP hH hc2
  have hC := capacity_pos hP hH ht.int1
  set B := 2 * K * (1 + κ) / p with hB
  have hB0 : 0 ≤ B := by positivity
  have hsq : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨1 + √V * B + Real.log 2, ?_⟩
  filter_upwards [eventually_ge_atTop N, hsq.eventually_ge_atTop (max 1 B),
    eventually_linear_dominates hC (√V * |z|) (1 + √V * B)] with n hn hr hlin
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set r := √(n : ℝ) with hrdef
  have hr1 : 1 ≤ r := (le_max_left _ _).trans hr
  have hrB : B ≤ r := (le_max_right _ _).trans hr
  have hr0 : 0 < r := by linarith
  have hsV : √(n * V) = r * √V := Real.sqrt_mul hn0.le _
  have hsV0 : 0 < √V := Real.sqrt_pos.2 hV
  set a := n * capacity μH P - 1 + √(n * V) * (z - B / r) with ha
  have ha0 : 0 ≤ a := by
    have h3 : -|z| ≤ z := neg_abs_le z
    have h4 : r * √V * (B / r) = √V * B := by field_simp
    have h5 : r * √V * (-|z|) ≤ r * √V * z := by gcongr
    rw [ha, hsV, mul_sub, h4]; linarith
  have hy : 1 ≤ r * Real.exp a := by
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ _ := by gcongr; exact Real.one_le_exp ha0
  obtain ⟨hM1, hM2, hM3⟩ := floor_bounds hy
  obtain ⟨enc, dec, hd, hbl, hpow, herr⟩ := hcode n hn _ hM1 a (cfun P) κ ht ((1 + κ) / r)
    (Or.inr ⟨rfl, rfl⟩)
  refine ⟨_, enc, dec, hM1, hd, hbl, hpow, fun m => (herr m).trans ?_, ?_⟩
  · have e1 : (a - n * (∫ h, cfun P h ∂μH) + 1) / √(n * disp μH P (cfun P)) = z - B / r := by
      have : a - n * (∫ h, cfun P h ∂μH) + 1 = √(n * V) * (z - B / r) := by
        rw [ha]; unfold capacity; ring
      rw [this]
      exact mul_div_cancel_left₀ _ (by rw [hsV]; positivity)
    rw [e1]
    have h3 := hdec (B / r) (by positivity) (by rwa [div_le_one hr0])
    have h4 : p * (B / r) = 2 * K * (1 + κ) / r := by rw [hB]; field_simp
    have h5 : (⌊r * Real.exp a⌋₊ : ℝ) * (K / r * Real.exp (-a) * ((1 + κ) / r)) ≤
        K * (1 + κ) / r := by
      calc _ ≤ (r * Real.exp a) * (K / r * Real.exp (-a) * ((1 + κ) / r)) := by gcongr
        _ = K * (1 + κ) / r * (Real.exp a * Real.exp (-a)) := by field_simp
        _ = _ := by rw [← Real.exp_add]; simp
    have h6 : 2 * K * (1 + κ) / r = K * (1 + κ) / r + K * (1 + κ) / r := by ring
    rw [hPz, h4, h6] at h3
    linarith
  · refine le_trans (le_of_eq ?_) hM3
    rw [Real.log_mul hr0.ne' (Real.exp_pos _).ne', Real.log_exp, hrdef, Real.log_sqrt hn0.le, ha,
      hsV]
    field_simp
    ring

lemma shift_bounds {C V z : ℝ} (hC : 0 ≤ C) (hV : 0 ≤ V) {n : ℕ} (hn : 1 ≤ n) :
    ((n + 1 : ℕ) : ℝ) * C + √(((n + 1 : ℕ) : ℝ) * V) * z + Real.log ((n + 1 : ℕ) : ℝ) / 2 -
      (C + √V * |z| + Real.log 2) ≤ n * C + √(n * V) * z + Real.log n / 2 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : Real.log ((n + 1 : ℕ) : ℝ) ≤ Real.log n + Real.log 2 := by
    rw [← Real.log_mul (by linarith) two_ne_zero]
    apply Real.log_le_log (by positivity); push_cast; linarith
  have h2 : √(((n + 1 : ℕ) : ℝ) * V) ≤ √(n * V) + √V := by
    push_cast
    rw [add_mul, one_mul]
    have s1 : 0 ≤ (n : ℝ) * V := by positivity
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [Real.sq_sqrt s1, Real.sq_sqrt hV, Real.sqrt_nonneg ((n : ℝ) * V), Real.sqrt_nonneg V,
      mul_nonneg (Real.sqrt_nonneg ((n : ℝ) * V)) (Real.sqrt_nonneg V)]
  have h3 : √(n * V) ≤ √(((n + 1 : ℕ) : ℝ) * V) := by
    apply Real.sqrt_le_sqrt; push_cast; nlinarith
  have h4 : √(((n + 1 : ℕ) : ℝ) * V) * z ≤ √(n * V) * z + √V * |z| := by
    have h5 : (√(((n + 1 : ℕ) : ℝ) * V) - √(n * V)) * z ≤ √V * |z| := by
      calc _ ≤ (√(((n + 1 : ℕ) : ℝ) * V) - √(n * V)) * |z| := by
            exact mul_le_mul_of_nonneg_left (le_abs_self z) (by linarith)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg z)
    linarith
  have h6 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  push_cast at *
  linarith

/-- From codes in the power ball to either power rule, at the cost of one channel use. -/
lemma lower_of_ball {P ε : ℝ} (hP : 0 < P) {L : ℕ → ℝ} {K' : ℝ}
    (hL : ∀ n : ℕ, 1 ≤ n → L (n + 1) - K' ≤ L n) (hK' : 0 ≤ K')
    (hball : ∀ᶠ n : ℕ in atTop, ∃ (M : ℕ) (enc : Fin M → Fin n → ℝ)
      (dec : (Fin n → ℝ × ℝ) → Fin M), 1 ≤ M ∧ Measurable dec ∧ Blind dec ∧
      (∀ m, ∑ i, enc m i ^ 2 ≤ n * P) ∧ (∀ m, errorProb μH enc dec m ≤ ε) ∧ L n ≤ Real.log M)
    (r : PowerRule) :
    ∀ᶠ n : ℕ in atTop, ∃ (M : ℕ) (enc : Fin M → Fin n → ℝ)
      (dec : (Fin n → ℝ × ℝ) → Fin M), 1 ≤ M ∧ Measurable dec ∧ Blind dec ∧
      (∀ m, r.Holds P (enc m)) ∧ (∀ m, errorProb μH enc dec m ≤ ε) ∧ L n - K' ≤ Real.log M := by
  cases r
  · filter_upwards [hball] with n ⟨M, enc, dec, hM, hd, hb, hp, he, hl⟩
    exact ⟨M, enc, dec, hM, hd, hb, hp, he, by linarith⟩
  · have h1 := (tendsto_sub_atTop_nat 1).eventually hball
    filter_upwards [h1, eventually_ge_atTop 2] with n ⟨M, enc, dec, hM, hd, hb, hp, he, hl⟩ hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hp he hl
    obtain ⟨enc', dec', hd', hp', he', hb'⟩ := pad_power (μH := μH) hP.le _ hd hp
    exact ⟨M, enc', dec', hM, hd', hb' hb, hp', fun m => (he' m).trans_le (he m),
      by linarith [hL k (by omega)]⟩

/-- Third-order achievability for either power rule, with maximal error at most `ε` and with a
decoder that does not use the outputs at zero gain. -/
theorem third_lower {P : ℝ} (hP : 0 < P) (hH : μH {0} < 1)
    (hc3 : Integrable (fun h => cfun P h ^ 3) μH) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1)
    (r : PowerRule) :
    ∃ K : ℝ, ∀ᶠ n : ℕ in atTop, ∃ (M : ℕ) (enc : Fin M → Fin n → ℝ)
      (dec : (Fin n → ℝ × ℝ) → Fin M), 1 ≤ M ∧ Measurable dec ∧ Blind dec ∧
      (∀ m, r.Holds P (enc m)) ∧ (∀ m, errorProb μH enc dec m ≤ ε) ∧
      n * capacity μH P + √(n * dispersion μH P) * quantile ε + Real.log n / 2 - K ≤
        Real.log M := by
  have ht := isTrunc_self hP hc3
  have hC := capacity_pos hP hH ht.int1
  have hV := dispersion_pos hP hH ht.int2
  obtain ⟨K2, hlow⟩ := third_code hP hH hc3 h0 h1
  set C := capacity μH P
  set V := dispersion μH P
  set z := quantile ε
  set K' := C + √V * |z| + Real.log 2 with hK'
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hK'0 : 0 ≤ K' := by positivity
  have h := lower_of_ball hP (L := fun n => n * C + √(n * V) * z + Real.log n / 2 - K2)
    (K' := K') (fun n hn => by have := shift_bounds (z := z) hC.le hV.le hn; linarith) hK'0 hlow r
  refine ⟨K2 + K', h.mono fun n ⟨M, enc, dec, hM, hd, hb, hp, he, hl⟩ =>
    ⟨M, enc, dec, hM, hd, hb, hp, he, by linarith⟩⟩

/-- **Theorem (third order).**  If the conditional capacity has a third moment and the gain is not
almost surely zero, then `log Mstar = n C + √(n V) Φ⁻¹(ε) + (log n) / 2 + O(1)` for every
`0 < ε < 1`, for average and for maximal error, with inequality or equality power constraint and no
peak constraint. -/
theorem third_order {P : ℝ} (hP : 0 < P) (hH : μH {0} < 1)
    (hc3 : Integrable (fun h => cfun P h ^ 3) μH) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1)
    (r : PowerRule) (e : ErrorRule) :
    ∃ (K : ℝ) (N : ℕ), ∀ n, N ≤ n →
      |Real.log (Mstar μH P ε r e n) - (n * capacity μH P +
        √(n * dispersion μH P) * quantile ε + Real.log n / 2)| ≤ K := by
  obtain ⟨K1, N1, hup⟩ := converse_third hP hH hc3 h0 h1
  obtain ⟨K2, h⟩ := third_lower hP hH hc3 h0 h1 r
  obtain ⟨N2, hN2⟩ := eventually_atTop.1 h
  refine ⟨max K1 K2, max N1 N2, fun n hn => ?_⟩
  obtain ⟨M, enc, dec, hM, hd, -, hp, he, hl⟩ := hN2 n ((le_max_right _ _).trans hn)
  have hach : Achievable μH P ε r e n M := ⟨enc, dec, hd, hp, .of_forall hM he e⟩
  have hu := hup n ((le_max_left _ _).trans hn) r e
  obtain ⟨m1, m2, m3⟩ := Mstar_spec hM hach hu
  have h3 := hu _ m1 m2
  have h4 : Real.log M ≤ Real.log (Mstar μH P ε r e n) :=
    Real.log_le_log (by exact_mod_cast hM) (by exact_mod_cast m3)
  rw [abs_le]
  constructor
  · linarith [le_max_right K1 K2]
  · linarith [le_max_left K1 K2]

end InfoTheory.PaperProofs.GaussianErasureFadingDispersion.Fading
