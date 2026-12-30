import InfoTheory.PaperProofs.GaussianErasureFadingDispersionSupport.MainTheorems

/-! # The dispersion theorem under a second logarithmic moment -/

namespace InfoTheory.PaperProofs.GaussianErasureFadingDispersion.Fading

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal BigOperators Topology

variable {μH : Measure ℝ} [IsProbabilityMeasure μH]

lemma tendsto_sqrt_nat : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

/-- Codes in the power ball with maximal error at most `ε` at second-order accuracy. -/
theorem second_code {P : ℝ} (hP : 0 < P) (hH : μH {0} < 1)
    (hc2 : Integrable (fun h => cfun P h ^ 2) μH) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) {η : ℝ}
    (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∃ (M : ℕ) (enc : Fin M → Fin n → ℝ)
      (dec : (Fin n → ℝ × ℝ) → Fin M), 1 ≤ M ∧ Measurable dec ∧ Blind dec ∧
      (∀ m, ∑ i, enc m i ^ 2 ≤ n * P) ∧ (∀ m, errorProb μH enc dec m ≤ ε) ∧
      n * capacity μH P + √(n * dispersion μH P) * quantile ε - η * √n ≤ Real.log M := by
  obtain ⟨K, hK, N, hN4, hcode⟩ := shell_code hP hH hc2
  set z := quantile ε
  obtain ⟨p, hp, hdec⟩ := Phi_decrease z
  have hPz : Phi z = ε := Phi_quantile h0 h1
  have hci := integrable_cfun_of_sq hP hc2
  set V := dispersion μH P with hVdef
  have hV : 0 < V := dispersion_pos hP hH hc2
  have hsV0 : 0 < √V := Real.sqrt_pos.2 hV
  have hC := capacity_pos hP hH hci
  set C := capacity μH P with hCdef
  set κ2 := ∫ h, cfun P h ^ 2 ∂μH with hκ2
  have hκ20 : 0 ≤ κ2 := integral_nonneg fun h => sq_nonneg _
  set d := min 1 (η / (4 * (√V + 1))) with hd
  have hd0 : 0 < d := lt_min one_pos (by positivity)
  have hd1 : d ≤ 1 := min_le_left _ _
  have hVd : √V * d ≤ η / 4 := by
    calc √V * d ≤ (√V + 1) * (η / (4 * (√V + 1))) := by
          gcongr
          · linarith
          · exact min_le_right _ _
      _ = η / 4 := by field_simp
  set τ := p * d / (4 * K * (κ2 + 1)) with hτ
  have hτ0 : 0 < τ := by positivity
  have hKτ : K * (τ * κ2) ≤ p * d / 4 := by
    calc _ ≤ K * (τ * (κ2 + 1)) := by gcongr; linarith
      _ = _ := by rw [hτ]; field_simp
  have hpd : 0 < p * d := by positivity
  have ev1 : ∀ᶠ n : ℕ in atTop, tailSq μH P τ n / τ ≤ η / 8 := by
    have h := (tendsto_tailSq hc2 hτ0).div_const τ
    rw [zero_div] at h
    exact (h.eventually (gt_mem_nhds (by positivity : 0 < η / 8))).mono fun n hn => hn.le
  have ev2 : ∀ᶠ n : ℕ in atTop, √V * (z - d) - η / 8 ≤ √(disp μH P (trunc P τ n)) * (z - d) := by
    have h := ((Real.continuous_sqrt.tendsto _).comp (tendsto_disp_trunc hP hc2 hτ0)).mul_const
      (z - d)
    exact (h.eventually (lt_mem_nhds (by linarith : √V * (z - d) - η / 8 < √V * (z - d)))).mono
      fun n hn => hn.le
  filter_upwards [eventually_ge_atTop N, tendsto_sqrt_nat.eventually_ge_atTop
    (1 + 8 * K / (p * d) + 4 * (1 + Real.log 2) / η), ev1, ev2,
    eventually_linear_dominates hC (√V * |z| + η) 1] with n hn hr h2 h3 hlin
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  set r := √(n : ℝ) with hrdef
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have q1 : 0 ≤ 8 * K / (p * d) := by positivity
  have q2 : 0 ≤ 4 * (1 + Real.log 2) / η := by positivity
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have hrK : 8 * K / (p * d) ≤ r := by linarith
  have hrη : 4 * (1 + Real.log 2) / η ≤ r := by linarith
  rw [div_le_iff₀ (by positivity)] at hrK hrη
  have ht := trunc_isTrunc hP hc2 hτ0 n
  set c' := trunc P τ n with hc'
  set V' := disp μH P c' with hV'def
  have hV' : 0 < V' := by
    have h4 := disp_lower hP ht
    have h5 : 0 < P * bbar μH P := mul_pos hP (bbar_pos hP hH)
    exact h5.trans_le h4
  have hsV' : √(n * V') = r * √V' := Real.sqrt_mul hn0.le _
  have hsV : √(n * V) = r * √V := Real.sqrt_mul hn0.le _
  have hCC := (trunc_defect hP hc2 hτ0 hn1).2
  set C' := ∫ h, c' h ∂μH with hC'
  set a := n * C' - 1 + √(n * V') * (z - d) with ha
  have hCC2 : n * C - r * (η / 8) ≤ n * C' := by
    have h5 : r * (tailSq μH P τ n / τ) ≤ r * (η / 8) := by gcongr
    have h6 : (n : ℝ) * (C - C') ≤ r * (tailSq μH P τ n / τ) := hCC
    linarith
  have hlow : n * C + r * √V * z - r * (η / 2) - 1 ≤ a := by
    have h5 := mul_le_mul_of_nonneg_left h3 hr0.le
    have h6 := mul_le_mul_of_nonneg_left hVd hr0.le
    rw [ha, hsV']
    linarith
  have hzz : -(r * √V * |z|) ≤ r * √V * z := by
    rw [← mul_neg]; gcongr; exact neg_abs_le z
  have hηr : 0 ≤ η * r := by positivity
  have ha0 : 0 ≤ a := by linarith
  obtain ⟨hM1, hM2, hM3⟩ := floor_bounds (Real.one_le_exp ha0)
  obtain ⟨enc, dec, hd', hbl, hpow, herr⟩ := hcode n hn _ hM1 a c' _ ht 1 (Or.inl rfl)
  refine ⟨_, enc, dec, hM1, hd', hbl, hpow, fun m => (herr m).trans ?_, ?_⟩
  · have e1 : (a - n * C' + 1) / √(n * V') = z - d := by
      have : a - n * C' + 1 = √(n * V') * (z - d) := by rw [ha]; ring
      rw [this]
      exact mul_div_cancel_left₀ _ (by positivity)
    rw [e1]
    have h5 := hdec d hd0.le hd1
    have h6 : (⌊Real.exp a⌋₊ : ℝ) * (K / r * Real.exp (-a) * 1) ≤ K / r := by
      calc _ ≤ Real.exp a * (K / r * Real.exp (-a) * 1) := by gcongr
        _ = K / r * (Real.exp a * Real.exp (-a)) := by ring
        _ = _ := by rw [← Real.exp_add]; simp
    have h7 : K / r ≤ p * d / 8 := by rw [div_le_iff₀ hr0]; linarith
    have h8 : K * (1 + τ * r * κ2) / r = K / r + K * (τ * κ2) := by field_simp
    rw [hPz] at h5
    change _ + K * (1 + τ * r * κ2) / r + _ ≤ _
    rw [h8]
    linarith
  · rw [Real.log_exp] at hM3
    rw [hsV]
    linarith

/-- Second-order converse for every code. -/
theorem converse_second {P : ℝ} (hP : 0 < P) (hH : μH {0} < 1)
    (hc2 : Integrable (fun h => cfun P h ^ 2) μH) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) {η : ℝ}
    (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ r e M, 1 ≤ M → Achievable μH P ε r e n M →
      Real.log M ≤ n * capacity μH P + √(n * dispersion μH P) * quantile ε + η * √n := by
  obtain ⟨K, c, κ0, hK, hc, hκ0, N, hN2, hN⟩ := converse_core hP hH hc2 h0 h1
  set z := quantile ε
  have hci := integrable_cfun_of_sq hP hc2
  set V := dispersion μH P with hVdef
  set C := capacity μH P with hCdef
  set κ2 := ∫ h, cfun P h ^ 2 ∂μH with hκ2
  have hκ20 : 0 ≤ κ2 := integral_nonneg fun h => sq_nonneg _
  set τ := min (κ0 / (κ2 + 1)) (η / (8 * (K + 1) * (κ2 + 1))) with hτ
  have hτ0 : 0 < τ := lt_min (by positivity) (by positivity)
  have hτ1 : τ * κ2 ≤ κ0 := by
    calc _ ≤ κ0 / (κ2 + 1) * (κ2 + 1) := by
          gcongr
          · exact min_le_left _ _
          · linarith
      _ = _ := by field_simp
  have hτ2 : K * (τ * κ2) ≤ η / 8 := by
    calc _ ≤ (K + 1) * (η / (8 * (K + 1) * (κ2 + 1)) * (κ2 + 1)) := by
          gcongr
          · linarith
          · exact min_le_right _ _
          · linarith
      _ = _ := by field_simp
  set q := min 1 (η / 8) with hq
  have hq0 : 0 < q := lt_min one_pos (by positivity)
  have ev1 : ∀ᶠ n : ℕ in atTop, tailSq μH P τ n / τ ^ 2 ≤ c * q / 2 := by
    have h := (tendsto_tailSq hc2 hτ0).div_const (τ ^ 2)
    rw [zero_div] at h
    exact (h.eventually (gt_mem_nhds (by positivity : 0 < c * q / 2))).mono fun n hn => hn.le
  have ev2 : ∀ᶠ n : ℕ in atTop, √(disp μH P (trunc P τ n)) * z ≤ √V * z + η / 8 := by
    have h := ((Real.continuous_sqrt.tendsto _).comp (tendsto_disp_trunc hP hc2 hτ0)).mul_const z
    exact (h.eventually (gt_mem_nhds (by linarith : √V * z < √V * z + η / 8))).mono
      fun n hn => hn.le
  set B := K + |Real.log (4 / (c * q))| with hB
  filter_upwards [eventually_ge_atTop N, tendsto_sqrt_nat.eventually_ge_atTop
    (1 + 2 * B / η), ev1, ev2] with n hn hr h2 h3 rr e M hM hach
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hB0 : 0 ≤ B := by positivity
  set r := √(n : ℝ) with hrdef
  have q2 : 0 ≤ 2 * B / η := by positivity
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have hrB : 2 * B / η ≤ r := by linarith
  rw [div_le_iff₀ hη] at hrB
  have ht := trunc_isTrunc hP hc2 hτ0 n
  have hκn : τ * r * κ2 ≤ κ0 * r := by
    calc _ = τ * κ2 * r := by ring
      _ ≤ _ := by gcongr
  have h := hN n hn _ _ ht hκn (η / 8 * r) (by positivity) rr e M hM hach
  have hdef := (trunc_defect hP hc2 hτ0 hn1).1
  have hmin : q ≤ min 1 ((1 + η / 8 * r) / r) := by
    refine min_le_min_left _ ?_
    rw [le_div_iff₀ hr0]; linarith
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  set V' := disp μH P (trunc P τ n)
  set C' := ∫ h, trunc P τ n h ∂μH
  set E := n * C' + √(n * V') * z + K * (1 + τ * r * κ2) + η / 8 * r with hE
  have h5 : M * (c * q / 2) ≤ 2 * Real.exp E := by
    refine le_trans ?_ h
    gcongr
    have := mul_le_mul_of_nonneg_left hmin hc.le
    linarith
  have h6 : (M : ℝ) ≤ 4 / (c * q) * Real.exp E := by
    have : 4 / (c * q) * Real.exp E = 2 * Real.exp E / (c * q / 2) := by
      rw [eq_div_iff (by positivity)]; field_simp; ring
    rw [this, le_div_iff₀ (by positivity)]; exact h5
  have h7 := Real.log_le_log hM' h6
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h7
  have hCC : n * C' ≤ n * C := by
    gcongr
    exact integral_mono ht.int1 hci ht.le
  have hsV' : √(n * V') = r * √V' := Real.sqrt_mul hn0.le _
  have hsV : √(n * V) = r * √V := Real.sqrt_mul hn0.le _
  have h8 := mul_le_mul_of_nonneg_left h3 hr0.le
  have h9 := mul_le_mul_of_nonneg_left hτ2 hr0.le
  have h10 := le_abs_self (Real.log (4 / (c * q)))
  rw [hE, hsV'] at h7
  rw [hsV]
  have h11 : 0 ≤ η * r := by positivity
  linarith

/-- **Theorem (dispersion).**  For every gain law that is not concentrated at zero and has
`E[log(1 + P H ^ 2) ^ 2] < ∞`, every `0 < ε < 1`, both power rules and both error criteria,
`log Mstar = n C + √(n V) Φ⁻¹(ε) + o(√n)`.  No peak constraint is imposed on the codebook. -/
theorem second_order {P : ℝ} (hP : 0 < P) (hH : μH {0} < 1)
    (hc2 : Integrable (fun h => cfun P h ^ 2) μH) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1)
    (r : PowerRule) (e : ErrorRule) :
    Tendsto (fun n : ℕ => (Real.log (Mstar μH P ε r e n) - n * capacity μH P) / √n) atTop
      (𝓝 (√(dispersion μH P) * quantile ε)) := by
  have hci := integrable_cfun_of_sq hP hc2
  have hC := capacity_pos hP hH hci
  have hV := dispersion_pos hP hH hc2
  rw [Metric.tendsto_nhds]
  intro δ hδ
  set C := capacity μH P
  set V := dispersion μH P
  set z := quantile ε
  set η := δ / 4 with hη
  have hη0 : 0 < η := by positivity
  have hup := converse_second hP hH hc2 h0 h1 hη0
  have hcode := second_code hP hH hc2 h0 h1 hη0
  set K' := C + √V * |z| + Real.log 2 with hK'
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hK'0 : 0 ≤ K' := by positivity
  have hlow := lower_of_ball hP
    (L := fun n => n * C + √(n * V) * z - η * √n) (K' := K') (ε := ε)
    (fun n hn => by
      have h3 := shift_bounds (z := z) hC.le hV.le hn
      have h4 : Real.log n ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
        Real.log_le_log (by exact_mod_cast hn) (by push_cast; linarith)
      have h5 : η * √(n : ℝ) ≤ η * √((n + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by push_cast; linarith)) hη0.le
      linarith) hK'0 hcode r
  filter_upwards [hlow, hup, tendsto_sqrt_nat.eventually_ge_atTop (1 + K' / η)] with
    n ⟨M, enc, dec, hM, hd, _, hp, he, hl⟩ hu hr
  have hach : Achievable μH P ε r e n M := ⟨enc, dec, hd, hp, .of_forall hM he e⟩
  have q2 : 0 ≤ K' / η := by positivity
  have hr0 : 0 < √(n : ℝ) := by linarith
  have hrK : K' / η ≤ √n := by linarith
  rw [div_le_iff₀ hη0] at hrK
  obtain ⟨m1, m2, m3⟩ := Mstar_spec hM hach (hu r e)
  have h3 := hu r e _ m1 m2
  have h4 : Real.log M ≤ Real.log (Mstar μH P ε r e n) :=
    Real.log_le_log (by exact_mod_cast hM) (by exact_mod_cast m3)
  have hsV : √(n * V) = √n * √V := Real.sqrt_mul (Nat.cast_nonneg n) _
  rw [hsV] at hl h3
  rw [Real.dist_eq]
  have e1 : (Real.log (Mstar μH P ε r e n) - n * C) / √n - √V * z =
      (Real.log (Mstar μH P ε r e n) - n * C - √n * √V * z) / √n := by field_simp
  rw [e1, abs_div, abs_of_pos hr0, div_lt_iff₀ hr0, abs_lt]
  have h5 : δ * √n = 4 * (η * √n) := by rw [hη]; ring
  have h6 : 0 < η * √n := by positivity
  rw [h5]
  constructor <;> linarith

end InfoTheory.PaperProofs.GaussianErasureFadingDispersion.Fading
