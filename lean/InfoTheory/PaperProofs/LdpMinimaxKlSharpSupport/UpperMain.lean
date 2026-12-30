import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.UpperCond

/-!
# Theorem 1, part 1: `√n R_n(Q) → C(Q)` for every fixed channel with positive used outputs
-/

open scoped BigOperators ENNReal NNReal Matrix
open MeasureTheory Set Filter Topology

namespace InfoTheory.PaperProofs.LdpMinimaxKlSharp

variable {k : ℕ} {α : Type*} [Fintype α] {ℓ : α → Fin k → ℝ} {a : α → ℝ} {Q : DMC (Fin k) α}

/-- Explicit total error in the variable `z = T^{-1/2}`. -/
noncomputable def errZ (κ K₁ V η z : ℝ) : ℝ :=
  κ * (2 * K₁ * z ^ 2 + (2 * K₁ * z ^ 2 * (4 * V * z ^ 4) + 2 * V * z ^ 2) +
    4 * V * (2 / Real.sqrt η * z + z ^ 2) + κ * V * (4 * Real.sqrt (2 / η) * z + 2 * z ^ 2))

lemma errZ_eq {κ K₁ V η T : ℝ} (hη : 0 < η) (hT : 0 < T) :
    κ * (2 / T * K₁ + (2 / T * K₁ + T / 2) * (V / (T / 2) ^ 2) +
      4 * V * (2 / (Real.sqrt η * Real.sqrt T) + 1 / T) + κ * crude η (2 * T) (2 * T) * (V / T ^ 2)) =
      errZ κ K₁ V η (Real.sqrt T)⁻¹ := by
  have hs := Real.sqrt_pos.mpr hT
  have hsη := Real.sqrt_pos.mpr hη
  have h1 : Real.sqrt (2 * T / η) = Real.sqrt (2 / η) * Real.sqrt T := by
    rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
  unfold errZ crude
  rw [h1]
  generalize Real.sqrt (2 / η) = c
  obtain ⟨t, ht0, htT⟩ : ∃ t, 0 < t ∧ t = Real.sqrt T := ⟨_, hs, rfl⟩
  have hTt : T = t ^ 2 := by rw [htT, Real.sq_sqrt hT.le]
  rw [← htT, hTt]
  field_simp
  ring

/-- Block version of the achievability bound: `t` pilot samples and `K t` main samples. -/
theorem block_bound (hk : 0 < k) (hℓ : ∀ y x, 0 < ℓ y x) (hQ : PatChan ℓ a Q) (hid : Identifying Q)
    {ε : ℝ} (hε : 0 < ε) {K : ℕ} (hK : 0 < K) :
    ∃ t₀ : ℕ, ∀ t ≥ t₀, ENNReal.ofReal (Real.sqrt (K * t : ℕ)) * minimaxRisk Q (t + K * t) ≤
      ENNReal.ofReal ((Cgauss Q).toReal + ε) := by
  classical
  have hkr : (0:ℝ) < k := by exact_mod_cast hk
  have hKr : (0:ℝ) < K := by exact_mod_cast hK
  let u₀ : ProbDist (Fin k) := vertex ⟨0, hk⟩
  let W : Fin k → α → ℝ := fun i y => effW Q ℓ u₀.pmf i y
  let K₁ : ℝ := ∑ i, ∑ y, W i y ^ 2
  have hK₁ : 0 ≤ K₁ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hWmean : ∀ (p : ProbDist (Fin k)) i, ∑ y, outputMarginal Q p.pmf y * W i y = p.pmf i :=
    fun p i => effW_unbiased hℓ hQ hid u₀ p.pmf i
  have hWsq : ∀ (p : ProbDist (Fin k)) i, ∑ y, outputMarginal Q p.pmf y * W i y ^ 2 ≤ K₁ := by
    intro p i
    have h1 : ∀ y, outputMarginal Q p.pmf y ≤ 1 := fun y => by
      rw [← marg_sum' Q p]
      exact Finset.single_le_sum (fun y _ => marg_nonneg' Q p y) (Finset.mem_univ y)
    calc _ ≤ ∑ y, W i y ^ 2 := Finset.sum_le_sum fun y _ => by
          have := mul_le_mul_of_nonneg_right (h1 y) (sq_nonneg (W i y)); linarith
      _ ≤ K₁ := Finset.single_le_sum (f := fun i => ∑ y, W i y ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  let V : ℝ := K * K₁
  have hV : 0 ≤ V := by positivity
  let η : ℝ := ε / (8 * k)
  have hη : 0 < η := by positivity
  have hkη : k * η = ε / 8 := by simp only [η]; field_simp
  -- choose the threshold `T`
  obtain ⟨T, hT, hηT, herr⟩ : ∃ T : ℝ, 0 < T ∧ η ≤ 2 * T ∧ errZ k K₁ V η (Real.sqrt T)⁻¹ < ε / 8 := by
    have hc : Continuous (errZ k K₁ V η) := by unfold errZ; fun_prop
    have h0 : errZ k K₁ V η 0 = 0 := by simp [errZ]
    have hlim : Tendsto (fun T : ℝ => errZ k K₁ V η (Real.sqrt T)⁻¹) atTop (𝓝 0) := by
      have := (hc.tendsto 0).comp (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop)
      rwa [h0] at this
    obtain ⟨T, h1, h2, h3⟩ := ((hlim.eventually_lt_const (by positivity : (0:ℝ) < ε / 8)).and
      ((eventually_gt_atTop 0).and (eventually_ge_atTop η))).exists
    exact ⟨T, h2, by linarith, h1⟩
  obtain ⟨VV, hVV, ρ, hρ, n₀, hcore⟩ := core_net hk hℓ hQ hid (by positivity : 0 < ε / 4) hη hηT
  set C := (Cgauss Q).toReal
  have hC : 0 ≤ C := ENNReal.toReal_nonneg
  let Bk : ℝ := k * crude η (2 * T) (2 * T)
  have hBk : 0 ≤ Bk := mul_nonneg hkr.le (crude_nonneg (by linarith) (by linarith))
  -- choose the sample size
  obtain ⟨t₁, ht₁⟩ : ∃ t₁ : ℕ, ∀ t ≥ t₁, k * (Bk * (V / (ρ * Real.sqrt (K * t : ℕ)) ^ 2)) ≤ ε / 8 := by
    have h1 : Tendsto (fun t : ℕ => k * (Bk * V / (ρ ^ 2 * K)) * (t:ℝ)⁻¹) atTop (𝓝 0) := by
      have := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul
        (k * (Bk * V / (ρ ^ 2 * K)))
      simpa using this
    obtain ⟨t₁, h2⟩ := eventually_atTop.mp ((h1.eventually_le_const (by positivity : (0:ℝ) < ε / 8)).and
      (eventually_gt_atTop 0))
    refine ⟨t₁, fun t ht => le_trans (le_of_eq ?_) (h2 t ht).1⟩
    have ht0 : (0:ℝ) < t := by exact_mod_cast (h2 t ht).2
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    push_cast; field_simp
  refine ⟨max (max t₁ n₀) 1, fun t ht => ?_⟩
  have ht1 : t₁ ≤ t := (le_max_left _ _).trans ((le_max_left _ _).trans ht)
  have ht2 : n₀ ≤ t := (le_max_right _ _).trans ((le_max_left _ _).trans ht)
  have ht3 : 0 < t := lt_of_lt_of_le one_pos ((le_max_right _ _).trans ht)
  have htr : (0:ℝ) < t := by exact_mod_cast ht3
  set n := K * t
  have hn : 0 < n := Nat.mul_pos hK ht3
  have hnn₀ : n₀ ≤ n := ht2.trans (Nat.le_mul_of_pos_left t hK)
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  -- the estimator
  let x : (Fin t → α) → Fin k → ℝ := fun y₁ i => (t:ℝ)⁻¹ * ∑ r, W i (y₁ r)
  let X : Fin k → (Fin n → α) → ℝ := fun i y₂ => Real.sqrt n * ((n:ℝ)⁻¹ * ∑ r, W i (y₂ r))
  let Zs : (Fin t → α) → Finset (Fin k) := fun y₁ =>
    Finset.univ.filter fun i => Real.sqrt n * x y₁ i ≤ T
  let w : (Fin t → α) → (Fin n → α) → Fin k → ℝ := fun y₁ y₂ i =>
    if Real.sqrt n * x y₁ i ≤ T then VV (x y₁) (Zs y₁) n y₂ i else max (T / 2) (X i y₂)
  have hw : ∀ y₁ y₂ i, 0 < w y₁ y₂ i := by
    intro y₁ y₂ i
    simp only [w]; split_ifs
    · exact hη.trans_le (hVV _ _ _ _ _).1
    · exact lt_of_lt_of_le (half_pos hT) (le_max_left _ _)
  refine minimaxRisk_two_stage hk Q t n hs w hw fun p => ?_
  have hq0 := marg_nonneg' Q p
  have hq1 := marg_sum' Q p
  have hX : ∀ i, EE (outputMarginal Q p.pmf) n (fun y => (X i y - Real.sqrt n * p.pmf i) ^ 2) ≤ K₁ := by
    intro i
    have h1 := EE_sq_stat hq0 hq1 hn (W i) (s := Real.sqrt n)
    rw [hWmean p i, Real.sq_sqrt (Nat.cast_nonneg _), div_self (by exact_mod_cast hn.ne'), one_mul] at h1
    refine le_trans (le_of_eq ?_) (h1.trans (hWsq p i))
    congr 1; funext y; simp only [X]; ring
  let S : Fin k → (Fin t → α) → ℝ := fun i y₁ => Real.sqrt n * (x y₁ i - p.pmf i)
  have hS : ∀ i, EE (outputMarginal Q p.pmf) t (fun y => S i y ^ 2) ≤ V := by
    intro i
    have h1 := EE_sq_stat hq0 hq1 ht3 (W i) (s := Real.sqrt n)
    rw [hWmean p i, Real.sq_sqrt (Nat.cast_nonneg _)] at h1
    have h2 : (n : ℝ) / t = K := by simp only [n]; push_cast; field_simp
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (hWsq p i) hKr.le)
  have hA : 0 ≤ C + ε / 4 + k * η := by positivity
  -- conditional bounds, then average over the pilot
  have hcond : ∀ y₁, EE (outputMarginal Q p.pmf) n (fun y₂ => ∑ i, phi (Real.sqrt n * p.pmf i) (w y₁ y₂ i)) ≤
      (C + ε / 4 + k * η) + ∑ i, budget T K₁ η (ρ * Real.sqrt n) Bk (Real.sqrt n * p.pmf i) (S i y₁) :=
    fun y₁ => cond_bound hq0 hq1 hT hη hK₁ hA hn p.pmf (x y₁) p.nonneg X hX (VV (x y₁) (Zs y₁) n)
      (fun y i => hVV _ _ _ _ _) fun hg1 hg2 => hcore n hnn₀ p (x y₁) hg1 (Zs y₁) hg2
  refine (EE_mono hq0 hcond).trans ?_
  rw [EE_add, EE_const hq1, EE_sum]
  have hbud : ∀ i, EE (outputMarginal Q p.pmf) t (fun y => budget T K₁ η (ρ * Real.sqrt n) Bk
      (Real.sqrt n * p.pmf i) (S i y)) ≤ 2 / T * K₁ + (2 / T * K₁ + T / 2) * (V / (T / 2) ^ 2) +
      4 * V * (2 / (Real.sqrt η * Real.sqrt T) + 1 / T) + Bk * (V / T ^ 2) +
        Bk * (V / (ρ * Real.sqrt n) ^ 2) :=
    fun i => budget_mean hq0 hq1 hT hη hK₁ (by positivity) hBk (S i) (hS i)
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hbud i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add] at hsum
  have h1 := errZ_eq (κ := (k:ℝ)) (K₁ := K₁) (V := V) hη hT
  have h2 := ht₁ t ht1
  simp only [Bk] at hsum h2
  rw [h1] at hsum
  rw [hkη]
  linarith

/-- **Achievability half of Theorem 1(1).** -/
theorem limsup_le_Cgauss (hk : 0 < k) (hℓ : ∀ y x, 0 < ℓ y x) (hQ : PatChan ℓ a Q)
    (hid : Identifying Q) :
    limsup (fun n : ℕ => ENNReal.ofReal (Real.sqrt n) * minimaxRisk Q n) atTop ≤ Cgauss Q := by
  have hCtop := Cgauss_ne_top hk hℓ hQ hid
  set C := (Cgauss Q).toReal
  have hC : 0 ≤ C := ENNReal.toReal_nonneg
  refine le_of_forall_gt fun c hc => ?_
  rw [← ENNReal.ofReal_toReal hCtop] at hc
  -- pick a real number strictly between
  obtain ⟨c', hc0, hc1, hc3⟩ := ENNReal.lt_iff_exists_real_btwn.mp hc
  have hCc : C < c' := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hC).mp hc1
  -- choose the block ratio
  have hlimK : Tendsto (fun K : ℕ => Real.sqrt (1 + 1 / ((K:ℝ) + 1)) * (C + 1 / ((K:ℝ) + 1))) atTop
      (𝓝 (Real.sqrt (1 + 0) * (C + 0))) :=
    ((Real.continuous_sqrt.tendsto _).comp (tendsto_one_div_add_atTop_nhds_zero_nat.const_add 1)).mul
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_add C)
  rw [add_zero, add_zero, Real.sqrt_one, one_mul] at hlimK
  obtain ⟨K', hK'⟩ := (hlimK.eventually_lt_const hCc).exists
  set K := K' + 1
  have hKr : ((K:ℕ):ℝ) = (K':ℝ) + 1 := by simp [K]
  have hKpos : (0:ℝ) < (K':ℝ) + 1 := by positivity
  set ε := 1 / ((K':ℝ) + 1)
  have hε : 0 < ε := by positivity
  obtain ⟨t₀, ht₀⟩ := block_bound hk hℓ hQ hid hε (Nat.succ_pos K' : 0 < K)
  -- the blocking ratio
  have hratio : Tendsto (fun t : ℕ => Real.sqrt ((1 + ε) * (1 + (t:ℝ)⁻¹)) * (C + ε)) atTop
      (𝓝 (Real.sqrt ((1 + ε) * (1 + 0)) * (C + ε))) := by
    have h1 := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_add 1
    exact ((Real.continuous_sqrt.tendsto _).comp (h1.const_mul (1 + ε))).mul_const _
  rw [add_zero, mul_one] at hratio
  have hdiv : Tendsto (fun n : ℕ => n / (K + 1)) atTop atTop :=
    Nat.tendsto_div_const_atTop (Nat.succ_ne_zero K)
  have hev : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (Real.sqrt n) * minimaxRisk Q n ≤ ENNReal.ofReal c' := by
    filter_upwards [hdiv.eventually (eventually_ge_atTop t₀), hdiv.eventually (eventually_gt_atTop 0),
      hdiv.eventually (hratio.eventually_lt_const hK')] with n h1 h2 h3
    set t := n / (K + 1)
    have htr : (0:ℝ) < t := by exact_mod_cast h2
    have hle : t + K * t ≤ n := by
      have := Nat.div_mul_le_self n (K + 1)
      calc t + K * t = n / (K + 1) * (K + 1) := by simp only [t]; ring
        _ ≤ n := this
    have hlt : n < (K + 1) * (t + 1) := by
      have := Nat.lt_div_mul_add (a := n) (Nat.succ_pos K)
      calc n < n / (K + 1) * (K + 1) + (K + 1) := this
        _ = _ := by simp only [t]; ring
    have hKt : (0:ℝ) < (K * t : ℕ) := by
      have : 0 < K * t := Nat.mul_pos (Nat.succ_pos K') h2
      exact_mod_cast this
    have hsq : Real.sqrt n ≤ Real.sqrt ((1 + ε) * (1 + (t:ℝ)⁻¹)) * Real.sqrt (K * t : ℕ) := by
      rw [← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      have h4 : (n:ℝ) ≤ ((K:ℝ) + 1) * (t + 1) := by exact_mod_cast hlt.le
      refine h4.trans (le_of_eq ?_)
      push_cast; rw [hKr]; simp only [ε]; field_simp
    calc ENNReal.ofReal (Real.sqrt n) * minimaxRisk Q n
        ≤ ENNReal.ofReal (Real.sqrt ((1 + ε) * (1 + (t:ℝ)⁻¹)) * Real.sqrt (K * t : ℕ)) *
          minimaxRisk Q (t + K * t) := by
          gcongr
          exact minimaxRisk_antitone Q hle
      _ = ENNReal.ofReal (Real.sqrt ((1 + ε) * (1 + (t:ℝ)⁻¹))) *
          (ENNReal.ofReal (Real.sqrt (K * t : ℕ)) * minimaxRisk Q (t + K * t)) := by
          rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), mul_assoc]
      _ ≤ ENNReal.ofReal (Real.sqrt ((1 + ε) * (1 + (t:ℝ)⁻¹))) * ENNReal.ofReal (C + ε) := by
          gcongr; exact ht₀ t h1
      _ = ENNReal.ofReal (Real.sqrt ((1 + ε) * (1 + (t:ℝ)⁻¹)) * (C + ε)) :=
          (ENNReal.ofReal_mul (Real.sqrt_nonneg _)).symm
      _ ≤ ENNReal.ofReal c' := ENNReal.ofReal_le_ofReal h3.le
  exact (limsup_le_of_le (by isBoundedDefault) hev).trans_lt hc3

/-- **Theorem 1(1) in pattern form.** -/
theorem tendsto_Cgauss_pat (hk : 0 < k) (hℓ : ∀ y x, 0 < ℓ y x) (hQ : PatChan ℓ a Q) :
    Tendsto (fun n : ℕ => ENNReal.ofReal (Real.sqrt n) * minimaxRisk Q n) atTop (𝓝 (Cgauss Q)) := by
  have hlow : Cgauss Q ≤ liminf (fun n : ℕ => ENNReal.ofReal (Real.sqrt n) * minimaxRisk Q n) atTop :=
    Cgauss_le_liminf hℓ (N := fun n => n) tendsto_id (fun _ => hQ) hQ fun _ => tendsto_const_nhds
  refine tendsto_of_le_liminf_of_limsup_le hlow ?_
  by_cases hid : Identifying Q
  · exact limsup_le_Cgauss hk hℓ hQ hid
  · rw [Cgauss, if_neg hid]; exact le_top

/-- A channel whose used outputs are positive has a positive pattern representation. -/
lemma usedPositive_pat (h : UsedPositive Q) : ∃ (ℓ : α → Fin k → ℝ) (a : α → ℝ),
    (∀ y x, 0 < ℓ y x) ∧ PatChan ℓ a Q := by
  classical
  refine ⟨fun y x => if ∀ x, 0 < Q.trans x y then Q.trans x y else 1,
    fun y => if ∀ x, 0 < Q.trans x y then 1 else 0, fun y x => ?_, fun y => ?_, fun x y => ?_⟩
  · dsimp only; split_ifs with h1
    · exact h1 x
    · exact one_pos
  · split_ifs <;> norm_num
  · split_ifs with h1
    · rw [one_mul]
    · rcases h y with h2 | h2
      · rw [h2 x, zero_mul]
      · exact absurd h2 h1

/-- **Theorem 1(1) (Fixed-channel limit).** For every finite-output channel whose used outputs are
positive on all inputs, `lim √n R_n(Q) = C(Q)` in `[0, ∞]`. -/
theorem fixed_channel_limit (hk : 0 < k) (Q : DMC (Fin k) α) (hQ : UsedPositive Q) :
    Tendsto (fun n : ℕ => ENNReal.ofReal (Real.sqrt n) * minimaxRisk Q n) atTop (𝓝 (Cgauss Q)) := by
  obtain ⟨ℓ, a, hℓ, hp⟩ := usedPositive_pat hQ
  exact tendsto_Cgauss_pat hk hℓ hp

end InfoTheory.PaperProofs.LdpMinimaxKlSharp
