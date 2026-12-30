import InfoTheory.PaperProofs.BooleanSliceSharpMlsiSupport.Draws

/-! Theorem 1(c) (uniform error rate, half filling, sparse asymptotics) and Proposition 1. -/

namespace InfoTheory.PaperProofs.BooleanSliceSharpMlsi

open Real Filter Topology

theorem min_ratio_constant {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    dictatorConstant (((min k (n - k) : ℕ) : ℝ) / n) = dictatorConstant ((k : ℝ) / n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rcases min_choice k (n - k) with h | h <;> rw [h]
  rw [Nat.cast_sub hkn.le, sub_div, div_self hn0.ne']
  exact dictatorConstant_one_sub
    ⟨div_pos (by exact_mod_cast hk) hn0, (div_lt_one hn0).mpr (by exact_mod_cast hkn)⟩

theorem log_div_sq_anti {L x : ℝ} (hL : exp 1 ≤ L) (hx : L ≤ x) :
    log x / x ^ 2 ≤ log L / L ^ 2 := by
  have hL0 : 0 < L := (exp_pos 1).trans_le hL
  have hx0 : 0 < x := hL0.trans_le hx
  have hl : 1 ≤ log L := (le_log_iff_exp_le hL0).mpr hL
  set r := x / L with hr
  have hr1 : 1 ≤ r := (one_le_div hL0).mpr hx
  have hxr : x = r * L := by rw [hr]; field_simp
  have h1 : log x ≤ log L + (r - 1) := by
    rw [hxr, log_mul (by positivity) hL0.ne']
    linarith [log_le_sub_one_of_pos (show 0 < r by positivity)]
  rw [div_le_div_iff₀ (by positivity) (by positivity), hxr]
  have h2 : log L + (r - 1) ≤ r ^ 2 * log L := by nlinarith [mul_nonneg (sub_nonneg.mpr hr1) (sub_nonneg.mpr hl)]
  calc log (r * L) * L ^ 2 ≤ (r ^ 2 * log L) * L ^ 2 := by
        gcongr; rw [← hxr]; linarith
    _ = _ := by ring

/-- Theorem 1(c), uniform sharp asymptotics: the error is `O(log log n / (log n)²)`, uniformly
over `1 ≤ k ≤ n - 1`. -/
theorem theorem1c_uniform : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → k ≤ n - 1 →
    |(n : ℝ) * mlsiConstant n k - dictatorConstant ((k : ℝ) / n)| ≤
      C * (log (log n) / (log n) ^ 2) := by
  obtain ⟨C₀, hC₀⟩ := dictatorConstant_sparse_expansion
  set C₁ := max C₀ 0 with hC₁
  have hC₁0 : 0 ≤ C₁ := le_max_right _ _
  refine ⟨1492 + 4 * C₁ + 11, by positivity, ?_⟩
  have hlogn : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : ∀ᶠ x : ℝ in atTop, 8 ≤ x := eventually_ge_atTop 8
  have h2 : ∀ᶠ x : ℝ in atTop, 1 ≤ log x := tendsto_log_atTop.eventually_ge_atTop 1
  have h3 : ∀ᶠ x : ℝ in atTop, 4 * log x ≤ x / 2 := by
    have := isLittleO_log_id_atTop.def (show (0 : ℝ) < 1 / 8 by norm_num)
    filter_upwards [this, h2, h1] with x hx hl h8
    rw [Real.norm_eq_abs, Real.norm_eq_abs, id, abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)] at hx
    linarith
  have h4 : ∀ᶠ x : ℝ in atTop, x ^ 6 ≤ exp x := by
    have := (isLittleO_pow_exp_atTop (n := 6)).def (show (0 : ℝ) < 1 by norm_num)
    filter_upwards [this, h1] with x hx h8
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (exp_pos x),
      abs_of_nonneg (by positivity), one_mul] at hx
  filter_upwards [hlogn.eventually (h1.and (h2.and (h3.and h4))), eventually_ge_atTop 2]
    with n ⟨hx8, hlx, hx2, hx6⟩ hn k hk hkn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set x := log (n : ℝ) with hxdef
  rw [show exp x = n from exp_log hn0] at hx6
  have hx0 : 0 < x := by linarith
  obtain ⟨-, hlow, hup⟩ := theorem1a hk hkn hn
  rw [abs_sub_comm, abs_of_nonneg hlow]
  set ks := min k (n - k) with hks
  have hks1 : 1 ≤ ks := by omega
  have hks0 : (0 : ℝ) < ks := by exact_mod_cast hks1
  have hE : 1 / x ^ 2 ≤ log x / x ^ 2 := by gcongr
  have hE0 : 0 < 1 / x ^ 2 := by positivity
  by_cases hdense : x ^ 4 ≤ ks
  · have h5 : x ^ 2 ≤ √(ks : ℝ) := by
      apply le_sqrt_of_sq_le; rw [← pow_mul]; exact hdense
    have h6 : 1492 / √(ks : ℝ) ≤ 1492 * (1 / x ^ 2) := by
      rw [mul_one_div]; gcongr
    nlinarith [mul_nonneg hC₁0 (hE0.le.trans hE)]
  · push Not at hdense
    have hb := theorem1b hk hkn hn
    rw [← hks] at hb
    have hksn : ks ≤ n := by omega
    have hcast : ((n - ks + 1 : ℕ) : ℝ) = (n : ℝ) - ks + 1 := by
      rw [Nat.cast_add, Nat.cast_sub hksn, Nat.cast_one]
    rw [hcast] at hb
    set N : ℝ := (n : ℝ) - ks + 1 with hN
    have hksn' : (ks : ℝ) ≤ n := by exact_mod_cast hksn
    have hks1' : (1 : ℝ) ≤ ks := by exact_mod_cast hks1
    have hN1 : 1 ≤ N := by linarith
    have hNn : N ≤ n := by linarith
    have hlN : 0 ≤ log N := log_nonneg hN1
    have hlNx : log N ≤ x := log_le_log (by linarith) hNn
    have hsmall : (ks : ℝ) / n ≤ 1 / x ^ 2 := by
      rw [div_le_div_iff₀ hn0 (by positivity)]
      calc (ks : ℝ) * x ^ 2 ≤ x ^ 4 * x ^ 2 := by gcongr
        _ = x ^ 6 := by ring
        _ ≤ 1 * n := by linarith
    have hRlow : 1 + 1 / x - 3 * (1 / x ^ 2) ≤ n * mlsiConstant n k := by
      refine le_trans ?_ hb
      have a1 : 1 - (ks : ℝ) / n ≤ N / n := by
        rw [hN, le_div_iff₀ hn0, sub_mul, div_mul_cancel₀ _ hn0.ne']; linarith
      have a2 : 1 / x - 1 / x ^ 2 ≤ 1 / (1 + log N) := by
        have : 1 / (1 + x) ≤ 1 / (1 + log N) := by gcongr
        refine le_trans ?_ this
        rw [div_sub_div _ _ hx0.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_pos hx0 hx0]
      have a3 : 1 / (1 + log N) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      have a4 : 0 < 1 / (1 + log N) := by positivity
      have a5 : 0 ≤ (ks : ℝ) / n := by positivity
      nlinarith [mul_le_mul_of_nonneg_right a1 (show 0 ≤ 1 + 1 / (1 + log N) by linarith)]
    -- the one-bit constant
    set p : ℝ := (ks : ℝ) / n with hp
    have hpI : p ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨by positivity, (div_lt_one hn0).mpr (by exact_mod_cast (by omega : ks < n))⟩
    have hLeq : log (1 / p) = x - log ks := by
      rw [hp, one_div_div, log_div hn0.ne' hks0.ne']
    have hlk0 : 0 ≤ log (ks : ℝ) := log_nonneg hks1'
    have hlk : log (ks : ℝ) ≤ 4 * log x := by
      have := log_le_log hks0 hdense.le
      rwa [log_pow] at this
    set L := log (1 / p) with hL
    have hLx : x / 2 ≤ L := by linarith
    have hLx' : L ≤ x := by linarith
    have hL0 : 0 < L := by linarith
    have hexp := hC₀ p hpI (by rw [← hL]; linarith)
    rw [← hL] at hexp
    have hlL : 0 ≤ log L := log_nonneg (by linarith)
    have hlLx : log L ≤ log x := log_le_log hL0 hLx'
    have b1 : log L / L ^ 2 ≤ 4 * (log x / x ^ 2) := by
      calc log L / L ^ 2 ≤ log x / (x / 2) ^ 2 := by gcongr
        _ = _ := by field_simp; norm_num
    have b2 : 1 / L - 1 / x ≤ 8 * (log x / x ^ 2) := by
      have : 1 / L - 1 / x = log ks / (L * x) := by
        rw [div_sub_div _ _ hL0.ne' hx0.ne']; congr 1; linarith
      rw [this]
      calc log (ks : ℝ) / (L * x) ≤ 4 * log x / (x / 2 * x) := by gcongr
        _ = _ := by field_simp; norm_num
    have b3 : C₀ * (log L / L ^ 2) ≤ C₁ * (4 * (log x / x ^ 2)) :=
      (mul_le_mul_of_nonneg_right (le_max_left C₀ 0) (by positivity)).trans
        (mul_le_mul_of_nonneg_left b1 hC₁0)
    have b4 := (abs_le.mp hexp).2
    rw [hp, hks, min_ratio_constant hk (by omega)] at b4
    nlinarith [hE0.trans_le hE]

/-- Theorem 1(c), half filling: `n ρ₀(n, ⌊n/2⌋) = 2 - O(n^{-1/2})`. -/
theorem theorem1c_half_filling : ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
    2 - C / √(n : ℝ) ≤ n * mlsiConstant n (n / 2) ∧ (n : ℝ) * mlsiConstant n (n / 2) ≤ 2 := by
  refine ⟨2986, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨-, h1, h2⟩ := theorem1a (n := n) (k := n / 2) (by omega) (by omega) hn
  have hp : ((n / 2 : ℕ) : ℝ) / n ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos (by exact_mod_cast (by omega : 0 < n / 2)) hn0,
      (div_lt_one hn0).mpr (by exact_mod_cast (by omega : n / 2 < n))⟩
  refine ⟨?_, by linarith [dictatorConstant_le_two hp]⟩
  rw [show min (n / 2) (n - n / 2) = n / 2 by omega] at h2
  have h3 : (n : ℝ) / 4 ≤ ((n / 2 : ℕ) : ℝ) := by
    have : n ≤ 4 * (n / 2) := by omega
    have : (n : ℝ) ≤ 4 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hs : 0 < √(n : ℝ) := sqrt_pos.mpr hn0
  have h4 : √(n : ℝ) / 2 ≤ √((n / 2 : ℕ) : ℝ) := by
    have : √((n : ℝ) / 4) = √(n : ℝ) / 2 := by
      rw [sqrt_div hn0.le, show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
    rw [← this]; exact sqrt_le_sqrt h3
  have h5 : 1492 / √((n / 2 : ℕ) : ℝ) ≤ 2984 / √(n : ℝ) := by
    calc _ ≤ 1492 / (√(n : ℝ) / 2) := by gcongr
      _ = _ := by field_simp; norm_num
  have h6 := two_sub_dictatorConstant_le hp
  have h7 : ((n / 2 : ℕ) : ℝ) / n - 1 / 2 ≤ 0 ∧ -(1 / (2 * (n : ℝ))) ≤ ((n / 2 : ℕ) : ℝ) / n - 1 / 2 := by
    have a1 : 2 * ((n / 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : 2 * (n / 2) ≤ n)
    have a2 : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : n ≤ 2 * (n / 2) + 1)
    have e : ((n / 2 : ℕ) : ℝ) / n - 1 / 2 = (2 * ((n / 2 : ℕ) : ℝ) - n) / (2 * n) := by field_simp
    rw [e]
    constructor
    · exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    · rw [← neg_div]; gcongr; linarith
  have h8 : 4 * (((n / 2 : ℕ) : ℝ) / n - 1 / 2) ^ 2 ≤ 2 / √(n : ℝ) := by
    have a1 : (((n / 2 : ℕ) : ℝ) / n - 1 / 2) ^ 2 ≤ (1 / (2 * (n : ℝ))) ^ 2 := by
      apply sq_le_sq.mpr
      rw [abs_of_nonpos h7.1, abs_of_pos (by positivity)]; linarith [h7.2]
    have a2 : √(n : ℝ) ≤ n := by
      rw [sqrt_le_left hn0.le]; nlinarith
    calc _ ≤ 4 * (1 / (2 * (n : ℝ))) ^ 2 := by gcongr
      _ = 1 / n * (1 / n) := by field_simp; norm_num
      _ ≤ 1 / n * 1 := by gcongr; rw [div_le_one hn0]; linarith
      _ ≤ 2 / √(n : ℝ) := by
        rw [mul_one, div_le_div_iff₀ hn0 hs]; linarith
  have h9 : (2986 : ℝ) / √(n : ℝ) = 2984 / √(n : ℝ) + 2 / √(n : ℝ) := by ring
  linarith

/-- Theorem 1(c), sparse asymptotics: `n ρ₀(n,k) = 1 + 1/L + O(log L / L²)` as
`L = log (n / k_*) → ∞`. -/
theorem theorem1c_sparse : ∃ C L₀ : ℝ, ∀ n k : ℕ, 2 ≤ n → 1 ≤ k → k ≤ n - 1 →
    L₀ ≤ log ((n : ℝ) / (min k (n - k) : ℕ)) →
    |(n : ℝ) * mlsiConstant n k - (1 + 1 / log ((n : ℝ) / (min k (n - k) : ℕ)))| ≤
      C * (log (log ((n : ℝ) / (min k (n - k) : ℕ))) /
        log ((n : ℝ) / (min k (n - k) : ℕ)) ^ 2) := by
  obtain ⟨C, hC, hev⟩ := theorem1c_uniform
  obtain ⟨C₀, hC₀⟩ := dictatorConstant_sparse_expansion
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hev
  refine ⟨C + C₀, max 4 (log (n₀ + 1)), fun n k hn hk hkn hL => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set ks := min k (n - k) with hks
  have hks1 : (1 : ℝ) ≤ ks := by exact_mod_cast (by omega : 1 ≤ ks)
  have hks0 : (0 : ℝ) < ks := by linarith
  set L := log ((n : ℝ) / ks) with hLdef
  have hL4 : 4 ≤ L := (le_max_left _ _).trans hL
  have hLx : L ≤ log n := log_le_log (by positivity) (div_le_self hn0.le hks1)
  have hnn : n₀ ≤ n := by
    have h1 : log ((n₀ : ℝ) + 1) ≤ log n := ((le_max_right _ _).trans hL).trans hLx
    have h2 := (log_le_log_iff (by positivity) hn0).mp h1
    have : ((n₀ + 1 : ℕ) : ℝ) ≤ n := by push_cast; exact h2
    have : n₀ + 1 ≤ n := by exact_mod_cast this
    omega
  have h1 := hn₀ n hnn k hk hkn
  have hp : (ks : ℝ) / n ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_one hn0).mpr (by exact_mod_cast (by omega : ks < n))⟩
  have h2 := hC₀ _ hp (by rw [one_div_div]; exact hL4)
  rw [one_div_div, ← hLdef, hks, min_ratio_constant hk (by omega)] at h2
  have h3 := log_div_sq_anti (by linarith [exp_one_lt_d9] : exp 1 ≤ L) hLx
  have h4 := mul_le_mul_of_nonneg_left h3 hC
  calc _ ≤ |(n : ℝ) * mlsiConstant n k - dictatorConstant ((k : ℝ) / n)| +
        |dictatorConstant ((k : ℝ) / n) - (1 + 1 / L)| := abs_sub_le _ _ _
    _ ≤ _ := by rw [add_mul]; linarith

/-! ### Proposition 1 -/

/-- The number of grid steps on each side, `M_n = ⌈8 n log(e n)⌉`. -/
noncomputable def gridSize (n : ℕ) : ℤ := ⌈8 * (n : ℝ) * log (exp 1 * n)⌉

theorem gridSize_nonneg (n : ℕ) : 0 ≤ gridSize n := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp [gridSize]
  refine Int.ceil_nonneg ?_
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast h
  have h2 : 1 ≤ exp 1 := one_le_exp (by norm_num)
  have : 0 ≤ log (exp 1 * n) := log_nonneg (by nlinarith)
  positivity

/-- The elementary finite approximant `φ_grid(n,k)`. -/
noncomputable def phiGrid (n k : ℕ) : ℝ :=
  1 / (n : ℝ) * (Finset.Icc (-gridSize n) (gridSize n)).inf'
    ⟨0, Finset.mem_Icc.mpr ⟨neg_nonpos.mpr (gridSize_nonneg n), gridSize_nonneg n⟩⟩
    fun j => logisticQuotient (logOdds ((k : ℝ) / n)) ((j : ℝ) / n)

/-- Far tilts are never optimal. -/
theorem two_le_logisticQuotient {p A t : ℝ} (hp : 0 < p) (hhalf : p ≤ 1 / 2) (hA : 1 ≤ A)
    (hpA : log (1 / p) ≤ A) (ht : 8 * A ≤ |t|) : 2 ≤ logisticQuotient (logOdds p) t := by
  have hp' : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp, by linarith⟩
  have ht0 : t ≠ 0 := by rintro rfl; rw [abs_zero] at ht; linarith
  rw [logisticQuotient, ite_eq_right ht0, sigmoid_logOdds hp']
  set x := sigmoid (logOdds p + t) with hx
  have hxI : x ∈ Set.Ioo (0 : ℝ) 1 := sigmoid_mem _
  have hlx : logOdds x = logOdds p + t := logOdds_sigmoid _
  have hne : x ≠ p := by
    intro h; rw [h] at hlx; exact ht0 (by linarith)
  rw [le_div_iff₀ (binaryKL_pos hxI hp' hne)]
  rcases lt_or_gt_of_ne ht0 with h | h
  · have hxp : x ≤ p := (logOdds_strictMono hxI hp').mp (by linarith)
    rw [abs_of_neg h] at ht
    have hsec := mul_log_div_le_secant (p := 1 - p) (y := 1 - x) (one_sub_mem hp')
      ⟨by linarith, by linarith [hxI.1]⟩
    rw [sub_sub_cancel, one_div, log_inv, show 1 - x - (1 - p) = p - x by ring] at hsec
    have h0 : x * log (x / p) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hxI.1.le
      (log_nonpos (div_nonneg hxI.1.le hp.le) ((div_le_one hp).mpr hxp))
    have h2 := neg_log_one_sub_le hp hhalf
    have h3 : (p - x) / p * -log (1 - p) ≤ (p - x) / p * (2 * p * log 2) :=
      mul_le_mul_of_nonneg_left h2 (div_nonneg (by linarith) hp.le)
    have h4 : (p - x) / p * (2 * p * log 2) = 2 * log 2 * (p - x) := by field_simp
    have h5 : binaryKL x p ≤ 2 * log 2 * (p - x) := by unfold binaryKL; linarith
    have h6 : 0 ≤ p - x := by linarith
    nlinarith [mul_nonneg h6 (show 0 ≤ -t - 8 by linarith), log_two_bounds.2,
      mul_nonneg h6 (show 0 ≤ 1 - log 2 by linarith [log_two_bounds.2])]
  · have hxp : p ≤ x := (logOdds_strictMono hp' hxI).mp (by linarith)
    rw [abs_of_pos h] at ht
    have hsec := mul_log_div_le_secant (p := p) (y := x) hp' ⟨hxp, hxI.2.le⟩
    have h1p : 0 < 1 - p := by linarith
    have h0 : (1 - x) * log ((1 - x) / (1 - p)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith [hxI.2])
        (log_nonpos (div_nonneg (by linarith [hxI.2]) h1p.le)
          ((div_le_one h1p).mpr (by linarith)))
    have h6 : 0 ≤ x - p := by linarith
    have h3 : (x - p) / (1 - p) * log (1 / p) ≤ (2 * (x - p)) * A := by
      apply mul_le_mul _ hpA (log_nonneg ((one_le_div hp).mpr (by linarith))) (by linarith)
      rw [div_le_iff₀ h1p]; nlinarith
    have h5 : binaryKL x p ≤ 2 * (x - p) * A := by unfold binaryKL; linarith
    nlinarith [mul_nonneg h6 (show 0 ≤ t - 8 * A by linarith), mul_nonneg h6 (show 0 ≤ A by linarith)]

/-- Proposition 1, finite bounds: `1 ≤ n φ_grid(n,k) / c(k/n) ≤ e^{1/n}`. -/
theorem proposition1_ratio {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n - 1) :
    1 ≤ n * phiGrid n k / dictatorConstant ((k : ℝ) / n) ∧
      n * phiGrid n k / dictatorConstant ((k : ℝ) / n) ≤ exp (1 / (n : ℝ)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkn' : (k : ℝ) + 1 ≤ n := by exact_mod_cast (by omega : k + 1 ≤ n)
  set p : ℝ := (k : ℝ) / n with hpdef
  have hp : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨by positivity, (div_lt_one hn0).mpr (by linarith)⟩
  have hc : 0 < dictatorConstant p := by linarith [one_le_dictatorConstant hp]
  set hne : (Finset.Icc (-gridSize n) (gridSize n)).Nonempty :=
    ⟨0, Finset.mem_Icc.mpr ⟨neg_nonpos.mpr (gridSize_nonneg n), gridSize_nonneg n⟩⟩
  set V := (Finset.Icc (-gridSize n) (gridSize n)).inf' hne
    fun j => logisticQuotient (logOdds p) ((j : ℝ) / n) with hV
  have hphi : (n : ℝ) * phiGrid n k = V := by
    unfold phiGrid; rw [← mul_assoc, mul_one_div_cancel hn0.ne', one_mul]
  rw [hphi]
  constructor
  · rw [le_div_iff₀ hc, one_mul]
    exact Finset.le_inf' _ _ fun j _ => dictatorConstant_le_logisticQuotient hp _
  · rw [div_le_iff₀ hc]
    have hVF : ∀ t : ℝ, V ≤ exp (1 / (n : ℝ)) * logisticQuotient (logOdds p) t := by
      intro t
      by_cases ht : |t| ≤ (gridSize n : ℝ) / n
      · have hbound : |(n : ℝ) * t| ≤ gridSize n := by
          rw [abs_mul, abs_of_pos hn0]
          rwa [le_div_iff₀ hn0, mul_comm] at ht
        obtain ⟨b1, b2⟩ := abs_le.mp hbound
        have hj : round ((n : ℝ) * t) ∈ Finset.Icc (-gridSize n) (gridSize n) := by
          have hr := abs_sub_round ((n : ℝ) * t)
          obtain ⟨r1, r2⟩ := abs_le.mp hr
          rw [Finset.mem_Icc]
          constructor
          · have : ((-gridSize n : ℤ) : ℝ) < ((round ((n : ℝ) * t) + 1 : ℤ) : ℝ) := by
              push_cast; linarith
            have := Int.cast_lt.mp this
            omega
          · have : ((round ((n : ℝ) * t) : ℤ) : ℝ) < ((gridSize n + 1 : ℤ) : ℝ) := by
              push_cast; linarith
            have := Int.cast_lt.mp this
            omega
        refine (Finset.inf'_le _ hj).trans ?_
        have h1 := (logisticQuotient_shift_right (logOdds p) t
          ((round ((n : ℝ) * t) : ℝ) / n - t)).2
        rw [add_sub_cancel] at h1
        refine h1.trans (mul_le_mul_of_nonneg_right ?_ (logisticQuotient_pos _ _).le)
        apply exp_le_exp.mpr
        have h2 : (round ((n : ℝ) * t) : ℝ) / n - t = -(((n : ℝ) * t - round ((n : ℝ) * t)) / n) := by
          field_simp; ring
        rw [h2, abs_neg, abs_div, abs_of_pos hn0]
        have h3 := abs_sub_round ((n : ℝ) * t)
        rw [mul_div_assoc']
        gcongr
        linarith
      · push Not at ht
        have hzero : V ≤ 2 := by
          have h0 : (0 : ℤ) ∈ Finset.Icc (-gridSize n) (gridSize n) :=
            Finset.mem_Icc.mpr ⟨neg_nonpos.mpr (gridSize_nonneg n), gridSize_nonneg n⟩
          have h1 := Finset.inf'_le (fun j : ℤ => logisticQuotient (logOdds p) ((j : ℝ) / n)) h0
          refine h1.trans (le_of_eq ?_)
          simp [logisticQuotient]
        have hA : log (exp 1 * n) = 1 + log n := by
          rw [log_mul (exp_pos 1).ne' hn0.ne', log_exp]
        have hA1 : 1 ≤ log (exp 1 * n) := by rw [hA]; linarith [log_nonneg hn1]
        have hfar : 8 * log (exp 1 * n) ≤ |t| := by
          refine le_trans ?_ ht.le
          rw [le_div_iff₀ hn0]
          calc _ = 8 * (n : ℝ) * log (exp 1 * n) := by ring
            _ ≤ _ := Int.le_ceil _
        have hlogp {r : ℝ} (hr0 : 0 < r) (hr : 1 / (n : ℝ) ≤ r) : log (1 / r) ≤ log (exp 1 * n) := by
          have : 1 / r ≤ n := by
            rw [div_le_iff₀ hr0]; rw [div_le_iff₀ hn0] at hr; linarith
          have := log_le_log (by positivity) this
          linarith
        have h2 : 2 ≤ logisticQuotient (logOdds p) t := by
          rcases le_total p (1 / 2) with h | h
          · exact two_le_logisticQuotient hp.1 h hA1
              (hlogp hp.1 (by rw [hpdef]; gcongr)) hfar
          · rw [← logisticQuotient_neg, ← logOdds_one_sub hp]
            refine two_le_logisticQuotient (by linarith [hp.2]) (by linarith) hA1
              (hlogp (by linarith [hp.2]) ?_) (by rwa [abs_neg])
            rw [hpdef, one_sub_div hn0.ne']; gcongr; linarith
        have h3 : 1 ≤ exp (1 / (n : ℝ)) := one_le_exp (by positivity)
        nlinarith
    have h4 : exp (-(1 / (n : ℝ))) * V ≤ dictatorConstant p := by
      refine le_dictatorConstant_of_logistic hp fun t => ?_
      rw [exp_neg, inv_mul_le_iff₀ (exp_pos _)]
      exact hVF t
    rwa [exp_neg, inv_mul_le_iff₀ (exp_pos _)] at h4

/-- Proposition 1, limit: `ρ₀(n,k) / φ_grid(n,k) → 1` uniformly over `1 ≤ k ≤ n - 1`. -/
theorem proposition1_limit : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → k ≤ n - 1 →
    |mlsiConstant n k / phiGrid n k - 1| ≤ ε := by
  intro ε hε
  obtain ⟨C, hC, hev⟩ := theorem1c_uniform
  have hlogn : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun x : ℝ => C * (1 / x)) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul C
  have h2 : Tendsto (fun n : ℕ => exp (1 / (n : ℝ))) atTop (𝓝 1) := by
    have h3 : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
    have h4 := (continuous_exp.tendsto 0).comp h3
    rw [exp_zero] at h4
    exact h4
  filter_upwards [hev, eventually_ge_atTop 2, hlogn.eventually (eventually_gt_atTop 1),
    (h1.comp hlogn).eventually (gt_mem_nhds (show (0 : ℝ) < ε / 2 by positivity)),
    h2.eventually (gt_mem_nhds (show (1 : ℝ) < 1 + ε / 2 by linarith))]
    with n hR hn hx hsmall hexp k hk hkn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hp : (k : ℝ) / n ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos (by exact_mod_cast hk) hn0,
      (div_lt_one hn0).mpr (by exact_mod_cast (by omega : k < n))⟩
  obtain ⟨g1, g2⟩ := proposition1_ratio hn hk hkn
  have hRk := hR k hk hkn
  have hc1 := one_le_dictatorConstant hp
  set c := dictatorConstant ((k : ℝ) / n)
  have hc0 : 0 < c := by linarith
  rw [le_div_iff₀ hc0, one_mul] at g1
  rw [div_le_iff₀ hc0] at g2
  have hW0 : 0 < (n : ℝ) * phiGrid n k := by linarith
  have e : mlsiConstant n k / phiGrid n k =
      ((n : ℝ) * mlsiConstant n k) / (n * phiGrid n k) := by
    rw [mul_div_mul_left _ _ hn0.ne']
  have hdev : |(n : ℝ) * mlsiConstant n k - c| ≤ ε / 2 := by
    refine hRk.trans (le_trans ?_ hsmall.le)
    have hx0 : 0 < log (n : ℝ) := by linarith
    refine mul_le_mul_of_nonneg_left ?_ hC
    rw [div_le_div_iff₀ (by positivity) hx0]
    have := log_le_sub_one_of_pos hx0
    nlinarith
  rw [e, div_sub_one hW0.ne', abs_div, abs_of_pos hW0, div_le_iff₀ hW0]
  have h5 : |c - n * phiGrid n k| ≤ ε / 2 * c := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    nlinarith
  calc _ ≤ |(n : ℝ) * mlsiConstant n k - c| + |c - n * phiGrid n k| := abs_sub_le _ _ _
    _ ≤ ε / 2 + ε / 2 * c := add_le_add hdev h5
    _ ≤ ε * (n * phiGrid n k) := by nlinarith

end InfoTheory.PaperProofs.BooleanSliceSharpMlsi
