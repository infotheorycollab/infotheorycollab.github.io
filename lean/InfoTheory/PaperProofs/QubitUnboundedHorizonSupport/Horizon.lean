import InfoTheory.PaperProofs.QubitUnboundedHorizonSupport.Converse

/-!
# Theorem 3: the remaining parts

From the tuned short-block converse (`TunedShortBlockBounds`) and the repetition-code bound:

* `converseBound_mono` — `Φ(z)/z` is nondecreasing, so `z₀ Φ(z) ≤ z Φ(z₀)` for `0 < z ≤ z₀`;
* `converseBound_at_z₀_lt` — the operating-point inequality holds strictly;
* `rate_lt` — `Q^{(j)}/j < (7/500) δ²` whenever `4jδ² ≤ z₀`;
* `gap_all_le` — Theorem 3(1) for every `1 ≤ j ≤ k`;
* `blocklength_window` — Theorem 3(3);
* `ratio_bound`, `ratio_diverges` — Theorem 3(4).
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.QubitUnboundedHorizon

open QubitUniformHorizonSharp QubitRepetition

/-! ### Monotonicity of `Φ(z)/z` -/

/-- `x ↦ x log(1 + c/x)` is nondecreasing on `(0, ∞)`. -/
theorem mul_log_one_add_div_mono {c x y : ℝ} (hc : 0 < c) (hx : 0 < x) (hxy : x ≤ y) :
    x * Real.log (1 + c / x) ≤ y * Real.log (1 + c / y) := by
  have hy : 0 < y := hx.trans_le hxy
  have hax : 0 < 1 + c / x := by positivity
  have hay : 0 < 1 + c / y := by positivity
  have h1 : Real.log (1 + c / x) - Real.log (1 + c / y) ≤ (1 + c / x) / (1 + c / y) - 1 := by
    rw [← Real.log_div hax.ne' hay.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hax hay)
  have h2 : 1 - (1 + c / y)⁻¹ ≤ Real.log (1 + c / y) := Real.one_sub_inv_le_log_of_pos hay
  have e1 : (1 + c / x) / (1 + c / y) - 1 = c * (y - x) / (x * (y + c)) := by
    field_simp; ring
  have e2 : 1 - (1 + c / y)⁻¹ = c / (y + c) := by
    field_simp; ring
  rw [e1] at h1
  rw [e2] at h2
  have h1' : x * (Real.log (1 + c / x) - Real.log (1 + c / y)) ≤ c * (y - x) / (y + c) := by
    have := mul_le_mul_of_nonneg_left h1 hx.le
    calc x * (Real.log (1 + c / x) - Real.log (1 + c / y)) ≤ x * (c * (y - x) / (x * (y + c))) :=
          this
      _ = c * (y - x) / (y + c) := by field_simp
  have h2' : (y - x) * (c / (y + c)) ≤ (y - x) * Real.log (1 + c / y) :=
    mul_le_mul_of_nonneg_left h2 (by linarith)
  have e3 : (y - x) * (c / (y + c)) = c * (y - x) / (y + c) := by ring
  nlinarith

/-- `z ↦ z (1 + log(1 + 32/z))` is nondecreasing on `(0, ∞)`. -/
theorem phi_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    x * (1 + Real.log (1 + 32 / x)) ≤ y * (1 + Real.log (1 + 32 / y)) := by
  have := mul_log_one_add_div_mono (c := 32) (by norm_num) hx hxy
  nlinarith

/-- `Φ(z)/z` is nondecreasing: `z' Φ(z) ≤ z Φ(z')` for `0 < z ≤ z'`. -/
theorem converseBound_mono {z z' : ℝ} (hz : 0 < z) (hzz : z ≤ z') :
    z' * converseBound z ≤ z * converseBound z' := by
  have hz' : 0 < z' := hz.trans_le hzz
  have hphi := phi_mono hz hzz
  have hg : 10 ^ 6 * z + (2 + 2 ^ 24) / 32 * (z * (1 + Real.log (1 + 32 / z))) ≤
      10 ^ 6 * z' + (2 + 2 ^ 24) / 32 * (z' * (1 + Real.log (1 + 32 / z'))) := by
    nlinarith
  have e : ∀ w, converseBound w =
      w * (10 ^ 6 * w + (2 + 2 ^ 24) / 32 * (w * (1 + Real.log (1 + 32 / w)))) := by
    intro w; unfold converseBound; ring
  rw [e z, e z']
  have := mul_le_mul_of_nonneg_left hg (mul_pos hz hz').le
  nlinarith

/-- The operating-point inequality `Φ(z₀) < log 2 · (7/250) z₀ / 8`, strictly. -/
theorem converseBound_at_z₀_lt :
    converseBound z₀ < Real.log 2 * ((7 / 250 : ℝ) * z₀ / 8) := by
  have hz : 0 < z₀ := by unfold z₀; positivity
  have hz32 : 32 / z₀ = 2 ^ 38 := by unfold z₀; rw [div_inv_eq_mul]; norm_num
  have hlog : Real.log (1 + 32 / z₀) ≤ 39 * Real.log 2 := by
    have hpow : Real.log ((2 : ℝ) ^ 39) = 39 * Real.log 2 := by rw [Real.log_pow]; norm_num
    rw [hz32, ← hpow]
    exact Real.log_le_log (by positivity) (by norm_num)
  have hl2 := Real.log_two_lt_d9
  have hl2' := Real.log_two_gt_d9
  have hdiv : z₀ / 32 = (2 ^ 38 : ℝ)⁻¹ := by unfold z₀; norm_num
  have key : 10 ^ 6 * z₀ + (2 + 2 ^ 24) * (z₀ / 32) * (1 + Real.log (1 + 32 / z₀)) <
      Real.log 2 * ((7 / 250 : ℝ) / 8) := by
    rw [hdiv]
    have h1 : (2 + 2 ^ 24 : ℝ) * (2 ^ 38 : ℝ)⁻¹ * (1 + Real.log (1 + 32 / z₀)) ≤
        (2 + 2 ^ 24 : ℝ) * (2 ^ 38 : ℝ)⁻¹ * (1 + 39 * 0.6931471808) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    have h2 : (10 : ℝ) ^ 6 * z₀ = 10 ^ 6 * (2 ^ 33 : ℝ)⁻¹ := rfl
    rw [h2]
    have h3 : (10 : ℝ) ^ 6 * (2 ^ 33 : ℝ)⁻¹ +
        (2 + 2 ^ 24 : ℝ) * (2 ^ 38 : ℝ)⁻¹ * (1 + 39 * 0.6931471808) <
        0.6931471803 * ((7 / 250 : ℝ) / 8) := by norm_num
    nlinarith
  calc
    converseBound z₀ = z₀ * (10 ^ 6 * z₀ + (2 + 2 ^ 24) * (z₀ / 32) *
        (1 + Real.log (1 + 32 / z₀))) := by unfold converseBound; ring
    _ < z₀ * (Real.log 2 * ((7 / 250 : ℝ) / 8)) := mul_lt_mul_of_pos_left key hz
    _ = Real.log 2 * ((7 / 250 : ℝ) * z₀ / 8) := by ring

/-! ### The rate bound at every short block -/

/-- `Q^{(j)}(𝒩_{δ,8})/j < (7/500) δ²` for every `j ≥ 1` with `4jδ² ≤ z₀`. -/
theorem rate_lt (h : TunedShortBlockBounds) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ (2 ^ 10 : ℝ)⁻¹)
    {j : ℕ} (hj : 0 < j) (hz : 4 * (j : ℝ) * δ ^ 2 ≤ z₀) :
    coherentInfoRegN (tunedPauli δ hδ hδ') j < (7 / 500 : ℝ) * δ ^ 2 := by
  have hjR : 0 < (j : ℝ) := by exact_mod_cast hj
  have hz0 : 0 < z₀ := by unfold z₀; positivity
  set z := 4 * (j : ℝ) * δ ^ 2 with hzdef
  have hzpos : 0 < z := by positivity
  have hb := h δ hδ hδ' j hj hz
  have hm := converseBound_mono hzpos hz
  have hs := converseBound_at_z₀_lt
  have hln : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- z₀ · ln2 · j · R ≤ z₀ Φ(z) ≤ z Φ(z₀) < z ln2 (7/250) z₀/8
  have h1 : z₀ * (Real.log 2 * (j : ℝ) * coherentInfoRegN (tunedPauli δ hδ hδ') j) <
      z * (Real.log 2 * ((7 / 250 : ℝ) * z₀ / 8)) := by
    calc z₀ * (Real.log 2 * (j : ℝ) * coherentInfoRegN (tunedPauli δ hδ hδ') j)
        ≤ z₀ * converseBound z := mul_le_mul_of_nonneg_left hb hz0.le
      _ ≤ z * converseBound z₀ := hm
      _ < z * (Real.log 2 * ((7 / 250 : ℝ) * z₀ / 8)) := mul_lt_mul_of_pos_left hs hzpos
  have h2 : z * (Real.log 2 * ((7 / 250 : ℝ) * z₀ / 8)) =
      z₀ * (Real.log 2 * (j : ℝ) * ((7 / 500 : ℝ) * δ ^ 2)) := by
    rw [hzdef]; ring
  rw [h2] at h1
  have h3 := lt_of_mul_lt_mul_left h1 hz0.le
  exact lt_of_mul_lt_mul_left h3 (mul_pos hln hjR).le

/-! ### Theorem 3(1) for every `j ≤ k` -/

/-- The parameter `δ_k = √(z₀/(4k))`. -/
noncomputable def deltaK (k : ℕ) : ℝ := Real.sqrt (z₀ / (4 * (k : ℝ)))

theorem deltaK_pos {k : ℕ} (hk : 0 < k) : 0 < deltaK k := by
  have : 0 < (k : ℝ) := by exact_mod_cast hk
  unfold deltaK z₀; positivity

theorem deltaK_sq {k : ℕ} (hk : 0 < k) : deltaK k ^ 2 = z₀ / (4 * (k : ℝ)) := by
  have : 0 < (k : ℝ) := by exact_mod_cast hk
  unfold deltaK; rw [Real.sq_sqrt]; unfold z₀; positivity

theorem deltaK_le {k : ℕ} (hk : 0 < k) : deltaK k ≤ (2 ^ 10 : ℝ)⁻¹ := by
  have hk1 : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hsq : deltaK k ^ 2 ≤ ((2 ^ 10 : ℝ)⁻¹) ^ 2 := by
    rw [deltaK_sq hk, div_le_iff₀ (by positivity : 0 < 4 * (k : ℝ))]
    unfold z₀
    have : (0 : ℝ) ≤ (2 ^ 33 : ℝ)⁻¹ := by positivity
    nlinarith
  exact (pow_le_pow_iff_left₀ (deltaK_pos hk).le (by positivity) (by norm_num)).1 hsq

/-- **Theorem 3(1)** for every `1 ≤ j ≤ k`: the qubit channel `𝒩_{δ_k,8}` has
`Q - Q^{(j)}/j ≥ (7/500) δ_k² = (7/500)·2^{-35}/k`. -/
theorem gap_all_le (h : TunedShortBlockBounds) {k : ℕ} (hk : 0 < k) {j : ℕ} (hj : 0 < j)
    (hjk : j ≤ k) :
    (7 / 500 : ℝ) * deltaK k ^ 2 ≤
      quantumCapacity (tunedPauli (deltaK k) (deltaK_pos hk) (deltaK_le hk)) -
        coherentInfoRegN (tunedPauli (deltaK k) (deltaK_pos hk) (deltaK_le hk)) j := by
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hjk' : (j : ℝ) ≤ k := by exact_mod_cast hjk
  have hz : 4 * (j : ℝ) * deltaK k ^ 2 ≤ z₀ := by
    rw [deltaK_sq hk]
    have hz0 : 0 < z₀ := by unfold z₀; positivity
    rw [show 4 * (j : ℝ) * (z₀ / (4 * k)) = z₀ * (j / k) by field_simp]
    have : (j : ℝ) / k ≤ 1 := (div_le_one hkR).2 hjk'
    nlinarith
  have hr := rate_lt h (deltaK_pos hk) (deltaK_le hk) hj hz
  have hcap := (tuned_repetition_rate (deltaK_pos hk) (deltaK_le hk))
  have hQ : (7 / 250 : ℝ) * deltaK k ^ 2 ≤
      quantumCapacity (tunedPauli (deltaK k) (deltaK_pos hk) (deltaK_le hk)) :=
    hcap.1.trans hcap.2
  linarith

theorem deltaK_gap_eq {k : ℕ} (hk : 0 < k) :
    (7 / 500 : ℝ) * deltaK k ^ 2 = (7 / 500 : ℝ) * (2 ^ 35 : ℝ)⁻¹ / k := by
  rw [deltaK_sq hk]; unfold z₀; field_simp; norm_num

/-! ### Theorem 3(3): the blocklength window -/

/-- **Theorem 3(3).** For `δ ∈ (0, 2^{-10}]`, every `j ≥ 1` with `j ≤ 2^{-35} δ^{-2}` has
`Q^{(j)}/j < (7/500) δ²`, while `j = ⌈2/δ²⌉` has `Q^{(j)}/j ≥ (7/250) δ² > (7/500) δ²`. Hence the
least `j` with `Q^{(j)}/j ≥ (7/500) δ²` lies in `(2^{-35} δ^{-2}, ⌈2/δ²⌉]`. -/
theorem blocklength_window (h : TunedShortBlockBounds) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ ≤ (2 ^ 10 : ℝ)⁻¹) :
    (∀ j : ℕ, 0 < j → (7 / 500 : ℝ) * δ ^ 2 ≤ coherentInfoRegN (tunedPauli δ hδ hδ') j →
        (2 ^ 35 : ℝ)⁻¹ / δ ^ 2 < j) ∧
      0 < repetitionBlock 2 δ ∧
      (7 / 500 : ℝ) * δ ^ 2 < coherentInfoRegN (tunedPauli δ hδ hδ') (repetitionBlock 2 δ) := by
  refine ⟨fun j hj hge => ?_, ?_, ?_⟩
  · by_contra hcon
    push_neg at hcon
    have hd2 : 0 < δ ^ 2 := by positivity
    have hz : 4 * (j : ℝ) * δ ^ 2 ≤ z₀ := by
      rw [le_div_iff₀ hd2] at hcon
      unfold z₀
      have : (2 ^ 33 : ℝ)⁻¹ = 4 * (2 ^ 35 : ℝ)⁻¹ := by norm_num
      rw [this]; nlinarith
    exact absurd hge (not_le.2 (rate_lt h hδ hδ' hj hz))
  · unfold repetitionBlock
    exact Nat.ceil_pos.2 (by positivity)
  · have hcap := (tuned_repetition_rate hδ hδ').1
    have : (7 / 500 : ℝ) * δ ^ 2 < (7 / 250 : ℝ) * δ ^ 2 := by
      have : 0 < δ ^ 2 := by positivity
      linarith
    exact this.trans_le hcap

/-! ### Theorem 3(4): divergent superadditivity ratio -/

/-- The constant `C = 10^6 + (2 + 2^{24})/32` in `Φ(z) ≤ C z² (1 + log(1 + 32/z))`. -/
noncomputable def ratioConst : ℝ := 10 ^ 6 + (2 + 2 ^ 24) / 32

theorem converseBound_le (z : ℝ) (hz : 0 < z) :
    converseBound z ≤ ratioConst * z ^ 2 * (1 + Real.log (1 + 32 / z)) := by
  have h32 : 0 ≤ 32 / z := by positivity
  have hL : 1 ≤ 1 + Real.log (1 + 32 / z) := by
    have : 0 ≤ Real.log (1 + 32 / z) := Real.log_nonneg (by linarith)
    linarith
  unfold converseBound ratioConst
  nlinarith [sq_nonneg z]

/-- For `z ≤ z₀`, `1 + log(1 + 32/z) ≤ 2 log(1/z)`. -/
theorem one_add_log_le {z : ℝ} (hz : 0 < z) (hz0 : z ≤ z₀) :
    1 + Real.log (1 + 32 / z) ≤ 2 * Real.log (1 / z) := by
  have hz1 : z ≤ 1 := hz0.trans (by unfold z₀; norm_num)
  have h33 : 1 + 32 / z ≤ 33 / z := by
    rw [show 33 / z = 1 / z + 32 / z by ring]
    have : 1 ≤ 1 / z := by rw [le_div_iff₀ hz]; linarith
    linarith
  have hlog33 : Real.log (1 + 32 / z) ≤ Real.log 33 + Real.log (1 / z) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    exact Real.log_le_log (by positivity) (by rw [show (33 : ℝ) * (1 / z) = 33 / z by ring]; exact h33)
  -- log(1/z) ≥ log(2^33) ≥ 33 log 2 > 1 + log 33
  have hbig : 33 * Real.log 2 ≤ Real.log (1 / z) := by
    rw [show (33 : ℝ) * Real.log 2 = ((33 : ℕ) : ℝ) * Real.log 2 by norm_num, ← Real.log_pow]
    apply Real.log_le_log (by positivity)
    rw [le_div_iff₀ hz]
    unfold z₀ at hz0
    have : (2 : ℝ) ^ 33 * z ≤ 2 ^ 33 * (2 ^ 33 : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_left hz0 (by positivity)
    rw [mul_inv_cancel₀ (by positivity)] at this
    linarith
  have hl33 : Real.log 33 < 6 * Real.log 2 := by
    rw [show (6 : ℝ) * Real.log 2 = ((6 : ℕ) : ℝ) * Real.log 2 by norm_num, ← Real.log_pow]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hl2 := Real.log_two_gt_d9
  nlinarith

/-- **Theorem 3(4), quantitative form.** For `δ ∈ (0, 2^{-10}]`, `k ≥ 1` with `4kδ² ≤ z₀`,
`(7 ln 2/1000) · Q^{(k)}/k ≤ 8 C · kδ² · ln(1/(kδ²)) · Q`, i.e.
`Q / (Q^{(k)}/k) = Ω(1/(kδ² ln(1/(kδ²))))`. -/
theorem ratio_bound (h : TunedShortBlockBounds) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ (2 ^ 10 : ℝ)⁻¹)
    {k : ℕ} (hk : 0 < k) (hz : 4 * (k : ℝ) * δ ^ 2 ≤ z₀) :
    7 * Real.log 2 / 1000 * coherentInfoRegN (tunedPauli δ hδ hδ') k ≤
      8 * ratioConst * ((k : ℝ) * δ ^ 2) * Real.log (1 / ((k : ℝ) * δ ^ 2)) *
        quantumCapacity (tunedPauli δ hδ hδ') := by
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  set N := tunedPauli δ hδ hδ'
  set z := 4 * (k : ℝ) * δ ^ 2 with hzdef
  have hzpos : 0 < z := by positivity
  have hb := (h δ hδ hδ' k hk hz).trans (converseBound_le z hzpos)
  have hL := one_add_log_le hzpos hz
  have hcap := (tuned_repetition_rate hδ hδ')
  have hQ : (7 / 250 : ℝ) * δ ^ 2 ≤ quantumCapacity N := hcap.1.trans hcap.2
  have hC : 0 < ratioConst := by unfold ratioConst; norm_num
  have hlogz : Real.log (1 / z) ≤ Real.log (1 / ((k : ℝ) * δ ^ 2)) := by
    apply Real.log_le_log (by positivity)
    rw [hzdef]
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith [sq_nonneg δ]
  have h32 : 0 ≤ 32 / z := by positivity
  have hlogpos : 0 ≤ Real.log (1 / z) := by
    have : 0 ≤ Real.log (1 + 32 / z) := Real.log_nonneg (by linarith)
    linarith
  -- ln2 · k · R ≤ C z² · 2 log(1/(kδ²))
  have h1 : Real.log 2 * (k : ℝ) * coherentInfoRegN N k ≤
      ratioConst * z ^ 2 * (2 * Real.log (1 / ((k : ℝ) * δ ^ 2))) := by
    refine hb.trans ?_
    apply mul_le_mul_of_nonneg_left (hL.trans (by linarith)) (by positivity)
  have hlog' : 0 ≤ Real.log (1 / ((k : ℝ) * δ ^ 2)) := hlogpos.trans hlogz
  -- multiply the capacity bound
  have h2 : 8 * ratioConst * ((k : ℝ) * δ ^ 2) * Real.log (1 / ((k : ℝ) * δ ^ 2)) *
      ((7 / 250 : ℝ) * δ ^ 2) ≤
      8 * ratioConst * ((k : ℝ) * δ ^ 2) * Real.log (1 / ((k : ℝ) * δ ^ 2)) *
        quantumCapacity N :=
    mul_le_mul_of_nonneg_left hQ (by positivity)
  refine le_trans ?_ h2
  have e : ratioConst * z ^ 2 * (2 * Real.log (1 / ((k : ℝ) * δ ^ 2))) =
      (1000 * k / 7) * (8 * ratioConst * ((k : ℝ) * δ ^ 2) * Real.log (1 / ((k : ℝ) * δ ^ 2)) *
        ((7 / 250 : ℝ) * δ ^ 2)) := by
    rw [hzdef]; ring
  rw [e] at h1
  have h3 : Real.log 2 * (k : ℝ) * coherentInfoRegN N k =
      (1000 * k / 7) * (7 * Real.log 2 / 1000 * coherentInfoRegN N k) := by
    field_simp
  rw [h3] at h1
  exact le_of_mul_le_mul_left h1 (by positivity)

/-- `x log(1/x) ≤ 2 √x` for `0 < x`. -/
theorem mul_log_inv_le_sqrt {x : ℝ} (hx : 0 < x) : x * Real.log (1 / x) ≤ 2 * Real.sqrt x := by
  have h := Real.log_le_rpow_div (x := 1 / x) (ε := 1 / 2) (by positivity) (by norm_num)
  have hs : (1 / x) ^ (1 / 2 : ℝ) = 1 / Real.sqrt x := by
    rw [Real.div_rpow (by norm_num) hx.le, Real.one_rpow, ← Real.sqrt_eq_rpow]
  rw [hs] at h
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
  calc x * Real.log (1 / x) ≤ x * (1 / Real.sqrt x / (1 / 2)) :=
        mul_le_mul_of_nonneg_left h hx.le
    _ = 2 * Real.sqrt x := by
        field_simp
        nlinarith

/-- **Theorem 3(4).** For every fixed `k ≥ 1`, `Q(𝒩_{δ,8}) / (Q^{(k)}/k) → ∞` as `δ ↓ 0`:
for every `M > 0` there is `δ₀ > 0` with `M · Q^{(k)}/k ≤ Q` for all `δ ∈ (0, δ₀]`. -/
theorem ratio_diverges (h : TunedShortBlockBounds) {k : ℕ} (hk : 0 < k) {M : ℝ} (hM : 0 < M) :
    ∃ δ₀ > 0, ∀ (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ (2 ^ 10 : ℝ)⁻¹), δ ≤ δ₀ →
      M * coherentInfoRegN (tunedPauli δ hδ hδ') k ≤ quantumCapacity (tunedPauli δ hδ hδ') := by
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hC : 0 < ratioConst := by unfold ratioConst; norm_num
  have hln : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set A := M * (1000 / (7 * Real.log 2)) * (8 * ratioConst) * 2 with hA
  have hApos : 0 < A := by rw [hA]; positivity
  have hz0 : 0 < z₀ := by unfold z₀; positivity
  have hsk : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.2 hkR
  refine ⟨min (Real.sqrt (z₀ / (4 * k))) (1 / (A * Real.sqrt k)),
    lt_min (Real.sqrt_pos.2 (by positivity)) (by positivity), ?_⟩
  intro δ hδ hδ' hle
  set N := tunedPauli δ hδ hδ'
  have hQ0 : 0 ≤ quantumCapacity N := Bridge.quantumCapacity_nonneg N
  have hle1 : δ ≤ Real.sqrt (z₀ / (4 * k)) := hle.trans (min_le_left _ _)
  have hle2 : δ ≤ 1 / (A * Real.sqrt k) := hle.trans (min_le_right _ _)
  have hz : 4 * (k : ℝ) * δ ^ 2 ≤ z₀ := by
    have h2 : δ ^ 2 ≤ z₀ / (4 * k) := by
      calc δ ^ 2 ≤ Real.sqrt (z₀ / (4 * k)) ^ 2 := pow_le_pow_left₀ hδ.le hle1 2
        _ = z₀ / (4 * k) := Real.sq_sqrt (by positivity)
    rw [le_div_iff₀ (by positivity)] at h2
    linarith
  have hrb := ratio_bound h hδ hδ' hk hz
  set x := (k : ℝ) * δ ^ 2 with hx
  have hxpos : 0 < x := by positivity
  have hsx : Real.sqrt x = Real.sqrt k * δ := by
    rw [hx, Real.sqrt_mul hkR.le, Real.sqrt_sq hδ.le]
  have hlog := mul_log_inv_le_sqrt hxpos
  -- R ≤ (1000/(7 ln2)) 8C x log(1/x) Q
  have hR : coherentInfoRegN N k ≤
      1000 / (7 * Real.log 2) * (8 * ratioConst * x * Real.log (1 / x) * quantumCapacity N) := by
    have h7 : 0 < 7 * Real.log 2 / 1000 := by positivity
    have := hrb
    calc coherentInfoRegN N k = (7 * Real.log 2 / 1000 * coherentInfoRegN N k) *
          (1000 / (7 * Real.log 2)) := by field_simp
      _ ≤ (8 * ratioConst * x * Real.log (1 / x) * quantumCapacity N) *
          (1000 / (7 * Real.log 2)) := mul_le_mul_of_nonneg_right this (by positivity)
      _ = _ := by ring
  have hxl : 8 * ratioConst * x * Real.log (1 / x) * quantumCapacity N ≤
      8 * ratioConst * (2 * Real.sqrt x) * quantumCapacity N := by
    have : 8 * ratioConst * x * Real.log (1 / x) = 8 * ratioConst * (x * Real.log (1 / x)) := by
      ring
    rw [this]
    apply mul_le_mul_of_nonneg_right _ hQ0
    exact mul_le_mul_of_nonneg_left hlog (by positivity)
  have hAx : A * Real.sqrt x ≤ 1 := by
    rw [hsx]
    have := mul_le_mul_of_nonneg_left hle2 (by positivity : (0:ℝ) ≤ A * Real.sqrt k)
    rw [mul_one_div_cancel (by positivity)] at this
    nlinarith
  calc M * coherentInfoRegN N k ≤ M * (1000 / (7 * Real.log 2) *
        (8 * ratioConst * (2 * Real.sqrt x) * quantumCapacity N)) := by
        apply mul_le_mul_of_nonneg_left _ hM.le
        exact hR.trans (mul_le_mul_of_nonneg_left hxl (by positivity))
    _ = (A * Real.sqrt x) * quantumCapacity N := by rw [hA]; ring
    _ ≤ 1 * quantumCapacity N := mul_le_mul_of_nonneg_right hAx hQ0
    _ = quantumCapacity N := one_mul _

end InfoTheory.PaperProofs.QubitUnboundedHorizon
