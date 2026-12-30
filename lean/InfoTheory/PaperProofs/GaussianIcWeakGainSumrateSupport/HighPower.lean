import InfoTheory.PaperProofs.GaussianIcWeakGainSumrateSupport.Offset
import InfoTheory.PaperProofs.GaussianIcWeakGainSumrateSupport.HKOffset
import InfoTheory.PaperProofs.GaussianIcWeakGainSumrateSupport.Corner

/-!
# Theorem 5(c) upper estimate, Theorem 6 matching, Theorem 3
-/

noncomputable section
namespace InfoTheory.PaperProofs.GaussianIcWeakGainSumrate

open Real Set Filter Topology
open InfoTheory.Known.Certificates.GaussianInterferenceChannel (cap cap_mono cap_nonneg cap_zero)

lemma log2_one_add_le {x : ℝ} (hx : 0 ≤ x) : log2 (1 + x) ≤ x / log 2 := by
  have := log_le_sub_one_of_pos (show 0 < 1 + x by positivity)
  simp only [log2]
  exact div_le_div_of_nonneg_right (by linarith) l2.le

lemma half_inv {g : ℝ} : log2 (1 / g) = -log2 g := by simp only [log2]; rw [one_div, log_inv]; ring

/-- **Theorem 5(c), order of the deficit.** -/
theorem hk_deficit_upper {a g : ℝ} (ha : a ^ 2 = g) (g0 : 0 < g) (g1 : g < 1) :
    ∃ K : ℝ, ∀ᶠ P in atTop, Ucorner g P - sumHK a a P P ≤ K / P := by
  obtain ⟨K, hK⟩ := corner_schedule (a := a) (b := a) (τ₁ := 1) (τ₂ := 1) (q := 1 / 2)
    (by rw [ha]; exact g0) (by rw [ha]; exact g1) (by rw [ha]; exact g0) (by rw [ha]; exact g1)
    one_pos one_pos (by norm_num) (by norm_num)
  have L : 0 < 1 + g := by positivity
  refine ⟨K + 1 / 2 * (1 / (1 + g) / log 2), ?_⟩
  filter_upwards [hK, eventually_gt_atTop 0] with P k hP
  simp only [mul_one, ha] at k
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, min_self] at k
  have c := cap_sub_Lp L hP
  have e := log2_one_add_le (show 0 ≤ 1 / (P * (1 + g)) by positivity)
  have e2 : 1 / (P * (1 + g)) / log 2 = 1 / (1 + g) / log 2 / P := by field_simp
  rw [e2] at e
  rw [Ucorner, c, add_div, mul_div_assoc]
  linarith

/-! ### Theorem 6: matching -/

/-- The common value of the two corner rows, `ℓ_g = ½ log₂(1/g)`, `ℓ_j = ½ log₂(1/j)`. -/
def cornerVal (g j L₁ L₂ : ℝ) : ℝ :=
  let lg := 1 / 2 * log2 (1 / g)
  let lj := 1 / 2 * log2 (1 / j)
  lj / (lg + lj) * (1 / 2 * log2 L₁) + lg / (lg + lj) * (1 / 2 * log2 L₂) + lg * lj / (lg + lj)

lemma half_log_pos {g : ℝ} (g0 : 0 < g) (g1 : g < 1) : 0 < 1 / 2 * log2 (1 / g) := by
  rw [half_inv, log2]
  have := log_neg g0 g1
  have : 0 < -(log g / log 2) := by rw [neg_pos]; exact div_neg_of_neg_of_pos this l2
  linarith

/-- The corner value is achievable up to `O(1/P)` for all weak gains and all power ratios. -/
theorem corner_achieved {a b τ₁ τ₂ : ℝ} (g0 : 0 < a ^ 2) (g1 : a ^ 2 < 1) (j0 : 0 < b ^ 2)
    (j1 : b ^ 2 < 1) (h₁ : 0 < τ₁) (h₂ : 0 < τ₂) :
    ∃ K : ℝ, ∀ᶠ P in atTop, Lp P +
      cornerVal (a ^ 2) (b ^ 2) (τ₁ + a ^ 2 * τ₂) (τ₂ + b ^ 2 * τ₁) - K / P ≤
      sumHK a b (P * τ₁) (P * τ₂) := by
  have pg := half_log_pos g0 g1
  have pj := half_log_pos j0 j1
  have L1 : 0 < τ₁ + a ^ 2 * τ₂ := by positivity
  have L2 : 0 < τ₂ + b ^ 2 * τ₁ := by positivity
  have gj : a ^ 2 * b ^ 2 < 1 := by nlinarith
  -- `L₂ g < L₁` and `L₁ j < L₂`
  have o1 : a ^ 2 * (τ₂ + b ^ 2 * τ₁) < τ₁ + a ^ 2 * τ₂ := by nlinarith
  have o2 : b ^ 2 * (τ₁ + a ^ 2 * τ₂) < τ₂ + b ^ 2 * τ₁ := by nlinarith
  have lt2 {x y : ℝ} (hx : 0 < x) (h : x < y) : log2 x < log2 y := by
    simp only [log2]; exact div_lt_div_of_pos_right (log_lt_log hx h) l2
  have w1 := lt2 (by positivity) o1
  have w2 := lt2 (by positivity) o2
  rw [log2_mul' g0 L2] at w1
  rw [log2_mul' j0 L1] at w2
  set lg := 1 / 2 * log2 (1 / a ^ 2) with hlg
  set lj := 1 / 2 * log2 (1 / b ^ 2) with hlj
  have eg : lg = -(1 / 2 * log2 (a ^ 2)) := by rw [hlg, half_inv]; ring
  have ej : lj = -(1 / 2 * log2 (b ^ 2)) := by rw [hlj, half_inv]; ring
  set x := 1 / 2 * log2 (τ₁ + a ^ 2 * τ₂) with hx
  set y := 1 / 2 * log2 (τ₂ + b ^ 2 * τ₁) with hy
  have S : 0 < lg + lj := by positivity
  set q := (x - y + lg) / (lg + lj) with hq
  have q0 : 0 < q := div_pos (by linarith) S
  have q1 : q < 1 := by rw [hq, div_lt_one S]; linarith
  obtain ⟨K, hK⟩ := corner_schedule g0 g1 j0 j1 h₁ h₂ q0 q1
  refine ⟨K, hK.mono fun P h => ?_⟩
  have v1 : x + (1 - q) * lg = lj / (lg + lj) * x + lg / (lg + lj) * y + lg * lj / (lg + lj) := by
    rw [hq]; field_simp; ring
  have v2 : y + q * lj = lj / (lg + lj) * x + lg / (lg + lj) * y + lg * lj / (lg + lj) := by
    rw [hq]; field_simp; ring
  rw [← hlg, ← hlj, ← hx, ← hy, v1, v2, min_self] at h
  exact h

/-- A finite-power outer bound with the corner constants closes the gap to `O(1/P)`. -/
lemma match_of_outer (hHK : HanKobayashiAchievability) {a b τ₁ τ₂ α β γ : ℝ} (g0 : 0 < a ^ 2)
    (g1 : a ^ 2 < 1) (j0 : 0 < b ^ 2) (j1 : b ^ 2 < 1) (h₁ : 0 < τ₁) (h₂ : 0 < τ₂) (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hs : α + β = 1 / 2)
    (hv : α * log2 (τ₁ + a ^ 2 * τ₂) + β * log2 (τ₂ + b ^ 2 * τ₁) + γ =
      cornerVal (a ^ 2) (b ^ 2) (τ₁ + a ^ 2 * τ₂) (τ₂ + b ^ 2 * τ₁))
    (hub : ∀ P₁ P₂ : ℝ, 0 < P₁ → 0 < P₂ → sumCap a b P₁ P₂ ≤
      α * log2 (1 + P₁ + a ^ 2 * P₂) + β * log2 (1 + P₂ + b ^ 2 * P₁) + γ) :
    (∃ K : ℝ, ∀ᶠ P in atTop, 0 ≤ sumCap a b (P * τ₁) (P * τ₂) - sumHK a b (P * τ₁) (P * τ₂) ∧
      sumCap a b (P * τ₁) (P * τ₂) - sumHK a b (P * τ₁) (P * τ₂) ≤ K / P) ∧
    Tendsto (fun P => sumCap a b (P * τ₁) (P * τ₂) - 1 / 2 * log2 P) atTop
      (𝓝 (cornerVal (a ^ 2) (b ^ 2) (τ₁ + a ^ 2 * τ₂) (τ₂ + b ^ 2 * τ₁))) ∧
    Tendsto (fun P => sumHK a b (P * τ₁) (P * τ₂) - 1 / 2 * log2 P) atTop
      (𝓝 (cornerVal (a ^ 2) (b ^ 2) (τ₁ + a ^ 2 * τ₂) (τ₂ + b ^ 2 * τ₁))) := by
  obtain ⟨K, hK⟩ := corner_achieved g0 g1 j0 j1 h₁ h₂
  have L1 : 0 < τ₁ + a ^ 2 * τ₂ := by positivity
  have L2 : 0 < τ₂ + b ^ 2 * τ₁ := by positivity
  set L₁ := τ₁ + a ^ 2 * τ₂ with hL₁
  set L₂ := τ₂ + b ^ 2 * τ₁ with hL₂
  set G := cornerVal (a ^ 2) (b ^ 2) L₁ L₂
  set K' := α * (1 / L₁ / log 2) + β * (1 / L₂ / log 2) with hK'
  have up : ∀ᶠ P in atTop, sumCap a b (P * τ₁) (P * τ₂) ≤ Lp P + G + K' / P := by
    filter_upwards [eventually_gt_atTop 0] with P hP
    refine (hub _ _ (by positivity) (by positivity)).trans ?_
    have ex {L : ℝ} (hL : 0 < L) : log2 (1 + L * P) ≤ log2 P + log2 L + 1 / L / log 2 / P := by
      have := log2_one_add_le (show 0 ≤ 1 / (P * L) by positivity)
      rw [show 1 + L * P = P * L * (1 + 1 / (P * L)) by field_simp; ring,
        log2_mul' (by positivity) (by positivity), log2_mul' hP hL]
      have e : 1 / (P * L) / log 2 = 1 / L / log 2 / P := by field_simp
      linarith
    rw [show 1 + P * τ₁ + a ^ 2 * (P * τ₂) = 1 + L₁ * P by rw [hL₁]; ring,
      show 1 + P * τ₂ + b ^ 2 * (P * τ₁) = 1 + L₂ * P by rw [hL₂]; ring]
    have e1 := mul_le_mul_of_nonneg_left (ex L1) hα
    have e2 := mul_le_mul_of_nonneg_left (ex L2) hβ
    have e3 : K' / P = α * (1 / L₁ / log 2 / P) + β * (1 / L₂ / log 2 / P) := by rw [hK']; ring
    have e4 : α * log2 P + β * log2 P = 1 / 2 * log2 P := by rw [← add_mul, hs]
    unfold Lp
    linarith
  have le : ∀ᶠ P in atTop, sumHK a b (P * τ₁) (P * τ₂) ≤ sumCap a b (P * τ₁) (P * τ₂) := by
    filter_upwards [eventually_gt_atTop 0] with P hP
    exact sumHK_le_sumCap hHK a b (by positivity) (by positivity)
  have t1 : Tendsto (fun P : ℝ => G - K / P) atTop (𝓝 G) := by
    simpa using (tendsto_const_nhds (x := G)).sub (inv_lim K)
  have t2 : Tendsto (fun P : ℝ => G + K' / P) atTop (𝓝 G) := by
    simpa using (tendsto_const_nhds (x := G)).add (inv_lim K')
  refine ⟨⟨K + K', ?_⟩, ?_, ?_⟩
  · filter_upwards [hK, up, le] with P k1 k2 k3
    refine ⟨by linarith, ?_⟩
    rw [add_div]; linarith
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' t1 t2 ?_ ?_
    · filter_upwards [hK, le] with P k1 k3
      unfold Lp at k1; linarith
    · filter_upwards [up] with P k1
      unfold Lp at k1; linarith
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' t1 t2 ?_ ?_
    · filter_upwards [hK] with P k1
      unfold Lp at k1; linarith
    · filter_upwards [up, le] with P k1 k3
      unfold Lp at k1; linarith

/-- **Theorem 6, matching.**  At the four gain pairs the operational and Gaussian
Han--Kobayashi offsets agree for all power ratios, with an `O(1/P)` gap. -/
theorem exact_points (hHK : HanKobayashiAchievability) {a b τ₁ τ₂ : ℝ}
    (ha : a ^ 2 = 1 / 2 ∨ a ^ 2 = 1 / 4) (hb : b ^ 2 = 1 / 2 ∨ b ^ 2 = 1 / 4) (h₁ : 0 < τ₁)
    (h₂ : 0 < τ₂) :
    (∃ K : ℝ, ∀ᶠ P in atTop, 0 ≤ sumCap a b (P * τ₁) (P * τ₂) - sumHK a b (P * τ₁) (P * τ₂) ∧
      sumCap a b (P * τ₁) (P * τ₂) - sumHK a b (P * τ₁) (P * τ₂) ≤ K / P) ∧
    Tendsto (fun P => sumCap a b (P * τ₁) (P * τ₂) - 1 / 2 * log2 P) atTop
      (𝓝 (cornerVal (a ^ 2) (b ^ 2) (τ₁ + a ^ 2 * τ₂) (τ₂ + b ^ 2 * τ₁))) ∧
    Tendsto (fun P => sumHK a b (P * τ₁) (P * τ₂) - 1 / 2 * log2 P) atTop
      (𝓝 (cornerVal (a ^ 2) (b ^ 2) (τ₁ + a ^ 2 * τ₂) (τ₂ + b ^ 2 * τ₁))) := by
  have l := l2.ne'
  have v2 : log2 (1 / (1 / 2)) = 1 := by norm_num [log2, l]
  have v4 : log2 (1 / (1 / 4)) = 2 := by
    rw [show (1 : ℝ) / (1 / 4) = 2 ^ 2 by norm_num, log2, log_pow]; field_simp; norm_num
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · refine match_of_outer hHK (α := 1 / 4) (β := 1 / 4) (γ := 1 / 4) (by rw [ha]; norm_num)
      (by rw [ha]; norm_num) (by rw [hb]; norm_num) (by rw [hb]; norm_num) h₁ h₂ (by norm_num)
      (by norm_num) (by norm_num) ?_ fun P₁ P₂ q₁ q₂ =>
        (exact_half_half q₁ q₂ ha hb).trans_eq (by ring)
    simp only [cornerVal]; rw [ha, hb, v2]; ring
  · refine match_of_outer hHK (α := 1 / 3) (β := 1 / 6) (γ := 1 / 3) (by rw [ha]; norm_num)
      (by rw [ha]; norm_num) (by rw [hb]; norm_num) (by rw [hb]; norm_num) h₁ h₂ (by norm_num)
      (by norm_num) (by norm_num) ?_ fun P₁ P₂ q₁ q₂ => exact_half_quarter q₁ q₂ ha hb
    simp only [cornerVal]; rw [ha, hb, v2, v4]; ring
  · refine match_of_outer hHK (α := 1 / 6) (β := 1 / 3) (γ := 1 / 3) (by rw [ha]; norm_num)
      (by rw [ha]; norm_num) (by rw [hb]; norm_num) (by rw [hb]; norm_num) h₁ h₂ (by norm_num)
      (by norm_num) (by norm_num) ?_ fun P₁ P₂ q₁ q₂ => exact_quarter_half q₁ q₂ ha hb
    simp only [cornerVal]; rw [ha, hb, v2, v4]; ring
  · refine match_of_outer hHK (α := 1 / 4) (β := 1 / 4) (γ := 1 / 2) (by rw [ha]; norm_num)
      (by rw [ha]; norm_num) (by rw [hb]; norm_num) (by rw [hb]; norm_num) h₁ h₂ (by norm_num)
      (by norm_num) (by norm_num) ?_ fun P₁ P₂ q₁ q₂ =>
        (exact_quarter_quarter q₁ q₂ ha hb).trans_eq (by ring)
    simp only [cornerVal]; rw [ha, hb, v4]; ring

/-! ### Theorem 3 -/

/-- `S(P)` for the symmetric channel with gain `g`. -/
def symCap (g P : ℝ) : ℝ := sumCap √g √g P P
/-- `S_G(P)` for the symmetric channel with gain `g`. -/
def symHK (g P : ℝ) : ℝ := sumHK √g √g P P
/-- `H(g)`. -/
def Hoff (g : ℝ) : ℝ := offVal √g √g 1 1 - 1 / 2 * log2 (1 + g)

lemma cap_total_lim {L : ℝ} (hL : 0 < L) :
    Tendsto (fun P => cap (L * P) - Lp P) atTop (𝓝 (1 / 2 * log2 L)) := by
  simpa only [div_one, add_zero] using cap_grow (N := 1) 0 hL one_pos

theorem Hoff_lim (hHK : HanKobayashiAchievability) {g : ℝ} (g0 : 0 < g) :
    Tendsto (fun P => symCap g P - cap ((1 + g) * P)) atTop (𝓝 (Hoff g)) := by
  have s : √g ≠ 0 := (sqrt_pos.mpr g0).ne'
  have k := (thm_offset hHK s s one_pos one_pos).2.1
  refine (k.sub (cap_total_lim (show 0 < 1 + g by positivity))).congr fun P => ?_
  simp only [symCap, mul_one, Lp]; ring

lemma slope_alg {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    s ^ 2 * (1 - s ^ 2) ^ 2 / (4 * s ^ 2 * (s - s ^ 2) * (1 - s)) = (1 + s) ^ 2 / (4 * s) := by
  have h : 1 - s ≠ 0 := (sub_pos.2 h1).ne'
  rw [show s - s ^ 2 = s * (1 - s) by ring, show 1 - s ^ 2 = (1 - s) * (1 + s) by ring]
  field_simp

theorem Hoff_bounds (hC : CostaConcavity) (hHK : HanKobayashiAchievability) {g : ℝ} (g0 : 0 < g)
    (g1 : g < 1) : 0 ≤ Hoff g - 1 / 4 * log2 (1 / g) ∧
      Hoff g - 1 / 4 * log2 (1 / g) ≤ cap ((1 - √g) ^ 2 / (4 * √g)) := by
  have s2 : √g ^ 2 = g := sq_sqrt g0.le
  have sp : 0 < √g := sqrt_pos.mpr g0
  have s1 : √g < 1 := by rw [sqrt_lt' one_pos]; simpa using g1
  have gs : g < √g := by nlinarith
  constructor
  · obtain ⟨K, hK⟩ := hk_deficit_upper s2 g0 g1
    have t : Tendsto (fun P : ℝ => 1 / 4 * log2 (1 / g) - K / P) atTop
        (𝓝 (1 / 4 * log2 (1 / g))) := by
      simpa using (tendsto_const_nhds (x := 1 / 4 * log2 (1 / g))).sub (inv_lim K)
    have := le_of_tendsto_of_tendsto t (Hoff_lim hHK g0) (by
      filter_upwards [hK, eventually_gt_atTop 0] with P k hP
      have := sumHK_le_sumCap hHK √g √g hP hP
      unfold Ucorner at k; unfold symCap; linarith)
    linarith
  · have t : Tendsto (fun P : ℝ => cap ((1 + g) * P) - cap (√g * (1 + g) * P) +
        1 / 2 * log2 ((1 + √g) ^ 2 / (4 * √g))) atTop
        (𝓝 (1 / 2 * log2 (1 + g) - 1 / 2 * log2 (√g * (1 + g)) +
          1 / 2 * log2 ((1 + √g) ^ 2 / (4 * √g)))) :=
      (((cap_total_lim (show 0 < 1 + g by positivity)).sub
        (cap_total_lim (show 0 < √g * (1 + g) by positivity))).add_const _).congr fun P => by ring
    have le := le_of_tendsto_of_tendsto (Hoff_lim hHK g0) t (by
      filter_upwards [eventually_gt_atTop 0] with P hP
      have k := thm_sym_finite hC s2 s2 g0 g1 hP hP (t := √g) ⟨gs, s1⟩
      have e := slope_alg sp s1
      rw [s2] at e k
      rw [e, show P + g * P = (1 + g) * P by ring] at k
      rw [show √g * ((1 + g) * P) = √g * (1 + g) * P by ring] at k
      unfold symCap; linarith)
    have e1 : cap ((1 - √g) ^ 2 / (4 * √g)) = 1 / 2 * log2 ((1 + √g) ^ 2 / (4 * √g)) := by
      unfold cap; congr 2; field_simp; ring
    have e2 : 1 / 2 * log2 √g = -(1 / 4 * log2 (1 / g)) := by
      rw [half_inv]; simp only [log2]; rw [log_sqrt g0.le]; ring
    rw [log2_mul' sp (by positivity)] at le
    rw [e1]; linarith

/-- **Theorem 3(a).** -/
theorem slope_limit (hC : CostaConcavity) (hHK : HanKobayashiAchievability) :
    Tendsto (fun g => Hoff g / ((1 - g) / (2 * log 2))) (𝓝[<] 1) (𝓝 (1 / 2)) := by
  have l := l2
  have d : HasDerivAt log 1 1 := by simpa using hasDerivAt_log (one_ne_zero (α := ℝ))
  have d' : Tendsto (fun g : ℝ => (g - 1)⁻¹ * log g) (𝓝[<] 1) (𝓝 1) := by
    have := (hasDerivAt_iff_tendsto_slope.mp d).mono_left
      (nhdsWithin_mono (1 : ℝ) (s := Iio 1) (t := {1}ᶜ) fun x hx => ne_of_lt hx)
    refine this.congr fun g => ?_
    rw [slope_def_field, log_one, sub_zero, div_eq_inv_mul]
  have low : Tendsto (fun g : ℝ => 1 / 2 * ((g - 1)⁻¹ * log g)) (𝓝[<] 1) (𝓝 (1 / 2)) := by
    have h := d'.const_mul (1 / 2)
    rw [show (1 / 2 : ℝ) * 1 = 1 / 2 by norm_num] at h
    exact h
  have er : Tendsto (fun g : ℝ => 1 / 2 * ((g - 1)⁻¹ * log g) +
      (1 - √g) / (4 * √g * (1 + √g))) (𝓝[<] 1) (𝓝 (1 / 2)) := by
    have c : ContinuousAt (fun g : ℝ => (1 - √g) / (4 * √g * (1 + √g))) 1 := by
      have n1 : ContinuousAt (fun g : ℝ => 1 - √g) 1 := by fun_prop
      have n2 : ContinuousAt (fun g : ℝ => 4 * √g * (1 + √g)) 1 := by fun_prop
      exact n1.div n2 (by norm_num)
    have := c.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1))
    simp only [sqrt_one, sub_self, zero_div] at this
    simpa using low.add this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low er ?_ ?_
  · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with g hg
    obtain ⟨g0, g1⟩ := hg
    have k := (Hoff_bounds hC hHK g0 g1).1
    have p : 0 < (1 - g) / (2 * log 2) := div_pos (by linarith) (by positivity)
    rw [le_div_iff₀ p]
    have n : g - 1 ≠ 0 := by linarith
    have : 1 / 2 * ((g - 1)⁻¹ * log g) * ((1 - g) / (2 * log 2)) = 1 / 4 * log2 (1 / g) := by
      rw [half_inv, log2, show 1 - g = -(g - 1) by ring]; field_simp; norm_num; ring
    linarith
  · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with g hg
    obtain ⟨g0, g1⟩ := hg
    have k := (Hoff_bounds hC hHK g0 g1).2
    have p : 0 < (1 - g) / (2 * log 2) := div_pos (by linarith) (by positivity)
    have sp : 0 < √g := sqrt_pos.mpr g0
    have s2 : √g ^ 2 = g := sq_sqrt g0.le
    rw [div_le_iff₀ p]
    have n : g - 1 ≠ 0 := by linarith
    have e : 1 / 2 * ((g - 1)⁻¹ * log g) * ((1 - g) / (2 * log 2)) = 1 / 4 * log2 (1 / g) := by
      rw [half_inv, log2, show 1 - g = -(g - 1) by ring]; field_simp; norm_num; ring
    have e2 : (1 - √g) / (4 * √g * (1 + √g)) * ((1 - g) / (2 * log 2)) =
        (1 - √g) ^ 2 / (4 * √g) / (2 * log 2) := by
      rw [show 1 - g = (1 - √g) * (1 + √g) by linear_combination s2]; field_simp
    have c := cap_le_lin (show 0 ≤ (1 - √g) ^ 2 / (4 * √g) by positivity)
    rw [add_mul, e, e2]; linarith

/-- Lower expression of Theorem 3(b). -/
def tdmLow (g : ℝ) : ℝ := 1 / 2 * log2 ((1 + g) / (2 * √g))
/-- Upper expression of Theorem 3(b). -/
def tdmUp (g : ℝ) : ℝ := 1 / 2 * log2 ((1 + g) * (1 + √g) ^ 2 / (8 * g))

/-- **Theorem 3(b), limit and bounds.** -/
theorem tdm_advantage (hC : CostaConcavity) (hHK : HanKobayashiAchievability) {g : ℝ} (g0 : 0 < g)
    (g1 : g < 1) : ∃ A : ℝ, Tendsto (fun P => symCap g P - cap (2 * P)) atTop (𝓝 A) ∧
      tdmLow g ≤ A ∧ A ≤ tdmUp g := by
  have sp : 0 < √g := sqrt_pos.mpr g0
  have s2 : √g ^ 2 = g := sq_sqrt g0.le
  have L : 0 < 1 + g := by positivity
  refine ⟨Hoff g + 1 / 2 * log2 (1 + g) - 1 / 2 * log2 2, ?_, ?_, ?_⟩
  · refine (((Hoff_lim hHK g0).add (cap_total_lim L)).sub (cap_total_lim two_pos)).congr
      fun P => by ring
  all_goals
    obtain ⟨k1, k2⟩ := Hoff_bounds hC hHK g0 g1
    have e2 : 1 / 2 * log2 √g = -(1 / 4 * log2 (1 / g)) := by
      rw [half_inv]; simp only [log2]; rw [log_sqrt g0.le]; ring
  · unfold tdmLow
    rw [log2_div' L (by positivity), log2_mul' two_pos sp]; linarith
  · have e1 : cap ((1 - √g) ^ 2 / (4 * √g)) = 1 / 2 * log2 ((1 + √g) ^ 2 / (4 * √g)) := by
      unfold cap; congr 2; field_simp; ring
    have e3 : (1 + g) * (1 + √g) ^ 2 / (8 * g) =
        (1 + g) * ((1 + √g) ^ 2 / (4 * √g)) / (2 * √g) := by
      rw [← s2, sqrt_sq sp.le]; field_simp; norm_num
    unfold tdmUp
    rw [e3, log2_div' (by positivity) (by positivity), log2_mul' L (by positivity),
      log2_mul' two_pos sp]
    linarith

/-- **Theorem 3(b), quadratic order.**  Explicit cubic error bounds on `[1/4, 1)`. -/
theorem tdm_expansion {g : ℝ} (g4 : 1 / 4 ≤ g) (g1 : g < 1) :
    |tdmLow g - (1 - g) ^ 2 / (16 * log 2)| ≤ 3 / (2 * log 2) * (1 - g) ^ 3 ∧
    |tdmUp g - 3 * (1 - g) ^ 2 / (32 * log 2)| ≤ 5 / (2 * log 2) * (1 - g) ^ 3 := by
  have g0 : 0 < g := by linarith
  have l := l2
  have s2 : √g ^ 2 = g := sq_sqrt g0.le
  have s5 : 1 / 2 ≤ √g := by rw [le_sqrt (by norm_num) g0.le]; linarith
  have s1 : √g < 1 := by rw [sqrt_lt' one_pos]; simpa using g1
  set s := √g with hs
  have ge : g = s ^ 2 := s2.symm
  have sp : 0 < s := by linarith
  set x := (1 - s) ^ 2 / (2 * s) with hx
  have d0 : 0 < 1 - s := by linarith
  have x0 : 0 ≤ x := by positivity
  have dd : 1 - s ≤ 1 - g := by nlinarith
  have cube : (1 - s) ^ 3 ≤ (1 - g) ^ 3 := pow_le_pow_left₀ d0.le dd 3
  have c0 : 0 < (1 - s) ^ 3 := by positivity
  -- main term
  have m : x - (1 - g) ^ 2 / 8 = (1 - s) ^ 3 * ((s ^ 2 + 3 * s + 4) / (8 * s)) := by
    rw [hx, ge]; field_simp; ring
  have m1 : 0 ≤ (s ^ 2 + 3 * s + 4) / (8 * s) := by positivity
  have m2 : (s ^ 2 + 3 * s + 4) / (8 * s) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have M1 : 0 ≤ x - (1 - g) ^ 2 / 8 := by rw [m]; positivity
  have M2 : x - (1 - g) ^ 2 / 8 ≤ 2 * (1 - g) ^ 3 := by
    rw [m]; nlinarith [mul_le_mul_of_nonneg_left m2 c0.le]
  have xs : x ≤ (1 - s) ^ 2 := by
    rw [hx, div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg (1 - s)]
  have xq : x ^ 2 ≤ (1 - g) ^ 3 := by
    have h1 : x ^ 2 ≤ ((1 - s) ^ 2) ^ 2 := pow_le_pow_left₀ x0 xs 2
    have h2 : ((1 - s) ^ 2) ^ 2 = (1 - s) ^ 3 * (1 - s) := by ring
    nlinarith
  have lb (y : ℝ) (hy : 0 ≤ y) : y - y ^ 2 ≤ log (1 + y) ∧ log (1 + y) ≤ y := by
    have p : 0 < 1 + y := by positivity
    have a1 := one_sub_inv_le_log_of_pos p
    have a2 := log_le_sub_one_of_pos p
    refine ⟨le_trans ?_ a1, by linarith⟩
    have : 1 - (1 + y)⁻¹ - (y - y ^ 2) = y ^ 3 / (1 + y) := by field_simp; ring
    have : 0 ≤ y ^ 3 / (1 + y) := by positivity
    linarith
  obtain ⟨a1, a2⟩ := lb x x0
  obtain ⟨b1, b2⟩ := lb (x / 2) (by positivity)
  have e1 : (1 + g) / (2 * s) = 1 + x := by rw [hx, ge]; field_simp; ring
  have e2 : (1 + g) * (1 + s) ^ 2 / (8 * g) = (1 + x) * (1 + x / 2) := by
    rw [hx, ge]; field_simp; ring
  constructor
  · have : tdmLow g - (1 - g) ^ 2 / (16 * log 2) = (log (1 + x) - (1 - g) ^ 2 / 8) / (2 * log 2) := by
      unfold tdmLow; rw [← hs, e1, log2]; field_simp; ring
    rw [this, abs_div, abs_of_pos (show 0 < 2 * log 2 by positivity), div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, ?_⟩) (by positivity)
    have : 0 < (1 - g) ^ 3 := by have := sub_pos.2 g1; positivity
    linarith
  · have : tdmUp g - 3 * (1 - g) ^ 2 / (32 * log 2) = (log (1 + x) + log (1 + x / 2) -
        3 * (1 - g) ^ 2 / 16) / (2 * log 2) := by
      unfold tdmUp; rw [← hs, e2, log2, log_mul (by positivity) (by positivity)]; field_simp; ring
    rw [this, abs_div, abs_of_pos (show 0 < 2 * log 2 by positivity), div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right (abs_le.mpr ⟨?_, ?_⟩) (by positivity) <;>
    · have : 0 < (1 - g) ^ 3 := by have := sub_pos.2 g1; positivity
      nlinarith

end InfoTheory.PaperProofs.GaussianIcWeakGainSumrate
end
