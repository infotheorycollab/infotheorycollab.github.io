import InfoTheory.PaperProofs.GaussianIcWeakGainSumrateSupport.Uniform
import InfoTheory.PaperProofs.GaussianIcWeakGainSumrateSupport.HKRegion

/-!
# Gaussian Han--Kobayashi inputs, `S_G ≤ S`, and Theorem 1
-/

noncomputable section
set_option linter.unusedSectionVars false
namespace InfoTheory.PaperProofs.GaussianIcWeakGainSumrate

open MeasureTheory ProbabilityTheory Real InfoTheory.Bridge Set
open InfoTheory.Problems.GaussianInterferenceChannel
open InfoTheory.Known.Certificates.GaussianInterferenceChannel (cap cap_mono cap_nonneg cap_zero
  zero_achievable region_R₁_le region_R₂_le)
open scoped BigOperators

/-- Independent Gaussian phase with the given common and private powers. -/
def gaussPhase (k : ℕ) (c₁ u c₂ v : ℝ) : Phase k :=
  ⟨awgnNoise k c₁, awgnNoise k u, awgnNoise k c₂, awgnNoise k v⟩

lemma scl_noise {k : ℕ} (c : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    scl c (awgnNoise k t) = awgnNoise k (c ^ 2 * t) := noise_scale c ht

lemma gaussPhase_good (k : ℕ) {c₁ u c₂ v : ℝ} : (gaussPhase k c₁ u c₂ v).Good :=
  ⟨by unfold gaussPhase; infer_instance, by unfold gaussPhase; infer_instance,
    by unfold gaussPhase; infer_instance, by unfold gaussPhase; infer_instance,
    noise_sqn _, noise_sqn _, noise_sqn _, noise_sqn _⟩

lemma h0_sub {k : ℕ} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    h0 k (s + 1) - h0 k (t + 1) = k * (log 2 * cap ((s - t) / (1 + t))) := by
  have p : 0 < 1 + t := by positivity
  have e : 1 + (s - t) / (1 + t) = (s + 1) / (t + 1) := by field_simp; ring
  rw [h0_scale (by positivity) (by positivity), cap, log2, e]
  have := l2.ne'
  field_simp

section Values
variable {k : ℕ} {a b c₁ u c₂ v : ℝ} (h1 : 0 ≤ c₁) (h2 : 0 ≤ u) (h3 : 0 ≤ c₂) (h4 : 0 ≤ v)
include h1 h2 h3 h4

lemma gauss_A₁ : (gaussPhase k c₁ u c₂ v).A₁ a = k * (log 2 * cap ((c₁ + u) / (1 + a ^ 2 * v))) := by
  have := mul_nonneg (sq_nonneg a) h4
  simp only [Phase.A₁, gaussPhase]
  rw [scl_noise a h4, noise_conv h2 this, noise_conv h1 (by positivity),
    H_noise (by positivity) one_pos, H_noise this one_pos, h0_sub (by positivity) this]
  congr 4; ring

lemma gauss_G₁ : (gaussPhase k c₁ u c₂ v).G₁ a =
    k * (log 2 * cap ((c₁ + u + a ^ 2 * c₂) / (1 + a ^ 2 * v))) := by
  have := mul_nonneg (sq_nonneg a) h4
  have q := mul_nonneg (sq_nonneg a) (add_nonneg h3 h4)
  simp only [Phase.G₁, gaussPhase]
  rw [scl_noise a h4, noise_conv h1 h2, noise_conv h3 h4, scl_noise a (by positivity),
    noise_conv (by positivity) q, H_noise (by positivity) one_pos, H_noise this one_pos,
    h0_sub (by positivity) this]
  congr 4; ring

lemma gauss_D₁ : (gaussPhase k c₁ u c₂ v).D₁ a = k * (log 2 * cap (u / (1 + a ^ 2 * v))) := by
  have := mul_nonneg (sq_nonneg a) h4
  simp only [Phase.D₁, gaussPhase]
  rw [scl_noise a h4, noise_conv h2 this, H_noise (by positivity) one_pos, H_noise this one_pos,
    h0_sub (by positivity) this]
  congr 4; ring

lemma gauss_E₁ : (gaussPhase k c₁ u c₂ v).E₁ a =
    k * (log 2 * cap ((u + a ^ 2 * c₂) / (1 + a ^ 2 * v))) := by
  have := mul_nonneg (sq_nonneg a) h4
  have q := mul_nonneg (sq_nonneg a) (add_nonneg h3 h4)
  simp only [Phase.E₁, gaussPhase]
  rw [scl_noise a h4, noise_conv h3 h4, scl_noise a (by positivity), noise_conv h2 q,
    H_noise (by positivity) one_pos, H_noise this one_pos, h0_sub (by positivity) this]
  congr 4; ring

lemma gauss_A₂ : (gaussPhase k c₁ u c₂ v).A₂ b = k * (log 2 * cap ((c₂ + v) / (1 + b ^ 2 * u))) :=
  gauss_A₁ (c₁ := c₂) (u := v) (c₂ := c₁) (v := u) h3 h4 h1 h2

lemma gauss_G₂ : (gaussPhase k c₁ u c₂ v).G₂ b =
    k * (log 2 * cap ((c₂ + v + b ^ 2 * c₁) / (1 + b ^ 2 * u))) :=
  gauss_G₁ (c₁ := c₂) (u := v) (c₂ := c₁) (v := u) h3 h4 h1 h2

lemma gauss_D₂ : (gaussPhase k c₁ u c₂ v).D₂ b = k * (log 2 * cap (v / (1 + b ^ 2 * u))) :=
  gauss_D₁ (c₁ := c₂) (u := v) (c₂ := c₁) (v := u) h3 h4 h1 h2

lemma gauss_E₂ : (gaussPhase k c₁ u c₂ v).E₂ b =
    k * (log 2 * cap ((v + b ^ 2 * c₁) / (1 + b ^ 2 * u))) :=
  gauss_E₁ (c₁ := c₂) (u := v) (c₂ := c₁) (v := u) h3 h4 h1 h2

end Values

private lemma push {m : ℕ} {w f G : Fin m → ℝ} {R : ℝ} (h : R ≤ ∑ i, w i * f i)
    (e : ∀ i, G i = log 2 * f i) : ((1 : ℕ) : ℝ) * R * log 2 ≤ ∑ i, w i * G i := by
  have : ∑ i, w i * G i = (∑ i, w i * f i) * log 2 := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by rw [e]; ring
  rw [this, Nat.cast_one, one_mul]
  exact mul_le_mul_of_nonneg_right h l2.le

/-- Every point of the Gaussian Han--Kobayashi region lies in the capacity region. -/
theorem region_subset (hHK : HanKobayashiAchievability) {a b P₁ P₂ R₁ R₂ : ℝ} (hP₁ : 0 < P₁)
    (hP₂ : 0 < P₂) (h : InGaussianHKRegion a b P₁ P₂ R₁ R₂) : (R₁, R₂) ∈ capRegion a b P₁ P₂ := by
  obtain ⟨r1, r2, m, w, P₁c, P₁p, P₂c, P₂p, hw, hw1, hn, hp1, hp2, h⟩ := h
  dsimp only at h
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := h
  have ps {c u : ℝ} (hc : 0 ≤ c) (hu : 0 ≤ u) :
      ∫ x, sqn x ∂(awgnNoise 1 c ∗ awgnNoise 1 u) = c + u := by
    rw [noise_conv hc hu, noise_second (by positivity)]; simp
  refine hHK a b P₁ P₂ R₁ R₂ 1 m w (fun i => gaussPhase 1 (P₁c i) (P₁p i) (P₂c i) (P₂p i))
    one_pos hP₁ hP₂ r1 r2 hw hw1 (fun i => gaussPhase_good 1)
    (fun i => ⟨_, _, (hn i).1, (hn i).2.2.1, rfl, rfl⟩) ?_ ?_ (push k1 ?_) (push k2 ?_)
    (push k3 ?_) (push k4 ?_) (push k5 ?_) (push k6 ?_) (push k7 ?_)
  · refine le_trans (le_of_eq ?_) (hp1.trans (by simp))
    exact Finset.sum_congr rfl fun i _ => by
      obtain ⟨n1, n2, n3, n4⟩ := hn i
      rw [← ps n1 n2]; rfl
  · refine le_trans (le_of_eq ?_) (hp2.trans (by simp))
    exact Finset.sum_congr rfl fun i _ => by
      obtain ⟨n1, n2, n3, n4⟩ := hn i
      rw [← ps n3 n4]; rfl
  all_goals
    intro i
    obtain ⟨n1, n2, n3, n4⟩ := hn i
    simp only [gauss_A₁ n1 n2 n3 n4, gauss_A₂ n1 n2 n3 n4, gauss_G₁ n1 n2 n3 n4,
      gauss_G₂ n1 n2 n3 n4, gauss_D₁ n1 n2 n3 n4, gauss_D₂ n1 n2 n3 n4, gauss_E₁ n1 n2 n3 n4,
      gauss_E₂ n1 n2 n3 n4, Nat.cast_one, one_mul, cap]
    try ring

/-- The operational sum rates are bounded (no cited input). -/
lemma sum_bdd {a b P₁ P₂ : ℝ} (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) :
    BddAbove ((fun p : ℝ × ℝ => p.1 + p.2) '' capRegion a b P₁ P₂) := by
  refine ⟨cap (P₁ + a ^ 2 * P₂) + cap (P₂ + b ^ 2 * P₁), ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  refine capRegion_bound (fun n _ μ₁ μ₂ h => ?_) hp
  haveI := h.p1
  haveI := h.p2
  have k1 := H_le one_pos (conv_sqn h.s1 (scl_sqn a h.s2))
    (show 0 ≤ P₁ + a ^ 2 * P₂ by positivity) (out_trCov a h.s1 h.s2 h.e1 h.e2)
  have k2 := H_le one_pos (conv_sqn h.s2 (scl_sqn b h.s1))
    (show 0 ≤ P₂ + b ^ 2 * P₁ by positivity) (out_trCov b h.s2 h.s1 h.e2 h.e1)
  have k3 := H_ge_noise one_pos (scl_sqn a h.s2)
  have k4 := H_ge_noise one_pos (scl_sqn b h.s1)
  have e1 := h0_sub (k := n) (show 0 ≤ P₁ + a ^ 2 * P₂ by positivity) le_rfl
  have e2 := h0_sub (k := n) (show 0 ≤ P₂ + b ^ 2 * P₁ by positivity) le_rfl
  simp only [sub_zero, add_zero, div_one, zero_add] at e1 e2
  rw [add_comm 1] at k1 k2
  unfold I1
  linarith

lemma sumHK_le_sumCap (hHK : HanKobayashiAchievability) (a b : ℝ) {P₁ P₂ : ℝ} (hP₁ : 0 < P₁)
    (hP₂ : 0 < P₂) : sumHK a b P₁ P₂ ≤ sumCap a b P₁ P₂ :=
  sumHK_le hP₁.le hP₂.le fun R₁ R₂ h =>
    le_csSup (sum_bdd hP₁ hP₂) ⟨(R₁, R₂), region_subset hHK hP₁ hP₂ h, rfl⟩

/-- Treating interference as noise is one phase of the region. -/
lemma tin_le_sumHK (a b : ℝ) {P₁ P₂ : ℝ} (h₁ : 0 ≤ P₁) (h₂ : 0 ≤ P₂) :
    cap (P₁ / (1 + a ^ 2 * P₂)) + cap (P₂ / (1 + b ^ 2 * P₁)) ≤ sumHK a b P₁ P₂ := by
  refine le_sumHK ⟨cap_nonneg (by positivity), cap_nonneg (by positivity), 1, fun _ => 1,
    fun _ => 0, fun _ => P₁, fun _ => 0, fun _ => P₂, fun _ => zero_le_one, by simp,
    fun _ => ⟨le_rfl, h₁, le_rfl, h₂⟩, by simp, by simp, ?_⟩
  simp only [Fin.sum_univ_one, one_mul, zero_add, mul_zero, add_zero, cap]
  refine ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, ?_, ?_⟩ <;> (apply le_of_eq; ring)

lemma cap_le_lin {x : ℝ} (hx : 0 ≤ x) : cap x ≤ x / (2 * log 2) := by
  have := log_le_sub_one_of_pos (show 0 < 1 + x by positivity)
  unfold cap log2
  rw [show x / (2 * log 2) = 1 / 2 * (x / log 2) by field_simp]
  have := div_le_div_of_nonneg_right (show log (1 + x) ≤ x by linarith) l2.le
  linarith

/-- The product identity of Theorem 1. -/
lemma uniform_identity {g j P₁ P₂ : ℝ} (g0 : 0 ≤ g) (g1 : g ≤ 1) (j0 : 0 ≤ j) (j1 : j ≤ 1)
    (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) :
    cap (P₁ + g * P₂) + cap (P₂ + j * P₁) - cap (j * P₁ + g * P₂) =
      cap (P₁ + P₂) + cap ((1 - g) * (1 - j) * P₁ * P₂ /
        ((1 + (j * P₁ + g * P₂)) * (1 + (P₁ + P₂)))) := by
  have q : 0 ≤ (1 - g) * (1 - j) * P₁ * P₂ := by
    have := mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 j1); positivity
  have pD : 0 < 1 + (j * P₁ + g * P₂) := by positivity
  have pT : 0 < 1 + (P₁ + P₂) := by positivity
  have pA : 0 < 1 + (P₁ + g * P₂) := by positivity
  have pB : 0 < 1 + (P₂ + j * P₁) := by positivity
  have e : 1 + (1 - g) * (1 - j) * P₁ * P₂ / ((1 + (j * P₁ + g * P₂)) * (1 + (P₁ + P₂))) =
      (1 + (P₁ + g * P₂)) * (1 + (P₂ + j * P₁)) /
        ((1 + (j * P₁ + g * P₂)) * (1 + (P₁ + P₂))) := by field_simp; ring
  unfold cap
  rw [e, log2_div' (by positivity) (by positivity), log2_mul' pA pB, log2_mul' pD pT]
  ring

/-- **Theorem 1.** -/
theorem thm_uniform (hC : CostaConcavity) (hHK : HanKobayashiAchievability) {a b P₁ P₂ : ℝ}
    (hg : a ^ 2 ≤ 1) (hj : b ^ 2 ≤ 1) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) :
    cap (P₁ + P₂) ≤ sumHK a b P₁ P₂ ∧ sumHK a b P₁ P₂ ≤ sumCap a b P₁ P₂ ∧
    sumCap a b P₁ P₂ ≤
      cap (P₁ + a ^ 2 * P₂) + cap (P₂ + b ^ 2 * P₁) - cap (b ^ 2 * P₁ + a ^ 2 * P₂) ∧
    cap (P₁ + a ^ 2 * P₂) + cap (P₂ + b ^ 2 * P₁) - cap (b ^ 2 * P₁ + a ^ 2 * P₂) =
      cap (P₁ + P₂) + cap ((1 - a ^ 2) * (1 - b ^ 2) * P₁ * P₂ /
        ((1 + (b ^ 2 * P₁ + a ^ 2 * P₂)) * (1 + (P₁ + P₂)))) :=
  ⟨tdm_le_sumHK a b hP₁ hP₂, sumHK_le_sumCap hHK a b hP₁ hP₂, (uniform_converse hC hg hj hP₁ hP₂).2,
    uniform_identity (sq_nonneg a) hg (sq_nonneg b) hj hP₁ hP₂⟩

/-- **Theorem 1, power-uniform consequence**, with the explicit quadratic bound near `(1,1)`. -/
theorem thm_uniform_gap (hC : CostaConcavity) (hHK : HanKobayashiAchievability) {a b P₁ P₂ : ℝ}
    (g0 : 0 < a ^ 2) (j0 : 0 < b ^ 2) (hg : a ^ 2 ≤ 1) (hj : b ^ 2 ≤ 1) (hP₁ : 0 < P₁)
    (hP₂ : 0 < P₂) :
    0 ≤ sumCap a b P₁ P₂ - cap (P₁ + P₂) ∧
    sumCap a b P₁ P₂ - cap (P₁ + P₂) ≤
      cap ((1 - a ^ 2) * (1 - b ^ 2) / (√(a ^ 2) + √(b ^ 2)) ^ 2) ∧
    (1 / 4 ≤ a ^ 2 → 1 / 4 ≤ b ^ 2 → sumCap a b P₁ P₂ - cap (P₁ + P₂) ≤
      ((1 - a ^ 2) + (1 - b ^ 2)) ^ 2 / (8 * log 2)) := by
  obtain ⟨k1, k2, k3, k4⟩ := thm_uniform hC hHK hg hj hP₁ hP₂
  rw [k4] at k3
  set g := a ^ 2
  set j := b ^ 2
  have q : 0 ≤ (1 - g) * (1 - j) := mul_nonneg (sub_nonneg.2 hg) (sub_nonneg.2 hj)
  have sg : √g ^ 2 = g := sq_sqrt g0.le
  have sj : √j ^ 2 = j := sq_sqrt j0.le
  have pg : 0 < √g := sqrt_pos.mpr g0
  have pj : 0 < √j := sqrt_pos.mpr j0
  have M : sumCap a b P₁ P₂ - cap (P₁ + P₂) ≤ cap ((1 - g) * (1 - j) / (√g + √j) ^ 2) := by
    have : (1 - g) * (1 - j) * P₁ * P₂ / ((1 + (j * P₁ + g * P₂)) * (1 + (P₁ + P₂))) ≤
        (1 - g) * (1 - j) / (√g + √j) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have amgm : (√g + √j) ^ 2 * (P₁ * P₂) ≤ (1 + (j * P₁ + g * P₂)) * (1 + (P₁ + P₂)) := by
        have : (1 + (j * P₁ + g * P₂)) * (1 + (P₁ + P₂)) - (√g + √j) ^ 2 * (P₁ * P₂) =
            1 + (P₁ + P₂) + (j * P₁ + g * P₂) + (√j * P₁ - √g * P₂) ^ 2 := by
          linear_combination (-(P₁ * P₂) - P₂ ^ 2) * sg + (-(P₁ * P₂) - P₁ ^ 2) * sj
        have : 0 ≤ 1 + (P₁ + P₂) + (j * P₁ + g * P₂) + (√j * P₁ - √g * P₂) ^ 2 := by positivity
        linarith
      calc (1 - g) * (1 - j) * P₁ * P₂ * (√g + √j) ^ 2
          = (1 - g) * (1 - j) * ((√g + √j) ^ 2 * (P₁ * P₂)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left amgm q
    have := cap_mono (by positivity) this
    linarith
  refine ⟨by linarith, M, fun g4 j4 => M.trans ?_⟩
  have hg2 : 1 / 2 ≤ √g := by
    rw [le_sqrt (by norm_num) g0.le]; linarith
  have hj2 : 1 / 2 ≤ √j := by
    rw [le_sqrt (by norm_num) j0.le]; linarith
  have one : 1 ≤ (√g + √j) ^ 2 := by nlinarith
  refine (cap_le_lin (by positivity)).trans ?_
  have : (1 - g) * (1 - j) / (√g + √j) ^ 2 ≤ (1 - g) * (1 - j) := div_le_self q one
  rw [div_le_div_iff₀ (by have := l2; positivity) (by have := l2; positivity)]
  have r : (1 - g) * (1 - j) / (√g + √j) ^ 2 * 4 ≤ ((1 - g) + (1 - j)) ^ 2 := by
    nlinarith [sq_nonneg (g - j)]
  nlinarith [mul_le_mul_of_nonneg_right r (show 0 ≤ 2 * log 2 by have := l2; positivity)]

/-- **Theorem 1, boundary faces.** -/
theorem thm_uniform_faces (hC : CostaConcavity) (hHK : HanKobayashiAchievability) {a b P₁ P₂ : ℝ}
    (hg : a ^ 2 ≤ 1) (hj : b ^ 2 ≤ 1) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂)
    (hf : a ^ 2 = 0 ∨ b ^ 2 = 0 ∨ a ^ 2 = 1 ∨ b ^ 2 = 1) :
    sumHK a b P₁ P₂ = sumCap a b P₁ P₂ ∧ sumCap a b P₁ P₂ =
      cap (P₁ + a ^ 2 * P₂) + cap (P₂ + b ^ 2 * P₁) - cap (b ^ 2 * P₁ + a ^ 2 * P₂) := by
  obtain ⟨k1, k2, k3, k4⟩ := thm_uniform hC hHK hg hj hP₁ hP₂
  have t := tin_le_sumHK a b hP₁.le hP₂.le
  have g0 := sq_nonneg a
  have j0 := sq_nonneg b
  have low : cap (P₁ + a ^ 2 * P₂) + cap (P₂ + b ^ 2 * P₁) - cap (b ^ 2 * P₁ + a ^ 2 * P₂) ≤
      sumHK a b P₁ P₂ := by
    rcases hf with h | h | h | h
    · refine le_trans (le_of_eq ?_) t
      rw [h, zero_mul, add_zero, add_zero, add_zero, div_one, cap_div (by positivity) (by positivity)]
      unfold cap
      rw [show 1 + (P₂ + b ^ 2 * P₁) = 1 + b ^ 2 * P₁ + P₂ by ring]; ring
    · refine le_trans (le_of_eq ?_) t
      rw [h, zero_mul, add_zero, add_zero, zero_add, div_one, cap_div (by positivity) (by positivity)]
      unfold cap
      rw [show 1 + (P₁ + a ^ 2 * P₂) = 1 + a ^ 2 * P₂ + P₁ by ring]; ring
    · rw [k4, h]; simpa [cap_zero] using k1
    · rw [k4, h]; simpa [cap_zero] using k1
  exact ⟨le_antisymm k2 (k3.trans low), le_antisymm k3 (low.trans k2)⟩

end InfoTheory.PaperProofs.GaussianIcWeakGainSumrate
end
