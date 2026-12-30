import InfoTheory.PaperProofs.GaussianIcWeakGainSumrateSupport.Achieve
import InfoTheory.PaperProofs.GaussianIcWeakGainSumrateSupport.Genie
import InfoTheory.PaperProofs.GaussianIcWeakGainSumrateSupport.Limits

/-!
# Theorem 4: the operational high-power sum-rate offset
-/

noncomputable section
set_option linter.unusedSectionVars false
namespace InfoTheory.PaperProofs.GaussianIcWeakGainSumrate

open MeasureTheory ProbabilityTheory Real InfoTheory.Bridge Set Filter Topology
open InfoTheory.Known.Certificates.GaussianInterferenceChannel (cap cap_mono cap_nonneg cap_zero)

variable {k : ℕ} {μ ν V₁ V₂ : Measure (Vec k)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure V₁] [IsProbabilityMeasure V₂]

/-- `φ₁(V₁, V₂)` in bits; `φ₂(V₁, V₂) = phi b a V₂ V₁`. -/
def phi (a b : ℝ) (V₁ V₂ : Measure (Vec k)) : ℝ := phiN a b V₁ V₂ / (k * log 2)

/-- The values whose supremum is the offset. -/
def offSet (a b τ₁ τ₂ : ℝ) : Set ℝ :=
  {r | ∃ (k : ℕ) (V₁ V₂ : Measure (Vec k)), 0 < k ∧ IsProbabilityMeasure V₁ ∧
    IsProbabilityMeasure V₂ ∧ Integrable sqn V₁ ∧ Integrable sqn V₂ ∧
    r = min (1 / 2 * log2 (τ₁ + a ^ 2 * τ₂) + phi b a V₂ V₁)
      (1 / 2 * log2 (τ₂ + b ^ 2 * τ₁) + phi a b V₁ V₂)}

/-- `Γ(a, b, τ₁, τ₂)`. -/
def offVal (a b τ₁ τ₂ : ℝ) : ℝ := sSup (offSet a b τ₁ τ₂)

lemma phiN_le {a b : ℝ} (hb : b ≠ 0) (h₁ : Integrable sqn V₁) (h₂ : Integrable sqn V₂) :
    phiN a b V₁ V₂ ≤ k * max 0 (-log |b|) := by
  have b2 : 0 < b ^ 2 := by positivity
  have s := H_submodular one_pos h₁ (scl_sqn a h₂)
  have z := H_scale hb one_pos h₁
  rw [mul_one] at z
  have q := scl_sqn b h₁
  unfold phiN
  rcases le_total (b ^ 2) 1 with h | h
  · have m := (H_mono_degraded b2 h q).1
    have := mul_le_mul_of_nonneg_left (le_max_right 0 (-log |b|)) (Nat.cast_nonneg (α := ℝ) k)
    linarith
  · have m := (H_mono_degraded one_pos h q).2
    rw [div_one, log_sq_half] at m
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (le_max_left 0 (-log |b|))
    linarith

lemma offSet_bdd {a b : ℝ} (hb : b ≠ 0) (τ₁ τ₂ : ℝ) : BddAbove (offSet a b τ₁ τ₂) := by
  refine ⟨1 / 2 * log2 (τ₂ + b ^ 2 * τ₁) + max 0 (-log |b|) / log 2, ?_⟩
  rintro _ ⟨k, V₁, V₂, hk, p1, p2, s1, s2, rfl⟩
  refine (min_le_right _ _).trans (add_le_add le_rfl ?_)
  have k0 : (0 : ℝ) < k := by positivity
  rw [phi, div_le_div_iff₀ (mul_pos k0 l2) l2]
  have := mul_le_mul_of_nonneg_right (phiN_le (a := a) hb s1 s2) l2.le
  linarith

lemma offSet_nonempty (a b τ₁ τ₂ : ℝ) : (offSet a b τ₁ τ₂).Nonempty :=
  ⟨_, 1, awgnNoise 1 0, awgnNoise 1 0, one_pos, inferInstance, inferInstance, noise_sqn _,
    noise_sqn _, rfl⟩

/-- Converse half, valid at every power. -/
theorem offset_converse {a b τ₁ τ₂ P : ℝ} (hb : b ≠ 0) (h₁ : 0 < τ₁) (h₂ : 0 < τ₂) (hP : 0 < P) :
    sumCap a b (P * τ₁) (P * τ₂) ≤ Lp P + offVal a b τ₁ τ₂ +
      1 / 2 * log2 (1 + 1 / (P * min (τ₁ + a ^ 2 * τ₂) (τ₂ + b ^ 2 * τ₁))) := by
  set L₁ := τ₁ + a ^ 2 * τ₂ with hL₁
  set L₂ := τ₂ + b ^ 2 * τ₁ with hL₂
  have L1 : 0 < L₁ := by positivity
  have L2 : 0 < L₂ := by positivity
  have mL : 0 < min L₁ L₂ := lt_min L1 L2
  have er {L : ℝ} (hL : min L₁ L₂ ≤ L) :
      log2 (1 + 1 / (P * L)) ≤ log2 (1 + 1 / (P * min L₁ L₂)) := by
    have : 0 < L := mL.trans_le hL
    refine log2_le (by positivity) ?_
    have := one_div_le_one_div_of_le (by positivity : 0 < P * min L₁ L₂)
      (mul_le_mul_of_nonneg_left hL hP.le)
    linarith
  have e1 := er (min_le_left L₁ L₂)
  have e2 := er (min_le_right L₁ L₂)
  refine sumCap_le (by positivity) (by positivity) fun n hn μ₁ μ₂ h => ?_
  haveI := h.p1
  haveI := h.p2
  have n0 : (0 : ℝ) < n := by positivity
  have nl : 0 < (n : ℝ) * log 2 := mul_pos n0 l2
  have q := le_csSup (offSet_bdd (a := a) hb τ₁ τ₂)
    ⟨n, μ₁, μ₂, hn, h.p1, h.p2, h.s1, h.s2, rfl⟩
  change _ ≤ offVal a b τ₁ τ₂ at q
  have k1 := H_le one_pos (conv_sqn h.s1 (scl_sqn a h.s2))
    (show 0 ≤ P * τ₁ + a ^ 2 * (P * τ₂) by positivity) (out_trCov a h.s1 h.s2 h.e1 h.e2)
  have k2 := H_le one_pos (conv_sqn h.s2 (scl_sqn b h.s1))
    (show 0 ≤ P * τ₂ + b ^ 2 * (P * τ₁) by positivity) (out_trCov b h.s2 h.s1 h.e2 h.e1)
  have c1 := h0_sub (k := n) (show 0 ≤ P * τ₁ + a ^ 2 * (P * τ₂) by positivity) le_rfl
  have c2 := h0_sub (k := n) (show 0 ≤ P * τ₂ + b ^ 2 * (P * τ₁) by positivity) le_rfl
  simp only [sub_zero, add_zero, div_one, zero_add, mul_zero] at c1 c2
  rw [show P * τ₁ + a ^ 2 * (P * τ₂) = L₁ * P by rw [hL₁]; ring] at k1 c1
  rw [show P * τ₂ + b ^ 2 * (P * τ₁) = L₂ * P by rw [hL₂]; ring] at k2 c2
  rw [cap_sub_Lp L1 hP] at c1
  rw [cap_sub_Lp L2 hP] at c2
  rw [add_comm 1] at k1 k2
  have f1 : phiN b a μ₂ μ₁ = phi b a μ₂ μ₁ * (n * log 2) := by
    unfold phi; rw [div_mul_cancel₀ _ nl.ne']
  have f2 : phiN a b μ₁ μ₂ = phi a b μ₁ μ₂ * (n * log 2) := by
    unfold phi; rw [div_mul_cancel₀ _ nl.ne']
  have g1 : I1 a μ₁ μ₂ + I1 b μ₂ μ₁ ≤ (Lp P + (1 / 2 * log2 L₁ + phi b a μ₂ μ₁) +
      1 / 2 * log2 (1 + 1 / (P * L₁))) * (n * log 2) := by
    have : phiN b a μ₂ μ₁ = H (μ₂ ∗ scl b μ₁) 1 - H (scl b μ₁) 1 - H (scl a μ₂) 1 + h0 n 1 := rfl
    unfold I1; linarith
  have g2 : I1 a μ₁ μ₂ + I1 b μ₂ μ₁ ≤ (Lp P + (1 / 2 * log2 L₂ + phi a b μ₁ μ₂) +
      1 / 2 * log2 (1 + 1 / (P * L₂))) * (n * log 2) := by
    have : phiN a b μ₁ μ₂ = H (μ₁ ∗ scl a μ₂) 1 - H (scl a μ₂) 1 - H (scl b μ₁) 1 + h0 n 1 := rfl
    unfold I1; linarith
  rw [← mul_assoc, mul_comm (n : ℝ), mul_assoc]
  rcases min_choice (1 / 2 * log2 L₁ + phi b a μ₂ μ₁) (1 / 2 * log2 L₂ + phi a b μ₁ μ₂) with e | e
  · rw [e] at q
    exact g1.trans (mul_le_mul_of_nonneg_right (by linarith) nl.le)
  · rw [e] at q
    exact g2.trans (mul_le_mul_of_nonneg_right (by linarith) nl.le)

lemma mean_noise {t : ℝ} (ht : 0 ≤ t) : mean (awgnNoise k t) = 0 := by
  have h := second_shift (noise_sqn (n := k) t) 0
  simp only [sub_zero] at h
  rw [noise_second ht, trCov_noise ht] at h
  have z : ∑ i, mean (awgnNoise k t) i ^ 2 = 0 := by
    have : sqn (mean (awgnNoise k t)) = 0 := by linarith
    exact this
  funext i
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp z i (Finset.mem_univ i)
  simpa using this

lemma noise_conv_second {t : ℝ} (ht : 0 ≤ t) (h : Integrable sqn μ) :
    ∫ x, sqn x ∂(awgnNoise k t ∗ μ) = k * t + ∫ x, sqn x ∂μ := by
  have a := second_shift (conv_sqn (noise_sqn (n := k) t) h) 0
  have b := second_shift h 0
  simp only [sub_zero] at a b
  rw [a, b, trCov_conv (noise_sqn t) h, trCov_noise ht, mean_conv (noise_sqn t) h, mean_noise ht,
    zero_add, add_assoc]

/-- An input containing a Gaussian layer has at least the entropy of that layer. -/
lemma H_ge_layer {s : ℝ} (hs : 0 ≤ s) (h : Integrable sqn μ) {ρ : Measure (Vec k)}
    (e : ρ = μ ∗ awgnNoise k s) : h0 k 1 + k * (log 2 * cap s) ≤ H ρ 1 := by
  have c := h0_sub (k := k) hs le_rfl
  simp only [sub_zero, add_zero, div_one, zero_add] at c
  have := H_conv_ge one_pos h (noise_sqn s)
  rw [H_noise hs one_pos] at this
  rw [e]; linarith

/-- Achievability half: each admissible value is a lower bound for the offset. -/
theorem offset_achieve (hHK : HanKobayashiAchievability) {a b τ₁ τ₂ r : ℝ} (ha : a ≠ 0)
    (hb : b ≠ 0) (h₁ : 0 < τ₁) (h₂ : 0 < τ₂) (hr : r ∈ offSet a b τ₁ τ₂) :
    ∃ R : ℝ → ℝ, Tendsto (fun P => R P - Lp P) atTop (𝓝 r) ∧
      ∀ᶠ P in atTop, R P ≤ sumCap a b (P * τ₁) (P * τ₂) := by
  obtain ⟨k, V₁, V₂, hk, p1, p2, s1, s2, rfl⟩ := hr
  have a2 : 0 < a ^ 2 := by positivity
  have b2 : 0 < b ^ 2 := by positivity
  have k0 : (0 : ℝ) < k := by positivity
  have nl : 0 < (k : ℝ) * log 2 := mul_pos k0 l2
  set q₁ := (∫ x, sqn x ∂V₁) / k with hq₁
  set q₂ := (∫ x, sqn x ∂V₂) / k with hq₂
  have e₁ : ∫ x, sqn x ∂V₁ = k * q₁ := by rw [hq₁]; field_simp
  have e₂ : ∫ x, sqn x ∂V₂ = k * q₂ := by rw [hq₂]; field_simp
  let n₁ := (H (scl a V₂) 1 - h0 k 1) / (k * log 2)
  let n₂ := (H (scl b V₁) 1 - h0 k 1) / (k * log 2)
  have hn₁ : H (scl a V₂) 1 = h0 k 1 + n₁ * (k * log 2) := by
    simp only [n₁]; rw [div_mul_cancel₀ _ nl.ne']; ring
  have hn₂ : H (scl b V₁) 1 = h0 k 1 + n₂ * (k * log 2) := by
    simp only [n₂]; rw [div_mul_cancel₀ _ nl.ne']; ring
  have f1 : phiN b a V₂ V₁ = phi b a V₂ V₁ * (k * log 2) := by
    unfold phi; rw [div_mul_cancel₀ _ nl.ne']
  have f2 : phiN a b V₁ V₂ = phi a b V₁ V₂ * (k * log 2) := by
    unfold phi; rw [div_mul_cancel₀ _ nl.ne']
  have L1 : 0 < τ₁ + a ^ 2 * τ₂ := by positivity
  have L2 : 0 < τ₂ + b ^ 2 * τ₁ := by positivity
  let y₁ : ℝ → ℝ := fun P => (P * τ₁ - q₁) + a ^ 2 * (P * τ₂ - q₂)
  let y₂ : ℝ → ℝ := fun P => (P * τ₂ - q₂) + b ^ 2 * (P * τ₁ - q₁)
  have gr {α : ℝ} (β : ℝ) (hα : 0 < α) :
      Tendsto (fun P => cap (α * P + β) - Lp P) atTop (𝓝 (1 / 2 * log2 α)) := by
    simpa only [div_one] using cap_grow (N := 1) β hα one_pos
  have ty₁ : Tendsto (fun P => cap (y₁ P) - Lp P) atTop (𝓝 (1 / 2 * log2 (τ₁ + a ^ 2 * τ₂))) :=
    (gr (-(q₁ + a ^ 2 * q₂)) L1).congr fun P => by
      rw [show (τ₁ + a ^ 2 * τ₂) * P + -(q₁ + a ^ 2 * q₂) = y₁ P by simp only [y₁]; ring]
  have ty₂ : Tendsto (fun P => cap (y₂ P) - Lp P) atTop (𝓝 (1 / 2 * log2 (τ₂ + b ^ 2 * τ₁))) :=
    (gr (-(q₂ + b ^ 2 * q₁)) L2).congr fun P => by
      rw [show (τ₂ + b ^ 2 * τ₁) * P + -(q₂ + b ^ 2 * q₁) = y₂ P by simp only [y₂]; ring]
  have tx₁ : Tendsto (fun P => cap (P * τ₁ - q₁) - Lp P) atTop (𝓝 (1 / 2 * log2 τ₁)) :=
    (gr (-q₁) h₁).congr fun P => by rw [show τ₁ * P + -q₁ = P * τ₁ - q₁ by ring]
  have tx₂ : Tendsto (fun P => cap (P * τ₂ - q₂) - Lp P) atTop (𝓝 (1 / 2 * log2 τ₂)) :=
    (gr (-q₂) h₂).congr fun P => by rw [show τ₂ * P + -q₂ = P * τ₂ - q₂ by ring]
  have tw₁ : Tendsto (fun P => cap (a ^ 2 * (P * τ₂ - q₂)) - Lp P) atTop
      (𝓝 (1 / 2 * log2 (a ^ 2 * τ₂))) :=
    (gr (-(a ^ 2 * q₂)) (by positivity)).congr fun P => by
      rw [show a ^ 2 * τ₂ * P + -(a ^ 2 * q₂) = a ^ 2 * (P * τ₂ - q₂) by ring]
  have tw₂ : Tendsto (fun P => cap (b ^ 2 * (P * τ₁ - q₁)) - Lp P) atTop
      (𝓝 (1 / 2 * log2 (b ^ 2 * τ₁))) :=
    (gr (-(b ^ 2 * q₁)) (by positivity)).congr fun P => by
      rw [show b ^ 2 * τ₁ * P + -(b ^ 2 * q₁) = b ^ 2 * (P * τ₁ - q₁) by ring]
  let R : ℝ → ℝ := fun P => min (cap (y₁ P) + phi b a V₂ V₁) (cap (y₂ P) + phi a b V₁ V₂)
  have lR : Tendsto (fun P => R P - Lp P) atTop
      (𝓝 (min (1 / 2 * log2 (τ₁ + a ^ 2 * τ₂) + phi b a V₂ V₁)
        (1 / 2 * log2 (τ₂ + b ^ 2 * τ₁) + phi a b V₁ V₂))) := by
    refine ((ty₁.add_const _).min (ty₂.add_const _)).congr fun P => ?_
    simp only [R]
    rw [← min_sub_sub_right]
    congr 1 <;> ring
  refine ⟨R, lR, ?_⟩
  have sc (c : ℝ) := (lR.const_mul c).congr (f₂ := fun P => c * R P - c * Lp P) fun P => by ring
  have zer : Tendsto (fun P : ℝ => (0 : ℝ) - 0 * Lp P) atTop (𝓝 0) := by simp
  have d1 : Tendsto (fun P => cap (P * τ₁ - q₁) - n₁ - 1 * Lp P) atTop
      (𝓝 (1 / 2 * log2 τ₁ - n₁)) := (tx₁.sub_const n₁).congr fun P => by ring
  have d2 : Tendsto (fun P => cap (P * τ₂ - q₂) - n₂ - 1 * Lp P) atTop
      (𝓝 (1 / 2 * log2 τ₂ - n₂)) := (tx₂.sub_const n₂).congr fun P => by ring
  have d3 := ((tw₁.sub_const n₁).add (tw₂.sub_const n₂)).congr (f₂ := fun P =>
    cap (a ^ 2 * (P * τ₂ - q₂)) - n₁ + (cap (b ^ 2 * (P * τ₁ - q₁)) - n₂) - 2 * Lp P)
    fun P => by ring
  have d4 := ((ty₁.sub_const n₁).add (tw₂.sub_const n₂)).congr (f₂ := fun P =>
    cap (y₁ P) - n₁ + (cap (b ^ 2 * (P * τ₁ - q₁)) - n₂) - 2 * Lp P) fun P => by ring
  have d5 := ((ty₂.sub_const n₂).add (tw₁.sub_const n₁)).congr (f₂ := fun P =>
    cap (y₂ P) - n₂ + (cap (a ^ 2 * (P * τ₂ - q₂)) - n₁) - 2 * Lp P) fun P => by ring
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (q₁ / τ₁),
    eventually_ge_atTop (q₂ / τ₂), eventually_slack d1 (sc (1 / 2)) (by norm_num),
    eventually_slack d2 (sc (1 / 2)) (by norm_num), eventually_slack d3 (sc 1) (by norm_num),
    eventually_slack d4 (sc (3 / 2)) (by norm_num), eventually_slack d5 (sc (3 / 2)) (by norm_num),
    eventually_slack (sc 1) zer (by norm_num)] with P hP w1 w2 k1 k2 k3 k4 k5 k6
  have P1 : 0 ≤ P * τ₁ - q₁ := sub_nonneg.2 ((div_le_iff₀ h₁).mp w1)
  have P2 : 0 ≤ P * τ₂ - q₂ := sub_nonneg.2 ((div_le_iff₀ h₂).mp w2)
  have g1 : 0 ≤ a ^ 2 * (P * τ₂ - q₂) := by positivity
  have g2 : 0 ≤ b ^ 2 * (P * τ₁ - q₁) := by positivity
  let p : Phase k := ⟨awgnNoise k (P * τ₁ - q₁), V₁, awgnNoise k (P * τ₂ - q₂), V₂⟩
  have good : p.Good := ⟨by simp only [p]; infer_instance, p1, by simp only [p]; infer_instance, p2,
    noise_sqn _, s1, noise_sqn _, s2⟩
  -- entropy lower bounds
  have t₁ := scl_sqn a s2
  have t₂ := scl_sqn b s1
  have a1 := H_ge_layer P1 (conv_sqn s1 t₁) (ρ := awgnNoise k (P * τ₁ - q₁) ∗ V₁ ∗ scl a V₂)
    (Measure.conv_comm _ _)
  have a2' := H_ge_layer P2 (conv_sqn s2 t₂) (ρ := awgnNoise k (P * τ₂ - q₂) ∗ V₂ ∗ scl b V₁)
    (Measure.conv_comm _ _)
  have b1 := H_ge_layer g1 (conv_sqn s1 t₁) (ρ := V₁ ∗ scl a (awgnNoise k (P * τ₂ - q₂) ∗ V₂)) (by
    rw [scl_conv, scl_noise a P2, Measure.conv_comm (awgnNoise k (a ^ 2 * (P * τ₂ - q₂))),
      Measure.conv_assoc])
  have b2' := H_ge_layer g2 (conv_sqn s2 t₂) (ρ := V₂ ∗ scl b (awgnNoise k (P * τ₁ - q₁) ∗ V₁)) (by
    rw [scl_conv, scl_noise b P1, Measure.conv_comm (awgnNoise k (b ^ 2 * (P * τ₁ - q₁))),
      Measure.conv_assoc])
  have c1 := H_ge_layer (add_nonneg P1 g1) (conv_sqn s1 t₁)
    (ρ := (awgnNoise k (P * τ₁ - q₁) ∗ V₁) ∗ scl a (awgnNoise k (P * τ₂ - q₂) ∗ V₂)) (by
    rw [scl_conv, scl_noise a P2, ← noise_conv P1 g1,
      Measure.conv_comm (awgnNoise k (P * τ₁ - q₁)) V₁,
      Measure.conv_comm (awgnNoise k (a ^ 2 * (P * τ₂ - q₂))) (scl a V₂),
      Measure.conv_assoc, Measure.conv_assoc,
      ← Measure.conv_assoc (awgnNoise k (P * τ₁ - q₁)) (scl a V₂),
      Measure.conv_comm (awgnNoise k (P * τ₁ - q₁)) (scl a V₂), Measure.conv_assoc (scl a V₂)])
  have c2 := H_ge_layer (add_nonneg P2 g2) (conv_sqn s2 t₂)
    (ρ := (awgnNoise k (P * τ₂ - q₂) ∗ V₂) ∗ scl b (awgnNoise k (P * τ₁ - q₁) ∗ V₁)) (by
    rw [scl_conv, scl_noise b P1, ← noise_conv P2 g2,
      Measure.conv_comm (awgnNoise k (P * τ₂ - q₂)) V₂,
      Measure.conv_comm (awgnNoise k (b ^ 2 * (P * τ₁ - q₁))) (scl b V₁),
      Measure.conv_assoc, Measure.conv_assoc,
      ← Measure.conv_assoc (awgnNoise k (P * τ₂ - q₂)) (scl b V₁),
      Measure.conv_comm (awgnNoise k (P * τ₂ - q₂)) (scl b V₁), Measure.conv_assoc (scl b V₁)])
  have dd1 : 0 ≤ p.D₁ a := sub_nonneg.2 (H_conv_ge one_pos s1 t₁)
  have dd2 : 0 ≤ p.D₂ b := sub_nonneg.2 (H_conv_ge one_pos s2 t₂)
  have A1 : (cap (P * τ₁ - q₁) - n₁) * (k * log 2) ≤ p.A₁ a := by
    simp only [Phase.A₁, p]; rw [hn₁]; linarith
  have A2 : (cap (P * τ₂ - q₂) - n₂) * (k * log 2) ≤ p.A₂ b := by
    simp only [Phase.A₂, p]; rw [hn₂]; linarith
  have E1 : (cap (a ^ 2 * (P * τ₂ - q₂)) - n₁) * (k * log 2) ≤ p.E₁ a := by
    simp only [Phase.E₁, p]; rw [hn₁]; linarith
  have E2 : (cap (b ^ 2 * (P * τ₁ - q₁)) - n₂) * (k * log 2) ≤ p.E₂ b := by
    simp only [Phase.E₂, p]; rw [hn₂]; linarith
  have G1 : (cap (y₁ P) - n₁) * (k * log 2) ≤ p.G₁ a := by
    simp only [Phase.G₁, p, y₁]; rw [hn₁]; linarith
  have G2 : (cap (y₂ P) - n₂) * (k * log 2) ≤ p.G₂ b := by
    simp only [Phase.G₂, p, y₂]; rw [hn₂]; linarith
  have S1 : (cap (y₁ P) + phi b a V₂ V₁) * (k * log 2) ≤ p.G₁ a + p.D₂ b := by
    rw [add_mul, ← f1]
    simp only [Phase.G₁, Phase.D₂, p, y₁, phiN]; linarith
  have S2 : (cap (y₂ P) + phi a b V₁ V₂) * (k * log 2) ≤ p.D₁ a + p.G₂ b := by
    rw [add_mul, ← f2]
    simp only [Phase.G₂, Phase.D₁, p, y₂, phiN]; linarith
  have up {x y : ℝ} (h : x ≤ y) := mul_le_mul_of_nonneg_right h nl.le
  have R1 := up (min_le_left (cap (y₁ P) + phi b a V₂ V₁) (cap (y₂ P) + phi a b V₁ V₂))
  have R2 := up (min_le_right (cap (y₁ P) + phi b a V₂ V₁) (cap (y₂ P) + phi a b V₁ V₂))
  have K1 := up k1
  have K2 := up k2
  have K3 := up k3
  have K4 := up k4
  have K5 := up k5
  change R P * (k * log 2) ≤ _ at R1 R2
  have mem := hHK a b (P * τ₁) (P * τ₂) (1 / 2 * R P) (1 / 2 * R P) k 1 (fun _ => 1) (fun _ => p) hk
    (by positivity) (by positivity) (by linarith) (by linarith) (fun _ => zero_le_one) (by simp)
    (fun _ => good) (fun _ => ⟨_, _, P1, P2, rfl, rfl⟩)
    (by simp only [Fin.sum_univ_one, one_mul, p]; rw [noise_conv_second P1 s1, e₁]
        exact le_of_eq (by ring))
    (by simp only [Fin.sum_univ_one, one_mul, p]; rw [noise_conv_second P2 s2, e₂]
        exact le_of_eq (by ring))
    (by simp only [Fin.sum_univ_one, one_mul]; linarith)
    (by simp only [Fin.sum_univ_one, one_mul]; linarith)
    (by simp only [Fin.sum_univ_one, one_mul]; linarith)
    (by simp only [Fin.sum_univ_one, one_mul]; linarith)
    (by simp only [Fin.sum_univ_one, one_mul]; linarith)
    (by simp only [Fin.sum_univ_one, one_mul]; linarith)
    (by simp only [Fin.sum_univ_one, one_mul]; linarith)
  have := le_csSup (sum_bdd (a := a) (b := b) (show 0 < P * τ₁ by positivity)
    (show 0 < P * τ₂ by positivity)) ⟨_, mem, rfl⟩
  simp only at this
  unfold sumCap
  linarith

/-- The correction term vanishes. -/
lemma err_lim {m : ℝ} (hm : 0 < m) (c : ℝ) :
    Tendsto (fun P : ℝ => c + 1 / 2 * log2 (1 + 1 / (P * m))) atTop (𝓝 c) := by
  have k : Tendsto (fun P : ℝ => 1 + 1 / (P * m)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_const_nhds (x := (1 : ℝ)).div_atTop (tendsto_id.atTop_mul_const hm))
  have := ((log2_cont one_pos).tendsto.comp k).const_mul (1 / 2)
  have z : log2 1 = 0 := by simp [log2]
  rw [z, mul_zero] at this
  simpa using this.const_add c

/-- **Theorem 4.** -/
theorem thm_offset (hHK : HanKobayashiAchievability) {a b τ₁ τ₂ : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h₁ : 0 < τ₁) (h₂ : 0 < τ₂) :
    IsLUB (offSet a b τ₁ τ₂) (offVal a b τ₁ τ₂) ∧
    Tendsto (fun P => sumCap a b (P * τ₁) (P * τ₂) - 1 / 2 * log2 P) atTop
      (𝓝 (offVal a b τ₁ τ₂)) ∧
    ∀ P : ℝ, 0 < P → sumCap a b (P * τ₁) (P * τ₂) ≤ 1 / 2 * log2 P + offVal a b τ₁ τ₂ +
      1 / 2 * log2 (1 + 1 / (P * min (τ₁ + a ^ 2 * τ₂) (τ₂ + b ^ 2 * τ₁))) := by
  refine ⟨isLUB_csSup (offSet_nonempty a b τ₁ τ₂) (offSet_bdd hb τ₁ τ₂), ?_,
    fun P hP => offset_converse hb h₁ h₂ hP⟩
  refine tendsto_order.mpr ⟨fun c hc => ?_, fun c hc => ?_⟩
  · obtain ⟨r, hr, hlt⟩ := exists_lt_of_lt_csSup (offSet_nonempty a b τ₁ τ₂) hc
    obtain ⟨R, hR, hle⟩ := offset_achieve hHK ha hb h₁ h₂ hr
    filter_upwards [hR.eventually (lt_mem_nhds hlt), hle] with P k1 k2
    unfold Lp at k1; linarith
  · have er := err_lim (show 0 < min (τ₁ + a ^ 2 * τ₂) (τ₂ + b ^ 2 * τ₁) from
      lt_min (by positivity) (by positivity)) (offVal a b τ₁ τ₂)
    filter_upwards [er.eventually (gt_mem_nhds hc), eventually_gt_atTop 0] with P k1 hP
    have := offset_converse (a := a) hb h₁ h₂ hP
    unfold Lp at this; linarith

end InfoTheory.PaperProofs.GaussianIcWeakGainSumrate
end
