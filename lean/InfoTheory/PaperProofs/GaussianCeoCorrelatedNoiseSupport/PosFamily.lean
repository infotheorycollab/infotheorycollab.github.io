import InfoTheory.PaperProofs.GaussianCeoCorrelatedNoiseSupport.NegFamily

/-!
# Theorem 1(a), positive `ρ`: the family `σ₁ = 1`, `σ₂ = 1/ε`, `σ_X² = ε`, `ε ↓ 0`

At `ρ = t` and `0 < ε < t`, the instance is in the positive difference regime with
`c² = (t - ε)²(ε³ + 1)/((1 - tε)²(ε + 1))` and `rc = (t - ε)(ε² + t)/((1 - tε)(ε + 1))`, both
tending to `t²`.  The Gaussian Berger–Tung sum-rate quantity `4(c²α - crd)/d²` at `d = γ₀ V`
tends to `4t²(1 - γ₀)/(γ₀²(1 - t²))`.
-/

open Real Filter Topology

namespace InfoTheory.PaperProofs.GaussianCeoCorrelatedNoise

noncomputable section

/-- `c²` along the family. -/
def famC2 (t ε : ℝ) : ℝ := (t - ε) ^ 2 * (ε ^ 3 + 1) / ((1 - t * ε) ^ 2 * (ε + 1))
/-- `rc` along the family. -/
def famRC (t ε : ℝ) : ℝ := (t - ε) * (ε ^ 2 + t) / ((1 - t * ε) * (ε + 1))
/-- `V` along the family. -/
def famV (t ε : ℝ) : ℝ := 1 + famC2 t ε - 2 * famRC t ε
/-- `4(c²α - crd)/d²` at `d = γ V` along the family. -/
def famA (γ t ε : ℝ) : ℝ :=
  4 * (famC2 t ε - famRC t ε ^ 2 - famRC t ε * (γ * famV t ε)) / (γ * famV t ε) ^ 2

lemma famA_zero {γ t : ℝ} (hγ : 0 < γ) (ht1 : t < 1) (ht0 : 0 < t) :
    famA γ t 0 = 4 * t ^ 2 * (1 - γ) / (γ ^ 2 * (1 - t ^ 2)) := by
  have h1 : 0 < 1 - t ^ 2 := by nlinarith
  unfold famA famV famC2 famRC
  have e1 : (t - 0) ^ 2 * ((0 : ℝ) ^ 3 + 1) / ((1 - t * 0) ^ 2 * (0 + 1)) = t ^ 2 := by ring
  have e2 : (t - 0) * ((0 : ℝ) ^ 2 + t) / ((1 - t * 0) * (0 + 1)) = t ^ 2 := by ring
  rw [e1, e2]
  have hV : 1 + t ^ 2 - 2 * t ^ 2 = 1 - t ^ 2 := by ring
  rw [hV]
  field_simp
  try ring

lemma famC2_continuousAt (t : ℝ) : ContinuousAt (famC2 t) 0 := by
  have hf : Continuous (fun ε : ℝ => (t - ε) ^ 2 * (ε ^ 3 + 1)) :=
    ((continuous_const.sub continuous_id).pow 2).mul ((continuous_id.pow 3).add continuous_const)
  have hg : Continuous (fun ε : ℝ => (1 - t * ε) ^ 2 * (ε + 1)) :=
    ((continuous_const.sub (continuous_const.mul continuous_id)).pow 2).mul
      (continuous_id.add continuous_const)
  have hg0 : (1 - t * 0) ^ 2 * ((0 : ℝ) + 1) ≠ 0 := by norm_num
  have h : ContinuousAt (fun ε : ℝ => (t - ε) ^ 2 * (ε ^ 3 + 1) / ((1 - t * ε) ^ 2 * (ε + 1))) 0 :=
    hf.continuousAt.div hg.continuousAt hg0
  exact h

lemma famRC_continuousAt (t : ℝ) : ContinuousAt (famRC t) 0 := by
  have h : ContinuousAt (fun ε : ℝ => (t - ε) * (ε ^ 2 + t) / ((1 - t * ε) * (ε + 1))) 0 :=
    ContinuousAt.div (f := fun ε : ℝ => (t - ε) * (ε ^ 2 + t))
      (g := fun ε : ℝ => (1 - t * ε) * (ε + 1)) (by fun_prop) (by fun_prop) (by norm_num)
  exact h

lemma famV_continuousAt (t : ℝ) : ContinuousAt (famV t) 0 := by
  have h : ContinuousAt (fun ε : ℝ => 1 + famC2 t ε - 2 * famRC t ε) 0 :=
    (continuousAt_const.add (famC2_continuousAt t)).sub
      (continuousAt_const.mul (famRC_continuousAt t))
  exact h

lemma famV_zero (t : ℝ) : famV t 0 = 1 - t ^ 2 := by
  unfold famV famC2 famRC; ring

lemma famA_continuousAt {γ t : ℝ} (hγ : 0 < γ) (ht1 : t < 1) (ht0 : 0 < t) :
    ContinuousAt (famA γ t) 0 := by
  have hC2 := famC2_continuousAt t
  have hRC := famRC_continuousAt t
  have hV := famV_continuousAt t
  have hV0 := famV_zero t
  have h1t : 0 < 1 - t ^ 2 := by nlinarith
  have h : ContinuousAt (fun ε : ℝ => 4 * (famC2 t ε - famRC t ε ^ 2 - famRC t ε * (γ * famV t ε)) /
      (γ * famV t ε) ^ 2) 0 := by
    refine ContinuousAt.div
      (f := fun ε : ℝ => 4 * (famC2 t ε - famRC t ε ^ 2 - famRC t ε * (γ * famV t ε)))
      (g := fun ε : ℝ => (γ * famV t ε) ^ 2) ?_ ?_ ?_
    · exact continuousAt_const.mul ((hC2.sub (hRC.pow 2)).sub (hRC.mul (continuousAt_const.mul hV)))
    · exact (continuousAt_const.mul hV).pow 2
    · show (γ * famV t 0) ^ 2 ≠ 0
      rw [hV0]; positivity
  exact h

/-- The CEO instance `(s, u, v, ρ) = (ε, 1, 1/ε², t)`. -/
lemma pos_instance {t ε : ℝ} (ht1 : t < 1) (hε : 0 < ε) (hεt : ε < t) :
    1 ≤ 1 / ε ^ 2 ∧ ceoK 1 (1 / ε ^ 2) t = t / ε ∧ (1 : ℝ) < ceoK 1 (1 / ε ^ 2) t ∧
      ceoC ε 1 (1 / ε ^ 2) t ^ 2 = famC2 t ε ∧
      ceoR ε 1 (1 / ε ^ 2) t * ceoC ε 1 (1 / ε ^ 2) t = famRC t ε ∧
      0 < ceoC ε 1 (1 / ε ^ 2) t ∧ ceoC ε 1 (1 / ε ^ 2) t < ceoR ε 1 (1 / ε ^ 2) t ∧
      ceoR ε 1 (1 / ε ^ 2) t < 1 := by
  have ht0 : 0 < t := lt_trans hε hεt
  have hε1 : ε < 1 := lt_trans hεt ht1
  have hv : 1 ≤ 1 / ε ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hk : ceoK 1 (1 / ε ^ 2) t = t / ε := by
    unfold ceoK
    rw [show (1 : ℝ) * (1 / ε ^ 2) = (1 / ε) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    ring
  have hku : (1 : ℝ) < ceoK 1 (1 / ε ^ 2) t := by
    rw [hk, lt_div_iff₀ hε]; linarith
  have htε : t * ε < 1 := by nlinarith
  obtain ⟨hc0, hcr, hr1, hrc⟩ := ceo_pos_regime hε one_pos hv
    (by rw [abs_of_pos ht0]; exact ht1) hku
  have hc2 := ceoC_sq (ρ := t) hε one_pos (lt_of_lt_of_le one_pos hv)
  refine ⟨hv, hk, hku, ?_, ?_, hc0, hcr, hr1⟩
  · rw [hc2, hk]
    unfold famC2
    have h1 : 1 - t * ε ≠ 0 := by linarith
    have h2 : ε + 1 ≠ 0 := by linarith
    field_simp
    ring
  · rw [hrc, hk]
    unfold famRC
    have h1 : 1 - t * ε ≠ 0 := by linarith
    have h2 : ε + 1 ≠ 0 := by linarith
    have h3 : 1 / ε ^ 2 - t / ε ≠ 0 := by
      rw [div_sub_div _ _ (by positivity) hε.ne']
      exact div_ne_zero (by nlinarith) (by positivity)
    field_simp
    ring

/-- Core: for any `B` below the limit value, some instance of the family has BT quantity `> B`. -/
lemma pos_core {t B : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hB : B < famA (gamma0 256 (11 / 2)) t 0) :
    ∃ ε : ℝ, 0 < ε ∧ ε < t ∧ B < famA (gamma0 256 (11 / 2)) t ε := by
  have hcont := famA_continuousAt gamma0_pos ht1 ht0
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hcont.eventually (lt_mem_nhds hB))
  refine ⟨min (δ / 2) (t / 2), lt_min (by linarith) (by linarith),
    lt_of_le_of_lt (min_le_right _ _) (by linarith), hball ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (lt_min (by linarith) (by linarith))]
  exact lt_of_le_of_lt (min_le_left _ _) (by linarith)

/-- Transfer of the family quantity to the actual instance. -/
lemma pos_actual {t ε : ℝ} (ht1 : t < 1) (hε : 0 < ε) (hεt : ε < t) :
    let r := ceoR ε 1 (1 / ε ^ 2) t
    let c := ceoC ε 1 (1 / ε ^ 2) t
    4 * (c ^ 2 * (1 - r ^ 2) - c * r * (gamma0 256 (11 / 2) * (1 + c ^ 2 - 2 * r * c))) /
      (gamma0 256 (11 / 2) * (1 + c ^ 2 - 2 * r * c)) ^ 2 = famA (gamma0 256 (11 / 2)) t ε := by
  intro r c
  obtain ⟨-, -, -, hc2, hrc, -, -, -⟩ := pos_instance ht1 hε hεt
  have e1 : c ^ 2 * (1 - r ^ 2) = c ^ 2 - (r * c) ^ 2 := by ring
  have e2 : c * r = r * c := by ring
  have e3 : 1 + c ^ 2 - 2 * r * c = 1 + c ^ 2 - 2 * (r * c) := by ring
  have hc2' : c ^ 2 = famC2 t ε := hc2
  have hrc' : r * c = famRC t ε := hrc
  rw [e1, e2, e3, hc2', hrc']
  rfl

/-- Strict BT lower bound on the actual instance once the family quantity exceeds `B > 0`. -/
lemma pos_sum_lb {t ε B : ℝ} (ht1 : t < 1) (hε : 0 < ε) (hεt : ε < t) (hB0 : 0 < B)
    (hB : B < famA (gamma0 256 (11 / 2)) t ε) {R : ℝ × ℝ}
    (hR : R ∈ RBTG (ceoR ε 1 (1 / ε ^ 2) t) (ceoC ε 1 (1 / ε ^ 2) t)
      (gamma0 256 (11 / 2) * (1 + ceoC ε 1 (1 / ε ^ 2) t ^ 2 -
        2 * ceoR ε 1 (1 / ε ^ 2) t * ceoC ε 1 (1 / ε ^ 2) t))) :
    (1 / 2) * log2 B < R.1 + R.2 := by
  obtain ⟨-, -, -, -, -, hc0, hcr, hr1⟩ := pos_instance ht1 hε hεt
  set r := ceoR ε 1 (1 / ε ^ 2) t
  set c := ceoC ε 1 (1 / ε ^ 2) t
  have hr0 : 0 < r := lt_trans hc0 hcr
  have hV : 0 < 1 + c ^ 2 - 2 * r * c := by nlinarith [sq_nonneg (c - r)]
  have hd : 0 < gamma0 256 (11 / 2) * (1 + c ^ 2 - 2 * r * c) := mul_pos gamma0_pos hV
  have hA := pos_actual (t := t) ht1 hε hεt
  simp only at hA
  rw [← hA] at hB
  have hpos : c * r * (gamma0 256 (11 / 2) * (1 + c ^ 2 - 2 * r * c)) < c ^ 2 * (1 - r ^ 2) := by
    by_contra hcon
    push_neg at hcon
    have : 4 * (c ^ 2 * (1 - r ^ 2) - c * r * (gamma0 256 (11 / 2) * (1 + c ^ 2 - 2 * r * c))) /
        (gamma0 256 (11 / 2) * (1 + c ^ 2 - 2 * r * c)) ^ 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    linarith
  have hsum := RBTG_sum_ge hr0 hr1 hc0 hd hpos hR
  have := log2_lt_log2 hB0 hB
  linarith

/-- **Theorem 1(a), positive `ρ`.**  For every `θ ∈ (0, 1)` some instance of the family forces
every admissible common shift to satisfy `g ≥ ½ log₂ L(t) - 1.025 + ¼ log₂ θ`, where
`L(t)² = t²/(1 - t²)`. -/
theorem pos_family_gap {t θ : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ε < t ∧ (1 : ℝ) < ceoK 1 (1 / ε ^ 2) t ∧
      Rstar ∈ sqRegion (ceoR ε 1 (1 / ε ^ 2) t) (ceoC ε 1 (1 / ε ^ 2) t)
        (gamma0 256 (11 / 2) * (1 + ceoC ε 1 (1 / ε ^ 2) t ^ 2 -
          2 * ceoR ε 1 (1 / ε ^ 2) t * ceoC ε 1 (1 / ε ^ 2) t)) ∧
      ∀ g : ℝ, (Rstar.1 + g, Rstar.2 + g) ∈ RBTG (ceoR ε 1 (1 / ε ^ 2) t) (ceoC ε 1 (1 / ε ^ 2) t)
        (gamma0 256 (11 / 2) * (1 + ceoC ε 1 (1 / ε ^ 2) t ^ 2 -
          2 * ceoR ε 1 (1 / ε ^ 2) t * ceoC ε 1 (1 / ε ^ 2) t)) →
        (1 / 4) * log2 (t ^ 2 / (1 - t ^ 2)) - 41 / 40 + (1 / 4) * log2 θ ≤ g := by
  have hγ0 := gamma0_pos
  have hγ := gamma0_le
  set γ := gamma0 256 (11 / 2)
  have hγ' : γ ≤ gbar := hγ
  have h1t : 0 < 1 - t ^ 2 := by nlinarith
  have hA0 := famA_zero hγ0 ht1 ht0
  have hL2 : 0 < t ^ 2 / (1 - t ^ 2) := by positivity
  have hK : 0 < 4 * (1 - gbar) / gbar ^ 2 := by unfold gbar; norm_num
  -- `A(0) ≥ L² · K₄`
  have hA0ge : t ^ 2 / (1 - t ^ 2) * (4 * (1 - gbar) / gbar ^ 2) ≤ famA γ t 0 := by
    rw [hA0, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    have k1 : (1 - gbar) * γ ^ 2 ≤ (1 - γ) * gbar ^ 2 := by
      have : 0 ≤ (gbar - γ) * (γ + gbar - γ * gbar) := by
        apply mul_nonneg (by linarith)
        have : γ * gbar ≤ γ * 1 := mul_le_mul_of_nonneg_left (by norm_num) hγ0.le
        norm_num at this ⊢; nlinarith
      nlinarith
    have := mul_le_mul_of_nonneg_left k1 (by positivity : (0 : ℝ) ≤ 4 * t ^ 2 * (1 - t ^ 2))
    nlinarith [this]
  have hA0pos : 0 < famA γ t 0 := lt_of_lt_of_le (mul_pos hL2 hK) hA0ge
  have hB : θ * famA γ t 0 < famA γ t 0 := by nlinarith
  obtain ⟨ε, hε, hεt, hAε⟩ := pos_core ht0 ht1 hB
  obtain ⟨-, -, hku, -, -, hc0, hcr, hr1⟩ := pos_instance ht1 hε hεt
  refine ⟨ε, hε, hεt, hku, Rstar_mem (lt_trans hc0 hcr) hr1, ?_⟩
  intro g hg
  have hsum := pos_sum_lb ht1 hε hεt (mul_pos hθ0 hA0pos) hAε hg
  simp only at hsum
  have hlog := log2_le_log2 (mul_pos hL2 hK) hA0ge
  rw [log2_mul' hL2 hK] at hlog
  rw [log2_mul' hθ0 hA0pos] at hsum
  have hR := two_Rsum_eq
  have hX : log2 (2 ^ 16 * Xc) ≤ log2 (2 ^ 16 * Xbar) :=
    log2_le_log2 (by have := Xc_pos; positivity) (by have := Xc_le; nlinarith)
  have hc := neg_const_le
  exact gap_combine' hlog hsum hR hX hc

/-- **Theorem 1(a), positive `ρ`, separation for `ρ ≥ 0.972`.** -/
theorem pos_separation {t : ℝ} (ht : 972 / 1000 ≤ t) (ht1 : t < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ε < t ∧ (1 : ℝ) < ceoK 1 (1 / ε ^ 2) t ∧
      Rstar ∈ sqRegion (ceoR ε 1 (1 / ε ^ 2) t) (ceoC ε 1 (1 / ε ^ 2) t)
        (gamma0 256 (11 / 2) * (1 + ceoC ε 1 (1 / ε ^ 2) t ^ 2 -
          2 * ceoR ε 1 (1 / ε ^ 2) t * ceoC ε 1 (1 / ε ^ 2) t)) ∧
      Rstar ∉ RBTG (ceoR ε 1 (1 / ε ^ 2) t) (ceoC ε 1 (1 / ε ^ 2) t)
        (gamma0 256 (11 / 2) * (1 + ceoC ε 1 (1 / ε ^ 2) t ^ 2 -
          2 * ceoR ε 1 (1 / ε ^ 2) t * ceoC ε 1 (1 / ε ^ 2) t)) := by
  have ht0 : 0 < t := by linarith
  have hγ0 := gamma0_pos
  have hγ := gamma0_le
  set γ := gamma0 256 (11 / 2)
  have hγ' : γ ≤ gbar := hγ
  have h1t : 0 < 1 - t ^ 2 := by nlinarith
  have hA0 := famA_zero hγ0 ht1 ht0
  have hXp := Xc_pos
  have hBlt : 2 ^ 16 * Xc < famA γ t 0 := by
    rw [hA0, lt_div_iff₀ (by positivity)]
    have hX := Xc_le
    have hγ2 : γ ^ 2 ≤ gbar ^ 2 := pow_le_pow_left₀ hγ0.le hγ 2
    have hXg : Xc * γ ^ 2 ≤ Xbar * gbar ^ 2 :=
      mul_le_mul hX hγ2 (by positivity) (by unfold Xbar; norm_num)
    have ht2 : (972 / 1000 : ℝ) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by norm_num) ht 2
    have hnum : 2 ^ 14 * (Xbar * gbar ^ 2) * (1 - t ^ 2) < t ^ 2 * (1 - gbar) := by
      unfold Xbar gbar; norm_num; nlinarith
    have : t ^ 2 * (1 - gbar) ≤ t ^ 2 * (1 - γ) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h3 : 2 ^ 14 * (Xc * γ ^ 2) * (1 - t ^ 2) ≤ 2 ^ 14 * (Xbar * gbar ^ 2) * (1 - t ^ 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hXg (by norm_num)) h1t.le
    nlinarith
  obtain ⟨ε, hε, hεt, hAε⟩ := pos_core ht0 ht1 hBlt
  obtain ⟨-, -, hku, -, -, hc0, hcr, hr1⟩ := pos_instance ht1 hε hεt
  refine ⟨ε, hε, hεt, hku, Rstar_mem (lt_trans hc0 hcr) hr1, ?_⟩
  intro hmem
  have hsum := pos_sum_lb ht1 hε hεt (by positivity) hAε hmem
  exact sep_contra hsum two_Rsum_eq

end

end InfoTheory.PaperProofs.GaussianCeoCorrelatedNoise
