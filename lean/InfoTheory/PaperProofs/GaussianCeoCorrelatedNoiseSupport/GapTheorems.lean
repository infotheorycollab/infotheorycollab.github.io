import InfoTheory.PaperProofs.GaussianCeoCorrelatedNoiseSupport.GapExtras
import InfoTheory.PaperProofs.GaussianCeoCorrelatedNoiseSupport.PosFamily
import InfoTheory.PaperProofs.GaussianCeoCorrelatedNoiseSupport.CitedInputs

/-!
# Theorem 2 in CEO parameters

* Theorem 2(a): the shift forced on the Krithivasan–Pradhan symmetric pair `x = y = d/(2V)`
  (an operationally achievable pair by their Thm. 3.1) approaches `½ log₂ L(ρ)` along explicit
  families.
* Theorem 2(b): negative `ρ`, genie bound ⇒ shift by `¼ log₂ ((1+|ρ|)/(1-|ρ|))`.
* Theorem 2(c): positive `ρ`, EPI + degraded bounds ⇒ shift by `½ log₂ (2L)`.
-/

open Real Filter Topology

namespace InfoTheory.PaperProofs.GaussianCeoCorrelatedNoise

noncomputable section

/-! ### Theorem 2(a) -/

/-- Generic per-instance form: for every `θ ∈ (0, 1)` there is `d ∈ (0, V)` at which any common
shift putting the pair `x = y = d/(2V)` into `RBTG(d)` is at least
`¼ log₂ (c² α / V²) + ¼ log₂ θ`. -/
theorem kp_gap_instance {r c θ : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hc : 0 < c)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ d : ℝ, 0 < d ∧ d < 1 + c ^ 2 - 2 * r * c ∧ ∀ g : ℝ,
      ((-(1 / 2)) * log2 (d / (2 * (1 + c ^ 2 - 2 * r * c))) + g,
        (-(1 / 2)) * log2 (d / (2 * (1 + c ^ 2 - 2 * r * c))) + g) ∈ RBTG r c d →
      (1 / 4) * log2 (c ^ 2 * (1 - r ^ 2) / (1 + c ^ 2 - 2 * r * c) ^ 2) + (1 / 4) * log2 θ ≤ g := by
  have hα : 0 < 1 - r ^ 2 := by nlinarith
  set V := 1 + c ^ 2 - 2 * r * c with hVdef
  have hV : 0 < V := by nlinarith [sq_nonneg (r - c)]
  set d := min (V / 2) ((1 - θ) * c * (1 - r ^ 2) / r) with hd
  have h1θ : 0 < 1 - θ := by linarith
  have hd0 : 0 < d := lt_min (by linarith) (div_pos (mul_pos (mul_pos h1θ hc) hα) hr0)
  have hdV : d < V := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hdr : c * r * d ≤ (1 - θ) * (c ^ 2 * (1 - r ^ 2)) := by
    have h1 : d ≤ (1 - θ) * c * (1 - r ^ 2) / r := min_le_right _ _
    rw [le_div_iff₀ hr0] at h1
    have := mul_le_mul_of_nonneg_left h1 hc.le
    nlinarith
  refine ⟨d, hd0, hdV, fun g hg => ?_⟩
  have hpos : c * r * d < c ^ 2 * (1 - r ^ 2) := by
    have : 0 < θ * (c ^ 2 * (1 - r ^ 2)) := mul_pos hθ0 (mul_pos (pow_pos hc 2) hα)
    linarith
  have h := kp_shift_lb hr0 hr1 hc hd0 hV hpos hg
  have hK : 0 < c ^ 2 * (1 - r ^ 2) / V ^ 2 := div_pos (mul_pos (pow_pos hc 2) hα) (pow_pos hV 2)
  have hle : θ * (c ^ 2 * (1 - r ^ 2) / V ^ 2) ≤ (c ^ 2 * (1 - r ^ 2) - c * r * d) / V ^ 2 := by
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right (pow_pos hV 2)]
    linarith
  have hl := log2_le_log2 (mul_pos hθ0 hK) hle
  rw [log2_mul' hθ0 hK] at hl
  linarith

/-- Theorem 2(a), negative `ρ = -t`: on the instance `σ₁ = σ₂ = 1`, `σ_X² = (t - r)/(1 + r)`
(correlation `r ∈ (0, t)`, `c = 1`), the forced shift is at least
`¼ log₂ ((1 + r)/(4(1 - r))) + ¼ log₂ θ`. -/
theorem kp_gap_neg {t r θ : ℝ} (ht1 : t < 1) (hr0 : 0 < r) (hrt : r < t) (hθ0 : 0 < θ)
    (hθ1 : θ < 1) :
    ∃ s : ℝ, 0 < s ∧ s + ceoK 1 1 (-t) < 0 ∧ ceoR s 1 1 (-t) = r ∧ ceoC s 1 1 (-t) = 1 ∧
      ∃ d : ℝ, 0 < d ∧ d < 1 + 1 ^ 2 - 2 * r * 1 ∧ ∀ g : ℝ,
        ((-(1 / 2)) * log2 (d / (2 * (1 + 1 ^ 2 - 2 * r * 1))) + g,
          (-(1 / 2)) * log2 (d / (2 * (1 + 1 ^ 2 - 2 * r * 1))) + g) ∈ RBTG r 1 d →
        (1 / 4) * log2 ((1 + r) / (4 * (1 - r))) + (1 / 4) * log2 θ ≤ g := by
  obtain ⟨hs, hsk, hR, hC⟩ := neg_instance (s := (t - r) / (1 + r)) ht1 hr0 hrt rfl
  refine ⟨_, hs, hsk, hR, hC, ?_⟩
  have hr1 : r < 1 := lt_trans hrt ht1
  obtain ⟨d, hd0, hdV, hg⟩ := kp_gap_instance hr0 hr1 one_pos hθ0 hθ1
  refine ⟨d, hd0, hdV, fun g hmem => ?_⟩
  have this : (1 / 4) * log2 ((1 : ℝ) ^ 2 * (1 - r ^ 2) / (1 + 1 ^ 2 - 2 * r * 1) ^ 2) +
      (1 / 4) * log2 θ ≤ g := hg g hmem
  have e : (1 : ℝ) ^ 2 * (1 - r ^ 2) / (1 + 1 ^ 2 - 2 * r * 1) ^ 2 = (1 + r) / (4 * (1 - r)) := by
    have h1r : 1 - r ≠ 0 := by linarith
    have h1 : (1 : ℝ) + 1 ^ 2 - 2 * r * 1 = 2 * (1 - r) := by ring
    rw [h1, div_eq_div_iff (pow_ne_zero 2 (mul_ne_zero two_ne_zero h1r))
      (mul_ne_zero (by norm_num) h1r)]
    ring
  rw [e] at this
  exact this

/-- `c² α / V²` along the positive family. -/
def famQ (t ε : ℝ) : ℝ := (famC2 t ε - famRC t ε ^ 2) / famV t ε ^ 2

lemma famQ_continuousAt {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : ContinuousAt (famQ t) 0 := by
  have hC2 := famC2_continuousAt t
  have hRC := famRC_continuousAt t
  have hV := famV_continuousAt t
  have hV0 := famV_zero t
  have h1t : 0 < 1 - t ^ 2 := by nlinarith
  have h : ContinuousAt (fun ε : ℝ => (famC2 t ε - famRC t ε ^ 2) / famV t ε ^ 2) 0 := by
    refine ContinuousAt.div (f := fun ε : ℝ => famC2 t ε - famRC t ε ^ 2)
      (g := fun ε : ℝ => famV t ε ^ 2) (hC2.sub (hRC.pow 2)) (hV.pow 2) ?_
    show famV t 0 ^ 2 ≠ 0
    rw [hV0]; positivity
  exact h

lemma famQ_zero {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : famQ t 0 = t ^ 2 / (1 - t ^ 2) := by
  have h1 : 1 - t ^ 2 ≠ 0 := by nlinarith
  have hc : famC2 t 0 = t ^ 2 := by unfold famC2; ring
  have hr : famRC t 0 = t ^ 2 := by unfold famRC; ring
  unfold famQ
  rw [famV_zero, hc, hr, div_eq_div_iff (pow_ne_zero 2 h1) h1]
  ring

/-- Theorem 2(a), positive `ρ = t`: for every `θ ∈ (0, 1)` some instance of the family
`σ₁ = 1`, `σ₂ = 1/ε`, `σ_X² = ε` and some `d ∈ (0, V)` force every admissible common shift of the
Krithivasan–Pradhan pair to be at least `¼ log₂ (t²/(1 - t²)) + ½ log₂ θ`. -/
theorem kp_gap_pos {t θ : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ε < t ∧ (1 : ℝ) < ceoK 1 (1 / ε ^ 2) t ∧
      ∃ d : ℝ, 0 < d ∧
        d < 1 + ceoC ε 1 (1 / ε ^ 2) t ^ 2 - 2 * ceoR ε 1 (1 / ε ^ 2) t * ceoC ε 1 (1 / ε ^ 2) t ∧
        ∀ g : ℝ,
          ((-(1 / 2)) * log2 (d / (2 * (1 + ceoC ε 1 (1 / ε ^ 2) t ^ 2 -
              2 * ceoR ε 1 (1 / ε ^ 2) t * ceoC ε 1 (1 / ε ^ 2) t))) + g,
            (-(1 / 2)) * log2 (d / (2 * (1 + ceoC ε 1 (1 / ε ^ 2) t ^ 2 -
              2 * ceoR ε 1 (1 / ε ^ 2) t * ceoC ε 1 (1 / ε ^ 2) t))) + g) ∈
            RBTG (ceoR ε 1 (1 / ε ^ 2) t) (ceoC ε 1 (1 / ε ^ 2) t) d →
          (1 / 4) * log2 (t ^ 2 / (1 - t ^ 2)) + (1 / 2) * log2 θ ≤ g := by
  have h1t : 0 < 1 - t ^ 2 := by nlinarith
  have hQ0 : 0 < t ^ 2 / (1 - t ^ 2) := by positivity
  have hlt : θ * (t ^ 2 / (1 - t ^ 2)) < famQ t 0 := by
    rw [famQ_zero ht0 ht1]; nlinarith
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    ((famQ_continuousAt ht0 ht1).eventually (lt_mem_nhds hlt))
  set ε := min (δ / 2) (t / 2) with hεdef
  have hε : 0 < ε := lt_min (by linarith) (by linarith)
  have hεt : ε < t := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hQε : θ * (t ^ 2 / (1 - t ^ 2)) < famQ t ε := by
    apply hball
    rw [Real.dist_eq, sub_zero, abs_of_pos hε]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  obtain ⟨-, -, hku, hc2, hrc, hc0, hcr, hr1⟩ := pos_instance ht1 hε hεt
  refine ⟨ε, hε, hεt, hku, ?_⟩
  set r := ceoR ε 1 (1 / ε ^ 2) t
  set c := ceoC ε 1 (1 / ε ^ 2) t
  have hr0 : 0 < r := lt_trans hc0 hcr
  obtain ⟨d, hd0, hdV, hg⟩ := kp_gap_instance hr0 hr1 hc0 hθ0 hθ1
  refine ⟨d, hd0, hdV, fun g hmem => ?_⟩
  have h := hg g hmem
  have eQ : c ^ 2 * (1 - r ^ 2) / (1 + c ^ 2 - 2 * r * c) ^ 2 = famQ t ε := by
    unfold famQ famV
    rw [← hc2, ← hrc]; ring
  rw [eQ] at h
  have hl := log2_le_log2 (mul_pos hθ0 hQ0) hQε.le
  rw [log2_mul' hθ0 hQ0] at hl
  linarith

/-! ### Theorem 2(b) in CEO parameters -/

lemma Lam_mono {r t : ℝ} (hr0 : 0 < r) (hrt : r ≤ t) (ht1 : t < 1) : Lam r ≤ Lam t := by
  unfold Lam
  apply Real.sqrt_le_sqrt
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Theorem 2(b), negative `ρ`: in the negative-`ρ` difference regime, any pair obeying Wagner's
genie bound becomes a single-test-channel Gaussian Berger–Tung point after adding
`½ log₂ Λ(|ρ|) = ¼ log₂ ((1+|ρ|)/(1-|ρ|))` to both rates. -/
theorem genie_shift_neg {s u v ρ x y d : ℝ} (hs : 0 < s) (hu : 0 < u) (huv : u ≤ v)
    (hρ : |ρ| < 1) (hρ0 : ρ < 0) (hsk : s + ceoK u v ρ < 0)
    (hx : 0 < x) (hx1 : x ≤ 1) (hy : 0 < y) (hy1 : y ≤ 1)
    (hgen : GenieOuterBound (ceoR s u v ρ) (ceoC s u v ρ) d x y) :
    ((-(1 / 2)) * log2 (x / Lam |ρ|), (-(1 / 2)) * log2 (y / Lam |ρ|)) ∈
      gaussBTPoints (ceoR s u v ρ) (ceoC s u v ρ) d := by
  obtain ⟨hr0, hrρ, hrc, hc1, -⟩ := ceo_neg_regime hs hu huv hρ hρ0 hsk
  set r := ceoR s u v ρ
  set c := ceoC s u v ρ
  have hr1 : r < 1 := lt_trans hrρ hρ
  have hc0 : 0 < c := lt_trans hr0 hrc
  have hcr' : c ≤ 1 / r := by
    rw [le_div_iff₀ hr0]; nlinarith
  have hmem := genie_shift_mem hr0 hr1 hrc.le hcr' hx hx1 hy hy1 hgen
  have hL := Lam_mono hr0 hrρ.le hρ
  have hLr := Lam_pos hr0 hr1
  have hlog := log2_le_log2 hLr hL
  refine gaussBTPoints_mono hmem ?_ ?_
  · dsimp only
    rw [neg_half_log2_div hx hLr, neg_half_log2_div hx (lt_of_lt_of_le hLr hL)]
    linarith
  · dsimp only
    rw [neg_half_log2_div hy hLr, neg_half_log2_div hy (lt_of_lt_of_le hLr hL)]
    linarith

/-! ### Theorem 2(c) in CEO parameters -/

/-- Theorem 2(c), positive `ρ`: in the positive-`ρ` difference regime, with any `L ≥ 1` and
`L² ≥ ρ²/(1 - ρ²)`, every pair obeying the conditional-EPI bounds and Wagner's degraded bound
becomes a single-test-channel Gaussian Berger–Tung point after adding `½ log₂ (2L)` to both
rates. -/
theorem uniform_shift_pos {s u v ρ x y d L : ℝ} (hs : 0 < s) (hu : 0 < u) (huv : u ≤ v)
    (hρ : |ρ| < 1) (hku : u < ceoK u v ρ) (hL : 1 ≤ L) (hLρ : ρ ^ 2 / (1 - ρ ^ 2) ≤ L ^ 2)
    (hd : 0 ≤ d) (hx : 0 < x) (hx1 : x ≤ 1) (hy : 0 < y) (hy1 : y ≤ 1)
    (hepi : EpiOuterBounds (ceoR s u v ρ) (ceoC s u v ρ) d x y)
    (hdeg : DegradedOuterBound (ceoR s u v ρ) (ceoC s u v ρ) d x y) :
    ((-(1 / 2)) * log2 (x / (2 * L)), (-(1 / 2)) * log2 (y / (2 * L))) ∈
      gaussBTPoints (ceoR s u v ρ) (ceoC s u v ρ) d := by
  obtain ⟨hc0, hcr, hr1, -⟩ := ceo_pos_regime hs hu huv hρ hku
  have hcV := c2_over_V_lt hs hu huv hρ hku
  set r := ceoR s u v ρ
  set c := ceoC s u v ρ
  have hr0 : 0 < r := lt_trans hc0 hcr
  have hα : 0 < 1 - r ^ 2 := by nlinarith
  set V := 1 + c ^ 2 - 2 * r * c with hVdef
  have hV : 0 < V := by nlinarith [sq_nonneg (r - c)]
  have hc2V : c ^ 2 ≤ L ^ 2 * V := by
    have := (div_lt_iff₀ hV).mp (lt_of_lt_of_le hcV hLρ)
    linarith
  have hmin : c ^ 2 ≤ L ^ 2 * min V (c ^ 2) := by
    rcases min_cases V (c ^ 2) with ⟨h, -⟩ | ⟨h, -⟩
    · rw [h]; exact hc2V
    · rw [h]; have : 1 ≤ L ^ 2 := by nlinarith
      nlinarith [sq_nonneg c]
  have hsum : c ^ 2 * (1 - r ^ 2) * x * y ≤ L ^ 2 * d ^ 2 := by
    have hk : 0 ≤ (1 - r ^ 2) * x * y := by positivity
    have := mul_le_mul_of_nonneg_left hmin hk
    have hdeg' : (1 - r ^ 2) * x * y * min V (c ^ 2) ≤ d ^ 2 := hdeg
    have hL2 : 0 ≤ L ^ 2 := sq_nonneg L
    nlinarith [mul_le_mul_of_nonneg_left hdeg' hL2]
  exact uniform_shift_mem hr0 hr1 hc0 hL hd hx hx1 hy hy1 hepi.1 hepi.2 hsum

end

end InfoTheory.PaperProofs.GaussianCeoCorrelatedNoise
