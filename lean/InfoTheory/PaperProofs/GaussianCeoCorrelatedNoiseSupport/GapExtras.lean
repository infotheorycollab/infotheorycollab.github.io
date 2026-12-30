import InfoTheory.PaperProofs.GaussianCeoCorrelatedNoiseSupport.GapBounds
import InfoTheory.PaperProofs.GaussianCeoCorrelatedNoiseSupport.CeoParams
import InfoTheory.PaperProofs.GaussianCeoCorrelatedNoiseSupport.SumRate

/-!
# Sensor exchange, Proposition 2 (corner `B` versions and `ρ = 1/2`), Lemma 3(c) algebra and
the per-instance form of Theorem 2(a)
-/

open Real

namespace InfoTheory.PaperProofs.GaussianCeoCorrelatedNoise

noncomputable section

/-- Sensor exchange: `(R₁, R₂) ∈ P(r, 1/c, d/c²)` iff `(R₂, R₁) ∈ P(r, c, d)`. -/
lemma gaussBTPoints_swap {r c d : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hc : 0 < c) {R : ℝ × ℝ}
    (h : R ∈ gaussBTPoints r (1 / c) (d / c ^ 2)) : (R.2, R.1) ∈ gaussBTPoints r c d := by
  obtain ⟨b₁, b₂, hb₁, hb₂, e1, e2, e3, e4⟩ := h
  have hZ : faceZ r b₂ b₁ = faceZ r b₁ b₂ := by unfold faceZ; ring
  refine ⟨b₂, b₁, hb₂, hb₁, ?_, ?_, ?_, ?_⟩
  · rw [hZ]; exact e2
  · rw [hZ]; exact e1
  · rw [hZ]; dsimp only; linarith
  · have hα : 0 < 1 - r ^ 2 := by nlinarith
    have hZpos : 0 < faceZ r b₁ b₂ := by
      unfold faceZ
      have := mul_nonneg (mul_nonneg hα.le hb₁) hb₂
      linarith
    unfold btDist at e4 ⊢
    rw [hZ]
    rw [div_le_div_iff₀ hZpos (by positivity)] at e4
    rw [div_le_iff₀ hZpos]
    have e : ((1 + (1 - r ^ 2) * b₂) + (1 / c) ^ 2 * (1 + (1 - r ^ 2) * b₁) - 2 * (1 / c) * r) *
        c ^ 2 = (1 + (1 - r ^ 2) * b₁) + c ^ 2 * (1 + (1 - r ^ 2) * b₂) - 2 * c * r := by
      field_simp; try ring
    linarith [e4, e]

/-- EPI₂ is EPI₁ of the exchanged instance. -/
lemma epi_swap {r c x y d : ℝ} (hc : 0 < c)
    (hepi2 : y * (c ^ 2 * (1 - r ^ 2) + (1 - r * c) ^ 2 * x) ≤ d) :
    y * ((1 - r ^ 2) + (r - 1 / c) ^ 2 * x) ≤ d / c ^ 2 := by
  rw [le_div_iff₀ (by positivity)]
  have : y * ((1 - r ^ 2) + (r - 1 / c) ^ 2 * x) * c ^ 2 =
      y * (c ^ 2 * (1 - r ^ 2) + (1 - r * c) ^ 2 * x) := by field_simp; ring
  rw [this]; exact hepi2

/-- Proposition 2(a), corner-`B` version: `λ₂ = 1 + x/(α c² y)` (`= 1 + 1/(α t²)`). -/
theorem asym_shift_memB {r c x y d : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hc : 0 < c)
    (hx : 0 < x) (hx1 : x ≤ 1) (hy : 0 < y) (hy1 : y ≤ 1)
    (hepi2 : y * (c ^ 2 * (1 - r ^ 2) + (1 - r * c) ^ 2 * x) ≤ d) :
    ((-(1 / 2)) * log2 (x / (1 + (1 / c) ^ 2 * x / ((1 - r ^ 2) * y))),
      (-(1 / 2)) * log2 (y / (1 + (1 / c) ^ 2 * x / ((1 - r ^ 2) * y)))) ∈
      gaussBTPoints r c d := by
  have h := asym_shift_memA hr0 hr1 (by positivity : 0 < 1 / c) hy hy1 hx hx1 (epi_swap hc hepi2)
  exact gaussBTPoints_swap hr0 hr1 hc h

/-- Proposition 2(b), corner-`B` version: if `x < α c² y` (`t⁻² < α`), shifting only sensor 2
by `½ log₂ (1/(1 - 1/(α t²)))` suffices. -/
theorem one_sided_memB {r c x y d : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hc : 0 < c)
    (hx : 0 < x) (hx1 : x ≤ 1) (hy : 0 < y) (hy1 : y ≤ 1)
    (ht : (1 / c) ^ 2 * x < (1 - r ^ 2) * y)
    (hepi2 : y * (c ^ 2 * (1 - r ^ 2) + (1 - r * c) ^ 2 * x) ≤ d) :
    ((-(1 / 2)) * log2 x,
      (-(1 / 2)) * log2 (y * (1 - (1 / c) ^ 2 * x / ((1 - r ^ 2) * y)))) ∈ gaussBTPoints r c d := by
  have h := one_sided_memA hr0 hr1 (by positivity : 0 < 1 / c) hy hy1 hx hx1 ht
    (epi_swap hc hepi2)
  exact gaussBTPoints_swap hr0 hr1 hc h

/-! ### Theorem 2(a): per-instance shift needed by the Krithivasan–Pradhan pair -/

/-- If the symmetric pair `x = y = d/(2V)` shifted by `g` lies in `RBTG(d)`, then
`2g ≥ ½ log₂ ((c²α - c r d)/V²)`. -/
theorem kp_shift_lb {r c d V g : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hc : 0 < c) (hd : 0 < d)
    (hV : 0 < V) (hpos : c * r * d < c ^ 2 * (1 - r ^ 2))
    (hg : ((-(1 / 2)) * log2 (d / (2 * V)) + g, (-(1 / 2)) * log2 (d / (2 * V)) + g) ∈
      RBTG r c d) :
    (1 / 2) * log2 ((c ^ 2 * (1 - r ^ 2) - c * r * d) / V ^ 2) ≤ 2 * g := by
  have h := RBTG_sum_ge hr0 hr1 hc hd hpos hg
  dsimp only at h
  have hK : 0 < c ^ 2 * (1 - r ^ 2) - c * r * d := by linarith
  have e : 4 * (c ^ 2 * (1 - r ^ 2) - c * r * d) / d ^ 2 =
      ((c ^ 2 * (1 - r ^ 2) - c * r * d) / V ^ 2) * (2 * V / d) ^ 2 := by
    field_simp; ring
  have h2V : 0 < 2 * V / d := by positivity
  rw [e, log2_mul' (by positivity) (by positivity),
    show (2 * V / d) ^ 2 = (2 * V / d) * (2 * V / d) by ring, log2_mul' h2V h2V] at h
  have e2 : log2 (d / (2 * V)) = - log2 (2 * V / d) := by
    rw [← log2_inv']; congr 1; field_simp
  rw [e2] at h
  push_cast at h
  linarith

/-! ### Proposition 2(c): invariants at `ρ = 1/2` -/

/-- At `ρ = 1/2`, the positive difference regime `k > u` holds iff `σ₂ > 2σ₁`, and then
`c < 1/2` and `rc < 1/4`. -/
theorem rho_half_invariants {s u v : ℝ} (hs : 0 < s) (hu : 0 < u) (huv : u ≤ v) :
    (u < ceoK u v (1 / 2) ↔ 4 * u < v) ∧
    (u < ceoK u v (1 / 2) →
      ceoC s u v (1 / 2) < 1 / 2 ∧ ceoR s u v (1 / 2) * ceoC s u v (1 / 2) < 1 / 4) := by
  have hv : 0 < v := lt_of_lt_of_le hu huv
  have hρ : |(1 / 2 : ℝ)| < 1 := by rw [abs_of_pos (by norm_num)]; norm_num
  set a := √u with ha
  set b := √v with hb
  have ha0 : 0 < a := Real.sqrt_pos.mpr hu
  have hb0 : 0 < b := Real.sqrt_pos.mpr hv
  have haa : a * a = u := Real.mul_self_sqrt hu.le
  have hbb : b * b = v := Real.mul_self_sqrt hv.le
  have hk : ceoK u v (1 / 2) = a * b / 2 := by
    unfold ceoK; rw [Real.sqrt_mul hu.le]; ring
  have hiff : u < ceoK u v (1 / 2) ↔ 4 * u < v := by
    rw [hk, ← haa, ← hbb]
    constructor
    · intro h
      have : 2 * a < b := by nlinarith
      nlinarith
    · intro h
      have : 2 * a < b := by
        by_contra hcon; push_neg at hcon
        have : b * b ≤ (2 * a) * (2 * a) := mul_self_le_mul_self hb0.le hcon
        nlinarith
      nlinarith
  refine ⟨hiff, fun hku => ⟨?_, ?_⟩⟩
  · have h2ab : 2 * a < b := by
      rw [hk] at hku; rw [← haa] at hku; nlinarith
    have hvk : 0 < v - ceoK u v (1 / 2) := sub_pos.mpr (ceo_k_lt_v hu huv hρ)
    have hc0 : 0 ≤ ceoC s u v (1 / 2) := by
      unfold ceoC; exact mul_nonneg (div_nonneg (abs_nonneg _) hvk.le) (Real.sqrt_nonneg _)
    have hc2 := ceoC_sq (ρ := 1 / 2) hs hu hv
    -- `c² < (k - u)² v / ((v - k)² u) = (b/2 - a)²/(b - a/2)² < 1/4`
    have hlt : ceoC s u v (1 / 2) ^ 2 < (1 / 2) ^ 2 := by
      rw [hc2, hk]
      have hsv : (s + v) / (s + u) ≤ v / u := by
        rw [div_le_div_iff₀ (by linarith) hu]; nlinarith
      have hvk' : 0 < v - a * b / 2 := by rw [← hk]; exact hvk
      have hq : (u - a * b / 2) ^ 2 / (v - a * b / 2) ^ 2 * (v / u) < 1 / 4 := by
        rw [← haa, ← hbb]
        have e1 : a * a - a * b / 2 = -(a * (b / 2 - a)) := by ring
        have e2 : b * b - a * b / 2 = b * (b - a / 2) := by ring
        have hba : 0 < b - a / 2 := by linarith
        rw [e1, e2, neg_sq, div_mul_div_comm, div_lt_iff₀ (by positivity)]
        have hpos1 : 0 < b / 2 - a := by linarith
        have hlt1 : b / 2 - a < (b - a / 2) / 2 := by linarith
        have hsq : (b / 2 - a) ^ 2 < ((b - a / 2) / 2) ^ 2 :=
          pow_lt_pow_left₀ hlt1 hpos1.le two_ne_zero
        have e3 : (a * (b / 2 - a)) ^ 2 * (b * b) = (a * b) ^ 2 * (b / 2 - a) ^ 2 := by ring
        have e4 : 1 / 4 * ((b * (b - a / 2)) ^ 2 * (a * a)) = (a * b) ^ 2 * ((b - a / 2) / 2) ^ 2 := by
          ring
        rw [e3, e4]
        exact mul_lt_mul_of_pos_left hsq (by positivity)
      calc (u - a * b / 2) ^ 2 / (v - a * b / 2) ^ 2 * ((s + v) / (s + u))
          ≤ (u - a * b / 2) ^ 2 / (v - a * b / 2) ^ 2 * (v / u) :=
            mul_le_mul_of_nonneg_left hsv (by positivity)
        _ < 1 / 4 := hq
        _ = (1 / 2) ^ 2 := by norm_num
    exact (pow_lt_pow_iff_left₀ hc0 (by norm_num) two_ne_zero).mp hlt
  · have := ceo_pos_rc_lt hs hu huv hρ (by norm_num) hku
    norm_num at this ⊢
    linarith

/-! ### Lemma 3(c): `c²/V` in the positive difference regime -/

/-- `V (v - k)² (s + u) = H Δ`, so `c²/V = (k - u)²(s + v)/(H Δ)`. -/
theorem c2_over_V_eq {s u v ρ : ℝ} (hs : 0 < s) (hu : 0 < u) (huv : u ≤ v) (hρ : |ρ| < 1)
    (hku : u < ceoK u v ρ) :
    ceoC s u v ρ ^ 2 / (1 + ceoC s u v ρ ^ 2 - 2 * ceoR s u v ρ * ceoC s u v ρ) =
      (ceoK u v ρ - u) ^ 2 * (s + v) /
        ((u + v - 2 * ceoK u v ρ) * ceoDelta s u v ρ) := by
  have hv : 0 < v := lt_of_lt_of_le hu huv
  have hvk : 0 < v - ceoK u v ρ := sub_pos.mpr (ceo_k_lt_v hu huv hρ)
  have hH := ceo_H_pos hu huv hρ
  have hΔ := ceoDelta_pos hs hu huv hρ
  have hc2 := ceoC_sq (ρ := ρ) hs hu hv
  have hrc := (ceo_pos_regime hs hu huv hρ hku).2.2.2
  have hsu : 0 < s + u := by linarith
  have e : 1 + ceoC s u v ρ ^ 2 - 2 * ceoR s u v ρ * ceoC s u v ρ =
      (u + v - 2 * ceoK u v ρ) * ceoDelta s u v ρ / ((v - ceoK u v ρ) ^ 2 * (s + u)) := by
    rw [mul_assoc 2, hrc, hc2]
    unfold ceoDelta
    field_simp
    ring
  rw [e, hc2]
  field_simp
  ring

/-- In the positive difference regime `c²/V < ρ²/(1 - ρ²)`; hence `min(V, c²) ≥ c²/L²` for any
`L ≥ max(1, ρ/√(1-ρ²))`. -/
theorem c2_over_V_lt {s u v ρ : ℝ} (hs : 0 < s) (hu : 0 < u) (huv : u ≤ v) (hρ : |ρ| < 1)
    (hku : u < ceoK u v ρ) :
    ceoC s u v ρ ^ 2 / (1 + ceoC s u v ρ ^ 2 - 2 * ceoR s u v ρ * ceoC s u v ρ) <
      ρ ^ 2 / (1 - ρ ^ 2) := by
  have hv : 0 < v := lt_of_lt_of_le hu huv
  rw [c2_over_V_eq hs hu huv hρ hku]
  have hH := ceo_H_pos hu huv hρ
  have hΔ := ceoDelta_pos hs hu huv hρ
  have hD := ceo_uv_sub_k2 hu hv hρ
  have hk2 := ceoK_sq (ρ := ρ) hu.le hv.le
  have hρ2 : ρ ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg ρ]
  set k := ceoK u v ρ
  -- `ρ²/(1-ρ²) = k²/(uv - k²)`
  have e : ρ ^ 2 / (1 - ρ ^ 2) = k ^ 2 / (u * v - k ^ 2) := by
    rw [hk2]; field_simp; try ring
  rw [e, div_lt_div_iff₀ (by positivity) hD]
  -- `(k-u)²(s+v)(uv-k²) ≤ (k-u)² v Δ` and `(k-u)² v < k² H`
  have h1 : (s + v) * (u * v - k ^ 2) ≤ v * ceoDelta s u v ρ := by
    unfold ceoDelta
    have : u * v - k ^ 2 ≤ v * (u + v - 2 * k) := by nlinarith [sq_nonneg (v - k)]
    nlinarith
  have h2 : (k - u) ^ 2 * v < k ^ 2 * (u + v - 2 * k) := by
    -- difference is `(uv - k²)(2k - u) > 0`
    have : k ^ 2 * (u + v - 2 * k) - (k - u) ^ 2 * v = (u * v - k ^ 2) * (2 * k - u) := by ring
    have : 0 < (u * v - k ^ 2) * (2 * k - u) := mul_pos hD (by linarith)
    linarith
  have hku2 : 0 ≤ (k - u) ^ 2 := sq_nonneg _
  calc (k - u) ^ 2 * (s + v) * (u * v - k ^ 2)
      = (k - u) ^ 2 * ((s + v) * (u * v - k ^ 2)) := by ring
    _ ≤ (k - u) ^ 2 * (v * ceoDelta s u v ρ) := mul_le_mul_of_nonneg_left h1 hku2
    _ = ((k - u) ^ 2 * v) * ceoDelta s u v ρ := by ring
    _ < (k ^ 2 * (u + v - 2 * k)) * ceoDelta s u v ρ := mul_lt_mul_of_pos_right h2 hΔ
    _ = k ^ 2 * ((u + v - 2 * k) * ceoDelta s u v ρ) := by ring

end

end InfoTheory.PaperProofs.GaussianCeoCorrelatedNoise
