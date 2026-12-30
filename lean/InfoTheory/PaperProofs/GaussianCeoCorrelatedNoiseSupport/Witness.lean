import InfoTheory.PaperProofs.GaussianCeoCorrelatedNoiseSupport.Numerics

/-!
# Theorem 1(b): the two certified separation witnesses

Witness A: `σ₁ = σ₂ = 1`, `σ_X² = 10⁻⁴`, `ρ = -99/100` (negative difference regime, `r = 9899/10001`,
`c = 1`).  Witness B: `σ₁ = 1`, `σ₂ = 1000`, `σ_X² = 10⁻⁴`, `ρ = 99/100` (positive difference
regime).  In both, at normalized distortion `d = γ₀ V` the pair `(7.35, 7.35)` is attained by the
scalar modulo scheme, while every pair of the Gaussian Berger–Tung region needs `R₁ + R₂ ≥ 15.4`.
-/

open Real

namespace InfoTheory.PaperProofs.GaussianCeoCorrelatedNoise

noncomputable section

/-- `log₂ (1.75 · 2³⁰) ≥ 30.8`. -/
lemma log2_B_ge : (154 / 5 : ℝ) ≤ log2 (7 / 4 * 2 ^ 30) := by
  rw [log2_mul' (by norm_num) (by norm_num), log2_two_pow]
  have h := le_log2_of_pow_le (y := (7 / 4 : ℝ)) (by norm_num) (n := 5) (m := 4)
    (by norm_num) (by norm_num)
  norm_num at h ⊢
  linarith

/-- Common BT-side estimate: if `4(c²α - (rc) D)/D² ≥ 1.75 · 2³⁰` at `D = 3.216·10⁻⁴ V`, every
pair of `RBTG` at `d = γ₀ V` has sum rate at least `15.4`. -/
lemma witness_bt {r c : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hc : 0 < c)
    (hV : 0 < 1 + c ^ 2 - 2 * r * c)
    (hpos : c * r * (3216 / 10 ^ 7 * (1 + c ^ 2 - 2 * r * c)) < c ^ 2 * (1 - r ^ 2))
    (hB : 7 / 4 * 2 ^ 30 ≤ 4 * (c ^ 2 * (1 - r ^ 2) - c * r * (3216 / 10 ^ 7 *
      (1 + c ^ 2 - 2 * r * c))) / (3216 / 10 ^ 7 * (1 + c ^ 2 - 2 * r * c)) ^ 2) :
    ∀ R ∈ RBTG r c (gamma0 256 (11 / 2) * (1 + c ^ 2 - 2 * r * c)), (77 / 5 : ℝ) ≤ R.1 + R.2 := by
  intro R hR
  have h := RBTG_sum_lb hr0 hr1 hc (mul_pos gamma0_pos hV)
    (mul_le_mul_of_nonneg_right gamma0_le hV.le) hpos (by norm_num) hB hR
  have := log2_B_ge
  linarith

lemma witness_pair : ((147 / 20 : ℝ), (147 / 20 : ℝ)).1 ≥ hBar 256 (11 / 2) ∧
    ((147 / 20 : ℝ), (147 / 20 : ℝ)).2 ≥ hBar 256 (11 / 2) ∧
    8 + hBar 256 (11 / 2) ≤ ((147 / 20 : ℝ), (147 / 20 : ℝ)).1 + ((147 / 20 : ℝ), (147 / 20 : ℝ)).2 := by
  have := hBar_le
  dsimp only
  refine ⟨by linarith, by linarith, by linarith⟩

/-- **Witness A** (`ρ = -0.99`). -/
theorem witnessA :
    ceoR (1 / 10000) 1 1 (-99 / 100) = 9899 / 10001 ∧ ceoC (1 / 10000) 1 1 (-99 / 100) = 1 ∧
    (1 / 10000 : ℝ) + ceoK 1 1 (-99 / 100) < 0 ∧
    ((147 / 20 : ℝ), (147 / 20 : ℝ)) ∈
      sqRegion (9899 / 10001) 1 (gamma0 256 (11 / 2) * (1 + 1 ^ 2 - 2 * (9899 / 10001) * 1)) ∧
    ∀ R ∈ RBTG (9899 / 10001) 1 (gamma0 256 (11 / 2) * (1 + 1 ^ 2 - 2 * (9899 / 10001) * 1)),
      (77 / 5 : ℝ) ≤ R.1 + R.2 := by
  have hk : ceoK 1 1 (-99 / 100) = -99 / 100 := by simp [ceoK]
  have hr2 := ceoR_sq (ρ := -99 / 100) (s := 1 / 10000) (by norm_num) one_pos one_pos
  rw [hk] at hr2
  have hr0 := (ceoR_lt_one (s := 1 / 10000) (u := 1) (v := 1) (ρ := -99 / 100) (by norm_num)
    one_pos le_rfl (by rw [abs_of_neg (by norm_num)]; norm_num)).1
  have hc2 := ceoC_sq (ρ := -99 / 100) (s := 1 / 10000) (u := 1) (v := 1) (by norm_num) one_pos
    one_pos
  rw [hk] at hc2
  have hc0 : 0 ≤ ceoC (1 / 10000) 1 1 (-99 / 100) := by
    unfold ceoC; rw [hk]
    exact mul_nonneg (div_nonneg (abs_nonneg _) (by norm_num)) (Real.sqrt_nonneg _)
  obtain ⟨p1, p2, p3⟩ := witness_pair
  refine ⟨?_, ?_, by rw [hk]; norm_num, scheme_mem_256 (by norm_num) (by norm_num) p1 p2 p3, ?_⟩
  · have : ceoR (1 / 10000) 1 1 (-99 / 100) ^ 2 = (9899 / 10001) ^ 2 := by rw [hr2]; norm_num
    exact (pow_left_inj₀ hr0 (by norm_num) two_ne_zero).mp this
  · have : ceoC (1 / 10000) 1 1 (-99 / 100) ^ 2 = 1 ^ 2 := by rw [hc2]; norm_num
    exact (pow_left_inj₀ hc0 (by norm_num) two_ne_zero).mp this
  · exact witness_bt (by norm_num) (by norm_num) one_pos (by norm_num) (by norm_num) (by norm_num)

/-- **Witness B** (`ρ = 0.99`, `σ₂ = 1000 σ₁`). -/
theorem witnessB :
    let r := ceoR (1 / 10000) 1 1000000 (99 / 100)
    let c := ceoC (1 / 10000) 1 1000000 (99 / 100)
    (1 : ℝ) < ceoK 1 1000000 (99 / 100) ∧ 0 < c ∧ c < r ∧ r < 1 ∧
    ((147 / 20 : ℝ), (147 / 20 : ℝ)) ∈ sqRegion r c (gamma0 256 (11 / 2) * (1 + c ^ 2 - 2 * r * c)) ∧
    ∀ R ∈ RBTG r c (gamma0 256 (11 / 2) * (1 + c ^ 2 - 2 * r * c)), (77 / 5 : ℝ) ≤ R.1 + R.2 := by
  intro r c
  have hk : ceoK 1 1000000 (99 / 100) = 990 := by
    unfold ceoK
    rw [show (1 : ℝ) * 1000000 = 1000 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have hku : (1 : ℝ) < ceoK 1 1000000 (99 / 100) := by rw [hk]; norm_num
  obtain ⟨hc0, hcr, hr1, hrc⟩ := ceo_pos_regime (s := 1 / 10000) (by norm_num) one_pos
    (by norm_num) (by rw [abs_of_pos (by norm_num)]; norm_num) hku
  rw [hk] at hrc
  have hc2 := ceoC_sq (ρ := 99 / 100) (s := 1 / 10000) (u := 1) (v := 1000000) (by norm_num)
    one_pos (by norm_num)
  rw [hk] at hc2
  norm_num at hrc hc2
  have hr0 : 0 < r := lt_trans hc0 hcr
  obtain ⟨p1, p2, p3⟩ := witness_pair
  refine ⟨hku, hc0, hcr, hr1, scheme_mem_256 hr0 hr1 p1 p2 p3, ?_⟩
  -- express everything through `c²` and `rc`
  have e1 : c ^ 2 * (1 - r ^ 2) = c ^ 2 - (r * c) ^ 2 := by ring
  have e2 : c * r = r * c := by ring
  have e3 : 1 + c ^ 2 - 2 * r * c = 1 + c ^ 2 - 2 * (r * c) := by ring
  have hc2' : c ^ 2 = _ := hc2
  have hrc' : r * c = _ := hrc
  apply witness_bt hr0 hr1 hc0
  · rw [e3, hc2', hrc']; norm_num
  · rw [e1, e2, e3, hc2', hrc']; norm_num
  · rw [e1, e2, e3, hc2', hrc']; norm_num

end

end InfoTheory.PaperProofs.GaussianCeoCorrelatedNoise
