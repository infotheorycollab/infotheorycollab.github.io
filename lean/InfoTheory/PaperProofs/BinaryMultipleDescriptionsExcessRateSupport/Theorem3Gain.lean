import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.Theorem3

/-!
# Theorem 3, gain form

The largest side-distortion gain at excess rate `σ` with `D₀ = 0` is
`(1+o(1)) √(σ/(2K))` within EGC and `(1+o(1)) √(σ/K) = (1 - k + o(1)) √(ln 2 · σ)` within ZB.
-/

namespace InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRate

open Real

/-- Gains `D_*(0) - (D₁+D₂)/2` available in a region at `D₀ = 0` and excess rate at most `σ`. -/
def gainSet (R : Set (ℝ × ℝ × ℝ × ℝ × ℝ)) (σ : ℝ) : Set ℝ :=
  {g | ∃ R1 R2 D1 D2 : ℝ, (R1, R2, 0, D1, D2) ∈ R ∧ R1 + R2 - 1 ≤ σ ∧
    g = Dstar 0 - (D1 + D2) / 2}

/-- The largest gain within EGC. -/
noncomputable def gainEGC (σ : ℝ) : ℝ := sSup (gainSet REGC σ)

/-- The largest gain within ZB. -/
noncomputable def gainZB (σ : ℝ) : ℝ := sSup (gainSet RZB σ)

/-- Upper half from a converse `g ≤ (1+η) A √σ' + C σ'` (with `A > 0`). -/
lemma gain_upper_of (A : ℝ) (hA : 0 < A) (R : Set (ℝ × ℝ × ℝ × ℝ × ℝ))
    (hconv : ∀ η, 0 < η → η ≤ 1 → ∃ C, 0 ≤ C ∧ ∀ R1 R2 D1 D2, (R1, R2, 0, D1, D2) ∈ R →
      Dstar 0 - (D1 + D2) / 2 ≤ (1 + η) * A * Real.sqrt (R1 + R2 - 1) + C * (R1 + R2 - 1)) :
    ∀ ε, 0 < ε → ε ≤ 1 → ∃ σ0 > 0, ∀ σ, 0 < σ → σ < σ0 → ∀ g ∈ gainSet R σ,
      g ≤ (1 + ε) * A * Real.sqrt σ := by
  intro ε hε hε1
  obtain ⟨C, hC0, hc⟩ := hconv (ε / 2) (by positivity) (by linarith)
  refine ⟨(ε / 2 * A / (C + 1)) ^ 2, by positivity, fun σ hσ hσ0 g hg => ?_⟩
  obtain ⟨R1, R2, D1, D2, hmem, hle, rfl⟩ := hg
  have h := hc R1 R2 D1 D2 hmem
  have hs : Real.sqrt (R1 + R2 - 1) ≤ Real.sqrt σ := Real.sqrt_le_sqrt hle
  have hsq : Real.sqrt σ < ε / 2 * A / (C + 1) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ ε / 2 * A / (C + 1))]
    exact Real.sqrt_lt_sqrt hσ.le hσ0
  have hCs : C * σ ≤ ε / 2 * A * Real.sqrt σ := by
    have hss : σ = Real.sqrt σ * Real.sqrt σ := (Real.mul_self_sqrt hσ.le).symm
    have h1 : C * Real.sqrt σ ≤ ε / 2 * A := by
      have : C * Real.sqrt σ ≤ (C + 1) * Real.sqrt σ :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
      have h2 : (C + 1) * Real.sqrt σ ≤ ε / 2 * A := by
        rw [lt_div_iff₀ (by linarith)] at hsq; linarith
      linarith
    calc C * σ = C * Real.sqrt σ * Real.sqrt σ := by rw [mul_assoc, Real.mul_self_sqrt hσ.le]
      _ ≤ ε / 2 * A * Real.sqrt σ := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
  have h3 : (1 + ε / 2) * A * Real.sqrt (R1 + R2 - 1) ≤ (1 + ε / 2) * A * Real.sqrt σ :=
    mul_le_mul_of_nonneg_left hs (by positivity)
  have h4 : C * (R1 + R2 - 1) ≤ C * σ := mul_le_mul_of_nonneg_left hle hC0
  nlinarith

lemma cubic_le (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) : (1 - ε) ^ 2 * (1 + ε) ≤ 1 := by
  have h := mul_le_mul_of_nonneg_left h1 (sq_nonneg ε)
  have e : (1 - ε) ^ 2 * (1 + ε) = 1 - ε - ε ^ 2 + ε ^ 2 * ε := by ring
  rw [e]; linarith [sq_nonneg ε]

lemma egc_conv_form : ∀ η, 0 < η → η ≤ 1 → ∃ C, 0 ≤ C ∧ ∀ R1 R2 D1 D2,
    (R1, R2, 0, D1, D2) ∈ REGC → Dstar 0 - (D1 + D2) / 2 ≤
      (1 + η) * (1 / Real.sqrt (2 * KC)) * Real.sqrt (R1 + R2 - 1) + C * (R1 + R2 - 1) := by
  intro η hη0 hη1
  obtain ⟨C, hC0, hc⟩ := egc_converse η hη0 hη1
  refine ⟨C, hC0, fun R1 R2 D1 D2 hmem => ?_⟩
  have h := hc R1 R2 D1 D2 hmem
  have e : Real.sqrt (Real.log 2 * (R1 + R2 - 1) / 2)
      = Real.sqrt (Real.log 2 / 2) * Real.sqrt (R1 + R2 - 1) := by
    rw [mul_div_right_comm, Real.sqrt_mul (div_nonneg (Real.log_pos (by norm_num)).le (by norm_num))]
  rw [sqrt_2K]; rw [e] at h; linarith

lemma zb_conv_form : ∀ η, 0 < η → η ≤ 1 → ∃ C, 0 ≤ C ∧ ∀ R1 R2 D1 D2,
    (R1, R2, 0, D1, D2) ∈ RZB → Dstar 0 - (D1 + D2) / 2 ≤
      (1 + η) * (1 / Real.sqrt KC) * Real.sqrt (R1 + R2 - 1) + C * (R1 + R2 - 1) := by
  intro η hη0 hη1
  obtain ⟨C, hC0, hc⟩ := zb_converse η hη0 hη1
  refine ⟨C, hC0, fun R1 R2 D1 D2 hmem => ?_⟩
  have h := hc R1 R2 D1 D2 hmem
  rw [Real.sqrt_mul (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le] at h
  rw [sqrt_K]; linarith

set_option maxHeartbeats 1600000 in
/-- **Theorem 3, gain form.**  For every `ε ∈ (0,1]` there is `σ₀ > 0` such that for
`0 < σ < σ₀`: `(1-ε) √(σ/(2K)) ≤ gain_EGC(σ) ≤ (1+ε) √(σ/(2K))` and
`(1-ε) √(σ/K) ≤ gain_ZB(σ) ≤ (1+ε) √(σ/K)`, where `√(σ/K) = (1-k) √(ln 2 · σ)`. -/
theorem theorem3_gain : ∀ ε, 0 < ε → ε ≤ 1 → ∃ σ0 > 0, ∀ σ, 0 < σ → σ < σ0 →
    ((1 - ε) * Real.sqrt (σ / (2 * KC)) ≤ gainEGC σ ∧
      gainEGC σ ≤ (1 + ε) * Real.sqrt (σ / (2 * KC))) ∧
    ((1 - ε) * Real.sqrt (σ / KC) ≤ gainZB σ ∧ gainZB σ ≤ (1 + ε) * Real.sqrt (σ / KC)) ∧
    Real.sqrt (σ / KC) = (1 - kC) * Real.sqrt (Real.log 2 * σ) := by
  intro ε hε hε1
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq := qC_pos
  have hK : 0 < KC := by unfold KC; positivity
  have hsK : 0 < Real.sqrt KC := Real.sqrt_pos.mpr hK
  have hs2K : 0 < Real.sqrt (2 * KC) := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨σ1, hσ1, hU1⟩ := gain_upper_of _ (by positivity) REGC egc_conv_form ε hε hε1
  obtain ⟨σ2, hσ2, hU2⟩ := gain_upper_of _ (by positivity) RZB zb_conv_form ε hε hε1
  set C' := 1000 / Real.log 2 with hC'
  have hC'0 : 0 < C' := by positivity
  -- smallness for the constructions: `√(σ/(2K)) ≤ δ₁`, `√(σ/K) ≤ δ₂`
  set δ1 := min (1 / 100) (2 * KC * ε / C') with hδ1
  set δ2 := min (qC / 8) (ε * qC / 5) with hδ2
  have hδ1p : 0 < δ1 := lt_min (by norm_num) (by positivity)
  have hδ2p : 0 < δ2 := lt_min (by positivity) (by positivity)
  refine ⟨min (min σ1 σ2) (min (2 * KC * δ1 ^ 2) (KC * δ2 ^ 2)), by positivity,
    fun σ hσ hσ0 => ?_⟩
  have hs1 : σ < σ1 := lt_of_lt_of_le hσ0 ((min_le_left _ _).trans (min_le_left _ _))
  have hs2 : σ < σ2 := lt_of_lt_of_le hσ0 ((min_le_left _ _).trans (min_le_right _ _))
  have hs3 : σ < 2 * KC * δ1 ^ 2 := lt_of_lt_of_le hσ0 ((min_le_right _ _).trans (min_le_left _ _))
  have hs4 : σ < KC * δ2 ^ 2 := lt_of_lt_of_le hσ0 ((min_le_right _ _).trans (min_le_right _ _))
  have e1 : Real.sqrt (σ / (2 * KC)) = 1 / Real.sqrt (2 * KC) * Real.sqrt σ := by
    rw [Real.sqrt_div' σ (by positivity)]; ring
  have e2 : Real.sqrt (σ / KC) = 1 / Real.sqrt KC * Real.sqrt σ := by
    rw [Real.sqrt_div' σ hK.le]; ring
  have e3 : Real.sqrt (σ / KC) = (1 - kC) * Real.sqrt (Real.log 2 * σ) := by
    rw [e2, sqrt_K, Real.sqrt_mul hl.le]; unfold qC; ring
  -- EGC construction at `Δ = (1-ε)√(σ/(2K))`
  set ΔE := (1 - ε) * Real.sqrt (σ / (2 * KC)) with hΔE
  have hrE : Real.sqrt (σ / (2 * KC)) < δ1 := by
    rw [← Real.sqrt_sq hδ1p.le]
    exact Real.sqrt_lt_sqrt (by positivity) (by rw [div_lt_iff₀ (by positivity)]; linarith)
  have hsqE : Real.sqrt (σ / (2 * KC)) ^ 2 = σ / (2 * KC) := Real.sq_sqrt (by positivity)
  have hupE : ∀ g ∈ gainSet REGC σ, g ≤ (1 + ε) * Real.sqrt (σ / (2 * KC)) := by
    intro g hg; rw [e1, ← mul_assoc]; exact hU1 σ hσ hs1 g hg
  have hlowE : ∃ g ∈ gainSet REGC σ, ΔE ≤ g := by
    rcases eq_or_lt_of_le hε1 with h | h
    · -- ε = 1: use a tiny OR point
      obtain ⟨hmem, hb⟩ := prop1a (min (1 / 100) (Real.sqrt (σ / (2 * KC)) / 2))
        (lt_min (by norm_num) (by positivity)) (min_le_left _ _)
      refine ⟨_, ⟨_, _, _, _, hmem, ?_, rfl⟩, ?_⟩
      · set Δ := min (1 / 100) (Real.sqrt (σ / (2 * KC)) / 2) with hΔ
        have hΔ0 : 0 < Δ := lt_min (by norm_num) (by positivity)
        have hΔ1 : Δ ≤ Real.sqrt (σ / (2 * KC)) / 2 := min_le_right _ _
        have hb2 := (abs_le.mp hb).2
        have hΔ2 : Δ ^ 2 ≤ σ / (2 * KC) / 4 := by
          have := pow_le_pow_left₀ hΔ0.le hΔ1 2
          rw [div_pow, hsqE] at this; linarith
        have hΔ3 : C' * Δ ^ 3 ≤ 2 * KC * Δ ^ 2 := by
          have hd : Δ ≤ 2 * KC * ε / C' := by
            have := lt_of_le_of_lt hΔ1 (by linarith [hrE, Real.sqrt_nonneg (σ / (2 * KC))] :
              Real.sqrt (σ / (2 * KC)) / 2 < δ1)
            exact this.le.trans (min_le_right _ _)
          rw [h, mul_one, le_div_iff₀ hC'0] at hd
          have : 0 ≤ Δ ^ 2 := sq_nonneg Δ
          nlinarith
        have : 2 * KC * Δ ^ 2 ≤ σ / 4 := by
          have := mul_le_mul_of_nonneg_left hΔ2 (by positivity : (0 : ℝ) ≤ 2 * KC)
          rw [show 2 * KC * (σ / (2 * KC) / 4) = σ / 4 by field_simp] at this; exact this
        have : (1 + sigOR Δ) / 2 + (1 + sigOR Δ) / 2 - 1 = sigOR Δ := by ring
        rw [this]; linarith
      · rw [hΔE, h, sub_self, zero_mul]
        have : min (1 / 100) (Real.sqrt (σ / (2 * KC)) / 2) > 0 := lt_min (by norm_num) (by positivity)
        linarith
    · have hΔ0 : 0 < ΔE := by rw [hΔE]; exact mul_pos (by linarith) (by positivity)
      have hΔ1 : ΔE ≤ 1 / 100 := by
        have : ΔE ≤ Real.sqrt (σ / (2 * KC)) := by
          rw [hΔE]; have := Real.sqrt_nonneg (σ / (2 * KC)); nlinarith
        linarith [min_le_left (1 / 100 : ℝ) (2 * KC * ε / C')]
      obtain ⟨hmem, hb⟩ := prop1a ΔE hΔ0 hΔ1
      refine ⟨_, ⟨_, _, _, _, hmem, ?_, rfl⟩, by linarith⟩
      have hb2 := (abs_le.mp hb).2
      have hsq : ΔE ^ 2 = (1 - ε) ^ 2 * (σ / (2 * KC)) := by rw [hΔE, mul_pow, hsqE]
      have hΔd : ΔE ≤ 2 * KC * ε / C' := by
        have : ΔE ≤ Real.sqrt (σ / (2 * KC)) := by
          rw [hΔE]; have := Real.sqrt_nonneg (σ / (2 * KC)); nlinarith
        linarith [min_le_right (1 / 100 : ℝ) (2 * KC * ε / C')]
      have h3 : C' * ΔE ^ 3 ≤ 2 * KC * ε * ΔE ^ 2 := by
        rw [le_div_iff₀ hC'0] at hΔd
        have : 0 ≤ ΔE ^ 2 := sq_nonneg _
        nlinarith
      have h4 : 2 * KC * ΔE ^ 2 = (1 - ε) ^ 2 * σ := by rw [hsq]; field_simp
      have h5 : (1 - ε) ^ 2 * σ + ε * ((1 - ε) ^ 2 * σ) ≤ σ := by
        have hc := cubic_le ε hε.le hε1
        have := mul_le_mul_of_nonneg_right hc hσ.le
        have e : (1 - ε) ^ 2 * σ + ε * ((1 - ε) ^ 2 * σ) = (1 - ε) ^ 2 * (1 + ε) * σ := by ring
        rw [e]; linarith
      have : (1 + sigOR ΔE) / 2 + (1 + sigOR ΔE) / 2 - 1 = sigOR ΔE := by ring
      rw [this]
      have : 2 * KC * ε * ΔE ^ 2 = ε * ((1 - ε) ^ 2 * σ) := by rw [← h4]; ring
      nlinarith
  -- ZB construction at `Δ = (1-ε)√(σ/K)`
  set ΔZ := (1 - ε) * Real.sqrt (σ / KC) with hΔZ
  have hrZ : Real.sqrt (σ / KC) < δ2 := by
    rw [← Real.sqrt_sq hδ2p.le]
    exact Real.sqrt_lt_sqrt (by positivity) (by rw [div_lt_iff₀ hK]; linarith)
  have hsqZ : Real.sqrt (σ / KC) ^ 2 = σ / KC := Real.sq_sqrt (by positivity)
  have hupZ : ∀ g ∈ gainSet RZB σ, g ≤ (1 + ε) * Real.sqrt (σ / KC) := by
    intro g hg; rw [e2, ← mul_assoc]; exact hU2 σ hσ hs2 g hg
  have hlowZ : ∃ g ∈ gainSet RZB σ, ΔZ ≤ g := by
    have hΔ0 : 0 ≤ ΔZ := by rw [hΔZ]; exact mul_nonneg (by linarith) (Real.sqrt_nonneg _)
    have hΔle : ΔZ ≤ Real.sqrt (σ / KC) := by
      rw [hΔZ]; have := Real.sqrt_nonneg (σ / KC); nlinarith
    have hΔ1 : ΔZ ≤ qC / 8 := by linarith [min_le_left (qC / 8) (ε * qC / 5)]
    obtain ⟨hmem, hb⟩ := zb_upper_point ΔZ hΔ0 hΔ1
    refine ⟨_, ⟨_, _, _, _, hmem, ?_, rfl⟩, by linarith⟩
    have hsq : ΔZ ^ 2 = (1 - ε) ^ 2 * (σ / KC) := by rw [hΔZ, mul_pow, hsqZ]
    have hΔd : 5 * ΔZ / qC ≤ ε := by
      rw [div_le_iff₀ hq]; linarith [min_le_right (qC / 8) (ε * qC / 5)]
    have h4 : KC * ΔZ ^ 2 = (1 - ε) ^ 2 * σ := by rw [hsq]; field_simp
    have h5 : (1 - ε) ^ 2 * σ * (1 + ε) ≤ σ := by
      have hc := cubic_le ε hε.le hε1
      have := mul_le_mul_of_nonneg_right hc hσ.le
      have e : (1 - ε) ^ 2 * σ * (1 + ε) = (1 - ε) ^ 2 * (1 + ε) * σ := by ring
      rw [e]; linarith
    have h6 : KC * ΔZ ^ 2 * (1 + 5 * ΔZ / qC) ≤ KC * ΔZ ^ 2 * (1 + ε) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have : (1 + sigmaZB (ΔZ / (2 * qC))) / 2 + (1 + sigmaZB (ΔZ / (2 * qC))) / 2 - 1
        = sigmaZB (ΔZ / (2 * qC)) := by ring
    rw [this]
    rw [h4] at hb h6
    linarith
  obtain ⟨gE, hgE, hgE'⟩ := hlowE
  obtain ⟨gZ, hgZ, hgZ'⟩ := hlowZ
  have hbE : BddAbove (gainSet REGC σ) := ⟨_, hupE⟩
  have hbZ : BddAbove (gainSet RZB σ) := ⟨_, hupZ⟩
  refine ⟨⟨hgE'.trans (le_csSup hbE hgE), csSup_le ⟨gE, hgE⟩ hupE⟩,
    ⟨hgZ'.trans (le_csSup hbZ hgZ), csSup_le ⟨gZ, hgZ⟩ hupZ⟩, e3⟩

end InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRate
