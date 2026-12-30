import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.Prop1
import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.Theorem2Upper

/-!
# Theorem 2 (lower bound, both bounds, exponent) and Corollary 1(c)

* `asym_lower`: `G_d(σ) ≥ (1 - ε) A_d (1 - k) √(ln 2 σ)` for all small `σ > 0`.
* `theorem2`: both bounds of Theorem 2 for all small `σ`.
* `theorem2_exponent`: `ln G_d(σ) / ln σ → 1/2` as `σ ↓ 0`.
* `cor1c`: `G_d(0) = 0`.
-/

namespace InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRate

open Real Finset Filter Topology

lemma ind_nonneg (a b : Bool) : 0 ≤ ind a b := by unfold ind; split_ifs <;> norm_num

lemma MDCode.dist1_nonneg {n K1 K2 : ℕ} (C : MDCode n K1 K2) : 0 ≤ C.dist1 :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (by positivity) (ind_nonneg _ _)) (Nat.cast_nonneg n)

lemma MDCode.dist2_nonneg {n K1 K2 : ℕ} (C : MDCode n K1 K2) : 0 ≤ C.dist2 :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (by positivity) (ind_nonneg _ _)) (Nat.cast_nonneg n)

/-- Side distortions of points of the region are nonnegative. -/
lemma region_D_nonneg (t : ℝ × ℝ × ℝ × ℝ × ℝ) (ht : t ∈ MDRegion) :
    0 ≤ t.2.2.2.1 ∧ 0 ≤ t.2.2.2.2 := by
  have hcl : IsClosed {t : ℝ × ℝ × ℝ × ℝ × ℝ | 0 ≤ t.2.2.2.1 ∧ 0 ≤ t.2.2.2.2} :=
    (isClosed_le continuous_const
      (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))).inter
      (isClosed_le continuous_const
        (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))))
  refine closure_minimal (fun s hs => ?_) hcl ht
  have key : ∀ ε > 0, -ε ≤ s.2.2.2.1 ∧ -ε ≤ s.2.2.2.2 := by
    intro ε hε
    obtain ⟨N0, hN⟩ := hs ε hε
    obtain ⟨K1, K2, C, -, -, -, h1, h2⟩ := hN N0 le_rfl
    exact ⟨by linarith [C.dist1_nonneg], by linarith [C.dist2_nonneg]⟩
  constructor
  · by_contra h; push_neg at h
    linarith [(key (-s.2.2.2.1 / 2) (by linarith)).1]
  · by_contra h; push_neg at h
    linarith [(key (-s.2.2.2.2 / 2) (by linarith)).2]

lemma gd_bdd (d σ : ℝ) : BddAbove {g | ∃ R1 R2 D1 D2 : ℝ, (R1, R2, d, D1, D2) ∈ MDRegion ∧
    R1 + R2 ≤ 1 - InfoTheory.binaryEntropy d + σ ∧ g = Dstar d - (D1 + D2) / 2} := by
  refine ⟨Dstar d, ?_⟩
  rintro g ⟨R1, R2, D1, D2, hmem, -, rfl⟩
  have := region_D_nonneg _ hmem
  simp only at this
  linarith [this.1, this.2]

lemma gd_ge (d σ R1 R2 D1 D2 : ℝ) (hmem : (R1, R2, d, D1, D2) ∈ MDRegion)
    (hR : R1 + R2 ≤ 1 - InfoTheory.binaryEntropy d + σ) : Dstar d - (D1 + D2) / 2 ≤ Gd d σ :=
  le_csSup (gd_bdd d σ) ⟨R1, R2, D1, D2, hmem, hR, rfl⟩

/-- **Theorem 2, lower bound** (given the cited Zhang–Berger inner bound):
`G_d(σ) ≥ (1 - ε) A_d (1 - k) √(ln 2 · σ)` for all `σ ∈ (0, σ₀)`. -/
theorem asym_lower (hZB : ZBInnerBound) (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1 / 2) (ε : ℝ)
    (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ σ0 > 0, ∀ σ, 0 < σ → σ < σ0 →
      (1 - ε) * Ad d * (1 - kC) * Real.sqrt (Real.log 2 * σ) ≤ Gd d σ := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set r := min (ε / 10) (1 / 16) with hr
  have hr0 : 0 < r := lt_min (by positivity) (by norm_num)
  have hr1 : r ≤ ε / 10 := min_le_left _ _
  have hr2 : r ≤ 1 / 16 := min_le_right _ _
  refine ⟨4 * r ^ 2 / Real.log 2, by positivity, fun σ hσ hσ0 => ?_⟩
  set w := Real.sqrt (Real.log 2 * σ) with hw
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  have hwsq : w ^ 2 = Real.log 2 * σ := Real.sq_sqrt (by positivity)
  have hw2 : w < 2 * r := by
    have h1 : Real.log 2 * σ < (2 * r) ^ 2 := by
      have := (lt_div_iff₀ hl).mp hσ0; nlinarith
    rw [hw]
    calc Real.sqrt (Real.log 2 * σ) < Real.sqrt ((2 * r) ^ 2) := Real.sqrt_lt_sqrt (by positivity) h1
      _ = 2 * r := Real.sqrt_sq (by positivity)
  set u := (1 - ε) / 2 * w with hu
  have hu0 : 0 ≤ u := by rw [hu]; have : 0 ≤ 1 - ε := by linarith
                         positivity
  have hur : u ≤ r := by
    rw [hu]
    have : (1 - ε) / 2 * w ≤ 1 / 2 * w := mul_le_mul_of_nonneg_right (by linarith) hw0
    linarith
  have hu1 : u ≤ 1 / 16 := hur.trans hr2
  have hpt := zb_point hZB d u hd0 hd1 hu0 hu1
  have hsig := sigmaZB_le u hu0 hu1
  have hsσ : sigmaZB u ≤ σ := by
    have h4 : 4 * u ^ 2 = (1 - ε) ^ 2 * (Real.log 2 * σ) := by rw [hu, ← hwsq]; ring
    have h10 : 10 * u ≤ ε := by linarith
    have hfac : (1 - ε) ^ 2 * (1 + ε) ≤ 1 := by
      have e : (1 - ε) ^ 2 * (1 + ε) = 1 - ε - ε ^ 2 * (1 - ε) := by ring
      have : 0 ≤ ε ^ 2 * (1 - ε) := mul_nonneg (sq_nonneg _) (by linarith)
      linarith
    have : 4 * u ^ 2 * (1 + 10 * u) ≤ Real.log 2 * σ := by
      rw [h4]
      have h0 : 0 ≤ Real.log 2 * σ := by positivity
      have : (1 - ε) ^ 2 * (1 + 10 * u) ≤ (1 - ε) ^ 2 * (1 + ε) :=
        mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      nlinarith
    have := hsig.trans this
    exact le_of_mul_le_mul_left this hl
  have hge := gd_ge d σ _ _ _ _ hpt (by linarith)
  have e : Dstar d - (DZB d u + DZB d u) / 2 = (1 - ε) * Ad d * (1 - kC) * w := by
    unfold DZB qC; rw [hu]; ring
  rw [e] at hge
  exact hge

/-- **Theorem 2** (given the cited inputs): for every `ε ∈ (0,1)` and all small `σ > 0`,
`(1-ε) A_d (1-k) √(ln 2 σ) ≤ G_d(σ) ≤ (1+ε) √((κ ln 2/8) σ ln(1/σ))`. -/
theorem theorem2 (hC : LowerEnvelopeAttained) (hZB : ZBInnerBound) (d : ℝ) (hd0 : 0 ≤ d)
    (hd1 : d < 1 / 2) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ σ0 > 0, ∀ σ, 0 < σ → σ < σ0 →
      (1 - ε) * Ad d * (1 - kC) * Real.sqrt (Real.log 2 * σ) ≤ Gd d σ ∧
      Gd d σ ≤ (1 + ε) * Real.sqrt (kappaC * Real.log 2 / 8 * (σ * Real.log (1 / σ))) := by
  obtain ⟨σ1, hσ1, h1⟩ := asym_lower hZB d hd0 hd1 ε hε hε1
  obtain ⟨σ2, hσ2, h2⟩ := asym_upper hC d hd0 hd1 ε hε
  exact ⟨min σ1 σ2, lt_min hσ1 hσ2, fun σ hσ hσ' =>
    ⟨h1 σ hσ (lt_of_lt_of_le hσ' (min_le_left _ _)), h2 σ hσ (lt_of_lt_of_le hσ' (min_le_right _ _))⟩⟩

/-- **Theorem 2, exponent:** `ln G_d(σ) / ln σ → 1/2` as `σ ↓ 0`. -/
theorem theorem2_exponent (hC : LowerEnvelopeAttained) (hZB : ZBInnerBound) (d : ℝ)
    (hd0 : 0 ≤ d) (hd1 : d < 1 / 2) :
    Tendsto (fun σ => Real.log (Gd d σ) / Real.log σ) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hA : 0 < Ad d := by unfold Ad; linarith
  have hk : 0 < 1 - kC := by linarith [kC_bounds.2]
  have hκ := kappaC_pos
  obtain ⟨σ0, hσ0, hb⟩ := theorem2 hC hZB d hd0 hd1 (1 / 2) (by norm_num) (by norm_num)
  set a := (1 - 1 / 2) * Ad d * (1 - kC) * Real.sqrt (Real.log 2) with ha
  set b := (1 + 1 / 2) * Real.sqrt (kappaC * Real.log 2 / 8) with hb'
  have ha0 : 0 < a := by rw [ha]; have := Real.sqrt_pos.mpr hl; positivity
  have hb0 : 0 < b := by rw [hb']; have := Real.sqrt_pos.mpr (by positivity : 0 < kappaC * Real.log 2 / 8)
                         positivity
  -- `L = ln(1/σ) → ∞`
  have hL : Tendsto (fun σ : ℝ => -Real.log σ) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have hLinv : Tendsto (fun σ : ℝ => (-Real.log σ)⁻¹) (𝓝[>] 0) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hL
  have hlogL : Tendsto (fun σ : ℝ => Real.log (-Real.log σ) / (-Real.log σ)) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hL
    refine this.congr fun σ => ?_
    simp
  have hup : Tendsto (fun σ : ℝ => 1 / 2 - Real.log a * (-Real.log σ)⁻¹) (𝓝[>] 0) (𝓝 (1 / 2)) := by
    have := (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub (hLinv.const_mul (Real.log a))
    simpa using this
  have hlo : Tendsto (fun σ : ℝ => 1 / 2 - Real.log b * (-Real.log σ)⁻¹
      - 1 / 2 * (Real.log (-Real.log σ) / (-Real.log σ))) (𝓝[>] 0) (𝓝 (1 / 2)) := by
    have := ((tendsto_const_nhds (x := (1 / 2 : ℝ))).sub (hLinv.const_mul (Real.log b))).sub
      (hlogL.const_mul (1 / 2))
    simpa using this
  have hev : ∀ᶠ σ in 𝓝[>] (0 : ℝ), σ ∈ Set.Ioo 0 (min σ0 (1 / 2)) :=
    Ioo_mem_nhdsGT (lt_min hσ0 (by norm_num))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup ?_ ?_
  · filter_upwards [hev] with σ hσ
    obtain ⟨hσp, hσlt⟩ := hσ
    have hσ1 : σ < 1 / 2 := lt_of_lt_of_le hσlt (min_le_right _ _)
    have hlogσ : Real.log σ < 0 := Real.log_neg hσp (by linarith)
    set L := -Real.log σ with hLdef
    have hL0 : 0 < L := by linarith
    have hLl : Real.log (1 / σ) = L := by rw [one_div, Real.log_inv]
    obtain ⟨hlow, hhigh⟩ := hb σ hσp (lt_of_lt_of_le hσlt (min_le_left _ _))
    have hG0 : 0 < Gd d σ := lt_of_lt_of_le (by
      have : 0 < Real.sqrt (Real.log 2 * σ) := Real.sqrt_pos.mpr (by positivity)
      positivity) hlow
    have hbnd : Gd d σ ≤ b * Real.sqrt σ * Real.sqrt L := by
      rw [hLl] at hhigh
      rw [hb', show (1 + 1 / 2) * Real.sqrt (kappaC * Real.log 2 / 8) * Real.sqrt σ * Real.sqrt L
        = (1 + 1 / 2) * Real.sqrt (kappaC * Real.log 2 / 8 * (σ * L)) by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hσp.le]; ring]
      exact hhigh
    have hlog := Real.log_le_log hG0 hbnd
    rw [Real.log_mul (by positivity) (Real.sqrt_pos.mpr hL0).ne',
      Real.log_mul hb0.ne' (Real.sqrt_pos.mpr hσp).ne', Real.log_sqrt hσp.le,
      Real.log_sqrt hL0.le] at hlog
    rw [le_div_iff_of_neg hlogσ]
    have e : (1 / 2 - Real.log b * L⁻¹ - 1 / 2 * (Real.log L / L)) * Real.log σ
        = -(1 / 2 * L) + Real.log b + 1 / 2 * Real.log L := by
      rw [show Real.log σ = -L by rw [hLdef]; ring]; field_simp; ring
    rw [e, show Real.log σ = -L by rw [hLdef]; ring] at *
    linarith
  · filter_upwards [hev] with σ hσ
    obtain ⟨hσp, hσlt⟩ := hσ
    have hσ1 : σ < 1 / 2 := lt_of_lt_of_le hσlt (min_le_right _ _)
    have hlogσ : Real.log σ < 0 := Real.log_neg hσp (by linarith)
    obtain ⟨hlow, -⟩ := hb σ hσp (lt_of_lt_of_le hσlt (min_le_left _ _))
    have hlow' : a * Real.sqrt σ ≤ Gd d σ := by
      rw [ha, mul_assoc _ (Real.sqrt (Real.log 2)), ← Real.sqrt_mul hl.le]; exact hlow
    have hlog := Real.log_le_log (by have := Real.sqrt_pos.mpr hσp; positivity) hlow'
    rw [Real.log_mul ha0.ne' (Real.sqrt_pos.mpr hσp).ne', Real.log_sqrt hσp.le] at hlog
    rw [div_le_iff_of_neg hlogσ]
    have e : (1 / 2 - Real.log a * (-Real.log σ)⁻¹) * Real.log σ = Real.log σ / 2 + Real.log a := by
      have : Real.log σ ≠ 0 := hlogσ.ne
      field_simp; ring
    rw [e]
    linarith

/-- **Corollary 1(c)** (given the cited inputs): `G_d(0) = 0`. -/
theorem cor1c (hC : LowerEnvelopeAttained) (hZB : ZBInnerBound) (d : ℝ) (hd0 : 0 ≤ d)
    (hd1 : d < 1 / 2) : Gd d 0 = 0 := by
  refine le_antisymm (cor1c_le hC d hd0 hd1) ?_
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpt := zb_point hZB d 0 hd0 hd1 le_rfl (by norm_num)
  have hs := sigmaZB_le 0 le_rfl (by norm_num)
  have hs0 : sigmaZB 0 ≤ 0 := by
    have : Real.log 2 * sigmaZB 0 ≤ Real.log 2 * 0 := by simpa using hs
    exact le_of_mul_le_mul_left this hl
  have hge := gd_ge d 0 _ _ _ _ hpt (by linarith)
  have e : Dstar d - (DZB d 0 + DZB d 0) / 2 = 0 := by unfold DZB; ring
  rw [e] at hge
  exact hge

end InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRate
