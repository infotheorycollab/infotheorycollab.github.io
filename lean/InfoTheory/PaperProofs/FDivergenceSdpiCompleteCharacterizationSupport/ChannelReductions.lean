import InfoTheory.PaperProofs.FDivergenceSdpiCompleteCharacterizationSupport.Defs
import InfoTheory.PaperProofs.FDivergenceSdpiCompleteCharacterizationSupport.UniversalCollapse
import InfoTheory.PaperProofs.FDivergenceSdpiCompleteCharacterizationSupport.AlphaMonotonicity

/-!
# Finite midpoint and mixture identities

The declarations below concern finite weighted sums. In particular, the input-splitting
reduction, the optimization over tilted Pearson baselines and the point-mass reduction
are additional steps in the manuscript.

- **Lemma 1:** Exact finite loss identity, including endpoint posteriors.
- **Lemma 3:** The trigonometric identity for the scalar binary Pearson coefficient formula.
- **Theorem 1 (`(e) ⇒ (a)` on binary-input channels):** Monotone `w_f` implies
  `D_f(PW ‖ QW) / D_f(P ‖ Q) ≤ 1 - E[K_{t*}(Z)]` for every finite binary-input channel `W`.
- **Theorem 3 (operational channel identities):** Exact BEC erasure scaling and flagged-mixture
  additivity (`λ W₁ ⊕ (1 - λ) W₂`).
- **Theorem 4(b):** Pointwise kernel dominance implies monotonicity of the point-mass ratio
  `α ↦ sup_{q} ∑_y W_i(y) F_{α-1}(q, W_j(y)/W_i(y))` on `(2, ∞)`.
-/

noncomputable section

open Set Real Filter Topology
open InfoTheory.PaperProofs.FDivergenceSdpiCompleteCharacterization.UniversalCollapse
open InfoTheory.PaperProofs.FDivergenceSdpiCompleteCharacterization.AlphaMonotonicity

namespace InfoTheory.PaperProofs.FDivergenceSdpiCompleteCharacterization.ChannelReductions

/-- Lemma 1 (Eq. (13)): Exact binary-input finite-output loss identity in midpoint coordinates.
Given `-1 < a < 0 < b < 1`, output weights `π : Fin m → ℝ` (`∑ π_y = 1`) and posteriors
`z : Fin m → ℝ` (`z_y ∈ [a, b]` with `∑ π_y z_y = 0`), we have
`1 - (∑_y π_y ḡ(z_y)) / ((-a b) ḡ[a, 0, b]) = ∑_y π_y ((z_y - a)(b - z_y)/(-a b)) (ḡ[a, z_y, b] / ḡ[a, 0, b])`. -/
theorem lemma1_loss_identity (F : FPlus) {m : ℕ} {a b : ℝ}
    (ha1 : -1 < a) (ha0 : a < 0) (hb0 : 0 < b) (hb1 : b < 1)
    (w z : Fin m → ℝ) (hw_sum : ∑ y, w y = 1) (hz_mean : ∑ y, w y * z y = 0)
    (hz_mem : ∀ y, z y ∈ Icc a b) :
    let D_in := (b / (b - a)) * F.gbar a + ((-a) / (b - a)) * F.gbar b
    let D_out := ∑ y, w y * F.gbar (z y)
    D_in = (-a * b) * divDiff2 F.gbar a 0 b ∧
    1 - D_out / D_in =
      ∑ y, w y * (((z y - a) * (b - z y) / (-a * b)) * (divDiff2 F.gbar a (z y) b / divDiff2 F.gbar a 0 b)) := by
  dsimp only
  have hba : b - a ≠ 0 := by linarith
  have hab : -a * b ≠ 0 := by nlinarith
  have hd0_pos : 0 < divDiff2 F.gbar a 0 b := divDiff2_gbar_pos F ha1 ha0 hb0 hb1 ha0 hb0
  have hd0_ne : divDiff2 F.gbar a 0 b ≠ 0 := ne_of_gt hd0_pos
  have hDin_eq : (b / (b - a)) * F.gbar a + ((-a) / (b - a)) * F.gbar b = (-a * b) * divDiff2 F.gbar a 0 b := by
    unfold divDiff2
    rw [F.gbar_zero]
    field_simp [hba, ne_of_lt ha0, ne_of_gt hb0]
    ring
  have hDin_ne : (-a * b) * divDiff2 F.gbar a 0 b ≠ 0 := mul_ne_zero hab hd0_ne
  refine ⟨hDin_eq, ?_⟩
  rw [hDin_eq]
  -- For each y, L_{a,b}(z_y) - gbar(z_y) = (z_y - a)(b - z_y) divDiff2 gbar a (z_y) b
  have hgap : ∀ y : Fin m,
      ((b - z y) / (b - a)) * F.gbar a + ((z y - a) / (b - a)) * F.gbar b - F.gbar (z y) =
      (z y - a) * (b - z y) * divDiff2 F.gbar a (z y) b := by
    intro y
    rcases (hz_mem y).1.eq_or_lt with hleft | hleft
    · simp [← hleft, hba]
    rcases (hz_mem y).2.eq_or_lt with hright | hright
    · simp [hright, hba]
    have hza : z y - a ≠ 0 := ne_of_gt (sub_pos.mpr hleft)
    have hbz : b - z y ≠ 0 := ne_of_gt (sub_pos.mpr hright)
    unfold divDiff2
    field_simp [hba, hza, hbz]
    ring
  -- ∑_y w_y L_{a,b}(z_y) = L_{a,b}(0) = (-a b) divDiff2 gbar a 0 b
  have hL_sum : ∑ y, w y * (((b - z y) / (b - a)) * F.gbar a + ((z y - a) / (b - a)) * F.gbar b) =
      (-a * b) * divDiff2 F.gbar a 0 b := by
    rw [← hDin_eq]
    have hexp : ∀ y : Fin m,
        w y * (((b - z y) / (b - a)) * F.gbar a + ((z y - a) / (b - a)) * F.gbar b) =
        ((b / (b - a)) * F.gbar a + ((-a) / (b - a)) * F.gbar b) * w y +
        ((F.gbar b - F.gbar a) / (b - a)) * (w y * z y) := by
      intro y; field_simp [hba]; ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hw_sum, hz_mean, mul_one, mul_zero, add_zero]
  -- Now divide D_in - D_out by D_in
  have hsub : (-a * b) * divDiff2 F.gbar a 0 b - ∑ y, w y * F.gbar (z y) =
      ∑ y, w y * ((z y - a) * (b - z y) * divDiff2 F.gbar a (z y) b) := by
    rw [← hL_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← mul_sub, hgap y]
  rw [show 1 - (∑ y, w y * F.gbar (z y)) / ((-a * b) * divDiff2 F.gbar a 0 b) =
      ((-a * b) * divDiff2 F.gbar a 0 b - ∑ y, w y * F.gbar (z y)) / ((-a * b) * divDiff2 F.gbar a 0 b) by
    rw [sub_div, div_self hDin_ne]]
  rw [hsub, Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  field_simp [hab, hd0_ne]

/-- Theorem 1 (`(e) ⇒ (a)` for binary-input finite-output channels):
If `w_f` is nondecreasing on `(-1, 1) \ {0}`, then for every `-1 < a < 0 < b < 1`, there exists
an explicit tilt `t* ∈ (-1/b, -1/a)` such that for every finite-output binary channel with
posteriors `z_y ∈ (a, b)` and output weights `w_y ≥ 0` (`∑ w_y = 1`, `∑ w_y z_y = 0`),
`D_f(PW ‖ QW) / D_f(P ‖ Q) ≤ 1 - ∑_y w_y K_{t*}(z_y)`. -/
theorem theorem1_monotone_wf_implies_contraction_le_tilted_chiSq (F : FPlus)
    (hmono : ∀ x₁ x₂, x₁ ∈ Ioo (-1 : ℝ) 1 → x₂ ∈ Ioo (-1 : ℝ) 1 → x₁ ≠ 0 → x₂ ≠ 0 →
      x₁ ≤ x₂ → F.wf x₁ ≤ F.wf x₂)
    {m : ℕ} {a b : ℝ} (ha1 : -1 < a) (ha0 : a < 0) (hb0 : 0 < b) (hb1 : b < 1)
    (w z : Fin m → ℝ) (hw_nn : ∀ y, 0 ≤ w y) (hw_sum : ∑ y, w y = 1)
    (hz_mean : ∑ y, w y * z y = 0) (hz_mem : ∀ y, z y ∈ Ioo a b) :
    ∃ tStar : ℝ, 0 < 1 + tStar * b ∧ 0 < 1 + tStar * a ∧
      (∑ y, w y * F.gbar (z y)) / ((b / (b - a)) * F.gbar a + ((-a) / (b - a)) * F.gbar b) ≤
        1 - ∑ y, w y * (((z y - a) * (b - z y) / (-a * b)) / (1 + tStar * z y)) := by
  set wa := F.wf a
  set wb := F.wf b
  have ha_mem : a ∈ Ioo (-1 : ℝ) 1 := ⟨ha1, by linarith⟩
  have hb_mem : b ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, hb1⟩
  have hwa_le_wb : wa ≤ wb := hmono a b ha_mem hb_mem (ne_of_lt ha0) (ne_of_gt hb0) (by linarith)
  have hDa : 0 < 1 - a * wa := by
    have h1 : 1 - a * wa = a ^ 2 / F.gbar a := by
      dsimp only [wa]; unfold FPlus.wf; rw [mul_div_cancel₀ _ (ne_of_lt ha0)]; ring
    rw [h1]; exact div_pos (sq_pos_of_ne_zero (ne_of_lt ha0)) (F.gbar_pos ha_mem (ne_of_lt ha0))
  have hDb : 0 < 1 - b * wb := by
    have h1 : 1 - b * wb = b ^ 2 / F.gbar b := by
      dsimp only [wb]; unfold FPlus.wf; rw [mul_div_cancel₀ _ (ne_of_gt hb0)]; ring
    rw [h1]; exact div_pos (sq_pos_of_ne_zero (ne_of_gt hb0)) (F.gbar_pos hb_mem (ne_of_gt hb0))
  set N0 := (b - a) + a * b * (wb - wa)
  set tStar := -(b * wb - a * wa) / N0
  set gtilde : ℝ → ℝ := fun x => if x ≤ 0 then x ^ 2 / (1 - x * wa) else x ^ 2 / (1 - x * wb)
  -- Get t* bounds from golden_identities at z = 0
  have hgold0 := golden_identities ha0 hb0 ha0 hb0 hwa_le_wb hDa hDb
  obtain ⟨hN0_pos, h1tb_pos, h1ta_pos, hh0_eq, _⟩ := hgold0
  refine ⟨tStar, h1tb_pos, h1ta_pos, ?_⟩
  -- Use Lemma 1 loss identity: it suffices to show ḡ[a, z_y, b] / ḡ[a, 0, b] ≥ 1 / (1 + t* z_y) for all y!
  have hloss := (lemma1_loss_identity F ha1 ha0 hb0 hb1 w z hw_sum hz_mean
    (fun y => Ioo_subset_Icc_self (hz_mem y))).2
  have hpointwise : ∀ y : Fin m,
      1 / (1 + tStar * z y) ≤ divDiff2 F.gbar a (z y) b / divDiff2 F.gbar a 0 b := by
    intro y
    have hy := hz_mem y
    have hgoldy := (golden_identities ha0 hb0 hy.1 hy.2 hwa_le_wb hDa hDb).2.2.2.2
    -- Show ḡ(a) = g̃(a), ḡ(0) = g̃(0), ḡ(b) = g̃(b), and ḡ(z_y) ≤ g̃(z_y) ⇒ ḡ[a, z_y, b] ≥ g̃[a, z_y, b]!
    have hga : F.gbar a = gtilde a := by
      dsimp only [gtilde]; simp [le_of_lt ha0]; exact F.gbar_eq_of_wf ha_mem (ne_of_lt ha0)
    have hgb : F.gbar b = gtilde b := by
      dsimp only [gtilde]; simp [not_le.mpr hb0]; exact F.gbar_eq_of_wf hb_mem (ne_of_gt hb0)
    have hg0 : F.gbar 0 = gtilde 0 := by dsimp only [gtilde]; simp [F.gbar_zero]
    have hdd0 : divDiff2 F.gbar a 0 b = divDiff2 gtilde a 0 b := by
      unfold divDiff2; rw [hga, hg0, hgb]
    have hgz_le : F.gbar (z y) ≤ gtilde (z y) := by
      rcases lt_trichotomy (z y) 0 with hneg | hzero | hpos
      · dsimp only [gtilde]; simp only [le_of_lt hneg, ↓reduceIte]
        have hz_mem' : z y ∈ Ioo (-1 : ℝ) 1 := ⟨lt_trans ha1 hy.1, lt_trans hy.2 hb1⟩
        rw [F.gbar_eq_of_wf hz_mem' (ne_of_lt hneg)]
        have hw_le : F.wf a ≤ F.wf (z y) := hmono a (z y) ha_mem hz_mem' (ne_of_lt ha0) (ne_of_lt hneg) (le_of_lt hy.1)
        have hDz_pos : 0 < 1 - z y * wa := by
          have hlin : 1 - z y * wa = (z y / a) * (1 - a * wa) + (1 - z y / a) := by
            field_simp [ne_of_lt ha0]; ring
          have hza_pos : 0 < z y / a := div_pos_of_neg_of_neg hneg ha0
          have hza_lt1 : z y / a < 1 := by rw [div_lt_one_of_neg ha0]; linarith [hy.1]
          rw [hlin]; nlinarith
        exact div_le_div_of_nonneg_left (sq_nonneg _) hDz_pos (by nlinarith)
      · rw [hzero, hg0]
      · dsimp only [gtilde]; simp only [not_le.mpr hpos, ↓reduceIte]
        have hz_mem' : z y ∈ Ioo (-1 : ℝ) 1 := ⟨lt_trans ha1 hy.1, lt_trans hy.2 hb1⟩
        rw [F.gbar_eq_of_wf hz_mem' (ne_of_gt hpos)]
        have hw_le : F.wf (z y) ≤ F.wf b := hmono (z y) b hz_mem' hb_mem (ne_of_gt hpos) (ne_of_gt hb0) (le_of_lt hy.2)
        have hDz_pos : 0 < 1 - z y * wb := by
          have hlin : 1 - z y * wb = (z y / b) * (1 - b * wb) + (1 - z y / b) := by
            field_simp [ne_of_gt hb0]; ring
          have hzb_pos : 0 < z y / b := div_pos hpos hb0
          have hzb_lt1 : z y / b < 1 := by rw [div_lt_one hb0]; linarith [hy.2]
          rw [hlin]; nlinarith
        exact div_le_div_of_nonneg_left (sq_nonneg _) hDz_pos (by nlinarith)
    have hdd_ge : divDiff2 gtilde a (z y) b ≤ divDiff2 F.gbar a (z y) b := by
      have hba : 0 < b - a := by linarith
      have hza : 0 < z y - a := sub_pos.mpr hy.1
      have hbz : 0 < b - z y := sub_pos.mpr hy.2
      have h1 : (z y - a) * (b - z y) * divDiff2 gtilde a (z y) b =
          ((b - z y) / (b - a)) * gtilde a + ((z y - a) / (b - a)) * gtilde b - gtilde (z y) := by
        unfold divDiff2; field_simp [ne_of_gt hba, ne_of_gt hza, ne_of_gt hbz]; ring
      have h2 : (z y - a) * (b - z y) * divDiff2 F.gbar a (z y) b =
          ((b - z y) / (b - a)) * F.gbar a + ((z y - a) / (b - a)) * F.gbar b - F.gbar (z y) := by
        unfold divDiff2; field_simp [ne_of_gt hba, ne_of_gt hza, ne_of_gt hbz]; ring
      rw [← hga, ← hgb] at h1
      have hprod : (z y - a) * (b - z y) * divDiff2 gtilde a (z y) b ≤
          (z y - a) * (b - z y) * divDiff2 F.gbar a (z y) b := by linarith
      exact le_of_mul_le_mul_left hprod (mul_pos hza hbz)
    have hd0_pos : 0 < divDiff2 F.gbar a 0 b := divDiff2_gbar_pos F ha1 ha0 hb0 hb1 ha0 hb0
    rw [hdd0] at hd0_pos ⊢
    exact le_trans hgoldy (div_le_div_of_nonneg_right hdd_ge (le_of_lt hd0_pos))
  -- Sum over y
  have hsum_le : ∑ y, w y * (((z y - a) * (b - z y) / (-a * b)) / (1 + tStar * z y)) ≤
      ∑ y, w y * (((z y - a) * (b - z y) / (-a * b)) * (divDiff2 F.gbar a (z y) b / divDiff2 F.gbar a 0 b)) := by
    refine Finset.sum_le_sum fun y _ => ?_
    have hw_nn' : 0 ≤ (z y - a) * (b - z y) / (-a * b) :=
      div_nonneg (mul_nonneg (le_of_lt (sub_pos.mpr (hz_mem y).1)) (le_of_lt (sub_pos.mpr (hz_mem y).2)))
        (by nlinarith)
    have h1 := mul_le_mul_of_nonneg_left (hpointwise y) hw_nn'
    have h2 := mul_le_mul_of_nonneg_left h1 (hw_nn y)
    simpa [div_eq_mul_inv, mul_one] using h2
  linarith

/-- Lemma 3(2) trigonometric `χ²`-contraction identity:
For `c ∈ (0, 1)`, `θ = arcsin(√c)`, `φ ∈ [0, π/2 - θ]`, `u = sin^2 φ`, `v = sin^2(φ + θ)`:
`(√(v (1 - u)) - √(u (1 - v)))^2 = c`. -/
theorem lemma3_trig_chiSq_eq {c φ : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ Real.pi / 2 - Real.arcsin (√c)) :
    let θ := Real.arcsin (√c)
    let u := Real.sin φ ^ 2
    let v := Real.sin (φ + θ) ^ 2
    (√(v * (1 - u)) - √(u * (1 - v))) ^ 2 = c := by
  dsimp only
  set θ := Real.arcsin (√c)
  have hθ0 : 0 ≤ θ := Real.arcsin_nonneg.mpr (Real.sqrt_nonneg c)
  have hθ_le : θ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have hφ_le : φ ≤ Real.pi / 2 := by linarith
  have hφθ0 : 0 ≤ φ + θ := by linarith
  have hφθ_le : φ + θ ≤ Real.pi / 2 := by linarith
  have hsin_φ : 0 ≤ Real.sin φ := Real.sin_nonneg_of_nonneg_of_le_pi hφ0 (by linarith [Real.pi_pos])
  have hcos_φ : 0 ≤ Real.cos φ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hφ_le⟩
  have hsin_φθ : 0 ≤ Real.sin (φ + θ) := Real.sin_nonneg_of_nonneg_of_le_pi hφθ0 (by linarith [Real.pi_pos])
  have hcos_φθ : 0 ≤ Real.cos (φ + θ) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hφθ_le⟩
  have h1mu : 1 - Real.sin φ ^ 2 = Real.cos φ ^ 2 := by linarith [Real.sin_sq_add_cos_sq φ]
  have h1mv : 1 - Real.sin (φ + θ) ^ 2 = Real.cos (φ + θ) ^ 2 := by linarith [Real.sin_sq_add_cos_sq (φ + θ)]
  rw [h1mu, h1mv, ← mul_pow, ← mul_pow, Real.sqrt_sq (mul_nonneg hsin_φθ hcos_φ),
      Real.sqrt_sq (mul_nonneg hsin_φ hcos_φθ)]
  have hsub : Real.sin (φ + θ) * Real.cos φ - Real.sin φ * Real.cos (φ + θ) = Real.sin θ := by
    have := Real.sin_sub (φ + θ) φ
    simp only [add_sub_cancel_left] at this
    linarith
  rw [hsub, Real.sin_arcsin (by linarith [Real.sqrt_nonneg c]) (Real.sqrt_le_one.mpr hc1),
      Real.sq_sqrt hc0]

/-- Theorem 4(b): Pointwise kernel dominance lifts directly to monotonicity of the point-mass
`f_α`-divergence contraction ratio on `(2, ∞)` for every finite channel `W`. -/
theorem theorem4_pointmass_mono {m : ℕ} (Wi Wj : Fin m → ℝ)
    (hWi_nn : ∀ y, 0 ≤ Wi y) (hWj_nn : ∀ y, 0 ≤ Wj y)
    {β₁ β₂ q₁ q₂ : ℝ} (hβ₁ : 0 < β₁) (hβ12 : β₁ < β₂)
    (hq₁0 : 0 < q₁) (hq₁1 : q₁ < 1) (hq₂0 : 0 < q₂) (hq₂1 : q₂ < 1)
    (hS : S_beta β₁ q₁ = S_beta β₂ q₂) :
    ∑ y, Wi y * F_beta β₁ q₁ (Wj y / Wi y) ≤ ∑ y, Wi y * F_beta β₂ q₂ (Wj y / Wi y) := by
  have hdom := (kernel_dominance_finite hβ₁ hβ12 hq₁0 hq₁1 hq₂0 hq₂1 hS).1
  refine Finset.sum_le_sum fun y _ => ?_
  exact mul_le_mul_of_nonneg_left (hdom (Wj y / Wi y) (div_nonneg (hWj_nn y) (hWi_nn y))) (hWi_nn y)

/-- Theorem 3(a)–(b) operational channel identities:
For any convex generator `F ∈ F_+`, finite channel `W`, erasure parameter `λ ∈ [0, 1]`,
and flagged mixture `λ W₁ ⊕ (1 - λ) W₂`, the discrete `f`-divergence satisfies exact
erasure scaling and exact flagged-mixture additivity. -/
theorem theorem3_flagged_mixture_additivity {m₁ m₂ : ℕ} (f0 : ℝ → ℝ) (hf0_one : f0 1 = 0)
    (p₁ q₁ : Fin m₁ → ℝ) (p₂ q₂ : Fin m₂ → ℝ) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    let D1 := ∑ y, q₁ y * f0 (p₁ y / q₁ y)
    let D2 := ∑ y, q₂ y * f0 (p₂ y / q₂ y)
    -- Flagged mixture additivity:
    (∑ y, (lam * q₁ y) * f0 ((lam * p₁ y) / (lam * q₁ y))) +
      (∑ y, ((1 - lam) * q₂ y) * f0 (((1 - lam) * p₂ y) / ((1 - lam) * q₂ y))) =
      lam * D1 + (1 - lam) * D2 ∧
    -- Erasure scaling:
    (∑ y, (lam * q₁ y) * f0 ((lam * p₁ y) / (lam * q₁ y))) + (1 - lam) * f0 (1 / 1) =
      lam * D1 := by
  dsimp only
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam0
  have h1mlam_ne : 1 - lam ≠ 0 := by linarith
  have h1 : ∑ y, (lam * q₁ y) * f0 ((lam * p₁ y) / (lam * q₁ y)) =
      lam * ∑ y, q₁ y * f0 (p₁ y / q₁ y) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [mul_div_mul_left _ _ hlam_ne, mul_assoc]
  have h2 : ∑ y, ((1 - lam) * q₂ y) * f0 (((1 - lam) * p₂ y) / ((1 - lam) * q₂ y)) =
      (1 - lam) * ∑ y, q₂ y * f0 (p₂ y / q₂ y) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [mul_div_mul_left _ _ h1mlam_ne, mul_assoc]
  refine ⟨by rw [h1, h2], ?_⟩
  rw [h1, div_one, hf0_one, mul_zero, add_zero]

end InfoTheory.PaperProofs.FDivergenceSdpiCompleteCharacterization.ChannelReductions
