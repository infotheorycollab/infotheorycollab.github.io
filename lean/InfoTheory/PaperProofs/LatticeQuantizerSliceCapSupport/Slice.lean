import InfoTheory.PaperProofs.LatticeQuantizerSliceCapSupport.Comparison

/-! Lemma 3(2), and the one-dimensional cores of Lemma 2 and Theorem 1.

The density `a` on `[0, h₀]` is the law of `|u · X|`; its `(d-1)`-th root `g` is concave. -/

open Set MeasureTheory intervalIntegral

namespace InfoTheory.PaperProofs.LatticeQuantizerSliceCap

noncomputable section

/-- Variant of `integral_trunc` for an integrable (not necessarily continuous) profile. -/
theorem integral_trunc' {s B : ℝ} (h0s : 0 ≤ s) (hsB : s ≤ B) (f F : ℝ → ℝ)
    (hF : IntervalIntegrable F volume 0 s) (hfF : ∀ t ∈ Icc 0 s, f t = F t)
    (hf0 : ∀ t ∈ Ioc s B, f t = 0) :
    IntervalIntegrable f volume 0 B ∧ ∫ t in (0 : ℝ)..B, f t = ∫ t in (0 : ℝ)..s, F t := by
  have hI1' : IntervalIntegrable f volume 0 s := by
    apply hF.congr_ae
    rw [uIoc_of_le h0s]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (hfF t (Ioc_subset_Icc_self ht)).symm
  have hI2 : IntervalIntegrable f volume s B := by
    apply (intervalIntegrable_const (c := (0 : ℝ))).congr_ae
    rw [uIoc_of_le hsB]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (hf0 t ht).symm
  refine ⟨hI1'.trans hI2, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hI1' hI2]
  have h1 : ∫ t in (0 : ℝ)..s, f t = ∫ t in (0 : ℝ)..s, F t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le h0s] at ht
    exact hfF t ht
  have h2 : ∫ t in s..B, f t = 0 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ)) ?_]
    · simp
    · filter_upwards with t ht
      rw [uIoc_of_le hsB] at ht
      exact hf0 t ht
  rw [h1, h2, add_zero]

/-- The `m`-th root of `cmp d r h` on `[0, h]` is affine. -/
theorem cmp_root (d : ℕ) (hd : 2 ≤ d) {r h : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (hh : 0 < h) :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∀ t ∈ Icc 0 h,
      cmp d r h t = (κ + (-(κ * (1 - r) / h)) * t) ^ (d - 1) ∧
      0 ≤ κ + (-(κ * (1 - r) / h)) * t := by
  have hm : d - 1 ≠ 0 := by omega
  have hI := Ik_pos d 0 hr
  set C : ℝ := (h * Ik d 0 r)⁻¹ with hC
  have hC0 : 0 ≤ C := by positivity
  refine ⟨C ^ (((d - 1 : ℕ) : ℝ)⁻¹), by positivity, fun t ht => ?_⟩
  have haff : C ^ (((d - 1 : ℕ) : ℝ)⁻¹) + (-(C ^ (((d - 1 : ℕ) : ℝ)⁻¹) * (1 - r) / h)) * t =
      C ^ (((d - 1 : ℕ) : ℝ)⁻¹) * (1 - (1 - r) * (t / h)) := by
    field_simp; ring
  have hbase : 0 ≤ 1 - (1 - r) * (t / h) :=
    coneBase_nonneg hr ⟨div_nonneg ht.1 hh.le, (div_le_one hh).mpr ht.2⟩
  rw [haff]
  refine ⟨?_, mul_nonneg (by positivity) hbase⟩
  rw [mul_pow, Real.rpow_inv_natCast_pow hC0 hm, cmp, if_pos ht.2, coneW, hC]
  field_simp

/-- A sharper two-crossing pattern when the positivity set lies in `[a, c]`. -/
theorem twoCrossing_pointwise_le {a b c : ℝ} (hac : a ≤ c) (D : ℝ → ℝ)
    (hconn : OrdConnected {t ∈ Icc a b | 0 < D t})
    (hS : ∀ t ∈ Icc a b, 0 < D t → t ≤ c) :
    ∃ t₁ t₂ : ℝ, t₁ ≤ t₂ ∧ t₂ ≤ c ∧ ∀ t ∈ Icc a b, (t - t₁) * (t - t₂) * D t ≤ 0 := by
  set S := {t ∈ Icc a b | 0 < D t} with hSdef
  rcases S.eq_empty_or_nonempty with hE | hne
  · refine ⟨a, a, le_rfl, hac, fun t ht => ?_⟩
    have hD : D t ≤ 0 := by
      by_contra h
      have : t ∈ S := ⟨ht, lt_of_not_ge h⟩
      simp [hE] at this
    nlinarith [sq_nonneg (t - a)]
  · have hbb : BddBelow S := ⟨a, fun t ht => ht.1.1⟩
    have hba : BddAbove S := ⟨b, fun t ht => ht.1.2⟩
    have hIS : sInf S ≤ sSup S := (csInf_le hbb hne.some_mem).trans (le_csSup hba hne.some_mem)
    refine ⟨sInf S, sSup S, hIS, csSup_le hne (fun t ht => hS t ht.1 ht.2), fun t ht => ?_⟩
    by_cases htS : t ∈ S
    · have h1 : sInf S ≤ t := csInf_le hbb htS
      have h2 : t ≤ sSup S := le_csSup hba htS
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)) htS.2.le
    · have hD : D t ≤ 0 := by
        by_contra h
        exact htS ⟨ht, lt_of_not_ge h⟩
      have hout : t ≤ sInf S ∨ sSup S ≤ t := by
        by_contra h
        push Not at h
        obtain ⟨s₁, hs₁, hs₁t⟩ := exists_lt_of_csInf_lt hne h.1
        obtain ⟨s₂, hs₂, hts₂⟩ := exists_lt_of_lt_csSup hne h.2
        exact htS (hconn.out hs₁ hs₂ ⟨hs₁t.le, hts₂.le⟩)
      have : 0 ≤ (t - sInf S) * (t - sSup S) := by
        rcases hout with h | h
        · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
        · exact mul_nonneg (by linarith) (by linarith)
      exact mul_nonpos_of_nonneg_of_nonpos this hD

/-- Strict comparison: if the first density vanishes on `(H, B]` while the second is continuous and
positive on `(H, B)`, the second-moment inequality is strict. -/
theorem comparison_sq_lt {H B : ℝ} (hH : 0 ≤ H) (hHB : H < B) {m : ℕ} (hm : m ≠ 0)
    (a a₀ g ℓ : ℝ → ℝ) (hg : ConcaveOn ℝ (Icc 0 H) g) (hg0 : ∀ t ∈ Icc 0 H, 0 ≤ g t)
    (ha : ∀ t ∈ Icc 0 H, a t = g t ^ m) (hzero : ∀ t ∈ Ioc H B, a t = 0)
    (hℓ : ConvexOn ℝ (Icc 0 B) ℓ) (hℓ0 : ∀ t ∈ Icc 0 B, 0 ≤ ℓ t)
    (ha₀ : ∀ t ∈ Icc 0 B, a₀ t = ℓ t ^ m)
    (ha₀c : ContinuousOn a₀ (Icc H B)) (ha₀p : ∀ t ∈ Ioo H B, 0 < a₀ t)
    (hia : IntervalIntegrable a volume 0 B) (hia₀ : IntervalIntegrable a₀ volume 0 B)
    (hmass : ∫ t in (0 : ℝ)..B, a t = ∫ t in (0 : ℝ)..B, a₀ t)
    (hmean : ∫ t in (0 : ℝ)..B, t * a t = ∫ t in (0 : ℝ)..B, t * a₀ t) :
    ∫ t in (0 : ℝ)..B, t ^ 2 * a t < ∫ t in (0 : ℝ)..B, t ^ 2 * a₀ t := by
  have hB : 0 ≤ B := hH.trans hHB.le
  have ha₀nn : ∀ t ∈ Icc 0 B, 0 ≤ a₀ t := fun t ht => by rw [ha₀ t ht]; exact pow_nonneg (hℓ0 t ht) _
  have hout : ∀ t ∈ Icc 0 B, H < t → a t ≤ a₀ t := fun t ht hHt => by
    rw [hzero t ⟨hHt, ht.2⟩]; exact ha₀nn t ht
  set D : ℝ → ℝ := fun t => a t - a₀ t with hDdef
  have hD : IntervalIntegrable D volume 0 B := hia.sub hia₀
  have hconn := signSet_ordConnected hHB.le hm a a₀ g ℓ hg hg0 ha hout hℓ hℓ0 ha₀
  have hS : ∀ t ∈ Icc 0 B, 0 < D t → t ≤ H := fun t ht hpos => by
    by_contra h
    have := hout t ht (lt_of_not_ge h)
    simp only [hDdef] at hpos
    linarith
  obtain ⟨t₁, t₂, h12, h2H, hpt⟩ := twoCrossing_pointwise_le hH D hconn hS
  set k : ℝ → ℝ := fun t => (t - t₁) * (t - t₂) * D t with hk
  have hpoly : ContinuousOn (fun t : ℝ => (t - t₁) * (t - t₂)) (uIcc 0 B) := by fun_prop
  have hki : IntervalIntegrable k volume 0 B := by
    have := hD.continuousOn_mul hpoly
    simpa only [hk] using this
  have hki1 : IntervalIntegrable k volume 0 H := hki.mono_set (by
    rw [uIcc_of_le hH, uIcc_of_le hB]; exact Icc_subset_Icc le_rfl hHB.le)
  have hki2 : IntervalIntegrable k volume H B := hki.mono_set (by
    rw [uIcc_of_le hHB.le, uIcc_of_le hB]; exact Icc_subset_Icc hH le_rfl)
  have hneg1 : ∫ t in (0 : ℝ)..H, k t ≤ 0 := by
    have := intervalIntegral.integral_nonneg (μ := volume) hH
      (f := fun t => -k t) (fun t ht => by
        have := hpt t ⟨ht.1, ht.2.trans hHB.le⟩
        simp only [hk]; linarith)
    rw [intervalIntegral.integral_neg] at this; linarith
  have hneg2 : ∫ t in H..B, k t < 0 := by
    set k' : ℝ → ℝ := fun t => (t - t₁) * (t - t₂) * a₀ t with hk'
    have hcongr : ∫ t in H..B, k t = -∫ t in H..B, k' t := by
      rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr_ae
      filter_upwards with t ht
      rw [uIoc_of_le hHB.le] at ht
      simp only [hk, hk', hDdef, hzero t ht]; ring
    rw [hcongr, neg_lt_zero]
    have hk'c : ContinuousOn k' (Icc H B) := by
      simp only [hk']; exact (by fun_prop : ContinuousOn (fun t : ℝ => (t - t₁) * (t - t₂)) _).mul ha₀c
    apply intervalIntegral.intervalIntegral_pos_of_pos_on
      ((hk'c.mono (by rw [uIcc_of_le hHB.le])).intervalIntegrable) _ hHB
    intro t ht
    simp only [hk']
    apply mul_pos (mul_pos (by linarith [ht.1]) (by linarith [ht.1])) (ha₀p t ht)
  have htot : ∫ t in (0 : ℝ)..B, k t < 0 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hki1 hki2]; linarith
  -- expand `k`
  have hc1 : ContinuousOn (fun t : ℝ => t) (uIcc 0 B) := continuousOn_id
  have hc2 : ContinuousOn (fun t : ℝ => t ^ 2) (uIcc 0 B) := by fun_prop
  have hmass' : ∫ t in (0 : ℝ)..B, D t = 0 := by
    simp only [hDdef]; rw [intervalIntegral.integral_sub hia hia₀, hmass, sub_self]
  have hmean' : ∫ t in (0 : ℝ)..B, t * D t = 0 := by
    have he : (fun t => t * D t) = fun t => t * a t - t * a₀ t := by funext t; simp only [hDdef]; ring
    rw [he, intervalIntegral.integral_sub (hia.continuousOn_mul hc1) (hia₀.continuousOn_mul hc1),
      hmean, sub_self]
  have h0 : IntervalIntegrable (fun t => t * D t) volume 0 B := hD.continuousOn_mul hc1
  have h2 : IntervalIntegrable (fun t => t ^ 2 * D t) volume 0 B := hD.continuousOn_mul hc2
  have he : k = fun t => (t ^ 2 * D t - (t₁ + t₂) * (t * D t)) + (t₁ * t₂) * D t := by
    funext t; simp only [hk]; ring
  rw [he, intervalIntegral.integral_add (h2.sub (h0.const_mul _)) (hD.const_mul _),
    intervalIntegral.integral_sub h2 (h0.const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hmean', hmass'] at htot
  have he2 : (fun t => t ^ 2 * D t) = fun t => t ^ 2 * a t - t ^ 2 * a₀ t := by
    funext t; simp only [hDdef]; ring
  rw [he2, intervalIntegral.integral_sub (hia.continuousOn_mul hc2) (hia₀.continuousOn_mul hc2)]
    at htot
  linarith

/-- Lemma 3(2): `Φ_d` is strictly decreasing on `[0, 1]` for every `d ≥ 2`. -/
theorem Phi_strictAntiOn (d : ℕ) (hd : 2 ≤ d) : StrictAntiOn (Phi d) (Icc 0 1) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hm : d - 1 ≠ 0 := by omega
  have hm1 := m1_strictMonoOn d hd hr₁ hr₂ hlt
  have hp1 := m1_pos d hr₁
  have hp2 := m1_pos d hr₂
  set s := m1 d r₁ / m1 d r₂ with hs
  have hs0 : 0 < s := div_pos hp1 hp2
  have hs1 : s < 1 := (div_lt_one hp2).mpr hm1
  obtain ⟨κ₂, hκ₂, hroot₂⟩ := cmp_root d hd hr₂ hs0
  obtain ⟨κ₁, hκ₁, hroot₁⟩ := cmp_root d hd hr₁ one_pos
  have hmom₂ (k : ℕ) := cmp_moment d k hr₂ hs0 hs1.le
  have hmom₁ (k : ℕ) := cmp_moment d k hr₁ one_pos le_rfl
  have hia : IntervalIntegrable (cmp d r₂ s) volume 0 1 := by simpa using (hmom₂ 0).1
  have hia₀ : IntervalIntegrable (cmp d r₁ 1) volume 0 1 := by simpa using (hmom₁ 0).1
  have hmass : ∫ t in (0 : ℝ)..1, cmp d r₂ s t = ∫ t in (0 : ℝ)..1, cmp d r₁ 1 t := by
    have h2 := (hmom₂ 0).2
    have h1 := (hmom₁ 0).2
    simp only [pow_zero, one_mul] at h2 h1
    rw [h2, h1, div_self (Ik_pos d 0 hr₂).ne', div_self (Ik_pos d 0 hr₁).ne']
  have hmean : ∫ t in (0 : ℝ)..1, t * cmp d r₂ s t = ∫ t in (0 : ℝ)..1, t * cmp d r₁ 1 t := by
    have h2 := (hmom₂ 1).2
    have h1 := (hmom₁ 1).2
    simp only [pow_one, one_mul] at h2 h1
    rw [h2, h1]
    change s * m1 d r₂ = m1 d r₁
    rw [hs]; field_simp
  have hc₁ : ContinuousOn (cmp d r₁ 1) (Icc s 1) := by
    have : ContinuousOn (fun t => coneW d r₁ (t / 1) / (1 * Ik d 0 r₁)) (Icc s 1) := by
      unfold coneW; fun_prop
    exact this.congr (fun t ht => by simp [cmp, ht.2])
  have hpos₁ : ∀ t ∈ Ioo s 1, 0 < cmp d r₁ 1 t := fun t ht => by
    rw [cmp, if_pos ht.2.le, div_one]
    exact div_pos (pow_pos (coneBase_pos hr₁ (hs0.le.trans ht.1.le) ht.2) _)
      (by simpa using Ik_pos d 0 hr₁)
  have hlt2 := comparison_sq_lt hs0.le hs1 hm (cmp d r₂ s) (cmp d r₁ 1)
    (fun t => κ₂ + (-(κ₂ * (1 - r₂) / s)) * t) (fun t => κ₁ + (-(κ₁ * (1 - r₁) / 1)) * t)
    (affine_concaveOn (convex_Icc 0 s) _ _) (fun t ht => (hroot₂ t ht).2)
    (fun t ht => (hroot₂ t ht).1) (fun t ht => by simp [cmp, not_le.mpr ht.1])
    (affine_convexOn (convex_Icc 0 1) _ _) (fun t ht => (hroot₁ t ht).2)
    (fun t ht => (hroot₁ t ht).1) hc₁ hpos₁ hia hia₀ hmass hmean
  have h2 := (hmom₂ 2).2
  have h1 := (hmom₁ 2).2
  rw [h2, h1] at hlt2
  change s ^ 2 * m2 d r₂ < 1 ^ 2 * m2 d r₁ at hlt2
  rw [Phi, Phi, hs] at *
  rw [one_pow, one_mul, div_pow] at hlt2
  rw [div_lt_div_iff₀ (pow_pos hp2 2) (pow_pos hp1 2)]
  have hq : 0 < m1 d r₂ ^ 2 := pow_pos hp2 2
  rw [div_mul_eq_mul_div, div_lt_iff₀ hq] at hlt2
  linarith

/-- The mean of a density on `[0, h₀]` with nonincreasing profile is at most `h₀ / 2`; the second
moment is at most `h₀² / 3`. -/
theorem antitone_moments {h₀ : ℝ} (hh₀ : 0 < h₀) (a : ℝ → ℝ) (hanti : AntitoneOn a (Icc 0 h₀))
    (hia : IntervalIntegrable a volume 0 h₀) (hmass : ∫ t in (0 : ℝ)..h₀, a t = 1) (k : ℕ) (hk : 1 ≤ k) :
    ∫ t in (0 : ℝ)..h₀, t ^ k * a t ≤ h₀ ^ k / ((k : ℝ) + 1) := by
  set D : ℝ → ℝ := fun t => 1 / h₀ - a t with hD
  have hDi : IntervalIntegrable D volume 0 h₀ := intervalIntegrable_const.sub hia
  have hmassD : ∫ t in (0 : ℝ)..h₀, D t = 0 := by
    simp only [hD]
    rw [intervalIntegral.integral_sub intervalIntegrable_const hia, hmass]
    simp [hh₀.ne']
  have hup : ∀ t ∈ Icc (0 : ℝ) h₀, ∀ t' ∈ Icc (0 : ℝ) h₀, t < t' → 0 < D t → 0 < D t' := by
    intro t ht t' ht' hlt hDt
    simp only [hD] at hDt ⊢
    linarith [hanti ht ht' hlt.le]
  obtain ⟨t₀, ht₀, hneg, hpos⟩ := exists_crossing_of_upClosed hh₀.le D hup
  have hφ : MonotoneOn (fun t : ℝ => t ^ k) (Icc 0 h₀) := fun x hx y _ hxy =>
    pow_le_pow_left₀ hx.1 hxy k
  have hc : ContinuousOn (fun t : ℝ => t ^ k) (uIcc 0 h₀) := by fun_prop
  have := singleCrossing_nonneg hh₀.le D (fun t => t ^ k) t₀ hDi (hDi.continuousOn_mul hc)
    hmassD hφ ht₀ hneg hpos
  have he : (fun t => t ^ k * D t) = fun t => (1 / h₀) * t ^ k - t ^ k * a t := by
    funext t; simp only [hD]; ring
  rw [he, intervalIntegral.integral_sub ((continuous_pow k).intervalIntegrable _ _ |>.const_mul _)
    (hia.continuousOn_mul hc), intervalIntegral.integral_const_mul, integral_pow] at this
  have hk' : ((k : ℝ) + 1) ≠ 0 := by positivity
  have : 1 / h₀ * ((h₀ ^ (k + 1) - 0 ^ (k + 1)) / ((k : ℝ) + 1)) = h₀ ^ k / ((k : ℝ) + 1) := by
    rw [zero_pow (by omega), sub_zero, pow_succ]; field_simp
  linarith

/-- Lemma 2, one-dimensional core. -/
theorem uncond_density (d : ℕ) (hd : 2 ≤ d) {h₀ : ℝ} (hh₀ : 0 < h₀) (a g : ℝ → ℝ)
    (hg : ConcaveOn ℝ (Icc 0 h₀) g) (hg0 : ∀ t ∈ Icc 0 h₀, 0 ≤ g t)
    (ha : ∀ t ∈ Icc 0 h₀, a t = g t ^ (d - 1)) (hia : IntervalIntegrable a volume 0 h₀)
    (hmass : ∫ t in (0 : ℝ)..h₀, a t = 1) :
    ∫ t in (0 : ℝ)..h₀, t ^ 2 * a t ≤
      2 * ((d : ℝ) + 1) / ((d : ℝ) + 2) * (∫ t in (0 : ℝ)..h₀, t * a t) ^ 2 := by
  have hm : d - 1 ≠ 0 := by omega
  have hd1 : 1 ≤ d := by omega
  have ha0 : ∀ t ∈ Icc 0 h₀, 0 ≤ a t := fun t ht => by rw [ha t ht]; exact pow_nonneg (hg0 t ht) _
  have hc1 : ContinuousOn (fun t : ℝ => t) (uIcc 0 h₀) := continuousOn_id
  have hc2 : ContinuousOn (fun t : ℝ => t ^ 2) (uIcc 0 h₀) := by fun_prop
  set μ := ∫ t in (0 : ℝ)..h₀, t * a t with hμ
  have hμ0 : 0 ≤ μ := intervalIntegral.integral_nonneg hh₀.le
    (fun t ht => mul_nonneg ht.1 (ha0 t ht))
  rcases eq_or_lt_of_le hμ0 with hμz | hμp
  · -- zero mean forces zero second moment
    have hle : ∫ t in (0 : ℝ)..h₀, t ^ 2 * a t ≤ ∫ t in (0 : ℝ)..h₀, h₀ * (t * a t) := by
      apply intervalIntegral.integral_mono_on hh₀.le (hia.continuousOn_mul hc2)
        ((hia.continuousOn_mul hc1).const_mul _)
      intro t ht
      have h1 := mul_le_mul_of_nonneg_right ht.2 (mul_nonneg ht.1 (ha0 t ht))
      have h2 : t ^ 2 * a t = t * (t * a t) := by ring
      rw [h2]; exact h1
    rw [intervalIntegral.integral_const_mul, ← hμ, ← hμz, mul_zero] at hle
    rw [← hμz]; simpa using hle
  · set M := ((d : ℝ) + 1) * μ with hM
    have hMp : 0 < M := by positivity
    set B := max h₀ M with hB
    set a' : ℝ → ℝ := fun t => if t ≤ h₀ then a t else 0 with ha'
    have hmom (k : ℕ) := cmp_moment d k (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
      hMp (le_max_right h₀ M)
    have ha'i (k : ℕ) := integral_trunc' hh₀.le (le_max_left h₀ M) (fun t => t ^ k * a' t)
      (fun t => t ^ k * a t) (hia.continuousOn_mul (by fun_prop : ContinuousOn (fun t : ℝ => t ^ k) _))
      (fun t ht => by simp [ha', ht.2]) (fun t ht => by simp [ha', not_le.mpr ht.1])
    -- the root of the comparator
    have hI := Ik_pos d 0 (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
    set C : ℝ := (M * Ik d 0 0)⁻¹ with hC
    have hC0 : 0 ≤ C := by positivity
    set κ := C ^ (((d - 1 : ℕ) : ℝ)⁻¹) with hκ
    have hκ0 : 0 ≤ κ := by positivity
    set ℓ : ℝ → ℝ := fun t => κ * max (1 + (-1 / M) * t) 0 with hℓ
    have hℓc : ConvexOn ℝ (Icc 0 B) ℓ := by
      have h := ((affine_convexOn (convex_Icc 0 B) 1 (-1 / M)).sup
        (convexOn_const (0 : ℝ) (convex_Icc 0 B))).smul hκ0
      convert h using 1
    have hℓ0 : ∀ t ∈ Icc 0 B, 0 ≤ ℓ t := fun t _ => mul_nonneg hκ0 (le_max_right _ _)
    have hroot : ∀ t ∈ Icc 0 B, cmp d 0 M t = ℓ t ^ (d - 1) := by
      intro t ht
      by_cases htM : t ≤ M
      · have hle : 1 + (-1 / M) * t = 1 - t / M := by ring
        have hnn : 0 ≤ 1 - t / M := sub_nonneg.mpr ((div_le_one hMp).mpr htM)
        have hmx : max (1 + (-1 / M) * t) 0 = 1 - (1 - 0) * (t / M) := by
          rw [hle, max_eq_left hnn]; ring
        simp only [hℓ, hmx]
        rw [mul_pow, hκ, Real.rpow_inv_natCast_pow hC0 hm, cmp, if_pos htM, coneW, hC]
        field_simp
      · have hmx : max (1 + (-1 / M) * t) 0 = 0 := by
          apply max_eq_right
          have : 1 < t / M := (one_lt_div hMp).mpr (lt_of_not_ge htM)
          have h' : 1 + (-1 / M) * t = 1 - t / M := by ring
          linarith
        simp only [hℓ, hmx, mul_zero, zero_pow hm, cmp, if_neg htM]
    have hia' : IntervalIntegrable a' volume 0 B := by simpa using (ha'i 0).1
    have hia₀ : IntervalIntegrable (cmp d 0 M) volume 0 B := by simpa using (hmom 0).1
    have hmass' : ∫ t in (0 : ℝ)..B, a' t = ∫ t in (0 : ℝ)..B, cmp d 0 M t := by
      have h1 := (ha'i 0).2
      have h2 := (hmom 0).2
      simp only [pow_zero, one_mul] at h1 h2
      rw [h1, h2, hmass, div_self hI.ne']
    have hmean' : ∫ t in (0 : ℝ)..B, t * a' t = ∫ t in (0 : ℝ)..B, t * cmp d 0 M t := by
      have h1 := (ha'i 1).2
      have h2 := (hmom 1).2
      simp only [pow_one] at h1 h2
      rw [h1, h2]
      change μ = M * m1 d 0
      rw [m1_zero d hd1, hM]; field_simp
    have hcmp := comparison_sq_le hh₀.le (le_max_left h₀ M) hm a' (cmp d 0 M) g ℓ hg hg0
      (fun t ht => by simp [ha', ht.2, ha t ht])
      (fun t ht hlt => by
        simp only [ha', if_neg (not_le.mpr hlt)]
        rw [hroot t ht]; exact pow_nonneg (hℓ0 t ht) _)
      hℓc hℓ0 hroot hia' hia₀ hmass' hmean'
    rw [(ha'i 2).2, (hmom 2).2] at hcmp
    change _ ≤ M ^ 2 * m2 d 0 at hcmp
    rw [m2_zero d hd1, hM] at hcmp
    have : ((d : ℝ) + 1) ^ 2 * μ ^ 2 * (2 / (((d : ℝ) + 1) * ((d : ℝ) + 2))) =
        2 * ((d : ℝ) + 1) / ((d : ℝ) + 2) * μ ^ 2 := by
      field_simp
    rw [mul_pow, this] at hcmp
    exact hcmp

/-- Theorem 1, one-dimensional core: a density on `[0, h₀]` with concave `(d-1)`-th root and
nonincreasing profile, of second moment at least `g₀`, has mean at least `h m_{1,d}(r)` whenever
`h ≥ h₀` and `h² m_{2,d}(r) ≤ g₀`. -/
theorem slice_density (d : ℕ) (hd : 2 ≤ d) {h₀ h : ℝ} (hh₀ : 0 < h₀) (hh : h₀ ≤ h)
    (a g : ℝ → ℝ) (hg : ConcaveOn ℝ (Icc 0 h₀) g) (hg0 : ∀ t ∈ Icc 0 h₀, 0 ≤ g t)
    (ha : ∀ t ∈ Icc 0 h₀, a t = g t ^ (d - 1)) (hanti : AntitoneOn a (Icc 0 h₀))
    (hia : IntervalIntegrable a volume 0 h₀) (hmass : ∫ t in (0 : ℝ)..h₀, a t = 1)
    {g₀ r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (hg₀ : h ^ 2 * m2 d r ≤ g₀)
    (hE2 : g₀ ≤ ∫ t in (0 : ℝ)..h₀, t ^ 2 * a t) :
    h * m1 d r ≤ ∫ t in (0 : ℝ)..h₀, t * a t := by
  have hm : d - 1 ≠ 0 := by omega
  have hd1 : 1 ≤ d := by omega
  have hhp : 0 < h := hh₀.trans_le hh
  have ha0 : ∀ t ∈ Icc 0 h₀, 0 ≤ a t := fun t ht => by rw [ha t ht]; exact pow_nonneg (hg0 t ht) _
  set μ := ∫ t in (0 : ℝ)..h₀, t * a t with hμ
  have hμ0 : 0 ≤ μ := intervalIntegral.integral_nonneg hh₀.le
    (fun t ht => mul_nonneg ht.1 (ha0 t ht))
  have hhalf : μ ≤ h₀ / 2 := by
    have := antitone_moments hh₀ a hanti hia hmass 1 le_rfl
    simp only [pow_one] at this
    rw [hμ]; norm_num at this ⊢; linarith
  have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hmono2 := m2_strictMonoOn d hd
  have hmono1 := m1_strictMonoOn d hd
  by_cases hcase : μ ≤ h / ((d : ℝ) + 1)
  · have hL2 := uncond_density d hd hh₀ a g hg hg0 ha hia hmass
    rw [← hμ] at hL2
    have hr0 : h ^ 2 * m2 d 0 ≤ h ^ 2 * m2 d r :=
      mul_le_mul_of_nonneg_left (hmono2.monotoneOn h0mem hr hr.1) (sq_nonneg h)
    rw [m2_zero d hd1] at hr0
    have hchain : h ^ 2 * (2 / (((d : ℝ) + 1) * ((d : ℝ) + 2))) ≤
        2 * ((d : ℝ) + 1) / ((d : ℝ) + 2) * μ ^ 2 := by linarith
    have hμh : h ≤ ((d : ℝ) + 1) * μ := by
      have h1 : h ^ 2 ≤ (((d : ℝ) + 1) * μ) ^ 2 := by
        have hpos : (0 : ℝ) < 2 / (((d : ℝ) + 1) * ((d : ℝ) + 2)) := by positivity
        have : (((d : ℝ) + 1) * μ) ^ 2 * (2 / (((d : ℝ) + 1) * ((d : ℝ) + 2))) =
            2 * ((d : ℝ) + 1) / ((d : ℝ) + 2) * μ ^ 2 := by field_simp
        nlinarith
      exact (pow_le_pow_iff_left₀ hhp.le (by positivity) two_ne_zero).mp h1
    have hμeq : h * m1 d 0 ≤ μ := by
      rw [m1_zero d hd1]
      have : h * (1 / ((d : ℝ) + 1)) = h / ((d : ℝ) + 1) := by ring
      rw [this, div_le_iff₀ (by positivity)]; linarith
    -- `r` must be zero
    have hrr : h ^ 2 * m2 d r ≤ h ^ 2 * m2 d 0 := by
      rw [m2_zero d hd1]
      have hμ' : μ = h / ((d : ℝ) + 1) := le_antisymm hcase (by
        rw [div_le_iff₀ (by positivity)]; linarith)
      have : 2 * ((d : ℝ) + 1) / ((d : ℝ) + 2) * μ ^ 2 =
          h ^ 2 * (2 / (((d : ℝ) + 1) * ((d : ℝ) + 2))) := by rw [hμ']; field_simp
      linarith
    have hm2le : m2 d r ≤ m2 d 0 := le_of_mul_le_mul_left hrr (by positivity)
    have hr_le : r ≤ 0 := (hmono2.le_iff_le hr h0mem).mp hm2le
    have hrz : r = 0 := le_antisymm hr_le hr.1
    rw [hrz]; exact hμeq
  · push Not at hcase
    -- choose `r̃` with `h m₁(r̃) = μ`
    have hlo : m1 d 0 ≤ μ / h := by
      rw [m1_zero d hd1, le_div_iff₀ hhp]
      have : 1 / ((d : ℝ) + 1) * h = h / ((d : ℝ) + 1) := by ring
      linarith
    have hhi : μ / h ≤ m1 d 1 := by
      rw [m1_one, div_le_iff₀ hhp]; linarith
    obtain ⟨r', hr', hm1r'⟩ := intermediate_value_Icc zero_le_one (m1_continuousOn d) ⟨hlo, hhi⟩
    obtain ⟨κ, hκ, hroot⟩ := cmp_root d hd hr' hhp
    have hmom (k : ℕ) := cmp_moment d k hr' hhp le_rfl
    set a' : ℝ → ℝ := fun t => if t ≤ h₀ then a t else 0 with ha'
    have ha'i (k : ℕ) := integral_trunc' hh₀.le hh (fun t => t ^ k * a' t)
      (fun t => t ^ k * a t) (hia.continuousOn_mul (by fun_prop : ContinuousOn (fun t : ℝ => t ^ k) _))
      (fun t ht => by simp [ha', ht.2]) (fun t ht => by simp [ha', not_le.mpr ht.1])
    have hia' : IntervalIntegrable a' volume 0 h := by simpa using (ha'i 0).1
    have hia₀ : IntervalIntegrable (cmp d r' h) volume 0 h := by simpa using (hmom 0).1
    have hmass' : ∫ t in (0 : ℝ)..h, a' t = ∫ t in (0 : ℝ)..h, cmp d r' h t := by
      have h1 := (ha'i 0).2
      have h2 := (hmom 0).2
      simp only [pow_zero, one_mul] at h1 h2
      rw [h1, h2, hmass, div_self (Ik_pos d 0 hr').ne']
    have hmean' : ∫ t in (0 : ℝ)..h, t * a' t = ∫ t in (0 : ℝ)..h, t * cmp d r' h t := by
      have h1 := (ha'i 1).2
      have h2 := (hmom 1).2
      simp only [pow_one] at h1 h2
      rw [h1, h2]
      change μ = h * m1 d r'
      rw [hm1r']; field_simp
    have hcmp := comparison_sq_le hh₀.le hh hm a' (cmp d r' h) g
      (fun t => κ + (-(κ * (1 - r') / h)) * t) hg hg0
      (fun t ht => by simp [ha', ht.2, ha t ht])
      (fun t ht hlt => by
        simp only [ha', if_neg (not_le.mpr hlt)]
        rw [(hroot t ht).1]; exact pow_nonneg (hroot t ht).2 _)
      (affine_convexOn (convex_Icc 0 h) _ _) (fun t ht => (hroot t ht).2)
      (fun t ht => (hroot t ht).1) hia' hia₀ hmass' hmean'
    rw [(ha'i 2).2, (hmom 2).2] at hcmp
    change _ ≤ h ^ 2 * m2 d r' at hcmp
    have hm2 : m2 d r ≤ m2 d r' :=
      le_of_mul_le_mul_left (show h ^ 2 * m2 d r ≤ h ^ 2 * m2 d r' by linarith) (by positivity)
    have hrr : r ≤ r' := (hmono2.le_iff_le hr hr').mp hm2
    have hm1 : m1 d r ≤ m1 d r' := hmono1.monotoneOn hr hr' hrr
    have : h * m1 d r' = μ := by rw [hm1r']; field_simp
    nlinarith

end

end InfoTheory.PaperProofs.LatticeQuantizerSliceCap
