import Mathlib

/-! Sign-change comparisons on an interval.

Two elementary facts drive every moment comparison in the paper:

* `twoCrossing_sq_le`: if `D` has zero mass and zero first moment on `[a, b]` and its positivity set is
  order-connected, then its second moment is nonpositive;
* `singleCrossing_nonneg`: if `D` has zero mass and changes sign once, from nonpositive to nonnegative,
  then it integrates every monotone function to a nonnegative number. -/

open Set MeasureTheory intervalIntegral

namespace InfoTheory.PaperProofs.LatticeQuantizerSliceCap

/-- Pointwise sign pattern behind the two-crossing comparison. -/
theorem twoCrossing_pointwise {a b : ℝ} (D : ℝ → ℝ)
    (hconn : OrdConnected {t ∈ Icc a b | 0 < D t}) :
    ∃ t₁ t₂ : ℝ, ∀ t ∈ Icc a b, (t - t₁) * (t - t₂) * D t ≤ 0 := by
  set S := {t ∈ Icc a b | 0 < D t} with hS
  rcases S.eq_empty_or_nonempty with hE | hne
  · refine ⟨0, 0, fun t ht => ?_⟩
    have hD : D t ≤ 0 := by
      by_contra h
      have : t ∈ S := ⟨ht, lt_of_not_ge h⟩
      simp [hE] at this
    nlinarith [sq_nonneg t]
  · have hbdd_below : BddBelow S := ⟨a, fun t ht => ht.1.1⟩
    have hbdd_above : BddAbove S := ⟨b, fun t ht => ht.1.2⟩
    refine ⟨sInf S, sSup S, fun t ht => ?_⟩
    by_cases htS : t ∈ S
    · have h1 : sInf S ≤ t := csInf_le hbdd_below htS
      have h2 : t ≤ sSup S := le_csSup hbdd_above htS
      have hD : 0 < D t := htS.2
      have : (t - sInf S) * (t - sSup S) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      exact mul_nonpos_of_nonpos_of_nonneg this hD.le
    · have hD : D t ≤ 0 := by
        by_contra h
        exact htS ⟨ht, lt_of_not_ge h⟩
      have hIS : sInf S ≤ sSup S := (csInf_le hbdd_below hne.some_mem).trans (le_csSup hbdd_above hne.some_mem)
      have hout : t ≤ sInf S ∨ sSup S ≤ t := by
        by_contra h
        push Not at h
        obtain ⟨s₁, hs₁, hs₁t⟩ := exists_lt_of_csInf_lt hne h.1
        obtain ⟨s₂, hs₂, hts₂⟩ := exists_lt_of_lt_csSup hne h.2
        exact htS (hconn.out hs₁ hs₂ ⟨hs₁t.le, hts₂.le⟩)
      have : 0 ≤ (t - sInf S) * (t - sSup S) := by
        rcases hout with h | h
        · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [hIS])
        · exact mul_nonneg (by linarith [hIS]) (by linarith)
      exact mul_nonpos_of_nonneg_of_nonpos this hD

/-- Two-crossing comparison: zero mass, zero first moment and an order-connected positivity set give a
nonpositive second moment. -/
theorem twoCrossing_sq_le {a b : ℝ} (hab : a ≤ b) (D : ℝ → ℝ)
    (h₀ : IntervalIntegrable D volume a b)
    (h₁ : IntervalIntegrable (fun t => t * D t) volume a b)
    (h₂ : IntervalIntegrable (fun t => t ^ 2 * D t) volume a b)
    (hmass : ∫ t in a..b, D t = 0) (hmean : ∫ t in a..b, t * D t = 0)
    (hconn : OrdConnected {t ∈ Icc a b | 0 < D t}) :
    ∫ t in a..b, t ^ 2 * D t ≤ 0 := by
  obtain ⟨t₁, t₂, hpt⟩ := twoCrossing_pointwise D hconn
  have hle : ∫ t in a..b, (t - t₁) * (t - t₂) * D t ≤ 0 := by
    have := intervalIntegral.integral_nonneg (μ := volume) hab
      (f := fun t => -((t - t₁) * (t - t₂) * D t)) (fun t ht => by linarith [hpt t ht])
    rw [intervalIntegral.integral_neg] at this
    linarith
  have he : (fun t => (t - t₁) * (t - t₂) * D t) =
      fun t => (t ^ 2 * D t - (t₁ + t₂) * (t * D t)) + (t₁ * t₂) * D t := by
    funext t; ring
  rw [he, intervalIntegral.integral_add (h₂.sub (h₁.const_mul _)) (h₀.const_mul _),
    intervalIntegral.integral_sub h₂ (h₁.const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hmean, hmass] at hle
  linarith

/-- Single-crossing comparison: if `D` has zero mass and is nonpositive before `t₀` and nonnegative after
it, then `D` integrates every monotone function to a nonnegative value. -/
theorem singleCrossing_nonneg {a b : ℝ} (hab : a ≤ b) (D φ : ℝ → ℝ) (t₀ : ℝ)
    (h₀ : IntervalIntegrable D volume a b)
    (hφ : IntervalIntegrable (fun t => φ t * D t) volume a b)
    (hmass : ∫ t in a..b, D t = 0) (hmono : MonotoneOn φ (Icc a b)) (ht₀ : t₀ ∈ Icc a b)
    (hneg : ∀ t ∈ Icc a b, t < t₀ → D t ≤ 0) (hpos : ∀ t ∈ Icc a b, t₀ < t → 0 ≤ D t) :
    0 ≤ ∫ t in a..b, φ t * D t := by
  have hpt : ∀ t ∈ Icc a b, 0 ≤ (φ t - φ t₀) * D t := by
    intro t ht
    rcases lt_trichotomy t t₀ with h | h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hmono ht ht₀ h.le]) (hneg t ht h)
    · simp [h]
    · exact mul_nonneg (by linarith [hmono ht₀ ht h.le]) (hpos t ht h)
  have hle := intervalIntegral.integral_nonneg (μ := volume) hab hpt
  have he : (fun t => (φ t - φ t₀) * D t) = fun t => φ t * D t - φ t₀ * D t := by
    funext t; ring
  rw [he, intervalIntegral.integral_sub hφ (h₀.const_mul _), intervalIntegral.integral_const_mul,
    hmass] at hle
  linarith

/-- Strict single-crossing comparison for continuous data: if moreover `φ` is strictly monotone, `D` is
continuous and not identically zero on `[a, b]`, the integral is positive. -/
theorem singleCrossing_pos {a b : ℝ} (hab : a < b) (D φ : ℝ → ℝ) (t₀ : ℝ)
    (hD : ContinuousOn D (Icc a b)) (hφc : ContinuousOn φ (Icc a b))
    (hmass : ∫ t in a..b, D t = 0) (hmono : StrictMonoOn φ (Icc a b)) (ht₀ : t₀ ∈ Icc a b)
    (hneg : ∀ t ∈ Icc a b, t < t₀ → D t ≤ 0) (hpos : ∀ t ∈ Icc a b, t₀ < t → 0 ≤ D t)
    (hne : ∃ t ∈ Icc a b, D t ≠ 0) :
    0 < ∫ t in a..b, φ t * D t := by
  have h₀ : IntervalIntegrable D volume a b :=
    (hD.mono (by rw [uIcc_of_le hab.le])).intervalIntegrable
  have hφ : IntervalIntegrable (fun t => φ t * D t) volume a b :=
    ((hφc.mul hD).mono (by rw [uIcc_of_le hab.le])).intervalIntegrable
  set g : ℝ → ℝ := fun t => (φ t - φ t₀) * D t with hg
  have hpt : ∀ t ∈ Icc a b, 0 ≤ g t := by
    intro t ht
    rcases lt_trichotomy t t₀ with h | h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hmono ht ht₀ h]) (hneg t ht h)
    · simp [g, h]
    · exact mul_nonneg (by linarith [hmono ht₀ ht h]) (hpos t ht h)
  have hgc : ContinuousOn g (Icc a b) := (hφc.sub continuousOn_const).mul hD
  -- a point where `g` is positive
  obtain ⟨s, hs, hDs⟩ := hne
  have hgpos : ∃ u ∈ Icc a b, 0 < g u := by
    by_cases hst : s = t₀
    · -- move slightly away from `t₀` using continuity of `D`
      by_contra hcon
      push Not at hcon
      have hzero : ∀ u ∈ Icc a b, u ≠ t₀ → D u = 0 := by
        intro u hu hut
        have hgu : g u = 0 := le_antisymm (hcon u hu) (hpt u hu)
        rcases mul_eq_zero.mp hgu with h | h
        · exact absurd (hmono.injOn hu ht₀ (by linarith)) hut
        · exact h
      -- `D t₀` is a limit of zeros
      apply hDs
      rw [hst]
      have hcl : t₀ ∈ closure (Icc a b \ {t₀}) := by
        rcases eq_or_lt_of_le ht₀.1 with h | h
        · -- t₀ = a, approach from the right
          have : Ioc t₀ b ⊆ Icc a b \ {t₀} := fun u hu =>
            ⟨⟨by linarith [hu.1], hu.2⟩, fun h' => by simp at h'; linarith [hu.1]⟩
          apply closure_mono this
          rw [closure_Ioc (by linarith)]
          exact ⟨le_rfl, ht₀.2⟩
        · have : Ico a t₀ ⊆ Icc a b \ {t₀} := fun u hu =>
            ⟨⟨hu.1, by linarith [hu.2, ht₀.2]⟩, fun h' => by simp at h'; linarith [hu.2]⟩
          apply closure_mono this
          rw [closure_Ico (by linarith)]
          exact ⟨ht₀.1, le_rfl⟩
      have hcont : ContinuousWithinAt D (Icc a b \ {t₀}) t₀ :=
        (hD t₀ ht₀).mono sdiff_subset
      have := hcont.mem_closure_image hcl
      have himg : D '' (Icc a b \ {t₀}) ⊆ {0} := by
        rintro _ ⟨u, hu, rfl⟩
        exact hzero u hu.1 hu.2
      have := closure_mono himg this
      simpa using this
    · refine ⟨s, hs, lt_of_le_of_ne (hpt s hs) ?_⟩
      intro h0
      rcases mul_eq_zero.mp h0.symm with h | h
      · exact hst (hmono.injOn hs ht₀ (by linarith))
      · exact hDs h
  obtain ⟨u, hu, hgu⟩ := hgpos
  have hint : 0 < ∫ t in a..b, g t := by
    have hgi : IntervalIntegrable g volume a b :=
      (hgc.mono (by rw [uIcc_of_le hab.le])).intervalIntegrable
    rw [intervalIntegral.integral_of_le hab.le]
    have hcont' : ContinuousOn g (Icc a b) := hgc
    -- positivity on a small neighbourhood of `u`
    obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, ∀ v ∈ Icc a b, |v - u| < ε → g u / 2 < g v := by
      have := (hcont' u hu)
      rw [Metric.continuousWithinAt_iff] at this
      obtain ⟨δ, hδ, hδ'⟩ := this (g u / 2) (by linarith)
      refine ⟨δ, hδ, fun v hv hvu => ?_⟩
      have := hδ' hv (by rw [Real.dist_eq]; exact hvu)
      rw [Real.dist_eq] at this
      linarith [abs_lt.mp this]
    set I : Set ℝ := Ioo (max a (u - ε)) (min b (u + ε))
    have hIsub : I ⊆ Ioc a b := fun v hv =>
      ⟨lt_of_le_of_lt (le_max_left _ _) hv.1, (hv.2.trans_le (min_le_left _ _)).le⟩
    have hIne : (volume I) ≠ 0 := by
      rw [Real.volume_Ioo]
      apply ne_of_gt
      apply ENNReal.ofReal_pos.mpr
      have h1 : max a (u - ε) < min b (u + ε) := by
        rw [max_lt_iff, lt_min_iff, lt_min_iff]
        refine ⟨⟨hab, by linarith [hu.1]⟩, by linarith [hu.2], by linarith⟩
      linarith
    have hsupp : 0 < volume (Function.support g ∩ Ioc a b) := by
      apply lt_of_lt_of_le (pos_iff_ne_zero.mpr hIne)
      apply measure_mono
      intro v hv
      refine ⟨?_, hIsub hv⟩
      have hvI : v ∈ Icc a b := Ioc_subset_Icc_self (hIsub hv)
      have : |v - u| < ε := by
        rw [abs_lt]; constructor
        · linarith [hv.1, le_max_right a (u - ε)]
        · linarith [hv.2, min_le_right b (u + ε)]
      have := hball v hvI this
      exact ne_of_gt (by linarith)
    have hnn : 0 ≤ᵐ[volume.restrict (Ioc a b)] g := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      exact hpt v (Ioc_subset_Icc_self hv)
    have hgi' : IntegrableOn g (Ioc a b) volume := (hgi.def'.mono_set (by
      rw [uIoc_of_le hab.le]))
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg_ae hnn hgi']
    rwa [Measure.restrict_apply' measurableSet_Ioc]
  have he : (fun t => g t) = fun t => φ t * D t - φ t₀ * D t := by
    funext t; simp only [g]; ring
  rw [he, intervalIntegral.integral_sub hφ (h₀.const_mul _), intervalIntegral.integral_const_mul,
    hmass] at hint
  linarith

end InfoTheory.PaperProofs.LatticeQuantizerSliceCap
