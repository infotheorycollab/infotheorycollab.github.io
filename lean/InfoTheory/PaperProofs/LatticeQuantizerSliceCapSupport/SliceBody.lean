import InfoTheory.PaperProofs.LatticeQuantizerSliceCapSupport.CitedInputs
import InfoTheory.PaperProofs.LatticeQuantizerSliceCapSupport.Slice

/-! Lemma 2 and Theorem 1 for centrally symmetric convex bodies, and the directional moment
lower bound `K_d(h; g)` of Corollary 1.  The section density comes from the cited
`BrunnSlices`. -/

open Set MeasureTheory intervalIntegral Real
open scoped InnerProductSpace

namespace InfoTheory.PaperProofs.LatticeQuantizerSliceCap

noncomputable section

variable {d : ℕ}

theorem integral_symm_even {h : ℝ} (hh : 0 ≤ h) (f : ℝ → ℝ) (hf : ∀ t, f (-t) = f t)
    (hi : IntervalIntegrable f volume (-h) h) :
    ∫ t in (-h)..h, f t = 2 * ∫ t in (0 : ℝ)..h, f t := by
  have h0 : (0 : ℝ) ∈ uIcc (-h) h := Set.mem_uIcc.mpr (Or.inl ⟨by linarith, hh⟩)
  have h1 : IntervalIntegrable f volume (-h) 0 :=
    hi.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc h0)
  have h2 : IntervalIntegrable f volume 0 h :=
    hi.mono_set (Set.uIcc_subset_uIcc h0 Set.right_mem_uIcc)
  rw [← integral_add_adjacent_intervals h1 h2]
  have : ∫ t in (-h)..0, f t = ∫ t in (0 : ℝ)..h, f t := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := h) f
    simp only [hf, neg_zero] at this
    exact this.symm
  rw [this]
  ring

/-- The one-dimensional law of `|⟪u, X⟫|` for `X` uniform on a symmetric convex body of
volume `1`: its density `a = g^{d-1}` on `[0, h₀]` with `g` concave, and `a` nonincreasing. -/
theorem body_slice_density (hB : BrunnSlices) (hd : 2 ≤ d) {K : Set (Sp d)} (hK : IsCompact K)
    (hconv : Convex ℝ K) (hsymm : ∀ x ∈ K, -x ∈ K) (hvol : volume K = 1) {u : Sp d}
    (hu : ‖u‖ = 1) :
    ∃ h₀ : ℝ, ∃ a g : ℝ → ℝ, 0 < h₀ ∧ (∀ x ∈ K, |⟪u, x⟫_ℝ| ≤ h₀) ∧
      (∀ h : ℝ, (∀ x ∈ K, |⟪u, x⟫_ℝ| ≤ h) → h₀ ≤ h) ∧
      ConcaveOn ℝ (Icc 0 h₀) g ∧ (∀ t ∈ Icc 0 h₀, 0 ≤ g t) ∧
      (∀ t ∈ Icc 0 h₀, a t = g t ^ (d - 1)) ∧ AntitoneOn a (Icc 0 h₀) ∧
      IntervalIntegrable a volume 0 h₀ ∧ ∫ t in (0 : ℝ)..h₀, a t = 1 ∧
      ∫ t in (0 : ℝ)..h₀, t * a t = ∫ x in K, |⟪u, x⟫_ℝ| ∧
      ∫ t in (0 : ℝ)..h₀, t ^ 2 * a t = ∫ x in K, ⟪u, x⟫_ℝ ^ 2 := by
  have hne : K.Nonempty := nonempty_of_measure_ne_zero (by rw [hvol]; exact one_ne_zero)
  obtain ⟨g, hgc, hg0, hgev, hint, hφ⟩ := hB d hd K hK hconv hsymm hne u hu
  set H := supportFn K u with hH
  have hcont : Continuous fun x : Sp d => ⟪u, x⟫_ℝ := continuous_const.inner continuous_id
  have hbdd : BddAbove ((fun x => ⟪u, x⟫_ℝ) '' K) := (hK.image hcont).bddAbove
  have hle : ∀ x ∈ K, ⟪u, x⟫_ℝ ≤ H := fun x hx => le_csSup hbdd ⟨x, hx, rfl⟩
  have habs : ∀ x ∈ K, |⟪u, x⟫_ℝ| ≤ H := fun x hx => by
    have := hle (-x) (hsymm x hx)
    rw [inner_neg_right] at this
    exact abs_le.mpr ⟨by linarith, hle x hx⟩
  have hmin : ∀ h : ℝ, (∀ x ∈ K, |⟪u, x⟫_ℝ| ≤ h) → H ≤ h := fun h hb =>
    csSup_le (hne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact (le_abs_self _).trans (hb x hx))
  have hmass := hφ (fun _ => 1) continuous_const
  simp only [one_mul] at hmass
  rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, hvol, ENNReal.toReal_one] at hmass
  obtain ⟨x₀, hx₀⟩ := hne
  have hH0 : 0 ≤ H := (abs_nonneg _).trans (habs x₀ hx₀)
  have hHp : 0 < H := by
    rcases eq_or_lt_of_le hH0 with h | h
    · rw [← h, neg_zero, intervalIntegral.integral_same] at hmass
      exact absurd hmass one_ne_zero
    · exact h
  have hd1 : d - 1 ≠ 0 := by omega
  set c : ℝ := (2 : ℝ) ^ (((d - 1 : ℕ) : ℝ)⁻¹) with hc
  have hc0 : 0 ≤ c := by positivity
  have hcpow : c ^ (d - 1) = 2 := Real.rpow_inv_natCast_pow (by norm_num) hd1
  have hsub : Icc 0 H ⊆ Icc (-H) H := Icc_subset_Icc (by linarith) le_rfl
  refine ⟨H, fun t => 2 * g t ^ (d - 1), fun t => c • g t, hHp, habs, hmin,
    (hgc.subset hsub (convex_Icc 0 H)).smul hc0, fun t _ => mul_nonneg hc0 (hg0 t),
    fun t _ => by
      show 2 * g t ^ (d - 1) = (c • g t) ^ (d - 1)
      rw [smul_eq_mul, mul_pow, hcpow], ?_, ?_, ?_, ?_, ?_⟩
  · -- `g` is nonincreasing on `[0, H]` by concavity and evenness
    have hganti : ∀ s ∈ Icc 0 H, ∀ t ∈ Icc 0 H, s ≤ t → g t ≤ g s := by
      intro s hs t ht hst
      rcases eq_or_lt_of_le (hs.1.trans hst) with ht0 | ht0
      · have : s = t := le_antisymm hst (ht0 ▸ hs.1)
        rw [this]
      have key := hgc.2 (show -t ∈ Icc (-H) H from ⟨by linarith [ht.2], by linarith [ht.1]⟩)
        (show t ∈ Icc (-H) H from ⟨by linarith [ht.1], ht.2⟩)
        (show (0 : ℝ) ≤ (t - s) / (2 * t) from div_nonneg (by linarith) (by linarith))
        (show (0 : ℝ) ≤ (t + s) / (2 * t) from div_nonneg (by linarith [hs.1]) (by linarith))
        (show (t - s) / (2 * t) + (t + s) / (2 * t) = 1 by field_simp; ring)
      have e : ((t - s) / (2 * t)) • -t + ((t + s) / (2 * t)) • t = s := by
        simp only [smul_eq_mul]; field_simp; ring
      rw [e, hgev, smul_eq_mul, smul_eq_mul, ← add_mul] at key
      have : (t - s) / (2 * t) + (t + s) / (2 * t) = 1 := by field_simp; ring
      rw [this, one_mul] at key
      exact key
    intro s hs t ht hst
    have := pow_le_pow_left₀ (hg0 t) (hganti s hs t ht hst) (d - 1)
    show 2 * g t ^ (d - 1) ≤ 2 * g s ^ (d - 1)
    linarith
  · have h0 : (0 : ℝ) ∈ uIcc (-H) H := Set.mem_uIcc.mpr (Or.inl ⟨by linarith, hH0⟩)
    exact (hint.mono_set (Set.uIcc_subset_uIcc h0 Set.right_mem_uIcc)).const_mul 2
  · rw [integral_symm_even hH0 _ (fun t => by rw [hgev]) hint] at hmass
    rw [intervalIntegral.integral_const_mul]
    exact hmass.symm
  · have := hφ (fun t => |t|) continuous_abs
    rw [this, integral_symm_even hH0 _ (fun t => by simp only [abs_neg, hgev])
      (hint.continuousOn_mul continuous_abs.continuousOn), ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hH0] at ht
    simp only [abs_of_nonneg ht.1]
    ring
  · have := hφ (fun t => t ^ 2) (continuous_pow 2)
    rw [this, integral_symm_even hH0 _ (fun t => by simp only [neg_sq, hgev])
      (hint.continuousOn_mul (continuous_pow 2).continuousOn), ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only
    ring

/-- **Lemma 2** (unconditional symmetric-body moment bound), given `BrunnSlices`. -/
theorem lemma2_uncond (hB : BrunnSlices) (hd : 2 ≤ d) {K : Set (Sp d)} (hK : IsCompact K)
    (hconv : Convex ℝ K) (hsymm : ∀ x ∈ K, -x ∈ K) (hvol : volume K = 1) {u : Sp d}
    (hu : ‖u‖ = 1) :
    ∫ x in K, ⟪u, x⟫_ℝ ^ 2 ≤
      2 * ((d : ℝ) + 1) / ((d : ℝ) + 2) * (∫ x in K, |⟪u, x⟫_ℝ|) ^ 2 := by
  obtain ⟨h₀, a, g, hh₀, -, -, hg, hg0, ha, -, hia, hm, h1, h2⟩ :=
    body_slice_density hB hd hK hconv hsymm hvol hu
  rw [← h1, ← h2]
  exact uncond_density d hd hh₀ a g hg hg0 ha hia hm

/-- **Theorem 1** (height-dependent slice-concavity bound), given `BrunnSlices`. -/
theorem theorem1_slice (hB : BrunnSlices) (hd : 2 ≤ d) {K : Set (Sp d)} (hK : IsCompact K)
    (hconv : Convex ℝ K) (hsymm : ∀ x ∈ K, -x ∈ K) (hvol : volume K = 1) {u : Sp d}
    (hu : ‖u‖ = 1) {h g₀ r : ℝ} (hh : ∀ x ∈ K, |⟪u, x⟫_ℝ| ≤ h)
    (hE2 : g₀ ≤ ∫ x in K, ⟪u, x⟫_ℝ ^ 2) (hr : r ∈ Icc (0 : ℝ) 1) (hg₀ : h ^ 2 * m2 d r ≤ g₀) :
    h * m1 d r ≤ ∫ x in K, |⟪u, x⟫_ℝ| := by
  obtain ⟨h₀, a, g, hh₀, -, hmin, hg, hg0, ha, hanti, hia, hm, h1, h2⟩ :=
    body_slice_density hB hd hK hconv hsymm hvol hu
  rw [← h1]
  rw [← h2] at hE2
  exact slice_density d hd hh₀ (hmin h hh) a g hg hg0 ha hanti hia hm hr hg₀ hE2

open Classical in
/-- The directional first-moment lower bound `K_d(h; g)` of eq. (K-slice-def). -/
def Kslice (d : ℕ) (g h : ℝ) : ℝ :=
  if g < h ^ 2 * m2 d 0 then √(((d : ℝ) + 2) / (2 * ((d : ℝ) + 1)) * g)
  else if g < h ^ 2 / 3 then
    (if hr : ∃ r ∈ Icc (0 : ℝ) 1, h ^ 2 * m2 d r = g then h * m1 d hr.choose else 0)
  else √(3 * g) / 2

/-- `K_d(h; g) ≤ E|⟪u, X⟫|` whenever `E⟪u, X⟫² > g` and `|⟪u, x⟫| ≤ h` on the body; the third
branch of `K_d` is never entered. -/
theorem Kslice_le (hB : BrunnSlices) (hd : 2 ≤ d) {K : Set (Sp d)} (hK : IsCompact K)
    (hconv : Convex ℝ K) (hsymm : ∀ x ∈ K, -x ∈ K) (hvol : volume K = 1) {u : Sp d}
    (hu : ‖u‖ = 1) {h g : ℝ} (hh : ∀ x ∈ K, |⟪u, x⟫_ℝ| ≤ h)
    (hg : g < ∫ x in K, ⟪u, x⟫_ℝ ^ 2) :
    Kslice d g h ≤ ∫ x in K, |⟪u, x⟫_ℝ| := by
  obtain ⟨h₀, a, gg, hh₀, -, hmin, hgc, hg0, ha, hanti, hia, hm, h1, h2⟩ :=
    body_slice_density hB hd hK hconv hsymm hvol hu
  have hd1 : 1 ≤ d := by omega
  have hE1 : 0 ≤ ∫ x in K, |⟪u, x⟫_ℝ| := integral_nonneg fun _ => abs_nonneg _
  have hh₀h := hmin h hh
  have hhp : 0 < h := hh₀.trans_le hh₀h
  unfold Kslice
  split_ifs with c1 c2 hr
  · have hU := lemma2_uncond hB hd hK hconv hsymm hvol hu
    have hdp : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    have hcoef : 0 < ((d : ℝ) + 2) / (2 * ((d : ℝ) + 1)) := by positivity
    calc √(((d : ℝ) + 2) / (2 * ((d : ℝ) + 1)) * g)
        ≤ √((∫ x in K, |⟪u, x⟫_ℝ|) ^ 2) := by
          apply Real.sqrt_le_sqrt
          have : ((d : ℝ) + 2) / (2 * ((d : ℝ) + 1)) * (2 * ((d : ℝ) + 1) / ((d : ℝ) + 2)) = 1 := by
            field_simp
          nlinarith [mul_le_mul_of_nonneg_left hU hcoef.le, mul_lt_mul_of_pos_left hg hcoef]
      _ = ∫ x in K, |⟪u, x⟫_ℝ| := Real.sqrt_sq hE1
  · have hrs := hr.choose_spec
    exact theorem1_slice hB hd hK hconv hsymm hvol hu hh hg.le hrs.1 hrs.2.le
  · exfalso
    apply hr
    have hm0 : m2 d 0 ≤ g / h ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; push Not at c1; linarith
    have hm1 : g / h ^ 2 ≤ m2 d 1 := by
      rw [m2_one, div_le_iff₀ (by positivity)]; linarith
    obtain ⟨r, hr, hr'⟩ := intermediate_value_Icc zero_le_one (m2_continuousOn d) ⟨hm0, hm1⟩
    exact ⟨r, hr, by rw [hr']; field_simp⟩
  · exfalso
    push Not at c2
    have hmo := antitone_moments hh₀ a hanti hia hm 2 (by norm_num)
    rw [h2] at hmo
    have : h₀ ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ hh₀.le hh₀h 2
    norm_num at hmo
    linarith

end

end InfoTheory.PaperProofs.LatticeQuantizerSliceCap
