import InfoTheory.PaperProofs.LatticeQuantizerSliceCapSupport.SliceBody

/-! `h ↦ K_d(h; g)` is nonincreasing on `(0, ∞)` (stated in Corollary 1 and used by the
interval certification of Theorem 4). -/

open Set Real

namespace InfoTheory.PaperProofs.LatticeQuantizerSliceCap

noncomputable section

variable {d : ℕ}

theorem Kslice_mid_exists (hd : 2 ≤ d) {g h : ℝ} (hh : 0 < h) (c1 : ¬ g < h ^ 2 * m2 d 0)
    (c2 : g < h ^ 2 / 3) : ∃ r ∈ Icc (0 : ℝ) 1, h ^ 2 * m2 d r = g := by
  have hm0 : m2 d 0 ≤ g / h ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; push Not at c1; linarith
  have hm1 : g / h ^ 2 ≤ m2 d 1 := by
    rw [m2_one, div_le_iff₀ (by positivity)]; linarith
  obtain ⟨r, hr, hr'⟩ := intermediate_value_Icc zero_le_one (m2_continuousOn d) ⟨hm0, hm1⟩
  exact ⟨r, hr, by rw [hr']; field_simp⟩

theorem Kslice_mid_sq {g h r : ℝ} (hh : 0 < h) (hr : r ∈ Icc (0 : ℝ) 1)
    (hrg : h ^ 2 * m2 d r = g) : (h * m1 d r) ^ 2 = g / Phi d r := by
  have h1 := m1_pos d hr
  have h2 := m2_pos d hr
  unfold Phi
  rw [← hrg]
  field_simp

theorem sqrt_le_half_sqrt {x y : ℝ} (hx : 0 ≤ x) (h : 4 * x ≤ y) : √x ≤ √y / 2 := by
  rw [le_div_iff₀ two_pos]
  have h1 := Real.sqrt_le_sqrt h
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]] at h1
  linarith

/-- `h ↦ K_d(h; g)` is nonincreasing on `(0, ∞)` for `g > 0`. -/
theorem Kslice_antitone (hd : 2 ≤ d) {g : ℝ} (hg : 0 < g) : AntitoneOn (Kslice d g) (Ioi 0) := by
  have hd1 : 1 ≤ d := by omega
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hΦ0 := Phi_zero d hd1
  have hΦ1 := Phi_one d
  have hanti := (Phi_strictAntiOn d hd).antitoneOn
  have hcoef : 0 ≤ ((d : ℝ) + 2) / (2 * ((d : ℝ) + 1)) := by positivity
  have hmin_max : √(((d : ℝ) + 2) / (2 * ((d : ℝ) + 1)) * g) ≤ √(3 * g) / 2 := by
    apply sqrt_le_half_sqrt (by positivity)
    have : ((d : ℝ) + 2) / (2 * ((d : ℝ) + 1)) ≤ 3 / 4 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    nlinarith
  have hmid : ∀ h r, 0 < h → r ∈ Icc (0 : ℝ) 1 → h ^ 2 * m2 d r = g →
      √(((d : ℝ) + 2) / (2 * ((d : ℝ) + 1)) * g) ≤ h * m1 d r ∧ h * m1 d r ≤ √(3 * g) / 2 := by
    intro h r hh hr hrg
    have hsq := Kslice_mid_sq hh hr hrg
    have hpos : 0 ≤ h * m1 d r := (mul_pos hh (m1_pos d hr)).le
    have hΦa : Phi d r ≤ Phi d 0 := hanti ⟨le_rfl, zero_le_one⟩ hr hr.1
    have hΦb : Phi d 1 ≤ Phi d r := hanti hr ⟨zero_le_one, le_rfl⟩ hr.2
    rw [hΦ0] at hΦa
    rw [hΦ1] at hΦb
    have hΦp : 0 < Phi d r := by linarith
    rw [← Real.sqrt_sq hpos, hsq]
    constructor
    · apply Real.sqrt_le_sqrt
      rw [le_div_iff₀ hΦp]
      have : ((d : ℝ) + 2) / (2 * ((d : ℝ) + 1)) * (2 * ((d : ℝ) + 1) / ((d : ℝ) + 2)) = 1 := by
        field_simp
      nlinarith [mul_le_mul_of_nonneg_left hΦa (mul_nonneg hcoef hg.le)]
    · apply sqrt_le_half_sqrt (div_nonneg hg.le hΦp.le)
      rw [← mul_div_assoc, div_le_iff₀ hΦp]
      nlinarith
  intro h1 hh1 h2 hh2 hle
  simp only [mem_Ioi] at hh1 hh2
  have hsq : h1 ^ 2 ≤ h2 ^ 2 := pow_le_pow_left₀ hh1.le hle 2
  have hc0 : 0 < m2 d 0 := m2_pos d ⟨le_rfl, zero_le_one⟩
  unfold Kslice
  by_cases a1 : g < h1 ^ 2 * m2 d 0
  · have a2 : g < h2 ^ 2 * m2 d 0 := lt_of_lt_of_le a1 (mul_le_mul_of_nonneg_right hsq hc0.le)
    rw [if_pos a1, if_pos a2]
  · rw [if_neg a1]
    by_cases b1 : g < h1 ^ 2 / 3
    · rw [if_pos b1]
      have hr1 := Kslice_mid_exists hd hh1 a1 b1
      rw [dif_pos hr1]
      have hm1 := hmid h1 _ hh1 hr1.choose_spec.1 hr1.choose_spec.2
      by_cases a2 : g < h2 ^ 2 * m2 d 0
      · rw [if_pos a2]; exact hm1.1
      · rw [if_neg a2]
        have b2 : g < h2 ^ 2 / 3 := lt_of_lt_of_le b1 (by linarith)
        rw [if_pos b2]
        have hr2 := Kslice_mid_exists hd hh2 a2 b2
        rw [dif_pos hr2]
        obtain ⟨hr1m, hr1e⟩ := hr1.choose_spec
        obtain ⟨hr2m, hr2e⟩ := hr2.choose_spec
        set r1 := hr1.choose
        set r2 := hr2.choose
        have hp1 : 0 < m2 d r1 := m2_pos d hr1m
        have hr21 : r2 ≤ r1 := by
          by_contra hlt
          push Not at hlt
          have := m2_strictMonoOn d hd hr1m hr2m hlt
          nlinarith [mul_le_mul_of_nonneg_right hsq hp1.le]
        have hΦ : Phi d r1 ≤ Phi d r2 := hanti hr2m hr1m hr21
        have hΦp : 0 < Phi d r1 := by
          have := hanti hr1m ⟨zero_le_one, le_rfl⟩ hr1m.2
          rw [hΦ1] at this; linarith
        have hpos1 : 0 ≤ h1 * m1 d r1 := (mul_pos hh1 (m1_pos d hr1m)).le
        have hpos2 : 0 ≤ h2 * m1 d r2 := (mul_pos hh2 (m1_pos d hr2m)).le
        rw [← Real.sqrt_sq hpos1, ← Real.sqrt_sq hpos2, Kslice_mid_sq hh1 hr1m hr1e,
          Kslice_mid_sq hh2 hr2m hr2e]
        exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hg.le hΦp hΦ)
    · rw [if_neg b1]
      split_ifs with a2 b2 hr2
      · exact hmin_max
      · exact (hmid h2 _ hh2 hr2.choose_spec.1 hr2.choose_spec.2).2
      · positivity
      · exact le_rfl

/-- Lemma 1(2), counting form: a lattice in `ℝ^d` has at most `N_d = 2(2^d - 1)` relevant
vectors. -/
theorem rel_card_le (Λ : Submodule ℤ (Sp d)) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (R : Finset (Sp d)) (hR : ∀ v ∈ R, IsRel Λ v) : (R.card : ℝ) ≤ 2 * (2 ^ d - 1) := by
  obtain ⟨S, -, h0, hcard, hS⟩ := exists_residueSys_rel Λ
  have h := rel_sum_le S hS R hR (fun _ => (1 : ℝ)) (fun _ => zero_le_one) (fun _ => rfl)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  rw [Finset.card_erase_of_mem h0, Nat.cast_sub (Finset.card_pos.mpr ⟨0, h0⟩)] at h
  have hc : (S.card : ℝ) ≤ 2 ^ d := by exact_mod_cast hcard
  push_cast at h
  linarith

end

end InfoTheory.PaperProofs.LatticeQuantizerSliceCap
