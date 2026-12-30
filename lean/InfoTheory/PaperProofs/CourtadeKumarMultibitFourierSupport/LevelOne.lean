import InfoTheory.PaperProofs.CourtadeKumarMultibitFourierSupport.Rounding
import InfoTheory.PaperProofs.CourtadeKumarMultibitFourierSupport.Sign
import InfoTheory.PaperProofs.CourtadeKumarMultibitFourierSupport.DeltaZero
import InfoTheory.PaperProofs.CourtadeKumarMultibitFourierSupport.Rescaled

/-!
# Theorem 1: `W(A) ≤ a² + a/4`, with equality exactly for codimension-2 and -3 subcubes
-/

open scoped BigOperators
open Real InfoTheory.PaperProofs.CourtadeKumarQaryHighNoise

namespace InfoTheory.PaperProofs.CourtadeKumarMultibitFourier

theorem W_eq_mass_sq_mul {n : ℕ} {A : Finset (Cube n)} (hA : A.Nonempty) :
    W A = mass A ^ 2 * ∑ i, centroid A i ^ 2 := by
  rw [sum_centroid_sq]; have := (mass_pos hA).ne'; field_simp

theorem abs_mass_sub_le_symmDiff {n : ℕ} (A B : Finset (Cube n)) :
    |mass A - mass B| ≤ symmDiff A B := by
  have hpt : ∀ x, |ind A x - ind B x| = (ind A x - ind B x) ^ 2 := fun x => by
    unfold ind; split_ifs <;> norm_num
  rw [abs_le]; constructor
  · have : avg (fun x => ind B x - ind A x) ≤ symmDiff A B :=
      avg_mono fun x => by
        have := hpt x; have := neg_abs_le (ind A x - ind B x); linarith
    unfold mass; rw [avg_sub] at this; linarith
  · have : avg (fun x => ind A x - ind B x) ≤ symmDiff A B :=
      avg_mono fun x => by have := hpt x; have := le_abs_self (ind A x - ind B x); linarith
    unfold mass; rw [avg_sub] at this; linarith

/-- `d (1 + 2 ln(2/d)) ≤ d₀ (1 + 2 L₀)` for `0 < d ≤ d₀`, `ln(2/d₀) ≤ L₀`, `2 L₀ ≥ 1`. -/
theorem f_mono {d d0 L0 : ℝ} (hd : 0 < d) (hdd : d ≤ d0) (hL : Real.log (2 / d0) ≤ L0)
    (hL1 : 1 ≤ 2 * L0) : d * (1 + 2 * Real.log (2 / d)) ≤ d0 * (1 + 2 * L0) := by
  have hd0 : 0 < d0 := lt_of_lt_of_le hd hdd
  have e : Real.log (2 / d) = Real.log (2 / d0) + Real.log (d0 / d) := by
    rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; field_simp
  have h2 : Real.log (d0 / d) ≤ d0 / d - 1 := Real.log_le_sub_one_of_pos (by positivity)
  rw [e]
  have h3 : d * (d0 / d - 1) = d0 - d := by field_simp
  have h4 := mul_le_mul_of_nonneg_left h2 hd.le
  have h5 := mul_le_mul_of_nonneg_left hL hd.le
  have h6 := mul_nonneg (sub_nonneg.mpr hdd) (by linarith : (0:ℝ) ≤ 2 * L0 - 1)
  nlinarith

/-- **The range `2 < v < 2.1`** (rounding and local comparison). -/
theorem case_small {n : ℕ} {A : Finset (Cube n)} (hA : A.Nonempty) (ha4 : mass A < 1 / 4)
    (hv2 : 2 < ∑ i, centroid A i ^ 2) (hv21 : ∑ i, centroid A i ^ 2 < 21 / 10)
    (hge : 1 / 4 ≤ mass A * (∑ i, centroid A i ^ 2 - 1)) : False := by
  have hpi := Real.pi_pos
  set a := mass A with ha_def
  set v := ∑ i, centroid A i ^ 2 with hv_def
  have ha0 : 0 < a := mass_pos hA
  have hW : W A = a ^ 2 * v := W_eq_mass_sq_mul hA
  have hfwy : W A ≤ a / 2 := W_le_half A
  have ha44 : 10 / 44 ≤ a := by
    by_contra h; push_neg at h
    have : a * (v - 1) < 10 / 44 * (11 / 10) := by
      have h1 : v - 1 < 11 / 10 := by linarith
      have h2 : 0 < v - 1 := by linarith
      calc a * (v - 1) < 10 / 44 * (v - 1) := mul_lt_mul_of_pos_right h h2
        _ ≤ 10 / 44 * (11 / 10) := by nlinarith
    norm_num at this; linarith
  set e := 2 * a - 4 * W A with he
  have he0 : e ≤ 5 / 242 := by
    have h1 : 1 / 2 + 2 * a ≤ 2 * a * v := by nlinarith
    have h2 : e ≤ a - 4 * a ^ 2 := by
      rw [he, hW]; nlinarith [mul_le_mul_of_nonneg_left h1 ha0.le]
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ a - 10 / 44) (by linarith : (0:ℝ) ≤ a - 1 / 44)]
  have heN : 0 ≤ e := by linarith
  -- rounding
  have hE1 : 2 * π ^ 2 * e ≤ 2 * (PH : ℝ) ^ 2 * (5 / 242) := by
    have := pow_le_pow_left₀ hpi.le pi_lt_PH.le 2
    nlinarith [mul_le_mul this he0 heN (sq_nonneg _)]
  have hc : (1 : ℚ) ≤ (1 - 2 * PH ^ 2 * (5 / 242)) * (expTay (2 * PL ^ 2 * (28 / 1000)) 24).2 := by
    decide +kernel
  have hc0 : (0 : ℚ) ≤ 1 - 2 * PH ^ 2 * (5 / 242) := by decide +kernel
  have hexp : Real.exp (-(2 * π ^ 2 * (28 / 1000))) ≤ 1 - 2 * π ^ 2 * e := by
    have := exp_neg_le 24 (y := 2 * π ^ 2 * (28 / 1000)) (x := 2 * PL ^ 2 * (28 / 1000))
      (by decide +kernel) (by push_cast; nlinarith [PL_sq_le_pi_sq]) hc0 hc
    push_cast at this
    linarith
  have hpos : 0 < 1 - 2 * π ^ 2 * e := lt_of_lt_of_le (Real.exp_pos _) hexp
  have hW4 : 28 / 1000 < 4 * W A := by linarith
  have hcod : 4 * W A < (1 - 168 / 1000) ^ 2 := by norm_num; linarith
  obtain ⟨i, j, τ, hij, hd⟩ := rounding A (δ := 28 / 1000) (s := 168 / 1000) (by norm_num)
    (by norm_num) (by norm_num) hpos hexp hW4 hcod (by norm_num)
  try rw [← ha_def] at hd
  set d := symmDiff A (subcube {i, j} τ)
  have hmB : mass (subcube {i, j} τ) = 1 / 4 := by
    rw [mass_subcube, Finset.card_pair hij]; norm_num
  have hdpos : 0 < d := by
    have h1 := abs_mass_sub_le_symmDiff A (subcube {i, j} τ)
    rw [hmB] at h1
    try rw [← ha_def] at h1
    have := neg_le_abs (a - 1 / 4); linarith
  have hd0 : d ≤ 2434 / 100000 := by
    have : (2 * a - 4 * W A + 28 / 1000) / 2 ≤ 2434 / 100000 := by linarith
    linarith
  have hloc := localW A hij τ hdpos (by linarith)
  try rw [← ha_def] at hloc
  -- `ln(2/d₀) ≤ 4.45`
  have hL : Real.log (2 / (2434 / 100000)) ≤ 445 / 100 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h1 := expTay_le_exp (x := 445 / 100) (by norm_num) 24
    have h2 : ((2 / (2434 / 100000) : ℚ) : ℝ) ≤ ((expTay (445 / 100) 24).2 : ℝ) := by
      exact_mod_cast (by decide +kernel :
        (2 / (2434 / 100000) : ℚ) ≤ (expTay (445 / 100) 24).2)
    push_cast at h1 h2; linarith
  have hf := f_mono hdpos hd0 hL (by norm_num)
  have : W A - a * (a + 1 / 4) < 0 := by
    have h3 : 0 < 1 / 4 - d * (1 + 2 * Real.log (2 / d)) := by linarith
    have := mul_pos hdpos h3
    linarith
  rw [hW] at this
  nlinarith [mul_le_mul_of_nonneg_left hge ha0.le]

/-- The characterization step: `W(A) ≥ a² + a/4` forces a codimension-2 or -3 subcube. -/
theorem levelone_char (hFH : FangHuangMajorant) {n : ℕ} {A : Finset (Cube n)}
    (hA : A.Nonempty) (hge : mass A ^ 2 + mass A / 4 ≤ W A) :
    ∃ (I : Finset (Fin n)) (σ : Cube n), (I.card = 2 ∨ I.card = 3) ∧ A = subcube I σ := by
  classical
  set a := mass A with ha_def
  set v := ∑ i, centroid A i ^ 2 with hv_def
  have ha0 : 0 < a := mass_pos hA
  have hW : W A = a ^ 2 * v := W_eq_mass_sq_mul hA
  have hge' : 1 / 4 ≤ a * (v - 1) := by
    rw [hW] at hge
    have : a * (1 / 4) ≤ a * (a * (v - 1)) := by nlinarith
    exact le_of_mul_le_mul_left this ha0
  have hfwy : W A ≤ a / 2 := W_le_half A
  by_cases ha4 : 1 / 4 ≤ a
  · -- `a ≥ 1/4`: Lemma 2 and its equality case
    have hWa : W A = a / 2 := by nlinarith
    obtain ⟨I, σ, hI, hAI⟩ := fwy_eq hA hWa
    refine ⟨I, σ, ?_, hAI⟩
    have ha14 : a = 1 / 4 := by nlinarith
    have hm : mass A = (1 / 2) ^ I.card := by rw [hAI]; exact mass_subcube I σ
    rw [← ha_def, ha14] at hm
    rcases hI with h | h
    · rw [h] at hm; norm_num at hm
    · exact Or.inl h
  push_neg at ha4
  have hv2 : 2 < v := by
    by_contra h; push_neg at h
    have : a * (v - 1) ≤ a := by nlinarith
    linarith
  have hv0 : 0 < v := by linarith
  by_cases hbig : 474 / 100 < v
  · exfalso
    have hh := holder_case hA hv0
    have h1 : a * (v - 1) < 3 * (v - 1) / (2 * v ^ 2) := by
      rw [lt_div_iff₀ (by positivity)]
      nlinarith [mul_lt_mul_of_pos_right hh (by linarith : (0:ℝ) < v - 1)]
    have h2 : 3 * (v - 1) / (2 * v ^ 2) ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_pos (by linarith : (0:ℝ) < v - 474 / 100) (by linarith : (0:ℝ) < v - 126 / 100)]
    linarith
  push_neg at hbig
  by_cases hsmall : v < 21 / 10
  · exact (case_small hA ha4 hv2 hsmall hge').elim
  push_neg at hsmall
  -- the rescaled two-cosine range
  have hres := levelone_via_rescaled hFH hA hv0
  obtain ⟨hM0, hMmargin, hMmid⟩ := rescaled_sign (centroid A) (abs_centroid_le_one hA)
    rfl hsmall hbig
  set M := Mvw v (fun i => αv v * centroid A i)
  have hM : M = 0 := by
    have : M ≤ 0 := by linarith
    linarith
  have hmid : 2986 / 1000 < v ∧ v < 3014 / 1000 := by
    by_contra h
    rw [not_and_or] at h; push_neg at h
    have := hMmargin h
    linarith
  have hΔ0 := hMmid hmid.1.le hmid.2.le
  have hpi := Real.pi_pos
  have hb0 : 0 ≤ (v - 3) ^ 2 / (32 * (v + 1)) := div_nonneg (sq_nonneg _) (by linarith)
  have hK0 : 0 < (v + 1) / (96 * π) := by positivity
  have hMdef : M = (v - 3) ^ 2 / (32 * (v + 1)) +
      (v + 1) / (96 * π) * Δw (fun i => αv v * centroid A i) := rfl
  have hKΔ : 0 ≤ (v + 1) / (96 * π) * Δw (fun i => αv v * centroid A i) :=
    mul_nonneg hK0.le hΔ0
  have hb : (v - 3) ^ 2 / (32 * (v + 1)) = 0 := by linarith
  have hv3 : v = 3 := by
    rw [div_eq_zero_iff] at hb
    rcases hb with h | h
    · have := (pow_eq_zero_iff (n := 2) (by norm_num)).mp h; linarith
    · linarith
  have hΔz : Δw (fun i => αv v * centroid A i) ≤ 0 := by
    have : (v + 1) / (96 * π) * Δw (fun i => αv v * centroid A i) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  have hα1 : αv v = 1 := by rw [hv3, αv]; norm_num
  rw [hα1] at hΔz
  simp only [one_mul] at hΔz
  obtain ⟨I, hI3, hI1, hI0⟩ := delta_zero_struct (centroid A) (abs_centroid_le_one hA)
    (by rw [← hv_def, hv3]) hΔz
  set σ : Cube n := fun i => if 0 < centroid A i then 0 else 1 with hσ
  have hsub : A ⊆ subcube I σ := by
    intro x hx
    simp only [subcube, Finset.mem_filter, Finset.mem_univ, true_and]
    intro i hi
    apply coord_const_of_coef A i (σ i) _ x hx
    have hmA : mass A ≠ 0 := (mass_pos hA).ne'
    have hc : coef A i = centroid A i * mass A := by
      unfold centroid; field_simp
    rw [hc]
    have := hI1 i hi
    rcases abs_eq (zero_le_one) |>.mp this with h | h
    · simp [hσ, h, sgn]
    · simp [hσ, h, sgn]
  have ha8 : a = 1 / 8 := by
    rw [hv3] at hge'
    have hle : a * (v - 1) ≤ 1 / 4 := by
      have : 0 ≤ M := hM0
      linarith
    rw [hv3] at hle; linarith
  refine ⟨I, σ, Or.inr hI3, ?_⟩
  apply Finset.eq_of_subset_of_card_le hsub
  have h1 := mass_eq_card A
  have h2 := mass_eq_card (subcube I σ)
  rw [mass_subcube, hI3] at h2
  rw [← ha_def, ha8] at h1
  have hpow : (2 : ℝ) ^ n ≠ 0 := by positivity
  have h3 : (A.card : ℝ) / 2 ^ n = (subcube I σ).card / 2 ^ n := by
    rw [← h1, ← h2]; norm_num
  have h4 := (div_left_inj' hpow).mp h3
  exact_mod_cast h4.symm.le

/-- **Theorem 1.** For every nonempty `A`, `W(A) ≤ a² + a/4`, with equality if and only if
`A` is a subcube of codimension two or three. -/
theorem levelone (hFH : FangHuangMajorant) {n : ℕ} {A : Finset (Cube n)} (hA : A.Nonempty) :
    W A ≤ mass A ^ 2 + mass A / 4 ∧
      (W A = mass A ^ 2 + mass A / 4 ↔
        ∃ (I : Finset (Fin n)) (σ : Cube n), (I.card = 2 ∨ I.card = 3) ∧ A = subcube I σ) := by
  refine ⟨?_, ⟨fun h => levelone_char hFH hA h.ge, ?_⟩⟩
  · by_contra h; push_neg at h
    obtain ⟨I, σ, hI, rfl⟩ := levelone_char hFH hA h.le
    have := subcube_attains I σ hI
    linarith
  · rintro ⟨I, σ, hI, rfl⟩
    exact subcube_attains I σ hI

end InfoTheory.PaperProofs.CourtadeKumarMultibitFourier
