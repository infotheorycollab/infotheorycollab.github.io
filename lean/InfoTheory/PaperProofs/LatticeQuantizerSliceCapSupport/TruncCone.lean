import InfoTheory.PaperProofs.LatticeQuantizerSliceCapSupport.Crossing

/-! The truncated-cone family `p_{r,d}` of Section III and Lemma 3(1).

`coneW d r t = (1 - (1-r) t)^(d-1)`, `Ik d k r = ∫₀¹ t^k coneW d r t dt`, `m1 = I₁/I₀`, `m2 = I₂/I₀`
and `Phi = m2 / m1²` are exactly the quantities of eqs. (pr-def)–(Phi-def). -/

open Set MeasureTheory intervalIntegral

namespace InfoTheory.PaperProofs.LatticeQuantizerSliceCap

noncomputable section

/-- The truncated-cone weight `(1 - (1-r) t)^(d-1)`. -/
def coneW (d : ℕ) (r t : ℝ) : ℝ := (1 - (1 - r) * t) ^ (d - 1)

/-- `I_{k,d}(r) = ∫₀¹ t^k (1 - (1-r) t)^(d-1) dt`. -/
def Ik (d k : ℕ) (r : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, t ^ k * coneW d r t

/-- First moment `m_{1,d}(r)`. -/
def m1 (d : ℕ) (r : ℝ) : ℝ := Ik d 1 r / Ik d 0 r

/-- Second moment `m_{2,d}(r)`. -/
def m2 (d : ℕ) (r : ℝ) : ℝ := Ik d 2 r / Ik d 0 r

/-- The ratio `Φ_d(r) = m_{2,d}(r) / m_{1,d}(r)^2`. -/
def Phi (d : ℕ) (r : ℝ) : ℝ := m2 d r / m1 d r ^ 2

theorem coneBase_nonneg {r t : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ 1 - (1 - r) * t := by nlinarith [hr.1, hr.2, ht.1, ht.2]

theorem coneBase_pos {r t : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (ht0 : 0 ≤ t) (ht : t < 1) :
    0 < 1 - (1 - r) * t := by nlinarith [hr.1, hr.2]

theorem coneW_nonneg (d : ℕ) {r t : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ coneW d r t := pow_nonneg (coneBase_nonneg hr ht) _

theorem continuous_Ik_integrand (d k : ℕ) :
    Continuous (fun p : ℝ × ℝ => p.2 ^ k * coneW d p.1 p.2) := by
  unfold coneW; fun_prop

theorem continuous_Ik (d k : ℕ) : Continuous (Ik d k) := by
  have h := continuous_Ik_integrand d k
  unfold Ik
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun r t => t ^ k * coneW d r t) h 0 1

theorem intervalIntegrable_Ik (d k : ℕ) (r : ℝ) :
    IntervalIntegrable (fun t => t ^ k * coneW d r t) volume 0 1 := by
  apply Continuous.intervalIntegrable
  unfold coneW; fun_prop

theorem Ik_pos (d k : ℕ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : 0 < Ik d k r := by
  unfold Ik
  apply intervalIntegral.intervalIntegral_pos_of_pos_on (intervalIntegrable_Ik d k r) _ one_pos
  intro t ht
  exact mul_pos (pow_pos ht.1 _) (pow_pos (coneBase_pos hr ht.1.le ht.2) _)

theorem Ik_zero (d k : ℕ) :
    Ik d k 0 = ∫ u in (0 : ℝ)..1, (1 - u) ^ k * u ^ (d - 1) := by
  have h := intervalIntegral.integral_comp_sub_left
    (fun u : ℝ => (1 - u) ^ k * u ^ (d - 1)) (a := 0) (b := 1) 1
  simp only [sub_sub_cancel, sub_self, sub_zero] at h
  rw [← h]
  unfold Ik coneW
  simp only [sub_zero, one_mul]

theorem integral_pow_unit (n : ℕ) : ∫ u in (0 : ℝ)..1, u ^ n = 1 / ((n : ℝ) + 1) := by
  rw [integral_pow]; simp

theorem Ik0_zero (d : ℕ) (hd : 1 ≤ d) : Ik d 0 0 = 1 / d := by
  rw [Ik_zero]
  simp only [pow_zero, one_mul]
  rw [integral_pow_unit]
  congr 1
  rw [Nat.cast_sub hd]; ring

theorem Ik1_zero (d : ℕ) (hd : 1 ≤ d) : Ik d 1 0 = 1 / ((d : ℝ) * ((d : ℝ) + 1)) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  rw [Ik_zero, Nat.add_sub_cancel]
  have he : (fun u : ℝ => (1 - u) ^ 1 * u ^ n) = fun u => u ^ n - u ^ (n + 1) := by
    funext u; rw [pow_succ]; ring
  rw [he, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), integral_pow_unit, integral_pow_unit]
  push_cast
  field_simp
  ring

theorem Ik2_zero (d : ℕ) (hd : 1 ≤ d) :
    Ik d 2 0 = 2 / ((d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ) + 2)) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  rw [Ik_zero, Nat.add_sub_cancel]
  have he : (fun u : ℝ => (1 - u) ^ 2 * u ^ n) =
      fun u => (u ^ n - 2 * u ^ (n + 1)) + u ^ (n + 2) := by
    funext u; rw [pow_succ, pow_add]; ring
  rw [he, intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, integral_pow_unit, integral_pow_unit, integral_pow_unit]
  push_cast
  field_simp
  ring

theorem Ik_one (d k : ℕ) : Ik d k 1 = 1 / ((k : ℝ) + 1) := by
  unfold Ik coneW
  simp only [sub_self, zero_mul, sub_zero, one_pow, mul_one]
  exact integral_pow_unit k

theorem m1_zero (d : ℕ) (hd : 1 ≤ d) : m1 d 0 = 1 / ((d : ℝ) + 1) := by
  have h1 : (d : ℝ) ≠ 0 := by have : (1 : ℝ) ≤ d := by exact_mod_cast hd
                              linarith
  have h2 : (d : ℝ) + 1 ≠ 0 := by positivity
  rw [m1, Ik1_zero d hd, Ik0_zero d hd]; field_simp

theorem m2_zero (d : ℕ) (hd : 1 ≤ d) :
    m2 d 0 = 2 / (((d : ℝ) + 1) * ((d : ℝ) + 2)) := by
  have h1 : (d : ℝ) ≠ 0 := by have : (1 : ℝ) ≤ d := by exact_mod_cast hd
                              linarith
  have h2 : (d : ℝ) + 1 ≠ 0 := by positivity
  have h3 : (d : ℝ) + 2 ≠ 0 := by positivity
  rw [m2, Ik2_zero d hd, Ik0_zero d hd]; field_simp

theorem m1_one (d : ℕ) : m1 d 1 = 1 / 2 := by
  rw [m1, Ik_one, Ik_one]; norm_num

theorem m2_one (d : ℕ) : m2 d 1 = 1 / 3 := by
  rw [m2, Ik_one, Ik_one]; norm_num

theorem Phi_zero (d : ℕ) (hd : 1 ≤ d) :
    Phi d 0 = 2 * ((d : ℝ) + 1) / ((d : ℝ) + 2) := by
  have h2 : (d : ℝ) + 1 ≠ 0 := by positivity
  have h3 : (d : ℝ) + 2 ≠ 0 := by positivity
  rw [Phi, m2_zero d hd, m1_zero d hd]; field_simp

theorem Phi_one (d : ℕ) : Phi d 1 = 4 / 3 := by
  rw [Phi, m2_one, m1_one]; norm_num

/-- A positivity set that is closed upwards gives a single sign change. -/
theorem exists_crossing_of_upClosed {a b : ℝ} (hab : a ≤ b) (D : ℝ → ℝ)
    (hup : ∀ t ∈ Icc a b, ∀ t' ∈ Icc a b, t < t' → 0 < D t → 0 < D t') :
    ∃ t₀ ∈ Icc a b, (∀ t ∈ Icc a b, t < t₀ → D t ≤ 0) ∧ (∀ t ∈ Icc a b, t₀ < t → 0 ≤ D t) := by
  set S := {t ∈ Icc a b | 0 < D t} with hS
  by_cases hne : S.Nonempty
  · have hbdd : BddBelow S := ⟨a, fun t ht => ht.1.1⟩
    refine ⟨sInf S, ⟨le_csInf hne (fun t ht => ht.1.1),
      (csInf_le hbdd hne.some_mem).trans hne.some_mem.1.2⟩, ?_, ?_⟩
    · intro t ht hlt
      by_contra h
      exact absurd (csInf_le hbdd ⟨ht, lt_of_not_ge h⟩) (not_le.mpr hlt)
    · intro t ht hlt
      obtain ⟨s, hs, hst⟩ := exists_lt_of_csInf_lt hne hlt
      exact (hup s hs.1 t ht hst hs.2).le
  · refine ⟨b, ⟨hab, le_rfl⟩, fun t ht _ => ?_, fun t ht hlt => absurd ht.2 (not_le.mpr hlt)⟩
    by_contra h
    exact hne ⟨t, ht, lt_of_not_ge h⟩

/-- Lemma 3(1), in the form `I_k(r₁) I₀(r₂) < I_k(r₂) I₀(r₁)`. -/
theorem Ik_ratio_strict (d k : ℕ) (hd : 2 ≤ d) (hk : 1 ≤ k) {r₁ r₂ : ℝ}
    (hr₁ : r₁ ∈ Icc (0 : ℝ) 1) (hr₂ : r₂ ∈ Icc (0 : ℝ) 1) (hlt : r₁ < r₂) :
    Ik d k r₁ / Ik d 0 r₁ < Ik d k r₂ / Ik d 0 r₂ := by
  set c₁ := Ik d 0 r₁ with hc₁
  set c₂ := Ik d 0 r₂ with hc₂
  have hc₁p : 0 < c₁ := Ik_pos d 0 hr₁
  have hc₂p : 0 < c₂ := Ik_pos d 0 hr₂
  set D : ℝ → ℝ := fun t => coneW d r₂ t * c₁ - coneW d r₁ t * c₂ with hD
  have hm : d - 1 ≠ 0 := by omega
  have hI0 (r : ℝ) : (∫ t in (0 : ℝ)..1, coneW d r t) = Ik d 0 r := by
    unfold Ik; simp
  have hcont (r : ℝ) : Continuous (coneW d r) := by unfold coneW; fun_prop
  have hDc : Continuous D := by
    simp only [hD]; exact ((hcont r₂).mul continuous_const).sub ((hcont r₁).mul continuous_const)
  have hmass : ∫ t in (0 : ℝ)..1, D t = 0 := by
    have hi2 : IntervalIntegrable (fun t => coneW d r₂ t * c₁) volume 0 1 :=
      ((hcont r₂).mul continuous_const).intervalIntegrable _ _
    have hi1 : IntervalIntegrable (fun t => coneW d r₁ t * c₂) volume 0 1 :=
      ((hcont r₁).mul continuous_const).intervalIntegrable _ _
    simp only [hD]
    rw [intervalIntegral.integral_sub hi2 hi1,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const, hI0, hI0]
    ring
  -- the positivity set of `D` is closed upwards
  have hup : ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, t < t' → 0 < D t → 0 < D t' := by
    intro t ht t' ht' htt' hDt
    have hA1t : 0 < 1 - (1 - r₁) * t := coneBase_pos hr₁ ht.1 (htt'.trans_le ht'.2)
    have hA1t' : 0 ≤ 1 - (1 - r₁) * t' := coneBase_nonneg hr₁ ht'
    have hA2t : 0 ≤ 1 - (1 - r₂) * t := coneBase_nonneg hr₂ ht
    have hA2t' : 0 < 1 - (1 - r₂) * t' := by nlinarith [hr₁.1, hr₂.2, ht'.2, ht.1]
    have hmlr : (1 - (1 - r₂) * t) * (1 - (1 - r₁) * t') ≤
        (1 - (1 - r₂) * t') * (1 - (1 - r₁) * t) := by nlinarith
    have hpow := pow_le_pow_left₀ (mul_nonneg hA2t hA1t') hmlr (d - 1)
    rw [mul_pow, mul_pow] at hpow
    change coneW d r₂ t * coneW d r₁ t' ≤ coneW d r₂ t' * coneW d r₁ t at hpow
    have hW1t : 0 < coneW d r₁ t := pow_pos hA1t _
    have hW2t' : 0 < coneW d r₂ t' := pow_pos hA2t' _
    have hW1t' : 0 ≤ coneW d r₁ t' := pow_nonneg hA1t' _
    simp only [hD] at hDt ⊢
    rcases eq_or_lt_of_le hW1t' with h0 | hpos
    · rw [← h0]; simp; exact mul_pos hW2t' hc₁p
    · have key : coneW d r₁ t' * (coneW d r₂ t * c₁ - coneW d r₁ t * c₂) ≤
          coneW d r₁ t * (coneW d r₂ t' * c₁ - coneW d r₁ t' * c₂) := by nlinarith
      have : 0 < coneW d r₁ t * (coneW d r₂ t' * c₁ - coneW d r₁ t' * c₂) :=
        lt_of_lt_of_le (mul_pos hpos hDt) key
      exact pos_of_mul_pos_right this hW1t.le
  obtain ⟨t₀, ht₀, hneg, hpos⟩ := exists_crossing_of_upClosed zero_le_one D hup
  -- `D` is not identically zero
  have hne : ∃ t ∈ Icc (0 : ℝ) 1, D t ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h0 := hcon 0 ⟨le_rfl, zero_le_one⟩
    have h1 := hcon 1 ⟨zero_le_one, le_rfl⟩
    simp only [hD, coneW, mul_zero, sub_zero, one_pow, one_mul, mul_one] at h0 h1
    simp only [sub_sub_cancel] at h1
    have hceq : c₁ = c₂ := by linarith
    rw [hceq] at h1
    have : r₂ ^ (d - 1) = r₁ ^ (d - 1) := by
      have := mul_right_cancel₀ hc₂p.ne' (sub_eq_zero.mp h1)
      exact this
    exact absurd this (ne_of_gt (pow_lt_pow_left₀ hlt hr₁.1 hm))
  have hφ : StrictMonoOn (fun t : ℝ => t ^ k) (Icc 0 1) := fun x hx y hy hxy =>
    pow_lt_pow_left₀ hxy hx.1 (by omega)
  have hpos' := singleCrossing_pos zero_lt_one D (fun t => t ^ k) t₀ hDc.continuousOn
    (by fun_prop) hmass hφ ht₀ hneg hpos hne
  have hint : ∫ t in (0 : ℝ)..1, t ^ k * D t = Ik d k r₂ * c₁ - Ik d k r₁ * c₂ := by
    have he : (fun t => t ^ k * D t) =
        fun t => (t ^ k * coneW d r₂ t) * c₁ - (t ^ k * coneW d r₁ t) * c₂ := by
      funext t; simp only [hD]; ring
    rw [he, intervalIntegral.integral_sub ((intervalIntegrable_Ik d k r₂).mul_const _)
      ((intervalIntegrable_Ik d k r₁).mul_const _), intervalIntegral.integral_mul_const,
      intervalIntegral.integral_mul_const]
    rfl
  rw [hint] at hpos'
  rw [div_lt_div_iff₀ hc₁p hc₂p]
  linarith

/-- Lemma 3(1): `m_{1,d}` is strictly increasing on `[0,1]`. -/
theorem m1_strictMonoOn (d : ℕ) (hd : 2 ≤ d) : StrictMonoOn (m1 d) (Icc 0 1) :=
  fun _ h₁ _ h₂ hlt => Ik_ratio_strict d 1 hd le_rfl h₁ h₂ hlt

/-- Lemma 3(1): `m_{2,d}` is strictly increasing on `[0,1]`. -/
theorem m2_strictMonoOn (d : ℕ) (hd : 2 ≤ d) : StrictMonoOn (m2 d) (Icc 0 1) :=
  fun _ h₁ _ h₂ hlt => Ik_ratio_strict d 2 hd (by norm_num) h₁ h₂ hlt

theorem m1_continuousOn (d : ℕ) : ContinuousOn (m1 d) (Icc 0 1) := by
  apply ((continuous_Ik d 1).continuousOn).div (continuous_Ik d 0).continuousOn
  intro r hr; exact (Ik_pos d 0 hr).ne'

theorem m2_continuousOn (d : ℕ) : ContinuousOn (m2 d) (Icc 0 1) := by
  apply ((continuous_Ik d 2).continuousOn).div (continuous_Ik d 0).continuousOn
  intro r hr; exact (Ik_pos d 0 hr).ne'

theorem m1_pos (d : ℕ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : 0 < m1 d r :=
  div_pos (Ik_pos d 1 hr) (Ik_pos d 0 hr)

theorem m2_pos (d : ℕ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : 0 < m2 d r :=
  div_pos (Ik_pos d 2 hr) (Ik_pos d 0 hr)

end

end InfoTheory.PaperProofs.LatticeQuantizerSliceCap
