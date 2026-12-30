import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.Regions

/-!
# Proposition 1(a): the OR law in the El Gamal–Cover region

The OR law with deficit `Δ` has masses `(1/2, D, D, 1/2 - 2D)` on `(00, 01, 10, 11)`,
`D = D_*(0) - Δ = s/2 - Δ`, and `X = Y₀ = Y₁ ∨ Y₂`.  Its side marginals are `q + Δ` and its
covariance is `c = √2 Δ - Δ²`.  For `0 < Δ ≤ 1/100` it gives the point
`((1+σ)/2, (1+σ)/2, 0, D_*(0) - Δ, D_*(0) - Δ)` of `R_EGC` (time sharing trivial), with
`σ = I(Y₁;Y₂)` and `|σ - 2KΔ²| ≤ (1000/ln 2) Δ³`.
-/

namespace InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRate

open Real Finset

/-- The OR law with deficit `Δ`. -/
noncomputable def orLaw (Δ : ℝ) (y : Bool × Bool) : ℝ :=
  if y.1 then (if y.2 then 1 / 2 - 2 * (sC / 2 - Δ) else sC / 2 - Δ)
  else (if y.2 then sC / 2 - Δ else 1 / 2)

/-- `σ_EGC` of the OR law, in bits. -/
noncomputable def sigOR (Δ : ℝ) : ℝ := MI (orLaw Δ) / Real.log 2

section
variable (Δ : ℝ) (h0 : 0 ≤ Δ) (h1 : Δ ≤ 1 / 100)
include h0 h1

lemma orLaw_isLaw : IsLaw (orLaw Δ) := by
  have hs := sC_bounds
  refine ⟨fun y => ?_, ?_⟩
  · rcases y with ⟨a, b⟩; cases a <;> cases b <;> simp [orLaw] <;> linarith
  · rw [sum_bb]; simp [orLaw]; ring

lemma orLaw_mA (a : Bool) : mA (orLaw Δ) a = if a then qC + Δ else 1 - (qC + Δ) := by
  have h := one_sub_two_q
  cases a <;> simp [mA, orLaw] <;>
    first | linear_combination (1 / 2 : ℝ) * h | linear_combination (-1 / 2 : ℝ) * h

lemma orLaw_mB (b : Bool) : mB (orLaw Δ) b = if b then qC + Δ else 1 - (qC + Δ) := by
  have h := one_sub_two_q
  cases b <;> simp [mB, orLaw] <;>
    first | linear_combination (1 / 2 : ℝ) * h | linear_combination (-1 / 2 : ℝ) * h

lemma orLaw_cov : orLaw Δ (true, true) - mA (orLaw Δ) true * mB (orLaw Δ) true
    = 2 * kC * Δ - Δ ^ 2 := by
  rw [orLaw_mA Δ h0 h1, orLaw_mB Δ h0 h1]
  simp only [orLaw, if_true]
  have e1 := half_sub_s_sub_q_sq
  have e2 : qC = 1 - kC := rfl
  linear_combination e1 + (-2 * Δ) * e2

end

lemma kC_eq_one_sub_q : kC = 1 - qC := by unfold qC; ring

lemma q2_bounds : (0.0857 : ℝ) ≤ qC ^ 2 ∧ qC ^ 2 ≤ 0.08579 := by
  have hq := qC_bounds
  constructor <;> nlinarith only [hq.1, hq.2]

/-- Real core of the upper bound for the OR law. -/
lemma or_upper_real (Δ : ℝ) (h0 : 0 < Δ) (h1 : Δ ≤ 1 / 100) :
    Δ ^ 2 * (2 - 4 * kC * Δ + Δ ^ 2) /
        (2 * (1 / 2 - 2 * kC * Δ + Δ ^ 2) * (qC ^ 2 - 2 * sC * Δ + 2 * Δ ^ 2))
      ≤ 2 * Δ ^ 2 / qC ^ 2 + 1000 * Δ ^ 3 := by
  have hk := kC_bounds
  have hs := sC_bounds
  have hq0 := qC_pos
  obtain ⟨hq2, hq2'⟩ := q2_bounds
  have hA : 1 - 2.83 * Δ ≤ 2 * (1 / 2 - 2 * kC * Δ + Δ ^ 2) := by
    have := mul_le_mul_of_nonneg_right (by linarith only [hk.2] : 4 * kC ≤ 2.83) h0.le
    nlinarith only [this, sq_nonneg Δ]
  have hB : qC ^ 2 - 0.83 * Δ ≤ qC ^ 2 - 2 * sC * Δ + 2 * Δ ^ 2 := by
    have := mul_le_mul_of_nonneg_right (by linarith only [hs.2] : 2 * sC ≤ 0.83) h0.le
    nlinarith only [this, sq_nonneg Δ]
  have hA0 : 0 < 1 - 2.83 * Δ := by linarith only [h1]
  have hB0 : 0 < qC ^ 2 - 0.83 * Δ := by linarith only [h1, hq2]
  have hAB : (1 - 2.83 * Δ) * (qC ^ 2 - 0.83 * Δ)
      ≤ 2 * (1 / 2 - 2 * kC * Δ + Δ ^ 2) * (qC ^ 2 - 2 * sC * Δ + 2 * Δ ^ 2) :=
    mul_le_mul hA hB hB0.le (by linarith only [hA, hA0])
  have hAB2 : qC ^ 2 - 1.08 * Δ ≤ (1 - 2.83 * Δ) * (qC ^ 2 - 0.83 * Δ) := by
    have := mul_le_mul_of_nonneg_left hq2' h0.le
    have e : (1 - 2.83 * Δ) * (qC ^ 2 - 0.83 * Δ)
        = qC ^ 2 - 0.83 * Δ - 2.83 * (Δ * qC ^ 2) + 2.3489 * Δ ^ 2 := by ring
    rw [e]; linarith only [this, sq_nonneg Δ, h0]
  have hD0 : 0 < qC ^ 2 - 1.08 * Δ := by linarith only [h1, hq2]
  have hN : 0 ≤ Δ ^ 2 * (2 - 4 * kC * Δ + Δ ^ 2) := by
    have : 4 * kC * Δ ≤ 1 := by nlinarith only [hk.2, h1, h0]
    have : 0 ≤ 2 - 4 * kC * Δ + Δ ^ 2 := by nlinarith only [this, sq_nonneg Δ]
    positivity
  have hmono := div_le_div_of_nonneg_left hN hD0 (hAB2.trans hAB)
  refine hmono.trans ?_
  rw [div_le_iff₀ hD0]
  set X := 1 / qC ^ 2 with hX
  have hX1 : X ≤ 11.67 := by rw [hX, div_le_iff₀ (by positivity)]; linarith only [hq2]
  have e : (2 * Δ ^ 2 / qC ^ 2 + 1000 * Δ ^ 3) * (qC ^ 2 - 1.08 * Δ)
      = 2 * Δ ^ 2 - 2.16 * Δ ^ 3 * X + 1000 * Δ ^ 3 * qC ^ 2 - 1080 * Δ ^ 4 := by
    rw [hX]; field_simp; ring
  rw [e]
  have hD3 : 0 < Δ ^ 3 := by positivity
  have f1 := mul_le_mul_of_nonneg_left hX1 hD3.le
  have f2 := mul_le_mul_of_nonneg_left hq2 hD3.le
  have f3 : Δ ^ 4 ≤ Δ ^ 3 * (1 / 100) := by
    have := mul_le_mul_of_nonneg_left h1 hD3.le
    nlinarith only [this]
  have f4 : 0 ≤ Δ ^ 3 * (4 * kC) := mul_nonneg hD3.le (by linarith only [hk.1])
  nlinarith only [f1, f2, f3, f4, hD3]

/-- Real core of the lower bound for the OR law. -/
lemma or_lower_real (Δ : ℝ) (h0 : 0 < Δ) (h1 : Δ ≤ 1 / 100) :
    2 * Δ ^ 2 / qC ^ 2 - 1000 * Δ ^ 3 ≤
      (2 * kC * Δ - Δ ^ 2) ^ 2 / (2 * ((qC + Δ) * (1 - (qC + Δ)) * (qC + Δ) * (1 - (qC + Δ))))
      - (2 * kC * Δ - Δ ^ 2) ^ 3 / 6 *
        (1 / ((qC + Δ) * (qC + Δ)) ^ 2 + 1 / ((qC + Δ) * (1 - (qC + Δ))) ^ 2
          + 1 / ((1 - (qC + Δ)) * (qC + Δ)) ^ 2 + 1 / ((1 - (qC + Δ)) * (1 - (qC + Δ))) ^ 2) := by
  have hk := kC_bounds
  have hq := qC_bounds
  have hq0 := qC_pos
  obtain ⟨hq2, hq2'⟩ := q2_bounds
  have hkq : kC = 1 - qC := kC_eq_one_sub_q
  set m := qC + Δ with hm
  set c := 2 * kC * Δ - Δ ^ 2 with hc
  have hm0 : qC ≤ m := by rw [hm]; linarith only [h0]
  have hm1 : m ≤ 0.31 := by rw [hm]; linarith only [h1, hq.2]
  have hom1 : m ≤ 1 - m := by linarith only [hm1]
  have hc0 : 0 ≤ c := by rw [hc]; nlinarith only [hk.1, h0, h1]
  have hcle : c ≤ 1.42 * Δ := by rw [hc]; nlinarith only [hk.2, h0, h1]
  have hc2 : c ^ 2 = Δ ^ 2 * (2 - 4 * kC * Δ + Δ ^ 2) := by
    rw [hc]
    have : 4 * kC ^ 2 = 2 := by
      have := one_sub_q_sq; rw [hkq]; linarith only [this]
    linear_combination Δ ^ 2 * this
  -- first term
  have hom2 : (1 - m) ^ 2 ≤ 1 / 2 := by
    have := one_sub_q_sq
    have h := pow_le_pow_left₀ (by linarith only [hom1, hm0, hq0]) (by linarith only [hm0] :
      1 - m ≤ 1 - qC) 2
    linarith only [this, h]
  have hm0' : 0 < m := by linarith only [hm0, hq0]
  have hV : 2 * (m * (1 - m) * m * (1 - m)) ≤ m ^ 2 := by
    have e : 2 * (m * (1 - m) * m * (1 - m)) = m ^ 2 * (2 * (1 - m) ^ 2) := by ring
    rw [e]
    have := mul_le_mul_of_nonneg_left (by linarith only [hom2] : 2 * (1 - m) ^ 2 ≤ 1)
      (sq_nonneg m)
    linarith only [this]
  have hVpos : 0 < 2 * (m * (1 - m) * m * (1 - m)) := by
    have : 0 < m * (1 - m) := mul_pos hm0' (by linarith only [hom1, hm0'])
    have e : 2 * (m * (1 - m) * m * (1 - m)) = 2 * ((m * (1 - m)) * (m * (1 - m))) := by ring
    rw [e]; positivity
  have hA : c ^ 2 / m ^ 2 ≤ c ^ 2 / (2 * (m * (1 - m) * m * (1 - m))) :=
    div_le_div_of_nonneg_left (sq_nonneg c) hVpos hV
  have hT1 : 2 * Δ ^ 2 / qC ^ 2 - 500 * Δ ^ 3 ≤ c ^ 2 / m ^ 2 := by
    rw [le_div_iff₀ (by positivity), hc2]
    set X := 1 / qC with hX
    set Y := 1 / qC ^ 2 with hY
    have hX1 : X ≤ 3.42 := by rw [hX, div_le_iff₀ hq0]; linarith only [hq.1]
    have hY1 : Y ≤ 11.67 := by rw [hY, div_le_iff₀ (by positivity)]; linarith only [hq2]
    have e : (2 * Δ ^ 2 / qC ^ 2 - 500 * Δ ^ 3) * m ^ 2
        = 2 * Δ ^ 2 + 4 * Δ ^ 3 * X + 2 * Δ ^ 4 * Y - 500 * Δ ^ 3 * m ^ 2 := by
      rw [hX, hY, hm]; field_simp; ring
    rw [e]
    have hD3 : 0 < Δ ^ 3 := by positivity
    have f1 := mul_le_mul_of_nonneg_left hX1 hD3.le
    have hD4 : Δ ^ 4 ≤ Δ ^ 3 * (1 / 100) := by
      have := mul_le_mul_of_nonneg_left h1 hD3.le
      nlinarith only [this]
    have hY0 : 0 ≤ Y := by positivity
    have f2 := mul_le_mul_of_nonneg_left hY1 (by positivity : (0 : ℝ) ≤ Δ ^ 4)
    have f3 : Δ ^ 3 * qC ^ 2 ≤ Δ ^ 3 * m ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0.le hm0 2) hD3.le
    have f4 := mul_le_mul_of_nonneg_left hq2 hD3.le
    have f5 := mul_le_mul_of_nonneg_left (by linarith only [hk.2] : 4 * kC ≤ 2.83) hD3.le
    nlinarith only [f1, f2, f3, f4, f5, hD4, hD3]
  -- second term
  have hcell : ∀ x y : ℝ, m ≤ x → m ≤ y → 1 / (x * y) ^ 2 ≤ 1 / qC ^ 4 := by
    intro x y hx hy
    have hxy : qC ^ 2 ≤ x * y := by
      rw [sq]; exact mul_le_mul (by linarith only [hx, hm0]) (by linarith only [hy, hm0]) hq0.le
        (by linarith only [hx, hm0, hq0])
    have : (qC ^ 2) ^ 2 ≤ (x * y) ^ 2 := pow_le_pow_left₀ (by positivity) hxy 2
    apply one_div_le_one_div_of_le (by positivity)
    calc qC ^ 4 = (qC ^ 2) ^ 2 := by ring
      _ ≤ _ := this
  have hS : 1 / (m * m) ^ 2 + 1 / (m * (1 - m)) ^ 2 + 1 / ((1 - m) * m) ^ 2
      + 1 / ((1 - m) * (1 - m)) ^ 2 ≤ 4 / qC ^ 4 := by
    have x1 := hcell m m le_rfl le_rfl
    have x2 := hcell m (1 - m) le_rfl hom1
    have x3 := hcell (1 - m) m hom1 le_rfl
    have x4 := hcell (1 - m) (1 - m) hom1 hom1
    have e : (4 : ℝ) / qC ^ 4 = 1 / qC ^ 4 + 1 / qC ^ 4 + 1 / qC ^ 4 + 1 / qC ^ 4 := by ring
    rw [e]; exact add_le_add (add_le_add (add_le_add x1 x2) x3) x4
  have hT2 : c ^ 3 / 6 * (1 / (m * m) ^ 2 + 1 / (m * (1 - m)) ^ 2 + 1 / ((1 - m) * m) ^ 2
      + 1 / ((1 - m) * (1 - m)) ^ 2) ≤ 500 * Δ ^ 3 := by
    have h1' := mul_le_mul_of_nonneg_left hS (by positivity : (0 : ℝ) ≤ c ^ 3 / 6)
    have hc3 : c ^ 3 ≤ (1.42 * Δ) ^ 3 := pow_le_pow_left₀ hc0 hcle 3
    have hq4 : (0.0857 : ℝ) ^ 2 ≤ qC ^ 4 := by
      have := pow_le_pow_left₀ (by norm_num) hq2 2
      calc (0.0857 : ℝ) ^ 2 ≤ (qC ^ 2) ^ 2 := this
        _ = qC ^ 4 := by ring
    have h2' : c ^ 3 / 6 * (4 / qC ^ 4) ≤ 500 * Δ ^ 3 := by
      rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
      have hD3 : 0 ≤ Δ ^ 3 := by positivity
      have g1 := mul_le_mul_of_nonneg_left hq4 hD3
      have e : (1.42 * Δ) ^ 3 = 2.863288 * Δ ^ 3 := by ring
      rw [e] at hc3
      nlinarith only [hc3, g1, hD3]
    linarith only [h1', h2']
  linarith only [hA, hT1, hT2]

set_option maxHeartbeats 800000 in
/-- `|ln 2 · σ_OR(Δ) - 2Δ²/q²| ≤ 1000 Δ³` for `0 < Δ ≤ 1/100` (nats). -/
theorem orLaw_MI_bounds (Δ : ℝ) (h0 : 0 < Δ) (h1 : Δ ≤ 1 / 100) :
    |MI (orLaw Δ) - 2 * Δ ^ 2 / qC ^ 2| ≤ 1000 * Δ ^ 3 := by
  have hq := qC_bounds
  have hk := kC_bounds
  have hs := sC_bounds
  have hq0 := qC_pos
  have hlaw := orLaw_isLaw Δ h0.le h1
  have hmA := orLaw_mA Δ h0.le h1
  have hmB := orLaw_mB Δ h0.le h1
  have hcov := orLaw_cov Δ h0.le h1
  have hkq : kC = 1 - qC := kC_eq_one_sub_q
  have hc0 : 0 ≤ 2 * kC * Δ - Δ ^ 2 := by nlinarith only [hk.1, h0, h1]
  have hm1 : 0 < qC + Δ := by linarith only [hq0, h0]
  have hm2 : 0 < 1 - (qC + Δ) := by linarith only [hq.2, h1]
  rw [abs_le]; constructor
  · have hlow := mi_lower (orLaw Δ) hlaw (by rw [hmA]; simpa using hm1) (by rw [hmA]; simpa using hm2)
      (by rw [hmB]; simpa using hm1) (by rw [hmB]; simpa using hm2)
    rw [hcov, abs_of_nonneg hc0, sum_bb] at hlow
    simp only [hmA, hmB, ite_true, Bool.false_eq_true, ite_false] at hlow
    have := or_lower_real Δ h0 h1
    linarith only [this, hlow]
  · have hm2pos : 0 < (qC + Δ) ^ 2 := by positivity
    have hcm : 2 * kC * Δ - Δ ^ 2 < (qC + Δ) ^ 2 := by nlinarith only [hk.2, hq.1, h0, h1]
    have hτ1 : (2 * kC * Δ - Δ ^ 2) / (qC + Δ) ^ 2 < 1 := by rw [div_lt_one hm2pos]; exact hcm
    have hPi : ∀ x : Bool × Bool, (qC + Δ) ^ 2 ≤ mA (orLaw Δ) x.1 * mB (orLaw Δ) x.2 := by
      rintro ⟨a, b⟩; rw [hmA, hmB]
      have h3 : qC + Δ ≤ 1 - (qC + Δ) := by linarith only [hq.2, h1]
      cases a <;> cases b <;> simp only [ite_true, Bool.false_eq_true, ite_false]
      · nlinarith only [h3, hm1]
      · nlinarith only [h3, hm1]
      · nlinarith only [h3, hm1]
      · nlinarith only [h3, hm1]
    have hmi := mi_upper (orLaw Δ) hlaw _ hτ1 (by rw [hmA]; simpa using hm1)
      (by rw [hmA]; simpa using hm2) (by rw [hmB]; simpa using hm1) (by rw [hmB]; simpa using hm2)
      (fun x => by
        rw [hcov, abs_of_nonneg hc0, div_mul_eq_mul_div, le_div_iff₀ hm2pos]
        exact mul_le_mul_of_nonneg_left (hPi x) hc0)
    rw [hcov, hmA, hmA, hmB, hmB] at hmi
    simp only [ite_true, Bool.false_eq_true, ite_false] at hmi
    have hden : 2 * ((qC + Δ) * (1 - (qC + Δ)) * (qC + Δ) * (1 - (qC + Δ)))
        * (1 - (2 * kC * Δ - Δ ^ 2) / (qC + Δ) ^ 2)
        = 2 * (1 / 2 - 2 * kC * Δ + Δ ^ 2) * (qC ^ 2 - 2 * sC * Δ + 2 * Δ ^ 2) := by
      have e0 : 2 * ((qC + Δ) * (1 - (qC + Δ)) * (qC + Δ) * (1 - (qC + Δ)))
          * (1 - (2 * kC * Δ - Δ ^ 2) / (qC + Δ) ^ 2)
          = 2 * (1 - (qC + Δ)) ^ 2 * ((qC + Δ) ^ 2 - (2 * kC * Δ - Δ ^ 2)) := by
        field_simp; try ring
      have e1 : (1 - (qC + Δ)) ^ 2 = 1 / 2 - 2 * kC * Δ + Δ ^ 2 := by
        rw [hkq]; linear_combination one_sub_q_sq
      have e2 : (qC + Δ) ^ 2 - (2 * kC * Δ - Δ ^ 2) = qC ^ 2 - 2 * sC * Δ + 2 * Δ ^ 2 := by
        rw [hkq]; linear_combination (-2 * Δ) * one_sub_two_q
      rw [e0, e1, e2]
    have hc2 : (2 * kC * Δ - Δ ^ 2) ^ 2 = Δ ^ 2 * (2 - 4 * kC * Δ + Δ ^ 2) := by
      have : 4 * kC ^ 2 = 2 := by
        have := one_sub_q_sq; rw [hkq]; linarith only [this]
      linear_combination Δ ^ 2 * this
    rw [hden, hc2] at hmi
    have := or_upper_real Δ h0 h1
    linarith only [this, hmi]

set_option maxHeartbeats 1600000 in
/-- **Proposition 1(a).**  For `0 < Δ ≤ 1/100`, the OR law with deficit `Δ` gives the point
`((1+σ)/2, (1+σ)/2, 0, D_*(0) - Δ, D_*(0) - Δ)` of `R_EGC` with `σ = I(Y₁;Y₂)` (bits), and
`|σ - 2KΔ²| ≤ C Δ³` with `C = 1000/ln 2`. -/
theorem prop1a (Δ : ℝ) (h0 : 0 < Δ) (h1 : Δ ≤ 1 / 100) :
    ((1 + sigOR Δ) / 2, (1 + sigOR Δ) / 2, 0, Dstar 0 - Δ, Dstar 0 - Δ) ∈ REGC ∧
    |sigOR Δ - 2 * KC * Δ ^ 2| ≤ 1000 / Real.log 2 * Δ ^ 3 := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlaw := orLaw_isLaw Δ h0.le h1
  have hs := sC_bounds
  refine ⟨subset_closure ?_, ?_⟩
  swap
  · have hb := orLaw_MI_bounds Δ h0 h1
    have e : sigOR Δ - 2 * KC * Δ ^ 2 = (MI (orLaw Δ) - 2 * Δ ^ 2 / qC ^ 2) / Real.log 2 := by
      unfold sigOR KC; have := qC_pos; field_simp
    rw [e, abs_div, abs_of_pos hl, div_le_iff₀ hl]
    have : 1000 / Real.log 2 * Δ ^ 3 * Real.log 2 = 1000 * Δ ^ 3 := by field_simp
    linarith
  -- the EGC point
  set p := orLaw Δ
  let X : Bool × Bool → Bool := fun ω => ω.1 || ω.2
  let Y1 : Bool × Bool → Bool := fun ω => ω.1
  let Y2 : Bool × Bool → Bool := fun ω => ω.2
  let Q : Bool × Bool → Unit := fun _ => ()
  have hX : ∀ b, push X p b = 1 / 2 := by
    intro b; cases b <;> simp [push, X, p, orLaw, Fintype.sum_prod_type, Fintype.sum_bool] <;> ring
  have hQ1 : ∀ v, push Q p v = 1 := fun v => by
    simp only [push, Q, if_true]; exact hlaw.2
  have hind : ∀ b v, push (fun ω => (X ω, Q ω)) p (b, v) = push X p b * push Q p v := by
    intro b v; rw [hQ1, mul_one]; unfold push
    refine Finset.sum_congr rfl fun ω _ => ?_
    simp [Q]
  -- with trivial time sharing, conditional quantities are unconditional
  have hHQ : ∀ {A : Type} [Fintype A] [DecidableEq A] (f : Bool × Bool → A),
      Hf p (fun ω => (f ω, Q ω)) = Hf p f := fun f =>
    Hf_relabel p f _ (fun a => (a, ())) (fun a b h => (Prod.ext_iff.mp h).1) fun _ => rfl
  have hHQ0 : Hf p Q = 0 := by
    unfold Hf Hn; simp [hQ1]
  have hcond : ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
      (f : Bool × Bool → A) (g : Bool × Bool → B), CMIf p f g Q = MIf p f g := by
    intro A B _ _ _ _ f g
    unfold CMIf MIf
    rw [hHQ f, hHQ g, hHQ0]
    have : Hf p (fun ω => (f ω, g ω, Q ω)) = Hf p (fun ω => (f ω, g ω)) :=
      Hf_relabel p (fun ω => (f ω, g ω)) _ (fun t => (t.1, t.2, ()))
        (fun a b h => by simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.1) fun _ => rfl
    rw [this]; ring
  have hpushid : push (fun ω => (Y1 ω, Y2 ω)) p = p := by
    funext x; unfold push
    rw [Finset.sum_eq_single x]
    · simp [Y1, Y2]
    · intro b _ hb; rw [if_neg]; intro h; exact hb (by simpa [Y1, Y2] using h)
    · simp
  have hMI12 : MIf p Y1 Y2 = MI p := by rw [← MI_push_pair, hpushid]
  have hXZ : MIf p X (fun ω => (X ω, Y1 ω, Y2 ω)) = Real.log 2 := by
    unfold MIf
    have r : Hf p (fun ω => (X ω, (X ω, Y1 ω, Y2 ω))) = Hf p (fun ω => (X ω, Y1 ω, Y2 ω)) :=
      Hf_relabel p _ _ (fun t => (t.1, t)) (fun a b h => (Prod.ext_iff.mp h).2) fun _ => rfl
    rw [r]
    have : Hf p X = Real.log 2 := by
      unfold Hf
      have : push X p = fun _ => (1 / 2 : ℝ) := funext hX
      rw [this, Hn_unif2]
    rw [this]; ring
  -- symmetry `I(X;Y₁) = I(X;Y₂)`
  have hsymm : MIf p X Y2 = MIf p X Y1 := by
    have hσ : ∀ ω, p (Equiv.prodComm Bool Bool ω) = p ω := by
      rintro ⟨a, b⟩; cases a <;> cases b <;> simp [p, orLaw]
    unfold MIf
    have e1 : Hf p Y2 = Hf p Y1 := Hf_symm p (Equiv.prodComm Bool Bool) hσ Y1
    have e2 : Hf p (fun ω => (X ω, Y2 ω)) = Hf p (fun ω => (X ω, Y1 ω)) := by
      have := Hf_symm p (Equiv.prodComm Bool Bool) hσ (fun ω => (X ω, Y1 ω))
      rw [← this]; congr 1; funext ω; simp [X, Y1, Y2, Bool.or_comm]
    rw [e1, e2]
  have hsh := shannon_equal_rates p hlaw X X Y1 Y2 Q
  have hQr : ∀ Y : Bool × Bool → Bool, MIf p X (fun ω => (Q ω, Y ω)) = MIf p X Y := by
    intro Y; unfold MIf
    rw [Hf_relabel p Y (fun ω => (Q ω, Y ω)) (fun a => ((), a)) (fun a b h => (Prod.ext_iff.mp h).2)
      fun _ => rfl,
      Hf_relabel p (fun ω => (X ω, Y ω)) (fun ω => (X ω, (Q ω, Y ω))) (fun t => (t.1, (), t.2))
        (fun a b h => by simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.2) fun _ => rfl]
  have hXQ : MIf p X Q = 0 := by
    unfold MIf; rw [hHQ0, hHQ X]; ring
  rw [hQr, hQr, hXQ, hcond, hcond, hMI12, hXZ, hsymm] at hsh
  have hrate : MIf p X Y1 / Real.log 2 ≤ (1 + sigOR Δ) / 2 := by
    unfold sigOR
    rw [div_le_iff₀ hl]
    have : (1 + MI (orLaw Δ) / Real.log 2) / 2 * Real.log 2 = (Real.log 2 + MI p) / 2 := by
      field_simp; try rfl
    rw [this]; linarith
  refine ⟨Bool × Bool, inferInstance, Unit, inferInstance, inferInstance, p, X, X, Y1, Y2, Q, hlaw,
    hX, hind, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only; rw [hcond]; exact hrate
  · simp only; rw [hcond, hsymm]; exact hrate
  · simp only; rw [hcond, hcond, hXZ, hMI12]
    unfold sigOR
    rw [div_le_iff₀ hl]
    have : ((1 + MI (orLaw Δ) / Real.log 2) / 2 + (1 + MI (orLaw Δ) / Real.log 2) / 2)
        * Real.log 2 = Real.log 2 + MI p := by field_simp; try ring_nf; try rfl
    rw [this]
  · simp only; simp [ind]
  · simp only; rw [Dstar_zero]
    simp [p, X, Y1, ind, orLaw, Fintype.sum_prod_type, Fintype.sum_bool]
  · simp only; rw [Dstar_zero]
    simp [p, X, Y2, ind, orLaw, Fintype.sum_prod_type, Fintype.sum_bool]

end InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRate
