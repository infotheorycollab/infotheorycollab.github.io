import InfoTheory.PaperProofs.QuenchedRenyiResolvabilitySupport.Threshold

/-!
# Theorem 5: the binary identity channel

For `W = I₂` and `P = (q, 1-q)` one has `P_Y = P` and `a_r(x) = P(x)^{1-r}`, so
`Z_r(s) = ∑ₓ P(x)^{1+s(1-r)}`. All separation claims reduce to elementary rational
inequalities.
-/

open scoped BigOperators
open Finset Real

namespace InfoTheory.PaperProofs.QuenchedRenyiResolvability

/-- Binary input law `(q, 1-q)`. -/
noncomputable def binP (q : ℝ) : Fin 2 → ℝ := ![q, 1 - q]

/-- Noiseless binary channel. -/
noncomputable def idW : Fin 2 → Fin 2 → ℝ := fun x y => if x = y then 1 else 0

section Binary

variable {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)

include hq0 hq1

omit hq0 hq1 in
theorem binP_zero : binP q 0 = q := rfl

omit hq0 hq1 in
theorem binP_one : binP q 1 = 1 - q := rfl

theorem binP_pos : ∀ x, 0 < binP q x := by
  intro x; fin_cases x <;> simp [binP] <;> linarith

theorem binP_sum : ∑ x, binP q x = 1 := by
  simp [binP, Fin.sum_univ_two]

omit hq0 hq1 in
theorem idW_nonneg : ∀ x y, 0 ≤ idW x y := by
  intro x y; unfold idW; split_ifs <;> norm_num

omit hq0 hq1 in
theorem idW_sum : ∀ x, ∑ y, idW x y = 1 := by
  intro x; unfold idW; simp

omit hq0 hq1 in
theorem id_outLaw (y : Fin 2) : outLaw (binP q) idW y = binP q y := by
  unfold outLaw idW; simp

theorem id_outLaw_pos : ∀ y, 0 < outLaw (binP q) idW y := by
  intro y; rw [id_outLaw]; exact binP_pos hq0 hq1 y

theorem id_nondeg : NonDegenerate (binP q) idW := by
  refine ⟨0, 1, ?_⟩
  rw [id_outLaw]
  have h0 : idW (0 : Fin 2) 1 = 0 := by simp [idW]
  rw [h0, binP_one]
  intro h
  linarith

theorem id_aMom {r : ℝ} (hr : 0 < r) (x : Fin 2) :
    aMom (binP q) idW r x = binP q x ^ (1 - r) := by
  have hpos := binP_pos hq0 hq1
  unfold aMom lrMoment lr
  simp_rw [id_outLaw]
  have e : ∀ y, binP q y * (idW x y / binP q y) ^ r =
      if x = y then binP q x ^ (1 - r) else 0 := by
    intro y
    unfold idW
    split_ifs with h
    · subst h
      rw [div_rpow zero_le_one (hpos _).le, one_rpow, rpow_sub (hpos _), rpow_one, mul_one_div]
    · rw [zero_div, zero_rpow hr.ne', mul_zero]
  simp_rw [e]
  simp

theorem id_Zf {r : ℝ} (hr : 0 < r) (s : ℝ) :
    Zf (binP q) idW r s = q ^ (1 + s * (1 - r)) + (1 - q) ^ (1 + s * (1 - r)) := by
  have hpos := binP_pos hq0 hq1
  unfold Zf
  simp_rw [id_aMom hq0 hq1 hr]
  rw [Fin.sum_univ_two]
  have e : ∀ x : Fin 2, binP q x * (binP q x ^ (1 - r)) ^ s = binP q x ^ (1 + s * (1 - r)) := by
    intro x
    rw [← rpow_mul (hpos x).le, rpow_add (hpos x), rpow_one]
    ring_nf
  rw [e 0, e 1, binP_zero, binP_one]

end Binary

/-! ### Numerical facts -/

theorem logb2_lt_of_lt_pow {x : ℝ} (hx : 0 < x) {k m : ℕ} (hk : 0 < k)
    (h : x ^ k < (2:ℝ) ^ m) : Real.logb 2 x < (m:ℝ) / k := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have := Real.logb_lt_logb (b := 2) (by norm_num) (pow_pos hx k) h
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this
  rw [lt_div_iff₀ hk']; linarith

theorem lt_logb2_of_pow_lt {x : ℝ} {k m : ℕ} (hk : 0 < k)
    (h : (2:ℝ) ^ m < x ^ k) : (m:ℝ) / k < Real.logb 2 x := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) h
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this
  rw [div_lt_iff₀ hk']; linarith

section P64

/-- `P = (1/64, 63/64)`. -/
theorem q64_0 : (0:ℝ) < 1 / 64 := by norm_num
theorem q64_1 : (1:ℝ) / 64 < 1 := by norm_num

theorem Z2_one_64 : Zf (binP (1 / 64)) idW 2 1 = 2 := by
  rw [id_Zf q64_0 q64_1 (by norm_num)]
  norm_num

theorem Z3_one_64 : Zf (binP (1 / 64)) idW 3 1 = 64 + 64 / 63 := by
  rw [id_Zf q64_0 q64_1 (by norm_num)]
  norm_num [rpow_neg_one]

theorem Z3_half_64 : Zf (binP (1 / 64)) idW 3 (1 / 2) = 2 := by
  rw [id_Zf q64_0 q64_1 (by norm_num)]
  norm_num

theorem Z2_56_64 : Zf (binP (1 / 64)) idW 2 (5 / 6) < 3 / 2 := by
  rw [id_Zf q64_0 q64_1 (by norm_num)]
  have e : (1:ℝ) + 5 / 6 * (1 - 2) = 1 / 6 := by norm_num
  rw [e]
  have h1 : ((1:ℝ) / 64) ^ ((1:ℝ) / 6) = 1 / 2 := by
    rw [show (1:ℝ) / 64 = (1 / 2) ^ (6:ℝ) by norm_num, ← rpow_mul (by norm_num)]
    norm_num
  have h2 : (1 - (1:ℝ) / 64) ^ ((1:ℝ) / 6) < 1 :=
    rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  linarith

theorem Z2_56_64_pos : 0 < Zf (binP (1 / 64)) idW 2 (5 / 6) := by
  rw [id_Zf q64_0 q64_1 (by norm_num)]
  exact add_pos (rpow_pos_of_pos (by norm_num) _) (rpow_pos_of_pos (by norm_num) _)

theorem logb_three_halves : Real.logb 2 (3 / 2) < 3 / 5 := by
  have := logb2_lt_of_lt_pow (x := 3 / 2) (k := 5) (m := 3) (by norm_num) (by norm_num)
    (by norm_num)
  norm_num at this ⊢ <;> linarith

theorem D3_64_bounds : 3 < Djoint (binP (1 / 64)) idW 3 ∧ Djoint (binP (1 / 64)) idW 3 < 13 / 4 := by
  unfold Djoint
  rw [Z3_one_64]
  have hlo : (6:ℝ) < Real.logb 2 (64 + 64 / 63) := by
    have := lt_logb2_of_pow_lt (x := 64 + 64 / 63) (k := 1) (m := 6) (by norm_num) (by norm_num)
    norm_num at this ⊢ <;> linarith
  have hhi : Real.logb 2 (64 + 64 / 63) < 13 / 2 := by
    have := logb2_lt_of_lt_pow (x := 64 + 64 / 63) (k := 2) (m := 13) (by norm_num)
      (by norm_num) (by norm_num)
    norm_num at this ⊢ <;> linarith
  constructor <;> linarith

theorem D2_64 : Djoint (binP (1 / 64)) idW 2 = 1 := by
  unfold Djoint; rw [Z2_one_64]; norm_num

/-- Theorem 5(1). -/
theorem sep_alpha3 :
    3 < Djoint (binP (1 / 64)) idW 3 ∧ Djoint (binP (1 / 64)) idW 3 < 13 / 4 ∧
      5 / 8 ≤ Eiid (binP (1 / 64)) idW 3 (13 / 4) ∧
      Eann (binP (1 / 64)) idW 3 (13 / 4) < 1 / 2 := by
  have hP := binP_pos q64_0 q64_1
  have hP1 := binP_sum (q := 1 / 64) q64_0 q64_1
  have hν := id_outLaw_pos q64_0 q64_1
  obtain ⟨h1, h2⟩ := D3_64_bounds
  refine ⟨h1, h2, ?_, ?_⟩
  · have e2 := phi_le_Edual (binP (1 / 64)) hP hP1 idW idW_nonneg idW_sum hν (le_refl (2:ℝ))
      (13 / 4) (s := 1) ⟨zero_le_one, le_rfl⟩
    have e3 := phi_le_Edual (binP (1 / 64)) hP hP1 idW idW_nonneg idW_sum hν (by norm_num : (2:ℝ) ≤ 3)
      (13 / 4) (s := 1 / 2) ⟨by norm_num, by norm_num⟩
    unfold phi at e2 e3
    rw [Z2_one_64] at e2
    rw [Z3_half_64] at e3
    norm_num at e2 e3
    unfold Eiid
    exact le_trans (le_min (by linarith) (by linarith)) (le_max_left _ _)
  · unfold Eann
    refine lt_of_le_of_lt (min_le_right _ _) ?_
    unfold phi
    rw [Z3_one_64]
    have hlo : (6:ℝ) < Real.logb 2 (64 + 64 / 63) := by
      have := lt_logb2_of_pow_lt (x := 64 + 64 / 63) (k := 1) (m := 6) (by norm_num) (by norm_num)
      norm_num at this ⊢ <;> linarith
    have e : ((1:ℝ) * 3 - 1) * (13 / 4) = 13 / 2 := by norm_num
    rw [e]; linarith

/-- Theorem 5(2). -/
theorem sep_alpha2 :
    Rqu (binP (1 / 64)) idW 2 ≤ 3 / 2 * Real.logb 2 (3 / 2) ∧
      3 / 2 * Real.logb 2 (3 / 2) < 1 ∧ Djoint (binP (1 / 64)) idW 2 = 1 ∧
      4 / 5 - Real.logb 2 (3 / 2) < Eiid (binP (1 / 64)) idW 2 (6 / 5) ∧
      1 / 5 < 4 / 5 - Real.logb 2 (3 / 2) ∧ Eann (binP (1 / 64)) idW 2 (6 / 5) = 1 / 5 := by
  have hP := binP_pos q64_0 q64_1
  have hP1 := binP_sum (q := 1 / 64) q64_0 q64_1
  have hν := id_outLaw_pos q64_0 q64_1
  have hZ := Z2_56_64
  have hZ0 := Z2_56_64_pos
  have hlogZ : Real.logb 2 (Zf (binP (1 / 64)) idW 2 (5 / 6)) < Real.logb 2 (3 / 2) :=
    Real.logb_lt_logb (by norm_num) hZ0 hZ
  have hl := logb_three_halves
  refine ⟨?_, by linarith, D2_64, ?_, by linarith, ?_⟩
  · unfold Rqu
    rw [max_self]
    have := csInf_le (Rth_set_bdd (binP (1 / 64)) hP hP1 idW idW_nonneg idW_sum hν le_rfl)
      ⟨5 / 6, ⟨by norm_num, by norm_num⟩, rfl⟩
    refine le_trans this ?_
    simp only
    rw [show (5:ℝ) / 6 * 2 - 1 = 2 / 3 by norm_num]
    rw [div_le_iff₀ (by norm_num)]
    linarith
  · have e2 := phi_le_Edual (binP (1 / 64)) hP hP1 idW idW_nonneg idW_sum hν (le_refl (2:ℝ))
      (6 / 5) (s := 5 / 6) ⟨by norm_num, by norm_num⟩
    unfold phi at e2
    unfold Eiid
    rw [min_self]
    refine lt_of_lt_of_le ?_ (le_max_left _ _)
    have : (5 / 6 * 2 - 1 : ℝ) * (6 / 5) = 4 / 5 := by norm_num
    linarith
  · unfold Eann phi
    rw [min_self, Z2_one_64]
    norm_num

/-- Theorem 5(3). -/
theorem sep_three_way :
    3 / 2 < Rqu (binP (1 / 64)) idW 3 ∧ Rqu (binP (1 / 64)) idW 3 ≤ 2 ∧
      3 < Djoint (binP (1 / 64)) idW 3 := by
  have hP := binP_pos q64_0 q64_1
  have hP1 := binP_sum (q := 1 / 64) q64_0 q64_1
  have hν := id_outLaw_pos q64_0 q64_1
  refine ⟨?_, ?_, D3_64_bounds.1⟩
  · -- primal certificate at `V = (3/8, 5/8)`
    refine lt_of_lt_of_le ?_ (le_max_right _ _)
    apply lt_of_Edual_neg (binP (1 / 64)) hP hP1 idW idW_nonneg idW_sum hν (by norm_num)
    obtain ⟨s, hs, hG, he, -⟩ := Edual_isGreatest (binP (1 / 64)) hP hP1 idW idW_nonneg idW_sum hν
      (by norm_num : (2:ℝ) ≤ 3) (3 / 2)
    set V : Fin 2 → ℝ := ![3 / 8, 5 / 8]
    have hV0 : V 0 = 3 / 8 := rfl
    have hV1 : V 1 = 5 / 8 := rfl
    have hV : V ∈ simplex (Fin 2) := by
      show (∀ x, 0 ≤ V x) ∧ ∑ x, V x = 1
      refine ⟨fun x => ?_, ?_⟩
      · fin_cases x
        · show (0:ℝ) ≤ V 0
          rw [hV0]; norm_num
        · show (0:ℝ) ≤ V 1
          rw [hV1]; norm_num
      · rw [Fin.sum_univ_two, hV0, hV1]; norm_num
    have hwd := weak_duality (binP (1 / 64)) hP hP1 idW idW_nonneg idW_sum hν
      (by norm_num : (2:ℝ) ≤ 3) (R := 3 / 2) hs hV
    rw [he]
    have ha0 : aMom (binP (1 / 64)) idW 3 0 = 64 ^ 2 := by
      rw [id_aMom q64_0 q64_1 (by norm_num), binP_zero]
      rw [show (1:ℝ) - 3 = -2 by norm_num, rpow_neg (by norm_num)]
      norm_num
    have ha1 : aMom (binP (1 / 64)) idW 3 1 = (64 / 63) ^ 2 := by
      rw [id_aMom q64_0 q64_1 (by norm_num), binP_one]
      rw [show (1:ℝ) - 3 = -2 by norm_num, rpow_neg (by norm_num)]
      norm_num
    have hh : 9 / 2 < hfun (binP (1 / 64)) idW 3 V := by
      unfold hfun
      rw [Fin.sum_univ_two, ha0, ha1, hV0, hV1]
      have h12 : Real.logb 2 ((64:ℝ) ^ 2) = 12 := by
        rw [show ((64:ℝ) ^ 2) = 2 ^ (12:ℝ) by norm_num, Real.logb_rpow (by norm_num) (by norm_num)]
      have hpos : 0 < Real.logb 2 (((64:ℝ) / 63) ^ 2) :=
        Real.logb_pos (by norm_num) (by norm_num)
      rw [h12]; nlinarith
    have hkl : klb V (binP (1 / 64)) < 3 / 2 := by
      unfold klb
      rw [Fin.sum_univ_two, hV0, hV1, binP_zero, binP_one]
      have e1 : (3:ℝ) / 8 / (1 / 64) = 24 := by norm_num
      have e2 : (5:ℝ) / 8 / (1 - 1 / 64) = 40 / 63 := by norm_num
      rw [e1, e2]
      have hprod : Real.logb 2 ((24:ℝ) ^ 3 * ((40:ℝ) / 63) ^ 5) < 12 := by
        have := logb2_lt_of_lt_pow (x := (24:ℝ) ^ 3 * ((40:ℝ) / 63) ^ 5) (k := 1) (m := 12)
          (by positivity) (by norm_num) (by norm_num)
        norm_num at this ⊢ <;> linarith
      rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow] at hprod
      push_cast at hprod
      linarith
    unfold primalObj at hwd
    rw [max_eq_right (by linarith)] at hwd
    linarith
  · unfold Rqu
    apply max_le
    · -- `R_{2,th} < 1`
      have := (sep_alpha2).1
      unfold Rqu at this; rw [max_self] at this
      have hl := logb_three_halves
      linarith
    · have := csInf_le (Rth_set_bdd (binP (1 / 64)) hP hP1 idW idW_nonneg idW_sum hν
        (by norm_num : (2:ℝ) ≤ 3)) ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
      refine le_trans this ?_
      simp only
      rw [Z3_half_64]
      norm_num

end P64

section P16

theorem q16_0 : (0:ℝ) < 1 / 16 := by norm_num
theorem q16_1 : (1:ℝ) / 16 < 1 := by norm_num

theorem Z3_58_16 : Zf (binP (1 / 16)) idW 3 (5 / 8) ≤ 181 / 60 := by
  rw [id_Zf q16_0 q16_1 (by norm_num)]
  rw [show (1:ℝ) + 5 / 8 * (1 - 3) = -(1 / 4) by norm_num]
  have h1 : ((1:ℝ) / 16) ^ (-(1 / 4 : ℝ)) = 2 := by
    rw [rpow_neg (by norm_num), show (1:ℝ) / 16 = (1 / 2) ^ (4:ℝ) by norm_num,
      ← rpow_mul (by norm_num)]
    norm_num
  have h2 : (1 - (1:ℝ) / 16) ^ (-(1 / 4 : ℝ)) ≤ 61 / 60 := by
    rw [rpow_neg (by norm_num), ← inv_rpow (by norm_num),
      show (1 - (1:ℝ) / 16)⁻¹ = 1 + 1 / 15 by norm_num]
    have := rpow_one_add_le_one_add_mul_self (s := (1:ℝ) / 15) (p := 1 / 4) (by norm_num)
      (by norm_num) (by norm_num)
    linarith
  linarith

theorem D3_16 : 2 < Djoint (binP (1 / 16)) idW 3 := by
  unfold Djoint
  rw [id_Zf q16_0 q16_1 (by norm_num)]
  rw [show (1:ℝ) + 1 * (1 - 3) = -1 by norm_num]
  have : (4:ℝ) < Real.logb 2 (((1:ℝ) / 16) ^ (-1:ℝ) + (1 - 1 / 16) ^ (-1:ℝ)) := by
    rw [rpow_neg_one, rpow_neg_one]
    have := lt_logb2_of_pow_lt (x := ((1:ℝ) / 16)⁻¹ + (1 - 1 / 16)⁻¹) (k := 1) (m := 4)
      (by norm_num) (by norm_num)
    norm_num at this ⊢ <;> linarith
  rw [lt_div_iff₀ (by norm_num)]
  linarith

/-- Theorem 5(4), quenched part: `E_iid(37/20, 3) > 3/160` while `D_3 - R > 3/20`. -/
theorem sep_decay :
    3 / 160 < Eiid (binP (1 / 16)) idW 3 (37 / 20) ∧
      3 / 20 < Djoint (binP (1 / 16)) idW 3 - 37 / 20 := by
  have hP := binP_pos q16_0 q16_1
  have hP1 := binP_sum (q := 1 / 16) q16_0 q16_1
  have hν := id_outLaw_pos q16_0 q16_1
  refine ⟨?_, by linarith [D3_16]⟩
  have e2 := phi_le_Edual (binP (1 / 16)) hP hP1 idW idW_nonneg idW_sum hν (le_refl (2:ℝ))
    (37 / 20) (s := 1) ⟨zero_le_one, le_rfl⟩
  have e3 := phi_le_Edual (binP (1 / 16)) hP hP1 idW idW_nonneg idW_sum hν (by norm_num : (2:ℝ) ≤ 3)
    (37 / 20) (s := 5 / 8) ⟨by norm_num, by norm_num⟩
  have hZ2 : Zf (binP (1 / 16)) idW 2 1 = 2 := by
    rw [id_Zf q16_0 q16_1 (by norm_num)]; norm_num
  have hZ3 := Z3_58_16
  have hZ3pos : 0 < Zf (binP (1 / 16)) idW 3 (5 / 8) := by
    rw [id_Zf q16_0 q16_1 (by norm_num)]
    exact add_pos (rpow_pos_of_pos (by norm_num) _) (rpow_pos_of_pos (by norm_num) _)
  have hlog : Real.logb 2 (Zf (binP (1 / 16)) idW 3 (5 / 8)) < 8 / 5 := by
    refine lt_of_le_of_lt (Real.logb_le_logb_of_le (by norm_num) hZ3pos hZ3) ?_
    have := logb2_lt_of_lt_pow (x := 181 / 60) (k := 5) (m := 8) (by norm_num) (by norm_num)
      (by norm_num)
    norm_num at this ⊢ <;> linarith
  unfold phi at e2 e3
  rw [hZ2] at e2
  norm_num at e2
  unfold Eiid
  refine lt_of_lt_of_le ?_ (le_max_left _ _)
  apply lt_min
  · linarith
  · have : (5 / 8 * 3 - 1 : ℝ) * (37 / 20) = 259 / 160 := by norm_num
    linarith

end P16

end InfoTheory.PaperProofs.QuenchedRenyiResolvability
