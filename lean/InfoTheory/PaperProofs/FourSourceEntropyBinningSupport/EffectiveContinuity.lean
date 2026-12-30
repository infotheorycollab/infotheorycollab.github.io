import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.Structural
import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.ComputeLog

/-! Rational precision selection for the support continuity bound in Proposition 1(b). -/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.FourSourceEntropyBinning

open InfoTheory.PaperProofs.Dmbc (entropy_modulus)

private theorem fanoBound_quadratic_radius (k : ℕ) {d t : ℝ} (hd : 0 ≤ d) (ht : 0 < t) (ht1 : t ≤ 1)
    (hdt : d ≤ t * t) : fanoBound k d ≤ (8 + 2 * (k : ℝ)) * t := by
  unfold fanoBound
  split_ifs with hk
  · positivity
  let a := min d (1 - 1 / (k : ℝ))
  have hkR : 2 ≤ (k : ℝ) := by exact_mod_cast (show 2 ≤ k by omega)
  have hkpos : 0 < (k : ℝ) := by linarith
  have hcap : 0 ≤ 1 - 1 / (k : ℝ) := by
    apply sub_nonneg.mpr
    rw [div_le_iff₀ hkpos]
    linarith
  have ha0 : 0 ≤ a := le_min hd hcap
  have haSq : a ≤ t * t := (min_le_left _ _).trans hdt
  have ha_t : a ≤ t := haSq.trans (by nlinarith [mul_le_mul_of_nonneg_left ht1 ht.le])
  have ha1 : a ≤ 1 := ha_t.trans ht1
  have h₀ := entropy_modulus (x := a) (y := 0) (t := t) ⟨ha0, ha1⟩ (by simp) ht
    (by simpa [abs_of_nonneg ha0] using haSq)
  have h₁ := entropy_modulus (x := 1 - a) (y := 1) (t := t)
    ⟨sub_nonneg.mpr ha1, sub_le_self _ ha0⟩ (by simp) ht (by
      rw [show 1 - a - 1 = -a by ring, abs_neg, abs_of_nonneg ha0]
      exact haSq)
  have hbinary : binaryEntropy a ≤ 8 * t := by
    have hzero : negPLogP 0 = 0 := by simp [negPLogP]
    have hone : negPLogP 1 = 0 := by simp [negPLogP, log2]
    rw [hzero, sub_zero] at h₀
    rw [hone, sub_zero] at h₁
    unfold binaryEntropy
    linarith [(le_abs_self _).trans h₀, (le_abs_self _).trans h₁]
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at h ⊢
    linarith
  have hlog : log2 ((k : ℝ) - 1) ≤ 2 * (k : ℝ) := by
    unfold log2
    apply (div_le_iff₀ (by linarith : 0 < Real.log 2)).mpr
    have h := Real.log_le_sub_one_of_pos (by linarith : 0 < (k : ℝ) - 1)
    linarith [mul_le_mul_of_nonneg_left hlog2 (show 0 ≤ 2 * (k : ℝ) by positivity)]
  change binaryEntropy a + a * log2 ((k : ℝ) - 1) ≤ _
  linarith [mul_le_mul_of_nonneg_left hlog ha0,
    mul_le_mul_of_nonneg_right ha_t (show 0 ≤ 2 * (k : ℝ) by positivity)]

/-- An explicit rational radius for approximating the support to tolerance `ε`. -/
def rationalSupportRadius (sizes : Fin 4 → ℕ) (w : Fin 4 → ℚ) (ε : ℚ) : ℚ :=
  let t := min 1 (ε / (1 + ∑ j, |w j| * (8 + 2 * (sizes j : ℚ))))
  t ^ 2 / 3

theorem rationalSupportRadius_bounds (sizes : Fin 4 → ℕ) (w : Fin 4 → ℚ) {ε : ℚ} (hε : 0 < ε) :
    0 < rationalSupportRadius sizes w ε ∧ rationalSupportRadius sizes w ε ≤ 1 / 3 := by
  let C : ℚ := ∑ j : Fin 4, |w j| * (8 + 2 * (sizes j : ℚ))
  let t : ℚ := min 1 (ε / (1 + C))
  have hC : 0 ≤ C := Finset.sum_nonneg fun j _ => by positivity
  have ht0 : 0 < t := lt_min (by norm_num) (div_pos hε (by linarith))
  have ht1 : t ≤ 1 := min_le_left _ _
  change 0 < t ^ 2 / 3 ∧ t ^ 2 / 3 ≤ 1 / 3
  exact ⟨by positivity, by nlinarith [mul_le_mul_of_nonneg_left ht1 ht0.le]⟩

/-- The rational radius suffices uniformly over all probability tables on the same alphabets. -/
theorem rationalSupportRadius_error {X : Type} {Y : Fin 3 → Type} [Fintype X] [∀ j, Fintype (Y j)]
    (P Q : ProbDist (X × (∀ j : Fin 3, Y j))) (w : Fin 4 → ℚ) {ε : ℚ} (hε : 0 < ε)
    (h : tvDistance P Q ≤ (rationalSupportRadius (Fin.cases (Fintype.card X) fun j => Fintype.card (Y j)) w ε : ℝ)) :
    |kSourceSupport P (fun j => (w j : ℝ)) - kSourceSupport Q (fun j => (w j : ℝ))| ≤ (ε : ℝ) := by
  let sizes : Fin 4 → ℕ := Fin.cases (Fintype.card X) fun j => Fintype.card (Y j)
  let C : ℝ := ∑ j : Fin 4, |(w j : ℝ)| * (8 + 2 * (sizes j : ℝ))
  let t : ℝ := min 1 ((ε : ℝ) / (1 + C))
  have ht_cast : (rationalSupportRadius sizes w ε : ℝ) = t ^ 2 / 3 := by
    simp only [rationalSupportRadius, t, C, Rat.cast_div, Rat.cast_pow, Rat.cast_min, Rat.cast_one,
      Rat.cast_add, Rat.cast_mul, Rat.cast_sum, Rat.cast_abs, Rat.cast_natCast, Rat.cast_ofNat]
  change tvDistance P Q ≤ (rationalSupportRadius sizes w ε : ℝ) at h
  rw [ht_cast] at h
  have hC : 0 ≤ C := Finset.sum_nonneg fun j _ => by positivity
  have hεR : 0 < (ε : ℝ) := by exact_mod_cast hε
  have ht0 : 0 < t := lt_min (by norm_num) (div_pos hεR (by linarith))
  have ht1 : t ≤ 1 := min_le_left _ _
  have hnorm : C * t ≤ (ε : ℝ) := by
    have ht := (le_div_iff₀ (by linarith : 0 < 1 + C)).mp
      (show t ≤ (ε : ℝ) / (1 + C) from min_le_right _ _)
    nlinarith
  have hδ : 0 ≤ tvDistance P Q := tvDistance_nonneg _ _
  have hδ₀ := fanoBound_quadratic_radius (Fintype.card X) hδ ht0 ht1 (by nlinarith [sq_nonneg t])
  have hδ_j (j : Fin 3) := fanoBound_quadratic_radius (Fintype.card (Y j)) (by linarith : 0 ≤ 3 * tvDistance P Q)
    ht0 ht1 (by nlinarith)
  refine (coupling_continuity_bound P Q (fun j => (w j : ℝ))).trans ?_
  calc _ ≤ |(w 0 : ℝ)| * ((8 + 2 * (Fintype.card X : ℝ)) * t) +
        ∑ j : Fin 3, |(w j.succ : ℝ)| * ((8 + 2 * (Fintype.card (Y j) : ℝ)) * t) :=
        add_le_add (mul_le_mul_of_nonneg_left hδ₀ (abs_nonneg _))
          (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hδ_j j) (abs_nonneg _))
    _ = C * t := by
      simp only [C, Fin.sum_univ_succ, sizes, Fin.cases_zero, Fin.cases_succ, add_mul, Finset.sum_mul, mul_assoc]
    _ ≤ (ε : ℝ) := hnorm

open Lean in
run_cmd do
  for decl in [``rationalSupportRadius_error, ``rationalSupportRadius_bounds] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FourSourceEntropyBinning
