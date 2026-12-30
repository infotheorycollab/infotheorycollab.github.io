import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.PhaseArithmetic

/-! Arithmetic coefficients on each scaled phase-drop plateau. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open Set

theorem phase_height_coefficients {B : Set ℝ} {β : ℝ}
    (hβ : β ∈ B) (hupper : B ⊆ Iic 1)
    (hβlo : 1/4 < β) (hβhi : β < 1/2) (hnot : 2*β ∉ B) (r : ℕ) :
    IsGreatest {i : ℕ | (2:ℝ)^i * (β / 2^r) ∈ B} r ∧
    IsGreatest {i : ℕ | (2:ℝ)^i * (β / 2^r) ≤ 1} (r+1) := by
  have hpos : 0 < (2:ℝ)^r := by positivity
  have hβp : 0 < β := by linarith
  have hscale (i : ℕ) : (2:ℝ)^(r+i) * (β / 2^r) = 2^i * β := by
    rw [pow_add]
    field_simp [hpos.ne'] <;> ring
  have hhigh {i : ℕ} (hi : r+2 ≤ i) : 1 < (2:ℝ)^i * (β / 2^r) := by
    calc
      1 < (4:ℝ)*β := by linarith
      _ = (2:ℝ)^(r+2) * (β / 2^r) := by rw [hscale]; norm_num
      _ ≤ (2:ℝ)^i * (β / 2^r) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi) (by positivity)
  constructor
  · constructor
    · change (2:ℝ)^r * (β / 2^r) ∈ B
      have he : (2:ℝ)^r * (β / 2^r) = β := by simpa using hscale 0
      rwa [he]
    · intro i hi
      change (2:ℝ)^i * (β / 2^r) ∈ B at hi
      by_contra! hri
      rcases eq_or_lt_of_le (show r+1 ≤ i by omega) with he | hgt
      · subst i
        rw [hscale, pow_one] at hi
        exact hnot hi
      · exact (hhigh (show r+2 ≤ i by omega)).not_ge (hupper hi)
  · constructor
    · change (2:ℝ)^(r+1) * (β / 2^r) ≤ 1
      rw [hscale, pow_one]
      linarith
    · intro i hi
      change (2:ℝ)^i * (β / 2^r) ≤ 1 at hi
      by_contra! hri
      exact (hhigh (show r+2 ≤ i by omega)).not_ge hi

theorem cubic_phase_value (h4 : 4 ≤ (4:ℕ)) :
    phaseExponent h4 = 3 ∧
    (1 - ((1:ℝ) - 1/4)^phaseExponent h4)/2 = 37/128 := by
  obtain ⟨hl,hu,_,_⟩ := phase_exponent_window h4
  have he : phaseExponent h4 = 3 := by omega
  exact ⟨he,by norm_num [he]⟩

open Lean in
run_cmd do
  for name in #[``phase_height_coefficients, ``cubic_phase_value] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
