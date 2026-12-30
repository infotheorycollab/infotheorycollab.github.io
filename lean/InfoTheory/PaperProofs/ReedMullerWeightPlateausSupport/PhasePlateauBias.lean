import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.KasamiTokuraBias
import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.PhaseHeights

/-! The explicit attainable phase biases at every degree and plateau height. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open InfoTheory.Problems.ReedMullerCapacityGeneralDmc
open CssStabilizerGvBarriers ReedMullerGeneralDmc Set

private theorem phaseSize_ge_four {d : ℕ} (hd : 3 ≤ d) : 4 ≤ (2:ℕ)^(d-1) := by
  change 2^2 ≤ 2^(d-1)
  exact Nat.pow_le_pow_right (by decide) (by omega)

noncomputable def degreePhaseExponent (d : ℕ) (hd : 3 ≤ d) : ℕ :=
  phaseExponent (phaseSize_ge_four hd)

noncomputable def degreePhaseBias (d : ℕ) (hd : 3 ≤ d) : ℝ :=
  (1-1/(2:ℝ)^(d-1))^(degreePhaseExponent d hd)

noncomputable def degreePhaseWeight (d : ℕ) (hd : 3 ≤ d) (r : ℕ) : ℝ :=
  (1-degreePhaseBias d hd/(2:ℝ)^r)/2

theorem degree_phase_bias_bounds {d : ℕ} (hd : 3 ≤ d) :
    3 ≤ degreePhaseExponent d hd ∧ degreePhaseExponent d hd ≤ (2:ℕ)^(d-1)-1 ∧
      (1-1/(2:ℝ)^(d-1))/2 ≤ degreePhaseBias d hd ∧ degreePhaseBias d hd < 1/2 := by
  simpa only [degreePhaseExponent,degreePhaseBias,Nat.cast_pow,Nat.cast_ofNat]
    using phase_exponent_window (phaseSize_ge_four hd)

theorem degreePhaseWeight_base_range {d : ℕ} (hd : 3 ≤ d) :
    degreePhaseWeight d hd 0 ∈ Ioc (1/4) (1/4+1/(4*(2:ℝ)^(d-1))) := by
  have ⟨_,_,hLo,hHi⟩ := degree_phase_bias_bounds hd
  simp only [degreePhaseWeight,pow_zero,div_one]
  have he : 1/(4*(2:ℝ)^(d-1)) = (1/(2:ℝ)^(d-1))/4 := by
    rw [mul_comm,← div_div]
  rw [he]
  exact ⟨by linarith,by linarith⟩

theorem degreePhaseWeight_attainable {d : ℕ} (hd : 3 ≤ d) (r : ℕ) :
    reedMullerAttainable d (degreePhaseWeight d hd r) := by
  let k := degreePhaseExponent d hd
  let f := phaseMonomialWord d k
  have hCode := phaseMonomialWord_mem d k
  have hBias : booleanBias f = degreePhaseBias d hd := by
    have he : 2/(2:ℝ)^d = 1/(2:ℝ)^(d-1) := by
      conv_lhs => rw [show d=(d-1)+1 by omega,pow_succ]
      field_simp
    rw [phaseMonomialWord_bias,he]
    rfl
  obtain ⟨g,hg,hgBias⟩ := exists_bilinear_padded_word (by omega : 2 ≤ d) hCode r
  apply (reedMullerAttainable_iff d _).2
  exact ⟨_,g,hg,by rw [hgBias,hBias]; unfold degreePhaseWeight; ring⟩

/-- The doubled base phase bias is not attainable by any degree-`d`
Reed–Muller word. The only external input is the low-weight consequence
of the Kasami–Tokura classification. -/
theorem degreePhaseBias_double_not_attainable (hKT : KasamiTokuraLowWeightBias)
    {d : ℕ} (hd : 3 ≤ d) :
    2*degreePhaseBias d hd ∉ reedMullerBiasSet d := by
  obtain ⟨hkLo,hkHi,hLo,hHi⟩ := degree_phase_bias_bounds hd
  have hInv : 0 < 1/(2:ℝ)^(d-1) := by positivity
  have hβWin : 1-2/(2:ℝ)^(d-1) < 2*degreePhaseBias d hd := by
    rw [show (2:ℝ)/(2:ℝ)^(d-1) = 2*(1/(2:ℝ)^(d-1)) by ring]
    linarith
  intro h
  rcases hKT d (by omega) _ h hβWin with he | ⟨μ,hμ,he⟩
  · linarith
  · have h' := phase_excludes_doubled_bias (s := d-1) (k := degreePhaseExponent d hd)
      (by omega) hkLo (by have hp := phaseSize_ge_four hd; omega) hμ
    exact h' (by simpa only [degreePhaseBias,Nat.cast_pow,Nat.cast_ofNat] using he)

/-- At height `r` the exact bias-doubling index is `r`, and the
weight threshold allows one more doubling, giving index `r+1`. -/
theorem degreePhaseWeight_coefficients (hKT : KasamiTokuraLowWeightBias)
    {d : ℕ} (hd : 3 ≤ d) (r : ℕ) :
    let β := degreePhaseBias d hd/(2:ℝ)^r
    IsGreatest {i : ℕ | (2:ℝ)^i*β ∈ reedMullerBiasSet d} r ∧
    IsGreatest {i : ℕ | (2:ℝ)^i*β ≤ 1} (r+1) := by
  obtain ⟨_,_,hβLo,hβHi⟩ := degree_phase_bias_bounds hd
  have hβ : degreePhaseBias d hd ∈ reedMullerBiasSet d := by
    have h := (reedMullerAttainable_iff d _).1 (degreePhaseWeight_attainable hd 0)
    rw [show (1:ℝ)-2*degreePhaseWeight d hd 0 = degreePhaseBias d hd by
      simp only [degreePhaseWeight,pow_zero,div_one]; ring] at h
    exact h
  have hPow : (4:ℝ) ≤ (2:ℝ)^(d-1) := by exact_mod_cast phaseSize_ge_four hd
  have hInv := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<4) hPow
  exact phase_height_coefficients hβ (reedMullerBiasSet_le_one d) (by linarith) hβHi
    (degreePhaseBias_double_not_attainable hKT hd) r

open Lean in
run_cmd do
  for name in #[``degree_phase_bias_bounds, ``degreePhaseWeight_base_range, ``degreePhaseWeight_attainable,
      ``degreePhaseBias_double_not_attainable, ``degreePhaseWeight_coefficients] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
