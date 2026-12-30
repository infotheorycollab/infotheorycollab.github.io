import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.MaximalCoupling
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.BinaryMixtureEntropy

/-! Exact finite-message leakage control from total variation to independence. -/

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

open InfoTheory.PaperProofs.FadingBcStochasticOrders

private theorem normalize_probability_of_nonzero {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (hμ : μ univ ≠ 0) :
    IsProbabilityMeasure ((μ univ)⁻¹ • μ) := by
  constructor
  rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hμ (measure_ne_top _ _)]

/-- The exact leakage budget from Step 3 in nats. The discrepancy is half the
Mathlib total variation norm of the real and independent joint measures. -/
theorem uniform_message_leakage_le_entropy_tv {M Y : Type*} [Fintype M]
    [MeasurableSpace M] [MeasurableSingletonClass M] [StandardBorelSpace M] [MeasurableSpace Y]
    (P : Measure (M × Y)) [IsProbabilityMeasure P]
    (U : Measure M) [IsProbabilityMeasure U] (N : Measure Y) [IsProbabilityMeasure N]
    (hM : 0 < Fintype.card M) (hU : ∀ m : M, U {m} = (Fintype.card M : ℝ≥0∞)⁻¹)
    (hPM : P.fst = U) :
    let δ := tvDist P (U.prod N) / 2
    jointInformation P ≤ ENNReal.ofReal (Real.binEntropy δ + δ * Real.log (Fintype.card M : ℝ)) := by
  let Q := U.prod N
  let δ := tvDist P Q / 2
  let logM := Real.log (Fintype.card M : ℝ)
  change jointInformation P ≤ ENNReal.ofReal (Real.binEntropy δ + δ * logM)
  rw [jointInformation, hPM]
  obtain ⟨s, hs, C, L, R, hP, hQ, _, _, hd, hreal⟩ := half_tv_common_part P Q
  change (L univ).toReal = δ at hreal
  have hL : IsFiniteMeasure L := isFiniteMeasure_of_le P
    ((Measure.le_add_right le_rfl : L ≤ L + C).trans_eq hP)
  have hR : IsFiniteMeasure R := isFiniteMeasure_of_le Q
    ((Measure.le_add_right le_rfl : R ≤ R + C).trans_eq hQ)
  have hC : IsFiniteMeasure C := isFiniteMeasure_of_le P
    ((Measure.le_add_left le_rfl : C ≤ L + C).trans_eq hP)
  have hdL : ENNReal.ofReal δ = L univ := by
    rw [← hreal, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hdR : ENNReal.ofReal δ = R univ := hdL.trans hd
  have hmass : L univ + C univ = 1 := by rw [← Measure.add_apply, hP, measure_univ]
  have hmass' := congrArg ENNReal.toReal hmass
  rw [ENNReal.toReal_add (measure_ne_top L _) (measure_ne_top C _), ENNReal.toReal_one,
    hreal] at hmass'
  change δ + (C univ).toReal = 1 at hmass'
  have hmassC : (C univ).toReal = 1-δ := by linarith
  have hdC : ENNReal.ofReal (1-δ) = C univ := by
    rw [← hmassC, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hδ₀ : 0 ≤ δ := by rw [← hreal]; exact ENNReal.toReal_nonneg
  have hδ₁ : δ ≤ 1 := by linarith [ENNReal.toReal_nonneg (a := C univ)]
  have hzQ : klDiv Q (U.prod Q.snd) = 0 := by
    simp [Q, Measure.snd_prod, klDiv_self]
  rcases hδ₀.eq_or_lt with hzero | hpos
  · have hL0 : L = 0 := Measure.measure_univ_eq_zero.mp (by rw [← hdL, ← hzero]; simp)
    have hR0 : R = 0 := Measure.measure_univ_eq_zero.mp (by rw [← hdR, ← hzero]; simp)
    have he : P = Q := (by simpa [hL0] using hP.symm : P = C).trans (by simpa [hR0] using hQ)
    simp [he, hzQ, ← hzero]
  rcases hδ₁.eq_or_lt with hone | hlt
  · simpa only [hone, Real.binEntropy_one, one_mul, zero_add] using
      finite_message_kl_uniform_le P U hM hU
  let A := (C univ)⁻¹ • C
  let B := (L univ)⁻¹ • L
  let D := (R univ)⁻¹ • R
  have hca : C univ ≠ 0 := by rw [← hdC]; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hlt)).ne'
  have hlb : L univ ≠ 0 := by rw [← hdL]; exact (ENNReal.ofReal_pos.mpr hpos).ne'
  have hrd : R univ ≠ 0 := by rw [← hdR]; exact (ENNReal.ofReal_pos.mpr hpos).ne'
  have hA := normalize_probability_of_nonzero C hca
  have hB := normalize_probability_of_nonzero L hlb
  have hD := normalize_probability_of_nonzero R hrd
  have ha : ENNReal.ofReal (1-δ) • A = C := by
    rw [hdC, show A = (C univ)⁻¹ • C from rfl, smul_smul,
      ENNReal.mul_inv_cancel hca (measure_ne_top _ _), one_smul]
  have hb : ENNReal.ofReal δ • B = L := by
    rw [hdL, show B = (L univ)⁻¹ • L from rfl, smul_smul,
      ENNReal.mul_inv_cancel hlb (measure_ne_top _ _), one_smul]
  have hc : ENNReal.ofReal δ • D = R := by
    rw [hdR, show D = (R univ)⁻¹ • R from rfl, smul_smul,
      ENNReal.mul_inv_cancel hrd (measure_ne_top _ _), one_smul]
  have hmixP : binaryLawMix δ A B = P := by rw [binaryLawMix, ha, hb, add_comm, hP]
  have hmixQ : binaryLawMix δ A D = Q := by rw [binaryLawMix, ha, hc, add_comm, hQ]
  obtain ⟨hupperP, _⟩ := binary_mixture_conditionalKL_bounds δ hpos hlt A B U
  obtain ⟨_, hupperQ⟩ := binary_mixture_conditionalKL_bounds δ hpos hlt A D U
  rw [hmixP] at hupperP
  rw [hmixQ, hzQ, zero_add] at hupperQ
  refine hupperP.trans ?_
  have hlog : 0 ≤ logM := Real.log_nonneg (by exact_mod_cast Nat.succ_le_iff.mpr hM)
  rw [ENNReal.ofReal_add (Real.binEntropy_nonneg hδ₀ hδ₁) (mul_nonneg hδ₀ hlog),
    ENNReal.ofReal_mul hδ₀]
  apply add_le_add (le_self_add.trans hupperQ)
  have h := finite_message_kl_uniform_le B U hM hU
  gcongr

open Lean in
run_cmd do
  let axioms ← Lean.collectAxioms ``uniform_message_leakage_le_entropy_tv
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "uniform_message_leakage_le_entropy_tv depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
