import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.HighSnrUnitMargins
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Complementary slackness for the high-power unit-margin quadratic programs. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

open Filter Matrix Set
open scoped Topology

variable {n r : ℕ}

/-- Half of the derivative of the receive power with respect to each margin. -/
noncomputable def receiveMarginMultiplier (H : Matrix (Fin r) (Fin n) ℝ)
    (y : Fin r → Bool) (z : Fin r → ℝ) : Fin r → ℝ :=
  signedReceiveMargins y ((H * Hᵀ)⁻¹ *ᵥ signedReceiveMargins y z)

private theorem signedMargins_add_single (y : Fin r → Bool) (z : Fin r → ℝ)
    (i : Fin r) (t : ℝ) :
    signedReceiveMargins y (z + Pi.single i t) =
      signedReceiveMargins y z + Pi.single i (outputSign (y i) * t) := by
  classical
  funext j
  simp only [signedReceiveMargins, Pi.add_apply, mul_add]
  by_cases hij : j = i
  · subst j
    simp
  · simp [Pi.single_eq_of_ne hij]

private theorem receiveMarginPower_add_single (H : Matrix (Fin r) (Fin n) ℝ)
    (hH : Function.Surjective H.mulVec) (y : Fin r → Bool) (z : Fin r → ℝ)
    (i : Fin r) (t : ℝ) :
    receiveMarginPower H y (z + Pi.single i t) =
      receiveMarginPower H y z + 2 * receiveMarginMultiplier H y z i * t +
        (H * Hᵀ)⁻¹ i i * t ^ 2 := by
  let A := (H * Hᵀ)⁻¹
  let w := signedReceiveMargins y z
  let d : Fin r → ℝ := Pi.single i (outputSign (y i) * t)
  have hA : Aᵀ = A := by
    simp only [A, transpose_nonsing_inv, transpose_mul, transpose_transpose]
  have hsymm : w ⬝ᵥ (A *ᵥ d) = d ⬝ᵥ (A *ᵥ w) := by
    calc
      w ⬝ᵥ (A *ᵥ d) = w ⬝ᵥ (Aᵀ *ᵥ d) := by rw [hA]
      _ = d ⬝ᵥ (A *ᵥ w) := dotProduct_transpose_mulVec A w d
  have hcross : d ⬝ᵥ (A *ᵥ w) = receiveMarginMultiplier H y z i * t := by
    rw [show d = Pi.single i (outputSign (y i) * t) from rfl, single_dotProduct]
    change outputSign (y i) * t * (A *ᵥ w) i = outputSign (y i) * (A *ᵥ w) i * t
    ring
  have hsign : outputSign (y i) ^ 2 = 1 := by cases y i <;> norm_num [outputSign]
  have hdiagonal : d ⬝ᵥ (A *ᵥ d) = A i i * t ^ 2 := by
    simp only [d, single_dotProduct, mulVec, dotProduct_single]
    calc
      outputSign (y i) * t * (A i i * (outputSign (y i) * t)) =
          A i i * outputSign (y i) ^ 2 * t ^ 2 := by ring
      _ = A i i * t ^ 2 := by rw [hsign, mul_one]
  simp only [receiveMarginPower_eq_inverseGram H hH, signedMargins_add_single]
  change (w + d) ⬝ᵥ (A *ᵥ (w + d)) =
    w ⬝ᵥ (A *ᵥ w) + 2 * receiveMarginMultiplier H y z i * t + A i i * t ^ 2
  rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hsymm, hcross, hdiagonal]
  ring

/-- The unit-margin multipliers are nonnegative and vanish on slack coordinates. -/
theorem receiveMarginMultiplier_optimal (H : Matrix (Fin r) (Fin n) ℝ)
    (hH : Function.Surjective H.mulVec) (y : Fin r → Bool) {z : Fin r → ℝ}
    (hz : ∀ j, 1 ≤ z j) (hmin : IsMinOn (receiveMarginPower H y) {w | ∀ j, 1 ≤ w j} z)
    (i : Fin r) :
    0 ≤ receiveMarginMultiplier H y z i ∧ receiveMarginMultiplier H y z i * (z i - 1) = 0 := by
  let μ := receiveMarginMultiplier H y z i
  let c := (H * Hᵀ)⁻¹ i i
  let f := fun t : ℝ => receiveMarginPower H y z + (2 * μ) * t + c * t ^ 2
  have hf : HasDerivAt f (2 * μ) 0 := by
    convert ((hasDerivAt_const 0 (receiveMarginPower H y z)).add
      ((hasDerivAt_id (0 : ℝ)).const_mul (2 * μ))).add ((hasDerivAt_pow 2 0).const_mul c) using 1
    · rfl
    · norm_num
  have hline {a : ℝ} (ha : 1 - z i ≤ a) : IsMinOn f (Ici a) 0 := by
    intro t ht
    have hfeasible : ∀ j, 1 ≤ (z + (Pi.single i t : Fin r → ℝ)) j := by
      intro j
      by_cases hij : j = i
      · subst j
        simp only [Pi.add_apply, Pi.single_eq_same]
        have hat : 1 - z i ≤ t := ha.trans (show a ≤ t from ht)
        linarith only [hat]
      · simpa [Pi.single_eq_of_ne hij] using hz j
    change f 0 ≤ f t
    have hpow : receiveMarginPower H y z ≤
        receiveMarginPower H y (z + (Pi.single i t : Fin r → ℝ)) := hmin hfeasible
    rw [receiveMarginPower_add_single H hH] at hpow
    simpa [f, μ, c] using hpow
  have hcone : (1 : ℝ) ∈ posTangentConeAt (Ici (0 : ℝ)) 0 := by
    have hsub : segment ℝ (0 : ℝ) 1 ⊆ Ici 0 := by
      rw [segment_eq_Icc zero_le_one]
      exact fun _ ht => ht.1
    simpa only [sub_zero] using sub_mem_posTangentConeAt_of_segment_subset hsub
  have hμnonneg : 0 ≤ μ := by
    have hfF : HasFDerivAt f (ContinuousLinearMap.toSpanSingleton ℝ (2 * μ)) 0 := hf
    have hder := (hline (a := 0) (by linarith [hz i])).isLocalMinOn.hasFDerivWithinAt_nonneg
      hfF.hasFDerivWithinAt hcone
    have : 0 ≤ 2 * μ := by
      simpa only [ContinuousLinearMap.toSpanSingleton_apply_one] using hder
    linarith
  refine ⟨hμnonneg, ?_⟩
  rcases (hz i).eq_or_lt with heq | hlt
  · simp [← heq]
  · have ha : 1 - z i < 0 := sub_neg.mpr hlt
    have hmem : Ici (1 - z i) ∈ 𝓝 (0 : ℝ) := mem_of_superset (Ioi_mem_nhds ha) Ioi_subset_Ici_self
    have hzero := ((hline (a := 1 - z i) le_rfl).isLocalMin hmem).hasDerivAt_eq_zero hf
    have hμ : μ = 0 := by linarith
    change μ * (z i - 1) = 0
    rw [hμ, zero_mul]

/-- The minimum orthant power is the sum of the active KKT multipliers. -/
theorem receiveMarginPower_eq_sum_multipliers (H : Matrix (Fin r) (Fin n) ℝ)
    (hH : Function.Surjective H.mulVec) (y : Fin r → Bool) {z : Fin r → ℝ}
    (hz : ∀ j, 1 ≤ z j) (hmin : IsMinOn (receiveMarginPower H y) {w | ∀ j, 1 ≤ w j} z) :
    receiveMarginPower H y z = ∑ i, receiveMarginMultiplier H y z i := by
  rw [receiveMarginPower_eq_inverseGram H hH, dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  have h := (receiveMarginMultiplier_optimal H hH y hz hmin i).2
  have heq : receiveMarginMultiplier H y z i * z i = receiveMarginMultiplier H y z i := by
    nlinarith only [h]
  calc
    signedReceiveMargins y z i * ((H * Hᵀ)⁻¹ *ᵥ signedReceiveMargins y z) i =
        receiveMarginMultiplier H y z i * z i := by
      unfold receiveMarginMultiplier
      rw [show signedReceiveMargins y z i = outputSign (y i) * z i from rfl]
      change outputSign (y i) * z i * ((H * Hᵀ)⁻¹ *ᵥ signedReceiveMargins y z) i =
        outputSign (y i) * ((H * Hᵀ)⁻¹ *ᵥ signedReceiveMargins y z) i * z i
      ring
    _ = receiveMarginMultiplier H y z i := heq

end InfoTheory.PaperProofs.OneBitMimoConstellations

open InfoTheory.PaperProofs.OneBitMimoConstellations in
run_cmd do
  for result in [``receiveMarginMultiplier_optimal, ``receiveMarginPower_eq_sum_multipliers] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
