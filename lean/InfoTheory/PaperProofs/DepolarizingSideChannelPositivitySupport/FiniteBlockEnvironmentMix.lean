import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.EnvironmentFlag

/-! The retained reference branch of the actual perturbed environment. -/

namespace InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

open InfoTheory.PaperProofs.RegularizedReeAdditivityBounds
open scoped Matrix BigOperators ComplexOrder MatrixOrder

variable {A B E J X : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E] [Fintype J] [DecidableEq J] [Fintype X]

private def referenceWeight (t : ℝ) (j : Fin 2) : ℝ := if j = 0 then t else 1
private def referenceTraceFactor (t : ℝ) (j : Fin 2) : ℂ := if j = 0 then 1 else (1 - t : ℝ)

private lemma referenceWeight_nonneg {t : ℝ} (ht : 0 ≤ t) (j : Fin 2) :
    0 ≤ referenceWeight t j := by unfold referenceWeight; split_ifs <;> positivity

private lemma normalizedChoi_posDef_of_cp_reference
    (P Q : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) {t : ℝ}
    (ht : 0 < t) (hP : (normalizedChoi P).PosDef) (hQ : HasKrausForm (Q - (t : ℂ) • P)) :
    (normalizedChoi Q).PosDef := by
  have hDiff := (normalizedChoi_posSemidef_iff _).2 hQ
  rw [normalizedChoi_sub_smul] at hDiff
  simpa only [sub_add_cancel] using Matrix.PosDef.posSemidef_add hDiff (hP.smul ht)

private theorem exists_reference_flaggedKraus (K : E → Matrix B A ℂ) (L : J → Matrix B A ℂ)
    {t : ℝ} (ht : 0 ≤ t) (hCho : (normalizedChoi (krausLinear K)).PosDef)
    (hCP : HasKrausForm (krausLinear L - (t : ℂ) • krausLinear K))
    (hKtp : ∀ Y, (krausLinear K Y).trace = Y.trace)
    (hLtp : ∀ Y, (krausLinear L Y).trace = Y.trace) :
    ∃ F : Fin 2 → A × B → Matrix B A ℂ,
      krausLinear (F 0) = krausLinear K ∧
      krausLinear (flaggedKraus (referenceWeight t) F) = krausLinear L ∧
      ∀ j Y, (krausLinear (F j) Y).trace = referenceTraceFactor t j * Y.trace := by
  obtain ⟨K₀, hK₀, _⟩ := exists_krausColumns_isUnit K hCho
  obtain ⟨K₁, hK₁⟩ := hCP
  let F (j : Fin 2) := if j = 0 then K₀ else K₁
  have hOne : (1 : Fin 2) ≠ 0 := by decide
  refine ⟨F, ?_, ?_, ?_⟩
  · simpa [F] using hK₀.symm
  · rw [flaggedKraus_receiver _ (referenceWeight_nonneg ht), Fin.sum_univ_two]
    simp [referenceWeight, F, hOne, ← hK₀, ← hK₁] <;> abel
  · intro j Y
    fin_cases j
    · simp [F, referenceTraceFactor, ← hK₀, hKtp]
    · simp [F, referenceTraceFactor, hOne, ← hK₁, Matrix.trace_sub, Matrix.trace_smul,
        hKtp, hLtp, sub_mul]

/-- Completely positive domination by a reference channel retains its
weighted Holevo information in the actual perturbed environment. -/
theorem finite_block_environment_holevo_mix
    (K : E → Matrix B A ℂ) (L : J → Matrix B A ℂ)
    {t : ℝ} (ht : 0 < t) (hCho : (normalizedChoi (krausLinear K)).PosDef)
    (hCP : HasKrausForm (krausLinear L - (t : ℂ) • krausLinear K))
    (hKtp : ∀ Y, (krausLinear K Y).trace = Y.trace)
    (hLtp : ∀ Y, (krausLinear L Y).trace = Y.trace)
    (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (ρ : X → Matrix A A ℂ) (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    t * holevoNat p (fun x => krausComplement K (ρ x)) ≤
      holevoNat p (fun x => krausComplement L (ρ x)) := by
  obtain ⟨F, hF₀, hF, hTrace⟩ := exists_reference_flaggedKraus K L ht.le hCho hCP hKtp hLtp
  have hChoL := normalizedChoi_posDef_of_cp_reference (krausLinear K) (krausLinear L) ht hCho hCP
  have h₀ : 0 < referenceWeight t 0 := by simpa [referenceWeight] using ht
  have hFlag := holevoNat_flaggedKraus_lower p hp hp1 (referenceWeight t)
    (referenceWeight_nonneg ht.le) h₀ F (referenceTraceFactor t) hTrace ρ hρ
  have hRef := holevoNat_krausComplement_same_channel K (F 0) hF₀.symm hCho p hp ρ (fun x => (hρ x).1)
  have hEnv := holevoNat_krausComplement_same_channel L (flaggedKraus (referenceWeight t) F)
    hF.symm hChoL p hp ρ (fun x => (hρ x).1)
  rw [hRef, hEnv]
  simpa [referenceWeight] using hFlag

/-- The same actual environment comparison holds for every supported pair of
input states, including singular references. -/
theorem finite_block_environment_relative_entropy_mix
    (K : E → Matrix B A ℂ) (L : J → Matrix B A ℂ)
    {t : ℝ} (ht : 0 < t) (hCho : (normalizedChoi (krausLinear K)).PosDef)
    (hCP : HasKrausForm (krausLinear L - (t : ℂ) • krausLinear K))
    (hKtp : ∀ Y, (krausLinear K Y).trace = Y.trace)
    (hLtp : ∀ Y, (krausLinear L Y).trace = Y.trace)
    {ρ σ : Matrix A A ℂ} (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    (hSupport : suppIncluded ρ σ) :
    t * relEntNat (krausComplement K ρ) (krausComplement K σ) ≤
      relEntNat (krausComplement L ρ) (krausComplement L σ) := by
  obtain ⟨F, hF₀, hF, hTrace⟩ := exists_reference_flaggedKraus K L ht.le hCho hCP hKtp hLtp
  have hChoL := normalizedChoi_posDef_of_cp_reference (krausLinear K) (krausLinear L) ht hCho hCP
  have h₀ : 0 < referenceWeight t 0 := by simpa [referenceWeight] using ht
  have hFlag := relEntNat_flaggedKraus_lower (referenceWeight t)
    (referenceWeight_nonneg ht.le) h₀ F (referenceTraceFactor t) hTrace hρ hσ hSupport
  rw [relEntNat_krausComplement_same_channel K (F 0) hF₀.symm hCho hρ.1 hσ.1 hSupport,
    relEntNat_krausComplement_same_channel L (flaggedKraus (referenceWeight t) F)
      hF.symm hChoL hρ.1 hσ.1 hSupport]
  simpa [referenceWeight] using hFlag

run_cmd do
  for result in #[``finite_block_environment_holevo_mix,
      ``finite_block_environment_relative_entropy_mix] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
