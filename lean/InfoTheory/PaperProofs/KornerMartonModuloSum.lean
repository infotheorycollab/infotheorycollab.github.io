import InfoTheory.PaperProofs.KornerMartonModuloSumSupport.Corollaries

/-!
# How far from symmetric is Körner–Marton coding optimal?

Entry module. Notation: `μ_X = E(-1)^X`, `μ_Y = E(-1)^Y`, `ρ = E(-1)^Z`, `Z = X ⊕ Y`.

* `affine_code_converse`, `affine_sum_rate_iff`: on an explicit region, the optimal sum rate of
  affine encoders (unequal ones allowed) is `2 H(Z)`, with a finite-block converse.
* `ahRate_ge_near_symmetric`, `blocklength_of_gain`, `sga_near_symmetric`, `short_block_converse`:
  close to a doubly symmetric source no `m`-letter Ahlswede–Han scheme beats `2 H(Z)`.
* `code_tradeoff`, `minSumRate_gap`, `minSumRate_gap_explicit`, `minSumRate_gap_fourth`: how much
  any code can save on `2 H(Z)`.

No published theorem is assumed: Körner–Marton achievability is proved in `KmAchievability`.
-/

open InfoTheory.Problems.KornerMartonModuloSum

namespace InfoTheory.PaperProofs.KornerMartonModuloSum

/-- The source with cell masses `(41, 9, 11, 39)/100`: `μ_X = 0`, `μ_Y = 1/25`, `ρ = 3/5`. -/
noncomputable def exampleSource : ProbDist (Bool × Bool) where
  pmf := fun s => match s with
    | (false, false) => 41 / 100
    | (false, true) => 9 / 100
    | (true, false) => 11 / 100
    | (true, true) => 39 / 100
  nonneg := by rintro ⟨_ | _, _ | _⟩ <;> norm_num
  sum_one := by rw [sum_bool_prod]; norm_num

/-- The hypotheses of the first and third theorem hold at a source that is neither symmetric nor
on the surfaces where `Z` is independent of a source. -/
theorem exampleSource_spec : muX exampleSource = 0 ∧ muY exampleSource = 1 / 25 ∧
    rhoZ exampleSource = 3 / 5 ∧ InLinearRegion exampleSource ∧ SquareRegion exampleSource ∧
    devX exampleSource ≠ 0 ∧ devY exampleSource ≠ 0 := by
  have h1 : muX exampleSource = 0 := by
    unfold muX; rw [sum_bool_prod]; simp [exampleSource, sgn]; norm_num
  have h2 : muY exampleSource = 1 / 25 := by
    unfold muY; rw [sum_bool_prod]; simp [exampleSource, sgn]; norm_num
  have h3 : rhoZ exampleSource = 3 / 5 := by
    unfold rhoZ; rw [sum_bool_prod]; simp [exampleSource, sgn]; norm_num
  have a : |(3 / 5 : ℝ)| = 3 / 5 := abs_of_pos (by norm_num)
  have b : |(1 / 25 : ℝ)| = 1 / 25 := abs_of_pos (by norm_num)
  refine ⟨h1, h2, h3, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [h3]; norm_num
  · rw [h3, a]; norm_num
  · rw [h1, h2, h3, a, zero_add, b]; norm_num
  · rw [h1, h2, h3, a, zero_sub, abs_neg, b]; norm_num
  · rw [h1, h2, h3]; norm_num
  · rintro ⟨_ | _, _ | _⟩ <;> simp only [exampleSource] <;> norm_num
  · rw [h1, h3, a]; norm_num
  · rw [h2, h3, a, b]; norm_num
  · unfold devX; rw [h1, h2, h3]; norm_num
  · unfold devY; rw [h1, h2, h3]; norm_num

end InfoTheory.PaperProofs.KornerMartonModuloSum

open Lean Elab Command InfoTheory.PaperProofs.KornerMartonModuloSum in
run_cmd do
  for result in [
      -- coordinates
      ``pmf_fourier, ``doublySymmetric_iff, ``csiszarKorner_iff,
      -- affine encoders
      ``phi_contract, ``defect_contract, ``redundancy_contract, ``ah_affine_excess,
      ``ahRate_affine_ge, ``affine_code_converse, ``affine_sum_rate_ge,
      ``exists_syndrome_code, ``affinely_achievable_entZ, ``achievable_entZ, ``affine_sum_rate_iff,
      -- Ahlswede–Han schemes near symmetric sources
      ``ahObj_excess, ``cmi_lower, ``cov_sq_le, ``exists_decoder, ``useful_lower, ``leak_le,
      ``no_gain_abstract, ``chiXZ_word, ``sepChar_word, ``ahRate_ge_near_symmetric,
      ``blocklength_of_gain, ``sga_near_symmetric, ``short_block_converse,
      -- arbitrary codes
      ``pair_contract, ``relDef_contract, ``info_contract, ``code_tradeoff, ``achievable_tradeoff,
      ``achievable_sum_ge, ``minSumRate_gap, ``minSumRate_gap_explicit, ``minSumRate_eq_of_indep,
      ``minSumRate_gap_fourth, ``minSumRate_le_two_entZ, ``one_letter_sdpi, ``exampleSource_spec] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
