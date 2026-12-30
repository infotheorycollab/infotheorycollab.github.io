import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.LowerTailMultiplier

/-! Transfer the inclusive tail estimates to the exact failure events in print. -/

open Finset
open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

/-- A failure occurs strictly outside the closed target weight range. -/
def strictConcatenationFailure {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k m n K g : ℕ} (iso : F ≃+ (Fin k → ZMod 2)) (G : Matrix (Fin k) (Fin m) (ZMod 2))
    (C : AbstractAGCode F n K g) (δ : ℝ) (twoSided : Bool) (α : Fin n → F) : Prop :=
  ∃ f ∈ C.code, f ≠ 0 ∧
    let W := (concatWt (fun a => innerEncode G (iso a)) α f : ℝ)
    let N := (n : ℝ) * (m : ℝ)
    W < δ * N ∨ (twoSided = true ∧ (1 - δ) * N < W)

/-- The inclusive estimate also bounds the printed independent-multiplier
failure probability, whose event has strict tail inequalities. -/
theorem independentStrictFailure_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k m n K g : ℕ} (iso : F ≃+ (Fin k → ZMod 2)) (G : Matrix (Fin k) (Fin m) (ZMod 2))
    (C : AbstractAGCode F n K g) (δ : ℝ) :
    (((Fintype.card F : ℝ) - 1) ^ n)⁻¹ *
      ((univ.filter (fun α : Fin n → {a : F // a ≠ 0} =>
        strictConcatenationFailure iso G C δ true (fun i => (α i).val))).card : ℝ) ≤
    independentFailureFraction iso G C δ := by
  have hQ : (1 : ℝ) ≤ Fintype.card F := by exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos (α := F)))
  unfold independentFailureFraction
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (pow_nonneg (sub_nonneg.mpr hQ) _))
  apply Nat.cast_le.mpr
  apply card_le_card
  intro α hα
  obtain ⟨f, hf, hf0, hLo | ⟨_, hHi⟩⟩ := (mem_filter.mp hα).2
  · exact mem_filter.mpr ⟨mem_univ _, f, hf, hf0, Or.inl hLo.le⟩
  · exact mem_filter.mpr ⟨mem_univ _, f, hf, hf0, Or.inr hHi.le⟩

/-- For either AG sampler the strict failure event is bounded by the inclusive
tail estimate. Conditioning on a nonzero seed decreases its exact mass. -/
theorem agStrictFailure_condition_and_bound {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k m n K g Kmult t : ℕ} (iso : F ≃+ (Fin k → ZMod 2)) (G : Matrix (Fin k) (Fin m) (ZMod 2))
    (Cout : AbstractAGCode F n K g) (Cmult : AbstractAGCode F n Kmult g) (ht : t ≤ Kmult - g)
    {δ : ℝ} (hδ : 0 < δ) (hm : 0 < m) (twoSided : Bool) :
    let μ := agCode_tWiseIndep Cmult ht
    let bad := univ.filter (strictConcatenationFailure iso G Cout δ twoSided)
    let mass := ∑ α ∈ bad, μ.pmf α
    (∑ α ∈ bad.erase 0, μ.pmf α) / (1 - μ.pmf 0) ≤ mass ∧
      mass ≤ if twoSided then dualMultiplierFailureFraction iso G Cout Cmult ht δ
        else lowerTailMultiplierFailureFraction iso G Cout Cmult ht δ := by
  intro μ bad mass
  let Q := Fintype.card F
  have hQ : 2 ≤ Q := Fintype.one_lt_card
  have hCount : Fintype.card Cout.code = Q ^ K := by
    rw [Module.card_eq_pow_finrank (K := F), Cout.finrank_eq]
  have hGt : 1 < Fintype.card Cout.code := by
    rw [hCount]
    exact hQ.trans (Nat.le_self_pow (by have := Cout.hK_pos; omega) Q)
  obtain ⟨f, hf⟩ := Fintype.exists_ne_of_one_lt_card hGt (0 : Cout.code)
  have hBad : (0 : Fin n → F) ∈ bad := by
    refine mem_filter.mpr ⟨mem_univ _, f.1, f.2, fun hz => hf (Subtype.ext hz), Or.inl ?_⟩
    have hWt : concatWt (fun a => innerEncode G (iso a)) 0 f.1 = 0 := by
      simp [concatWt, innerEncode, hammingWt_zero]
    have hn : 0 < n := zero_le.trans_lt Cout.hmu_lt
    rw [hWt, Nat.cast_zero]
    positivity
  have hPower : 2 ≤ Q ^ Kmult := hQ.trans (Nat.le_self_pow (by have := Cmult.hK_pos; omega) Q)
  have hPowerReal : (2 : ℝ) ≤ (Q : ℝ) ^ Kmult := by exact_mod_cast hPower
  have hμ0 : μ.pmf 0 < 1 := by
    change (if (0 : Fin n → F) ∈ Cmult.code then ((Q : ℝ) ^ Kmult)⁻¹ else 0) < 1
    rw [ite_eq_left Cmult.code.zero_mem]
    exact (inv_lt_one₀ (by linarith only [hPowerReal])).mpr (by linarith only [hPowerReal])
  have hMass : mass ≤ 1 := by
    rw [← μ.sum_eq_one]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun α _ _ => μ.nonneg α)
  constructor
  · have hSum : (∑ α ∈ bad.erase 0, μ.pmf α) + μ.pmf 0 = mass := sum_erase_add bad μ.pmf hBad
    rw [div_le_iff₀ (sub_pos.mpr hμ0)]
    nlinarith only [hSum, mul_nonneg (μ.nonneg 0) (sub_nonneg.mpr hMass)]
  · cases twoSided with
    | false =>
      change mass ≤ lowerTailMultiplierFailureFraction iso G Cout Cmult ht δ
      unfold lowerTailMultiplierFailureFraction
      refine sum_le_sum_of_subset_of_nonneg ?_ fun α _ _ => μ.nonneg α
      intro α hα
      obtain ⟨f, hf, hf0, hLo | ⟨hBoth, _⟩⟩ := (mem_filter.mp hα).2
      · exact mem_filter.mpr ⟨mem_univ _, f, hf, hf0, hLo.le⟩
      · cases hBoth
    | true =>
      change mass ≤ dualMultiplierFailureFraction iso G Cout Cmult ht δ
      unfold dualMultiplierFailureFraction
      refine sum_le_sum_of_subset_of_nonneg ?_ fun α _ _ => μ.nonneg α
      intro α hα
      obtain ⟨f, hf, hf0, hLo | ⟨_, hHi⟩⟩ := (mem_filter.mp hα).2
      · exact mem_filter.mpr ⟨mem_univ _, f, hf, hf0, Or.inl hLo.le⟩
      · exact mem_filter.mpr ⟨mem_univ _, f, hf, hf0, Or.inr hHi.le⟩

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  for decl in [``independentStrictFailure_le, ``agStrictFailure_condition_and_bound] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
