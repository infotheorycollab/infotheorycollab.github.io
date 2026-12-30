import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.ReedMullerBiasSet
import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.PartitionRate

/-! Arithmetic bounds for the bias-doubling level. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open Finset Set

noncomputable def biasDoublingBound (β : ℝ) : ℕ := ⌊binaryLog (1/β)⌋₊

theorem dyadic_bias_le_one_iff {β : ℝ} (hβ : β ∈ Set.Ioc 0 1) (i : ℕ) :
    (2:ℝ)^i*β ≤ 1 ↔ i ≤ biasDoublingBound β := by
  have hRec : 1 ≤ 1/β := (le_div_iff₀ hβ.1).2 (by simpa using hβ.2)
  have hLog₀ : 0 ≤ binaryLog (1/β) :=
    div_nonneg (Real.log_nonneg hRec) (Real.log_nonneg (by norm_num))
  have hiLog : binaryLog ((2:ℝ)^i) = (i:ℝ) := by
    rw [← Real.rpow_natCast,binaryLog_rpow_two]
  rw [← le_div_iff₀ hβ.1,biasDoublingBound,Nat.le_floor_iff hLog₀,← hiLog]
  unfold binaryLog
  rw [div_le_div_iff_of_pos_right (Real.log_pos (by norm_num : (1:ℝ) < 2))]
  exact (Real.log_le_log_iff (by positivity) (by positivity)).symm

/-- The largest bias doubling exists, is bounded by the dyadic
threshold, and reaches that threshold exactly when the doubled bias
at the threshold is attainable. -/
theorem reedMuller_bias_doubling_greatest {d : ℕ} {β : ℝ} (hβ : β ∈ Set.Ioc 0 1)
    (hAt : β ∈ reedMullerBiasSet d) :
    ∃ t : ℕ, IsGreatest {i : ℕ | (2:ℝ)^i*β ∈ reedMullerBiasSet d} t ∧
      t ≤ biasDoublingBound β ∧
      (t = biasDoublingBound β ↔ (2:ℝ)^(biasDoublingBound β)*β ∈ reedMullerBiasSet d) := by
  classical
  let e := biasDoublingBound β
  let S := (Finset.range (e+1)).filter fun i => (2:ℝ)^i*β ∈ reedMullerBiasSet d
  have hS (i : ℕ) : i ∈ S ↔ (2:ℝ)^i*β ∈ reedMullerBiasSet d := by
    rw [Finset.mem_filter]
    constructor
    · exact And.right
    · intro hi
      refine ⟨Finset.mem_range.2 (Nat.lt_succ_of_le ((dyadic_bias_le_one_iff hβ i).1 ?_)),hi⟩
      exact reedMullerBiasSet_le_one d hi
  have hne : S.Nonempty := ⟨0,(hS 0).2 (by simpa using hAt)⟩
  obtain ⟨t,ht,hSup⟩ := Finset.exists_mem_eq_sup S hne id
  have htAt := (hS t).1 ht
  have htMax {i : ℕ} (hi : (2:ℝ)^i*β ∈ reedMullerBiasSet d) : i ≤ t := by
    have h := Finset.le_sup (f := id) ((hS i).2 hi)
    rw [hSup] at h
    exact h
  have htE := (dyadic_bias_le_one_iff hβ t).1 (reedMullerBiasSet_le_one d htAt)
  exact ⟨t,⟨htAt,fun _ hi => htMax hi⟩,htE,
    ⟨fun he => he ▸ htAt,fun he => le_antisymm htE (htMax he)⟩⟩

/-- The low-weight bias consequence of the Kasami–Tokura classification,
used as a named published premise. Here the bias is strictly above
the threshold corresponding to twice the minimum distance. -/
def KasamiTokuraLowWeightBias : Prop :=
  ∀ d ≥ 2, ∀ γ ∈ reedMullerBiasSet d, 1-2/(2:ℝ)^(d-1) < γ →
    γ = 1 ∨ ∃ μ ≥ 1, γ = 1-2/(2:ℝ)^(d-1)+2/((2:ℝ)^(d-1)*(2:ℝ)^μ)

open Lean in
run_cmd do
  for name in #[``dyadic_bias_le_one_iff, ``reedMuller_bias_doubling_greatest] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
