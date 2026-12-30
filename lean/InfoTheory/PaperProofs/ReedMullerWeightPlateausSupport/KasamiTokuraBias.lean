import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.BiasDoublingArithmetic
import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.ReserveAtoms

/-! Attaining the Kasami–Tokura bias values and the doubling matching test. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open InfoTheory.Problems.ReedMullerCapacityGeneralDmc
open CssStabilizerGvBarriers ReedMullerGeneralDmc Set

theorem one_mem_reedMullerBiasSet (d : ℕ) : (1:ℝ) ∈ reedMullerBiasSet d :=
  ⟨0,0,Submodule.zero_mem _,by rw [bias_eq_one_sub_twice_weight]; simp [rmWordWeight]⟩

/-- Prefixing the XOR of bilinear pairs by the indicator of an all-one
prefix attains every nonconstant Kasami–Tokura bias value. -/
theorem kasamiTokura_bias_progression_attainable {d : ℕ} (hd : 2 ≤ d) (μ : ℕ) :
    1-2/(2:ℝ)^(d-1)+2/((2:ℝ)^(d-1)*(2:ℝ)^μ) ∈ reedMullerBiasSet d := by
  obtain ⟨g,hg,hBias⟩ := exists_bilinear_padded_word (m := 0) (d := 2)
    (f := (0 : BitVector 0 → ZMod 2)) (by decide) (Submodule.zero_mem _) μ
  let M := (2:ℝ)^(d-1)
  let F := prefixWord (1 : BitVector (d-2)) g
  have hZero : booleanBias (0 : BitVector 0 → ZMod 2) = 1 := by
    rw [bias_eq_one_sub_twice_weight]
    simp [rmWordWeight]
  have hCode : F ∈ reedMullerCode ((d-2)+(0+2*μ)) d := by
    have he : 2+(d-2) = d := by omega
    simpa only [he] using prefixWord_mem (1 : BitVector (d-2)) hg
  refine ⟨_,F,hCode,?_⟩
  have hShift : M = 2*(2:ℝ)^(d-2) := by
    unfold M
    rw [show d-1 = (d-2)+1 by omega,pow_succ,mul_comm]
  have hScale : (2:ℝ)^((d-2)+(0+2*μ)) = (2:ℝ)^(d-2)*(2:ℝ)^(0+2*μ) := pow_add _ _ _
  rw [hZero,bias_eq_one_sub_twice_weight] at hBias
  rw [bias_eq_one_sub_twice_weight,show rmWordWeight F = rmWordWeight g by exact prefixWord_weight _ _,
    hScale,mul_comm ((2:ℝ)^(d-2)) ((2:ℝ)^(0+2*μ)),← div_div,
    show (2:ℝ)^(d-1) = M by rfl,hShift]
  have he : 2*((rmWordWeight g:ℝ)/(2:ℝ)^(0+2*μ)) = 1-1/(2:ℝ)^μ := by linarith
  rw [← mul_div_assoc,he]
  field_simp <;> ring

theorem biasDoubling_top_strict_window {β : ℝ} (hβ : β ∈ Ioc 0 1) :
    (2:ℝ)^(biasDoublingBound β)*β ∈ Ioc (1/2) 1 := by
  let e := biasDoublingBound β
  have hLower : 1 < (2:ℝ)^(e+1)*β := by
    by_contra! h
    have he := (dyadic_bias_le_one_iff hβ (e+1)).1 h
    omega
  rw [pow_succ] at hLower
  exact ⟨by linarith,(dyadic_bias_le_one_iff hβ e).2 le_rfl⟩

/-- In the Kasami–Tokura window the exact and cumulative coefficients
match exactly when the top doubled bias belongs to the classified
progression or equals one. -/
theorem biasDoubling_kasamiTokura_matching (hKT : KasamiTokuraLowWeightBias)
    {d t : ℕ} (hd : 2 ≤ d) {β : ℝ} (hβ : β ∈ Ioc 0 1)
    (ht : IsGreatest {i : ℕ | (2:ℝ)^i*β ∈ reedMullerBiasSet d} t)
    (hWin : 1-2/(2:ℝ)^(d-1) < (2:ℝ)^(biasDoublingBound β)*β) :
    t = biasDoublingBound β ↔
      (2:ℝ)^(biasDoublingBound β)*β = 1 ∨
        ∃ μ ≥ 1, (2:ℝ)^(biasDoublingBound β)*β =
          1-2/(2:ℝ)^(d-1)+2/((2:ℝ)^(d-1)*(2:ℝ)^μ) := by
  have htE := (dyadic_bias_le_one_iff hβ t).1 (reedMullerBiasSet_le_one d ht.1)
  constructor
  · intro h
    exact hKT d hd _ (h ▸ ht.1) hWin
  · intro h
    have hb : (2:ℝ)^(biasDoublingBound β)*β ∈ reedMullerBiasSet d := by
      rcases h with he | ⟨μ,_,he⟩
      · rw [he]
        exact one_mem_reedMullerBiasSet d
      · rw [he]
        exact kasamiTokura_bias_progression_attainable hd μ
    exact le_antisymm htE (ht.2 hb)

theorem cubic_biasDoubling_matching (hKT : KasamiTokuraLowWeightBias)
    {β : ℝ} (hβ : β ∈ Ioc 0 1) {t : ℕ}
    (ht : IsGreatest {i : ℕ | (2:ℝ)^i*β ∈ reedMullerBiasSet 3} t) :
    t = biasDoublingBound β ↔ (2:ℝ)^(biasDoublingBound β)*β = 1 ∨
      ∃ μ ≥ 1, (2:ℝ)^(biasDoublingBound β)*β = 1/2+1/(2:ℝ)^(μ+1) := by
  have h := biasDoubling_kasamiTokura_matching hKT (d := 3) (by decide) hβ ht
    (by rw [show (1:ℝ)-2/(2:ℝ)^(3-1:ℕ) = 1/2 by norm_num]; exact (biasDoubling_top_strict_window hβ).1)
  have he (μ : ℕ) : (1:ℝ)-2/(2:ℝ)^(3-1:ℕ)+2/((2:ℝ)^(3-1:ℕ)*(2:ℝ)^μ) =
      1/2+1/(2:ℝ)^(μ+1) := by
    rw [pow_succ]
    norm_num <;> field_simp <;> ring
  simpa only [he] using h

open Lean in
run_cmd do
  for name in #[``kasamiTokura_bias_progression_attainable, ``biasDoubling_top_strict_window,
      ``biasDoubling_kasamiTokura_matching, ``cubic_biasDoubling_matching] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
