import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.EqualWeightPruning
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.RateRounding
import Lean.Util.CollectAxioms

/-! # Distinct codebooks realize the indexed ML optimum below rate one -/

noncomputable section

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Filter Finset Set

private theorem extend_to_distinct_codebook {n M : ℕ} (C : Codebook n M) (hM : M ≤ 2 ^ n) :
    ∃ D : Codebook n M, Function.Injective D ∧ ∀ i, ∃ j, D j = C i := by
  classical
  let words := Finset.univ.image C
  have hWords : words.card ≤ M := Finset.card_image_le.trans_eq (by simp)
  have hCube : M ≤ (Finset.univ : Finset (Fin n → Bool)).card := by simpa using hM
  obtain ⟨S, hSub, _, hCard⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ words) hWords hCube
  let e := (S.equivFinOfCardEq hCard).symm
  let D : Codebook n M := fun j => (e j).1
  refine ⟨D, fun _ _ he => e.injective (Subtype.ext he), ?_⟩
  intro i
  have hi : C i ∈ S := hSub (Finset.mem_image_of_mem C (Finset.mem_univ i))
  exact ⟨e.symm ⟨C i, hi⟩, congrArg Subtype.val (e.apply_symm_apply ⟨C i, hi⟩)⟩

private theorem total_likelihood {Y : Type*} [Fintype Y] (W : BinaryDMC Y) {n M : ℕ}
    (C : Codebook n M) : (∑ y : Fin n → Y, ∑ i : Fin M, W.prodTrans (C i) y) = M := by
  have hSum (x : Fin n → Bool) : ∑ y : Fin n → Y, W.prodTrans x y = 1 := by
    simp only [BinaryDMC.prodTrans]
    rw [← Fintype.prod_sum (fun t y => W.trans (x t) y)]
    have hRow (t : Fin n) : ∑ y, W.trans (x t) y = 1 := by
      cases ht : x t
      · simpa [ht, BinaryDMC.trans] using W.P0_sum
      · simpa [ht, BinaryDMC.trans] using W.P1_sum
    simp only [hRow, Finset.prod_const_one]
  rw [Finset.sum_comm]
  simp [hSum]

private theorem Pe_le_of_surviving_words {Y : Type*} [Fintype Y] (W : BinaryDMC Y)
    {n M : ℕ} (C D : Codebook n M) (hM : 0 < M) (hCover : ∀ i, ∃ j, D j = C i) :
    Pe W D ≤ Pe W C := by
  classical
  have hU : (Finset.univ : Finset (Fin M)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hM)
  let maxLikelihood (B : Codebook n M) (y : Fin n → Y) :=
    (Finset.univ.image (fun i => W.prodTrans (B i) y)).sup' (Finset.image_nonempty.mpr hU) id
  have hMax (y : Fin n → Y) : maxLikelihood C y ≤ maxLikelihood D y := by
    apply Finset.sup'_le
    intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, hj⟩ := hCover i
    exact Finset.le_sup' id (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, by rw [hj]⟩)
  simp only [Pe, dite_eq_right hM.ne', Finset.sum_sub_distrib, total_likelihood]
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_left (Finset.sum_le_sum fun y _ => hMax y) _) (by positivity)

/-- The optimal error among codes with no repeated words. -/
def PeStarDistinct {Y : Type*} [Fintype Y] (W : BinaryDMC Y) (n M : ℕ) : ℝ :=
  sInf (Set.range (fun C : {C : Codebook n M // Function.Injective C} => Pe W C.1))

/-- Extending the range of an optimal indexed codebook preserves all prior
likelihood choices, so the published distinct-code model has the same optimum. -/
theorem PeStar_eq_distinct {Y : Type*} [Fintype Y] (W : BinaryDMC Y) {n M : ℕ}
    (hM₀ : 0 < M) (hM₁ : M ≤ 2 ^ n) : PeStar W n M = PeStarDistinct W n M := by
  classical
  obtain ⟨C, hC⟩ := PeStar_attained W n M
  obtain ⟨D, hD, hCover⟩ := extend_to_distinct_codebook C hM₁
  have hBelow : BddBelow (Set.range (fun B : Codebook n M => Pe W B)) :=
    (Set.finite_range _).bddBelow
  have hBelowDistinct : BddBelow
      (Set.range (fun B : {B : Codebook n M // Function.Injective B} => Pe W B.1)) :=
    hBelow.mono (by rintro _ ⟨B, rfl⟩; exact ⟨B.1, rfl⟩)
  have hDOpt : Pe W D = PeStar W n M :=
    le_antisymm ((Pe_le_of_surviving_words W C D hM₀ hCover).trans_eq hC.symm)
      (csInf_le hBelow ⟨D, rfl⟩)
  unfold PeStarDistinct
  refine le_antisymm (le_csInf ⟨Pe W D, ⟨D, hD⟩, rfl⟩ ?_)
    ((csInf_le hBelowDistinct ⟨⟨D, hD⟩, rfl⟩).trans_eq hDOpt)
  rintro _ ⟨B, rfl⟩
  exact csInf_le hBelow ⟨B.1, rfl⟩

def E_minus_distinct {Y : Type*} [Fintype Y] (W : BinaryDMC Y) (R : ℝ) : ℝ :=
  liminf (fun n : ℕ => -(1 / (n : ℝ)) * log2 (PeStarDistinct W n (Mn n R))) atTop

def E_plus_distinct {Y : Type*} [Fintype Y] (W : BinaryDMC Y) (R : ℝ) : ℝ :=
  limsup (fun n : ℕ => -(1 / (n : ℝ)) * log2 (PeStarDistinct W n (Mn n R))) atTop

/-- Both reliability branches agree under the two codebook conventions. -/
theorem reliability_eq_distinct {Y : Type*} [Fintype Y] (W : BinaryDMC Y) {R : ℝ}
    (hR₀ : 0 < R) (hR₁ : R ≤ 1) :
    E_minus W R = E_minus_distinct W R ∧ E_plus W R = E_plus_distinct W R := by
  have hBlock : ∀ᶠ n : ℕ in atTop, PeStar W n (Mn n R) = PeStarDistinct W n (Mn n R) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    apply PeStar_eq_distinct W ((by decide : 0 < 2).trans_le (Mn_ge_two hn hR₀))
    apply Nat.ceil_le.mpr
    push_cast
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_of_le_one_right (Nat.cast_nonneg n) hR₁)
  have hTerms := hBlock.mono fun n hn => congrArg (fun x => -(1 / (n : ℝ)) * log2 x) hn
  exact ⟨liminf_congr hTerms, limsup_congr hTerms⟩

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Lean InfoTheory.PaperProofs.BscReliabilityDelsarteLp in
run_cmd do
  for decl in #[``PeStar_eq_distinct, ``reliability_eq_distinct] do
    let extra := (← collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
