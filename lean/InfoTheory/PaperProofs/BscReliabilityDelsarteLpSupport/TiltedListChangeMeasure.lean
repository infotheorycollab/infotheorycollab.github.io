import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.TiltedListPartition
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.TiltedDivergences
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Lean.Util.CollectAxioms

/-!
# Finite tilted list change of measure

The good set enforces both likelihood-ratio bounds. On this set the
reference law bounds list success and the original channel bounds
list failure.
-/

noncomputable section

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Finset Set

variable {Y : Type*} [Fintype Y]

/-- The product reference output law. -/
def tiltedBlockQ (W : BinaryDMC Y) {h : ℕ} (y : Fin h → Y) : ℝ :=
  ∏ t, tiltedQ W (y t)

/-- The product tilted channel's output law at the given input word. -/
def tiltedBlockV (W : BinaryDMC Y) {h : ℕ} (x : Fin h → Bool) (y : Fin h → Y) : ℝ :=
  ∏ t, tiltedV W (x t) (y t)

theorem tiltedBlockQ_sum (W : BinaryDMC Y) (h : ℕ) :
    ∑ y : Fin h → Y, tiltedBlockQ W y = 1 := by
  unfold tiltedBlockQ
  rw [← Fintype.prod_sum (fun (_ : Fin h) y => tiltedQ W y)]
  simp only [tiltedQ_sum, Finset.prod_const_one]

theorem tiltedBlockV_sum (W : BinaryDMC Y) {h : ℕ} (x : Fin h → Bool) :
    ∑ y : Fin h → Y, tiltedBlockV W x y = 1 := by
  unfold tiltedBlockV
  rw [← Fintype.prod_sum (fun (t : Fin h) y => tiltedV W (x t) y)]
  simp only [tiltedV_sum, Finset.prod_const_one]

private lemma tiltedBlockQ_nonneg (W : BinaryDMC Y) {h : ℕ} (y : Fin h → Y) : 0 ≤ tiltedBlockQ W y :=
  Finset.prod_nonneg fun t _ => tiltedQ_nonneg W (y t)

private lemma tiltedBlockV_nonneg (W : BinaryDMC Y) {h : ℕ} (x : Fin h → Bool) (y : Fin h → Y) :
    0 ≤ tiltedBlockV W x y := Finset.prod_nonneg fun t _ => tiltedV_nonneg W (x t) (y t)

private lemma listChange_prodTrans_nonneg (W : BinaryDMC Y) {h : ℕ}
    (x : Fin h → Bool) (y : Fin h → Y) : 0 ≤ W.prodTrans x y := by
  unfold BinaryDMC.prodTrans
  exact Finset.prod_nonneg fun t _ => by
    cases x t <;> simp [BinaryDMC.trans, W.P0_nonneg, W.P1_nonneg]

/-- The prefix outputs on which both tilted likelihood comparisons hold. -/
def tiltedGood (W : BinaryDMC Y) {h : ℕ} (x : Fin h → Bool) (A B : ℝ) (y : Fin h → Y) : Prop :=
  tiltedBlockV W x y ≤ A * tiltedBlockQ W y ∧
    tiltedBlockV W x y ≤ B * W.prodTrans x y

/-- Tilted mass of the good prefix outputs. -/
def tiltedGoodMass (W : BinaryDMC Y) {h : ℕ} (x : Fin h → Bool) (A B : ℝ) : ℝ := by
  classical
  exact ∑ y : Fin h → Y, if tiltedGood W x A B y then tiltedBlockV W x y else 0

open Classical in
private lemma tilted_good_term_le_list (W : BinaryDMC Y) {h M : ℕ}
    (C : Codebook h M) (D : (Fin h → Y) → Finset (Fin M)) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (y : Fin h → Y) (i : Fin M) :
    (if tiltedGood W (C i) A B y then tiltedBlockV W (C i) y else 0) ≤
      if i ∈ D y then A * tiltedBlockQ W y else B * W.prodTrans (C i) y := by
  classical
  by_cases hg : tiltedGood W (C i) A B y
  · rw [ite_eq_left hg]
    by_cases hm : i ∈ D y
    · rw [ite_eq_left hm]
      exact hg.1
    · rw [ite_eq_right hm]
      exact hg.2
  · rw [ite_eq_right hg]
    split_ifs
    · exact mul_nonneg hA (tiltedBlockQ_nonneg W y)
    · exact mul_nonneg hB (listChange_prodTrans_nonneg W (C i) y)

private lemma sum_list_comparison (W : BinaryDMC Y) {h M L : ℕ} (C : Codebook h M)
    (D : (Fin h → Y) → Finset (Fin M)) (hD : ∀ y, (D y).card ≤ L)
    {A B : ℝ} (hA : 0 ≤ A) (y : Fin h → Y) :
    (∑ i, if i ∈ D y then A * tiltedBlockQ W y else B * W.prodTrans (C i) y) ≤
      (A * L) * tiltedBlockQ W y + B * ∑ i, if i ∈ D y then 0 else W.prodTrans (C i) y := by
  classical
  have hFilter : (Finset.univ.filter fun i => i ∈ D y) = D y := by ext i; simp
  have hSplit (i : Fin M) :
      (if i ∈ D y then A * tiltedBlockQ W y else B * W.prodTrans (C i) y) =
        (if i ∈ D y then A * tiltedBlockQ W y else 0) +
          B * (if i ∈ D y then 0 else W.prodTrans (C i) y) := by
    split_ifs <;> simp
  simp_rw [hSplit]
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, hFilter,
    ← Finset.mul_sum Finset.univ (fun i => if i ∈ D y then 0 else W.prodTrans (C i) y) B,
    Finset.sum_const, nsmul_eq_mul]
  apply add_le_add_left
  have hCard : ((D y).card : ℝ) ≤ (L : ℝ) := by exact_mod_cast hD y
  calc
    _ ≤ (L : ℝ) * (A * tiltedBlockQ W y) :=
      mul_le_mul_of_nonneg_right hCard (mul_nonneg hA (tiltedBlockQ_nonneg W y))
    _ = _ := by ring

private lemma listDecoderError_ge_tilted_change (W : BinaryDMC Y) {h M L : ℕ}
    (C : Codebook h M) (D : (Fin h → Y) → Finset (Fin M)) (hD : ∀ y, (D y).card ≤ L)
    (hM : 0 < M) {A B ε : ℝ} (hA : 0 ≤ A) (hB : 0 < B)
    (hGood : ∀ x : Fin h → Bool, 1 - ε ≤ tiltedGoodMass W x A B) :
    (1 - ε - A * L / M) / B ≤ listDecoderError W C D := by
  classical
  have hMr : 0 < (M : ℝ) := by exact_mod_cast hM
  have hMass : (M : ℝ) * (1 - ε) ≤ ∑ i, tiltedGoodMass W (C i) A B := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      (Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin M))) => hGood (C i))
  have hCompare : ∑ i, tiltedGoodMass W (C i) A B ≤
      ∑ y, ((A * L) * tiltedBlockQ W y + B * ∑ i, if i ∈ D y then 0 else W.prodTrans (C i) y) := by
    unfold tiltedGoodMass
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun y _ =>
      (Finset.sum_le_sum fun i _ => tilted_good_term_le_list W C D hA hB.le y i).trans
        (sum_list_comparison W C D hD hA y)
  have hTotal : (M : ℝ) * (1 - ε) ≤ A * L + ((M : ℝ) * B) * listDecoderError W C D := by
    apply hMass.trans (hCompare.trans_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, tiltedBlockQ_sum, mul_one, ← Finset.mul_sum]
    unfold listDecoderError
    field_simp [hMr.ne']
  apply le_of_mul_le_mul_right _ (mul_pos hMr hB)
  have hAlgebra : ((1 - ε - A * L / M) / B) * ((M : ℝ) * B) = (M : ℝ) * (1 - ε) - A * L := by
    field_simp [hMr.ne', hB.ne']
  rw [hAlgebra, mul_comm (listDecoderError W C D)]
  linarith only [hTotal]

/-- Joint good mass and the two likelihood caps give a finite lower bound
on optimal list error for the original DMC. -/
theorem PeListStar_ge_tilted_change (W : BinaryDMC Y) {h M L : ℕ} (hM : 0 < M)
    {A B ε : ℝ} (hA : 0 ≤ A) (hB : 0 < B)
    (hGood : ∀ x : Fin h → Bool, 1 - ε ≤ tiltedGoodMass W x A B) :
    (1 - ε - A * L / M) / B ≤ PeListStar W h M L := by
  unfold PeListStar
  apply le_csInf
  · let C : Codebook h M := fun _ _ => false
    let D : (Fin h → Y) → Finset (Fin M) := fun _ => ∅
    exact ⟨listDecoderError W C D, C, D, fun y => by simp [D], rfl⟩
  · rintro _ ⟨C, D, hD, rfl⟩
    exact listDecoderError_ge_tilted_change W C D hD hM hA hB hGood

private def tiltedLogScore (W : BinaryDMC Y) (R : Bool → Y → ℝ) {h : ℕ}
    (x : Fin h → Bool) (y : Fin h → Y) : ℝ :=
  ∑ t, log2 (tiltedV W (x t) (y t) / R (x t) (y t))

/-- A common upper bound on the two rows' centered second moments. -/
def tiltedLogSecondMoment (W : BinaryDMC Y) (R : Bool → Y → ℝ) (μ : ℝ) : ℝ :=
  max (∑ y, tiltedV W false y * (log2 (tiltedV W false y / R false y) - μ) ^ 2)
    (∑ y, tiltedV W true y * (log2 (tiltedV W true y / R true y) - μ) ^ 2)

private lemma independent_centered_sq_sum {T : Type*} [Fintype T] [DecidableEq T] (w f : T → Y → ℝ)
    (hNorm : ∀ t, ∑ y, w t y = 1) (hCenter : ∀ t, ∑ y, w t y * f t y = 0) :
    (∑ y : T → Y, (∏ t, w t (y t)) * (∑ t, f t (y t)) ^ 2) =
      ∑ t, ∑ y, w t y * f t y ^ 2 := by
  let v (i : T) := ∑ y, w i y * f i y ^ 2
  have hPair (i j : T) :
      (∑ y : T → Y, (∏ t, w t (y t)) * (f i (y i) * f j (y j))) =
        if i = j then v i else 0 := by
    let F (t : T) (y : Y) :=
      w t y * (if t = i then f t y else 1) * (if t = j then f t y else 1)
    have hF (y : T → Y) :
        (∏ t, F t (y t)) = (∏ t, w t (y t)) * (f i (y i) * f j (y j)) := by
      simp only [F, Finset.prod_mul_distrib, Fintype.prod_ite_eq']
      ring
    simp_rw [← hF]
    rw [← Fintype.prod_sum F]
    by_cases h : i = j
    · subst j
      rw [ite_eq_left rfl]
      have hFactor (t : T) : ∑ y, F t y = if t = i then v t else 1 := by
        by_cases ht : t = i
        · simp [F, ht, v, pow_two, mul_assoc]
        · simp [F, ht, hNorm]
      simp_rw [hFactor]
      exact Fintype.prod_ite_eq' i v
    · rw [ite_eq_right h]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simpa [F, h] using hCenter i
  change _ = ∑ t, v t
  calc
    _ = ∑ y : T → Y, ∑ i : T, ∑ j : T, (∏ t, w t (y t)) * (f i (y i) * f j (y j)) := by
      apply Finset.sum_congr rfl
      intro y _
      rw [pow_two, Finset.sum_mul]
      simp only [Finset.mul_sum]
    _ = ∑ i : T, ∑ j : T, ∑ y : T → Y, (∏ t, w t (y t)) * (f i (y i) * f j (y j)) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := by
      simp_rw [hPair]
      simp

private lemma tilted_log_score_tail (W : BinaryDMC Y) (R : Bool → Y → ℝ) {μ η : ℝ}
    (hMean : ∀ b, ∑ y, tiltedV W b y * log2 (tiltedV W b y / R b y) = μ)
    {h : ℕ} (hh : 0 < h) (hη : 0 < η) (x : Fin h → Bool) :
    (∑ y : Fin h → Y,
      if (h : ℝ) * (μ + η) < tiltedLogScore W R x y then tiltedBlockV W x y else 0) ≤
        tiltedLogSecondMoment W R μ / ((h : ℝ) * η ^ 2) := by
  let w (t : Fin h) := tiltedV W (x t)
  let f (t : Fin h) (y : Y) := log2 (tiltedV W (x t) y / R (x t) y) - μ
  let s (y : Fin h → Y) := ∑ t, f t (y t)
  let C := tiltedLogSecondMoment W R μ
  let u (y : Fin h → Y) :=
    if (h : ℝ) * (μ + η) < tiltedLogScore W R x y then tiltedBlockV W x y else 0
  have hhR : 0 < (h : ℝ) := by exact_mod_cast hh
  have hNorm (t : Fin h) : ∑ y, w t y = 1 := tiltedV_sum W (x t)
  have hCenter (t : Fin h) : ∑ y, w t y * f t y = 0 := by
    simp only [w, f, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hMean,
      tiltedV_sum, one_mul, sub_self]
  have hVar (t : Fin h) : (∑ y, w t y * f t y ^ 2) ≤ C := by
    change (∑ y, tiltedV W (x t) y * (log2 (tiltedV W (x t) y / R (x t) y) - μ) ^ 2) ≤ C
    cases ht : x t
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hSecond : (∑ y, tiltedBlockV W x y * s y ^ 2) ≤ (h : ℝ) * C := by
    change (∑ y : Fin h → Y, (∏ t, w t (y t)) * (∑ t, f t (y t)) ^ 2) ≤ _
    rw [independent_centered_sq_sum w f hNorm hCenter]
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_le_sum fun t (_ : t ∈ (Finset.univ : Finset (Fin h))) => hVar t
  have hCentered (y : Fin h → Y) : s y = tiltedLogScore W R x y - (h : ℝ) * μ := by
    simp only [s, f, tiltedLogScore, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hPoint (y : Fin h → Y) :
      u y * ((h : ℝ) * η) ^ 2 ≤ tiltedBlockV W x y * s y ^ 2 := by
    by_cases hy : (h : ℝ) * (μ + η) < tiltedLogScore W R x y
    · have hgap : (h : ℝ) * η ≤ s y := by rw [hCentered]; linarith only [hy]
      have hnonneg : 0 ≤ (h : ℝ) * η := mul_nonneg hhR.le hη.le
      have hsq := (sq_le_sq₀ hnonneg (hnonneg.trans hgap)).mpr hgap
      simp only [u, ite_eq_left hy]
      exact mul_le_mul_of_nonneg_left hsq (tiltedBlockV_nonneg W x y)
    · simp only [u, ite_eq_right hy, zero_mul]
      exact mul_nonneg (tiltedBlockV_nonneg W x y) (sq_nonneg _)
  have hMarkov : (∑ y, u y) * ((h : ℝ) * η) ^ 2 ≤ (h : ℝ) * C := by
    rw [Finset.sum_mul]
    exact (Finset.sum_le_sum fun y _ => hPoint y).trans hSecond
  change (∑ y, u y) ≤ C / ((h : ℝ) * η ^ 2)
  apply (le_div_iff₀ (mul_pos hhR (sq_pos_of_pos hη))).mpr
  apply le_of_mul_le_mul_right _ hhR
  convert hMarkov using 1 <;> ring

private lemma pos_tiltedV_of_block_pos (W : BinaryDMC Y) {h : ℕ}
    {x : Fin h → Bool} {y : Fin h → Y} (hy : 0 < tiltedBlockV W x y) (t : Fin h) :
    0 < tiltedV W (x t) (y t) := by
  by_contra! hn
  have hz := le_antisymm hn (tiltedV_nonneg W (x t) (y t))
  exact hy.ne' (Finset.prod_eq_zero (Finset.mem_univ t) hz)

private lemma tilted_cap_of_score (W : BinaryDMC Y) (R : Bool → Y → ℝ) {h : ℕ}
    {x : Fin h → Bool} {y : Fin h → Y} {a : ℝ} (hy : 0 < tiltedBlockV W x y)
    (hR : ∀ t, 0 < R (x t) (y t)) (ha : tiltedLogScore W R x y ≤ a) :
    tiltedBlockV W x y ≤ (2 : ℝ) ^ a * ∏ t, R (x t) (y t) := by
  have hRprod : 0 < ∏ t, R (x t) (y t) := Finset.prod_pos fun t _ => hR t
  have hLog : log2 (tiltedBlockV W x y / ∏ t, R (x t) (y t)) = tiltedLogScore W R x y := by
    unfold tiltedBlockV tiltedLogScore log2
    rw [← Finset.prod_div_distrib,
      Real.log_prod (fun t _ => div_ne_zero (pos_tiltedV_of_block_pos W hy t).ne' (hR t).ne'),
      Finset.sum_div]
  have hBound : Real.logb 2 (tiltedBlockV W x y / ∏ t, R (x t) (y t)) ≤ a := by
    change log2 _ ≤ _
    rw [hLog]
    exact ha
  exact (div_le_iff₀ hRprod).mp
    ((Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (div_pos hy hRprod)).mp hBound)

/-- The printed finite Chebyshev and list bound, with an explicit row-wise
second-moment constant independent of blocklength and codebook. -/
theorem PeListStar_ge_tilted_chebyshev (W : BinaryDMC Y) (hW : W.IsBISO)
    {h M L : ℕ} (hh : 0 < h) (hM : 0 < M) {η : ℝ} (hη : 0 < η) :
    let A := (2 : ℝ) ^ ((h : ℝ) * (W.tW + η))
    let B := (2 : ℝ) ^ ((h : ℝ) * (aParam W.zCoeff - W.tW + η))
    let C := tiltedLogSecondMoment W (fun _ => tiltedQ W) W.tW +
      tiltedLogSecondMoment W W.trans (aParam W.zCoeff - W.tW)
    (1 - C / ((h : ℝ) * η ^ 2) - A * L / M) / B ≤ PeListStar W h M L := by
  classical
  intro A B C
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  apply PeListStar_ge_tilted_change W hM hA.le hB
  intro x
  let μ₁ := W.tW
  let μ₂ := aParam W.zCoeff - W.tW
  let R₁ : Bool → Y → ℝ := fun _ => tiltedQ W
  let R₂ := W.trans
  let a₁ := (h : ℝ) * (μ₁ + η)
  let a₂ := (h : ℝ) * (μ₂ + η)
  let err₁ (y : Fin h → Y) :=
    if a₁ < tiltedLogScore W R₁ x y then tiltedBlockV W x y else 0
  let err₂ (y : Fin h → Y) :=
    if a₂ < tiltedLogScore W R₂ x y then tiltedBlockV W x y else 0
  have hTail₁ : (∑ y, err₁ y) ≤ tiltedLogSecondMoment W R₁ μ₁ / ((h : ℝ) * η ^ 2) :=
    tilted_log_score_tail W R₁ (tilted_divergence_reference W hW) hh hη x
  have hTail₂ : (∑ y, err₂ y) ≤ tiltedLogSecondMoment W R₂ μ₂ / ((h : ℝ) * η ^ 2) :=
    tilted_log_score_tail W R₂ (tilted_divergence_original W hW) hh hη x
  have hPoint (y : Fin h → Y) : tiltedBlockV W x y ≤
      (if tiltedGood W x A B y then tiltedBlockV W x y else 0) + err₁ y + err₂ y := by
    have hv := tiltedBlockV_nonneg W x y
    by_cases hy : 0 < tiltedBlockV W x y
    · by_cases he₁ : a₁ < tiltedLogScore W R₁ x y
      · have h₁ : err₁ y = tiltedBlockV W x y := ite_eq_left he₁
        rw [h₁]
        have h₂ : 0 ≤ err₂ y := by
          unfold err₂
          split_ifs <;> first | exact hv | exact le_rfl
        split_ifs <;> linarith
      · by_cases he₂ : a₂ < tiltedLogScore W R₂ x y
        · have h₂ : err₂ y = tiltedBlockV W x y := ite_eq_left he₂
          have h₁ : err₁ y = 0 := ite_eq_right he₁
          rw [h₁, h₂]
          split_ifs <;> linarith
        · have hQ (t : Fin h) : 0 < R₁ (x t) (y t) :=
            tiltedQ_pos_of_tiltedV_pos W (pos_tiltedV_of_block_pos W hy t)
          have hP (t : Fin h) : 0 < R₂ (x t) (y t) :=
            (tiltedV_pos_iff W (x t) (y t)).mp (pos_tiltedV_of_block_pos W hy t)
          have hg : tiltedGood W x A B y :=
            ⟨tilted_cap_of_score W R₁ hy hQ (le_of_not_gt he₁),
              tilted_cap_of_score W R₂ hy hP (le_of_not_gt he₂)⟩
          have h₁ : err₁ y = 0 := ite_eq_right he₁
          have h₂ : err₂ y = 0 := ite_eq_right he₂
          rw [ite_eq_left hg, h₁, h₂, add_zero, add_zero]
    · have hzero := le_antisymm (le_of_not_gt hy) hv
      simp [hzero, err₁, err₂]
  have hMass : 1 ≤ tiltedGoodMass W x A B + (∑ y, err₁ y) + ∑ y, err₂ y := by
    have hSum := Finset.sum_le_sum (fun y (_ : y ∈ Finset.univ) => hPoint y)
    rw [tiltedBlockV_sum, Finset.sum_add_distrib, Finset.sum_add_distrib] at hSum
    exact hSum
  have hErr : (∑ y, err₁ y) + ∑ y, err₂ y ≤ C / ((h : ℝ) * η ^ 2) := by
    change _ ≤ (tiltedLogSecondMoment W R₁ μ₁ + tiltedLogSecondMoment W R₂ μ₂) / _
    rw [add_div]
    exact add_le_add hTail₁ hTail₂
  linarith only [hMass, hErr]

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Lean InfoTheory.PaperProofs.BscReliabilityDelsarteLp in
run_cmd do
  for decl in [``tiltedBlockQ_sum, ``tiltedBlockV_sum, ``PeListStar_ge_tilted_change,
      ``PeListStar_ge_tilted_chebyshev] do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
