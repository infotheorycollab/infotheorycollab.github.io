import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.EqualWeightPruning
import Mathlib.Data.Fin.Tuple.Sort
import Lean.Util.CollectAxioms

/-!
# Finite prefix-list partition for binary-input DMCs

Consecutive differences of the descending prefix likelihoods decompose them
into uniform initial segments. Unnormalized likelihoods also cover prefix
outputs of probability zero.
-/

noncomputable section

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Finset Set

/-- Equiprobable-message error of a list decoder. -/
def listDecoderError {Y : Type*} [Fintype Y] (W : BinaryDMC Y) {n M : ℕ}
    (C : Codebook n M) (D : (Fin n → Y) → Finset (Fin M)) : ℝ :=
  (1 / (M : ℝ)) * ∑ y : Fin n → Y, ∑ i : Fin M,
    if i ∈ D y then 0 else W.prodTrans (C i) y

/-- Optimal list error over indexed codebooks and lists of size at most `L`. -/
def PeListStar {Y : Type*} [Fintype Y] (W : BinaryDMC Y) (n M L : ℕ) : ℝ :=
  sInf {e : ℝ | ∃ (C : Codebook n M) (D : (Fin n → Y) → Finset (Fin M)),
    (∀ y, (D y).card ≤ L) ∧ e = listDecoderError W C D}

private lemma partition_likelihood_nonneg {Y : Type*} [Fintype Y] (W : BinaryDMC Y)
    {n : ℕ} (x : Fin n → Bool) (y : Fin n → Y) : 0 ≤ W.prodTrans x y := by
  unfold BinaryDMC.prodTrans
  exact Finset.prod_nonneg fun i _ => by
    cases x i <;> simp [BinaryDMC.trans, W.P0_nonneg, W.P1_nonneg]

private lemma PeListStar_le_decoder {Y : Type*} [Fintype Y] (W : BinaryDMC Y) {n M L : ℕ}
    (C : Codebook n M) (D : (Fin n → Y) → Finset (Fin M))
    (hD : ∀ y, (D y).card ≤ L) : PeListStar W n M L ≤ listDecoderError W C D := by
  unfold PeListStar
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨C', D', _, rfl⟩
    unfold listDecoderError
    apply mul_nonneg (by positivity)
    exact Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun i _ => by
      split_ifs <;> first | exact le_rfl | exact partition_likelihood_nonneg W _ _
  · exact ⟨C, D, hD, rfl⟩

private lemma PeStar_le_code {Y : Type*} [Fintype Y] (W : BinaryDMC Y)
    {n M : ℕ} (C : Codebook n M) : PeStar W n M ≤ Pe W C :=
  csInf_le ((Set.finite_range _).bddBelow) ⟨C, rfl⟩

private lemma sum_except {M : ℕ} (a : Fin M → ℝ) (i₀ : Fin M) :
    (∑ i, if i₀ ≠ i then a i else 0) = (∑ i, a i) - a i₀ := by
  rw [← Finset.sum_filter]
  have hErase : Finset.univ.filter (fun i => i₀ ≠ i) = Finset.univ.erase i₀ := by
    ext i
    simp [ne_comm]
  rw [hErase]
  linarith [Finset.add_sum_erase Finset.univ a (Finset.mem_univ i₀)]

private lemma mul_Pe_eq_excess {Y : Type*} [Fintype Y] (W : BinaryDMC Y)
    {n M : ℕ} (C : Codebook n M) (hM : 0 < M) :
    (M : ℝ) * Pe W C = ∑ y : Fin n → Y, Dval Finset.univ (fun i => W.prodTrans (C i) y) := by
  have hU : (Finset.univ : Finset (Fin M)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hM)
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  unfold Pe
  rw [dite_eq_right hM.ne', ← mul_assoc, mul_one_div_cancel hMr, one_mul]
  simp only [Dval, dite_eq_left hU]

private lemma exists_partition_ml_decoder {Y : Type*} [Fintype Y] (W : BinaryDMC Y)
    {n M : ℕ} (C : Codebook n M) (hM : 0 < M) :
    ∃ d : (Fin n → Y) → Fin M,
      (M : ℝ) * Pe W C = ∑ y, ∑ i, if d y ≠ i then W.prodTrans (C i) y else 0 := by
  classical
  have hU : (Finset.univ : Finset (Fin M)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hM)
  have hMax (y : Fin n → Y) : ∃ i : Fin M, ∀ j, W.prodTrans (C j) y ≤ W.prodTrans (C i) y := by
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun i => W.prodTrans (C i) y) hU
    exact ⟨i, fun j => hi j (Finset.mem_univ j)⟩
  choose d hd using hMax
  refine ⟨d, ?_⟩
  rw [mul_Pe_eq_excess W C hM]
  apply Finset.sum_congr rfl
  intro y _
  let v (i : Fin M) := W.prodTrans (C i) y
  have hsup : (Finset.univ.image v).sup' (Finset.image_nonempty.mpr hU) id = v (d y) := by
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun x hx => ?_
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact hd y i
    · exact Finset.le_sup' id (Finset.mem_image_of_mem v (Finset.mem_univ (d y)))
  change Dval Finset.univ v = ∑ i, if d y ≠ i then v i else 0
  rw [Dval, dite_eq_left hU, hsup, sum_except]

private lemma mul_Pe_subcode_le_decoder {Y : Type*} [Fintype Y] (W : BinaryDMC Y)
    {n M K : ℕ} (C : Codebook n M) (hK : 0 < K) (e : Fin K ↪ Fin M)
    (d : (Fin n → Y) → Fin M) :
    (K : ℝ) * Pe W (fun i => C (e i)) ≤
      ∑ y, ∑ i : Fin K, if d y ≠ e i then W.prodTrans (C (e i)) y else 0 := by
  classical
  have hU : (Finset.univ : Finset (Fin K)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hK)
  rw [mul_Pe_eq_excess W _ hK]
  apply Finset.sum_le_sum
  intro y _
  let v (i : Fin K) := W.prodTrans (C (e i)) y
  have hmax (i : Fin K) : v i ≤ (Finset.univ.image v).sup' (Finset.image_nonempty.mpr hU) id :=
    Finset.le_sup' id (Finset.mem_image_of_mem v (Finset.mem_univ i))
  change Dval Finset.univ v ≤ ∑ i, if d y ≠ e i then v i else 0
  rw [Dval, dite_eq_left hU]
  by_cases hHit : ∃ i, e i = d y
  · obtain ⟨i₀, hi₀⟩ := hHit
    have hne (i : Fin K) : d y ≠ e i ↔ i₀ ≠ i := by
      rw [← hi₀]
      exact not_congr e.injective.eq_iff
    simp_rw [hne, sum_except]
    exact sub_le_sub_left (hmax i₀) _
  · have hne (i : Fin K) : d y ≠ e i := fun hi => hHit ⟨i, hi.symm⟩
    have hsum : (∑ i : Fin K, if d y ≠ e i then v i else 0) = ∑ i, v i :=
      Finset.sum_congr rfl fun i _ => ite_eq_left (hne i)
    rw [hsum]
    obtain ⟨i, _⟩ := hU
    exact sub_le_self _ ((partition_likelihood_nonneg W _ _).trans (hmax i))

private lemma PeStar_nonneg_partition {Y : Type*} [Fintype Y] (W : BinaryDMC Y)
    {n M : ℕ} (hM : 0 < M) : 0 ≤ PeStar W n M := by
  obtain ⟨C, hC⟩ := PeStar_attained W n M
  rw [hC]
  obtain ⟨d, hd⟩ := exists_partition_ml_decoder W C hM
  have h : 0 ≤ (M : ℝ) * Pe W C := by
    rw [hd]
    exact Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun i _ => by
      split_ifs <;> first | exact le_rfl | exact partition_likelihood_nonneg W _ _
  exact nonneg_of_mul_nonneg_right h (by exact_mod_cast hM)

/-- The ML optimum is nondecreasing with the positive message count. -/
theorem PeStar_mono_message_count {Y : Type*} [Fintype Y] (W : BinaryDMC Y)
    (n : ℕ) {K M : ℕ} (hK : 0 < K) (hKM : K ≤ M) : PeStar W n K ≤ PeStar W n M := by
  have hStep (m : ℕ) (hm : 0 < m) : PeStar W n m ≤ PeStar W n (m + 1) := by
    classical
    obtain ⟨C, hC⟩ := PeStar_attained W n (m + 1)
    obtain ⟨d, hd⟩ := exists_partition_ml_decoder W C (Nat.zero_lt_succ m)
    let error (i : Fin (m + 1)) := ∑ y, if d y ≠ i then W.prodTrans (C i) y else 0
    obtain ⟨i₀, _, hmax⟩ := Finset.exists_max_image Finset.univ error
      (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (Nat.zero_lt_succ m)))
    have hErr : ∑ i, error i = ((m + 1 : ℕ) : ℝ) * Pe W C := by
      simp only [error]
      rw [Finset.sum_comm, ← hd]
    have hAvg : Pe W C ≤ error i₀ := by
      have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hmax i (Finset.mem_univ i)
      rw [hErr] at h
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
      exact le_of_mul_le_mul_left h (by positivity)
    let e := i₀.succAboveEmb
    have hRestr : (m : ℝ) * Pe W (fun i => C (e i)) ≤ ∑ i, error (e i) := by
      change _ ≤ ∑ i, ∑ y, if d y ≠ e i then W.prodTrans (C (e i)) y else 0
      rw [Finset.sum_comm]
      exact mul_Pe_subcode_le_decoder W C hm e d
    have hRest : (∑ i, error (e i)) ≤ (m : ℝ) * Pe W C := by
      have h := Fin.sum_univ_succAbove error i₀
      change (∑ i, error i) = error i₀ + ∑ i, error (e i) at h
      rw [hErr, Nat.cast_add, Nat.cast_one, add_mul, one_mul] at h
      linarith
    have hSmall : Pe W (fun i => C (e i)) ≤ Pe W C :=
      le_of_mul_le_mul_left (hRestr.trans hRest) (by exact_mod_cast hm)
    rw [hC]
    exact (PeStar_le_code W _).trans hSmall
  induction M, hKM using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => exact ih.trans (hStep m (hK.trans_le hm))

private def extendedLikelihood {M : ℕ} (a : Fin M → ℝ) (j : ℕ) : ℝ :=
  if h : j < M then a ⟨j, h⟩ else 0

private def layerGap {M : ℕ} (a : Fin M → ℝ) (j : Fin M) : ℝ :=
  extendedLikelihood a j.val - extendedLikelihood a (j.val + 1)

private def topLayerEmb {M : ℕ} (j : Fin M) : Fin (j.val + 1) ↪ Fin M :=
  Fin.castLEEmb j.isLt

private lemma layerGap_nonneg {M : ℕ} {a : Fin M → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hAnti : Antitone a) (j : Fin M) : 0 ≤ layerGap a j := by
  unfold layerGap extendedLikelihood
  rw [dite_eq_left j.isLt]
  by_cases h : j.val + 1 < M
  · rw [dite_eq_left h]
    exact sub_nonneg.mpr (hAnti (show j.val ≤ j.val + 1 by omega))
  · rw [dite_eq_right h, sub_zero]
    exact ha j

private lemma likelihood_eq_layer_sum {M : ℕ} (a : Fin M → ℝ) (i : Fin M) :
    a i = ∑ j : Fin M, if i.val ≤ j.val then layerGap a j else 0 := by
  let f := extendedLikelihood a
  change a i = ∑ j : Fin M, if i.val ≤ j.val then f j.val - f (j.val + 1) else 0
  rw [Fin.sum_univ_eq_sum_range (fun j => if i.val ≤ j then f j - f (j + 1) else 0),
    ← Finset.sum_filter]
  have hfilter : (Finset.range M).filter (fun j => i.val ≤ j) = Finset.Ico i.val M := by
    ext j
    simp [Finset.mem_Ico, and_comm]
  rw [hfilter, Finset.sum_Ico_eq_sub _ i.isLt.le, Finset.sum_range_sub', Finset.sum_range_sub']
  have hi : f i.val = a i := dite_eq_left i.isLt
  have hM : f M = 0 := dite_eq_right (lt_irrefl M)
  rw [hi, hM]
  ring

private lemma topLayer_map {M : ℕ} (j : Fin M) :
    Finset.univ.map (topLayerEmb j) = Finset.univ.filter (fun i : Fin M => i.val ≤ j.val) := by
  ext i
  constructor
  · rintro hi
    obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ k.isLt⟩
  · intro hi
    have h := (Finset.mem_filter.mp hi).2
    exact Finset.mem_map.mpr
      ⟨⟨i.val, Nat.lt_succ_of_le h⟩, Finset.mem_univ _, Fin.ext rfl⟩

/-- A linear functional of the input weights splits into contributions from
uniform initial segments, with unnormalized mass `(j+1) * layerGap a j`. -/
private lemma sum_mul_eq_layers {M : ℕ} (a b : Fin M → ℝ) :
    ∑ i, a i * b i = ∑ j, layerGap a j * ∑ k : Fin (j.val + 1), b (topLayerEmb j k) := by
  calc
    _ = ∑ i : Fin M, ∑ j : Fin M,
        if i.val ≤ j.val then layerGap a j * b i else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [likelihood_eq_layer_sum a i, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    _ = ∑ j : Fin M, ∑ i : Fin M,
        if i.val ≤ j.val then layerGap a j * b i else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_filter, ← topLayer_map j, Finset.sum_map, Finset.mul_sum]

private lemma tail_likelihood_le_layer_mass {M L : ℕ} {a : Fin M → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hAnti : Antitone a) :
    (∑ i, if L ≤ i.val then a i else 0) ≤
      ∑ j, if L ≤ j.val then layerGap a j * ((j.val + 1 : ℕ) : ℝ) else 0 := by
  calc
    _ = ∑ j, layerGap a j * ∑ k : Fin (j.val + 1),
        if L ≤ (topLayerEmb j k).val then (1 : ℝ) else 0 := by
      simpa only [mul_ite, mul_one, mul_zero] using
        sum_mul_eq_layers a (fun i => if L ≤ i.val then 1 else 0)
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : L ≤ j.val
      · rw [ite_eq_left hj]
        apply mul_le_mul_of_nonneg_left _ (layerGap_nonneg ha hAnti j)
        calc
          _ ≤ ∑ _k : Fin (j.val + 1), (1 : ℝ) := by
            exact Finset.sum_le_sum fun k _ => by split_ifs <;> norm_num
          _ = _ := by simp
      · rw [ite_eq_right hj]
        have hk (k : Fin (j.val + 1)) : ¬L ≤ (topLayerEmb j k).val := by
          change ¬L ≤ k.val
          omega
        simp [hk]

private def prefixWord {X : Type*} {h m : ℕ} (x : Fin (h + m) → X) : Fin h → X :=
  fun i => x (Fin.castAdd m i)

private def suffixWord {X : Type*} {h m : ℕ} (x : Fin (h + m) → X) : Fin m → X :=
  fun i => x (Fin.natAdd h i)

private def splitWord (X : Type*) (h m : ℕ) :
    (Fin (h + m) → X) ≃ (Fin h → X) × (Fin m → X) where
  toFun x := (prefixWord x, suffixWord x)
  invFun p := Fin.append p.1 p.2
  left_inv x := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j
      exact Fin.append_left _ _ _
    · intro j
      exact Fin.append_right _ _ _
  right_inv p := by
    apply Prod.ext <;> funext i
    · exact Fin.append_left _ _ _
    · exact Fin.append_right _ _ _

private lemma partition_prodTrans {Y : Type*} [Fintype Y] (W : BinaryDMC Y) {h m : ℕ}
    (x : Fin (h + m) → Bool) (y : Fin h → Y) (z : Fin m → Y) :
    W.prodTrans x (Fin.append y z) =
      W.prodTrans (prefixWord x) y * W.prodTrans (suffixWord x) z := by
  unfold BinaryDMC.prodTrans prefixWord suffixWord
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]

private def topList {M L : ℕ} (hL : L ≤ M) (a : Fin M → ℝ) : Finset (Fin M) :=
  Finset.univ.map ((Fin.castLEEmb hL).trans (Tuple.sortDesc a).toEmbedding)

private lemma topList_card {M L : ℕ} (hL : L ≤ M) (a : Fin M → ℝ) :
    (topList hL a).card = L := by simp [topList]

private lemma mem_topList_sortDesc {M L : ℕ} (hL : L ≤ M) (a : Fin M → ℝ) (i : Fin M) :
    Tuple.sortDesc a i ∈ topList hL a ↔ i.val < L := by
  unfold topList
  rw [Finset.mem_map]
  constructor
  · rintro ⟨j, _, hj⟩
    have hji : Fin.castLE hL j = i := (Tuple.sortDesc a).injective hj
    exact (congrArg Fin.val hji) ▸ j.isLt
  · intro hi
    exact ⟨⟨i.val, hi⟩, Finset.mem_univ _, congrArg (Tuple.sortDesc a) (Fin.ext rfl)⟩

private lemma suffix_decoder_ge_tail {Y : Type*} [Fintype Y] (W : BinaryDMC Y)
    {m M L : ℕ} (C : Codebook m M) (d : (Fin m → Y) → Fin M)
    {a : Fin M → ℝ} (ha : ∀ i, 0 ≤ a i) (hAnti : Antitone a) :
    (∑ i, if L ≤ i.val then a i else 0) * PeStar W m (L + 1) ≤
      ∑ i, a i * ∑ z, if d z ≠ i then W.prodTrans (C i) z else 0 := by
  let P := PeStar W m (L + 1)
  let b (i : Fin M) := ∑ z, if d z ≠ i then W.prodTrans (C i) z else 0
  have hP : 0 ≤ P := PeStar_nonneg_partition W (Nat.zero_lt_succ L)
  have hb (i : Fin M) : 0 ≤ b i :=
    Finset.sum_nonneg fun z _ => by
      split_ifs <;> first | exact le_rfl | exact partition_likelihood_nonneg W _ _
  change _ * P ≤ ∑ i, a i * b i
  rw [sum_mul_eq_layers]
  calc
    _ ≤ (∑ j, if L ≤ j.val then layerGap a j * ((j.val + 1 : ℕ) : ℝ) else 0) * P :=
      mul_le_mul_of_nonneg_right (tail_likelihood_le_layer_mass ha hAnti) hP
    _ = ∑ j, if L ≤ j.val then layerGap a j * ((j.val + 1 : ℕ) : ℝ) * P else 0 := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j _
      have hgap := layerGap_nonneg ha hAnti j
      by_cases hj : L ≤ j.val
      · have hsub := (PeStar_mono_message_count W m (Nat.zero_lt_succ L)
          (Nat.succ_le_succ hj)).trans (PeStar_le_code W (fun k => C (topLayerEmb j k)))
        have hraw : ((j.val + 1 : ℕ) : ℝ) * Pe W (fun k => C (topLayerEmb j k)) ≤
            ∑ k, b (topLayerEmb j k) := by
          change _ ≤ ∑ k, ∑ z, if d z ≠ topLayerEmb j k then
            W.prodTrans (C (topLayerEmb j k)) z else 0
          rw [Finset.sum_comm]
          exact mul_Pe_subcode_le_decoder W C (Nat.zero_lt_succ _) (topLayerEmb j) d
        have hjP := (mul_le_mul_of_nonneg_left hsub (by positivity)).trans hraw
        rw [ite_eq_left hj, mul_assoc]
        exact mul_le_mul_of_nonneg_left hjP hgap
      · rw [ite_eq_right hj]
        exact mul_nonneg hgap (Finset.sum_nonneg fun k _ => hb (topLayerEmb j k))

private theorem Pe_ge_prefix_list_product {Y : Type*} [Fintype Y] (W : BinaryDMC Y)
    {h m M L : ℕ} (C : Codebook (h + m) M) (hL : L < M) :
    PeListStar W h M L * PeStar W m (L + 1) ≤ Pe W C := by
  classical
  have hM : 0 < M := Nat.zero_lt_of_lt hL
  have hMr : 0 < (M : ℝ) := by exact_mod_cast hM
  have hP : 0 ≤ PeStar W m (L + 1) := PeStar_nonneg_partition W (Nat.zero_lt_succ L)
  let C₁ : Codebook h M := fun i => prefixWord (C i)
  let C₂ : Codebook m M := fun i => suffixWord (C i)
  let a₀ (y : Fin h → Y) (i : Fin M) := W.prodTrans (C₁ i) y
  let σ (y : Fin h → Y) := Tuple.sortDesc (a₀ y)
  let a (y : Fin h → Y) (i : Fin M) := a₀ y (σ y i)
  let D (y : Fin h → Y) := topList hL.le (a₀ y)
  obtain ⟨d, hd⟩ := exists_partition_ml_decoder W C hM
  have hsplit : (M : ℝ) * Pe W C =
      ∑ y : Fin h → Y, ∑ z : Fin m → Y, ∑ i : Fin M,
        if d (Fin.append y z) ≠ i then a₀ y i * W.prodTrans (C₂ i) z else 0 := by
    rw [hd]
    calc
      _ = ∑ yz : (Fin h → Y) × (Fin m → Y), ∑ i : Fin M,
          if d (Fin.append yz.1 yz.2) ≠ i then W.prodTrans (C i) (Fin.append yz.1 yz.2) else 0 :=
        (Equiv.sum_comp (splitWord Y h m).symm
          (fun w => ∑ i : Fin M, if d w ≠ i then W.prodTrans (C i) w else 0)).symm
      _ = _ := by
        rw [Fintype.sum_prod_type]
        simp only [partition_prodTrans, a₀, C₁, C₂]
  have hPrefix (y : Fin h → Y) :
      (∑ i, if L ≤ i.val then a y i else 0) * PeStar W m (L + 1) ≤
        ∑ z : Fin m → Y, ∑ i : Fin M,
          if d (Fin.append y z) ≠ i then a₀ y i * W.prodTrans (C₂ i) z else 0 := by
    let C' : Codebook m M := fun i => C₂ (σ y i)
    let d' (z : Fin m → Y) := (σ y).symm (d (Fin.append y z))
    have hne (z : Fin m → Y) (i : Fin M) : d' z ≠ i ↔ d (Fin.append y z) ≠ σ y i :=
      not_congr (Equiv.symm_apply_eq (σ y))
    have hA (i : Fin M) : 0 ≤ a y i := partition_likelihood_nonneg W _ _
    have hAnti : Antitone (a y) := Tuple.antitone_sortDesc (a₀ y)
    calc
      _ ≤ ∑ i : Fin M, a y i * ∑ z, if d' z ≠ i then W.prodTrans (C' i) z else 0 :=
        suffix_decoder_ge_tail W C' d' hA hAnti
      _ = ∑ i : Fin M, ∑ z : Fin m → Y,
          if d (Fin.append y z) ≠ σ y i then a₀ y (σ y i) * W.prodTrans (C₂ (σ y i)) z else 0 := by
        simp only [Finset.mul_sum, hne, mul_ite, mul_zero, a, C']
      _ = ∑ z : Fin m → Y, ∑ i : Fin M,
          if d (Fin.append y z) ≠ σ y i then a₀ y (σ y i) * W.prodTrans (C₂ (σ y i)) z else 0 :=
        Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro z _
        exact Equiv.sum_comp (σ y) (fun i =>
          if d (Fin.append y z) ≠ i then a₀ y i * W.prodTrans (C₂ i) z else 0)
  have hDecoder : (∑ y : Fin h → Y, ∑ i : Fin M, if L ≤ i.val then a y i else 0) =
      (M : ℝ) * listDecoderError W C₁ D := by
    unfold listDecoderError
    rw [← mul_assoc, mul_one_div_cancel hMr.ne', one_mul]
    apply Finset.sum_congr rfl
    intro y _
    calc
      _ = ∑ i : Fin M, if σ y i ∈ D y then 0 else a₀ y (σ y i) := by
        apply Finset.sum_congr rfl
        intro i _
        change (if L ≤ i.val then a₀ y (σ y i) else 0) =
          if Tuple.sortDesc (a₀ y) i ∈ topList hL.le (a₀ y) then 0 else a₀ y (σ y i)
        have hmem := mem_topList_sortDesc hL.le (a₀ y) i
        by_cases hi : L ≤ i.val
        · have hnot := fun h => (not_lt_of_ge hi) (hmem.mp h)
          rw [ite_eq_left hi, ite_eq_right hnot]
        · rw [ite_eq_right hi, ite_eq_left (hmem.mpr (lt_of_not_ge hi))]
      _ = _ := Equiv.sum_comp (σ y) (fun i => if i ∈ D y then 0 else a₀ y i)
  have hsum := Finset.sum_le_sum (fun y (_ : y ∈ Finset.univ) => hPrefix y)
  rw [← Finset.sum_mul, hDecoder, mul_assoc, ← hsplit] at hsum
  have hCode := le_of_mul_le_mul_left hsum hMr
  have hList := PeListStar_le_decoder W C₁ D (fun y => (topList_card hL.le (a₀ y)).le)
  exact (mul_le_mul_of_nonneg_right hList hP).trans hCode

/-- The finite prefix-list partition inequality for optimal error on the actual DMC. -/
theorem prefix_list_partition {Y : Type*} [Fintype Y] (W : BinaryDMC Y)
    {h m M L : ℕ} (hL : L < M) :
    PeListStar W h M L * PeStar W m (L + 1) ≤ PeStar W (h + m) M := by
  obtain ⟨C, hC⟩ := PeStar_attained W (h + m) M
  rw [hC]
  exact Pe_ge_prefix_list_product W C hL

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Lean InfoTheory.PaperProofs.BscReliabilityDelsarteLp in
run_cmd do
  for decl in [``PeStar_mono_message_count, ``prefix_list_partition] do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
