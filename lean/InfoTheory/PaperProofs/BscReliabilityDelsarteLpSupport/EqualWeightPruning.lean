import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.FiniteConverse
import Mathlib.Data.Finset.Sort

/-!
# Extracting equal-weight subcodes with controlled ML error
-/

noncomputable section

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Finset

private theorem likelihood_nonneg {Y : Type*} [Fintype Y] (W : BinaryDMC Y)
    {n : ℕ} (x : Fin n → Bool) (y : Fin n → Y) : 0 ≤ W.prodTrans x y :=
  Finset.prod_nonneg fun t _ => by cases h : x t <;> simp [BinaryDMC.trans, W.P0_nonneg, W.P1_nonneg]

private theorem sum_excluded_index {M : ℕ} (v : Fin M → ℝ) (d : Fin M) :
    (∑ i : Fin M, if d ≠ i then v i else 0) = (∑ i, v i) - v d := by
  classical
  rw [← Finset.sum_filter]
  have hErase : (Finset.univ.filter (fun i : Fin M => d ≠ i)) = Finset.univ.erase d := by
    ext i
    simp [ne_comm]
  rw [hErase]
  linarith [Finset.add_sum_erase Finset.univ v (Finset.mem_univ d)]

private theorem max_likelihood_excess {M : ℕ} (hM : 0 < M) (v : Fin M → ℝ) (d : Fin M) :
    Dval Finset.univ v ≤ ∑ i : Fin M, if d ≠ i then v i else 0 := by
  classical
  have hU : (Finset.univ : Finset (Fin M)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hM)
  have hmax : v d ≤ (Finset.univ.image v).sup' (Finset.image_nonempty.mpr hU) id :=
    Finset.le_sup' id (Finset.mem_image_of_mem v (Finset.mem_univ d))
  rw [Dval, dite_eq_left hU, sum_excluded_index]
  exact sub_le_sub_left hmax _

private theorem max_likelihood_excess_eq {M : ℕ} (hM : 0 < M) (v : Fin M → ℝ) (d : Fin M)
    (h : ∀ i, v i ≤ v d) : Dval Finset.univ v = ∑ i : Fin M, if d ≠ i then v i else 0 := by
  classical
  have hU : (Finset.univ : Finset (Fin M)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hM)
  have hmax : (Finset.univ.image v).sup' (Finset.image_nonempty.mpr hU) id = v d := by
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun j hj => ?_
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
      exact h i
    · exact Finset.le_sup' id (Finset.mem_image_of_mem v (Finset.mem_univ d))
  rw [Dval, dite_eq_left hU, hmax, sum_excluded_index]

private def assignedError {Y : Type*} [Fintype Y] (W : BinaryDMC Y)
    {n M : ℕ} (C : Codebook n M) (d : (Fin n → Y) → Fin M) (i : Fin M) : ℝ :=
  ∑ y, if d y ≠ i then W.prodTrans (C i) y else 0

private theorem assignedError_nonneg {Y : Type*} [Fintype Y] (W : BinaryDMC Y)
    {n M : ℕ} (C : Codebook n M) (d : (Fin n → Y) → Fin M) (i : Fin M) :
    0 ≤ assignedError W C d i := by
  refine Finset.sum_nonneg fun y _ => ?_
  split_ifs <;> first | exact likelihood_nonneg W _ _ | exact le_rfl

private theorem Pe_eq_excess {Y : Type*} [Fintype Y] (W : BinaryDMC Y)
    {n M : ℕ} (C : Codebook n M) (hM : 0 < M) :
    Pe W C = (1 / (M : ℝ)) * ∑ y : Fin n → Y, Dval Finset.univ (fun i => W.prodTrans (C i) y) := by
  unfold Pe
  rw [dite_eq_right hM.ne']
  refine congrArg ((1 / (M : ℝ)) * ·) (Finset.sum_congr rfl fun y _ => ?_)
  have hU : (Finset.univ : Finset (Fin M)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hM)
  rw [Dval, dite_eq_left hU]

private theorem Pe_le_assignedError {Y : Type*} [Fintype Y] (W : BinaryDMC Y)
    {n M : ℕ} (C : Codebook n M) (hM : 0 < M) (d : (Fin n → Y) → Fin M) :
    Pe W C ≤ (1 / (M : ℝ)) * ∑ i, assignedError W C d i := by
  rw [Pe_eq_excess W C hM]
  unfold assignedError
  rw [Finset.sum_comm]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun y _ => max_likelihood_excess hM _ (d y)) (by positivity)

private theorem exists_ml_decoder {Y : Type*} [Fintype Y] (W : BinaryDMC Y)
    {n M : ℕ} (C : Codebook n M) (hM : 0 < M) :
    ∃ d : (Fin n → Y) → Fin M, ∑ i, assignedError W C d i = (M : ℝ) * Pe W C := by
  classical
  have hU : (Finset.univ : Finset (Fin M)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hM)
  have hMax (y : Fin n → Y) : ∃ i : Fin M, ∀ j, W.prodTrans (C j) y ≤ W.prodTrans (C i) y := by
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun i => W.prodTrans (C i) y) hU
    exact ⟨i, fun j => hi j (Finset.mem_univ j)⟩
  choose d hd using hMax
  refine ⟨d, ?_⟩
  rw [Pe_eq_excess W C hM, ← mul_assoc, mul_one_div_cancel (by exact_mod_cast hM.ne'), one_mul]
  unfold assignedError
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => (max_likelihood_excess_eq hM _ (d y) (hd y)).symm

private theorem half_good_indices {M : ℕ} (v : Fin M → ℝ) (hv : ∀ i, 0 ≤ v i)
    {ε : ℝ} (hε : 0 ≤ ε) (hSum : (∑ i, v i) = (M : ℝ) * ε) :
    (M : ℝ) / 2 ≤ (Finset.univ.filter (fun i => v i ≤ 2 * ε)).card := by
  classical
  let good := Finset.univ.filter (fun i => v i ≤ 2 * ε)
  let bad := Finset.univ.filter (fun i => 2 * ε < v i)
  have hPartition : (good.card : ℝ) + (bad.card : ℝ) = M := by
    exact_mod_cast (show good.card + bad.card = M by
      simpa only [good, bad, not_le, Finset.card_univ, Fintype.card_fin] using
        Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun i => v i ≤ 2 * ε))
  change (M : ℝ) / 2 ≤ (good.card : ℝ)
  by_contra! h
  have hbPos : (0 : ℝ) < bad.card := by linarith [Nat.cast_nonneg (α := ℝ) M]
  have hb : bad.Nonempty := Finset.card_pos.mp (by exact_mod_cast hbPos)
  have hlt : (bad.card : ℝ) * (2 * ε) < ∑ i ∈ bad, v i := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_lt_sum_of_nonempty hb (f := fun _ => 2 * ε) fun i hi => (Finset.mem_filter.mp hi).2
  have hle : (∑ i ∈ bad, v i) ≤ (M : ℝ) * ε :=
    (Finset.sum_le_univ_sum_of_nonneg hv).trans_eq hSum
  have hmul : (M : ℝ) * ε ≤ (2 * (bad.card : ℝ)) * ε :=
    mul_le_mul_of_nonneg_right (by linarith) hε
  nlinarith only [hlt, hle, hmul]

private theorem exists_large_equal_weight_class {n M : ℕ} (C : Codebook n M)
    (J : Finset (Fin M)) : ∃ w : ℕ, J.card ≤ (n + 1) * (J.filter (fun i => hammingWeight (C i) = w)).card := by
  let wt (i : Fin M) := hammingWeight (C i)
  let group (w : ℕ) := J.filter (fun i => wt i = w)
  have hwt (i : Fin M) : wt i ∈ Finset.range (n + 1) := by
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact (Finset.card_filter_le _ _).trans_eq (by simp)
  have hUnion : (Finset.range (n + 1)).biUnion group = J := by
    ext i
    simp only [Finset.mem_biUnion, group, Finset.mem_filter]
    exact ⟨fun ⟨_, _, hi, _⟩ => hi, fun hi => ⟨wt i, hwt i, hi, rfl⟩⟩
  have hSum : (∑ w ∈ Finset.range (n + 1), (group w).card) = J.card := by
    rw [← Finset.card_biUnion, hUnion]
    intro v _ w _ hne
    exact Finset.disjoint_left.mpr fun i hi hj =>
      hne ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2)
  obtain ⟨w, _, hw⟩ := Finset.exists_max_image (Finset.range (n + 1))
    (fun w => (group w).card) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩
  refine ⟨w, ?_⟩
  calc
    J.card = _ := hSum.symm
    _ ≤ ∑ _v ∈ Finset.range (n + 1), (group w).card := Finset.sum_le_sum fun v hv => hw v hv
    _ = _ := by simp [group, wt]

/-- When `L ≤ M/(2(n+1))`, an equal-weight size-`L` subcode has optimal
average error at most twice that of the original code. -/
theorem exists_equal_weight_subcode_Pe_le {Y : Type*} [Fintype Y] (W : BinaryDMC Y)
    {n M L : ℕ} (C : Codebook n M) (hM : 0 < M) (hL : 0 < L)
    (hSize : (L : ℝ) ≤ (M : ℝ) / (2 * ((n : ℝ) + 1))) :
    ∃ e : Fin L ↪o Fin M,
      (∀ i j, hammingWeight (C (e i)) = hammingWeight (C (e j))) ∧
      Pe W (fun i => C (e i)) ≤ 2 * Pe W C := by
  classical
  obtain ⟨d, hd⟩ := exists_ml_decoder W C hM
  let ε := Pe W C
  let error := assignedError W C d
  let good := Finset.univ.filter (fun i => error i ≤ 2 * ε)
  have hε : 0 ≤ ε := by
    have hsum := Finset.sum_nonneg (s := Finset.univ) fun i _ => assignedError_nonneg W C d i
    rw [hd] at hsum
    exact nonneg_of_mul_nonneg_right hsum (Nat.cast_pos.mpr hM)
  have hGood : (M : ℝ) / 2 ≤ (good.card : ℝ) :=
    half_good_indices error (assignedError_nonneg W C d) hε hd
  obtain ⟨w, hw⟩ := exists_large_equal_weight_class C good
  let group := good.filter (fun i => hammingWeight (C i) = w)
  have hGroup : (good.card : ℝ) ≤ ((n : ℝ) + 1) * (group.card : ℝ) := by
    exact_mod_cast hw
  have hCard' : (L : ℝ) ≤ group.card := by
    apply le_of_mul_le_mul_left (a := (n : ℝ) + 1) _ (by positivity)
    have hSize' := (le_div_iff₀ (show 0 < 2 * ((n : ℝ) + 1) by positivity)).mp hSize
    nlinarith only [hSize', hGood, hGroup]
  have hCard : L ≤ group.card := by exact_mod_cast hCard'
  obtain ⟨J, hJG, hJ⟩ := Finset.exists_subset_card_eq hCard
  let e := J.orderEmbOfFin hJ
  have hMem (i : Fin L) : e i ∈ group := hJG (J.orderEmbOfFin_mem hJ i)
  let C' : Codebook n L := fun i => C (e i)
  let restricted (y : Fin n → Y) : Fin L := if h : d y ∈ Set.range e then Classical.choose h else ⟨0, hL⟩
  have hRestrict (i : Fin L) : assignedError W C' restricted i ≤ error (e i) := by
    unfold assignedError error
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases hy : d y = e i
    · have hRange : d y ∈ Set.range e := ⟨i, hy.symm⟩
      have hChoice := Classical.choose_spec hRange
      have hDec : restricted y = i := by
        unfold restricted
        rw [dite_eq_left hRange]
        exact e.injective (hChoice.trans hy)
      simp [hy, hDec]
    · rw [ite_eq_left hy]
      split_ifs
      · rfl
      · exact likelihood_nonneg W _ _
  refine ⟨e, fun i j => ((Finset.mem_filter.mp (hMem i)).2).trans
    ((Finset.mem_filter.mp (hMem j)).2).symm, ?_⟩
  calc
    Pe W C' ≤ (1 / (L : ℝ)) * ∑ i, assignedError W C' restricted i := Pe_le_assignedError W C' hL restricted
    _ ≤ (1 / (L : ℝ)) * ∑ _i : Fin L, 2 * ε := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => (hRestrict i).trans ?_) (by positivity)
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp (hMem i)).1).2
    _ = 2 * ε := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hLn : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
      rw [← mul_assoc, one_div_mul_cancel hLn, one_mul]

/-- The ML optimum is attained among indexed codebooks. -/
theorem PeStar_attained {Y : Type*} [Fintype Y] (W : BinaryDMC Y) (n M : ℕ) :
    ∃ C : Codebook n M, PeStar W n M = Pe W C := by
  classical
  have hCodes : (Finset.univ : Finset (Codebook n M)).Nonempty := ⟨fun _ _ => false, Finset.mem_univ _⟩
  obtain ⟨C, _, hC⟩ := Finset.exists_min_image Finset.univ (Pe W) hCodes
  have hBdd : BddBelow (Set.range (fun D : Codebook n M => Pe W D)) :=
    ⟨Pe W C, by rintro _ ⟨D, rfl⟩; exact hC D (Finset.mem_univ D)⟩
  refine ⟨C, le_antisymm (csInf_le hBdd ⟨C, rfl⟩) ?_⟩
  exact le_csInf ⟨Pe W C, ⟨C, rfl⟩⟩ fun _ ⟨D, hD⟩ => hD ▸ hC D (Finset.mem_univ D)

private theorem prodTrans_sum {Y : Type*} [Fintype Y] (W : BinaryDMC Y)
    {n : ℕ} (x : Fin n → Bool) : ∑ y : Fin n → Y, W.prodTrans x y = 1 := by
  simp only [BinaryDMC.prodTrans]
  rw [← Fintype.prod_sum (fun t y => W.trans (x t) y)]
  have hRow (t : Fin n) : ∑ y, W.trans (x t) y = 1 := by
    cases ht : x t
    · simpa [ht, BinaryDMC.trans] using W.P0_sum
    · simpa [ht, BinaryDMC.trans] using W.P1_sum
  simp only [hRow, Finset.prod_const_one]

theorem Pe_le_one {Y : Type*} [Fintype Y] (W : BinaryDMC Y) {n M : ℕ} (C : Codebook n M) :
    Pe W C ≤ 1 := by
  by_cases hM : 0 < M
  · obtain ⟨d, hd⟩ := exists_ml_decoder W C hM
    have h (i : Fin M) : assignedError W C d i ≤ 1 := by
      unfold assignedError
      rw [← prodTrans_sum W (C i)]
      refine Finset.sum_le_sum fun y _ => ?_
      split_ifs <;> first | exact le_rfl | exact likelihood_nonneg W _ _
    have hTot := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
    rw [hd] at hTot
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hTot
    exact le_of_mul_le_mul_left (by simpa using hTot) (Nat.cast_pos.mpr hM : 0 < (M : ℝ))
  · simp [Pe, show M = 0 by omega]

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp
