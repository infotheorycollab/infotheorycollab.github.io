import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.SampledPairSum
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Triple likelihood overlap and the cube trace

For a symmetric zero-diagonal matrix, each increasing triple contributes
exactly six equal terms to the cube trace.
-/

noncomputable section

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Finset

private def swapFirstTwo {α : Type*} : Equiv.Perm ((α × α) × α) where
  toFun p := ((p.1.2, p.1.1), p.2)
  invFun p := ((p.1.2, p.1.1), p.2)
  left_inv := by rintro ⟨⟨_, _⟩, _⟩; rfl
  right_inv := by rintro ⟨⟨_, _⟩, _⟩; rfl

private def swapLastTwo {α : Type*} : Equiv.Perm ((α × α) × α) where
  toFun p := ((p.1.1, p.2), p.1.2)
  invFun p := ((p.1.1, p.2), p.1.2)
  left_inv := by rintro ⟨⟨_, _⟩, _⟩; rfl
  right_inv := by rintro ⟨⟨_, _⟩, _⟩; rfl

/-- A symmetric matrix with zero diagonal counts each increasing triple six
times in the trace of its cube. -/
theorem trace_cube_eq_six_sum_increasing {M : ℕ} (K : Fin M → Fin M → ℝ)
    (hSym : ∀ i j, K i j = K j i) (hDiag : ∀ i, K i i = 0) :
    (∑ i : Fin M, ∑ j : Fin M, ∑ l : Fin M, K i j * K j l * K l i) =
      6 * ∑ t ∈ (Finset.univ : Finset ((Fin M × Fin M) × Fin M)).filter
        (fun t => t.1.1 < t.1.2 ∧ t.1.2 < t.2), K t.1.1 t.1.2 * K t.1.2 t.2 * K t.2 t.1.1 := by
  let term (t : (Fin M × Fin M) × Fin M) := K t.1.1 t.1.2 * K t.1.2 t.2 * K t.2 t.1.1
  let sorted (t : (Fin M × Fin M) × Fin M) :=
    if t.1.1 < t.1.2 ∧ t.1.2 < t.2 then term t else 0
  let first := swapFirstTwo (α := Fin M)
  let last := swapLastTwo (α := Fin M)
  have hFirst (t : (Fin M × Fin M) × Fin M) : term (first t) = term t := by
    rcases t with ⟨⟨i, j⟩, l⟩
    change K j i * K i l * K l j = K i j * K j l * K l i
    rw [hSym j i, hSym i l, hSym l j]
    ring
  have hLast (t : (Fin M × Fin M) × Fin M) : term (last t) = term t := by
    rcases t with ⟨⟨i, j⟩, l⟩
    change K i l * K l j * K j i = K i j * K j l * K l i
    rw [hSym i l, hSym l j, hSym j i]
    ring
  have hterm (t : (Fin M × Fin M) × Fin M) :
      term t = sorted t + sorted (first t) + sorted (last t) + sorted ((first.trans last) t) +
        sorted ((last.trans first) t) + sorted (((first.trans last).trans first) t) := by
    simp only [sorted, Equiv.trans_apply, hFirst, hLast]
    rcases t with ⟨⟨i, j⟩, l⟩
    change term ((i, j), l) =
      (if i < j ∧ j < l then term ((i, j), l) else 0) +
      (if j < i ∧ i < l then term ((i, j), l) else 0) +
      (if i < l ∧ l < j then term ((i, j), l) else 0) +
      (if j < l ∧ l < i then term ((i, j), l) else 0) +
      (if l < i ∧ i < j then term ((i, j), l) else 0) +
      (if l < j ∧ j < i then term ((i, j), l) else 0)
    by_cases hij : i = j
    · subst j
      simp [term, hDiag]
    by_cases hjl : j = l
    · subst l
      simp [term, hDiag]
    by_cases hil : i = l
    · subst l
      simp [term, hDiag]
    split_ifs <;> first | omega | ring
  have hsum :
      (∑ t : (Fin M × Fin M) × Fin M, term t) =
      ∑ t : (Fin M × Fin M) × Fin M, (sorted t + sorted (first t) + sorted (last t) +
        sorted ((first.trans last) t) + sorted ((last.trans first) t) +
        sorted (((first.trans last).trans first) t)) :=
    Finset.sum_congr rfl fun t _ => hterm t
  simp only [Finset.sum_add_distrib, Equiv.sum_comp] at hsum
  calc
    _ = ∑ t, term t := by simp only [Fintype.sum_prod_type, term]
    _ = 6 * ∑ t, sorted t := by rw [hsum]; ring
    _ = _ := by simp only [sorted, term, Finset.sum_filter]

private theorem sum_rpow_le_card_factor {α : Type*} (S : Finset α) (hS : S.Nonempty)
    {f : α → ℝ} (hf : ∀ a ∈ S, 0 ≤ f a) {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) :
    (∑ a ∈ S, f a ^ r) ≤ (S.card : ℝ) ^ (1 - r) * (∑ a ∈ S, f a) ^ r := by
  let N : ℝ := S.card
  have hN : 0 < N := by
    change (0 : ℝ) < (S.card : ℝ)
    exact_mod_cast Finset.card_pos.mpr hS
  have hw : ∑ _a ∈ S, N⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ hN.ne'
  have hsum₀ : 0 ≤ ∑ a ∈ S, f a := Finset.sum_nonneg hf
  have hJ := (Real.concaveOn_rpow hr₀ hr₁).le_map_sum (t := S)
    (w := fun _ => N⁻¹) (p := f) (fun _ _ => inv_nonneg.mpr hN.le) hw hf
  simp only [smul_eq_mul, ← Finset.mul_sum] at hJ
  rw [Real.mul_rpow (inv_nonneg.mpr hN.le) hsum₀, Real.inv_rpow hN.le] at hJ
  have hscale : N * (N ^ r)⁻¹ = N ^ (1 - r) := by
    rw [← Real.rpow_neg hN.le, sub_eq_add_neg, Real.rpow_add hN, Real.rpow_one]
  calc
    _ = N * (N⁻¹ * ∑ a ∈ S, f a ^ r) := by rw [← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul]
    _ ≤ N * ((N ^ r)⁻¹ * (∑ a ∈ S, f a) ^ r) := mul_le_mul_of_nonneg_left hJ hN.le
    _ = _ := by rw [← mul_assoc, hscale]

private theorem min_three_le_cubic_mean {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    min a (min b c) ≤ (a * b * c) ^ (1 / 3 : ℝ) := by
  let m := min a (min b c)
  have hm : 0 ≤ m := le_min ha (le_min hb hc)
  have hma : m ≤ a := min_le_left _ _
  have hmb : m ≤ b := (min_le_right _ _).trans (min_le_left _ _)
  have hmc : m ≤ c := (min_le_right _ _).trans (min_le_right _ _)
  have hcube : m ^ 3 ≤ a * b * c := by
    rw [show m ^ 3 = m * m * m by ring]
    gcongr
  have h := Real.rpow_le_rpow (pow_nonneg hm 3) hcube (by norm_num : (0 : ℝ) ≤ 1 / 3)
  rw [← Real.rpow_natCast_mul hm] at h
  norm_num at h
  exact h

private theorem prod_rpow_nonneg {α : Type*} (S : Finset α) (f : α → ℝ)
    (hf : ∀ i ∈ S, 0 ≤ f i) (r : ℝ) :
    ((∏ i ∈ S, f i) ^ r) = ∏ i ∈ S, f i ^ r := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hfi : 0 ≤ f i := hf i (Finset.mem_insert_self _ _)
    have hS : ∀ j ∈ S, 0 ≤ f j := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Real.mul_rpow hfi (Finset.prod_nonneg hS), ih hS]

private theorem max_moment_pos {Y : Type*} [Fintype Y] (W : BinaryDMC Y) (hz : 0 < W.zCoeff) :
    0 < max (W.momentA (1 / 3)) (W.momentA (2 / 3)) := by
  have hex : ∃ y, 0 < Real.sqrt (W.P0 y * W.P1 y) := by
    by_contra! h
    have hzero : W.zCoeff = 0 := by
      unfold BinaryDMC.zCoeff
      exact Finset.sum_eq_zero fun y _ => le_antisymm (h y) (Real.sqrt_nonneg _)
    exact hz.ne' hzero
  obtain ⟨y, hy⟩ := hex
  rcases mul_pos_iff.mp (Real.sqrt_pos.mp hy) with ⟨h₀, h₁⟩ | ⟨h₀, _⟩
  · apply lt_of_lt_of_le _ (le_max_left (W.momentA (1 / 3)) (W.momentA (2 / 3)))
    have hTerm : 0 < (W.P0 y) ^ (1 - (1 / 3 : ℝ)) * (W.P1 y) ^ (1 / 3 : ℝ) :=
      mul_pos (Real.rpow_pos_of_pos h₀ _) (Real.rpow_pos_of_pos h₁ _)
    apply hTerm.trans_le
    unfold BinaryDMC.momentA
    exact Finset.single_le_sum
      (fun z _ => mul_nonneg (Real.rpow_nonneg (W.P0_nonneg z) _)
        (Real.rpow_nonneg (W.P1_nonneg z) _)) (Finset.mem_univ y)
  · exact ((not_lt_of_ge (W.P0_nonneg y)) h₀).elim

private theorem max_moment_eq_rpow {Y : Type*} [Fintype Y] (W : BinaryDMC Y)
    (hz : 0 < W.zCoeff) (hz₁ : W.zCoeff < 1) :
    max (W.momentA (1 / 3)) (W.momentA (2 / 3)) = W.zCoeff ^ (2 * W.aW) := by
  have hlog : Real.log (max (W.momentA (1 / 3)) (W.momentA (2 / 3))) =
      Real.log (W.zCoeff ^ (2 * W.aW)) := by
    rw [Real.log_rpow hz]
    unfold BinaryDMC.aW bParam log2
    field_simp [(Real.log_neg hz hz₁).ne, log2_pos_log2.ne']
  exact Real.log_injOn_pos (max_moment_pos W hz) (Real.rpow_pos_of_pos hz _) hlog

private theorem cubic_mean_repeated {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a * a * b) ^ (1 / 3 : ℝ) = a ^ (2 / 3 : ℝ) * b ^ (1 / 3 : ℝ) := by
  rw [← pow_two, Real.mul_rpow (sq_nonneg _) hb, ← Real.rpow_natCast_mul ha]
  norm_num

private theorem cubic_mean_equal {a : ℝ} (ha : 0 ≤ a) : (a * a * a) ^ (1 / 3 : ℝ) = a := by
  rw [show a * a * a = a ^ 3 by ring, ← Real.rpow_natCast_mul ha]
  norm_num

private theorem triple_coordinate_moment_le {Y : Type*} [Fintype Y] (W : BinaryDMC Y)
    (a b c : Bool) :
    (∑ y, (W.trans a y * W.trans b y * W.trans c y) ^ (1 / 3 : ℝ)) ≤
      if a = b ∧ b = c then 1 else max (W.momentA (1 / 3)) (W.momentA (2 / 3)) := by
  have h000 : (∑ y, (W.P0 y * W.P0 y * W.P0 y) ^ (1 / 3 : ℝ)) = 1 :=
    (Finset.sum_congr rfl fun y _ => cubic_mean_equal (W.P0_nonneg y)).trans W.P0_sum
  have h111 : (∑ y, (W.P1 y * W.P1 y * W.P1 y) ^ (1 / 3 : ℝ)) = 1 :=
    (Finset.sum_congr rfl fun y _ => cubic_mean_equal (W.P1_nonneg y)).trans W.P1_sum
  have h001 : (∑ y, (W.P0 y * W.P0 y * W.P1 y) ^ (1 / 3 : ℝ)) = W.momentA (1 / 3) := by
    unfold BinaryDMC.momentA
    rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num]
    exact Finset.sum_congr rfl fun y _ => cubic_mean_repeated (W.P0_nonneg y) (W.P1_nonneg y)
  have h110 : (∑ y, (W.P1 y * W.P1 y * W.P0 y) ^ (1 / 3 : ℝ)) = W.momentA (2 / 3) := by
    unfold BinaryDMC.momentA
    rw [show (1 : ℝ) - 2 / 3 = 1 / 3 by norm_num]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [cubic_mean_repeated (W.P1_nonneg y) (W.P0_nonneg y), mul_comm]
  have h001' := h001.le.trans (le_max_left _ (W.momentA (2 / 3)))
  have h110' := h110.le.trans (le_max_right (W.momentA (1 / 3)) _)
  cases a <;> cases b <;> cases c
  · simpa [BinaryDMC.trans] using h000.le
  · simpa [BinaryDMC.trans] using h001'
  · simpa [BinaryDMC.trans, mul_assoc, mul_comm, mul_left_comm] using h001'
  · simpa [BinaryDMC.trans, mul_assoc, mul_comm, mul_left_comm] using h110'
  · simpa [BinaryDMC.trans, mul_assoc, mul_comm, mul_left_comm] using h001'
  · simpa [BinaryDMC.trans, mul_assoc, mul_comm, mul_left_comm] using h110'
  · simpa [BinaryDMC.trans] using h110'
  · simpa [BinaryDMC.trans] using h111.le

private def discrepancy (a b : Bool) : ℝ := if a ≠ b then 1 else 0

private theorem sum_three_discrepancies (a b c : Bool) :
    discrepancy a b + discrepancy b c + discrepancy c a =
      if a = b ∧ b = c then 0 else 2 := by
  cases a <;> cases b <;> cases c <;> norm_num [discrepancy]

private theorem sum_discrepancy {n : ℕ} (x y : Fin n → Bool) :
    (∑ t, discrepancy (x t) (y t)) = hammingDist x y := by
  simp only [discrepancy, Finset.sum_boole, hammingDist]

private theorem trans_nonneg {Y : Type*} [Fintype Y] (W : BinaryDMC Y) (b : Bool) (y : Y) :
    0 ≤ W.trans b y := by
  cases b <;> simp [BinaryDMC.trans, W.P0_nonneg, W.P1_nonneg]

/-- The overlap of three product-channel likelihoods is bounded by the
product of their three pair-distance weights. -/
theorem triple_overlap_le_distance_product {Y : Type*} [Fintype Y] (W : BinaryDMC Y)
    {n : ℕ} (x x' x'' : Fin n → Bool) (hz : 0 < W.zCoeff) (hz₁ : W.zCoeff < 1) :
    (∑ y : Fin n → Y, min (W.prodTrans x y) (min (W.prodTrans x' y) (W.prodTrans x'' y))) ≤
      W.zCoeff ^ (W.aW * (hammingDist x x' : ℝ)) *
        W.zCoeff ^ (W.aW * (hammingDist x' x'' : ℝ)) *
        W.zCoeff ^ (W.aW * (hammingDist x'' x : ℝ)) := by
  let affinity (t : Fin n) (y : Y) :=
    (W.trans (x t) y * W.trans (x' t) y * W.trans (x'' t) y) ^ (1 / 3 : ℝ)
  let totalDiscrepancy (t : Fin n) :=
    discrepancy (x t) (x' t) + discrepancy (x' t) (x'' t) + discrepancy (x'' t) (x t)
  have hLike (w : Fin n → Bool) (y : Fin n → Y) : 0 ≤ W.prodTrans w y :=
    Finset.prod_nonneg fun t _ => trans_nonneg W (w t) (y t)
  have hFactor (y : Fin n → Y) :
      (W.prodTrans x y * W.prodTrans x' y * W.prodTrans x'' y) ^ (1 / 3 : ℝ) =
        ∏ t, affinity t (y t) := by
    simp only [BinaryDMC.prodTrans, ← Finset.prod_mul_distrib, affinity]
    exact prod_rpow_nonneg Finset.univ _
      (fun t _ => mul_nonneg (mul_nonneg (trans_nonneg W (x t) (y t))
        (trans_nonneg W (x' t) (y t))) (trans_nonneg W (x'' t) (y t))) _
  have hCoord (t : Fin n) : (∑ y, affinity t y) ≤ W.zCoeff ^ (W.aW * totalDiscrepancy t) := by
    have h := triple_coordinate_moment_le W (x t) (x' t) (x'' t)
    unfold totalDiscrepancy
    rw [sum_three_discrepancies]
    by_cases heq : x t = x' t ∧ x' t = x'' t
    · simpa [heq, affinity] using h
    · rw [ite_eq_right heq, mul_comm W.aW, ← max_moment_eq_rpow W hz hz₁]
      simpa only [ite_eq_right heq, affinity] using h
  calc
    _ ≤ ∑ y : Fin n → Y, ∏ t, affinity t (y t) := by
      refine Finset.sum_le_sum fun y _ => ?_
      exact (min_three_le_cubic_mean (hLike x y) (hLike x' y) (hLike x'' y)).trans_eq (hFactor y)
    _ = ∏ t : Fin n, ∑ y : Y, affinity t y := (Fintype.prod_sum affinity).symm
    _ ≤ ∏ t : Fin n, W.zCoeff ^ (W.aW * totalDiscrepancy t) := by
      apply Finset.prod_le_prod₀
      · exact fun t _ => Finset.sum_nonneg fun y _ => Real.rpow_nonneg
          (mul_nonneg (mul_nonneg (trans_nonneg W (x t) y) (trans_nonneg W (x' t) y))
            (trans_nonneg W (x'' t) y)) _
      · exact fun t _ => hCoord t
    _ = _ := by
      rw [← Real.rpow_sum_of_pos hz, ← Finset.mul_sum]
      simp only [totalDiscrepancy, Finset.sum_add_distrib, sum_discrepancy]
      rw [mul_add, mul_add, Real.rpow_add hz, Real.rpow_add hz]

private theorem hammingDist_symm {n : ℕ} (x y : Fin n → Bool) :
    hammingDist x y = hammingDist y x := by
  simp only [hammingDist, ne_comm]

private def distinctPairs (M : ℕ) : Finset (Fin M × Fin M) :=
  Finset.univ.filter fun p => p.1 ≠ p.2

private theorem sum_distinct_pairs {n M : ℕ} (C : Codebook n M) (z : ℝ) (hM : 0 < M) :
    (∑ p ∈ distinctPairs M, z ^ hammingDist (C p.1) (C p.2)) = 2 * (M : ℝ) * Sz z C := by
  let inc : Finset (Fin M × Fin M) := Finset.univ.filter fun p => p.1 < p.2
  let dec : Finset (Fin M × Fin M) := Finset.univ.filter fun p => p.2 < p.1
  let w (p : Fin M × Fin M) := z ^ hammingDist (C p.1) (C p.2)
  have hUnion : distinctPairs M = inc ∪ dec := by
    ext p
    simp only [distinctPairs, inc, dec, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ne_iff_lt_or_gt
  have hDisjoint : Disjoint inc dec := by
    refine Finset.disjoint_left.mpr fun p hp hq => ?_
    exact lt_asymm (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2
  have hSwap : (∑ p ∈ dec, w p) = ∑ p ∈ inc, w p := by
    simp only [dec, inc, Finset.sum_filter]
    let g (p : Fin M × Fin M) := if p.1 < p.2 then w p else 0
    let e := Equiv.prodComm (Fin M) (Fin M)
    calc
      _ = ∑ p, g (e p) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        change (if p.2 < p.1 then w p else 0) = if p.2 < p.1 then w (p.2, p.1) else 0
        simp only [w, hammingDist_symm (C p.1) (C p.2)]
      _ = _ := Equiv.sum_comp e g
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  unfold Sz
  change (∑ p ∈ distinctPairs M, w p) = 2 * (M : ℝ) * ((1 / (M : ℝ)) * ∑ p ∈ inc, w p)
  rw [hUnion, Finset.sum_union hDisjoint, hSwap]
  field_simp
  ring

private theorem normalize_triple_energy {m s r : ℝ} (hm : 0 < m) (hs : 0 ≤ s) (hr : r ≤ 1) :
    (m ^ (2 * (1 - r)) * (2 * m * s) ^ r) ^ (3 / 2 : ℝ) / (6 * m) ≤
      (1 / 2 : ℝ) * m ^ (2 - 3 * r / 2) * s ^ (3 * r / 2) := by
  let q := 3 * r / 2
  have hq : q = r * (3 / 2) := by dsimp [q]; ring
  have h2 : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 3 := by
    rw [Real.rpow_div_two_eq_sqrt 3 (by norm_num), Real.rpow_ofNat]
    have hsqrt : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hpos : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
    have hle : Real.sqrt 2 ≤ 3 / 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hle hpos]
  have hConst : (2 : ℝ) ^ q ≤ 3 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (show q ≤ 3 / 2 by dsimp [q]; linarith)).trans h2
  have hScale : 2 * (1 - r) * (3 / 2) + q = 1 + (2 - q) := by dsimp [q]; ring
  rw [Real.mul_rpow (Real.rpow_nonneg hm.le _) (Real.rpow_nonneg (by positivity) _),
    ← Real.rpow_mul hm.le, ← Real.rpow_mul (by positivity : 0 ≤ 2 * m * s), ← hq,
    Real.mul_rpow (by positivity : 0 ≤ 2 * m) hs, Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) hm.le]
  have hReorder : m ^ (2 * (1 - r) * (3 / 2)) * ((2 : ℝ) ^ q * m ^ q * s ^ q) =
      (2 : ℝ) ^ q * (m ^ (2 * (1 - r) * (3 / 2)) * m ^ q) * s ^ q := by ring
  rw [hReorder, ← Real.rpow_add hm, hScale, Real.rpow_add hm, Real.rpow_one]
  change (2 : ℝ) ^ q * (m * m ^ (2 - q)) * s ^ q / (6 * m) ≤ (1 / 2 : ℝ) * m ^ (2 - q) * s ^ q
  apply (div_le_iff₀ (by positivity : 0 < 6 * m)).mpr
  calc
    _ ≤ 3 * (m * m ^ (2 - q)) * s ^ q := by gcongr
    _ = _ := by ring

/-- The triple term in the finite-blocklength converse, normalized by code size. -/
theorem triple_overlap_sum_upper {Y : Type*} [Fintype Y] (W : BinaryDMC Y)
    {n M : ℕ} (C : Codebook n M) (hM : 2 ≤ M) (hz : 0 < W.zCoeff) (hz₁ : W.zCoeff < 1)
    (hκ₀ : (1 / 2 : ℝ) ≤ W.kappaW) (hκ₁ : W.kappaW ≤ 1) :
    (∑ y : Fin n → Y, T3val Finset.univ (fun i => W.prodTrans (C i) y)) / (M : ℝ) ≤
      (1 / 2 : ℝ) * (M : ℝ) ^ W.kappaW * (Sz W.zCoeff C) ^ (2 - W.kappaW) := by
  let z := W.zCoeff
  let a := W.aW
  let r := 2 * a
  let m : ℝ := M
  let s := Sz z C
  let w (p : Fin M × Fin M) := z ^ hammingDist (C p.1) (C p.2)
  let K (i j : Fin M) := if i = j then 0 else z ^ (a * (hammingDist (C i) (C j) : ℝ))
  let triples : Finset ((Fin M × Fin M) × Fin M) :=
    Finset.univ.filter fun t => t.1.1 < t.1.2 ∧ t.1.2 < t.2
  let tripleTotal := ∑ y : Fin n → Y, T3val Finset.univ (fun i => W.prodTrans (C i) y)
  have hm : 0 < m := by
    change (0 : ℝ) < (M : ℝ)
    exact_mod_cast (by omega : 0 < M)
  have hs : 0 ≤ s := by unfold s Sz; positivity
  have hr₀ : 0 ≤ r := by unfold BinaryDMC.kappaW at hκ₁; dsimp [r, a]; linarith
  have hr₁ : r ≤ 1 := by unfold BinaryDMC.kappaW at hκ₀; dsimp [r, a]; linarith
  have hK : ∀ i j, K i j = K j i := by
    intro i j
    by_cases h : i = j
    · subst j; rfl
    · simp only [K, ite_eq_right h, ite_eq_right (Ne.symm h), hammingDist_symm (C i) (C j)]
  have hKdiag : ∀ i, K i i = 0 := fun i => ite_eq_left rfl
  have hTriple : tripleTotal ≤ ∑ t ∈ triples, K t.1.1 t.1.2 * K t.1.2 t.2 * K t.2 t.1.1 := by
    unfold tripleTotal T3val
    simp only [Finset.univ_product_univ]
    change (∑ y : Fin n → Y, ∑ t ∈ triples,
      min (W.prodTrans (C t.1.1) y) (min (W.prodTrans (C t.1.2) y) (W.prodTrans (C t.2) y))) ≤ _
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun t ht => ?_
    have hlt : t.1.1 < t.1.2 ∧ t.1.2 < t.2 := (Finset.mem_filter.mp ht).2
    simpa only [K, ite_eq_right hlt.1.ne, ite_eq_right hlt.2.ne, ite_eq_right (hlt.1.trans hlt.2).ne'] using
      triple_overlap_le_distance_product W (C t.1.1) (C t.1.2) (C t.2) hz hz₁
  have hTrace : 6 * tripleTotal ≤ (∑ i : Fin M, ∑ j : Fin M, K i j ^ 2) ^ (3 / 2 : ℝ) := by
    have h := trace_cube_le_frobenius_rpow K
    rw [trace_cube_eq_six_sum_increasing K hK hKdiag] at h
    exact (mul_le_mul_of_nonneg_left hTriple (by norm_num)).trans h
  have hFrob : (∑ i : Fin M, ∑ j : Fin M, K i j ^ 2) = ∑ p ∈ distinctPairs M, w p ^ r := by
    rw [← Fintype.sum_prod_type (fun p : Fin M × Fin M => K p.1 p.2 ^ 2)]
    simp only [distinctPairs, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : p.1 = p.2
    · simp [K, hp]
    · simp only [K, w, r, ite_eq_left hp, ite_eq_right hp]
      rw [← Real.rpow_mul_natCast hz.le, ← Real.rpow_natCast, ← Real.rpow_mul hz.le]
      congr 1
      push_cast
      ring
  have hNonempty : (distinctPairs M).Nonempty := by
    let i : Fin M := ⟨0, by omega⟩
    let j : Fin M := ⟨1, by omega⟩
    refine ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    intro h
    have hval := congrArg Fin.val h
    change (0 : ℕ) = 1 at hval
    omega
  have hCard : ((distinctPairs M).card : ℝ) ≤ m ^ 2 := by
    have h := Finset.card_filter_le (s := (Finset.univ : Finset (Fin M × Fin M)))
      (p := fun p => p.1 ≠ p.2)
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at h
    change ((distinctPairs M).card : ℝ) ≤ (M : ℝ) ^ 2
    exact_mod_cast (show (distinctPairs M).card ≤ M ^ 2 by simpa [distinctPairs, pow_two] using h)
  have hEnergy : (∑ i : Fin M, ∑ j : Fin M, K i j ^ 2) ≤ m ^ (2 * (1 - r)) * (2 * m * s) ^ r := by
    rw [hFrob]
    have hj := sum_rpow_le_card_factor (distinctPairs M) hNonempty
      (f := w) (fun p _ => pow_nonneg hz.le _) hr₀ hr₁
    rw [show (∑ p ∈ distinctPairs M, w p) = 2 * m * s from sum_distinct_pairs C z (by omega)] at hj
    refine hj.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by positivity) _))
    have h := Real.rpow_le_rpow (by positivity) hCard (sub_nonneg.mpr hr₁)
    simpa only [← Real.rpow_natCast_mul hm.le, Nat.cast_ofNat] using h
  have hTop := hTrace.trans (Real.rpow_le_rpow
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hEnergy (by norm_num))
  have hDivide : tripleTotal / m ≤
      (m ^ (2 * (1 - r)) * (2 * m * s) ^ r) ^ (3 / 2 : ℝ) / (6 * m) := by
    apply (div_le_div_iff₀ hm (by positivity : 0 < 6 * m)).mpr
    linarith [mul_le_mul_of_nonneg_right hTop hm.le]
  have hκ : 2 - 3 * r / 2 = W.kappaW := by unfold r a BinaryDMC.kappaW; ring
  have hExp : 3 * r / 2 = 2 - W.kappaW := by linarith
  have hNorm := normalize_triple_energy hm hs hr₁
  rw [hκ, hExp] at hNorm
  exact hDivide.trans hNorm

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp
