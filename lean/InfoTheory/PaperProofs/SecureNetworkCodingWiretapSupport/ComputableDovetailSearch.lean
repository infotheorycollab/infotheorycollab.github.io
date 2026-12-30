import InfoTheory.PaperProofs.SecureNetworkCodingWiretapSupport.ComputableDovetail
import InfoTheory.PaperProofs.SecureNetworkCodingWiretapSupport.MatroidDAGExec

/-!
# Computable Dovetailing Engine for Theorem 3 `(4) ⇒ (3)`

Implements and proves `Computable` + sound the full dovetailing search used in
Theorem 3 `(4) ⇒ (3)`:
1. `ratNonMemCode`: computable rational non-membership semidecider for `K_m`, calling a
   `Computable₂` `(KT-10.2)` oracle `code : ℕ → ℕ → Bool` on the free expansion `M_g`.
2. `extBoxesAt`: computable enumeration of shadow-certified exterior `QBox`es calling
   `ratNonMemCode` and Lemma 1 (`lemma1_shadow_property`).
3. `intBoxesAt` / `intCentersAt`: computable enumeration of rational-PMF entropic interior
   `QBox`es and centers using `negPLogPApprox`.
4. `dovetailStep`: computable stage-`t` grid-cover test calling `gridCoverTestQRep`
   (Lemma 3), proved to terminate for every valid `(m, bQ, εQ)` and yield a finite
   rational net `F` within Hausdorff distance `< ε` of `K_m(b)`.
-/

open scoped BigOperators
open Finset

namespace InfoTheory.PaperProofs.SecureNetworkCodingWiretap

open InfoTheory InfoTheory.Known InfoTheory.Bridge CitedInputs

/-! ## 1. Bitmask Boolean Operations and Rational Polymatroid Check -/

private lemma comp_bool_not : Computable (fun b : Bool => !b) :=
  (Computable.cond Computable.id (Computable.const false) (Computable.const true)).of_eq fun b => by
    cases b <;> rfl

private lemma comp_bool_and : Computable₂ (fun a b : Bool => a && b) :=
  (Computable.cond Computable.fst Computable.snd (Computable.const false)).of_eq fun p => by
    cases p.1 <;> rfl

private lemma comp_bool_or : Computable₂ (fun a b : Bool => a || b) :=
  (Computable.cond Computable.fst (Computable.const true) Computable.snd).of_eq fun p => by
    cases p.1 <;> rfl

private lemma comp_nat_le' : Computable₂ (fun a b : ℕ => decide (a ≤ b)) := by
  have h1 : Computable (fun p : ℕ × ℕ => Nat.casesOn (motive := fun _ => Bool) (p.1 - p.2) true (fun _ => false)) :=
    Computable.nat_casesOn (f := fun p : ℕ × ℕ => p.1 - p.2) (g := fun _ => true) (h := fun _ _ => false)
      Primrec.nat_sub.to_comp (Computable.const true) (Computable.const false).to₂
  exact h1.of_eq fun p => by
    by_cases h : p.1 ≤ p.2
    · have h0 : p.1 - p.2 = 0 := Nat.sub_eq_zero_of_le h
      simp [h, h0]
    · have hpos : 0 < p.1 - p.2 := Nat.sub_pos_of_lt (Nat.lt_of_not_ge h)
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      simp [h, hk]

private lemma comp_nat_lt' : Computable₂ (fun a b : ℕ => decide (a < b)) :=
  (comp_nat_le'.comp (Primrec.succ.to_comp.comp Computable.fst) Computable.snd).of_eq fun _ => rfl

private lemma comp_nat_min : Computable₂ (fun a b : ℕ => min a b) :=
  (Computable.cond comp_nat_le' Computable.fst Computable.snd).of_eq fun p => by
    by_cases h : p.1 ≤ p.2
    · simp [h]
    · simp [h, min_eq_right (le_of_not_ge h)]

/-- Computable subset test on bitmasks of width `m`. -/
def maskSubset (m a b : ℕ) : Bool :=
  (List.range m).all fun i => (!testBitNat a i) || testBitNat b i

/-- Computable union of two bitmasks of width `m`. -/
def maskUnion (m a b : ℕ) : ℕ :=
  ((List.range m).filter fun i => testBitNat a i || testBitNat b i).foldl (fun acc i => acc + 2 ^ i) 0

/-- Computable intersection of two bitmasks of width `m`. -/
def maskInter (m a b : ℕ) : ℕ :=
  ((List.range m).filter fun i => testBitNat a i && testBitNat b i).foldl (fun acc i => acc + 2 ^ i) 0

lemma computable_maskSubset : Computable (fun p : ℕ × ℕ × ℕ => maskSubset p.1 p.2.1 p.2.2) := by
  unfold maskSubset
  refine comp_list_all (Primrec.list_range.to_comp.comp Computable.fst) ?_
  exact (comp_bool_or.comp
    (comp_bool_not.comp (computable_testBitNat.comp (Computable.fst.comp (Computable.snd.comp Computable.fst)) Computable.snd))
    (computable_testBitNat.comp (Computable.snd.comp (Computable.snd.comp Computable.fst)) Computable.snd)).to₂

lemma computable_maskUnion : Computable (fun p : ℕ × ℕ × ℕ => maskUnion p.1 p.2.1 p.2.2) := by
  unfold maskUnion
  have hfilt : Computable (fun p : ℕ × ℕ × ℕ =>
      (List.range p.1).filter fun i => testBitNat p.2.1 i || testBitNat p.2.2 i) :=
    comp_list_filter (Primrec.list_range.to_comp.comp Computable.fst)
      (comp_bool_or.comp
        (computable_testBitNat.comp (Computable.fst.comp (Computable.snd.comp Computable.fst)) Computable.snd)
        (computable_testBitNat.comp (Computable.snd.comp (Computable.snd.comp Computable.fst)) Computable.snd)).to₂
  exact comp_list_foldl hfilt (Computable.const 0)
    (Primrec.nat_add.to_comp.comp (Computable.fst.comp Computable.snd)
      (computable_nat_pow2.comp (Computable.snd.comp Computable.snd))).to₂

lemma computable_maskInter : Computable (fun p : ℕ × ℕ × ℕ => maskInter p.1 p.2.1 p.2.2) := by
  unfold maskInter
  have hfilt : Computable (fun p : ℕ × ℕ × ℕ =>
      (List.range p.1).filter fun i => testBitNat p.2.1 i && testBitNat p.2.2 i) :=
    comp_list_filter (Primrec.list_range.to_comp.comp Computable.fst)
      (comp_bool_and.comp
        (computable_testBitNat.comp (Computable.fst.comp (Computable.snd.comp Computable.fst)) Computable.snd)
        (computable_testBitNat.comp (Computable.snd.comp (Computable.snd.comp Computable.fst)) Computable.snd)).to₂
  exact comp_list_foldl hfilt (Computable.const 0)
    (Primrec.nat_add.to_comp.comp (Computable.fst.comp Computable.snd)
      (computable_nat_pow2.comp (Computable.snd.comp Computable.snd))).to₂

lemma maskSubset_iff (m a b : ℕ) :
    maskSubset m a b = true ↔ bitmaskToFinset m a ⊆ bitmaskToFinset m b := by
  unfold maskSubset bitmaskToFinset
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    testBitNat_eq, Finset.subset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h i hi
    rcases h i.1 i.2 with hf | ht
    · rw [hf] at hi; cases hi
    · exact ht
  · intro h i hi
    cases hbit : a.testBit i
    · exact Or.inl rfl
    · exact Or.inr (@h ⟨i, hi⟩ hbit)

private lemma foldl_add_pow2_eq_sum (L : List ℕ) (init : ℕ) :
    L.foldl (fun acc i => acc + 2 ^ i) init = init + (L.map (fun i => 2 ^ i)).sum := by
  induction L generalizing init with
  | nil => simp
  | cons x xs ih => simp [ih, add_assoc]

private lemma filter_range_sum_pow2 (m : ℕ) (p : ℕ → Bool) :
    ((List.range m).filter p).foldl (fun acc i => acc + 2 ^ i) 0 =
      finsetToBitmask (Finset.univ.filter (fun i : Fin m => p i.1 = true)) := by
  rw [foldl_add_pow2_eq_sum, zero_add]
  unfold finsetToBitmask
  have hnodup : ((List.range m).filter p).Nodup := List.nodup_range.filter p
  have h1 : (((List.range m).filter p).map (fun i => 2 ^ i)).sum =
      ∑ i ∈ ((List.range m).filter p).toFinset, 2 ^ i :=
    (List.sum_toFinset _ hnodup).symm
  rw [h1]
  refine Finset.sum_bij (fun i hi => ⟨i, List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hi)).1⟩)
    ?_ ?_ ?_ ?_
  · intro i hi
    have hmem := List.mem_filter.mp (List.mem_toFinset.mp hi)
    simp [Finset.mem_filter, hmem.2]
  · intro i₁ _ i₂ _ h; exact congrArg Fin.val h
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact ⟨i.1, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr i.2, hi⟩), rfl⟩
  · intro _ _; rfl

lemma maskUnion_eq (m a b : ℕ) :
    maskUnion m a b = finsetToBitmask (bitmaskToFinset m a ∪ bitmaskToFinset m b) := by
  unfold maskUnion
  rw [filter_range_sum_pow2]
  congr 1; ext i; simp [bitmaskToFinset, testBitNat_eq]

lemma maskInter_eq (m a b : ℕ) :
    maskInter m a b = finsetToBitmask (bitmaskToFinset m a ∩ bitmaskToFinset m b) := by
  unfold maskInter
  rw [filter_range_sum_pow2]
  congr 1; ext i; simp [bitmaskToFinset, testBitNat_eq]

/-- Computable test whether a `QRep` list `v` represents a rational polymatroid on `Fin m`. -/
def isRatPolymatroidList (m : ℕ) (v : List QRep) : Bool :=
  let v0 := v.getD 0 qrepZero
  qrepLe v0 qrepZero && qrepLe qrepZero v0 &&
  ((List.range (2 ^ m)).all fun a =>
    (List.range (2 ^ m)).all fun b =>
      (!maskSubset m a b) || qrepLe (v.getD a qrepZero) (v.getD b qrepZero)) &&
  ((List.range (2 ^ m)).all fun a =>
    (List.range (2 ^ m)).all fun b =>
      qrepLe
        (qrepAdd (v.getD (maskUnion m a b) qrepZero) (v.getD (maskInter m a b) qrepZero))
        (qrepAdd (v.getD a qrepZero) (v.getD b qrepZero)))

/-- Computable test whether all `2^m` entries of `v` are zero. -/
def isAllZeroList (m : ℕ) (v : List QRep) : Bool :=
  (List.range (2 ^ m)).all fun a =>
    let va := v.getD a qrepZero
    qrepLe va qrepZero && qrepLe qrepZero va

lemma computable_isRatPolymatroidList : Computable₂ isRatPolymatroidList := by
  unfold isRatPolymatroidList
  have hgetD : Computable₂ (fun (l : List QRep) (j : ℕ) => l.getD j qrepZero) :=
    (Primrec.list_getD qrepZero).to_comp
  have h0 : Computable (fun p : ℕ × List QRep =>
      qrepLe (p.2.getD 0 qrepZero) qrepZero && qrepLe qrepZero (p.2.getD 0 qrepZero)) :=
    comp_bool_and.comp
      (computable_qrepLe.comp (hgetD.comp Computable.snd (Computable.const 0)) (Computable.const qrepZero))
      (computable_qrepLe.comp (Computable.const qrepZero) (hgetD.comp Computable.snd (Computable.const 0)))
  have hrange : Computable (fun p : ℕ × List QRep => List.range (2 ^ p.1)) :=
    Primrec.list_range.to_comp.comp (computable_nat_pow2.comp Computable.fst)
  have hmono : Computable (fun p : ℕ × List QRep =>
      (List.range (2 ^ p.1)).all fun a =>
        (List.range (2 ^ p.1)).all fun b =>
          (!maskSubset p.1 a b) || qrepLe (p.2.getD a qrepZero) (p.2.getD b qrepZero)) :=
    comp_list_all hrange
      (comp_list_all (hrange.comp Computable.fst)
        (comp_bool_or.comp
          (comp_bool_not.comp (computable_maskSubset.comp
            (Computable.pair (Computable.fst.comp (Computable.fst.comp Computable.fst))
              (Computable.pair (Computable.snd.comp Computable.fst) Computable.snd))))
          (computable_qrepLe.comp
            (hgetD.comp (Computable.snd.comp (Computable.fst.comp Computable.fst)) (Computable.snd.comp Computable.fst))
            (hgetD.comp (Computable.snd.comp (Computable.fst.comp Computable.fst)) Computable.snd))).to₂).to₂
  have hsub : Computable (fun p : ℕ × List QRep =>
      (List.range (2 ^ p.1)).all fun a =>
        (List.range (2 ^ p.1)).all fun b =>
          qrepLe
            (qrepAdd (p.2.getD (maskUnion p.1 a b) qrepZero) (p.2.getD (maskInter p.1 a b) qrepZero))
            (qrepAdd (p.2.getD a qrepZero) (p.2.getD b qrepZero))) :=
    comp_list_all hrange
      (comp_list_all (hrange.comp Computable.fst)
        (computable_qrepLe.comp
          (computable_qrepAdd.comp
            (hgetD.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))
              (computable_maskUnion.comp
                (Computable.pair (Computable.fst.comp (Computable.fst.comp Computable.fst))
                  (Computable.pair (Computable.snd.comp Computable.fst) Computable.snd))))
            (hgetD.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))
              (computable_maskInter.comp
                (Computable.pair (Computable.fst.comp (Computable.fst.comp Computable.fst))
                  (Computable.pair (Computable.snd.comp Computable.fst) Computable.snd)))))
          (computable_qrepAdd.comp
            (hgetD.comp (Computable.snd.comp (Computable.fst.comp Computable.fst)) (Computable.snd.comp Computable.fst))
            (hgetD.comp (Computable.snd.comp (Computable.fst.comp Computable.fst)) Computable.snd))).to₂).to₂
  exact comp_bool_and.comp (comp_bool_and.comp h0 hmono) hsub

lemma computable_isAllZeroList : Computable₂ isAllZeroList := by
  unfold isAllZeroList
  have hgetD : Computable₂ (fun (l : List QRep) (j : ℕ) => l.getD j qrepZero) :=
    (Primrec.list_getD qrepZero).to_comp
  refine comp_list_all (Primrec.list_range.to_comp.comp (computable_nat_pow2.comp Computable.fst)) ?_
  exact (comp_bool_and.comp
    (computable_qrepLe.comp (hgetD.comp (Computable.snd.comp Computable.fst) Computable.snd) (Computable.const qrepZero))
    (computable_qrepLe.comp (Computable.const qrepZero) (hgetD.comp (Computable.snd.comp Computable.fst) Computable.snd))).to₂

lemma isRatPolymatroidList_iff (m : ℕ) (v : List QRep) :
    isRatPolymatroidList m v = true ↔
      decodeRatVec m v ∅ = 0 ∧
      (∀ A B : Finset (Fin m), A ⊆ B → decodeRatVec m v A ≤ decodeRatVec m v B) ∧
      (∀ A B : Finset (Fin m),
        decodeRatVec m v (A ∪ B) + decodeRatVec m v (A ∩ B) ≤
          decodeRatVec m v A + decodeRatVec m v B) := by
  unfold isRatPolymatroidList decodeRatVec
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', qrepLe_iff, ratOfQRep_add]
  have hq0 : ratOfQRep qrepZero = 0 := by simp [ratOfQRep, qrepZero, qrepDen]
  simp only [hq0, finsetToBitmask_empty]
  constructor
  · rintro ⟨⟨⟨h0a, h0b⟩, hmono⟩, hsub⟩
    refine ⟨le_antisymm h0a h0b, fun A B hAB => ?_, fun A B => ?_⟩
    · have ha := finsetToBitmask_lt A
      have hb := finsetToBitmask_lt B
      rcases hmono (finsetToBitmask A) ha (finsetToBitmask B) hb with hns | hle
      · exfalso
        have htrue : maskSubset m (finsetToBitmask A) (finsetToBitmask B) = true := by
          rw [maskSubset_iff, bitmaskToFinset_finsetToBitmask, bitmaskToFinset_finsetToBitmask]; exact hAB
        rw [htrue] at hns; cases hns
      · exact hle
    · have ha := finsetToBitmask_lt A
      have hb := finsetToBitmask_lt B
      have h := hsub (finsetToBitmask A) ha (finsetToBitmask B) hb
      rw [maskUnion_eq, maskInter_eq, bitmaskToFinset_finsetToBitmask, bitmaskToFinset_finsetToBitmask] at h
      exact h
  · rintro ⟨h0, hmono, hsub⟩
    refine ⟨⟨⟨h0.le, h0.ge⟩, fun a ha b hb => ?_⟩, fun a ha b hb => ?_⟩
    · by_cases hms : maskSubset m a b = true
      · right
        have hAB := (maskSubset_iff m a b).mp hms
        have hle := hmono _ _ hAB
        rwa [finsetToBitmask_bitmaskToFinset ha, finsetToBitmask_bitmaskToFinset hb] at hle
      · left; exact Bool.eq_false_iff.mpr hms
    · have h := hsub (bitmaskToFinset m a) (bitmaskToFinset m b)
      rw [← maskUnion_eq, ← maskInter_eq, finsetToBitmask_bitmaskToFinset ha,
        finsetToBitmask_bitmaskToFinset hb] at h
      exact h

lemma isAllZeroList_iff (m : ℕ) (v : List QRep) :
    isAllZeroList m v = true ↔ ∀ A : Finset (Fin m), decodeRatVec m v A = 0 := by
  unfold isAllZeroList decodeRatVec
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, qrepLe_iff]
  have hq0 : ratOfQRep qrepZero = 0 := by simp [ratOfQRep, qrepZero, qrepDen]
  simp only [hq0]
  constructor
  · intro h A
    have hlt := finsetToBitmask_lt A
    exact le_antisymm (h _ hlt).1 (h _ hlt).2
  · intro h a ha
    have heq := h (bitmaskToFinset m a)
    rw [finsetToBitmask_bitmaskToFinset ha] at heq
    exact ⟨heq.le, heq.ge⟩

/-! ## 2. Computable Free-Expansion Matroid and `ratNonMemCode` -/

/-- Product of all `qrepDen` denominators across `0 .. 2^m - 1`. -/
def commonDenList (m : ℕ) (v : List QRep) : ℕ :=
  (List.range (2 ^ m)).foldl (fun acc a => acc * qrepDen (v.getD a qrepZero)) 1

/-- Clear denominators of a nonnegative `QRep` list `v` of length `2^m`. -/
def clearDenList (m : ℕ) (v : List QRep) : List ℕ :=
  let D := commonDenList m v
  (List.range (2 ^ m)).map fun a =>
    let q := v.getD a qrepZero
    (q.1 - q.2.1) * (D / qrepDen q)

/-- Ground-set size `∑_{i < m} g({i})` of the free expansion. -/
def freeExpSizeList (m : ℕ) (g : List ℕ) : ℕ :=
  (List.range m).foldl (fun acc i => acc + g.getD (2 ^ i) 0) 0

private def freeExpPrefixSum (g : List ℕ) (u : ℕ) : ℕ :=
  (List.range (u + 1)).foldl (fun acc v => acc + g.getD (2 ^ v) 0) 0

/-- Block index `u < m` of `x < freeExpSizeList m g` in the free expansion. -/
def freeExpBlockList (m : ℕ) (g : List ℕ) (x : ℕ) : ℕ :=
  ((List.range m).filter (fun u => decide (x < freeExpPrefixSum g u))).headD 0

private def freeExpEvalA (m : ℕ) (g : List ℕ) (Xmask Amask : ℕ) : ℕ :=
  g.getD Amask 0 +
    ((List.range (freeExpSizeList m g)).filter (fun x =>
      testBitNat Xmask x && !(testBitNat Amask (freeExpBlockList m g x)))).length

/-- Rank of `Xmask` in the free expansion matroid `M_g`. -/
def freeExpRankList (m : ℕ) (g : List ℕ) (Xmask : ℕ) : ℕ :=
  (List.range (2 ^ m)).foldl (fun acc Amask => min acc (freeExpEvalA m g Xmask Amask))
    (freeExpEvalA m g Xmask 0)

/-- Canonical `ℕ`-encoding of the free expansion matroid `M_g`. -/
def freeExpMatroidCode (m : ℕ) (g : List ℕ) : ℕ :=
  let sz := freeExpSizeList m g
  Encodable.encode (sz, (List.range (2 ^ sz)).map (freeExpRankList m g))

/-- Computable rational non-membership semidecider for `K_m` calling a `(KT-10.2)` oracle `code`. -/
def ratNonMemCode (code : ℕ → ℕ → Bool) (m : ℕ) (v : List QRep) (j : ℕ) : Bool :=
  if !isRatPolymatroidList m v then true
  else if isAllZeroList m v then false
  else code (freeExpMatroidCode m (clearDenList m v)) j

lemma computable_commonDenList : Computable₂ commonDenList := by
  unfold commonDenList
  have hgetD : Computable₂ (fun (l : List QRep) (j : ℕ) => l.getD j qrepZero) :=
    (Primrec.list_getD qrepZero).to_comp
  exact comp_list_foldl
    (Primrec.list_range.to_comp.comp (computable_nat_pow2.comp Computable.fst))
    (Computable.const 1)
    (Primrec.nat_mul.to_comp.comp (Computable.fst.comp Computable.snd)
      (computable_qrepDen.comp
        (hgetD.comp (Computable.snd.comp Computable.fst) (Computable.snd.comp Computable.snd)))).to₂

lemma computable_clearDenList : Computable₂ clearDenList := by
  unfold clearDenList
  have hgetD : Computable₂ (fun (l : List QRep) (j : ℕ) => l.getD j qrepZero) :=
    (Primrec.list_getD qrepZero).to_comp
  refine comp_list_map
    (Primrec.list_range.to_comp.comp (computable_nat_pow2.comp Computable.fst)) ?_
  have hq : Computable (fun p : (ℕ × List QRep) × ℕ => p.1.2.getD p.2 qrepZero) :=
    hgetD.comp (Computable.snd.comp Computable.fst) Computable.snd
  exact (Primrec.nat_mul.to_comp.comp
    (Primrec.nat_sub.to_comp.comp (Computable.fst.comp hq) (Computable.fst.comp (Computable.snd.comp hq)))
    (Primrec.nat_div.to_comp.comp
      (computable_commonDenList.comp (Computable.fst.comp Computable.fst) (Computable.snd.comp Computable.fst))
      (computable_qrepDen.comp hq))).to₂

lemma computable_freeExpSizeList : Computable₂ freeExpSizeList := by
  unfold freeExpSizeList
  have hgetD0 : Computable₂ (fun (l : List ℕ) (i : ℕ) => l.getD i 0) := (Primrec.list_getD 0).to_comp
  exact comp_list_foldl (Primrec.list_range.to_comp.comp Computable.fst) (Computable.const 0)
    (Primrec.nat_add.to_comp.comp (Computable.fst.comp Computable.snd)
      (hgetD0.comp (Computable.snd.comp Computable.fst)
        (computable_nat_pow2.comp (Computable.snd.comp Computable.snd)))).to₂

private lemma computable_freeExpPrefixSum : Computable₂ freeExpPrefixSum := by
  unfold freeExpPrefixSum
  have hgetD0 : Computable₂ (fun (l : List ℕ) (i : ℕ) => l.getD i 0) := (Primrec.list_getD 0).to_comp
  exact comp_list_foldl
    (Primrec.list_range.to_comp.comp (Primrec.succ.to_comp.comp Computable.snd))
    (Computable.const 0)
    (Primrec.nat_add.to_comp.comp (Computable.fst.comp Computable.snd)
      (hgetD0.comp (Computable.fst.comp Computable.fst)
        (computable_nat_pow2.comp (Computable.snd.comp Computable.snd)))).to₂

lemma computable_freeExpBlockList :
    Computable (fun p : ℕ × List ℕ × ℕ => freeExpBlockList p.1 p.2.1 p.2.2) := by
  unfold freeExpBlockList
  have hhead : Computable (fun l : List ℕ => l.headD 0) :=
    (Computable.option_casesOn Primrec.list_head?.to_comp (Computable.const 0) Computable.snd.to₂).of_eq fun l => by
      cases l <;> rfl
  have hfilt : Computable (fun p : ℕ × List ℕ × ℕ =>
      (List.range p.1).filter fun u => decide (p.2.2 < freeExpPrefixSum p.2.1 u)) :=
    comp_list_filter (Primrec.list_range.to_comp.comp Computable.fst)
      (comp_nat_lt'.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))
        (computable_freeExpPrefixSum.comp (Computable.fst.comp (Computable.snd.comp Computable.fst)) Computable.snd)).to₂
  exact hhead.comp hfilt

private lemma computable_freeExpEvalA :
    Computable (fun q : (ℕ × List ℕ × ℕ) × ℕ => freeExpEvalA q.1.1 q.1.2.1 q.1.2.2 q.2) := by
  unfold freeExpEvalA
  have hgetD0 : Computable₂ (fun (l : List ℕ) (i : ℕ) => l.getD i 0) := (Primrec.list_getD 0).to_comp
  have hfilt := comp_list_filter
    (Primrec.list_range.to_comp.comp
      (computable_freeExpSizeList.comp (Computable.fst.comp Computable.fst)
        (Computable.fst.comp (Computable.snd.comp Computable.fst))))
    (comp_bool_and.comp
      (computable_testBitNat.comp (Computable.snd.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))) Computable.snd)
      (comp_bool_not.comp
        (computable_testBitNat.comp (Computable.snd.comp Computable.fst)
          (computable_freeExpBlockList.comp
            (Computable.pair (Computable.fst.comp (Computable.fst.comp Computable.fst))
              (Computable.pair (Computable.fst.comp (Computable.snd.comp (Computable.fst.comp Computable.fst)))
                Computable.snd)))))).to₂
  exact Primrec.nat_add.to_comp.comp
    (hgetD0.comp (Computable.fst.comp (Computable.snd.comp Computable.fst)) Computable.snd)
    (Computable.list_length.comp hfilt)

private def freeExpRankFold (ctx : ℕ) : ℕ :=
  let m := Option.casesOn (motive := fun _ => ℕ) (Encodable.decode (α := ℕ × List ℕ × ℕ) ctx) 0 fun p => p.1
  let eval0 := Option.casesOn (motive := fun _ => ℕ) (Encodable.decode (α := ℕ × List ℕ × ℕ) ctx) 0 fun p => freeExpEvalA p.1 p.2.1 p.2.2 0
  (List.range (2 ^ m)).foldl
    (fun acc Amask =>
      min acc (Option.casesOn (motive := fun _ => ℕ) (Encodable.decode (α := ℕ × List ℕ × ℕ) ctx) 0 fun p => freeExpEvalA p.1 p.2.1 p.2.2 Amask))
    eval0

set_option maxHeartbeats 800000 in
private lemma computable_freeExpRankFold_gen
    (evalA : (ℕ × List ℕ × ℕ) × ℕ → ℕ) (hevalA : Computable evalA) :
    Computable (fun ctx : ℕ =>
      let m := Option.casesOn (motive := fun _ => ℕ) (Encodable.decode (α := ℕ × List ℕ × ℕ) ctx) 0 fun p => p.1
      let eval0 := Option.casesOn (motive := fun _ => ℕ) (Encodable.decode (α := ℕ × List ℕ × ℕ) ctx) 0 fun p => evalA (p, 0)
      (List.range (2 ^ m)).foldl
        (fun acc Amask =>
          min acc (Option.casesOn (motive := fun _ => ℕ) (Encodable.decode (α := ℕ × List ℕ × ℕ) ctx) 0 fun p => evalA (p, Amask)))
        eval0) := by
  have hdec : Computable (fun ctx : ℕ => Encodable.decode (α := ℕ × List ℕ × ℕ) ctx) := Computable.decode
  have hm : Computable (fun ctx : ℕ => Option.casesOn (motive := fun _ => ℕ) (Encodable.decode (α := ℕ × List ℕ × ℕ) ctx) 0 fun p => p.1) :=
    Computable.option_casesOn hdec (Computable.const 0) (Computable.fst.comp Computable.snd).to₂
  have heval0 : Computable (fun ctx : ℕ => Option.casesOn (motive := fun _ => ℕ) (Encodable.decode (α := ℕ × List ℕ × ℕ) ctx) 0 fun p => evalA (p, 0)) :=
    Computable.option_casesOn hdec (Computable.const 0)
      (hevalA.comp (Computable.pair Computable.snd (Computable.const 0))).to₂
  have hevalStep : Computable (fun q : ℕ × (ℕ × ℕ) =>
      Option.casesOn (motive := fun _ => ℕ) (Encodable.decode (α := ℕ × List ℕ × ℕ) q.1) 0 fun p => evalA (p, q.2.2)) :=
    Computable.option_casesOn (hdec.comp Computable.fst) (Computable.const 0)
      (hevalA.comp (Computable.pair Computable.snd (Computable.snd.comp (Computable.snd.comp Computable.fst)))).to₂
  have hstep : Computable₂ (fun (ctx : ℕ) (q : ℕ × ℕ) =>
      min q.1 (Option.casesOn (motive := fun _ => ℕ) (Encodable.decode (α := ℕ × List ℕ × ℕ) ctx) 0 fun p => evalA (p, q.2))) :=
    (comp_nat_min.comp (Computable.fst.comp Computable.snd) hevalStep).of_eq fun _ => rfl
  exact comp_list_foldl (Primrec.list_range.to_comp.comp (computable_nat_pow2.comp hm)) heval0 hstep

private lemma computable_freeExpRankFold : Computable freeExpRankFold :=
  computable_freeExpRankFold_gen (fun q => freeExpEvalA q.1.1 q.1.2.1 q.1.2.2 q.2) computable_freeExpEvalA

lemma computable_freeExpRankList :
    Computable (fun p : ℕ × List ℕ × ℕ => freeExpRankList p.1 p.2.1 p.2.2) :=
  (computable_freeExpRankFold.comp Computable.encode).of_eq fun p => by
    simp only [freeExpRankFold, freeExpRankList, Encodable.encodek]

lemma computable_freeExpMatroidCode : Computable₂ freeExpMatroidCode := by
  unfold freeExpMatroidCode
  exact Computable.encode.comp
    (Computable.pair computable_freeExpSizeList
      (comp_list_map (Primrec.list_range.to_comp.comp (computable_nat_pow2.comp computable_freeExpSizeList))
        (computable_freeExpRankList.comp
          (Computable.pair (Computable.fst.comp Computable.fst)
            (Computable.pair (Computable.snd.comp Computable.fst) Computable.snd))).to₂))

lemma computable_ratNonMemCode {code : ℕ → ℕ → Bool} (hcode : Computable₂ code) :
    Computable (fun p : ℕ × List QRep × ℕ => ratNonMemCode code p.1 p.2.1 p.2.2) := by
  unfold ratNonMemCode
  have h1 : Computable (fun p : ℕ × List QRep × ℕ => !isRatPolymatroidList p.1 p.2.1) :=
    comp_bool_not.comp (computable_isRatPolymatroidList.comp Computable.fst (Computable.fst.comp Computable.snd))
  have h2 : Computable (fun p : ℕ × List QRep × ℕ => isAllZeroList p.1 p.2.1) :=
    computable_isAllZeroList.comp Computable.fst (Computable.fst.comp Computable.snd)
  have h3 : Computable (fun p : ℕ × List QRep × ℕ => code (freeExpMatroidCode p.1 (clearDenList p.1 p.2.1)) p.2.2) :=
    hcode.comp
      (computable_freeExpMatroidCode.comp Computable.fst
        (computable_clearDenList.comp Computable.fst (Computable.fst.comp Computable.snd)))
      (Computable.snd.comp Computable.snd)
  exact (Computable.cond h1 (Computable.const true)
    (Computable.cond h2 (Computable.const false) h3)).of_eq fun p => by
      cases isRatPolymatroidList p.1 p.2.1 <;> cases isAllZeroList p.1 p.2.1 <;> rfl

-- Correctness lemmas for commonDenList, clearDenList, freeExp*, and ratNonMemCode

private lemma foldl_mul_pos {α : Type*} (L : List α) (f : α → ℕ) (hf : ∀ x ∈ L, 0 < f x)
    (init : ℕ) (hinit : 0 < init) : 0 < L.foldl (fun acc x => acc * f x) init := by
  induction L generalizing init with
  | nil => exact hinit
  | cons x xs ih =>
    exact ih (fun y hy => hf y (List.mem_cons_of_mem _ hy)) _ (Nat.mul_pos hinit (hf x (List.mem_cons_self ..)))

private lemma dvd_foldl_mul {α : Type*} (L : List α) (f : α → ℕ) (init : ℕ) :
    ∀ x ∈ L, f x ∣ L.foldl (fun acc y => acc * f y) init := by
  have hdvd_init : ∀ (M : List α) (k : ℕ), k ∣ M.foldl (fun acc y => acc * f y) k := by
    intro M
    induction M with
    | nil => intro k; exact dvd_refl k
    | cons y ys ih =>
      intro k
      exact dvd_trans (dvd_mul_right k (f y)) (ih (k * f y))
  induction L generalizing init with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hxs
    · exact dvd_trans (dvd_mul_left (f x) init) (hdvd_init ys (init * f x))
    · exact ih (init * f y) x hxs

lemma commonDenList_pos (m : ℕ) (v : List QRep) : 0 < commonDenList m v :=
  foldl_mul_pos _ _ (fun _ _ => qrepDen_pos _) 1 Nat.one_pos

lemma qrepDen_dvd_commonDenList (m : ℕ) (v : List QRep) {a : ℕ} (ha : a < 2 ^ m) :
    qrepDen (v.getD a qrepZero) ∣ commonDenList m v :=
  dvd_foldl_mul _ _ 1 a (List.mem_range.mpr ha)

lemma clearDenList_getD_cast {m : ℕ} {v : List QRep}
    (hnn : ∀ a < 2 ^ m, 0 ≤ ratOfQRep (v.getD a qrepZero)) {a : ℕ} (ha : a < 2 ^ m) :
    (((clearDenList m v).getD a 0 : ℕ) : ℚ) =
      (commonDenList m v : ℚ) * ratOfQRep (v.getD a qrepZero) := by
  have hget : (clearDenList m v).getD a 0 =
      ((v.getD a qrepZero).1 - (v.getD a qrepZero).2.1) *
        (commonDenList m v / qrepDen (v.getD a qrepZero)) := by
    unfold clearDenList
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [ha])]
    simp
  rw [hget]
  set q := v.getD a qrepZero
  have hden_pos : 0 < qrepDen q := qrepDen_pos q
  have hden_posQ : (0 : ℚ) < (qrepDen q : ℚ) := Nat.cast_pos.mpr hden_pos
  have hqnn : 0 ≤ ratOfQRep q := hnn a ha
  have hle : q.2.1 ≤ q.1 := by
    unfold ratOfQRep at hqnn
    have hnum : (0 : ℚ) ≤ (q.1 : ℚ) - (q.2.1 : ℚ) := by
      have h := mul_nonneg hqnn hden_posQ.le
      rwa [div_mul_cancel₀ _ hden_posQ.ne'] at h
    exact_mod_cast (show (q.2.1 : ℚ) ≤ (q.1 : ℚ) by linarith)
  have hdvd : qrepDen q ∣ commonDenList m v := qrepDen_dvd_commonDenList m v ha
  have hmul : commonDenList m v / qrepDen q * qrepDen q = commonDenList m v := Nat.div_mul_cancel hdvd
  have hmulQ : ((commonDenList m v / qrepDen q : ℕ) : ℚ) * (qrepDen q : ℚ) = (commonDenList m v : ℚ) := by
    exact_mod_cast hmul
  rw [Nat.cast_mul, Nat.cast_sub hle]
  unfold ratOfQRep
  have hne : (qrepDen q : ℚ) ≠ 0 := hden_posQ.ne'
  field_simp
  rw [mul_assoc, hmulQ]

/-- Build an `IntPolymatroid m` from `clearDenList m v` when `isRatPolymatroidList m v = true`. -/
def intPolyOfClearDen {m : ℕ} (v : List QRep) (hpoly : isRatPolymatroidList m v = true) :
    IntPolymatroid m :=
  have hp := (isRatPolymatroidList_iff m v).mp hpoly
  have hnn : ∀ a < 2 ^ m, 0 ≤ ratOfQRep (v.getD a qrepZero) := fun a ha => by
    have h := hp.2.1 ∅ (bitmaskToFinset m a) (Finset.empty_subset _)
    rw [hp.1] at h
    unfold decodeRatVec at h
    rwa [finsetToBitmask_bitmaskToFinset ha] at h
  have hDpos : (0 : ℚ) < (commonDenList m v : ℚ) := Nat.cast_pos.mpr (commonDenList_pos m v)
  { val := fun A => (clearDenList m v).getD (finsetToBitmask A) 0
    val_empty := by
      have hQ : (((clearDenList m v).getD (finsetToBitmask (∅ : Finset (Fin m))) 0 : ℕ) : ℚ) = 0 := by
        rw [clearDenList_getD_cast hnn (finsetToBitmask_lt ∅)]
        have h0 : ratOfQRep (v.getD (finsetToBitmask (∅ : Finset (Fin m))) qrepZero) = 0 := hp.1
        rw [h0, mul_zero]
      exact_mod_cast hQ
    val_mono := fun {S T} hST => by
      have hQ : (((clearDenList m v).getD (finsetToBitmask S) 0 : ℕ) : ℚ) ≤
          (((clearDenList m v).getD (finsetToBitmask T) 0 : ℕ) : ℚ) := by
        rw [clearDenList_getD_cast hnn (finsetToBitmask_lt S),
            clearDenList_getD_cast hnn (finsetToBitmask_lt T)]
        exact mul_le_mul_of_nonneg_left (hp.2.1 S T hST) hDpos.le
      exact_mod_cast hQ
    val_submod := fun S T => by
      have hQ : (((clearDenList m v).getD (finsetToBitmask (S ∪ T)) 0 : ℕ) : ℚ) +
          (((clearDenList m v).getD (finsetToBitmask (S ∩ T)) 0 : ℕ) : ℚ) ≤
          (((clearDenList m v).getD (finsetToBitmask S) 0 : ℕ) : ℚ) +
          (((clearDenList m v).getD (finsetToBitmask T) 0 : ℕ) : ℚ) := by
        rw [clearDenList_getD_cast hnn (finsetToBitmask_lt (S ∪ T)),
            clearDenList_getD_cast hnn (finsetToBitmask_lt (S ∩ T)),
            clearDenList_getD_cast hnn (finsetToBitmask_lt S),
            clearDenList_getD_cast hnn (finsetToBitmask_lt T), ← mul_add, ← mul_add]
        exact mul_le_mul_of_nonneg_left (hp.2.2 S T) hDpos.le
      exact_mod_cast hQ }

private lemma foldl_add_range (n : ℕ) (f : ℕ → ℕ) (init : ℕ) :
    (List.range n).foldl (fun acc i => acc + f i) init = init + ∑ i : Fin n, f i.1 := by
  induction n generalizing init with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_concat, ih, Fin.sum_univ_castSucc]
    simp [add_assoc]

lemma freeExpSizeList_eq {m : ℕ} (v : List QRep) (hpoly : isRatPolymatroidList m v = true) :
    freeExpSizeList m (clearDenList m v) = freeExpansionSize (intPolyOfClearDen v hpoly) := by
  unfold freeExpSizeList freeExpansionSize intPolyOfClearDen
  rw [foldl_add_range, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [finsetToBitmask]

private lemma sum_prefix_step {m : ℕ} (f : Fin m → ℕ) (u : Fin m) :
    (∑ v : Fin m, if v.1 < u.1 then f v else 0) + f u =
      ∑ v : Fin m, if v.1 ≤ u.1 then f v else 0 := by
  have hsplit : ∀ v : Fin m,
      (if v.1 ≤ u.1 then f v else 0) =
      (if v.1 < u.1 then f v else 0) + (if v = u then f v else 0) := by
    intro v
    by_cases hlt : v.1 < u.1
    · have hne : v ≠ u := fun h => by subst h; omega
      simp [hlt, le_of_lt hlt, hne]
    · by_cases heq : v = u
      · subst heq; simp
      · have hgt : ¬ v.1 ≤ u.1 := by
          intro hle; exact heq (Fin.ext (by omega))
        simp [hlt, heq, hgt]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

private lemma freeExpansionBlock_go_bounds {m : ℕ} (g : IntPolymatroid m)
    (x : Fin (freeExpansionSize g)) :
    ∀ (k : ℕ) (hk : k ≤ m) (rem : ℕ),
      rem + (∑ v : Fin m, if v.1 < m - k then g.val {v} else 0) = x.1 →
      let u := freeExpansionBlock.go g x k hk rem
      (∑ v : Fin m, if v.1 < u.1 then g.val {v} else 0) ≤ x.1 ∧
        x.1 < (∑ v : Fin m, if v.1 ≤ u.1 then g.val {v} else 0) := by
  intro k
  induction k with
  | zero =>
    intro hk rem hrem
    exfalso
    have hsum : (∑ v : Fin m, if v.1 < m - 0 then g.val {v} else 0) = freeExpansionSize g := by
      unfold freeExpansionSize
      refine Finset.sum_congr rfl fun v _ => by simp [v.2]
    rw [hsum] at hrem
    have hx := x.2
    omega
  | succ k ih =>
    intro hk rem hrem
    dsimp only [freeExpansionBlock.go]
    set u0 : Fin m := ⟨m - (k + 1), by omega⟩
    by_cases hlt : rem < g.val {u0}
    · simp only [hlt, ↓reduceIte]
      have hu0 : u0.1 = m - (k + 1) := rfl
      refine ⟨by rw [hu0]; omega, ?_⟩
      rw [← sum_prefix_step (fun v => g.val {v}) u0, hu0]
      omega
    · simp only [hlt, ↓reduceIte]
      apply ih (by omega) (rem - g.val {u0})
      have heq_sub : m - k = u0.1 + 1 := by simp only [u0]; omega
      have hstep : (∑ v : Fin m, if v.1 < m - k then g.val {v} else 0) =
          (∑ v : Fin m, if v.1 < u0.1 then g.val {v} else 0) + g.val {u0} := by
        rw [sum_prefix_step (fun v => g.val {v}) u0]
        refine Finset.sum_congr rfl fun v _ => by
          have : (v.1 < m - k) ↔ (v.1 ≤ u0.1) := by omega
          simp [this]
      rw [hstep]
      have hsub : m - (k + 1) = u0.1 := rfl
      rw [hsub] at hrem
      omega

lemma freeExpBlockList_eq {m : ℕ} (v : List QRep) (hpoly : isRatPolymatroidList m v = true)
    (x : Fin (freeExpansionSize (intPolyOfClearDen v hpoly))) :
    freeExpBlockList m (clearDenList m v) x.1 = (freeExpansionBlock (intPolyOfClearDen v hpoly) x).1 := by
  let g := intPolyOfClearDen v hpoly
  have hsum_eq : ∀ u : ℕ, u < m →
      freeExpPrefixSum (clearDenList m v) u =
        ∑ w : Fin m, if w.1 ≤ u then g.val {w} else 0 := by
    intro u hu
    unfold freeExpPrefixSum
    rw [foldl_add_range, zero_add]
    have hbij : ∑ i : Fin (u + 1), (clearDenList m v).getD (2 ^ i.1) 0 =
        ∑ w ∈ Finset.univ.filter (fun w : Fin m => w.1 ≤ u), g.val {w} := by
      refine Finset.sum_nbij' (fun i => ⟨i.1, by omega⟩)
        (fun w => if hw : w.1 ≤ u then ⟨w.1, by omega⟩ else ⟨0, by omega⟩) ?_ ?_ ?_ ?_ ?_
      · intro i _; simp [Finset.mem_filter]; omega
      · intro w _; exact Finset.mem_univ _
      · intro i _; have : i.1 ≤ u := by omega
        simp [this]
      · intro w hw
        have hw' : w.1 ≤ u := (Finset.mem_filter.mp hw).2
        simp [hw']
      · intro i _; simp [g, intPolyOfClearDen, finsetToBitmask]
    rw [hbij, Finset.sum_filter]
  have hgo := freeExpansionBlock_go_bounds g x m le_rfl x.1 (by simp)
  set uStar := freeExpansionBlock g x
  have huStar_lt : uStar.1 < m := uStar.2
  let L := (List.range m).filter (fun u => decide (x.1 < freeExpPrefixSum (clearDenList m v) u))
  have huStar_mem : uStar.1 ∈ L := by
    rw [List.mem_filter, List.mem_range, decide_eq_true_eq, hsum_eq uStar.1 huStar_lt]
    exact ⟨huStar_lt, hgo.2⟩
  obtain ⟨hd, tl, hL⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem huStar_mem)
  have hhead : freeExpBlockList m (clearDenList m v) x.1 = hd := by
    change L.headD 0 = hd
    rw [hL]; rfl
  rw [hhead]
  have hhd_mem : hd ∈ L := by rw [hL]; exact List.mem_cons_self ..
  have hhd_spec := List.mem_filter.mp hhd_mem
  have hhd_lt : hd < m := List.mem_range.mp hhd_spec.1
  have hhd_x : x.1 < ∑ w : Fin m, if w.1 ≤ hd then g.val {w} else 0 := by
    have := of_decide_eq_true hhd_spec.2
    rwa [hsum_eq hd hhd_lt] at this
  have hle1 : hd ≤ uStar.1 := by
    have hsorted : L.Pairwise (· < ·) := List.pairwise_lt_range.filter _
    rw [hL, List.pairwise_cons] at hsorted
    rw [hL, List.mem_cons] at huStar_mem
    rcases huStar_mem with rfl | htl
    · exact le_rfl
    · exact le_of_lt (hsorted.1 _ htl)
  have hle2 : uStar.1 ≤ hd := by
    by_contra hlt
    have hhd_lt_u : hd < uStar.1 := by omega
    have hmono_sum : (∑ w : Fin m, if w.1 ≤ hd then g.val {w} else 0) ≤
        (∑ w : Fin m, if w.1 < uStar.1 then g.val {w} else 0) := by
      refine Finset.sum_le_sum fun w _ => ?_
      split_ifs with h1 h2
      · exact le_rfl
      · omega
      · exact Nat.zero_le _
      · exact le_rfl
    have hgo1 : (∑ w : Fin m, if w.1 < uStar.1 then g.val {w} else 0) ≤ x.1 := hgo.1
    omega
  omega

lemma freeExpRankList_eq {m : ℕ} (v : List QRep) (hpoly : isRatPolymatroidList m v = true)
    (Xmask : ℕ) :
    freeExpRankList m (clearDenList m v) Xmask =
      freeExpansionRank (intPolyOfClearDen v hpoly)
        (bitmaskToFinset (freeExpansionSize (intPolyOfClearDen v hpoly)) Xmask) := by
  set g := intPolyOfClearDen v hpoly
  have hsz : freeExpSizeList m (clearDenList m v) = freeExpansionSize g := freeExpSizeList_eq v hpoly
  unfold freeExpRankList freeExpansionRank
  let evalA := freeExpEvalA m (clearDenList m v) Xmask
  have heval_eq : ∀ (A : Finset (Fin m)),
      evalA (finsetToBitmask A) =
        g.val A + ((bitmaskToFinset (freeExpansionSize g) Xmask).filter
          (fun x => freeExpansionBlock g x ∉ A)).card := by
    intro A
    dsimp only [evalA, freeExpEvalA]
    rw [hsz]
    have hgA : (clearDenList m v).getD (finsetToBitmask A) 0 = g.val A := rfl
    rw [hgA]
    congr 1
    have hcard : ((List.range (freeExpansionSize g)).filter (fun x =>
        testBitNat Xmask x && !(testBitNat (finsetToBitmask A) (freeExpBlockList m (clearDenList m v) x)))).length =
      ((Finset.univ : Finset (Fin (freeExpansionSize g))).filter (fun x =>
        Xmask.testBit x.1 && !((finsetToBitmask A).testBit (freeExpBlockList m (clearDenList m v) x.1)))).card := by
      have hnd : ((List.range (freeExpansionSize g)).filter (fun x =>
          testBitNat Xmask x && !(testBitNat (finsetToBitmask A) (freeExpBlockList m (clearDenList m v) x)))).Nodup :=
        List.nodup_range.filter _
      rw [← List.toFinset_card_of_nodup hnd]
      refine Finset.card_bij (fun x hx => ⟨x, List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hx)).1⟩)
        ?_ ?_ ?_
      · intro x hx
        have hmem := List.mem_filter.mp (List.mem_toFinset.mp hx)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simpa [testBitNat_eq] using hmem.2
      · intro x₁ _ x₂ _ h; exact congrArg Fin.val h
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        refine ⟨x.1, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr x.2, ?_⟩), rfl⟩
        simpa [testBitNat_eq] using hx
    rw [hcard]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, bitmaskToFinset,
      Bool.and_eq_true, Bool.not_eq_true']
    rw [freeExpBlockList_eq v hpoly x, finsetToBitmask_testBit]
    simp [g]
  -- Show foldl min over List.range (2^m) equals Finset.univ.inf'
  have hfold_min : ∀ (L : List ℕ) (init : ℕ),
      (∀ y ∈ L, L.foldl (fun acc Amask => min acc (evalA Amask)) init ≤ evalA y) ∧
      L.foldl (fun acc Amask => min acc (evalA Amask)) init ≤ init ∧
      (L.foldl (fun acc Amask => min acc (evalA Amask)) init = init ∨
        ∃ y ∈ L, L.foldl (fun acc Amask => min acc (evalA Amask)) init = evalA y) := by
    intro L
    induction L with
    | nil => intro init; exact ⟨(fun _ h => nomatch h), le_rfl, Or.inl rfl⟩
    | cons hd tl ih =>
      intro init
      obtain ⟨h1, h2, h3⟩ := ih (min init (evalA hd))
      simp only [List.foldl_cons]
      refine ⟨fun y hy => ?_, le_trans h2 (min_le_left _ _), ?_⟩
      · rcases List.mem_cons.mp hy with rfl | htl
        · exact le_trans h2 (min_le_right _ _)
        · exact h1 y htl
      · rcases h3 with heq | ⟨y, hy, heq⟩
        · rcases le_total init (evalA hd) with hle | hle
          · left; rw [min_eq_left hle] at heq ⊢; exact heq
          · right; exact ⟨hd, List.mem_cons_self .., by rw [min_eq_right hle] at heq ⊢; exact heq⟩
        · right; exact ⟨y, List.mem_cons_of_mem _ hy, heq⟩
  obtain ⟨hle_all, _, hreach⟩ := hfold_min (List.range (2 ^ m)) (evalA 0)
  apply le_antisymm
  · refine Finset.le_inf' _ _ fun A _ => ?_
    rw [← heval_eq A]
    exact hle_all (finsetToBitmask A) (List.mem_range.mpr (finsetToBitmask_lt A))
  · rcases hreach with heq | ⟨Amask, hAmask, heq⟩
    · rw [heq, ← finsetToBitmask_empty m, heval_eq ∅]
      exact Finset.inf'_le _ (Finset.mem_univ ∅)
    · have hlt := List.mem_range.mp hAmask
      rw [heq, ← finsetToBitmask_bitmaskToFinset hlt, heval_eq (bitmaskToFinset m Amask)]
      exact Finset.inf'_le _ (Finset.mem_univ _)

private lemma freeExpansionSize_pos_of_nonzero' {m : ℕ} (g : IntPolymatroid m)
    (h : ∃ A : Finset (Fin m), g.val A ≠ 0) : 0 < freeExpansionSize g := by
  by_contra h0
  have hsz0 : freeExpansionSize g = 0 := by omega
  have hsing : ∀ u : Fin m, g.val {u} = 0 := fun u => by
    have hle : g.val {u} ≤ freeExpansionSize g := by
      unfold freeExpansionSize
      exact Finset.single_le_sum (f := fun v => g.val {v}) (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
    omega
  have hall : ∀ A : Finset (Fin m), g.val A = 0 := fun A => by
    induction A using Finset.induction_on with
    | empty => exact g.val_empty
    | insert a s ha ih =>
      have hsub := g.val_submod {a} s
      have h1 : {a} ∪ s = insert a s := Finset.singleton_union a s
      rw [h1, hsing a, ih] at hsub; omega
  obtain ⟨A, hA⟩ := h; exact hA (hall A)

/-- **Exact specification of `ratNonMemCode`:**
Given a `(KT-10.2)` oracle `code` and `MatusFreeExpansion`, `ratNonMemCode code m v`
semidecides `¬ InAlmostEntropicCone m (fun A => (decodeRatVec m v A : ℝ))`. -/
theorem ratNonMemCode_iff {code : ℕ → ℕ → Bool}
    (hcode_iff : ∀ (a : ℕ) (M : FiniteMatroid a),
      (∃ j : ℕ, code (encodeMatroid ⟨a, M⟩) j = true) ↔ ¬ M.IsAlmostEntropic)
    (hMatus : MatusFreeExpansion) {m : ℕ} (v : List QRep) :
    (∃ j : ℕ, ratNonMemCode code m v j = true) ↔
      ¬ InAlmostEntropicCone m (fun A => (decodeRatVec m v A : ℝ)) := by
  unfold ratNonMemCode
  by_cases hpoly : isRatPolymatroidList m v = true
  · by_cases hzero : isAllZeroList m v = true
    · simp only [hpoly, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hzero,
        exists_const, false_iff, not_not]
      have hall0 := (isAllZeroList_iff m v).mp hzero
      have hfun0 : (fun A => (decodeRatVec m v A : ℝ)) = fun _ => 0 := by
        funext A; simp [hall0 A]
      rw [hfun0]
      exact fun ε hε => ⟨fun _ => 0, zero_isEntropic m, fun A => by simpa using hε⟩
    · simp only [hpoly, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hzero]
      set g := intPolyOfClearDen v hpoly
      have hp := (isRatPolymatroidList_iff m v).mp hpoly
      have hnn : ∀ a < 2 ^ m, 0 ≤ ratOfQRep (v.getD a qrepZero) := fun a ha => by
        have h := hp.2.1 ∅ (bitmaskToFinset m a) (Finset.empty_subset _)
        rw [hp.1] at h; unfold decodeRatVec at h
        rwa [finsetToBitmask_bitmaskToFinset ha] at h
      have hDposQ : (0 : ℚ) < (commonDenList m v : ℚ) := Nat.cast_pos.mpr (commonDenList_pos m v)
      have hDposR : (0 : ℝ) < (commonDenList m v : ℝ) := Nat.cast_pos.mpr (commonDenList_pos m v)
      have hnz : 0 < freeExpansionSize g := by
        apply freeExpansionSize_pos_of_nonzero'
        have hnot0 : ¬ ∀ A : Finset (Fin m), decodeRatVec m v A = 0 := fun h =>
          hzero ((isAllZeroList_iff m v).mpr h)
        obtain ⟨A, hA⟩ := not_forall.mp hnot0
        refine ⟨A, fun hg0 => hA ?_⟩
        have hcast := clearDenList_getD_cast hnn (finsetToBitmask_lt A)
        change ((g.val A : ℕ) : ℚ) = (commonDenList m v : ℚ) * decodeRatVec m v A at hcast
        rw [hg0, Nat.cast_zero] at hcast
        exact (mul_eq_zero.mp hcast.symm).resolve_left hDposQ.ne'
      obtain ⟨M, hMrank, hMiff⟩ := hMatus m g hnz
      have hcode_eq : freeExpMatroidCode m (clearDenList m v) = encodeMatroid ⟨freeExpansionSize g, M⟩ := by
        unfold freeExpMatroidCode encodeMatroid matroidRankList
        apply congrArg Encodable.encode
        refine Prod.ext (freeExpSizeList_eq v hpoly) ?_
        rw [freeExpSizeList_eq v hpoly]
        refine List.map_congr_left fun Xmask _ => ?_
        rw [freeExpRankList_eq v hpoly Xmask, hMrank]
      rw [hcode_eq, hcode_iff (freeExpansionSize g) M]
      have hscale : InAlmostEntropicCone m g.toReal ↔
          InAlmostEntropicCone m (fun A => (decodeRatVec m v A : ℝ)) := by
        have hgeq : g.toReal = (commonDenList m v : ℝ) • (fun A => (decodeRatVec m v A : ℝ)) := by
          funext A
          have hcast := clearDenList_getD_cast hnn (finsetToBitmask_lt A)
          have hR := congrArg (fun q : ℚ => (q : ℝ)) hcast
          simpa [IntPolymatroid.toReal, g, intPolyOfClearDen, decodeRatVec, qrepZero] using hR
        rw [hgeq]
        constructor
        · intro h
          have hinv := almostEntropic_smul h (by positivity : (0 : ℝ) ≤ (commonDenList m v : ℝ)⁻¹)
          convert hinv using 1; funext A; simp [hDposR.ne']
        · intro h; exact almostEntropic_smul h hDposR.le
      exact (not_congr hMiff.symm).trans (not_congr hscale)
  · have hpoly_f : isRatPolymatroidList m v = false := Bool.eq_false_iff.mpr hpoly
    simp only [hpoly_f, Bool.not_false, ↓reduceIte, exists_const, true_iff]
    intro hK
    have hp := almostEntropic_isPolymatroid hK
    apply hpoly
    rw [isRatPolymatroidList_iff]
    refine ⟨?_, ?_, ?_⟩
    · have h1 := hp.1; dsimp only at h1; exact_mod_cast h1
    · intro A B hAB; have h2 := hp.2.1 A B hAB; dsimp only at h2; exact_mod_cast h2
    · intro A B; have h3 := hp.2.2 A B; dsimp only at h3; exact_mod_cast h3

/-! ## 3. Computable Exterior Box Generator (`extBoxesAt`) -/

/-- Lift a coordinate vector on `Fin (2^m - 1)` to `Finset (Fin m) → ℝ` via `nonemptySubsetsEquivExec`. -/
def liftCoordExec (m : ℕ) (x : Fin (2 ^ m - 1) → ℝ) : Finset (Fin m) → ℝ :=
  fun A => if h : A.Nonempty then x (nonemptySubsetsEquivExec m ⟨A, h⟩) else 0

/-- Restrict `v : Finset (Fin m) → ℝ` to `Fin (2^m - 1) → ℝ` via `nonemptySubsetsEquivExec`. -/
def projCoordExec (m : ℕ) (v : Finset (Fin m) → ℝ) : Fin (2 ^ m - 1) → ℝ :=
  fun j => v ((nonemptySubsetsEquivExec m).symm j).1

lemma liftCoordExec_empty (m : ℕ) (x : Fin (2 ^ m - 1) → ℝ) : liftCoordExec m x ∅ = 0 := by
  simp [liftCoordExec]

lemma liftCoordExec_projCoordExec {m : ℕ} {v : Finset (Fin m) → ℝ} (hv0 : v ∅ = 0) :
    liftCoordExec m (projCoordExec m v) = v := by
  funext A
  by_cases hA : A.Nonempty
  · simp [liftCoordExec, projCoordExec, hA]
  · have hAe : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    subst hAe; simp [liftCoordExec, hv0]

lemma projCoordExec_liftCoordExec (m : ℕ) (x : Fin (2 ^ m - 1) → ℝ) :
    projCoordExec m (liftCoordExec m x) = x := by
  funext j
  simp only [projCoordExec, liftCoordExec]
  have hne := ((nonemptySubsetsEquivExec m).symm j).2
  simp [hne]

/-- Rational representation of `u₀(A) = 2^m - 2^{m - |A|}` from bitmask `mask`. -/
def u0QRep (m mask : ℕ) : QRep :=
  qrepOfNat (2 ^ m - 2 ^ (m - popcountMask m mask))

lemma computable_u0QRep : Computable₂ u0QRep := by
  unfold u0QRep qrepOfNat
  exact Computable.pair
    (Primrec.nat_sub.to_comp.comp
      (computable_nat_pow2.comp Computable.fst)
      (computable_nat_pow2.comp (Primrec.nat_sub.to_comp.comp Computable.fst computable_popcountMask)))
    (Computable.pair (Computable.const 0) (Computable.const 1))

lemma ratOfQRep_u0QRep {m : ℕ} (A : Finset (Fin m)) :
    (ratOfQRep (u0QRep m (finsetToBitmask A)) : ℝ) = u₀ A := by
  unfold u0QRep u₀
  rw [ratOfQRep_ofNat, popcountMask_eq_card, bitmaskToFinset_finsetToBitmask]
  have hcard_le : A.card ≤ m := by
    calc A.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ _
      _ = m := Fintype.card_fin m
  have hsdiff : (Finset.univ \ A).card = m - A.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have hpow_le : 2 ^ (m - A.card) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (Nat.sub_le m A.card)
  rw [hsdiff, Nat.cast_sub hpow_le]; push_cast; rfl

/-- Candidate ray point `y(A) = (c(A) + s * u₀(A)) / (1 + s)` as a `2^m`-length `QRep` list. -/
def extCandidateY (m : ℕ) (cList : List QRep) (sQ : QRep) : List QRep :=
  (List.range (2 ^ m)).map fun mask =>
    if mask = 0 then qrepZero
    else qrepDivPos
      (qrepAdd (cList.getD (mask - 1) qrepZero) (qrepMul sQ (u0QRep m mask)))
      (qrepAdd (qrepOfNat 1) sQ)

set_option maxHeartbeats 800000 in
lemma computable_extCandidateY :
    Computable (fun p : ℕ × List QRep × QRep => extCandidateY p.1 p.2.1 p.2.2) := by
  unfold extCandidateY
  have hgetD : Computable₂ (fun (l : List QRep) (j : ℕ) => l.getD j qrepZero) :=
    (Primrec.list_getD qrepZero).to_comp
  refine comp_list_map (Primrec.list_range.to_comp.comp (computable_nat_pow2.comp Computable.fst)) ?_
  have h0 : Computable (fun q : (ℕ × List QRep × QRep) × ℕ => decide (q.2 = 0)) :=
    computable_nat_eq.comp Computable.snd (Computable.const 0)
  have hval : Computable (fun q : (ℕ × List QRep × QRep) × ℕ =>
      qrepDivPos
        (qrepAdd (q.1.2.1.getD (q.2 - 1) qrepZero) (qrepMul q.1.2.2 (u0QRep q.1.1 q.2)))
        (qrepAdd (qrepOfNat 1) q.1.2.2)) :=
    computable_qrepDivPos.comp
      (computable_qrepAdd.comp
        (hgetD.comp (Computable.fst.comp (Computable.snd.comp Computable.fst))
          (Primrec.nat_sub.to_comp.comp Computable.snd (Computable.const 1)))
        (computable_qrepMul.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))
          (computable_u0QRep.comp (Computable.fst.comp Computable.fst) Computable.snd)))
      (computable_qrepAdd.comp (Computable.const (qrepOfNat 1))
        (Computable.snd.comp (Computable.snd.comp Computable.fst)))
  exact (Computable.cond h0 (Computable.const qrepZero) hval).of_eq fun q => by
    by_cases h : q.2 = 0 <;> simp [h]

private def extBoxItem (code : ℕ → ℕ → Bool) (m : ℕ) (p : List QRep × QRep × ℕ) : List QBox :=
  if decide (p.1.length = 2 ^ m - 1) && qrepLt qrepZero p.2.1 &&
      ratNonMemCode code m (extCandidateY m p.1 p.2.1) p.2.2 then
    [(p.1, qrepDivPos p.2.1 (qrepOfNat (2 ^ m)))]
  else []

/-- Exterior `QBox`es certified by `ratNonMemCode code` at dovetailing stage `t`. -/
def extBoxesAt (code : ℕ → ℕ → Bool) (m t : ℕ) : List QBox :=
  (List.range (t + 1)).flatMap fun k =>
    Option.casesOn (motive := fun _ => List QBox) (Encodable.decode (α := List QRep × QRep × ℕ) k) []
      (extBoxItem code m)

private def extBoxAtK (code : ℕ → ℕ → Bool) (m k : ℕ) : List QBox :=
  Option.casesOn (motive := fun _ => List QBox) (Encodable.decode (α := List QRep × QRep × ℕ) k) []
    (extBoxItem code m)

private def extBoxCond1 (m : ℕ) (p : List QRep × QRep × ℕ) : Bool :=
  decide (p.1.length = 2 ^ m - 1) && qrepLt qrepZero p.2.1

private def extBoxCond2 (code : ℕ → ℕ → Bool) (m : ℕ) (p : List QRep × QRep × ℕ) : Bool :=
  ratNonMemCode code m (extCandidateY m p.1 p.2.1) p.2.2

private def extBoxOut (m : ℕ) (p : List QRep × QRep × ℕ) : List QBox :=
  [(p.1, qrepDivPos p.2.1 (qrepOfNat (2 ^ m)))]

private lemma computable_extBoxCond1 : Computable₂ extBoxCond1 := by
  unfold extBoxCond1
  exact comp_bool_and.comp
    (computable_nat_eq.comp (Computable.list_length.comp (Computable.fst.comp Computable.snd))
      (Primrec.nat_sub.to_comp.comp (computable_nat_pow2.comp Computable.fst) (Computable.const 1)))
    (computable_qrepLt.comp (Computable.const qrepZero) (Computable.fst.comp (Computable.snd.comp Computable.snd)))

private lemma computable_extBoxCond2_gen
    (rnm : ℕ × List QRep × ℕ → Bool) (hrnm : Computable rnm)
    (candY : ℕ × List QRep × QRep → List QRep) (hcandY : Computable candY) :
    Computable (fun r : ℕ × (List QRep × QRep × ℕ) => rnm (r.1, candY (r.1, r.2.1, r.2.2.1), r.2.2.2)) :=
  hrnm.comp
    (Computable.pair Computable.fst
      (Computable.pair
        (hcandY.comp
          (Computable.pair Computable.fst
            (Computable.pair (Computable.fst.comp Computable.snd)
              (Computable.fst.comp (Computable.snd.comp Computable.snd)))))
        (Computable.snd.comp (Computable.snd.comp Computable.snd))))

private lemma computable_extBoxCond2 {code : ℕ → ℕ → Bool} (hcode : Computable₂ code) :
    Computable₂ (extBoxCond2 code) :=
  computable_extBoxCond2_gen
    (fun p => ratNonMemCode code p.1 p.2.1 p.2.2) (computable_ratNonMemCode hcode)
    (fun p => extCandidateY p.1 p.2.1 p.2.2) computable_extCandidateY

private lemma computable_extBoxOut : Computable₂ extBoxOut := by
  unfold extBoxOut
  exact Computable.list_cons.comp
    (Computable.pair (Computable.fst.comp Computable.snd)
      (computable_qrepDivPos.comp (Computable.fst.comp (Computable.snd.comp Computable.snd))
        (Computable.pair (computable_nat_pow2.comp Computable.fst)
          (Computable.pair (Computable.const 0) (Computable.const 1)))))
    (Computable.const ([] : List QBox))

private lemma computable_extBoxItem_aux {code : ℕ → ℕ → Bool} (hcode : Computable₂ code) :
    Computable (fun mk : ℕ × ℕ => extBoxAtK code mk.1 mk.2) := by
  unfold extBoxAtK
  have hdec : Computable (fun mk : ℕ × ℕ => Encodable.decode (α := List QRep × QRep × ℕ) mk.2) :=
    Computable.decode.comp Computable.snd
  have hcond : Computable (fun r : (ℕ × ℕ) × (List QRep × QRep × ℕ) =>
      extBoxCond1 r.1.1 r.2 && extBoxCond2 code r.1.1 r.2) :=
    comp_bool_and.comp
      (computable_extBoxCond1.comp (Computable.fst.comp Computable.fst) Computable.snd)
      ((computable_extBoxCond2 hcode).comp (Computable.fst.comp Computable.fst) Computable.snd)
  have hsome : Computable (fun r : (ℕ × ℕ) × (List QRep × QRep × ℕ) => extBoxItem code r.1.1 r.2) :=
    (Computable.cond hcond
      (computable_extBoxOut.comp (Computable.fst.comp Computable.fst) Computable.snd)
      (Computable.const ([] : List QBox))).of_eq fun r => by
      unfold extBoxItem extBoxCond1 extBoxCond2 extBoxOut
      cases decide (r.2.1.length = 2 ^ r.1.1 - 1) && qrepLt qrepZero r.2.2.1 &&
          ratNonMemCode code r.1.1 (extCandidateY r.1.1 r.2.1 r.2.2.1) r.2.2.2 <;> rfl
  exact Computable.option_casesOn hdec (Computable.const ([] : List QBox)) hsome.to₂

lemma computable_extBoxesAt {code : ℕ → ℕ → Bool} (hcode : Computable₂ code) :
    Computable₂ (extBoxesAt code) := by
  have h : Computable (fun p : ℕ × ℕ => (List.range (p.2 + 1)).flatMap (extBoxAtK code p.1)) :=
    comp_list_flatMap (Primrec.list_range.to_comp.comp (Primrec.succ.to_comp.comp Computable.snd))
      ((computable_extBoxItem_aux hcode).comp
        (Computable.pair (Computable.fst.comp Computable.fst) Computable.snd)).to₂
  exact h.of_eq fun _ => rfl

lemma extBoxesAt_mono (code : ℕ → ℕ → Bool) (m : ℕ) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) :
    ∀ qb ∈ extBoxesAt code m t₁, qb ∈ extBoxesAt code m t₂ := by
  intro qb hqb
  unfold extBoxesAt at hqb ⊢
  rw [List.mem_flatMap] at hqb ⊢
  rcases hqb with ⟨k, hk, hmem⟩
  exact ⟨k, List.mem_range.mpr (by have := List.mem_range.mp hk; omega), hmem⟩

lemma extBoxesAt_sound {code : ℕ → ℕ → Bool}
    (hcode_iff : ∀ (a : ℕ) (M : FiniteMatroid a),
      (∃ j : ℕ, code (encodeMatroid ⟨a, M⟩) j = true) ↔ ¬ M.IsAlmostEntropic)
    (hMatus : MatusFreeExpansion) (m t : ℕ) :
    ∀ qb ∈ extBoxesAt code m t, ∀ x : Fin (2 ^ m - 1) → ℝ,
      memRatBoxReal x (decodeQBox (2 ^ m - 1) qb) →
      ¬ InAlmostEntropicCone m (liftCoordExec m x) := by
  intro qb hqb x hmem
  unfold extBoxesAt at hqb
  rw [List.mem_flatMap] at hqb
  rcases hqb with ⟨k, _, hmemk⟩
  cases hdec : Encodable.decode (α := List QRep × QRep × ℕ) k with
  | none => rw [hdec] at hmemk; cases hmemk
  | some p =>
    rw [hdec] at hmemk
    rcases p with ⟨cList, sQ, j⟩
    dsimp only [extBoxItem] at hmemk
    split_ifs at hmemk with hcond
    · rw [List.mem_singleton] at hmemk
      subst hmemk
      simp only [Bool.and_eq_true, decide_eq_true_eq, qrepLt_iff] at hcond
      have hsQ_pos : 0 < ratOfQRep sQ := by simpa [ratOfQRep, qrepZero, qrepDen] using hcond.1.2
      have hsR_pos : (0 : ℝ) < (ratOfQRep sQ : ℝ) := by exact_mod_cast hsQ_pos
      have hy_notK : ¬ InAlmostEntropicCone m (fun A => (decodeRatVec m (extCandidateY m cList sQ) A : ℝ)) :=
        (ratNonMemCode_iff hcode_iff hMatus _).mp ⟨j, hcond.2⟩
      -- Identify decodeRatVec m (extCandidateY m cList sQ) with (cVec + s * u₀) / (1 + s)
      let cVec : Finset (Fin m) → ℝ :=
        fun A => if A.Nonempty then (ratOfQRep (cList.getD (finsetToBitmask A - 1) qrepZero) : ℝ) else 0
      have hy_eq : (fun A => (decodeRatVec m (extCandidateY m cList sQ) A : ℝ)) =
          (fun A => (cVec A + (ratOfQRep sQ : ℝ) * u₀ A) / (1 + (ratOfQRep sQ : ℝ))) := by
        funext A
        have hlt := finsetToBitmask_lt A
        have hget : (extCandidateY m cList sQ).getD (finsetToBitmask A) qrepZero =
            if finsetToBitmask A = 0 then qrepZero
            else qrepDivPos
              (qrepAdd (cList.getD (finsetToBitmask A - 1) qrepZero) (qrepMul sQ (u0QRep m (finsetToBitmask A))))
              (qrepAdd (qrepOfNat 1) sQ) := by
          unfold extCandidateY
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hlt])]
          simp
        unfold decodeRatVec
        change (ratOfQRep ((extCandidateY m cList sQ).getD (finsetToBitmask A) qrepZero) : ℝ) = _
        rw [hget]
        by_cases hA : A.Nonempty
        · have hne0 : finsetToBitmask A ≠ 0 := fun h =>
            Finset.nonempty_iff_ne_empty.mp hA ((finsetToBitmask_eq_zero_iff A).mp h)
          rw [if_neg hne0]
          have h1s : 0 < ratOfQRep (qrepAdd (qrepOfNat 1) sQ) := by
            rw [ratOfQRep_add, ratOfQRep_ofNat]; linarith
          rw [ratOfQRep_divPos _ _ h1s, ratOfQRep_add, ratOfQRep_add, ratOfQRep_mul, ratOfQRep_ofNat]
          push_cast
          rw [ratOfQRep_u0QRep A]
          simp [cVec, hA]
        · have hAe : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
          subst hAe
          simp only [finsetToBitmask_empty, ↓reduceIte, cVec, Finset.not_nonempty_empty, u₀,
            Finset.sdiff_empty, Finset.card_univ, Fintype.card_fin, sub_self, mul_zero, add_zero, zero_div]
          simp [ratOfQRep, qrepZero, qrepDen]
      rw [hy_eq] at hy_notK
      apply lemma1_shadow_property cVec (by simp [cVec]) hsR_pos hy_notK
      intro A
      by_cases hA : A.Nonempty
      · simp only [liftCoordExec, cVec, hA, ↓reduceDIte]
        have hj := hmem (nonemptySubsetsEquivExec m ⟨A, hA⟩)
        dsimp only [decodeQBox, nonemptySubsetsEquivExec] at hj
        have hrad : (ratOfQRep (qrepDivPos sQ (qrepOfNat (2 ^ m))) : ℝ) = (ratOfQRep sQ : ℝ) * etaM m := by
          rw [ratOfQRep_divPos _ _ (by rw [ratOfQRep_ofNat]; positivity), ratOfQRep_ofNat]
          unfold etaM; push_cast; ring
        rwa [← hrad]
      · have hAe : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
        subst hAe; simp [liftCoordExec, cVec]
        exact mul_pos hsR_pos (etaM_pos m)
    · cases hmemk

lemma extBoxesAt_complete {code : ℕ → ℕ → Bool}
    (hcode_iff : ∀ (a : ℕ) (M : FiniteMatroid a),
      (∃ j : ℕ, code (encodeMatroid ⟨a, M⟩) j = true) ↔ ¬ M.IsAlmostEntropic)
    (hMatus : MatusFreeExpansion) (m : ℕ) (x : Fin (2 ^ m - 1) → ℝ)
    (hx_notK : ¬ InAlmostEntropicCone m (liftCoordExec m x)) :
    ∃ t : ℕ, ∃ qb ∈ extBoxesAt code m t, memRatBoxReal x (decodeQBox (2 ^ m - 1) qb) := by
  let N := 2 ^ m - 1
  -- Since K_m is closed, d₀ = dist(liftCoordExec m x, K_m) > 0
  have hd0 : ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ z : Finset (Fin m) → ℝ,
      InAlmostEntropicCone m z → d₀ ≤ supDist (liftCoordExec m x) z := by
    by_contra hno
    push_neg at hno
    apply hx_notK
    intro δ hδ
    obtain ⟨z, hzK, hdist⟩ := hno (δ / 2) (by positivity)
    obtain ⟨h', hh', hnear⟩ := hzK (δ / 2) (by positivity)
    refine ⟨h', hh', fun A => ?_⟩
    have h1 : |liftCoordExec m x A - z A| < δ / 2 := lt_of_le_of_lt (abs_sub_le_supDist _ _ A) hdist
    have h2 : |z A - h' A| < δ / 2 := hnear A
    have htri := abs_add_le (liftCoordExec m x A - z A) (z A - h' A)
    have hsub : (liftCoordExec m x A - z A) + (z A - h' A) = liftCoordExec m x A - h' A := by ring
    rw [hsub] at htri; linarith
  obtain ⟨d₀, hd0_pos, hd0_lb⟩ := hd0
  let M0 : ℝ := supDist (liftCoordExec m x) u₀ + 1
  have hM0_pos : 0 < M0 := by linarith [supDist_nonneg (liftCoordExec m x) u₀]
  obtain ⟨s, hs_pos, hs_lt⟩ := exists_rat_btwn (show (0 : ℝ) < d₀ / (2 * M0) by positivity)
  have hsQ : (0 : ℚ) < s := by exact_mod_cast hs_pos
  have hc_ex : ∀ j : Fin N, ∃ cj : ℚ, |x j - (cj : ℝ)| < min (d₀ / 2) ((s : ℝ) * etaM m) := by
    intro j
    have hrad : 0 < min (d₀ / 2) ((s : ℝ) * etaM m) := lt_min (by positivity) (mul_pos hs_pos (etaM_pos m))
    obtain ⟨cj, h1, h2⟩ := exists_rat_btwn (show x j - min (d₀ / 2) ((s : ℝ) * etaM m) <
        x j + min (d₀ / 2) ((s : ℝ) * etaM m) by linarith)
    exact ⟨cj, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  let c : Fin N → ℚ := fun j => (hc_ex j).choose
  have hc : ∀ j, |x j - (c j : ℝ)| < min (d₀ / 2) ((s : ℝ) * etaM m) := fun j => (hc_ex j).choose_spec
  let cList : List QRep := (List.finRange N).map (fun j => qrepOfRat (c j))
  let sQ : QRep := qrepOfRat s
  have hcList_len : cList.length = N := by simp [cList]
  have hcList_get : ∀ j : Fin N, ratOfQRep (cList.getD j.1 qrepZero) = c j := by
    intro j
    have hget : cList.getD j.1 qrepZero = qrepOfRat (c j) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [cList])]
      simp [cList]
    rw [hget, ratOfQRep_qrepOfRat]
  -- Show y = decodeRatVec m (extCandidateY m cList sQ) ∉ K_m
  have hy_notK : ¬ InAlmostEntropicCone m (fun A => (decodeRatVec m (extCandidateY m cList sQ) A : ℝ)) := by
    intro hyK
    have hlb := hd0_lb _ hyK
    have hub : supDist (liftCoordExec m x) (fun A => (decodeRatVec m (extCandidateY m cList sQ) A : ℝ)) < d₀ := by
      unfold supDist
      rw [Finset.sup'_lt_iff]
      intro A _
      have hlt := finsetToBitmask_lt A
      have hget : (extCandidateY m cList sQ).getD (finsetToBitmask A) qrepZero =
          if finsetToBitmask A = 0 then qrepZero
          else qrepDivPos
            (qrepAdd (cList.getD (finsetToBitmask A - 1) qrepZero) (qrepMul sQ (u0QRep m (finsetToBitmask A))))
            (qrepAdd (qrepOfNat 1) sQ) := by
        unfold extCandidateY
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hlt])]
        simp
      unfold decodeRatVec
      change |liftCoordExec m x A - (ratOfQRep ((extCandidateY m cList sQ).getD (finsetToBitmask A) qrepZero) : ℝ)| < d₀
      rw [hget]
      by_cases hA : A.Nonempty
      · have hne0 : finsetToBitmask A ≠ 0 := fun h =>
          Finset.nonempty_iff_ne_empty.mp hA ((finsetToBitmask_eq_zero_iff A).mp h)
        rw [if_neg hne0]
        have hsQ_val : ratOfQRep sQ = s := ratOfQRep_qrepOfRat s
        have h1s : 0 < ratOfQRep (qrepAdd (qrepOfNat 1) sQ) := by
          rw [ratOfQRep_add, ratOfQRep_ofNat, hsQ_val]; linarith
        rw [ratOfQRep_divPos _ _ h1s, ratOfQRep_add, ratOfQRep_add, ratOfQRep_mul, ratOfQRep_ofNat, hsQ_val]
        push_cast
        rw [ratOfQRep_u0QRep A]
        let jA : Fin N := nonemptySubsetsEquivExec m ⟨A, hA⟩
        have hcA : ratOfQRep (cList.getD (finsetToBitmask A - 1) qrepZero) = c jA := hcList_get jA
        rw [hcA]
        have h1sR : 0 < 1 + (s : ℝ) := by linarith
        have hdiff : liftCoordExec m x A - ((c jA : ℝ) + (s : ℝ) * u₀ A) / (1 + (s : ℝ)) =
            ((liftCoordExec m x A - (c jA : ℝ)) + (s : ℝ) * (liftCoordExec m x A - u₀ A)) / (1 + (s : ℝ)) := by
          field_simp; ring
        rw [hdiff, abs_div, abs_of_pos h1sR]
        have hterm1 : |liftCoordExec m x A - (c jA : ℝ)| < d₀ / 2 := by
          simp only [liftCoordExec, hA, ↓reduceDIte]
          exact lt_of_lt_of_le (hc jA) (min_le_left _ _)
        have hterm2 : |(s : ℝ) * (liftCoordExec m x A - u₀ A)| < d₀ / 2 := by
          rw [abs_mul, abs_of_pos hs_pos]
          have hle1 : |liftCoordExec m x A - u₀ A| ≤ supDist (liftCoordExec m x) u₀ := abs_sub_le_supDist _ _ A
          have hlt1 : (s : ℝ) * M0 < d₀ / 2 := by
            have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * M0)).mp hs_lt; linarith
          nlinarith
        have hnum : |(liftCoordExec m x A - (c jA : ℝ)) + (s : ℝ) * (liftCoordExec m x A - u₀ A)| < d₀ := by
          linarith [abs_add_le (liftCoordExec m x A - (c jA : ℝ)) ((s : ℝ) * (liftCoordExec m x A - u₀ A))]
        exact lt_of_le_of_lt (div_le_self (abs_nonneg _) (by linarith : (1 : ℝ) ≤ 1 + (s : ℝ))) hnum
      · have hAe : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
        subst hAe
        simp only [finsetToBitmask_empty, ↓reduceIte, liftCoordExec, Finset.not_nonempty_empty,
          ratOfQRep, qrepZero, qrepDen]
        simpa using hd0_pos
    linarith
  obtain ⟨j, hj⟩ := (ratNonMemCode_iff hcode_iff hMatus _).mpr hy_notK
  let k := Encodable.encode (cList, sQ, j)
  refine ⟨k, (cList, qrepDivPos sQ (qrepOfNat (2 ^ m))), ?_, ?_⟩
  · unfold extBoxesAt
    rw [List.mem_flatMap]
    refine ⟨k, List.mem_range.mpr (Nat.lt_succ_self k), ?_⟩
    simp only [k, Encodable.encodek]
    have hs_lt_bool : qrepLt qrepZero sQ = true := by
      rw [qrepLt_iff, ratOfQRep_qrepOfRat]
      simpa [ratOfQRep, qrepZero, qrepDen] using hsQ
    simp [extBoxItem, hcList_len, N, hs_lt_bool, hj]
  · intro i
    dsimp only [decodeQBox]
    rw [hcList_get i]
    have hrad : (ratOfQRep (qrepDivPos sQ (qrepOfNat (2 ^ m))) : ℝ) = (s : ℝ) * etaM m := by
      rw [ratOfQRep_divPos _ _ (by rw [ratOfQRep_ofNat]; positivity), ratOfQRep_ofNat,
        ratOfQRep_qrepOfRat]
      unfold etaM; push_cast; ring
    rw [hrad]
    exact lt_of_lt_of_le (hc i) (min_le_right _ _)

/-! ## 4. Computable Interior Box Generator (`intCentersAt`, `intBoxesAt`) -/

/-- Test whether base-`alpha` tuples `x₁, x₂ < alpha^m` agree on all coordinates in `mask`. -/
def sameProj (m alpha mask x₁ x₂ : ℕ) : Bool :=
  (List.range m).all fun i =>
    (!testBitNat mask i) || decide ((x₁ / alpha ^ i) % alpha = (x₂ / alpha ^ i) % alpha)

/-- Canonical first representatives of each `mask`-projection equivalence class in `0 .. alpha^m - 1`. -/
def margReps (m alpha mask : ℕ) : List ℕ :=
  (List.range (alpha ^ m)).filter fun x =>
    !((List.range x).any (sameProj m alpha mask x))

def listSumNat (L : List ℕ) : ℕ := L.foldl (· + ·) 0

def hApproxMargNum (m alpha mask : ℕ) (weights : List ℕ) (x : ℕ) : ℕ :=
  ((List.range (alpha ^ m)).filter (sameProj m alpha mask x)).foldl
    (fun a x' => a + weights.getD x' 0) 0

/-- Approximate marginal entropy `H_P(mask)` of rational PMF `weights / weights.sum` using `negPLogPApprox`. -/
def hApproxEntry (m alpha prec : ℕ) (weights : List ℕ) (mask : ℕ) : QRep :=
  let den := listSumNat weights
  (margReps m alpha mask).foldl (fun acc x =>
    qrepAdd acc (negPLogPApprox (hApproxMargNum m alpha mask weights x) den prec)) qrepZero

/-- Full `2^m`-length rational approximation of the entropy vector of `weights`. -/
def hApproxVec (m alpha prec : ℕ) (weights : List ℕ) : List QRep :=
  (List.range (2 ^ m)).map (hApproxEntry m alpha prec weights)

/-- Computable validity test for an interior rational-PMF witness `(alpha, prec, weights)`. -/
def intValid (m : ℕ) (bQ εQ : QRep) (alpha prec : ℕ) (weights : List ℕ) : Bool :=
  let den := listSumNat weights
  let errQ : QRep := (alpha ^ m, 0, prec)
  decide (1 ≤ alpha) && decide (1 ≤ prec) &&
  decide (weights.length = alpha ^ m) && decide (0 < den) &&
  qrepLt errQ (qrepDivPos εQ (qrepOfNat 8)) &&
  qrepLt (qrepAdd ((hApproxVec m alpha prec weights).getD (2 ^ m - 1) qrepZero) errQ) bQ

/-- Computable list of certified interior centers at dovetailing stage `t` (always includes `0`). -/
def intCentersAt (m : ℕ) (bQ εQ : QRep) (t : ℕ) : List (List QRep) :=
  List.replicate (2 ^ m) qrepZero ::
  (List.range (t + 1)).flatMap fun k =>
    Option.casesOn (motive := fun _ => List (List QRep)) (Encodable.decode (α := ℕ × ℕ × List ℕ) k) []
      fun p =>
        if intValid m bQ εQ p.1 p.2.1 p.2.2 then [hApproxVec m p.1 p.2.1 p.2.2] else []

/-- Computable list of certified interior `3ε/4`-boxes at dovetailing stage `t`. -/
def intBoxesAt (m : ℕ) (bQ εQ : QRep) (t : ℕ) : List QBox :=
  let rad := qrepDivPos (qrepMul (qrepOfNat 3) εQ) (qrepOfNat 4)
  (intCentersAt m bQ εQ t).map fun hVec => (hVec.tail, rad)

/-! ### Computability of Interior Primitives -/

set_option maxHeartbeats 800000 in
lemma computable_sameProj :
    Computable (fun p : (ℕ × ℕ × ℕ) × (ℕ × ℕ) => sameProj p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2) := by
  unfold sameProj
  refine comp_list_all (Primrec.list_range.to_comp.comp (Computable.fst.comp Computable.fst)) ?_
  have hbit : Computable (fun q : ((ℕ × ℕ × ℕ) × (ℕ × ℕ)) × ℕ => !testBitNat q.1.1.2.2 q.2) :=
    comp_bool_not.comp (computable_testBitNat.comp
      (Computable.snd.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))) Computable.snd)
  have hpow : Computable (fun q : ((ℕ × ℕ × ℕ) × (ℕ × ℕ)) × ℕ => q.1.1.2.1 ^ q.2) :=
    computable_nat_pow.comp (Computable.fst.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))) Computable.snd
  have hd1 : Computable (fun q : ((ℕ × ℕ × ℕ) × (ℕ × ℕ)) × ℕ => (q.1.2.1 / q.1.1.2.1 ^ q.2) % q.1.1.2.1) :=
    Primrec.nat_mod.to_comp.comp
      (Primrec.nat_div.to_comp.comp (Computable.fst.comp (Computable.snd.comp Computable.fst)) hpow)
      (Computable.fst.comp (Computable.snd.comp (Computable.fst.comp Computable.fst)))
  have hd2 : Computable (fun q : ((ℕ × ℕ × ℕ) × (ℕ × ℕ)) × ℕ => (q.1.2.2 / q.1.1.2.1 ^ q.2) % q.1.1.2.1) :=
    Primrec.nat_mod.to_comp.comp
      (Primrec.nat_div.to_comp.comp (Computable.snd.comp (Computable.snd.comp Computable.fst)) hpow)
      (Computable.fst.comp (Computable.snd.comp (Computable.fst.comp Computable.fst)))
  exact (comp_bool_or.comp hbit (computable_nat_eq.comp hd1 hd2)).to₂

set_option maxHeartbeats 800000 in
lemma computable_margReps :
    Computable (fun p : ℕ × ℕ × ℕ => margReps p.1 p.2.1 p.2.2) := by
  unfold margReps
  have hrange : Computable (fun p : ℕ × ℕ × ℕ => List.range (p.2.1 ^ p.1)) :=
    Primrec.list_range.to_comp.comp (computable_nat_pow.comp (Computable.fst.comp Computable.snd) Computable.fst)
  refine comp_list_filter hrange ?_
  have hany : Computable (fun q : (ℕ × ℕ × ℕ) × ℕ => (List.range q.2).any (sameProj q.1.1 q.1.2.1 q.1.2.2 q.2)) :=
    comp_list_any (Primrec.list_range.to_comp.comp Computable.snd)
      (computable_sameProj.comp
        (Computable.pair (Computable.fst.comp Computable.fst)
          (Computable.pair (Computable.snd.comp Computable.fst) Computable.snd))).to₂
  exact (comp_bool_not.comp hany).to₂

private lemma computable_listSumNat : Computable listSumNat := by
  unfold listSumNat
  exact comp_list_foldl Computable.id (Computable.const 0)
    (Primrec.nat_add.to_comp.comp (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd)).to₂

private def sumIndexed (idxs : List ℕ) (weights : List ℕ) : ℕ :=
  idxs.foldl (fun a x' => a + weights.getD x' 0) 0

private lemma computable_sumIndexed : Computable₂ sumIndexed := by
  unfold sumIndexed
  have hgetD0 : Computable₂ (fun (l : List ℕ) (i : ℕ) => l.getD i 0) := (Primrec.list_getD 0).to_comp
  exact comp_list_foldl Computable.fst (Computable.const 0)
    (Primrec.nat_add.to_comp.comp (Computable.fst.comp Computable.snd)
      (hgetD0.comp (Computable.snd.comp Computable.fst) (Computable.snd.comp Computable.snd))).to₂

private def hApproxFilt (p : (ℕ × ℕ × ℕ) × ℕ) : List ℕ :=
  (List.range (p.1.2.1 ^ p.1.1)).filter (sameProj p.1.1 p.1.2.1 p.1.2.2 p.2)

private lemma computable_hApproxFilt_gen (sp : (ℕ × ℕ × ℕ) × (ℕ × ℕ) → Bool) (hsp : Computable sp) :
    Computable (fun p : (ℕ × ℕ × ℕ) × ℕ => (List.range (p.1.2.1 ^ p.1.1)).filter (fun x' => sp (p.1, p.2, x'))) := by
  have hrange : Computable (fun p : (ℕ × ℕ × ℕ) × ℕ => List.range (p.1.2.1 ^ p.1.1)) :=
    Primrec.list_range.to_comp.comp
      (computable_nat_pow.comp (Computable.fst.comp (Computable.snd.comp Computable.fst)) (Computable.fst.comp Computable.fst))
  have hpred : Computable₂ (fun (p : (ℕ × ℕ × ℕ) × ℕ) (x' : ℕ) => sp (p.1, p.2, x')) :=
    (hsp.comp (Computable.pair (Computable.fst.comp Computable.fst)
      (Computable.pair (Computable.snd.comp Computable.fst) Computable.snd))).of_eq fun _ => rfl
  exact comp_list_filter hrange hpred

private lemma computable_hApproxFilt : Computable hApproxFilt :=
  computable_hApproxFilt_gen (fun p => sameProj p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2) computable_sameProj

private lemma computable_hApproxMargNum :
    Computable (fun p : (ℕ × ℕ × ℕ) × (List ℕ × ℕ) => hApproxMargNum p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2) :=
  (computable_sumIndexed.comp
    (computable_hApproxFilt.comp (Computable.pair Computable.fst (Computable.snd.comp Computable.snd)))
    (Computable.fst.comp Computable.snd)).of_eq fun p => rfl

private def sumQRepList (L : List QRep) : QRep :=
  L.foldl qrepAdd qrepZero

private lemma computable_sumQRepList : Computable sumQRepList := by
  unfold sumQRepList
  exact comp_list_foldl Computable.id (Computable.const qrepZero)
    (computable_qrepAdd.comp (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd)).to₂

private lemma computable_hApproxEntry_gen
    (mr : ℕ × ℕ × ℕ → List ℕ) (hmr : Computable mr)
    (mn : (ℕ × ℕ × ℕ) × (List ℕ × ℕ) → ℕ) (hmn : Computable mn)
    (sn : List ℕ → ℕ) (hsn : Computable sn)
    (nlp : ℕ × ℕ × ℕ → QRep) (hnlp : Computable nlp) :
    Computable (fun p : (ℕ × ℕ × ℕ × List ℕ) × ℕ =>
      sumQRepList ((mr (p.1.1, p.1.2.1, p.2)).map fun x =>
        nlp (mn ((p.1.1, p.1.2.1, p.2), (p.1.2.2.2, x)), sn p.1.2.2.2, p.1.2.2.1))) := by
  have hreps : Computable (fun p : (ℕ × ℕ × ℕ × List ℕ) × ℕ => mr (p.1.1, p.1.2.1, p.2)) :=
    hmr.comp (Computable.pair (Computable.fst.comp Computable.fst)
      (Computable.pair (Computable.fst.comp (Computable.snd.comp Computable.fst)) Computable.snd))
  have hmap : Computable₂ (fun (p : (ℕ × ℕ × ℕ × List ℕ) × ℕ) (x : ℕ) =>
      nlp (mn ((p.1.1, p.1.2.1, p.2), (p.1.2.2.2, x)), sn p.1.2.2.2, p.1.2.2.1)) :=
    (hnlp.comp
      (Computable.pair
        (hmn.comp
          (Computable.pair
            (Computable.pair (Computable.fst.comp (Computable.fst.comp Computable.fst))
              (Computable.pair (Computable.fst.comp (Computable.snd.comp (Computable.fst.comp Computable.fst)))
                (Computable.snd.comp Computable.fst)))
            (Computable.pair (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))))
              Computable.snd)))
        (Computable.pair
          (hsn.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp (Computable.fst.comp Computable.fst)))))
          (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))))))).of_eq fun _ => rfl
  exact computable_sumQRepList.comp (comp_list_map hreps hmap)

lemma computable_hApproxEntry :
    Computable (fun p : (ℕ × ℕ × ℕ × List ℕ) × ℕ => hApproxEntry p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2) := by
  have h := computable_hApproxEntry_gen
    (fun p => margReps p.1 p.2.1 p.2.2) computable_margReps
    (fun p => hApproxMargNum p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2) computable_hApproxMargNum
    listSumNat computable_listSumNat
    (fun p => negPLogPApprox p.1 p.2.1 p.2.2) computable_negPLogPApprox
  refine h.of_eq fun p => ?_
  unfold sumQRepList hApproxEntry
  dsimp only
  exact List.foldl_map

private def hApproxVecAux (ctx : ℕ) : List QRep :=
  let m := Option.casesOn (motive := fun _ => ℕ) (Encodable.decode (α := ℕ × ℕ × ℕ × List ℕ) ctx) 0 fun p => p.1
  (List.range (2 ^ m)).map fun mask =>
    Option.casesOn (motive := fun _ => QRep) (Encodable.decode (α := ℕ × ℕ × ℕ × List ℕ) ctx) qrepZero fun p =>
      hApproxEntry p.1 p.2.1 p.2.2.1 p.2.2.2 mask

private lemma computable_hApproxVecAux : Computable hApproxVecAux := by
  unfold hApproxVecAux
  have hm : Computable (fun ctx : ℕ => Option.casesOn (motive := fun _ => ℕ) (Encodable.decode (α := ℕ × ℕ × ℕ × List ℕ) ctx) 0 fun p => p.1) :=
    Computable.option_casesOn Computable.decode (Computable.const 0) (Computable.fst.comp Computable.snd).to₂
  have hentry : Computable (fun q : ℕ × ℕ =>
      Option.casesOn (motive := fun _ => QRep) (Encodable.decode (α := ℕ × ℕ × ℕ × List ℕ) q.1) qrepZero fun p =>
        hApproxEntry p.1 p.2.1 p.2.2.1 p.2.2.2 q.2) :=
    Computable.option_casesOn (Computable.decode.comp Computable.fst) (Computable.const qrepZero)
      (computable_hApproxEntry.comp (Computable.pair Computable.snd (Computable.snd.comp Computable.fst))).to₂
  exact comp_list_map (Primrec.list_range.to_comp.comp (computable_nat_pow2.comp hm)) hentry.to₂

lemma computable_hApproxVec :
    Computable (fun p : ℕ × ℕ × ℕ × List ℕ => hApproxVec p.1 p.2.1 p.2.2.1 p.2.2.2) :=
  (computable_hApproxVecAux.comp Computable.encode).of_eq fun p => by
    simp only [hApproxVecAux, hApproxVec, Encodable.encodek]

private lemma computable_intValid_part1 :
    Computable (fun p : (ℕ × QRep × QRep) × (ℕ × ℕ × List ℕ) =>
      decide (1 ≤ p.2.1) && decide (1 ≤ p.2.2.1) && decide (p.2.2.2.length = p.2.1 ^ p.1.1) &&
        decide (0 < listSumNat p.2.2.2)) := by
  have hm : Computable (fun p : (ℕ × QRep × QRep) × (ℕ × ℕ × List ℕ) => p.1.1) := Computable.fst.comp Computable.fst
  have halp : Computable (fun p : (ℕ × QRep × QRep) × (ℕ × ℕ × List ℕ) => p.2.1) := Computable.fst.comp Computable.snd
  have hprec : Computable (fun p : (ℕ × QRep × QRep) × (ℕ × ℕ × List ℕ) => p.2.2.1) := Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hw : Computable (fun p : (ℕ × QRep × QRep) × (ℕ × ℕ × List ℕ) => p.2.2.2) := Computable.snd.comp (Computable.snd.comp Computable.snd)
  exact comp_bool_and.comp
    (comp_bool_and.comp
      (comp_bool_and.comp (comp_nat_le'.comp (Computable.const 1) halp) (comp_nat_le'.comp (Computable.const 1) hprec))
      (computable_nat_eq.comp (Computable.list_length.comp hw) (computable_nat_pow.comp halp hm)))
    (comp_nat_lt'.comp (Computable.const 0) (computable_listSumNat.comp hw))

private lemma computable_intValid_errLt :
    Computable (fun p : (ℕ × QRep × QRep) × (ℕ × ℕ × List ℕ) =>
      qrepLt (p.2.1 ^ p.1.1, 0, p.2.2.1) (qrepDivPos p.1.2.2 (qrepOfNat 8))) := by
  have hm : Computable (fun p : (ℕ × QRep × QRep) × (ℕ × ℕ × List ℕ) => p.1.1) := Computable.fst.comp Computable.fst
  have hεQ : Computable (fun p : (ℕ × QRep × QRep) × (ℕ × ℕ × List ℕ) => p.1.2.2) := Computable.snd.comp (Computable.snd.comp Computable.fst)
  have halp : Computable (fun p : (ℕ × QRep × QRep) × (ℕ × ℕ × List ℕ) => p.2.1) := Computable.fst.comp Computable.snd
  have hprec : Computable (fun p : (ℕ × QRep × QRep) × (ℕ × ℕ × List ℕ) => p.2.2.1) := Computable.fst.comp (Computable.snd.comp Computable.snd)
  have herrQ : Computable (fun p : (ℕ × QRep × QRep) × (ℕ × ℕ × List ℕ) => (p.2.1 ^ p.1.1, 0, p.2.2.1)) :=
    Computable.pair (computable_nat_pow.comp halp hm) (Computable.pair (Computable.const 0) hprec)
  exact computable_qrepLt.comp herrQ (computable_qrepDivPos.comp hεQ (Computable.const (qrepOfNat 8)))

private lemma computable_intValid_topLt_gen
    (hv : ℕ × ℕ × ℕ × List ℕ → List QRep) (hhv : Computable hv) :
    Computable (fun p : (ℕ × QRep × QRep) × (ℕ × ℕ × List ℕ) =>
      qrepLt (qrepAdd ((hv (p.1.1, p.2.1, p.2.2.1, p.2.2.2)).getD (2 ^ p.1.1 - 1) qrepZero)
        (p.2.1 ^ p.1.1, 0, p.2.2.1)) p.1.2.1) := by
  have hgetD : Computable₂ (fun (l : List QRep) (j : ℕ) => l.getD j qrepZero) := (Primrec.list_getD qrepZero).to_comp
  have hm : Computable (fun p : (ℕ × QRep × QRep) × (ℕ × ℕ × List ℕ) => p.1.1) := Computable.fst.comp Computable.fst
  have hbQ : Computable (fun p : (ℕ × QRep × QRep) × (ℕ × ℕ × List ℕ) => p.1.2.1) := Computable.fst.comp (Computable.snd.comp Computable.fst)
  have halp : Computable (fun p : (ℕ × QRep × QRep) × (ℕ × ℕ × List ℕ) => p.2.1) := Computable.fst.comp Computable.snd
  have hprec : Computable (fun p : (ℕ × QRep × QRep) × (ℕ × ℕ × List ℕ) => p.2.2.1) := Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hw : Computable (fun p : (ℕ × QRep × QRep) × (ℕ × ℕ × List ℕ) => p.2.2.2) := Computable.snd.comp (Computable.snd.comp Computable.snd)
  have herrQ : Computable (fun p : (ℕ × QRep × QRep) × (ℕ × ℕ × List ℕ) => (p.2.1 ^ p.1.1, 0, p.2.2.1)) :=
    Computable.pair (computable_nat_pow.comp halp hm) (Computable.pair (Computable.const 0) hprec)
  have hvec : Computable (fun p : (ℕ × QRep × QRep) × (ℕ × ℕ × List ℕ) => hv (p.1.1, p.2.1, p.2.2.1, p.2.2.2)) :=
    hhv.comp (Computable.pair hm (Computable.pair halp (Computable.pair hprec hw)))
  exact computable_qrepLt.comp
    (computable_qrepAdd.comp
      (hgetD.comp hvec (Primrec.nat_sub.to_comp.comp (computable_nat_pow2.comp hm) (Computable.const 1)))
      herrQ)
    hbQ

private lemma computable_intValid_topLt :
    Computable (fun p : (ℕ × QRep × QRep) × (ℕ × ℕ × List ℕ) =>
      qrepLt (qrepAdd ((hApproxVec p.1.1 p.2.1 p.2.2.1 p.2.2.2).getD (2 ^ p.1.1 - 1) qrepZero)
        (p.2.1 ^ p.1.1, 0, p.2.2.1)) p.1.2.1) :=
  computable_intValid_topLt_gen (fun p => hApproxVec p.1 p.2.1 p.2.2.1 p.2.2.2) computable_hApproxVec

lemma computable_intValid :
    Computable (fun p : (ℕ × QRep × QRep) × (ℕ × ℕ × List ℕ) =>
      intValid p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2) :=
  (comp_bool_and.comp (comp_bool_and.comp computable_intValid_part1 computable_intValid_errLt)
    computable_intValid_topLt).of_eq fun p => by
    unfold intValid
    simp [Bool.and_assoc]

set_option maxHeartbeats 800000 in
lemma computable_intCentersAt :
    Computable (fun p : (ℕ × QRep × QRep) × ℕ => intCentersAt p.1.1 p.1.2.1 p.1.2.2 p.2) := by
  unfold intCentersAt
  have hrep : Computable (fun p : (ℕ × QRep × QRep) × ℕ => List.replicate (2 ^ p.1.1) qrepZero) := by
    have h := comp_list_map
      (Primrec.list_range.to_comp.comp (computable_nat_pow2.comp (Computable.fst.comp Computable.fst)))
      (Computable.const (α := ((ℕ × QRep × QRep) × ℕ) × ℕ) qrepZero).to₂
    refine h.of_eq fun p => ?_
    simp [List.map_const']
  have hflat : Computable (fun p : (ℕ × QRep × QRep) × ℕ =>
      (List.range (p.2 + 1)).flatMap fun k =>
        Option.casesOn (motive := fun _ => List (List QRep)) (Encodable.decode (α := ℕ × ℕ × List ℕ) k) []
          fun q => if intValid p.1.1 p.1.2.1 p.1.2.2 q.1 q.2.1 q.2.2 then [hApproxVec p.1.1 q.1 q.2.1 q.2.2] else []) := by
    refine comp_list_flatMap (Primrec.list_range.to_comp.comp (Primrec.succ.to_comp.comp Computable.snd)) ?_
    have hdec : Computable (fun r : ((ℕ × QRep × QRep) × ℕ) × ℕ => Encodable.decode (α := ℕ × ℕ × List ℕ) r.2) :=
      Computable.decode.comp Computable.snd
    have hsome : Computable (fun s : (((ℕ × QRep × QRep) × ℕ) × ℕ) × (ℕ × ℕ × List ℕ) =>
        if intValid s.1.1.1.1 s.1.1.1.2.1 s.1.1.1.2.2 s.2.1 s.2.2.1 s.2.2.2 then
          [hApproxVec s.1.1.1.1 s.2.1 s.2.2.1 s.2.2.2]
        else []) :=
      (Computable.cond
        (computable_intValid.comp (Computable.pair (Computable.fst.comp (Computable.fst.comp Computable.fst)) Computable.snd))
        (Computable.list_cons.comp
          (computable_hApproxVec.comp
            (Computable.pair (Computable.fst.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))) Computable.snd))
          (Computable.const ([] : List (List QRep))))
        (Computable.const ([] : List (List QRep)))).of_eq fun s => by
          cases intValid s.1.1.1.1 s.1.1.1.2.1 s.1.1.1.2.2 s.2.1 s.2.2.1 s.2.2.2 <;> rfl
    exact (Computable.option_casesOn hdec (Computable.const ([] : List (List QRep))) hsome.to₂).to₂
  exact Computable.list_cons.comp hrep hflat

lemma computable_intBoxesAt :
    Computable (fun p : (ℕ × QRep × QRep) × ℕ => intBoxesAt p.1.1 p.1.2.1 p.1.2.2 p.2) := by
  unfold intBoxesAt
  have hrad : Computable (fun p : (ℕ × QRep × QRep) × ℕ =>
      qrepDivPos (qrepMul (qrepOfNat 3) p.1.2.2) (qrepOfNat 4)) :=
    computable_qrepDivPos.comp
      (computable_qrepMul.comp (Computable.const (qrepOfNat 3))
        (Computable.snd.comp (Computable.snd.comp Computable.fst)))
      (Computable.const (qrepOfNat 4))
  exact comp_list_map computable_intCentersAt
    (Computable.pair (Primrec.list_tail.to_comp.comp Computable.snd) (hrad.comp Computable.fst)).to₂

end InfoTheory.PaperProofs.SecureNetworkCodingWiretap
