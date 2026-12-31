import InfoTheory.PaperProofs.HeraldedNetworkCodingSupport.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Exact Shannon+Markov limit for `Q_m` (Proposition 3, Appendix E)

For every `m ≥ 3`, we exhibit an explicit closed-form polymatroid `hQm m` on the `3m`
coordinates of `QNet m` (`K_{2,m}`), normalized so that `log D = 1` and `log q = R = 2m / (3m - 2)`,
satisfying:
* `IsPolymatroid (m + 2 * m) (hQm m)`;
* `hQm m {edgeIdx e} ≤ 1` for every edge `e`;
* `hQm m {msgIdx i} ≤ R` for every message `i`;
* `hQm m allMsgs = m * R`;
* the bipartition Markov equality for every `V₁ : Finset (Fin (m + 2))`.
-/

open scoped BigOperators
open Finset

namespace InfoTheory.PaperProofs.HeraldedNetworkCoding.QmLimit

open InfoTheory.PaperProofs.HeraldedNetworkCoding

section Construction

variable (m : ℕ)

/-- Rate `R = 2m / (3m - 2)`. -/
noncomputable def Rq : ℝ := (2 * (m : ℝ)) / (3 * (m : ℝ) - 2)

/-- Parameter `δ = 2(m - 2) / (3m - 2)`. -/
noncomputable def dq : ℝ := (2 * ((m : ℝ) - 2)) / (3 * (m : ℝ) - 2)

private lemma denom_pos (hm : 3 ≤ m) : (0 : ℝ) < 3 * (m : ℝ) - 2 := by
  have : (3 : ℝ) ≤ m := by exact_mod_cast hm
  linarith

private lemma two_R_add_d (hm : 3 ≤ m) : 2 * Rq m + dq m = 2 := by
  unfold Rq dq
  have hd : (3 * (m : ℝ) - 2) ≠ 0 := (denom_pos m hm).ne'
  rw [mul_div_assoc', ← add_div, div_eq_iff hd]; ring

private lemma m_mul_d (hm : 3 ≤ m) : (m : ℝ) * dq m = ((m : ℝ) - 2) * Rq m := by
  unfold Rq dq
  have hd : (3 * (m : ℝ) - 2) ≠ 0 := (denom_pos m hm).ne'
  rw [mul_div_assoc', mul_div_assoc', div_eq_div_iff hd hd]; ring

private lemma dq_pos (hm : 3 ≤ m) : 0 < dq m := by
  unfold dq
  have h1 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  exact div_pos (by linarith) (denom_pos m hm)

private lemma dq_lt_one (hm : 3 ≤ m) : dq m < 1 := by
  unfold dq
  have h1 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  rw [div_lt_one (denom_pos m hm)]
  linarith

private lemma Rq_pos (hm : 3 ≤ m) : 0 < Rq m := by
  unfold Rq
  have h1 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  exact div_pos (by linarith) (denom_pos m hm)

private lemma Rq_lt_one (hm : 3 ≤ m) : Rq m < 1 := by
  unfold Rq
  have h1 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  rw [div_lt_one (denom_pos m hm)]
  linarith

private lemma one_lt_two_Rq (hm : 3 ≤ m) : 1 < 2 * Rq m := by
  have := two_R_add_d m hm
  have := dq_lt_one m hm
  linarith

private lemma m_Rq_lt_m (hm : 3 ≤ m) : (m : ℝ) * Rq m < (m : ℝ) := by
  have h1 : (0 : ℝ) < m := by
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  nlinarith [Rq_lt_one m hm]

private lemma one_le_m_Rq (hm : 3 ≤ m) : 1 ≤ (m : ℝ) * Rq m := by
  have h1 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have h2 := one_lt_two_Rq m hm
  nlinarith [Rq_pos m hm]

/-- Number of hub messages `a_1, …, a_{m-2}` in `Y`. -/
def kCnt (Y : Finset (Fin ((QNet m).a + (QNet m).b))) : ℕ :=
  (univ.filter fun i : Fin m => i.val + 2 < m ∧ (QNet m).msgIdx i ∈ Y).card

/-- Number of middle messages `b_1, b_2` in `Y`. -/
def bCnt (Y : Finset (Fin ((QNet m).a + (QNet m).b))) : ℕ :=
  (univ.filter fun i : Fin m => ¬ (i.val + 2 < m) ∧ (QNet m).msgIdx i ∈ Y).card

/-- Number of wires in `Y`. -/
def eCnt (Y : Finset (Fin ((QNet m).a + (QNet m).b))) : ℕ :=
  (univ.filter fun e : Fin (2 * m) => (QNet m).edgeIdx e ∈ Y).card

/-- Number of middle nodes with at least one incident wire in `Y`. -/
def sCnt (Y : Finset (Fin ((QNet m).a + (QNet m).b))) : ℕ :=
  (univ.filter fun j : Fin m =>
    (QNet m).edgeIdx ⟨j.val, by dsimp [QNet]; have := j.isLt; omega⟩ ∈ Y ∨
    (QNet m).edgeIdx ⟨m + j.val, by dsimp [QNet]; have := j.isLt; omega⟩ ∈ Y).card

/-- Modular weight `w(Y) = R (k + β) + e`. -/
noncomputable def wQm (Y : Finset (Fin ((QNet m).a + (QNet m).b))) : ℝ :=
  Rq m * ((kCnt m Y : ℝ) + (bCnt m Y : ℝ)) + (eCnt m Y : ℝ)

/-- Base submodular function `f(T) = 2R [T ≠ ∅] + δ s(T) + R k(T)`. -/
noncomputable def fQm (T : Finset (Fin ((QNet m).a + (QNet m).b))) : ℝ :=
  if T = ∅ then 0 else 2 * Rq m + dq m * (sCnt m T : ℝ) + Rq m * (kCnt m T : ℝ)

/-- Truncated submodular function `ρ(T) = min(mR, f(T))`. -/
noncomputable def rhoQm (T : Finset (Fin ((QNet m).a + (QNet m).b))) : ℝ :=
  min ((m : ℝ) * Rq m) (fQm m T)

/-- The closed-form polymatroid for `Q_m` (Appendix E). -/
noncomputable def hQm (Y : Finset (Fin ((QNet m).a + (QNet m).b))) : ℝ :=
  if Y = ∅ then 0
  else min ((m : ℝ) * Rq m) (min (wQm m Y) (2 * Rq m + dq m * (sCnt m Y : ℝ) + Rq m * (kCnt m Y : ℝ)))

private lemma kCnt_empty : kCnt m ∅ = 0 := by simp [kCnt]
private lemma bCnt_empty : bCnt m ∅ = 0 := by simp [bCnt]
private lemma eCnt_empty : eCnt m ∅ = 0 := by simp [eCnt]
private lemma sCnt_empty : sCnt m ∅ = 0 := by simp [sCnt]

private lemma kCnt_mono {X Y : Finset (Fin ((QNet m).a + (QNet m).b))} (hXY : X ⊆ Y) :
    kCnt m X ≤ kCnt m Y :=
  card_le_card fun _ hi => by
    simp only [mem_filter, mem_univ, true_and] at hi ⊢; exact ⟨hi.1, hXY hi.2⟩

private lemma sCnt_mono {X Y : Finset (Fin ((QNet m).a + (QNet m).b))} (hXY : X ⊆ Y) :
    sCnt m X ≤ sCnt m Y :=
  card_le_card fun _ hi => by
    simp only [mem_filter, mem_univ, true_and] at hi ⊢; exact hi.imp (fun hx => hXY hx) (fun hx => hXY hx)

private lemma kCnt_modular (X Y : Finset (Fin ((QNet m).a + (QNet m).b))) :
    kCnt m (X ∪ Y) + kCnt m (X ∩ Y) = kCnt m X + kCnt m Y := by
  unfold kCnt
  conv_rhs => rw [← card_union_add_card_inter]
  congr 1
  · congr 1; ext i; simp only [mem_union, mem_filter, mem_univ, true_and]; tauto
  · congr 1; ext i; simp only [mem_inter, mem_filter, mem_univ, true_and]; tauto

private lemma bCnt_modular (X Y : Finset (Fin ((QNet m).a + (QNet m).b))) :
    bCnt m (X ∪ Y) + bCnt m (X ∩ Y) = bCnt m X + bCnt m Y := by
  unfold bCnt
  conv_rhs => rw [← card_union_add_card_inter]
  congr 1
  · congr 1; ext i; simp only [mem_union, mem_filter, mem_univ, true_and]; tauto
  · congr 1; ext i; simp only [mem_inter, mem_filter, mem_univ, true_and]; tauto

private lemma eCnt_modular (X Y : Finset (Fin ((QNet m).a + (QNet m).b))) :
    eCnt m (X ∪ Y) + eCnt m (X ∩ Y) = eCnt m X + eCnt m Y := by
  unfold eCnt
  conv_rhs => rw [← card_union_add_card_inter]
  congr 1
  · congr 1; ext e; simp only [mem_union, mem_filter, mem_univ, true_and]
  · congr 1; ext e; simp only [mem_inter, mem_filter, mem_univ, true_and]

private lemma sCnt_submod (X Y : Finset (Fin ((QNet m).a + (QNet m).b))) :
    sCnt m (X ∪ Y) + sCnt m (X ∩ Y) ≤ sCnt m X + sCnt m Y := by
  unfold sCnt
  conv_rhs => rw [← card_union_add_card_inter]
  apply add_le_add
  · refine card_le_card fun j hj => ?_
    simp only [mem_union, mem_filter, mem_univ, true_and] at hj ⊢
    tauto
  · refine card_le_card fun j hj => ?_
    simp only [mem_inter, mem_filter, mem_univ, true_and] at hj ⊢
    tauto

private lemma fQm_mono (hm : 3 ≤ m) {X Y : Finset (Fin ((QNet m).a + (QNet m).b))} (hXY : X ⊆ Y) :
    fQm m X ≤ fQm m Y := by
  unfold fQm
  split_ifs with hX hY hY
  · rfl
  · have hR := (Rq_pos m hm).le
    have hd := (dq_pos m hm).le
    positivity
  · subst hY; exfalso; exact hX (subset_empty.1 hXY)
  · have hs : (sCnt m X : ℝ) ≤ sCnt m Y := by exact_mod_cast sCnt_mono m hXY
    have hk : (kCnt m X : ℝ) ≤ kCnt m Y := by exact_mod_cast kCnt_mono m hXY
    have hR := (Rq_pos m hm).le
    have hd := (dq_pos m hm).le
    nlinarith

private lemma fQm_submod (hm : 3 ≤ m) (X Y : Finset (Fin ((QNet m).a + (QNet m).b))) :
    fQm m (X ∪ Y) + fQm m (X ∩ Y) ≤ fQm m X + fQm m Y := by
  have hs : (sCnt m (X ∪ Y) : ℝ) + sCnt m (X ∩ Y) ≤ sCnt m X + sCnt m Y := by
    exact_mod_cast sCnt_submod m X Y
  have hk : (kCnt m (X ∪ Y) : ℝ) + kCnt m (X ∩ Y) = kCnt m X + kCnt m Y := by
    exact_mod_cast kCnt_modular m X Y
  have hR := (Rq_pos m hm).le
  have hd := (dq_pos m hm).le
  by_cases hX : X = ∅
  · subst hX; simp [fQm]
  by_cases hY : Y = ∅
  · subst hY; simp [fQm]
  have hXY : X ∪ Y ≠ ∅ := by simp [hX]
  unfold fQm
  simp only [hXY, hX, hY, ↓reduceIte]
  split_ifs with hI
  · rw [hI, sCnt_empty] at hs
    rw [hI, kCnt_empty] at hk
    simp only [Nat.cast_zero, add_zero] at hs hk
    nlinarith
  · nlinarith

private lemma rhoQm_mono (hm : 3 ≤ m) {X Y : Finset (Fin ((QNet m).a + (QNet m).b))} (hXY : X ⊆ Y) :
    rhoQm m X ≤ rhoQm m Y :=
  min_le_min_left _ (fQm_mono m hm hXY)

private lemma rhoQm_submod (hm : 3 ≤ m) (X Y : Finset (Fin ((QNet m).a + (QNet m).b))) :
    rhoQm m (X ∪ Y) + rhoQm m (X ∩ Y) ≤ rhoQm m X + rhoQm m Y := by
  unfold rhoQm
  by_cases hX : (m : ℝ) * Rq m ≤ fQm m X
  · have h1 : min ((m : ℝ) * Rq m) (fQm m X) = (m : ℝ) * Rq m := min_eq_left hX
    have h2 : min ((m : ℝ) * Rq m) (fQm m (X ∪ Y)) ≤ (m : ℝ) * Rq m := min_le_left _ _
    have h3 : min ((m : ℝ) * Rq m) (fQm m (X ∩ Y)) ≤ min ((m : ℝ) * Rq m) (fQm m Y) :=
      min_le_min_left _ (fQm_mono m hm inter_subset_right)
    linarith
  · by_cases hY : (m : ℝ) * Rq m ≤ fQm m Y
    · have h1 : min ((m : ℝ) * Rq m) (fQm m Y) = (m : ℝ) * Rq m := min_eq_left hY
      have h2 : min ((m : ℝ) * Rq m) (fQm m (X ∪ Y)) ≤ (m : ℝ) * Rq m := min_le_left _ _
      have h3 : min ((m : ℝ) * Rq m) (fQm m (X ∩ Y)) ≤ min ((m : ℝ) * Rq m) (fQm m X) :=
        min_le_min_left _ (fQm_mono m hm inter_subset_left)
      linarith
    · push_neg at hX hY
      rw [min_eq_right hX.le, min_eq_right hY.le]
      have h1 : min ((m : ℝ) * Rq m) (fQm m (X ∪ Y)) ≤ fQm m (X ∪ Y) := min_le_right _ _
      have h2 : min ((m : ℝ) * Rq m) (fQm m (X ∩ Y)) ≤ fQm m (X ∩ Y) := min_le_right _ _
      linarith [fQm_submod m hm X Y]

/-- Element weight for the modular function `wQm`. -/
noncomputable def wElem (z : Fin ((QNet m).a + (QNet m).b)) : ℝ :=
  if z.val < m then Rq m else 1

private lemma wElem_nonneg (hm : 3 ≤ m) (z : Fin ((QNet m).a + (QNet m).b)) : 0 ≤ wElem m z := by
  unfold wElem; split_ifs
  · exact (Rq_pos m hm).le
  · norm_num

private lemma wQm_eq_sum (Y : Finset (Fin ((QNet m).a + (QNet m).b))) :
    wQm m Y = ∑ z ∈ Y, wElem m z := by
  have hpart : Y = (Y.filter fun z => z.val < m) ∪ (Y.filter fun z => ¬ (z.val < m)) := by
    ext z; simp only [mem_union, mem_filter]; tauto
  have hdisj : Disjoint (Y.filter fun z => z.val < m) (Y.filter fun z => ¬ (z.val < m)) :=
    disjoint_filter.2 fun _ _ h1 h2 => h2 h1
  conv_rhs => rw [hpart, sum_union hdisj]
  have h1 : ∑ z ∈ Y.filter (fun z => z.val < m), wElem m z =
      Rq m * ((kCnt m Y : ℝ) + (bCnt m Y : ℝ)) := by
    have hconst : ∑ z ∈ Y.filter (fun z => z.val < m), wElem m z =
        ((Y.filter (fun z => z.val < m)).card : ℝ) * Rq m := by
      have : ∑ z ∈ Y.filter (fun z => z.val < m), wElem m z =
          ∑ _z ∈ Y.filter (fun z => z.val < m), Rq m :=
        sum_congr rfl fun z hz => by simp [wElem, (mem_filter.1 hz).2]
      rw [this, sum_const, nsmul_eq_mul]
    rw [hconst, mul_comm]
    congr 1
    have hcard : (Y.filter (fun z => z.val < m)).card = kCnt m Y + bCnt m Y := by
      have hkb : kCnt m Y + bCnt m Y = (univ.filter fun i : Fin m => (QNet m).msgIdx i ∈ Y).card := by
        unfold kCnt bCnt
        rw [← card_union_of_disjoint]
        · congr 1; ext i; simp only [mem_union, mem_filter, mem_univ, true_and]; tauto
        · rw [disjoint_left]; intro i hi1 hi2
          simp only [mem_filter] at hi1 hi2; exact hi2.2.1 hi1.2.1
      rw [hkb]
      refine card_bij (fun z hz => (⟨z.val, (mem_filter.1 hz).2⟩ : Fin m)) ?_ ?_ ?_
      · intro z hz
        simp only [mem_filter, mem_univ, true_and] at hz ⊢
        have heq : (QNet m).msgIdx ⟨z.val, hz.2⟩ = z := Fin.ext rfl
        rw [heq]; exact hz.1
      · intro z₁ _ z₂ _ h
        exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro i hi
        simp only [mem_filter, mem_univ, true_and] at hi
        exact ⟨(QNet m).msgIdx i, mem_filter.2 ⟨hi, i.isLt⟩, Fin.ext rfl⟩
    exact_mod_cast hcard
  have h2 : ∑ z ∈ Y.filter (fun z => ¬ (z.val < m)), wElem m z = (eCnt m Y : ℝ) := by
    have hconst : ∑ z ∈ Y.filter (fun z => ¬ (z.val < m)), wElem m z =
        ((Y.filter (fun z => ¬ (z.val < m))).card : ℝ) := by
      have : ∑ z ∈ Y.filter (fun z => ¬ (z.val < m)), wElem m z =
          ∑ _z ∈ Y.filter (fun z => ¬ (z.val < m)), (1 : ℝ) :=
        sum_congr rfl fun z hz => by simp [wElem, (mem_filter.1 hz).2]
      rw [this, sum_const, nsmul_eq_mul, mul_one]
    rw [hconst]
    have hcard : (Y.filter (fun z => ¬ (z.val < m))).card = eCnt m Y := by
      unfold eCnt
      refine card_bij (fun z hz => (⟨z.val - m, by have := z.isLt; have := (mem_filter.1 hz).2; dsimp [QNet] at *; omega⟩ : Fin (2 * m))) ?_ ?_ ?_
      · intro z hz
        simp only [mem_filter, mem_univ, true_and] at hz ⊢
        have heq : (QNet m).edgeIdx ⟨z.val - m, by have := z.isLt; have := hz.2; dsimp [QNet] at *; omega⟩ = z := by
          apply Fin.ext; simp [Net.edgeIdx]; omega
        rw [heq]; exact hz.1
      · intro z₁ hz₁ z₂ hz₂ h
        have h1' := (mem_filter.1 hz₁).2
        have h2' := (mem_filter.1 hz₂).2
        have hv := congrArg Fin.val h
        simp at hv
        exact Fin.ext (by omega)
      · intro e he
        simp only [mem_filter, mem_univ, true_and] at he
        refine ⟨(QNet m).edgeIdx e, mem_filter.2 ⟨he, by simp [Net.edgeIdx]⟩, ?_⟩
        apply Fin.ext; simp [Net.edgeIdx]
    exact_mod_cast hcard
  rw [h1, h2]; rfl

private lemma sCnt_sub_le_eCnt_sdiff {T Y : Finset (Fin ((QNet m).a + (QNet m).b))} (hTY : T ⊆ Y) :
    sCnt m Y - sCnt m T ≤ eCnt m (Y \ T) := by
  let SY := univ.filter fun j : Fin m =>
    (QNet m).edgeIdx ⟨j.val, by dsimp [QNet]; have := j.isLt; omega⟩ ∈ Y ∨
    (QNet m).edgeIdx ⟨m + j.val, by dsimp [QNet]; have := j.isLt; omega⟩ ∈ Y
  let ST := univ.filter fun j : Fin m =>
    (QNet m).edgeIdx ⟨j.val, by dsimp [QNet]; have := j.isLt; omega⟩ ∈ T ∨
    (QNet m).edgeIdx ⟨m + j.val, by dsimp [QNet]; have := j.isLt; omega⟩ ∈ T
  have hsub : ST ⊆ SY := fun _ hi => by
    simp only [ST, SY, mem_filter, mem_univ, true_and] at hi ⊢
    exact hi.imp (fun hx => hTY hx) (fun hx => hTY hx)
  show SY.card - ST.card ≤ eCnt m (Y \ T)
  rw [← card_sdiff_of_subset hsub]
  unfold eCnt
  refine card_le_card_of_injOn
    (fun j => if (QNet m).edgeIdx ⟨j.val, by dsimp [QNet]; have := j.isLt; omega⟩ ∈ Y \ T
      then ⟨j.val, by have := j.isLt; omega⟩ else ⟨m + j.val, by have := j.isLt; omega⟩)
    ?_ ?_
  · intro j hj
    rw [mem_coe, mem_sdiff] at hj
    rw [mem_coe]
    simp only [SY, ST, mem_filter, mem_univ, true_and] at hj ⊢
    by_cases h1 : (QNet m).edgeIdx ⟨j.val, by dsimp [QNet]; have := j.isLt; omega⟩ ∈ Y \ T
    · rw [if_pos h1]; exact h1
    · rw [if_neg h1]
      rw [mem_sdiff] at h1 ⊢
      rcases hj.1 with hY1 | hY2
      · exfalso; exact h1 ⟨hY1, fun hT1 => hj.2 (Or.inl hT1)⟩
      · exact ⟨hY2, fun hT2 => hj.2 (Or.inr hT2)⟩
  · intro j₁ _ j₂ _ heq
    dsimp only at heq
    split_ifs at heq with h1 h2 h2
    · exact Fin.ext (by simpa using congrArg Fin.val heq)
    · have := congrArg Fin.val heq; simp at this; have := j₁.isLt; omega
    · have := congrArg Fin.val heq; simp at this; have := j₂.isLt; omega
    · have := congrArg Fin.val heq; simp at this; exact Fin.ext (by omega)

private lemma kCnt_add_sdiff {T Y : Finset (Fin ((QNet m).a + (QNet m).b))} (hTY : T ⊆ Y) :
    kCnt m T + kCnt m (Y \ T) = kCnt m Y := by
  have := kCnt_modular m T (Y \ T)
  rw [union_sdiff_of_subset hTY, inter_sdiff_self, kCnt_empty, add_zero] at this
  exact this.symm

/-- Convolution characterization: `hQm Y ≤ ρ(T) + w(Y \ T)` for all `T ⊆ Y`, with attainment. -/
private lemma hQm_le_conv (hm : 3 ≤ m) {T Y : Finset (Fin ((QNet m).a + (QNet m).b))} (hTY : T ⊆ Y) :
    hQm m Y ≤ rhoQm m T + wQm m (Y \ T) := by
  by_cases hY : Y = ∅
  · subst hY
    have hT : T = ∅ := subset_empty.1 hTY
    subst hT
    have h0 : rhoQm m ∅ = 0 := by
      unfold rhoQm fQm
      simp only [↓reduceIte, min_eq_right_iff]
      have := (Rq_pos m hm).le; positivity
    rw [hQm, if_pos rfl, h0, zero_add, sdiff_empty, wQm, kCnt_empty, bCnt_empty, eCnt_empty]
    simp
  rw [hQm, if_neg hY]
  by_cases hT : T = ∅
  · subst hT
    have h0 : rhoQm m ∅ = 0 := by
      unfold rhoQm fQm
      simp only [↓reduceIte, min_eq_right_iff]
      have := (Rq_pos m hm).le; positivity
    rw [h0, zero_add, sdiff_empty]
    exact (min_le_right _ _).trans (min_le_left _ _)
  · by_cases hcap : (m : ℝ) * Rq m ≤ fQm m T
    · have h1 : rhoQm m T = (m : ℝ) * Rq m := min_eq_left hcap
      have hw : 0 ≤ wQm m (Y \ T) := by
        rw [wQm_eq_sum]; exact sum_nonneg fun z _ => wElem_nonneg m hm z
      rw [h1]
      exact (min_le_left _ _).trans (by linarith)
    · push_neg at hcap
      have h1 : rhoQm m T = fQm m T := min_eq_right hcap.le
      rw [h1, fQm, if_neg hT]
      have hR := (Rq_pos m hm).le
      have hd1 := (dq_lt_one m hm).le
      have hs : (sCnt m Y : ℝ) - sCnt m T ≤ eCnt m (Y \ T) := by
        have hle := sCnt_sub_le_eCnt_sdiff m hTY
        have hmono := sCnt_mono m hTY
        have hcast : ((sCnt m Y - sCnt m T : ℕ) : ℝ) ≤ eCnt m (Y \ T) := by exact_mod_cast hle
        rw [Nat.cast_sub hmono] at hcast
        exact hcast
      have hk : (kCnt m T : ℝ) + kCnt m (Y \ T) = kCnt m Y := by
        exact_mod_cast kCnt_add_sdiff m hTY
      have hw : Rq m * (kCnt m (Y \ T) : ℝ) + (eCnt m (Y \ T) : ℝ) ≤ wQm m (Y \ T) := by
        unfold wQm; nlinarith
      have hstep : 2 * Rq m + dq m * (sCnt m Y : ℝ) + Rq m * (kCnt m Y : ℝ) ≤
          2 * Rq m + dq m * (sCnt m T : ℝ) + Rq m * (kCnt m T : ℝ) + wQm m (Y \ T) := by
        have hds : dq m * ((sCnt m Y : ℝ) - sCnt m T) ≤ (eCnt m (Y \ T) : ℝ) := by
          have hs0 : (0 : ℝ) ≤ (sCnt m Y : ℝ) - sCnt m T := by
            have : (sCnt m T : ℝ) ≤ sCnt m Y := by exact_mod_cast sCnt_mono m hTY
            linarith
          nlinarith
        nlinarith
      exact ((min_le_right _ _).trans (min_le_right _ _)).trans hstep

private lemma exists_conv_attainer (hm : 3 ≤ m) (Y : Finset (Fin ((QNet m).a + (QNet m).b))) :
    ∃ T ⊆ Y, hQm m Y = rhoQm m T + wQm m (Y \ T) := by
  by_cases hY : Y = ∅
  · subst hY
    refine ⟨∅, Subset.rfl, ?_⟩
    have h0 : rhoQm m ∅ = 0 := by
      unfold rhoQm fQm; simp only [↓reduceIte, min_eq_right_iff]
      have := (Rq_pos m hm).le; positivity
    rw [hQm, if_pos rfl, h0, zero_add, sdiff_empty, wQm, kCnt_empty, bCnt_empty, eCnt_empty]
    simp
  rw [hQm, if_neg hY]
  have h1 : min ((m : ℝ) * Rq m) (min (wQm m Y) (2 * Rq m + dq m * (sCnt m Y : ℝ) + Rq m * (kCnt m Y : ℝ))) =
      min (wQm m Y) (rhoQm m Y) := by
    unfold rhoQm fQm
    rw [if_neg hY]
    rw [min_comm (wQm m Y), ← min_assoc, min_comm ((m : ℝ) * Rq m)]
    rw [min_comm _ (wQm m Y)]
  rw [h1]
  rcases le_total (wQm m Y) (rhoQm m Y) with hle | hle
  · refine ⟨∅, empty_subset Y, ?_⟩
    have h0 : rhoQm m ∅ = 0 := by
      unfold rhoQm fQm; simp only [↓reduceIte, min_eq_right_iff]
      have := (Rq_pos m hm).le; positivity
    rw [min_eq_left hle, h0, zero_add, sdiff_empty]
  · refine ⟨Y, Subset.rfl, ?_⟩
    rw [min_eq_right hle, sdiff_self, show (⊥ : Finset _) = ∅ from rfl, wQm, kCnt_empty, bCnt_empty, eCnt_empty]
    simp only [Nat.cast_zero, add_zero, mul_zero]

/-- `hQm m` is a polymatroid for every `m ≥ 3`. -/
theorem hQm_isPolymatroid (hm : 3 ≤ m) : IsPolymatroid ((QNet m).a + (QNet m).b) (hQm m) := by
  refine ⟨by simp [hQm], ?_, ?_⟩
  · -- monotonicity
    intro X Y hXY
    obtain ⟨T, hTY, hEq⟩ := exists_conv_attainer m hm Y
    have h1 := hQm_le_conv m hm (inter_subset_left (s₁ := X) (s₂ := T))
    have h2 : rhoQm m (X ∩ T) ≤ rhoQm m T := rhoQm_mono m hm inter_subset_right
    have h3 : wQm m (X \ (X ∩ T)) ≤ wQm m (Y \ T) := by
      rw [wQm_eq_sum, wQm_eq_sum]
      refine sum_le_sum_of_subset_of_nonneg ?_ fun z _ _ => wElem_nonneg m hm z
      intro z hz
      simp only [mem_sdiff, mem_inter] at hz ⊢
      exact ⟨hXY hz.1, fun hT => hz.2 ⟨hz.1, hT⟩⟩
    linarith
  · -- submodularity
    intro X Y
    obtain ⟨TX, hTX, hEqX⟩ := exists_conv_attainer m hm X
    obtain ⟨TY, hTY, hEqY⟩ := exists_conv_attainer m hm Y
    have hU := hQm_le_conv m hm (union_subset_union hTX hTY)
    have hI := hQm_le_conv m hm (inter_subset_inter hTX hTY)
    have hrho := rhoQm_submod m hm TX TY
    have hw : wQm m ((X ∪ Y) \ (TX ∪ TY)) + wQm m ((X ∩ Y) \ (TX ∩ TY)) ≤
        wQm m (X \ TX) + wQm m (Y \ TY) := by
      simp_rw [wQm_eq_sum]
      have rewrite_sum : ∀ S : Finset (Fin ((QNet m).a + (QNet m).b)),
          ∑ z ∈ S, wElem m z = ∑ z : Fin ((QNet m).a + (QNet m).b), if z ∈ S then wElem m z else 0 := by
        intro S; rw [sum_ite_mem, univ_inter]
      simp_rw [rewrite_sum, ← sum_add_distrib]
      refine sum_le_sum fun z _ => ?_
      have hz0 := wElem_nonneg m hm z
      by_cases hx : z ∈ X <;> by_cases hy : z ∈ Y <;>
        by_cases htx : z ∈ TX <;> by_cases hty : z ∈ TY <;>
        simp only [mem_sdiff, mem_union, mem_inter, hx, hy, htx, hty,
          and_true, and_false, or_true, or_false, not_true_eq_false, not_false_eq_true,
          ↓reduceIte, add_zero, zero_add] <;>
        try linarith
      all_goals first | exact absurd (hTX htx) hx | exact absurd (hTY hty) hy
    linarith

/-- Wire cap: `hQm {edgeIdx e} ≤ 1`. -/
theorem hQm_edgeCap (hm : 3 ≤ m) (e : Fin (QNet m).b) : hQm m {(QNet m).edgeIdx e} ≤ 1 := by
  rw [hQm, if_neg (singleton_ne_empty _)]
  refine (min_le_right _ _).trans ((min_le_left _ _).trans ?_)
  rw [wQm_eq_sum, sum_singleton, wElem]
  have : ¬ (((QNet m).edgeIdx e).val < m) := by simp [Net.edgeIdx]
  rw [if_neg this]

/-- Message cap: `hQm {msgIdx i} ≤ R`. -/
theorem hQm_msgCap (hm : 3 ≤ m) (i : Fin (QNet m).a) : hQm m {(QNet m).msgIdx i} ≤ Rq m := by
  rw [hQm, if_neg (singleton_ne_empty _)]
  refine (min_le_right _ _).trans ((min_le_left _ _).trans ?_)
  rw [wQm_eq_sum, sum_singleton, wElem]
  have : ((QNet m).msgIdx i).val < m := i.isLt
  rw [if_pos this]

/-- Joint message entropy: `hQm allMsgs = m * R`. -/
theorem hQm_allMsgs (hm : 3 ≤ m) : hQm m (QNet m).allMsgs = (m : ℝ) * Rq m := by
  have hne : (QNet m).allMsgs ≠ ∅ :=
    Finset.nonempty_iff_ne_empty.mp ⟨(QNet m).msgIdx ⟨0, by dsimp [QNet]; omega⟩, mem_image_of_mem _ (mem_univ _)⟩
  rw [hQm, if_neg hne]
  have hk : kCnt m (QNet m).allMsgs = m - 2 := by
    unfold kCnt
    have : (univ.filter fun i : Fin m => i.val + 2 < m ∧ (QNet m).msgIdx i ∈ (QNet m).allMsgs) =
        univ.filter fun i : Fin m => i.val + 2 < m := by
      ext i; simp [Net.allMsgs]
    rw [this, ← Fintype.card_fin (m - 2), ← card_univ]
    refine card_bij (fun (i : Fin m) hi => (⟨i.val, by have := (mem_filter.1 hi).2; omega⟩ : Fin (m - 2))) ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro j _
      exact ⟨⟨j.val, by have := j.isLt; omega⟩, mem_filter.2 ⟨mem_univ _, by simp; have := j.isLt; omega⟩, Fin.ext rfl⟩
  have hb : bCnt m (QNet m).allMsgs = 2 := by
    unfold bCnt
    have : (univ.filter fun i : Fin m => ¬ (i.val + 2 < m) ∧ (QNet m).msgIdx i ∈ (QNet m).allMsgs) =
        {⟨m - 2, by omega⟩, ⟨m - 1, by omega⟩} := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Fin.ext_iff, Net.allMsgs,
        mem_image]
      have hi : ∃ a : Fin m, ((QNet m).msgIdx a).val = ((QNet m).msgIdx i).val := ⟨i, rfl⟩
      have := i.isLt
      constructor
      · rintro ⟨h1, _⟩; omega
      · rintro (h | h) <;> exact ⟨by omega, hi⟩
    rw [this, card_pair]
    intro h; have := congrArg Fin.val h; simp at this; omega
  have he : eCnt m (QNet m).allMsgs = 0 := by
    unfold eCnt
    rw [card_eq_zero, filter_eq_empty_iff]
    intro e _ hmem
    simp only [Net.allMsgs, mem_image, mem_univ, true_and] at hmem
    obtain ⟨i, hi⟩ := hmem
    have := congrArg Fin.val hi
    simp only [Net.msgIdx, Net.edgeIdx, Fin.val_castAdd, Fin.val_natAdd] at this
    have := i.isLt; omega
  have hs : sCnt m (QNet m).allMsgs = 0 := by
    unfold sCnt
    rw [card_eq_zero, filter_eq_empty_iff]
    intro j _ hmem
    rcases hmem with h1 | h1 <;>
    · simp only [Net.allMsgs, mem_image, mem_univ, true_and] at h1
      obtain ⟨i, hi⟩ := h1
      have := congrArg Fin.val hi
      simp only [Net.msgIdx, Net.edgeIdx, Fin.val_castAdd, Fin.val_natAdd] at this
      have := i.isLt; omega
  have hw : wQm m (QNet m).allMsgs = (m : ℝ) * Rq m := by
    unfold wQm; rw [hk, hb, he]
    have : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [this]; push_cast; ring
  have hf : 2 * Rq m + dq m * (sCnt m (QNet m).allMsgs : ℝ) + Rq m * (kCnt m (QNet m).allMsgs : ℝ) =
      (m : ℝ) * Rq m := by
    rw [hs, hk]
    have : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [this]; push_cast; ring
  rw [hw, hf, min_self, min_self]

private lemma hQm_univ (hm : 3 ≤ m) : hQm m univ = (m : ℝ) * Rq m := by
  have h1 : hQm m (QNet m).allMsgs ≤ hQm m univ := (hQm_isPolymatroid m hm).2.1 _ _ (subset_univ _)
  have h2 : hQm m univ ≤ (m : ℝ) * Rq m := by
    have hne : (univ : Finset (Fin ((QNet m).a + (QNet m).b))) ≠ ∅ :=
      Finset.nonempty_iff_ne_empty.mp ⟨(QNet m).msgIdx ⟨0, by dsimp [QNet]; omega⟩, mem_univ _⟩
    rw [hQm, if_neg hne]; exact min_le_left _ _
  linarith [hQm_allMsgs m hm]

private lemma hQm_eq_mR_of_ge (hm : 3 ≤ m) {Y : Finset (Fin ((QNet m).a + (QNet m).b))}
    (hY : Y ≠ ∅) (hw : (m : ℝ) * Rq m ≤ wQm m Y)
    (hf : (m : ℝ) * Rq m ≤ 2 * Rq m + dq m * (sCnt m Y : ℝ) + Rq m * (kCnt m Y : ℝ)) :
    hQm m Y = (m : ℝ) * Rq m := by
  rw [hQm, if_neg hY, min_eq_left (le_min hw hf)]

/-- Markov equality for every vertex bipartition `V₁` of `QNet m`. -/
theorem hQm_markov (hm : 3 ≤ m) (V₁ : Finset (Fin (QNet m).nv)) :
    hQm m ((QNet m).sideSet V₁ ∪ (QNet m).cutSet V₁) +
      hQm m ((QNet m).sideSet V₁ᶜ ∪ (QNet m).cutSet V₁) =
      hQm m univ + hQm m ((QNet m).cutSet V₁) := by
  -- Helper: cut edges when hubs are separated vs together
  by_cases hhub : ((0 : Fin (m + 2)) ∈ V₁ ↔ (1 : Fin (m + 2)) ∈ V₁)
  · -- Both hubs on the same side. WLOG both in V₁ (symmetry V₁ ↔ V₁ᶜ).
    suffices hsame : ∀ W : Finset (Fin (m + 2)), (0 : Fin (m + 2)) ∈ W → (1 : Fin (m + 2)) ∈ W →
        hQm m ((QNet m).sideSet W ∪ (QNet m).cutSet W) +
          hQm m ((QNet m).sideSet Wᶜ ∪ (QNet m).cutSet W) =
          hQm m univ + hQm m ((QNet m).cutSet W) by
      by_cases h0 : (0 : Fin (m + 2)) ∈ V₁
      · exact hsame V₁ h0 (hhub.1 h0)
      · have h1 : (1 : Fin (m + 2)) ∉ V₁ := fun h => h0 (hhub.2 h)
        have hcut : (QNet m).cutSet V₁ᶜ = (QNet m).cutSet V₁ := by
          unfold Net.cutSet; congr 1; ext e; simp only [mem_filter, mem_univ, true_and, mem_compl]; tauto
        have := hsame V₁ᶜ (mem_compl.2 h0) (mem_compl.2 h1)
        rw [compl_compl, hcut] at this
        linarith
    intro W h0 h1
    let M2 : Finset (Fin m) := univ.filter fun j : Fin m => j.succ.succ ∉ W
    let c := M2.card
    by_cases hc0 : c = 0
    · -- No middle nodes in Wᶜ, so W = univ and cutSet W = ∅
      have hW : W = univ := by
        ext v
        simp only [mem_univ, iff_true]
        by_cases hv0 : v.val = 0
        · exact (show v = 0 from Fin.ext hv0) ▸ h0
        by_cases hv1 : v.val = 1
        · exact (show v = 1 from Fin.ext hv1) ▸ h1
        have hv2 : 2 ≤ v.val := by omega
        let j : Fin m := ⟨v.val - 2, by have := v.isLt; omega⟩
        have hvj : v = j.succ.succ := Fin.ext (by simp [j]; omega)
        rw [hvj]
        by_contra hnot
        have : j ∈ M2 := mem_filter.2 ⟨mem_univ _, hnot⟩
        exact absurd (card_pos.2 ⟨j, this⟩) (by omega)
      subst hW
      have hcut : (QNet m).cutSet univ = ∅ := by
        unfold Net.cutSet; simp
      have hside2 : (QNet m).sideSet (univ : Finset (Fin (m + 2)))ᶜ = ∅ := by
        unfold Net.sideSet; simp
      have hside1 : (QNet m).sideSet univ = univ := by
        ext z
        simp only [mem_univ, iff_true, Net.sideSet, mem_union, mem_image, mem_filter, true_and]
        dsimp [QNet] at *
        by_cases hz : z.val < m
        · left
          refine ⟨⟨z.val, hz⟩, ?_, Fin.ext rfl⟩
          by_cases hlt : z.val + 2 < m
          · exact ⟨0, by simp [hlt]⟩
          · exact ⟨⟨2, by omega⟩, by simp [hlt]⟩
        · right
          have hzlt : z.val < m + 2 * m := z.isLt
          refine ⟨⟨z.val - m, by omega⟩, ?_⟩
          apply Fin.ext; simp only [Net.edgeIdx, Fin.val_natAdd]; omega
      rw [hcut, hside2, hside1, union_empty, union_empty]
    · -- c ≥ 1 middle nodes in Wᶜ
      have hc1 : 1 ≤ c := Nat.pos_of_ne_zero hc0
      -- Characterize cutSet W: exactly edges {0, j+2} and {1, j+2} for j ∈ M2
      have hcut_mem : ∀ e : Fin (2 * m), (QNet m).edgeIdx e ∈ (QNet m).cutSet W ↔
          (⟨e.val % m, Nat.mod_lt _ (by omega)⟩ : Fin m) ∈ M2 := by
        intro e
        simp only [Net.cutSet, mem_image, mem_filter, mem_univ, true_and]
        have hdst_eq : (QNet m).dst e = (⟨e.val % m, Nat.mod_lt _ (by omega)⟩ : Fin m).succ.succ := by
          apply Fin.ext; simp [QNet, k2mDst]
        constructor
        · rintro ⟨e', he', heq⟩
          have hval : e' = e := Fin.ext (by
            have := congrArg Fin.val heq; simp [Net.edgeIdx] at this; omega)
          rw [hval] at he'
          have hsrc : (QNet m).src e ∈ W := by
            dsimp [QNet, k2mSrc]; split_ifs <;> assumption
          have hdst : (QNet m).dst e ∉ W := by tauto
          refine mem_filter.2 ⟨mem_univ _, ?_⟩
          rwa [← hdst_eq]
        · intro hj
          refine ⟨e, ?_, rfl⟩
          have hsrc : (QNet m).src e ∈ W := by
            dsimp [QNet, k2mSrc]; split_ifs <;> assumption
          have hdst : (QNet m).dst e ∉ W := by
            rw [hdst_eq]; exact (mem_filter.1 hj).2
          tauto
      have hcut_ne : (QNet m).cutSet W ≠ ∅ := by
        obtain ⟨j, hj⟩ := card_pos.1 hc1
        refine Finset.nonempty_iff_ne_empty.mp ⟨(QNet m).edgeIdx (⟨j.val, by have := j.isLt; omega⟩ : Fin (2 * m)), (hcut_mem _).2 ?_⟩
        convert hj; simp [Nat.mod_eq_of_lt j.isLt]
      have hk_cut : kCnt m ((QNet m).cutSet W) = 0 := by
        unfold kCnt; rw [card_eq_zero, filter_eq_empty_iff]
        intro i _ ⟨_, hmem⟩
        simp only [Net.cutSet, mem_image, mem_filter, mem_univ, true_and] at hmem
        obtain ⟨e, _, heq⟩ := hmem
        have := congrArg Fin.val heq; simp [Net.msgIdx, Net.edgeIdx] at this; omega
      have hb_cut : bCnt m ((QNet m).cutSet W) = 0 := by
        unfold bCnt; rw [card_eq_zero, filter_eq_empty_iff]
        intro i _ ⟨_, hmem⟩
        simp only [Net.cutSet, mem_image, mem_filter, mem_univ, true_and] at hmem
        obtain ⟨e, _, heq⟩ := hmem
        have := congrArg Fin.val heq; simp [Net.msgIdx, Net.edgeIdx] at this; omega
      have he_cut : eCnt m ((QNet m).cutSet W) = 2 * c := by
        unfold eCnt
        have hpart : (univ.filter fun e : Fin (2 * m) => (QNet m).edgeIdx e ∈ (QNet m).cutSet W) =
            (M2.image fun j : Fin m => (⟨j.val, by have := j.isLt; omega⟩ : Fin (2 * m))) ∪
            (M2.image fun j : Fin m => (⟨m + j.val, by have := j.isLt; omega⟩ : Fin (2 * m))) := by
          ext e
          simp only [mem_filter, mem_univ, true_and, hcut_mem, mem_union, mem_image]
          constructor
          · intro he
            by_cases hlt : e.val < m
            · left; refine ⟨⟨e.val, hlt⟩, ?_, Fin.ext rfl⟩
              convert he; simp [Nat.mod_eq_of_lt hlt]
            · right; refine ⟨⟨e.val - m, by have := e.isLt; omega⟩, ?_, Fin.ext (by simp; omega)⟩
              convert he
              have : e.val % m = e.val - m := by
                have := e.isLt; have := Nat.mod_eq_sub_mod (by omega : m ≤ e.val)
                rw [this, Nat.mod_eq_of_lt (by omega)]
              exact this.symm
          · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
            · convert hj; simp [Nat.mod_eq_of_lt j.isLt]
            · convert hj; simp [Nat.add_mod_left, Nat.mod_eq_of_lt j.isLt]
        rw [hpart, card_union_of_disjoint]
        · have hinj1 : Function.Injective (fun j : Fin m => (⟨j.val, by have := j.isLt; omega⟩ : Fin (2 * m))) :=
            fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)
          have hinj2 : Function.Injective (fun j : Fin m => (⟨m + j.val, by have := j.isLt; omega⟩ : Fin (2 * m))) :=
            fun _ _ h => Fin.ext (by have := congrArg Fin.val h; simp at this; omega)
          rw [card_image_of_injective M2 hinj1, card_image_of_injective M2 hinj2]
          omega
        · rw [disjoint_left]; intro e he1 he2
          simp only [mem_image] at he1 he2
          obtain ⟨j₁, _, rfl⟩ := he1; obtain ⟨j₂, _, h⟩ := he2
          have := congrArg Fin.val h; simp at this; have := j₁.isLt; omega
      have hs_cut : sCnt m ((QNet m).cutSet W) = c := by
        unfold sCnt
        congr 1; ext j
        simp only [mem_filter, mem_univ, true_and, hcut_mem, M2]
        have h1 : j.val % m = j.val := Nat.mod_eq_of_lt j.isLt
        have h2 : (m + j.val) % m = j.val := by rw [Nat.add_mod_left, h1]
        simp [h1, h2]
      -- Compute hQm (cutSet W) = min(mR, 2R + δc)
      have hcut_val : hQm m ((QNet m).cutSet W) = min ((m : ℝ) * Rq m) (2 * Rq m + dq m * (c : ℝ)) := by
        rw [hQm, if_neg hcut_ne, wQm, hk_cut, hb_cut, he_cut, hs_cut]
        have hc_ge1 : (1 : ℝ) ≤ c := by exact_mod_cast hc1
        have h2Rd := two_R_add_d m hm
        have hd1 := dq_lt_one m hm
        have hle : 2 * Rq m + dq m * (c : ℝ) ≤ (2 * c : ℕ) := by
          push_cast; nlinarith
        simp only [Nat.cast_zero, add_zero, mul_zero, zero_add]
        rw [min_eq_right hle]
      -- Compute sideSet Wᶜ ∪ cutSet W: has kCnt = 0, bCnt = 2, eCnt = 2c, sCnt = c
      have hside2_eq : (QNet m).sideSet Wᶜ = (univ.filter fun i : Fin m => ¬ (i.val + 2 < m)).image (QNet m).msgIdx := by
        ext z
        simp only [Net.sideSet, mem_union, mem_image, mem_filter, mem_univ, true_and, mem_compl]
        constructor
        · rintro (⟨i, ⟨v, hvW, hvi⟩, rfl⟩ | ⟨e, ⟨hsrc, _⟩, rfl⟩)
          · refine ⟨i, ?_, rfl⟩
            intro hlt
            simp only [hlt, ↓reduceIte, mem_insert, mem_singleton] at hvi
            rcases hvi with rfl | rfl <;> exact hvW (by assumption)
          · exfalso
            have : (QNet m).src e ∈ W := by dsimp [QNet, k2mSrc]; split_ifs <;> assumption
            exact hsrc this
        · rintro ⟨i, hi, rfl⟩
          left
          obtain ⟨j, hj⟩ := card_pos.1 hc1
          refine ⟨i, ⟨j.succ.succ, (mem_filter.1 hj).2, ?_⟩, rfl⟩
          simp [hi]
      have h2_ne : (QNet m).sideSet Wᶜ ∪ (QNet m).cutSet W ≠ ∅ := by
        intro h; exact hcut_ne (union_eq_empty.1 h).2
      have hk_2 : kCnt m ((QNet m).sideSet Wᶜ ∪ (QNet m).cutSet W) = 0 := by
        unfold kCnt; rw [card_eq_zero, filter_eq_empty_iff]
        intro i _ ⟨hlt, hmem⟩
        rw [hside2_eq, mem_union] at hmem
        rcases hmem with hA | hB
        · simp only [mem_image, mem_filter, mem_univ, true_and] at hA
          obtain ⟨i', hi', heq⟩ := hA
          have : i' = i := Fin.ext (by have := congrArg Fin.val heq; simp [Net.msgIdx] at this; exact this)
          exact hi' (this ▸ hlt)
        · simp only [Net.cutSet, mem_image, mem_filter, mem_univ, true_and] at hB
          obtain ⟨e, _, heq⟩ := hB
          have := congrArg Fin.val heq; simp [Net.msgIdx, Net.edgeIdx] at this; omega
      have hb_2 : bCnt m ((QNet m).sideSet Wᶜ ∪ (QNet m).cutSet W) = 2 := by
        unfold bCnt
        have hfilt : (univ.filter fun i : Fin m => ¬ (i.val + 2 < m) ∧
            (QNet m).msgIdx i ∈ (QNet m).sideSet Wᶜ ∪ (QNet m).cutSet W) =
            {⟨m - 2, by omega⟩, ⟨m - 1, by omega⟩} := by
          ext i
          simp only [hside2_eq, mem_filter, mem_univ, true_and, mem_union, mem_image,
            mem_insert, mem_singleton, Fin.ext_iff]
          constructor
          · rintro ⟨hlt, _⟩; have := i.isLt; omega
          · rintro (h | h)
            · exact ⟨by omega, Or.inl ⟨i, by omega, rfl⟩⟩
            · exact ⟨by omega, Or.inl ⟨i, by omega, rfl⟩⟩
        rw [hfilt, card_pair]
        intro h; have := congrArg Fin.val h; simp at this; omega
      have he_2 : eCnt m ((QNet m).sideSet Wᶜ ∪ (QNet m).cutSet W) = 2 * c := by
        rw [← he_cut]
        unfold eCnt; congr 1; ext e
        simp only [hside2_eq, mem_filter, mem_univ, true_and, mem_union, mem_image]
        constructor
        · rintro (⟨i, _, heq⟩ | h)
          · exfalso; have := congrArg Fin.val heq; simp [Net.msgIdx, Net.edgeIdx] at this; omega
          · exact h
        · exact Or.inr
      have hs_2 : sCnt m ((QNet m).sideSet Wᶜ ∪ (QNet m).cutSet W) = c := by
        rw [← hs_cut]
        unfold sCnt; congr 1; ext j
        simp only [hside2_eq, mem_filter, mem_univ, true_and, mem_union, mem_image]
        have hno : ∀ e : Fin (2 * m), ¬ ∃ a : Fin m, m ≤ a.val + 2 ∧ (QNet m).msgIdx a = (QNet m).edgeIdx e := by
          rintro e ⟨a, _, heq⟩
          have := congrArg Fin.val heq; simp [Net.msgIdx, Net.edgeIdx] at this; omega
        simp only [not_lt]
        have hno1 := hno ⟨j.val, by have := j.isLt; omega⟩
        have hno2 := hno ⟨m + j.val, by have := j.isLt; omega⟩
        rw [or_iff_right hno1, or_iff_right hno2]
      have h2_val : hQm m ((QNet m).sideSet Wᶜ ∪ (QNet m).cutSet W) =
          min ((m : ℝ) * Rq m) (2 * Rq m + dq m * (c : ℝ)) := by
        rw [hQm, if_neg h2_ne, wQm, hk_2, hb_2, he_2, hs_2]
        have hc_ge1 : (1 : ℝ) ≤ c := by exact_mod_cast hc1
        have h2Rd := two_R_add_d m hm
        have hd1 := dq_lt_one m hm
        have hR := (Rq_pos m hm).le
        simp only [Nat.cast_zero, Nat.cast_ofNat, mul_zero, add_zero, zero_add]
        have hle : 2 * Rq m + dq m * (c : ℝ) ≤ Rq m * 2 + (2 * c : ℕ) := by
          push_cast; nlinarith
        rw [min_eq_right hle]
      -- Compute hQm (sideSet W ∪ cutSet W) = m * R
      have h1_val : hQm m ((QNet m).sideSet W ∪ (QNet m).cutSet W) = (m : ℝ) * Rq m := by
        have h1_ne : (QNet m).sideSet W ∪ (QNet m).cutSet W ≠ ∅ := by
          intro h; exact hcut_ne (union_eq_empty.1 h).2
        -- Every edge is in sideSet W ∪ cutSet W (since hubs ∈ W, every edge has src ∈ W)
        have hallE : ∀ e : Fin (2 * m), (QNet m).edgeIdx e ∈ (QNet m).sideSet W ∪ (QNet m).cutSet W := by
          intro e
          have hsrc : (QNet m).src e ∈ W := by dsimp [QNet, k2mSrc]; split_ifs <;> assumption
          by_cases hdst : (QNet m).dst e ∈ W
          · exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, hsrc, hdst⟩)))
          · exact mem_union_right _ (mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, by tauto⟩))
        -- Every hub message is in sideSet W
        have hallK : ∀ i : Fin m, i.val + 2 < m →
            (QNet m).msgIdx i ∈ (QNet m).sideSet W ∪ (QNet m).cutSet W := by
          intro i hi
          exact mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, 0, h0, by simp [hi]⟩)))
        have he1 : eCnt m ((QNet m).sideSet W ∪ (QNet m).cutSet W) = 2 * m := by
          unfold eCnt
          rw [filter_true_of_mem fun e _ => hallE e, card_univ, Fintype.card_fin]
        have hs1 : sCnt m ((QNet m).sideSet W ∪ (QNet m).cutSet W) = m := by
          unfold sCnt
          rw [filter_true_of_mem fun j _ => Or.inl (hallE _), card_univ, Fintype.card_fin]
        have hk1 : kCnt m ((QNet m).sideSet W ∪ (QNet m).cutSet W) = m - 2 := by
          unfold kCnt
          have : (univ.filter fun i : Fin m => i.val + 2 < m ∧
              (QNet m).msgIdx i ∈ (QNet m).sideSet W ∪ (QNet m).cutSet W) =
              univ.filter fun i : Fin m => i.val + 2 < m := by
            ext i; simp only [mem_filter, mem_univ, true_and]
            exact ⟨fun h => h.1, fun h => ⟨h, hallK i h⟩⟩
          rw [this, ← Fintype.card_fin (m - 2), ← card_univ]
          refine card_bij (fun (i : Fin m) hi => (⟨i.val, by have := (mem_filter.1 hi).2; omega⟩ : Fin (m - 2))) ?_ ?_ ?_
          · intro _ _; exact mem_univ _
          · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro j _; exact ⟨⟨j.val, by have := j.isLt; omega⟩, mem_filter.2 ⟨mem_univ _, by simp; have := j.isLt; omega⟩, Fin.ext rfl⟩
        apply hQm_eq_mR_of_ge m hm h1_ne
        · unfold wQm; rw [he1]
          have hR := (Rq_pos m hm).le
          have hmR := m_Rq_lt_m m hm
          have hpos : (0 : ℝ) ≤ Rq m * ((kCnt m ((QNet m).sideSet W ∪ (QNet m).cutSet W) : ℝ) +
              (bCnt m ((QNet m).sideSet W ∪ (QNet m).cutSet W) : ℝ)) := by positivity
          have hm0 : (0 : ℝ) ≤ m := by positivity
          push_cast; linarith
        · rw [hs1, hk1]
          have hmd := m_mul_d m hm
          have hsub : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
          rw [hsub]
          have : 2 * Rq m + dq m * (m : ℝ) + Rq m * ((m : ℝ) - 2) = (m : ℝ) * Rq m + dq m * (m : ℝ) := by ring
          have hd := (dq_pos m hm).le
          have hm0 : (0 : ℝ) ≤ m := by positivity
          nlinarith
      rw [h1_val, h2_val, hQm_univ m hm, hcut_val]
  · -- Hubs are separated: every middle node has exactly 1 wire in cutSet V₁
    have hsep : ∀ j : Fin m,
        ((QNet m).edgeIdx (⟨j.val, by have := j.isLt; omega⟩ : Fin (2 * m)) ∈ (QNet m).cutSet V₁ ∧
         (QNet m).edgeIdx (⟨m + j.val, by have := j.isLt; omega⟩ : Fin (2 * m)) ∉ (QNet m).cutSet V₁) ∨
        ((QNet m).edgeIdx (⟨j.val, by have := j.isLt; omega⟩ : Fin (2 * m)) ∉ (QNet m).cutSet V₁ ∧
         (QNet m).edgeIdx (⟨m + j.val, by have := j.isLt; omega⟩ : Fin (2 * m)) ∈ (QNet m).cutSet V₁) := by
      intro j
      have hmem : ∀ e : Fin (2 * m), (QNet m).edgeIdx e ∈ (QNet m).cutSet V₁ ↔
          ¬ ((QNet m).src e ∈ V₁ ↔ (QNet m).dst e ∈ V₁) := by
        intro e
        simp only [Net.cutSet, mem_image, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨e', he', heq⟩
          have : e' = e := Fin.ext (by have := congrArg Fin.val heq; simp [Net.edgeIdx] at this; omega)
          rwa [← this]
        · intro he; exact ⟨e, he, rfl⟩
      have h0 : (QNet m).src (⟨j.val, by have := j.isLt; omega⟩ : Fin (2 * m)) = 0 := by simp [QNet, k2mSrc, j.isLt]
      have h1 : (QNet m).src (⟨m + j.val, by have := j.isLt; omega⟩ : Fin (2 * m)) = 1 := by simp [QNet, k2mSrc]
      have hd0 : (QNet m).dst (⟨j.val, by have := j.isLt; omega⟩ : Fin (2 * m)) = j.succ.succ := by
        apply Fin.ext; simp [QNet, k2mDst, Nat.mod_eq_of_lt j.isLt]
      have hd1 : (QNet m).dst (⟨m + j.val, by have := j.isLt; omega⟩ : Fin (2 * m)) = j.succ.succ := by
        apply Fin.ext; simp [QNet, k2mDst, Nat.add_mod_left, Nat.mod_eq_of_lt j.isLt]
      rw [hmem, hmem, h0, h1, hd0, hd1]
      tauto
    have hs_cut : sCnt m ((QNet m).cutSet V₁) = m := by
      unfold sCnt
      rw [filter_true_of_mem fun j _ => by rcases hsep j with ⟨h, _⟩ | ⟨_, h⟩; exact Or.inl h; exact Or.inr h,
        card_univ, Fintype.card_fin]
    have he_cut : eCnt m ((QNet m).cutSet V₁) = m := by
      unfold eCnt
      conv_rhs => rw [← Fintype.card_fin m, ← card_univ]
      refine card_bij (fun (e : Fin (2 * m)) _ => (⟨e.val % m, Nat.mod_lt _ (by omega)⟩ : Fin m)) ?_ ?_ ?_
      · intro _ _; exact mem_univ _
      · intro e₁ he₁ e₂ he₂ hmod
        have hm1 := (mem_filter.1 he₁).2
        have hm2 := (mem_filter.1 he₂).2
        let j : Fin m := ⟨e₁.val % m, Nat.mod_lt _ (by omega)⟩
        have hmod' : e₂.val % m = j.val := (congrArg Fin.val hmod).symm
        have he1_cases : e₁ = ⟨j.val, by have := j.isLt; omega⟩ ∨ e₁ = ⟨m + j.val, by have := j.isLt; omega⟩ := by
          by_cases hlt : e₁.val < m
          · left; apply Fin.ext; simp [j, Nat.mod_eq_of_lt hlt]
          · right; apply Fin.ext; have := e₁.isLt
            have : e₁.val % m = e₁.val - m := by
              rw [Nat.mod_eq_sub_mod (by omega : m ≤ e₁.val), Nat.mod_eq_of_lt (by omega)]
            simp [j, this]; omega
        have he2_cases : e₂ = ⟨j.val, by have := j.isLt; omega⟩ ∨ e₂ = ⟨m + j.val, by have := j.isLt; omega⟩ := by
          by_cases hlt : e₂.val < m
          · left; apply Fin.ext; rw [← hmod', Nat.mod_eq_of_lt hlt]
          · right; apply Fin.ext; have := e₂.isLt
            have : e₂.val % m = e₂.val - m := by
              rw [Nat.mod_eq_sub_mod (by omega : m ≤ e₂.val), Nat.mod_eq_of_lt (by omega)]
            simp only [Fin.val_mk]; omega
        rcases hsep j with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rcases he1_cases with h1 | h1
          · rcases he2_cases with h2 | h2
            · exact h1.trans h2.symm
            · rw [h2] at hm2; exact absurd hm2 hb
          · rw [h1] at hm1; exact absurd hm1 hb
        · rcases he1_cases with h1 | h1
          · rw [h1] at hm1; exact absurd hm1 ha
          · rcases he2_cases with h2 | h2
            · rw [h2] at hm2; exact absurd hm2 ha
            · exact h1.trans h2.symm
      · intro j _
        rcases hsep j with ⟨ha, _⟩ | ⟨_, hb⟩
        · refine ⟨⟨j.val, by have := j.isLt; omega⟩, mem_filter.2 ⟨mem_univ _, ha⟩, Fin.ext (by simp [Nat.mod_eq_of_lt j.isLt])⟩
        · refine ⟨⟨m + j.val, by have := j.isLt; omega⟩, mem_filter.2 ⟨mem_univ _, hb⟩,
            Fin.ext (by simp [Nat.add_mod_left, Nat.mod_eq_of_lt j.isLt])⟩
    have hcut_ne : (QNet m).cutSet V₁ ≠ ∅ := by
      intro h; rw [h, sCnt_empty] at hs_cut; omega
    have hcut_mR : hQm m ((QNet m).cutSet V₁) = (m : ℝ) * Rq m := by
      apply hQm_eq_mR_of_ge m hm hcut_ne
      · unfold wQm; rw [he_cut]
        have hR := (Rq_pos m hm).le
        have hmR := m_Rq_lt_m m hm
        have : (0 : ℝ) ≤ Rq m * ((kCnt m ((QNet m).cutSet V₁) : ℝ) + (bCnt m ((QNet m).cutSet V₁) : ℝ)) := by positivity
        linarith
      · rw [hs_cut]
        have hmd := m_mul_d m hm
        have hR := (Rq_pos m hm).le
        have : (0 : ℝ) ≤ Rq m * (kCnt m ((QNet m).cutSet V₁) : ℝ) := by positivity
        nlinarith
    have hpoly := hQm_isPolymatroid m hm
    have h1_ge : (m : ℝ) * Rq m ≤ hQm m ((QNet m).sideSet V₁ ∪ (QNet m).cutSet V₁) :=
      hcut_mR ▸ hpoly.2.1 _ _ subset_union_right
    have h1_le : hQm m ((QNet m).sideSet V₁ ∪ (QNet m).cutSet V₁) ≤ (m : ℝ) * Rq m :=
      (hQm_univ m hm) ▸ hpoly.2.1 _ _ (subset_univ _)
    have h2_ge : (m : ℝ) * Rq m ≤ hQm m ((QNet m).sideSet V₁ᶜ ∪ (QNet m).cutSet V₁) :=
      hcut_mR ▸ hpoly.2.1 _ _ subset_union_right
    have h2_le : hQm m ((QNet m).sideSet V₁ᶜ ∪ (QNet m).cutSet V₁) ≤ (m : ℝ) * Rq m :=
      (hQm_univ m hm) ▸ hpoly.2.1 _ _ (subset_univ _)
    rw [hcut_mR, hQm_univ m hm]
    linarith

/-- **Proposition 3 (Exact limit for `Q_m`).** For every `m ≥ 3`, there exists a polymatroid `h`
on the `3m` coordinates of `Q_m` on `K_{2,m}`, normalized with `log D = 1` and `log q = R = 2m/(3m-2)`,
satisfying `h(t_e) ≤ 1`, `h(μ_i) ≤ R`, `h(μ) = m R`, and the Markov equality for every `V₁`. -/
theorem qm_exact_limit (hm : 3 ≤ m) :
    ∃ h : Finset (Fin ((QNet m).a + (QNet m).b)) → ℝ,
      IsPolymatroid ((QNet m).a + (QNet m).b) h ∧
      (∀ e, h {(QNet m).edgeIdx e} ≤ 1) ∧
      (∀ i, h {(QNet m).msgIdx i} ≤ 2 * (m : ℝ) / (3 * (m : ℝ) - 2)) ∧
      h (QNet m).allMsgs = (m : ℝ) * (2 * (m : ℝ) / (3 * (m : ℝ) - 2)) ∧
      (∀ V₁ : Finset (Fin (QNet m).nv),
        h ((QNet m).sideSet V₁ ∪ (QNet m).cutSet V₁) +
          h ((QNet m).sideSet V₁ᶜ ∪ (QNet m).cutSet V₁) =
          h univ + h ((QNet m).cutSet V₁)) :=
  ⟨hQm m, hQm_isPolymatroid m hm, hQm_edgeCap m hm, hQm_msgCap m hm, hQm_allMsgs m hm, hQm_markov m hm⟩

end Construction

end InfoTheory.PaperProofs.HeraldedNetworkCoding.QmLimit
