import InfoTheory.Core
import InfoTheory.Bridge.Mathlib
import InfoTheory.Bridge.FeketeAndCopyLemma
import InfoTheory.Known.Channels

/-!
# Shared Foundations for Binary Deletion Channel Capacity Bounds

Provides the survival-probability parameterization `F(p) = C(1-p)`, `J n p = C_n(1-p)`,
`G(p) = F(p)/p`, the retention-mask representation of the binary deletion channel,
its `DMC` instantiation, subadditivity of `J n p`, Fekete convergence `J n p / n → F p`,
and compactness/attainment of `J n p`.
-/

open scoped BigOperators
open Finset Filter Topology InfoTheory.Bridge InfoTheory.Known

namespace InfoTheory.PaperProofs.DeletionChannelCapacityBounds

lemma probDist_ext {α : Type*} [Fintype α] {P Q : ProbDist α}
    (h : ∀ a, P.pmf a = Q.pmf a) : P = Q := by
  cases P; cases Q; congr; funext a; exact h a

/-- Survival-probability capacity `F(p) = C(1 - p)`. -/
noncomputable def F (p : ℝ) : ℝ := binaryDeletionCapacity (1 - p)

/-- Finite-block deletion capacity `J_n(p) = C_n(1 - p)`. -/
noncomputable def J (n : ℕ) (p : ℝ) : ℝ := binaryDeletionMaxMI (1 - p) n

/-- Capacity per surviving bit `G(p) = F(p) / p`. -/
noncomputable def G (p : ℝ) : ℝ := F p / p

/-- Binary words of length `n`. -/
abbrev Word (n : ℕ) := Fin n → Bool

/-- Output alphabet of the `n`-bit binary deletion channel. -/
abbrev DelOut (n : ℕ) := Σ k : Fin (n + 1), Fin k.1 → Bool

/-! ### Retention-mask representation -/

/-- Subsequence of `x` retained by a Boolean mask `D : Fin n → Bool`. -/
def applyMask {n : ℕ} (x : Word n) (D : Fin n → Bool) : List Bool :=
  ((List.finRange n).filter (fun i => D i)).map x

/-- Length of `applyMask x D` equals the number of `true` entries in `D`. -/
lemma length_applyMask {n : ℕ} (x : Word n) (D : Fin n → Bool) :
    (applyMask x D).length = (Finset.univ.filter (fun i : Fin n => D i = true)).card := by
  unfold applyMask
  rw [List.length_map]
  have hnodup : (List.finRange n).Nodup := List.nodup_finRange n
  have hnodup' : ((List.finRange n).filter (fun i => D i)).Nodup := hnodup.filter _
  rw [← List.toFinset_card_of_nodup hnodup']
  congr 1
  ext i
  simp [List.mem_toFinset, List.mem_filter, List.mem_finRange]

lemma length_applyMask_le {n : ℕ} (x : Word n) (D : Fin n → Bool) :
    (applyMask x D).length ≤ n := by
  rw [length_applyMask]
  exact (Finset.card_le_univ _).trans (by simp)

/-- Output element in `DelOut n` produced by applying mask `D` to `x`. -/
def applyMaskOut {n : ℕ} (x : Word n) (D : Fin n → Bool) : DelOut n :=
  let l := applyMask x D
  ⟨⟨l.length, Nat.lt_succ_of_le (length_applyMask_le x D)⟩, fun i => l.get i⟩

lemma ofFn_applyMaskOut {n : ℕ} (x : Word n) (D : Fin n → Bool) :
    List.ofFn (applyMaskOut x D).2 = applyMask x D := by
  unfold applyMaskOut
  dsimp only
  exact List.ofFn_get (applyMask x D)

/-- Product weight `∏ i, (if D i then p else 1 - p)` of a retention mask `D`. -/
def maskWeight (p : ℝ) {n : ℕ} (D : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, if D i then p else 1 - p

lemma maskWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {n : ℕ} (D : Fin n → Bool) :
    0 ≤ maskWeight p D := by
  unfold maskWeight
  refine Finset.prod_nonneg (fun i _ => ?_)
  cases D i <;> simp <;> linarith

lemma sum_maskWeight (p : ℝ) (n : ℕ) :
    ∑ D : Fin n → Bool, maskWeight p D = 1 := by
  unfold maskWeight
  rw [← Fintype.prod_sum (fun (_ : Fin n) (b : Bool) => if b then p else 1 - p)]
  simp

/-- I.i.d. `Bern(p)^n` distribution on retention masks `Fin n → Bool`. -/
def maskDist (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) : ProbDist (Fin n → Bool) where
  pmf := maskWeight p
  nonneg := maskWeight_nonneg hp0 hp1
  sum_one := sum_maskWeight p n

lemma maskWeight_eq_pow {p : ℝ} {n : ℕ} (D : Fin n → Bool) :
    let k := (Finset.univ.filter (fun i : Fin n => D i = true)).card
    maskWeight p D = p ^ k * (1 - p) ^ (n - k) := by
  dsimp only
  unfold maskWeight
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => D i = true)]
  have h1 : ∏ i ∈ Finset.univ.filter (fun i : Fin n => D i = true),
      (if D i then p else 1 - p) = p ^ (Finset.univ.filter (fun i : Fin n => D i = true)).card := by
    calc ∏ i ∈ Finset.univ.filter (fun i : Fin n => D i = true), (if D i then p else 1 - p)
        = ∏ _i ∈ Finset.univ.filter (fun i : Fin n => D i = true), p := by
          refine Finset.prod_congr rfl (fun i hi => ?_)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          simp [hi]
      _ = p ^ (Finset.univ.filter (fun i : Fin n => D i = true)).card := Finset.prod_const p
  have h2 : ∏ i ∈ Finset.univ.filter (fun i : Fin n => ¬ D i = true),
      (if D i then p else 1 - p) =
      (1 - p) ^ (n - (Finset.univ.filter (fun i : Fin n => D i = true)).card) := by
    calc ∏ i ∈ Finset.univ.filter (fun i : Fin n => ¬ D i = true), (if D i then p else 1 - p)
        = ∏ _i ∈ Finset.univ.filter (fun i : Fin n => ¬ D i = true), (1 - p) := by
          refine Finset.prod_congr rfl (fun i hi => ?_)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          cases hDi : D i <;> simp_all
      _ = (1 - p) ^ (Finset.univ.filter (fun i : Fin n => ¬ D i = true)).card :=
          Finset.prod_const (1 - p)
      _ = (1 - p) ^ (n - (Finset.univ.filter (fun i : Fin n => D i = true)).card) := by
          congr 1
          have hcard := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin n))) (p := fun i => D i = true)
          simp only [Finset.card_univ, Fintype.card_fin] at hcard
          omega
  rw [h1, h2]

lemma applyMask_succ {n : ℕ} (x : Word (n + 1)) (D : Fin (n + 1) → Bool) :
    applyMask x D =
      if D 0 then x 0 :: applyMask (x ∘ Fin.succ) (D ∘ Fin.succ)
      else applyMask (x ∘ Fin.succ) (D ∘ Fin.succ) := by
  unfold applyMask
  rw [List.finRange_succ]
  cases h0 : D 0
  · simp [h0, List.filter_map, Function.comp_def]
  · simp [h0, List.filter_map, Function.comp_def]

lemma subseqCount_eq_card_masks {n : ℕ} (x : Word n) (y : List Bool) :
    subseqCount (List.ofFn x) y =
      (Finset.univ.filter (fun D : Fin n → Bool => applyMask x D = y)).card := by
  induction n generalizing y with
  | zero =>
    cases y with
    | nil =>
      simp [subseqCount, applyMask]
    | cons b ys =>
      simp [subseqCount, applyMask]
  | succ n ih =>
    rw [List.ofFn_succ]
    let e : (Fin (n + 1) → Bool) ≃ Bool × (Fin n → Bool) :=
      { toFun := fun D => (D 0, D ∘ Fin.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun D => by
          funext i
          refine Fin.cases ?_ ?_ i
          · rfl
          · intro j; rfl
        right_inv := fun ⟨b, D'⟩ => by
          ext <;> rfl }
    have hcard :
        (Finset.univ.filter (fun D : Fin (n + 1) → Bool => applyMask x D = y)).card =
        (Finset.univ.filter (fun D' : Fin n → Bool => applyMask (x ∘ Fin.succ) D' = y)).card +
        (Finset.univ.filter (fun D' : Fin n → Bool =>
          x 0 :: applyMask (x ∘ Fin.succ) D' = y)).card := by
      have hsplit := Finset.card_filter_add_card_filter_not
        (s := Finset.univ.filter (fun D : Fin (n + 1) → Bool => applyMask x D = y))
        (p := fun D : Fin (n + 1) → Bool => D 0 = true)
      rw [← hsplit, add_comm]
      congr 1
      · refine Finset.card_bij (fun D _ => D ∘ Fin.succ) ?_ ?_ ?_
        · intro D hD
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hD ⊢
          have h0 : D 0 = false := Bool.eq_false_iff.mpr hD.2
          rw [applyMask_succ, h0] at hD
          simpa using hD.1
        · intro D₁ h₁ D₂ h₂ h
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
          have h0₁ : D₁ 0 = false := Bool.eq_false_iff.mpr h₁.2
          have h0₂ : D₂ 0 = false := Bool.eq_false_iff.mpr h₂.2
          funext i
          refine Fin.cases ?_ ?_ i
          · rw [h0₁, h0₂]
          · intro j; exact congrFun h j
        · intro D' hD'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hD'
          refine ⟨Fin.cons false D', ?_, by funext j; rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨?_, by simp⟩
          rw [applyMask_succ]
          simpa [Function.comp_def] using hD'
      · refine Finset.card_bij (fun D _ => D ∘ Fin.succ) ?_ ?_ ?_
        · intro D hD
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hD ⊢
          rw [applyMask_succ, hD.2] at hD
          simpa using hD.1
        · intro D₁ h₁ D₂ h₂ h
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
          funext i
          refine Fin.cases ?_ ?_ i
          · rw [h₁.2, h₂.2]
          · intro j; exact congrFun h j
        · intro D' hD'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hD'
          refine ⟨Fin.cons true D', ?_, by funext j; rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨?_, by simp⟩
          rw [applyMask_succ]
          simpa [Function.comp_def] using hD'
    rw [hcard]
    cases y with
    | nil =>
      simp only [subseqCount]
      have h0 := ih (x ∘ Fin.succ) []
      simp only [subseqCount] at h0
      rw [← h0]
      simp
    | cons b ys =>
      rw [subseqCount]
      have h1 := ih (x ∘ Fin.succ) (b :: ys)
      have h2 := ih (x ∘ Fin.succ) ys
      change subseqCount (List.ofFn (x ∘ Fin.succ)) (b :: ys) +
          (if x 0 = b then subseqCount (List.ofFn (x ∘ Fin.succ)) ys else 0) = _
      rw [h1]
      congr 1
      by_cases hxb : x 0 = b
      · subst hxb
        rw [if_pos rfl, h2]
        congr 1; ext D'; simp
      · rw [if_neg hxb]
        symm
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro D' _; simp [hxb]

/-- Mask-sum identity: the deletion transition probability equals the sum of `maskWeight p D`
over all masks `D` producing `y`. -/
theorem deletionProb_eq_sum_maskWeight (p : ℝ) {n : ℕ} (x : Word n) (y : List Bool) :
    deletionProb (1 - p) (List.ofFn x) y =
      ∑ D : Fin n → Bool, if applyMask x D = y then maskWeight p D else 0 := by
  unfold deletionProb
  simp only [List.length_ofFn, sub_sub_cancel]
  by_cases hlen : y.length ≤ n
  · rw [if_pos hlen, subseqCount_eq_card_masks x y]
    rw [← Finset.sum_filter]
    have hconst : ∀ D ∈ Finset.univ.filter (fun D : Fin n → Bool => applyMask x D = y),
        maskWeight p D = p ^ y.length * (1 - p) ^ (n - y.length) := by
      intro D hD
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hD
      rw [maskWeight_eq_pow]
      have hk : (Finset.univ.filter (fun i : Fin n => D i = true)).card = y.length := by
        rw [← length_applyMask x D, hD]
      rw [hk]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_assoc]
  · rw [if_neg hlen]
    symm
    refine Finset.sum_eq_zero (fun D _ => ?_)
    rw [if_neg]
    intro h
    exact hlen (h ▸ length_applyMask_le x D)

lemma applyMaskOut_eq_iff {n : ℕ} (x : Word n) (D : Fin n → Bool) (y : DelOut n) :
    applyMaskOut x D = y ↔ applyMask x D = List.ofFn y.2 := by
  constructor
  · rintro rfl; exact (ofFn_applyMaskOut x D).symm
  · intro h
    rcases y with ⟨⟨k, hk⟩, v⟩
    have hlen : (applyMask x D).length = k := by
      simpa [List.length_ofFn] using congrArg List.length h
    subst hlen
    have hv : (applyMaskOut x D).2 = v := by
      apply List.ofFn_injective
      rw [ofFn_applyMaskOut]
      exact h
    cases hv
    rfl

/-- Every row of the deletion channel transition matrix sums to `1`. -/
theorem sum_deletionProb (p : ℝ) {n : ℕ} (x : Word n) :
    ∑ y : DelOut n, deletionProb (1 - p) (List.ofFn x) (List.ofFn y.2) = 1 := by
  simp_rw [deletionProb_eq_sum_maskWeight]
  rw [Finset.sum_comm]
  have hinner : ∀ D : Fin n → Bool,
      ∑ y : DelOut n, (if applyMask x D = List.ofFn y.2 then maskWeight p D else 0) =
        maskWeight p D := by
    intro D
    rw [Finset.sum_eq_single (applyMaskOut x D)]
    · rw [if_pos (ofFn_applyMaskOut x D).symm]
    · intro y _ hy
      rw [if_neg]
      intro h
      exact hy ((applyMaskOut_eq_iff x D y).mpr h).symm
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner]
  exact sum_maskWeight p n

theorem deletionProb_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x y : List Bool) :
    0 ≤ deletionProb (1 - p) x y := by
  unfold deletionProb
  split_ifs
  · have : (0 : ℝ) ≤ 1 - (1 - p) := by linarith
    have : (0 : ℝ) ≤ 1 - p := by linarith
    positivity
  · exact le_rfl

/-- The `n`-bit binary deletion channel as a `DMC`. -/
noncomputable def deletionDMC (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    DMC (Word n) (DelOut n) where
  trans x y := deletionProb (1 - p) (List.ofFn x) (List.ofFn y.2)
  nonneg x y := deletionProb_nonneg hp0 hp1 _ _
  sum_one x := sum_deletionProb p x

/-- `(deletionDMC p hp0 hp1 n).mutualInfo P` coincides with `deletionChannelMI (1 - p) n P`. -/
theorem deletionDMC_mutualInfo_eq (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ)
    (P : ProbDist (Word n)) :
    (deletionDMC p hp0 hp1 n).mutualInfo P = deletionChannelMI (1 - p) n P := by
  rw [mutualInfo_eq_entropy_output_sub]
  rfl

/-- Pushforward of `maskDist` along `applyMaskOut x` has pmf `deletionProb`. -/
lemma maskDist_map_applyMaskOut_pmf (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {n : ℕ}
    (x : Word n) (y : DelOut n) :
    ((maskDist p hp0 hp1 n).map (applyMaskOut x)).pmf y =
      deletionProb (1 - p) (List.ofFn x) (List.ofFn y.2) := by
  rw [deletionProb_eq_sum_maskWeight]
  simp only [ProbDist.map, maskDist]
  refine Finset.sum_congr rfl (fun D _ => ?_)
  have hiff : applyMaskOut x D = y ↔ applyMask x D = List.ofFn y.2 := by
    constructor
    · rintro rfl; exact (ofFn_applyMaskOut x D).symm
    · intro h
      rcases y with ⟨⟨k, hk⟩, v⟩
      have hlen : (applyMask x D).length = k := by
        simpa [List.length_ofFn] using congrArg List.length h
      subst hlen
      have hv : (applyMaskOut x D).2 = v := by
        apply List.ofFn_injective
        rw [ofFn_applyMaskOut]
        exact h
      cases hv
      rfl
  simp [hiff]

/-! ### Basic bounds on `deletionChannelMI`, `J`, and `F` -/

theorem deletionChannelMI_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ)
    (P : ProbDist (Word n)) : 0 ≤ deletionChannelMI (1 - p) n P := by
  rw [← deletionDMC_mutualInfo_eq p hp0 hp1 n P]
  exact mutualInfo_nonneg _

theorem deletionChannelMI_le_entropy {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ)
    (P : ProbDist (Word n)) : deletionChannelMI (1 - p) n P ≤ shannonEntropy P := by
  rw [← deletionDMC_mutualInfo_eq p hp0 hp1 n P]
  unfold DMC.mutualInfo mutualInfo
  have hfst : ((deletionDMC p hp0 hp1 n).joint P).fst = P := by
    apply probDist_ext
    intro x
    simp [ProbDist.fst, DMC.joint, ← Finset.mul_sum, (deletionDMC p hp0 hp1 n).sum_one]
  have hnonneg : 0 ≤ shannonEntropy ((deletionDMC p hp0 hp1 n).joint P) -
      shannonEntropy ((deletionDMC p hp0 hp1 n).joint P).snd := by
    unfold shannonEntropy ProbDist.snd
    dsimp only
    rw [Fintype.sum_prod_type_right, ← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg (fun y _ => ?_)
    have hsy_nonneg : 0 ≤ ∑ x, ((deletionDMC p hp0 hp1 n).joint P).pmf (x, y) :=
      Finset.sum_nonneg (fun x _ => ProbDist.nonneg _ _)
    by_cases hsy : ∑ x, ((deletionDMC p hp0 hp1 n).joint P).pmf (x, y) = 0
    · rw [hsy, negPLogP_zero, sub_zero]
      refine Finset.sum_nonneg (fun x _ => ?_)
      have hx0 : ((deletionDMC p hp0 hp1 n).joint P).pmf (x, y) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => ProbDist.nonneg _ _)).mp hsy x
          (Finset.mem_univ _)
      rw [hx0, negPLogP_zero]
    · have hsy_pos : 0 < ∑ x, ((deletionDMC p hp0 hp1 n).joint P).pmf (x, y) :=
        lt_of_le_of_ne hsy_nonneg (Ne.symm hsy)
      have hneg : negPLogP (∑ x, ((deletionDMC p hp0 hp1 n).joint P).pmf (x, y)) =
          -(∑ x, ((deletionDMC p hp0 hp1 n).joint P).pmf (x, y)) *
            log2 (∑ x, ((deletionDMC p hp0 hp1 n).joint P).pmf (x, y)) := by
        rw [negPLogP, if_neg (not_le.mpr hsy_pos)]
      rw [hneg, neg_mul, sub_neg_eq_add]
      have hterm : ∀ x, -((deletionDMC p hp0 hp1 n).joint P).pmf (x, y) *
          log2 (∑ a, ((deletionDMC p hp0 hp1 n).joint P).pmf (a, y)) ≤
          negPLogP (((deletionDMC p hp0 hp1 n).joint P).pmf (x, y)) := by
        intro x
        set q := ((deletionDMC p hp0 hp1 n).joint P).pmf (x, y)
        have hq0 : 0 ≤ q := ProbDist.nonneg _ _
        by_cases hq : q = 0
        · simp [hq, negPLogP_zero]
        · have hq_pos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hq)
          have hq_le : q ≤ ∑ a, ((deletionDMC p hp0 hp1 n).joint P).pmf (a, y) :=
            Finset.single_le_sum (fun a _ => ProbDist.nonneg _ _) (Finset.mem_univ x)
          rw [negPLogP, if_neg (not_le.mpr hq_pos)]
          have hlog : log2 q ≤ log2 (∑ a, ((deletionDMC p hp0 hp1 n).joint P).pmf (a, y)) :=
            div_le_div_of_nonneg_right (Real.log_le_log hq_pos hq_le)
              (Real.log_pos one_lt_two).le
          nlinarith
      have hsum := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => hterm x)
      rw [← Finset.sum_mul, Finset.sum_neg_distrib] at hsum
      linarith
  rw [hfst]
  linarith

theorem deletionChannelMI_le_n {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ)
    (P : ProbDist (Word n)) : deletionChannelMI (1 - p) n P ≤ (n : ℝ) := by
  calc deletionChannelMI (1 - p) n P
      ≤ shannonEntropy P := deletionChannelMI_le_entropy hp0 hp1 n P
    _ ≤ log2 (Fintype.card (Word n)) := shannonEntropy_le_log2_card P
    _ = (n : ℝ) := by
        simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow,
          Nat.cast_ofNat, log2, Real.log_pow]
        field_simp [(Real.log_pos one_lt_two).ne']

theorem deletionChannelMI_bddAbove {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    BddAbove { m : ℝ | ∃ P : ProbDist (Word n), m = deletionChannelMI (1 - p) n P } :=
  ⟨(n : ℝ), fun _ ⟨P, hP⟩ => hP ▸ deletionChannelMI_le_n hp0 hp1 n P⟩

theorem deletionChannelMI_le_J {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ)
    (P : ProbDist (Word n)) : deletionChannelMI (1 - p) n P ≤ J n p :=
  le_csSup (deletionChannelMI_bddAbove hp0 hp1 n) ⟨P, rfl⟩

theorem J_nonneg (n : ℕ) (p : ℝ) : 0 ≤ J n p :=
  Known.binaryDeletionMaxMI_nonneg (1 - p) n

theorem J_zero (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : J 0 p = 0 := by
  apply le_antisymm
  · refine csSup_le ⟨_, ProbDist.uniform, rfl⟩ (fun _ ⟨P, hP⟩ => ?_)
    rw [hP]
    simpa using deletionChannelMI_le_n hp0 hp1 0 P
  · exact J_nonneg 0 p

theorem J_one {p : ℝ} (hp0 : 0 ≤ p) : J 1 p = p := by
  unfold J
  have h := Known.binaryDeletionMaxMI_one (d := 1 - p) (by linarith)
  linarith

theorem F_nonneg (p : ℝ) : 0 ≤ F p := Known.binaryDeletionCapacity_nonneg (1 - p)

theorem F_le_self {p : ℝ} (hp0 : 0 ≤ p) : F p ≤ p := by
  have h := Known.binaryDeletionCapacity_le_one_sub (d := 1 - p) (by linarith)
  unfold F; linarith

theorem F_zero : F 0 = 0 := by
  apply le_antisymm (F_le_self le_rfl) (F_nonneg 0)

theorem F_one : F 1 = 1 := by
  unfold F; norm_num; exact Known.binaryDeletionCapacity_zero

theorem F_le_J_div (p : ℝ) {n : ℕ} (hn : 0 < n) : F p ≤ J n p / (n : ℝ) :=
  Known.binaryDeletionCapacity_le_maxMI_div (1 - p) hn

/-! ### Concatenation and subadditivity of `J n p` -/

/-- Concatenate two deletion outputs into a single output in `DelOut (m + n)`. -/
def concatOut {m n : ℕ} (y₁ : DelOut m) (y₂ : DelOut n) : DelOut (m + n) :=
  let l := List.ofFn y₁.2 ++ List.ofFn y₂.2
  ⟨⟨l.length, by
      have h1 : (List.ofFn y₁.2).length ≤ m := by rw [List.length_ofFn]; exact Nat.lt_succ_iff.mp y₁.1.2
      have h2 : (List.ofFn y₂.2).length ≤ n := by rw [List.length_ofFn]; exact Nat.lt_succ_iff.mp y₂.1.2
      simp only [l, List.length_append]
      omega⟩,
   fun i => l.get i⟩

lemma ofFn_concatOut {m n : ℕ} (y₁ : DelOut m) (y₂ : DelOut n) :
    List.ofFn (concatOut y₁ y₂).2 = List.ofFn y₁.2 ++ List.ofFn y₂.2 := by
  unfold concatOut
  dsimp only
  exact List.ofFn_get _

/-- Split a word in `Word (m + n)` into prefix `Word m` and suffix `Word n`. -/
def splitWordEquiv (m n : ℕ) : Word (m + n) ≃ Word m × Word n where
  toFun x := (fun i => x (Fin.castAdd n i), fun j => x (Fin.natAdd m j))
  invFun p := Fin.append p.1 p.2
  left_inv x := by
    ext i
    by_cases h : i.1 < m
    · simp [Fin.append, Fin.addCases, h]
    · simp [Fin.append, Fin.addCases, h]
  right_inv p := by
    ext i <;> simp [Fin.append, Fin.addCases]

lemma list_finRange_add (m n : ℕ) :
    List.finRange (m + n) =
      (List.finRange m).map (Fin.castAdd n) ++ (List.finRange n).map (Fin.natAdd m) := by
  refine List.ext_getElem (by simp) (fun i hi₁ hi₂ => ?_)
  simp only [List.getElem_finRange, List.getElem_append, List.length_map, List.length_finRange,
    List.getElem_map]
  split_ifs with h
  · ext; simp
  · ext; simp; omega

lemma applyMask_append {m n : ℕ} (x₁ : Word m) (x₂ : Word n)
    (D₁ : Fin m → Bool) (D₂ : Fin n → Bool) :
    applyMask (Fin.append x₁ x₂) (Fin.append D₁ D₂) =
      applyMask x₁ D₁ ++ applyMask x₂ D₂ := by
  unfold applyMask
  rw [list_finRange_add, List.filter_append, List.map_append]
  congr 1
  · rw [List.filter_map, List.map_map]
    congr 1
    · funext i; simp [Function.comp_def, Fin.append_left]
    · congr 1; funext i; simp [Function.comp_def, Fin.append_left]
  · rw [List.filter_map, List.map_map]
    congr 1
    · funext j; simp [Function.comp_def, Fin.append_right]
    · congr 1; funext j; simp [Function.comp_def, Fin.append_right]

lemma maskWeight_append (p : ℝ) {m n : ℕ} (D₁ : Fin m → Bool) (D₂ : Fin n → Bool) :
    maskWeight p (Fin.append D₁ D₂) = maskWeight p D₁ * maskWeight p D₂ := by
  unfold maskWeight
  rw [Fin.prod_univ_add]
  simp [Fin.append_left, Fin.append_right]

lemma concatOut_eq_iff {m n : ℕ} (y₁ : DelOut m) (y₂ : DelOut n) (y : DelOut (m + n)) :
    concatOut y₁ y₂ = y ↔ List.ofFn y₁.2 ++ List.ofFn y₂.2 = List.ofFn y.2 := by
  constructor
  · rintro rfl; exact (ofFn_concatOut y₁ y₂).symm
  · intro h
    rcases y with ⟨⟨k, hk⟩, v⟩
    have hlen : (List.ofFn y₁.2 ++ List.ofFn y₂.2).length = k := by
      simpa [List.length_ofFn] using congrArg List.length h
    subst hlen
    have hv : (concatOut y₁ y₂).2 = v := by
      apply List.ofFn_injective
      rw [ofFn_concatOut]
      exact h
    cases hv
    rfl

/-- The deletion channel on `m + n` bits is the concatenation of two independent deletion
channels on `m` and `n` bits. -/
theorem deletionProb_append (p : ℝ) {m n : ℕ} (x₁ : Word m) (x₂ : Word n) (y : DelOut (m + n)) :
    deletionProb (1 - p) (List.ofFn (Fin.append x₁ x₂)) (List.ofFn y.2) =
      ∑ y₁ : DelOut m, ∑ y₂ : DelOut n,
        if concatOut y₁ y₂ = y then
          deletionProb (1 - p) (List.ofFn x₁) (List.ofFn y₁.2) *
          deletionProb (1 - p) (List.ofFn x₂) (List.ofFn y₂.2)
        else 0 := by
  rw [deletionProb_eq_sum_maskWeight]
  rw [Fintype.sum_equiv (splitWordEquiv m n) _
    (fun q => if applyMask (Fin.append x₁ x₂) (Fin.append q.1 q.2) = List.ofFn y.2
      then maskWeight p (Fin.append q.1 q.2) else 0)
    (fun D => by
      have hD : Fin.append (splitWordEquiv m n D).1 (splitWordEquiv m n D).2 = D :=
        (splitWordEquiv m n).left_inv D
      rw [hD])]
  rw [Fintype.sum_prod_type]
  simp_rw [applyMask_append, maskWeight_append]
  symm
  simp_rw [deletionProb_eq_sum_maskWeight]
  have h1 : ∀ y₁ : DelOut m, ∀ y₂ : DelOut n,
      (if concatOut y₁ y₂ = y then
        (∑ D₁ : Fin m → Bool, if applyMask x₁ D₁ = List.ofFn y₁.2 then maskWeight p D₁ else 0) *
        (∑ D₂ : Fin n → Bool, if applyMask x₂ D₂ = List.ofFn y₂.2 then maskWeight p D₂ else 0)
      else 0) =
      ∑ D₁ : Fin m → Bool, ∑ D₂ : Fin n → Bool,
        if concatOut y₁ y₂ = y ∧ applyMask x₁ D₁ = List.ofFn y₁.2 ∧ applyMask x₂ D₂ = List.ofFn y₂.2
        then maskWeight p D₁ * maskWeight p D₂ else 0 := by
    intro y₁ y₂
    by_cases hc : concatOut y₁ y₂ = y
    · simp only [hc, ↓reduceIte, true_and]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun D₁ _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun D₂ _ => ?_)
      by_cases hD1 : applyMask x₁ D₁ = List.ofFn y₁.2 <;>
        by_cases hD2 : applyMask x₂ D₂ = List.ofFn y₂.2 <;>
        simp [hD1, hD2]
    · simp [hc]
  simp_rw [h1]
  trans (∑ D₁ : Fin m → Bool, ∑ D₂ : Fin n → Bool,
      ∑ y₁ : DelOut m, ∑ y₂ : DelOut n,
        if concatOut y₁ y₂ = y ∧ applyMask x₁ D₁ = List.ofFn y₁.2 ∧ applyMask x₂ D₂ = List.ofFn y₂.2
        then maskWeight p D₁ * maskWeight p D₂ else 0)
  · calc ∑ y₁ : DelOut m, ∑ y₂ : DelOut n, ∑ D₁ : Fin m → Bool, ∑ D₂ : Fin n → Bool,
          (if concatOut y₁ y₂ = y ∧ applyMask x₁ D₁ = List.ofFn y₁.2 ∧ applyMask x₂ D₂ = List.ofFn y₂.2
           then maskWeight p D₁ * maskWeight p D₂ else 0)
        = ∑ y₁ : DelOut m, ∑ D₁ : Fin m → Bool, ∑ y₂ : DelOut n, ∑ D₂ : Fin n → Bool,
          (if concatOut y₁ y₂ = y ∧ applyMask x₁ D₁ = List.ofFn y₁.2 ∧ applyMask x₂ D₂ = List.ofFn y₂.2
           then maskWeight p D₁ * maskWeight p D₂ else 0) :=
          Finset.sum_congr rfl (fun y₁ _ => Finset.sum_comm)
      _ = ∑ D₁ : Fin m → Bool, ∑ y₁ : DelOut m, ∑ y₂ : DelOut n, ∑ D₂ : Fin n → Bool,
          (if concatOut y₁ y₂ = y ∧ applyMask x₁ D₁ = List.ofFn y₁.2 ∧ applyMask x₂ D₂ = List.ofFn y₂.2
           then maskWeight p D₁ * maskWeight p D₂ else 0) := Finset.sum_comm
      _ = ∑ D₁ : Fin m → Bool, ∑ y₁ : DelOut m, ∑ D₂ : Fin n → Bool, ∑ y₂ : DelOut n,
          (if concatOut y₁ y₂ = y ∧ applyMask x₁ D₁ = List.ofFn y₁.2 ∧ applyMask x₂ D₂ = List.ofFn y₂.2
           then maskWeight p D₁ * maskWeight p D₂ else 0) :=
          Finset.sum_congr rfl (fun D₁ _ => Finset.sum_congr rfl (fun y₁ _ => Finset.sum_comm))
      _ = ∑ D₁ : Fin m → Bool, ∑ D₂ : Fin n → Bool, ∑ y₁ : DelOut m, ∑ y₂ : DelOut n,
          (if concatOut y₁ y₂ = y ∧ applyMask x₁ D₁ = List.ofFn y₁.2 ∧ applyMask x₂ D₂ = List.ofFn y₂.2
           then maskWeight p D₁ * maskWeight p D₂ else 0) :=
          Finset.sum_congr rfl (fun D₁ _ => Finset.sum_comm)
  · refine Finset.sum_congr rfl (fun D₁ _ => Finset.sum_congr rfl (fun D₂ _ => ?_))
    rw [Finset.sum_eq_single (applyMaskOut x₁ D₁)]
    · rw [Finset.sum_eq_single (applyMaskOut x₂ D₂)]
      · simp only [ofFn_applyMaskOut, and_true, concatOut_eq_iff]
      · intro y₂ _ hy₂
        rw [if_neg]
        rintro ⟨_, _, h2⟩
        exact hy₂ ((applyMaskOut_eq_iff x₂ D₂ y₂).mpr h2).symm
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro y₁ _ hy₁
      refine Finset.sum_eq_zero (fun y₂ _ => ?_)
      rw [if_neg]
      rintro ⟨_, h1', _⟩
      exact hy₁ ((applyMaskOut_eq_iff x₁ D₁ y₁).mpr h1').symm
    · intro h; exact absurd (Finset.mem_univ _) h

lemma negPLogP_mul_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    negPLogP (a * b) = a * negPLogP b + b * negPLogP a := by
  by_cases ha0 : a = 0
  · subst ha0; simp [negPLogP]
  · by_cases hb0 : b = 0
    · subst hb0; simp [negPLogP]
    · have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hb' : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      have hab' : 0 < a * b := mul_pos ha' hb'
      simp only [negPLogP, not_le.mpr ha', not_le.mpr hb', not_le.mpr hab', ↓reduceIte,
        log2, Real.log_mul ha0 hb0]
      ring

/-- Helper: product of two DMCs `W₁ ⊗ W₂`. -/
def prodDMC {α₁ β₁ α₂ β₂ : Type*} [Fintype α₁] [Fintype β₁] [Fintype α₂] [Fintype β₂]
    (W₁ : DMC α₁ β₁) (W₂ : DMC α₂ β₂) : DMC (α₁ × α₂) (β₁ × β₂) where
  trans x y := W₁.trans x.1 y.1 * W₂.trans x.2 y.2
  nonneg x y := mul_nonneg (W₁.nonneg x.1 y.1) (W₂.nonneg x.2 y.2)
  sum_one x := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, W₂.sum_one, mul_one, W₁.sum_one]

/-- Mutual information over a product DMC is bounded by the sum of marginal mutual informations. -/
theorem prodDMC_mutualInfo_le {α₁ β₁ α₂ β₂ : Type*}
    [Fintype α₁] [Fintype β₁] [Fintype α₂] [Fintype β₂]
    (W₁ : DMC α₁ β₁) (W₂ : DMC α₂ β₂) (P : ProbDist (α₁ × α₂)) :
    (prodDMC W₁ W₂).mutualInfo P ≤ W₁.mutualInfo P.fst + W₂.mutualInfo P.snd := by
  rw [mutualInfo_eq_entropy_output_sub, mutualInfo_eq_entropy_output_sub,
      mutualInfo_eq_entropy_output_sub]
  -- H(Y₁, Y₂) ≤ H(Y₁) + H(Y₂) and H(Y₁, Y₂ | X₁, X₂) = H(Y₁ | X₁) + H(Y₂ | X₂)
  set J12 := (prodDMC W₁ W₂).joint P
  have hY_sub : shannonEntropy J12.snd ≤ shannonEntropy J12.snd.fst + shannonEntropy J12.snd.snd := by
    have hmi := mutualInfo_nonneg J12.snd
    unfold mutualInfo at hmi
    linarith
  have hY1 : J12.snd.fst = (W₁.joint P.fst).snd := by
    apply probDist_ext; intro y₁
    simp only [J12, ProbDist.fst, ProbDist.snd, DMC.joint, prodDMC]
    simp_rw [Fintype.sum_prod_type, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x₁ _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x₂ _ => ?_)
    rw [← Finset.mul_sum, ← Finset.mul_sum, W₂.sum_one, mul_one]
  have hY2 : J12.snd.snd = (W₂.joint P.snd).snd := by
    apply probDist_ext; intro y₂
    simp only [J12, ProbDist.snd, DMC.joint, prodDMC]
    simp_rw [Fintype.sum_prod_type, Finset.sum_mul]
    rw [Finset.sum_comm]
    trans (∑ x₁ : α₁, ∑ x₂ : α₂, P.pmf (x₁, x₂) * W₂.trans x₂ y₂)
    · refine Finset.sum_congr rfl (fun x₁ _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun x₂ _ => ?_)
      have hcomm : ∀ y₁, P.pmf (x₁, x₂) * (W₁.trans x₁ y₁ * W₂.trans x₂ y₂) =
          (P.pmf (x₁, x₂) * W₂.trans x₂ y₂) * W₁.trans x₁ y₁ := fun y₁ => by ring
      simp_rw [hcomm, ← Finset.mul_sum, W₁.sum_one, mul_one]
    · rw [Finset.sum_comm]
  have hcond :
      (∑ x : α₁ × α₂, P.pmf x * ∑ y : β₁ × β₂, negPLogP ((prodDMC W₁ W₂).trans x y)) =
      (∑ x₁ : α₁, P.fst.pmf x₁ * ∑ y₁ : β₁, negPLogP (W₁.trans x₁ y₁)) +
      (∑ x₂ : α₂, P.snd.pmf x₂ * ∑ y₂ : β₂, negPLogP (W₂.trans x₂ y₂)) := by
    have hrow : ∀ x : α₁ × α₂,
        ∑ y : β₁ × β₂, negPLogP ((prodDMC W₁ W₂).trans x y) =
        (∑ y₁ : β₁, negPLogP (W₁.trans x.1 y₁)) + (∑ y₂ : β₂, negPLogP (W₂.trans x.2 y₂)) := by
      intro x
      rw [Fintype.sum_prod_type]
      simp_rw [prodDMC, negPLogP_mul_nonneg (W₁.nonneg x.1 _) (W₂.nonneg x.2 _),
        Finset.sum_add_distrib]
      have h1 : ∀ y₁ : β₁, ∑ y₂ : β₂, W₁.trans x.1 y₁ * negPLogP (W₂.trans x.2 y₂) =
          W₁.trans x.1 y₁ * ∑ y₂ : β₂, negPLogP (W₂.trans x.2 y₂) :=
        fun y₁ => (Finset.mul_sum _ _ _).symm
      have h2 : ∀ y₁ : β₁, ∑ y₂ : β₂, W₂.trans x.2 y₂ * negPLogP (W₁.trans x.1 y₁) =
          negPLogP (W₁.trans x.1 y₁) := by
        intro y₁
        rw [← Finset.sum_mul, W₂.sum_one, one_mul]
      simp_rw [h1, h2]
      rw [← Finset.sum_mul, W₁.sum_one, one_mul, add_comm]
    simp_rw [hrow, mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Fintype.sum_prod_type]
      simp_rw [← Finset.sum_mul, ProbDist.fst]
    · rw [Fintype.sum_prod_type_right]
      simp_rw [← Finset.sum_mul, ProbDist.snd]
  rw [hY1, hY2] at hY_sub
  linarith

/-- Subadditivity of finite-block binary deletion capacity: `J_{m+n}(p) ≤ J_m(p) + J_n(p)`. -/
theorem J_add_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m n : ℕ) :
    J (m + n) p ≤ J m p + J n p := by
  unfold J binaryDeletionMaxMI
  refine csSup_le ⟨_, ProbDist.uniform, rfl⟩ ?_
  rintro _ ⟨P, rfl⟩
  rw [← deletionDMC_mutualInfo_eq p hp0 hp1 (m + n) P]
  let P' : ProbDist (Word m × Word n) := P.map (splitWordEquiv m n)
  let W₁ := deletionDMC p hp0 hp1 m
  let W₂ := deletionDMC p hp0 hp1 n
  -- Joint distribution of (X, (Y₁, Y₂)) via splitWordEquiv and prodDMC
  let Q := (prodDMC W₁ W₂).joint P'
  -- Map (Y₁, Y₂) ↦ concatOut Y₁ Y₂ gives the joint distribution of ((X₁, X₂), Y)
  have hdp : mutualInfo (Q.map (fun xy => (xy.1, concatOut xy.2.1 xy.2.2))) ≤ mutualInfo Q := by
    convert mutualInfo_map_right_le Q (fun y => concatOut y.1 y.2) using 2
    apply probDist_ext; intro b; rfl
  have hQ_eq : mutualInfo (Q.map (fun xy => (xy.1, concatOut xy.2.1 xy.2.2))) =
      (deletionDMC p hp0 hp1 (m + n)).mutualInfo P := by
    let e := (splitWordEquiv m n).prodCongr (Equiv.refl (DelOut (m + n)))
    have hmap : ((deletionDMC p hp0 hp1 (m + n)).joint P).map e =
        Q.map (fun xy => (xy.1, concatOut xy.2.1 xy.2.2)) := by
      apply probDist_ext; rintro ⟨⟨x₁, x₂⟩, y⟩
      simp only [ProbDist.map, Q, P', DMC.joint, prodDMC, deletionDMC, e,
        Equiv.prodCongr_apply]
      rw [Fintype.sum_prod_type]
      have hLHS :
          ∑ x : Word (m + n), ∑ y' : DelOut (m + n),
            (if Prod.map ⇑(splitWordEquiv m n) ⇑(Equiv.refl (DelOut (m + n))) (x, y') = ((x₁, x₂), y)
             then P.pmf x * deletionProb (1 - p) (List.ofFn x) (List.ofFn y'.2) else 0) =
          P.pmf (Fin.append x₁ x₂) *
            deletionProb (1 - p) (List.ofFn (Fin.append x₁ x₂)) (List.ofFn y.2) := by
        rw [Finset.sum_eq_single (Fin.append x₁ x₂)]
        · rw [Finset.sum_eq_single y]
          · have hrinv : splitWordEquiv m n (Fin.append x₁ x₂) = (x₁, x₂) :=
              (splitWordEquiv m n).right_inv (x₁, x₂)
            simp [hrinv]
          · intro y' _ hy'; simp [hy']
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro x _ hx
          refine Finset.sum_eq_zero (fun y' _ => ?_)
          rw [if_neg]
          intro h
          apply hx
          have h1 : splitWordEquiv m n x = (x₁, x₂) := by
            simpa using congrArg Prod.fst h
          have h2 : x = (splitWordEquiv m n).symm (x₁, x₂) :=
            (splitWordEquiv m n).left_inv x ▸ congrArg (splitWordEquiv m n).symm h1
          exact h2
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hLHS, deletionProb_append p x₁ x₂ y, Finset.mul_sum]
      symm
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (x₁, x₂)]
      · rw [Fintype.sum_prod_type]
        have hP' : (∑ a : Word (m + n), if splitWordEquiv m n a = (x₁, x₂) then P.pmf a else 0) =
            P.pmf (Fin.append x₁ x₂) := by
          rw [Finset.sum_eq_single (Fin.append x₁ x₂)]
          · have hrinv : splitWordEquiv m n (Fin.append x₁ x₂) = (x₁, x₂) :=
              (splitWordEquiv m n).right_inv (x₁, x₂)
            simp [hrinv]
          · intro a _ ha
            rw [if_neg]
            intro h
            apply ha
            have h2 : a = (splitWordEquiv m n).symm (x₁, x₂) :=
              (splitWordEquiv m n).left_inv a ▸ congrArg (splitWordEquiv m n).symm h
            exact h2
          · intro h; exact absurd (Finset.mem_univ _) h
        refine Finset.sum_congr rfl (fun y₁ _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun y₂ _ => ?_)
        dsimp only [W₁, W₂, deletionDMC]
        by_cases hc : concatOut y₁ y₂ = y
        · simp only [hc, ↓reduceIte]
          congr 1
          convert hP'
        · simp [hc]
      · intro x' _ hx'
        refine Finset.sum_eq_zero (fun y' _ => ?_)
        rw [if_neg]
        intro h
        exact hx' (congrArg Prod.fst h)
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [← hmap]
    -- Mutual information is invariant under bijections on the first coordinate
    unfold DMC.mutualInfo mutualInfo
    have hH : shannonEntropy (((deletionDMC p hp0 hp1 (m + n)).joint P).map e) =
        shannonEntropy ((deletionDMC p hp0 hp1 (m + n)).joint P) := by
      unfold shannonEntropy
      symm
      refine Fintype.sum_equiv e _ _ (fun z => ?_)
      congr 1
      simp only [ProbDist.map]
      rw [Finset.sum_eq_single z]
      · simp
      · intro a _ ha; rw [if_neg (fun h => ha (e.injective h))]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hHfst : shannonEntropy ((((deletionDMC p hp0 hp1 (m + n)).joint P).map e).fst) =
        shannonEntropy ((deletionDMC p hp0 hp1 (m + n)).joint P).fst := by
      have hfst_eq : ((((deletionDMC p hp0 hp1 (m + n)).joint P).map e).fst) =
          (((deletionDMC p hp0 hp1 (m + n)).joint P).fst).map (splitWordEquiv m n) := by
        apply probDist_ext; intro x'
        simp only [ProbDist.fst, ProbDist.map, e, Equiv.prodCongr_apply, Prod.map_apply,
          Equiv.refl_apply]
        rw [Finset.sum_comm]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        by_cases hx : splitWordEquiv m n x = x'
        · subst hx
          simp only [↓reduceIte]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun y _ => ?_)
          rw [Finset.sum_eq_single y]
          · simp
          · intro y' _ hy'; simp [hy']
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp [hx]
      rw [hfst_eq]
      unfold shannonEntropy
      symm
      refine Fintype.sum_equiv (splitWordEquiv m n) _ _ (fun x => ?_)
      congr 1
      simp only [ProbDist.map]
      rw [Finset.sum_eq_single x]
      · simp
      · intro a _ ha; rw [if_neg (fun h => ha ((splitWordEquiv m n).injective h))]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hHsnd : ((((deletionDMC p hp0 hp1 (m + n)).joint P).map e).snd) =
        ((deletionDMC p hp0 hp1 (m + n)).joint P).snd := by
      apply probDist_ext; intro y
      simp only [ProbDist.snd, ProbDist.map, e, Equiv.prodCongr_apply, Prod.map_apply,
        Equiv.refl_apply]
      rw [Finset.sum_comm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single (splitWordEquiv m n x)]
      · rw [Finset.sum_eq_single y]
        · simp
        · intro y' _ hy'; simp [hy']
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x' _ hx'
        refine Finset.sum_eq_zero (fun y' _ => ?_)
        rw [if_neg]
        intro h; exact hx' (congrArg Prod.fst h).symm
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hH, hHfst, hHsnd]
  calc (deletionDMC p hp0 hp1 (m + n)).mutualInfo P
      = mutualInfo (Q.map (fun xy => (xy.1, concatOut xy.2.1 xy.2.2))) := hQ_eq.symm
    _ ≤ mutualInfo Q := hdp
    _ ≤ W₁.mutualInfo P'.fst + W₂.mutualInfo P'.snd := prodDMC_mutualInfo_le W₁ W₂ P'
    _ = deletionChannelMI (1 - p) m P'.fst + deletionChannelMI (1 - p) n P'.snd := by
        rw [deletionDMC_mutualInfo_eq, deletionDMC_mutualInfo_eq]
    _ ≤ J m p + J n p := add_le_add (deletionChannelMI_le_J hp0 hp1 m P'.fst)
        (deletionChannelMI_le_J hp0 hp1 n P'.snd)

/-- Fekete's lemma: `J_n(p) / n → F(p)` as `n → ∞`. -/
theorem tendsto_J_div_F {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Tendsto (fun n : ℕ => J n p / (n : ℝ)) atTop (𝓝 (F p)) := by
  have hsub : ∀ m n : ℕ, 0 < m → 0 < n → J (m + n) p ≤ J m p + J n p :=
    fun m n _ _ => J_add_le hp0 hp1 m n
  have hbdd : ∃ c : ℝ, ∀ n : ℕ, 0 < n → c * (n : ℝ) ≤ J n p :=
    ⟨0, fun n _ => by linarith [J_nonneg n p]⟩
  exact fekete_subadditive_tendsto hsub hbdd

end InfoTheory.PaperProofs.DeletionChannelCapacityBounds
