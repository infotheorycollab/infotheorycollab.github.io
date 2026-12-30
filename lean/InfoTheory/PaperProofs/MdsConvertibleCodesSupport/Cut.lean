module
public import InfoTheory.PaperProofs.MdsConvertibleCodesSupport.Promotion
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.GCD.Basic

@[expose] public section
noncomputable section

/-! Fixed-length cuts using information sets of the initial code. -/
namespace InfoTheory.PaperProofs.MdsConvertibleCodes
open Finset

variable {N J : Type} [Fintype N] [DecidableEq N] [Fintype J] [DecidableEq J]
  {q a k r f : ℕ}

/-- A node is an arbitrary vector of field symbols, with a fixed alphabet numbering. -/
abbrev Word (q a : ℕ) := Fin a → Fin q

structure Storage (N : Type) [Fintype N] (q a k r : ℕ) where
  alphabet : 1 < q
  packet : 0 < a
  size : Fintype.card N = k + r
  enc : (Fin k → Word q a) → N → Word q a
  mds : ∀ (S : Finset N), S.card = k → ∀ x y, (∀ i ∈ S, enc x i = enc y i) → x = y
  len : N → ℕ
  bound : ∀ i, len i ≤ a
  send : ∀ i, Word q a → Word q (len i)

namespace Storage

variable (C : Storage N q a k r)

def msg (x : Fin k → Word q a) (i : N) := C.send i (C.enc x i)

def rate (i : N) : ℝ := (C.len i : ℝ) / a

omit [DecidableEq N] in
theorem rate_box (i : N) : C.rate i ∈ Set.Icc (0 : ℝ) 1 := by
  have ha : 0 < (a : ℝ) := by exact_mod_cast C.packet
  exact ⟨div_nonneg (Nat.cast_nonneg _) ha.le, (div_le_one ha).mpr
    (Nat.cast_le.mpr (C.bound i))⟩

/-- Fix all nodes outside D. If those fixed nodes together with R are
an information set, arbitrary R values can still be transmitted. -/
theorem cut (D R : Finset N) (hsub : R ⊆ D) (hcard : D.card = R.card + r)
    (hdec : ∀ x y, (∀ i ∉ D, C.enc x i = C.enc y i) →
      (∀ i, C.msg x i = C.msg y i) → ∀ i ∈ R, C.enc x i = C.enc y i) :
    (R.card : ℝ) ≤ ∑ i ∈ D, C.rate i := by
  let S := Dᶜ ∪ R
  have hd : Disjoint Dᶜ R := disjoint_left.mpr fun i hi hi' => mem_compl.mp hi (hsub hi')
  have hs : S.card = k := by
    unfold S
    rw [card_union_of_disjoint hd, card_compl, C.size]
    have := card_le_univ D
    rw [C.size] at this
    omega
  let E : (Fin k → Word q a) → S → Word q a := fun x i => C.enc x i.val
  have he : Function.Bijective E := by
    refine (Fintype.bijective_iff_injective_and_card E).mpr ⟨?_, ?_⟩
    · exact fun x y h => C.mds S hs x y fun i hi => congrFun h ⟨i, hi⟩
    · simp [hs]
  let z : Word q a := fun _ => ⟨0, Nat.lt_trans Nat.zero_lt_one C.alphabet⟩
  let signal (w : R → Word q a) (i : S) := if h : i.val ∈ R then w ⟨i.val, h⟩ else z
  choose X hX using (fun w => he.2 (signal w))
  have fixed (w w' : R → Word q a) (i : N) (hi : i ∉ D) :
      C.enc (X w) i = C.enc (X w') i := by
    let t : S := ⟨i, mem_union_left _ (mem_compl.mpr hi)⟩
    change E (X w) t = E (X w') t
    rw [hX, hX]
    simp [signal, t, show i ∉ R from fun h => hi (hsub h)]
  let F : (R → Word q a) → ((i : D) → Word q (C.len i.val)) :=
    fun w i => C.msg (X w) i.val
  have hinj : Function.Injective F := by
    intro w w' hh
    have hagree (i : N) : C.msg (X w) i = C.msg (X w') i := by
      by_cases hi : i ∈ D
      · exact congrFun hh ⟨i, hi⟩
      · unfold msg; rw [fixed w w' i hi]
    funext i
    let t : S := ⟨i.val, mem_union_right _ i.property⟩
    have h : E (X w) t = E (X w') t := hdec _ _ (fixed w w') hagree i i.property
    rw [hX, hX] at h
    simpa [t, signal] using h
  have h := Fintype.card_le_of_injective F hinj
  conv_rhs at h => rw [Fintype.card_pi]
  simp only [Word, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, ← pow_mul,
    prod_pow_eq_pow_sum, sum_coe_sort] at h
  have hn := (Nat.pow_le_pow_iff_right C.alphabet).mp h
  have ha : 0 < (a : ℝ) := Nat.cast_pos.mpr C.packet
  unfold rate
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul, ← div_eq_mul_inv, le_div_iff₀ ha, mul_comm]
  exact_mod_cast hn

end Storage

/-- A first counting argument on the larger side of a pair of stripes.
The common matched values factor through the p shared inputs. The MDS
property on the larger side makes the first p+1 values jointly onto. -/
theorem matching_bound {p u : ℕ} (hq : 1 < q) (ha : 0 < a)
    (g : (Fin p → Word q a) → Fin u → Word q a)
    (onto : ∀ (e : Fin (p+1) ↪ Fin u), Function.Surjective
      (fun x i => g x (e i))) : u ≤ p := by
  by_contra! h
  let e : Fin (p+1) ↪ Fin u := Fin.castLEEmb h
  have hh := Fintype.card_le_of_surjective _ (onto e)
  simp only [Word, Fintype.card_fun, Fintype.card_fin, ← pow_mul] at hh
  have := (Nat.pow_le_pow_iff_right hq).mp hh
  rw [Nat.mul_succ] at this
  omega

end InfoTheory.PaperProofs.MdsConvertibleCodes

namespace InfoTheory.PaperProofs.MdsConvertibleCodes
open Finset

variable {N : Type} [DecidableEq N]

def mean (g : N → ℝ) (s : Finset N) := (∑ i ∈ s, g i) / s.card

omit [DecidableEq N] in
theorem mean_mul (g : N → ℝ) (s : Finset N) :
    (s.card : ℝ) * mean g s = ∑ i ∈ s, g i := by
  rcases s.eq_empty_or_nonempty with hs | hs
  · simp [hs]
  exact mul_div_cancel₀ _ (Nat.cast_pos.mpr (card_pos.mpr hs) : 0 < (s.card : ℝ)).ne'

omit [DecidableEq N] in
theorem mean_box {g : N → ℝ} (hg : ∀ i, g i ∈ Set.Icc (0 : ℝ) 1) (s : Finset N) :
    mean g s ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨div_nonneg (sum_nonneg fun i _ => (hg i).1) (Nat.cast_nonneg _), ?_⟩
  rcases s.eq_empty_or_nonempty with hs | hs
  · simp [mean, hs]
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (card_pos.mpr hs) : 0 < (s.card : ℝ))
  rw [mean_mul, mul_one]
  simpa using (sum_le_sum (s := s) fun i _ => (hg i).2)

private theorem select_aux (g : N → ℝ) (b : ℝ) (n : ℕ) (s : Finset N) (hn : n ≤ s.card)
    (hb : (s.card : ℝ) * b ≤ ∑ i ∈ s, g i) :
    ∃ t ⊆ s, t.card = n ∧ (n : ℝ) * b ≤ ∑ i ∈ t, g i := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases hn.eq_or_lt with he | hl
    · exact ⟨s, Subset.rfl, he.symm, by rw [he]; exact hb⟩
    obtain ⟨j, hj, hmin⟩ := exists_min_image s g (card_pos.mp ((Nat.zero_le n).trans_lt hl))
    have hle : (s.card : ℝ) * g j ≤ ∑ i ∈ s, g i := by
      simpa using sum_le_sum hmin
    have hcard : ((s.erase j).card : ℝ) + 1 = s.card := by
      exact_mod_cast card_erase_add_one hj
    have hsum := sum_erase_add s g hj
    have hnew : ((s.erase j).card : ℝ) * b ≤ ∑ i ∈ s.erase j, g i := by
      rcases le_total (g j) b with h | h
      · linarith only [hb, hsum, h, congrArg (· * b) hcard]
      have hm := mul_le_mul_of_nonneg_left h
        (Nat.cast_nonneg (s.erase j).card : 0 ≤ ((s.erase j).card : ℝ))
      linarith only [hle, hsum, hm, congrArg (· * g j) hcard]
    obtain ⟨t, ht, ht', hcost⟩ := ih _ (erase_ssubset hj)
      (by rw [card_erase_of_mem hj]; omega) hnew
    exact ⟨t, ht.trans (erase_subset j s), ht', hcost⟩

theorem select (g : N → ℝ) (s : Finset N) (n : ℕ) (hn : n ≤ s.card) :
    ∃ t ⊆ s, t.card = n ∧ (n : ℝ) * mean g s ≤ ∑ i ∈ t, g i :=
  select_aux g _ n s hn (mean_mul g s).le

namespace Storage
variable [Fintype N] {q a k r : ℕ} (C : Storage N q a k r)

def loss (i : N) : ℝ := 1 - C.rate i

omit [DecidableEq N] in
theorem loss_box (i : N) : C.loss i ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr (C.rate_box i).2, sub_le_self _ (C.rate_box i).1⟩

theorem loss_cut (D R : Finset N) (hsub : R ⊆ D) (hcard : D.card = R.card + r)
    (hdec : ∀ x y, (∀ i ∉ D, C.enc x i = C.enc y i) →
      (∀ i, C.msg x i = C.msg y i) → ∀ i ∈ R, C.enc x i = C.enc y i) :
    (∑ i ∈ D, C.loss i) ≤ r := by
  have := C.cut D R hsub hcard hdec
  simp only [loss, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, hcard, Nat.cast_add]
  linarith

end Storage
end InfoTheory.PaperProofs.MdsConvertibleCodes

/-! Freeze all other stripes. A row records the induced initial code,
the partition of its nodes, and the residual final code in each column.
There are no linearity, systematicity or symmetry assumptions. -/

namespace InfoTheory.PaperProofs.MdsConvertibleCodes
open Finset

variable {N J : Type} [Fintype N] [DecidableEq N] [Fintype J] [DecidableEq J]
  {q a k r f : ℕ} {p u : J → ℕ}

structure Row (N : Type) [Fintype N] [DecidableEq N] (q a k r f : ℕ) (p u : J → ℕ)
    extends Storage N q a k r where
  total : ∑ j, p j = k
  v : Finset N
  g : J → Finset N
  gc : ∀ j, (g j).card = u j
  apart : ∀ j, Disjoint v (g j)
  sep : Pairwise (Function.onFun Disjoint g)
  cover : v ∪ univ.biUnion g = univ
  -- The matched nodes factor through the shared input; either encoder
  -- supplies arbitrary values on p+1 nodes when its dimension exceeds p.
  idx : ∀ j, Fin (u j) ≃ ↥(g j)
  common : ∀ j, (Fin (p j) → Word q a) → Fin (u j) → Word q a
  onto : ∀ j (e : Fin (p j + 1) ↪ Fin (u j)), Function.Surjective
    (fun x i => common j x (e i))
  shared : ∀ j, (Fin k → Word q a) → Fin (p j) → Word q a
  factor : ∀ j x i, enc x (idx j i) = common j (shared j x) i
  partition : ∀ x y, (∀ j, shared j x = shared j y) → x = y
  -- Unmatched final nodes. Other matches in the column are constants.
  w : J → ℕ
  out : ∀ j, (Fin k → Word q a) → Fin (w j) → Word q a
  convert : ∀ x y, (∀ i, toStorage.msg x i = toStorage.msg y i) →
    ∀ j, out j x = out j y
  final_mds : ∀ j x y (O : Finset N), O.card ≤ f → out j x = out j y →
    (∀ i ∈ g j, i ∉ O → enc x i = enc y i) → shared j x = shared j y

namespace Row
variable (C : Row N q a k r f p u)

include C in
omit [DecidableEq J] in
theorem sub (j : J) : u j ≤ p j :=
  matching_bound C.alphabet C.packet (C.common j) (C.onto j)

omit [DecidableEq J] in
theorem pair {B : J → Finset N} (hb : ∀ j, B j ⊆ C.g j) (T : Finset J) :
    (↑T : Set J).PairwiseDisjoint B :=
  fun i _ j _ h => (C.sep h).mono (hb i) (hb j)

omit [DecidableEq J] in
theorem apart_union {B : J → Finset N} (hb : ∀ j, B j ⊆ C.g j)
    {A : Finset N} (ha : A ⊆ C.v) : Disjoint A (univ.biUnion B) := by
  refine disjoint_left.mpr fun i hi h => ?_
  obtain ⟨j, _, hj⟩ := mem_biUnion.mp h
  exact disjoint_left.mp (C.apart j) (ha hi) (hb j hj)

omit [DecidableEq J] in
theorem vc : (C.v.card : ℝ) = (r : ℝ) + retired p u := by
  have h := congrArg Finset.card C.cover
  have subg (j : J) : C.g j ⊆ C.g j := Subset.rfl
  rw [card_union_of_disjoint (C.apart_union subg Subset.rfl),
    card_biUnion (C.pair subg _), card_univ, C.size] at h
  simp only [C.gc] at h
  have h' : (C.v.card : ℝ) + (∑ j, (u j : ℝ)) = k + (r : ℝ) := by exact_mod_cast h
  unfold retired
  rw [sum_sub_distrib, ← Nat.cast_sum, C.total]
  linarith

omit [DecidableEq J] in
theorem vr : r ≤ C.v.card := by
  have h : (r : ℝ) ≤ C.v.card := by
    rw [C.vc]
    exact le_add_of_nonneg_right (retired_nonneg C.sub)
  exact_mod_cast h

omit [DecidableEq J] in
theorem local_decode (A : Finset N) (ha : A ⊆ C.v) (B : J → Finset N)
    (hb : ∀ j, B j ⊆ C.g j) (x y : Fin k → Word q a)
    (hfix : ∀ i ∉ A ∪ univ.biUnion B, C.enc x i = C.enc y i)
    (hsend : ∀ i, C.toStorage.msg x i = C.toStorage.msg y i)
    (j : J) (hj : (B j).card ≤ f) : C.shared j x = C.shared j y := by
  apply C.final_mds j x y (B j) hj (C.convert x y hsend j)
  intro i hi hnot
  apply hfix
  intro hm
  rcases mem_union.mp hm with h | h
  · exact disjoint_left.mp (C.apart j) (ha h) hi
  obtain ⟨l, _, hl⟩ := mem_biUnion.mp h
  by_cases he : l = j
  · subst l; exact hnot hl
  exact disjoint_left.mp (C.sep he) (hb l hl) hi

theorem node_cut (A : Finset N) (ha : A ⊆ C.v) (B : J → Finset N)
    (hb : ∀ j, B j ⊆ C.g j) (T : Finset J)
    (hgood : ∀ j ∈ Tᶜ, (B j).card ≤ f)
    (hsize : (T = ∅ ∧ r ≤ A.card) ∨ A.card + (∑ j ∈ T, (B j).card) = r) :
    (∑ i ∈ A, C.loss i) + (∑ j, ∑ i ∈ B j, C.loss i) ≤ r := by
  let D := A ∪ univ.biUnion B
  rw [← sum_biUnion (C.pair hb univ), ← sum_union (C.apart_union hb ha)]
  have hd : D.card = A.card + ∑ j, (B j).card := by
    unfold D; rw [card_union_of_disjoint (C.apart_union hb ha),
      card_biUnion (C.pair hb _)]
  rcases hsize with ⟨rfl, hA⟩ | hA
  · obtain ⟨R, hR, hc⟩ := exists_subset_card_eq (s := D) (Nat.sub_le D.card r)
    apply C.toStorage.loss_cut D R hR (by omega)
    intro x y hfix hsend
    have he := C.partition x y fun j =>
      C.local_decode A ha B hb x y hfix hsend j (hgood j (by simp))
    rw [he]; simp
  · let R := Tᶜ.biUnion B
    have hR : R ⊆ D := by
      intro i hi
      obtain ⟨j, _, hj⟩ := mem_biUnion.mp hi
      exact mem_union_right _ (mem_biUnion.mpr ⟨j, mem_univ j, hj⟩)
    have hc : D.card = R.card + r := by
      unfold R
      rw [hd, card_biUnion (C.pair hb _),
        ← sum_add_sum_compl T (fun j => (B j).card)]
      omega
    apply C.toStorage.loss_cut D R hR hc
    intro x y hfix hsend i hi
    obtain ⟨j, hj, hij⟩ := mem_biUnion.mp hi
    have he := C.local_decode A ha B hb x y hfix hsend j (hgood j hj)
    obtain ⟨l, hl⟩ := (C.idx j).surjective ⟨i, hb j hij⟩
    have hval : (C.idx j l).val = i := congrArg Subtype.val hl
    rw [← hval, C.factor, C.factor, he]

end Row
end InfoTheory.PaperProofs.MdsConvertibleCodes

namespace InfoTheory.PaperProofs.MdsConvertibleCodes
open Finset

variable {N J : Type} [Fintype N] [DecidableEq N] [Fintype J] [DecidableEq J]
  {q a k r f : ℕ} {p u : J → ℕ}

namespace Row
variable (C : Row N q a k r f p u)

/-- Empty groups have download zero, deficit one. -/
def deficit (S : Finset N) : ℝ := 1 - mean C.toStorage.rate S

omit [DecidableEq J] in
theorem deficit_box (S : Finset N) : C.deficit S ∈ Set.Icc (0 : ℝ) 1 := by
  have h := mean_box C.toStorage.rate_box S
  exact ⟨sub_nonneg.mpr h.2, sub_le_self _ h.1⟩

omit [DecidableEq J] in
theorem weight (S : Finset N) : (S.card : ℝ) * C.deficit S = ∑ i ∈ S, C.loss i := by
  simp [deficit, mul_sub, mean_mul, Storage.loss, sum_sub_distrib]

omit [DecidableEq J] in
theorem take (S : Finset N) (n : ℕ) (hn : n ≤ S.card) :
    ∃ A ⊆ S, A.card = n ∧ (n : ℝ) * C.deficit S ≤ ∑ i ∈ A, C.loss i := by
  obtain ⟨A, hA, he, hsum⟩ := select C.toStorage.loss S n hn
  refine ⟨A, hA, he, ?_⟩
  by_cases h : S.card = 0
  · have : n = 0 := by omega
    simpa [this] using hsum
  have hw := (C.weight S).trans (mean_mul C.toStorage.loss S).symm
  rwa [mul_left_cancel₀ (Nat.cast_ne_zero.mpr h : (S.card : ℝ) ≠ 0) hw]

theorem averaged (n : ℕ) (hn : n ≤ C.v.card) (b : J → ℕ) (hb : ∀ j, b j ≤ u j)
    (T : Finset J) (hgood : ∀ j ∈ Tᶜ, b j ≤ f)
    (hsize : (T = ∅ ∧ r ≤ n) ∨ n + (∑ j ∈ T, b j) = r) :
    (n : ℝ) * C.deficit C.v + (∑ j, (b j : ℝ) * C.deficit (C.g j)) ≤ r := by
  obtain ⟨A, hA, he, hsum⟩ := C.take C.v n hn
  choose B hB hcard hcost using
    (fun j => C.take (C.g j) (b j) (by rw [C.gc]; exact hb j))
  refine (add_le_add hsum (sum_le_sum fun j _ => hcost j)).trans
    (C.node_cut A hA B hB T ?_ ?_)
  · simpa only [hcard] using hgood
  · simpa only [he, hcard] using hsize

/-- Both cut families, with the actual per-group average downloads. -/
theorem feasible : Feasible r f p u (C.deficit C.v) (fun j => C.deficit (C.g j)) := by
  refine ⟨C.sub, C.deficit_box C.v, fun j => C.deficit_box _, ?_, ?_⟩
  · rw [← C.vc]
    exact C.averaged _ le_rfl (fun j => min (u j) f) (fun j => min_le_left _ _)
      ∅ (fun j _ => min_le_right _ _) (Or.inl ⟨rfl, C.vr⟩)
  intro T c hc hs
  let b (j : J) := if j ∈ T then c j else min (u j) f
  have hb (j : J) : b j ≤ u j := by
    unfold b
    split
    · exact hc j ‹_›
    · exact min_le_left _ _
  have hT (j : J) (hj : j ∈ T) : b j = c j := ite_eq_left hj
  have hC (j : J) (hj : j ∈ Tᶜ) : b j = min (u j) f := ite_eq_right (mem_compl.mp hj)
  have h := C.averaged (r - ∑ j ∈ T, c j) ((Nat.sub_le _ _).trans C.vr) b hb T
    (fun j hj => (hC j hj).trans_le (min_le_right _ _))
    (Or.inr (by rw [sum_congr rfl hT, Nat.sub_add_cancel hs]))
  rw [← sum_add_sum_compl T (fun j => (b j : ℝ) * C.deficit (C.g j)),
    sum_congr rfl (fun j hj => congrArg (fun t : ℕ => (t : ℝ) * C.deficit (C.g j)) (hT j hj)),
    sum_congr rfl (fun j hj => congrArg (fun t : ℕ => (t : ℝ) * C.deficit (C.g j)) (hC j hj)),
    Nat.cast_sub hs, Nat.cast_sum] at h
  simp only [mul_sub, sum_sub_distrib, ← sum_mul]
  linarith only [h]

omit [DecidableEq J] in
theorem cost :
    readCost r p u (C.deficit C.v) (fun j => C.deficit (C.g j)) = ∑ i, C.rate i := by
  have subg (j : J) : C.g j ⊆ C.g j := Subset.rfl
  unfold readCost
  rw [← C.vc, ← C.cover, sum_union (C.apart_union subg Subset.rfl),
    sum_biUnion (C.pair subg univ)]
  simp only [deficit, sub_sub_cancel, mean_mul]
  exact congrArg (_ + ·) (sum_congr rfl fun j _ => by rw [← C.gc j, mean_mul])

theorem master : rLP r f p u ≤ ∑ i, C.rate i := (lp_le C.feasible).trans_eq C.cost

end Row
end InfoTheory.PaperProofs.MdsConvertibleCodes

namespace InfoTheory.PaperProofs.MdsConvertibleCodes
open Finset

variable {I J N : Type} [Fintype I] [Fintype J] [DecidableEq J] [Fintype N] [DecidableEq N]
  {q a k l r f : ℕ} {p u : J → ℕ} {P U : I → J → ℕ}

theorem basic_lp {d : ℝ} {h : J → ℝ} (F : Feasible r f p u d h) :
    (∑ j, ((p j : ℝ) - ↑(u j - f))) ≤ readCost r p u d h ∧
    (∑ j, (min (p j) f : ℕ) : ℕ) ≤ (∑ j, ((p j : ℝ) - ↑(u j - f))) := by
  constructor
  · have haux (j : J) : (p j : ℝ) - ↑(u j - f) ≤
        ((p j : ℝ) - u j) + (min (u j) f : ℕ) * h j + (u j : ℝ) * (1 - h j) := by
      have he : ((u j - f : ℕ) : ℝ) + ↑(min (u j) f) = u j := by
        exact_mod_cast (show u j - f + min (u j) f = u j by omega)
      have hl : ((min (u j) f : ℕ) : ℝ) ≤ u j := Nat.cast_le.mpr (min_le_left _ _)
      linarith only [he, mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr (F.box j).2)]
    have hsum := sum_le_sum (s := univ) (fun j _ => haux j)
    rw [sum_add_distrib, sum_add_distrib] at hsum
    have hc := F.c0
    unfold readCost retired at *
    linarith only [hsum, hc]
  · rw [Nat.cast_sum]
    refine sum_le_sum fun j _ => le_sub_iff_add_le.mpr ?_
    have := F.sub j
    exact_mod_cast (show min (p j) f + (u j - f) ≤ p j by omega)

def Valid (k l : ℕ) (P : I → J → ℕ) :=
  (∀ i, ∑ j, P i j = k) ∧ (∀ j, ∑ i, P i j = l)

def stableRead (r f : ℕ) (P : I → J → ℕ) := ∑ i, rLP r f (P i) (P i)

theorem partition_min (r f : ℕ) (hp : Valid k l P) :
    ∃ Q : I → J → ℕ, Valid k l Q ∧
      ∀ W : I → J → ℕ, Valid k l W → stableRead r f Q ≤ stableRead r f W := by
  classical
  let matrices := I → J → Fin (k+1)
  let expand (M : matrices) := fun i j => (M i j).val
  let pack (W : I → J → ℕ) (hw : Valid k l W) : matrices := fun i j =>
    ⟨W i j, Nat.lt_succ_of_le ((single_le_sum (fun x _ => Nat.zero_le (W i x))
      (mem_univ j)).trans_eq (hw.1 i))⟩
  let S := univ.filter fun M => Valid k l (expand M)
  have hS : S.Nonempty := ⟨pack P hp, mem_filter.mpr ⟨mem_univ _, hp⟩⟩
  obtain ⟨M, hM, hb⟩ := exists_min_image S (fun A => stableRead r f (expand A)) hS
  exact ⟨expand M, (mem_filter.mp hM).2, fun W hw =>
    hb (pack W hw) (mem_filter.mpr ⟨mem_univ _, hw⟩)⟩

def writeCost (l f : ℕ) (U : I → J → ℕ) : ℝ :=
  (Fintype.card J : ℝ) * ((l : ℝ) + f) - ∑ i, ∑ j, (U i j : ℝ)

omit [DecidableEq J] in
theorem write_eq (hp : Valid k l P) (f : ℕ) (U : I → J → ℕ) :
    writeCost l f U = (Fintype.card J : ℝ) * f + ∑ i, retired (P i) (U i) := by
  have he : (∑ i, ∑ j, (P i j : ℝ)) = (Fintype.card J : ℝ) * l := by
    rw [sum_comm]
    simp only [← Nat.cast_sum, hp.2, sum_const, card_univ, nsmul_eq_mul, Nat.cast_mul, Nat.cast_id]
  unfold writeCost retired
  simp only [sum_sub_distrib, he]
  ring

variable (C : ∀ i, Row N q a k r f (P i) (U i))

def readTotal := ∑ i, ∑ v, (C i).rate v

theorem master_converse : (∑ i, rLP r f (P i) (U i)) ≤ readTotal C :=
  sum_le_sum fun i _ => (C i).master

theorem basic_cut :
    (∀ i j, U i j ≤ P i j) ∧
    (∑ i, ∑ j, ((P i j : ℝ) - ↑(U i j - f))) ≤ readTotal C ∧
    (∑ i, ∑ j, min (P i j) f : ℕ) ≤
      (∑ i, ∑ j, ((P i j : ℝ) - ↑(U i j - f))) := by
  refine ⟨fun i => (C i).sub, sum_le_sum fun i _ =>
    (basic_lp (C i).feasible).1.trans_eq (C i).cost, ?_⟩
  rw [Nat.cast_sum]
  exact sum_le_sum fun i _ => (basic_lp (C i).feasible).2

theorem stability_total (cols : ∀ j, ∑ i, P i j = l) :
    (Fintype.card J : ℝ) * f + stableRead r f P ≤ readTotal C + writeCost l f U ∧
    ∃ Q : I → J → ℕ, Valid k l Q ∧ stableRead r f Q ≤ stableRead r f P ∧
      ∀ W : I → J → ℕ, Valid k l W → stableRead r f Q ≤ stableRead r f W := by
  have hp : Valid k l P := ⟨fun i => (C i).total, cols⟩
  obtain ⟨Q, hQ, hmin⟩ := partition_min r f hp
  exact ⟨total_bound r f P U (fun i => (C i).sub) _ _ (master_converse C) (write_eq hp f U),
    Q, hQ, hmin P hp, hmin⟩

end InfoTheory.PaperProofs.MdsConvertibleCodes

/-! Active cuts force nodewise uniformity even without uniqueness of
the optimum. We use the maximizing subset in each group. -/
namespace InfoTheory.PaperProofs.MdsConvertibleCodes
open Finset

variable {N J : Type} [Fintype N] [DecidableEq N] [Fintype J] [DecidableEq J]
  {q a k r f : ℕ} {p u : J → ℕ}

namespace Row
variable (C : Row N q a k r f p u)

def Uniform (S : Finset N) := ∀ i ∈ S, (C.len i : ℝ) = mean C.toStorage.rate S * a

omit [DecidableEq J] in
theorem best (S : Finset N) (n : ℕ) (hn : n ≤ S.card) :
    ∃ A ⊆ S, A.card = n ∧ (n : ℝ) * C.deficit S ≤ ∑ i ∈ A, C.loss i ∧
      (0 < n → n < S.card → (n : ℝ) * C.deficit S = ∑ i ∈ A, C.loss i → C.Uniform S) := by
  obtain ⟨U, hU, he, hu⟩ := C.take S n hn
  have hm : U ∈ S.powersetCard n := mem_powersetCard.mpr ⟨hU, he⟩
  obtain ⟨A, hA, hmax⟩ := exists_max_image _ (fun A => ∑ i ∈ A, C.loss i)
    (show (S.powersetCard n).Nonempty from ⟨U, hm⟩)
  obtain ⟨hA', hc⟩ := mem_powersetCard.mp hA
  refine ⟨A,hA',hc,hu.trans (hmax U hm), ?_⟩
  intro hp hl heq
  have hpoint (i : N) (hi : i ∈ S) : C.deficit S ≤ C.loss i := by
    obtain ⟨V,hV,hc',hv⟩ := select C.toStorage.loss (S.erase i) n
      (by rw [card_erase_of_mem hi]; omega)
    have hv' := hmax V (mem_powersetCard.mpr ⟨hV.trans (erase_subset _ _),hc'⟩)
    have hh := le_of_mul_le_mul_left ((hv.trans hv').trans_eq heq.symm)
      (Nat.cast_pos.mpr hp : 0 < (n : ℝ))
    have hcard : ((S.erase i).card : ℝ) + 1 = S.card := by
      exact_mod_cast card_erase_add_one hi
    have hmul := mul_le_mul_of_nonneg_left hh
      (Nat.cast_nonneg (S.erase i).card : 0 ≤ ((S.erase i).card : ℝ))
    rw [mean_mul] at hmul
    linarith only [C.weight S, sum_erase_add S C.toStorage.loss hi,
      congrArg (· * C.deficit S) hcard, hmul]
  have ht : (∑ _i ∈ S, C.deficit S) = ∑ i ∈ S, C.loss i := by
    simpa using C.weight S
  intro i hi
  have hh := (sum_eq_sum_iff_of_le hpoint).mp ht i hi
  unfold deficit Storage.loss at hh
  have hrate : C.rate i = mean C.toStorage.rate S := by linarith only [hh]
  exact (div_eq_iff (Nat.cast_pos.mpr C.packet : 0 < (a : ℝ)).ne').mp hrate

/-- For C0 take T empty and n = #V. For ME take n = r - c_T,
b_j = c_j on T and b_j = min(u_j,f) on its complement. -/
theorem active (n : ℕ) (hn : n ≤ C.v.card) (b : J → ℕ) (hb : ∀ j, b j ≤ u j)
    (T : Finset J) (hgood : ∀ j ∈ Tᶜ, b j ≤ f)
    (hsize : (T = ∅ ∧ r ≤ n) ∨ n + (∑ j ∈ T, b j) = r)
    (tight : (n : ℝ) * C.deficit C.v + (∑ j, (b j : ℝ) * C.deficit (C.g j)) = r) :
    (0 < n → n < C.v.card → C.Uniform C.v) ∧
    (∀ j, 0 < b j → b j < u j → C.Uniform (C.g j)) := by
  obtain ⟨A,hA,he,hsum,huni⟩ := C.best C.v n hn
  choose B hB hcard hcost huni' using
    (fun j => C.best (C.g j) (b j) (by rw [C.gc]; exact hb j))
  have hcut := C.node_cut A hA B hB T (by simpa only [hcard] using hgood)
    (by simpa only [he, hcard] using hsize)
  have h := sum_le_sum (s := univ) (fun j _ => hcost j)
  have hs := h.antisymm (by linarith only [tight, hcut, hsum])
  exact ⟨fun hp hl => huni hp hl (by linarith only [tight, hcut, hs, hsum]),
    fun j hp hl => huni' j hp (by rwa [C.gc])
      ((sum_eq_sum_iff_of_le (fun i _ => hcost i)).mp hs j (mem_univ _))⟩

omit [DecidableEq J] in
theorem Uniform.divisible {S : Finset N} (hu : C.Uniform S) (hne : S.Nonempty)
    {x y : ℕ} (hy : 0 < y) (hc : x.Coprime y)
    (hr : mean C.toStorage.rate S = (x : ℝ) / y) : y ∣ a := by
  obtain ⟨i, hi⟩ := hne
  have h := hu i hi
  rw [hr, div_mul_eq_mul_div] at h
  have hm := (eq_div_iff (Nat.cast_pos.mpr hy : 0 < (y : ℝ)).ne').mp h
  have he : C.len i * y = x * a := by exact_mod_cast hm
  exact hc.symm.dvd_of_dvd_mul_left ⟨C.len i, by rw [← he, mul_comm]⟩

end Row
end InfoTheory.PaperProofs.MdsConvertibleCodes

/-! Equality in the largest-group bound implies packet divisibility.
The proof uses the actual average deficits and the node-level active cut.
It applies to arbitrary (possibly nonlinear) converters. -/
namespace InfoTheory.PaperProofs.MdsConvertibleCodes.Row
open Finset

variable {N J : Type} [Fintype N] [DecidableEq N] [Fintype J] [DecidableEq J]
  {q a k r f : ℕ} {p u : J → ℕ} (C : Row N q a k r f p u)

omit [DecidableEq J] in
theorem saved : (k : ℝ) + r - (∑ v, C.rate v) =
    (C.v.card : ℝ) * C.deficit C.v + ∑ j, (u j : ℝ) * C.deficit (C.g j) := by
  have subg (j : J) : C.g j ⊆ C.g j := Subset.rfl
  calc
    _ = ∑ v, C.loss v := by
      simp [Storage.loss, sum_sub_distrib, C.size]
    _ = _ := by
      conv_lhs => rw [← C.cover, sum_union (C.apart_union subg Subset.rfl),
        sum_biUnion (C.pair subg univ)]
      rw [C.weight]
      exact congrArg (_ + ·) (sum_congr rfl fun j _ => by rw [← C.gc j, C.weight])

private theorem slope {z : ℝ} {m v : ℕ} (hm : f ≤ m) (hv : v ≤ m) (hz : 0 ≤ z) :
    (f : ℝ) * (v * z) ≤ m * ((min v f : ℕ) * z) := by
  rw [← mul_assoc, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hz
  rcases le_total v f with h | h
  · rw [min_eq_left h]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (Nat.cast_nonneg _)
  · rw [min_eq_right h,mul_comm (f : ℝ)]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hv) (Nat.cast_nonneg _)

theorem largest_bound {m : ℕ} (hm : f ≤ m) (hp : ∀ j, p j ≤ m) :
    (f : ℝ) * ((k : ℝ) + r - (∑ v, C.rate v)) ≤ m * (r : ℝ) := by
  have h := C.feasible.c0
  rw [← C.vc] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg m : 0 ≤ (m : ℝ)))
  rw [C.saved, mul_add, mul_add, mul_sum, mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm)
    (mul_nonneg (Nat.cast_nonneg _) (C.deficit_box _).1))
    (sum_le_sum fun j _ => slope hm ((C.sub j).trans (hp j)) (C.deficit_box _).1)

theorem largest_divides {m : ℕ} (hf : 0 < f) (hm : f < m) (hp : ∀ j, p j ≤ m)
    (he : (f : ℝ) * ((k : ℝ) + r - (∑ v, C.rate v)) = m * (r : ℝ)) :
    f ∣ r * a := by
  let V := (C.v.card : ℝ) * C.deficit C.v
  let M (j : J) := (min (u j) f : ℕ) * C.deficit (C.g j)
  let H (j : J) := (u j : ℝ) * C.deficit (C.g j)
  have hV : 0 ≤ V := mul_nonneg (Nat.cast_nonneg _) (C.deficit_box _).1
  have h₀ : V + ∑ j, M j ≤ r := by simpa only [V, M, C.vc] using C.feasible.c0
  rw [C.saved] at he
  change (f : ℝ) * (V + ∑ j, H j) = m * (r : ℝ) at he
  have hi (j : J) (_ : j ∈ (univ : Finset J)) : (f : ℝ) * H j ≤ m * M j :=
    slope hm.le ((C.sub j).trans (hp j)) (C.deficit_box _).1
  have hsum := sum_le_sum hi
  rw [← mul_sum, ← mul_sum] at hsum
  have hfm : (f : ℝ) < m := Nat.cast_lt.mpr hm
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr (hf.trans hm)
  have hV' : V = 0 := by
    by_contra! hne
    linarith only [mul_le_mul_of_nonneg_left h₀ hm'.le,
      mul_lt_mul_of_pos_right hfm (lt_of_le_of_ne hV (Ne.symm hne)), he, hsum]
  have ht : V + ∑ j, M j = r := by
    apply le_antisymm h₀
    apply le_of_mul_le_mul_left _ hm'
    rw [hV',zero_add] at he ⊢
    exact he.symm.trans_le hsum
  have hj : ∀ j, (f : ℝ) * H j = m * M j := by
    have hh := congrArg ((m : ℝ) * ·) ht
    rw [hV',zero_add] at hh he
    have hh' := he.trans hh.symm
    rw [mul_sum,mul_sum] at hh'
    exact fun j => (sum_eq_sum_iff_of_le hi).mp hh' j (mem_univ j)
  have hun := (C.active _ le_rfl (fun j => min (u j) f)
    (fun j => min_le_left _ _) ∅ (fun j _ => min_le_right _ _)
    (Or.inl ⟨rfl, C.vr⟩) ht).2
  have hex (j : J) : ∃ b : ℕ, M j * a = f * (b : ℝ) := by
    by_cases hu : u j ≤ f
    · have hsame : M j = H j := by simp only [M,H,min_eq_left hu]
      have hzero : M j = 0 := by
        have e := hj j
        rw [← hsame] at e
        exact (mul_eq_zero.mp (show ((m : ℝ)-f)*M j = 0 by linarith only [e])).resolve_left
          (sub_pos.mpr hfm).ne'
      exact ⟨0, by simp [hzero]⟩
    have hl := lt_of_not_ge hu
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (C.g j).card by rw [C.gc]; omega)
    have hlen := hun j (by omega) (by omega) i hi
    refine ⟨a - C.len i, ?_⟩
    unfold M deficit
    rw [min_eq_right hl.le, Nat.cast_sub (C.bound i), hlen]
    ring
  choose b hb using hex
  refine ⟨∑ j, b j, ?_⟩
  rw [hV',zero_add] at ht
  have ht' : (r : ℝ) * a = (f : ℝ) * ∑ j, (b j : ℝ) := by
    rw [← ht, sum_mul, mul_sum]
    exact sum_congr rfl fun j _ => hb j
  exact_mod_cast ht'

end InfoTheory.PaperProofs.MdsConvertibleCodes.Row
