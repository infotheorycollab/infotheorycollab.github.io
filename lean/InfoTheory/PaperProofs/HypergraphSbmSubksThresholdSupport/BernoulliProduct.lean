import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Expectations over a random set whose elements are present independently. -/

open Finset BigOperators

namespace InfoTheory.PaperProofs.HypergraphSbmSubksThreshold

variable {α : Type*} [DecidableEq α]

/-- Probability of the present set `G ⊆ E` when `e` is present with probability `p e`. -/
def edgeWeight (E : Finset α) (p : α → ℝ) (G : Finset α) : ℝ :=
  (∏ e ∈ G, p e) * ∏ e ∈ E \ G, (1 - p e)

/-- Expectation of `F` under the independent random subset of `E`. -/
def edgeExp (E : Finset α) (p : α → ℝ) (F : Finset α → ℝ) : ℝ :=
  ∑ G ∈ E.powerset, edgeWeight E p G * F G

theorem edgeExp_empty (p : α → ℝ) (F : Finset α → ℝ) : edgeExp ∅ p F = F ∅ := by
  simp [edgeExp, edgeWeight]

theorem edgeExp_insert {E : Finset α} {e : α} (he : e ∉ E) (p : α → ℝ) (F : Finset α → ℝ) :
    edgeExp (insert e E) p F =
      (1 - p e) * edgeExp E p F + p e * edgeExp E p (fun G => F (insert e G)) := by
  unfold edgeExp
  rw [Finset.sum_powerset_insert he, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro G hG
    have heG : e ∉ G := fun h => he (Finset.mem_powerset.mp hG h)
    unfold edgeWeight
    rw [Finset.insert_sdiff_of_notMem _ heG, Finset.prod_insert (by simp [he])]
    ring
  · apply Finset.sum_congr rfl
    intro G hG
    have heG : e ∉ G := fun h => he (Finset.mem_powerset.mp hG h)
    unfold edgeWeight
    rw [Finset.prod_insert heG, Finset.insert_sdiff_insert,
      Finset.sdiff_insert_of_notMem he]
    ring

theorem edgeExp_const (E : Finset α) (p : α → ℝ) (c : ℝ) : edgeExp E p (fun _ => c) = c := by
  induction E using Finset.induction_on with
  | empty => exact edgeExp_empty _ _
  | insert e E he ih => rw [edgeExp_insert he, ih]; ring

theorem edgeExp_add (E : Finset α) (p : α → ℝ) (F F' : Finset α → ℝ) :
    edgeExp E p (fun G => F G + F' G) = edgeExp E p F + edgeExp E p F' := by
  simp [edgeExp, mul_add, Finset.sum_add_distrib]

theorem edgeExp_sub (E : Finset α) (p : α → ℝ) (F F' : Finset α → ℝ) :
    edgeExp E p (fun G => F G - F' G) = edgeExp E p F - edgeExp E p F' := by
  simp [edgeExp, mul_sub, Finset.sum_sub_distrib]

theorem edgeExp_const_mul (E : Finset α) (p : α → ℝ) (c : ℝ) (F : Finset α → ℝ) :
    edgeExp E p (fun G => c * F G) = c * edgeExp E p F := by
  unfold edgeExp
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun G _ => by ring

theorem edgeExp_sum {β : Type*} (E : Finset α) (p : α → ℝ) (T : Finset β)
    (F : β → Finset α → ℝ) :
    edgeExp E p (fun G => ∑ b ∈ T, F b G) = ∑ b ∈ T, edgeExp E p (F b) := by
  unfold edgeExp
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

theorem edgeWeight_nonneg {E : Finset α} {p : α → ℝ} (h0 : ∀ e ∈ E, 0 ≤ p e)
    (h1 : ∀ e ∈ E, p e ≤ 1) {G : Finset α} (hG : G ⊆ E) : 0 ≤ edgeWeight E p G :=
  mul_nonneg (Finset.prod_nonneg fun e he => h0 e (hG he))
    (Finset.prod_nonneg fun e he => sub_nonneg.mpr (h1 e (Finset.sdiff_subset he)))

theorem edgeExp_mono {E : Finset α} {p : α → ℝ} (h0 : ∀ e ∈ E, 0 ≤ p e)
    (h1 : ∀ e ∈ E, p e ≤ 1) {F F' : Finset α → ℝ} (h : ∀ G ⊆ E, F G ≤ F' G) :
    edgeExp E p F ≤ edgeExp E p F' :=
  Finset.sum_le_sum fun G hG => mul_le_mul_of_nonneg_left (h G (Finset.mem_powerset.mp hG))
    (edgeWeight_nonneg h0 h1 (Finset.mem_powerset.mp hG))

theorem edgeExp_nonneg {E : Finset α} {p : α → ℝ} (h0 : ∀ e ∈ E, 0 ≤ p e)
    (h1 : ∀ e ∈ E, p e ≤ 1) {F : Finset α → ℝ} (h : ∀ G ⊆ E, 0 ≤ F G) :
    0 ≤ edgeExp E p F :=
  Finset.sum_nonneg fun G hG => mul_nonneg
    (edgeWeight_nonneg h0 h1 (Finset.mem_powerset.mp hG)) (h G (Finset.mem_powerset.mp hG))

theorem edgeExp_congr {E : Finset α} {p p' : α → ℝ} {F F' : Finset α → ℝ}
    (hp : ∀ e ∈ E, p e = p' e) (h : ∀ G ⊆ E, F G = F' G) :
    edgeExp E p F = edgeExp E p' F' := by
  unfold edgeExp edgeWeight
  refine Finset.sum_congr rfl fun G hG => ?_
  have hG' := Finset.mem_powerset.mp hG
  have h1 : ∏ e ∈ G, p e = ∏ e ∈ G, p' e := Finset.prod_congr rfl fun e he => hp e (hG' he)
  have h2 : ∏ e ∈ E \ G, (1 - p e) = ∏ e ∈ E \ G, (1 - p' e) :=
    Finset.prod_congr rfl fun e he => by rw [hp e (Finset.sdiff_subset he)]
  rw [h G hG', h1, h2]

/-- A function of `G ∩ A` only sees the edges in `A`. -/
theorem edgeExp_inter {E : Finset α} (p : α → ℝ) (A : Finset α) (F : Finset α → ℝ) :
    edgeExp E p (fun G => F (G ∩ A)) = edgeExp (E ∩ A) p F := by
  induction E using Finset.induction_on generalizing F with
  | empty => simp [edgeExp_empty]
  | insert e E he ih =>
    rw [edgeExp_insert he]
    by_cases hA : e ∈ A
    · simp only [Finset.insert_inter_of_mem hA]
      rw [ih F, ih fun G => F (insert e G), ← edgeExp_insert (by simp [he])]
    · simp only [Finset.insert_inter_of_notMem hA]
      rw [ih F]; ring

/-- Independence of functions of disjoint sets of edges. -/
theorem edgeExp_mul {E : Finset α} (p : α → ℝ) {A B : Finset α} (hAB : Disjoint A B)
    (F F' : Finset α → ℝ) :
    edgeExp E p (fun G => F (G ∩ A) * F' (G ∩ B)) =
      edgeExp E p (fun G => F (G ∩ A)) * edgeExp E p (fun G => F' (G ∩ B)) := by
  induction E using Finset.induction_on generalizing F F' with
  | empty => simp [edgeExp_empty]
  | insert e E he ih =>
    rw [edgeExp_insert he, edgeExp_insert he, edgeExp_insert he]
    by_cases hA : e ∈ A
    · have hB : e ∉ B := Finset.disjoint_left.mp hAB hA
      simp only [Finset.insert_inter_of_mem hA, Finset.insert_inter_of_notMem hB]
      rw [ih F F', ih (fun G => F (insert e G)) F']; ring
    by_cases hB : e ∈ B
    · simp only [Finset.insert_inter_of_notMem hA, Finset.insert_inter_of_mem hB]
      rw [ih F F', ih F (fun G => F' (insert e G))]; ring
    · simp only [Finset.insert_inter_of_notMem hA, Finset.insert_inter_of_notMem hB]
      rw [ih F F']; ring

/-- Joint independence over a finite family of disjoint edge sets. -/
theorem edgeExp_prod {κ : Type*} [DecidableEq κ] {E : Finset α} (p : α → ℝ)
    (T : Finset κ) (A : κ → Finset α) (hA : (T : Set κ).PairwiseDisjoint A)
    (F : κ → Finset α → ℝ) :
    edgeExp E p (fun G => ∏ r ∈ T, F r (G ∩ A r)) =
      ∏ r ∈ T, edgeExp E p (fun G => F r (G ∩ A r)) := by
  induction T using Finset.induction_on with
  | empty => simp [edgeExp_const]
  | insert r T hr ih =>
    simp only [Finset.prod_insert hr]
    have hd : Disjoint (A r) (T.biUnion A) := by
      rw [Finset.disjoint_biUnion_right]
      intro t ht
      exact hA (by simp) (by simp [ht]) fun h => hr (h ▸ ht)
    have hF (G : Finset α) : ∏ t ∈ T, F t (G ∩ A t) =
        (fun G' => ∏ t ∈ T, F t (G' ∩ A t)) (G ∩ T.biUnion A) := by
      refine Finset.prod_congr rfl fun t ht => ?_
      congr 1
      rw [Finset.inter_assoc, Finset.inter_eq_right.mpr (Finset.subset_biUnion_of_mem A ht)]
    have hF' : (fun G : Finset α => ∏ t ∈ T, F t (G ∩ A t)) =
        fun G => (fun G' => ∏ t ∈ T, F t (G' ∩ A t)) (G ∩ T.biUnion A) := funext hF
    have h2 := edgeExp_mul (E := E) p hd (F r) (fun G' => ∏ t ∈ T, F t (G' ∩ A t))
    have h3 : (fun G : Finset α => F r (G ∩ A r) * ∏ t ∈ T, F t (G ∩ A t)) =
        fun G => F r (G ∩ A r) * (fun G' => ∏ t ∈ T, F t (G' ∩ A t)) (G ∩ T.biUnion A) :=
      funext fun G => by rw [hF G]
    rw [h3, h2, ← hF', ih (hA.subset (by simp))]

/-- No edge of `A` is present. -/
theorem edgeExp_avoid {E A : Finset α} (p : α → ℝ) (hA : A ⊆ E) :
    edgeExp E p (fun G => if Disjoint G A then 1 else 0) = ∏ e ∈ A, (1 - p e) := by
  have h (G : Finset α) : (if Disjoint G A then (1 : ℝ) else 0) =
      (fun G' : Finset α => if G' = ∅ then (1 : ℝ) else 0) (G ∩ A) := by
    simp [Finset.disjoint_iff_inter_eq_empty]
  rw [show (fun G : Finset α => if Disjoint G A then (1 : ℝ) else 0) =
      fun G => (fun G' : Finset α => if G' = ∅ then (1 : ℝ) else 0) (G ∩ A) from funext h,
    edgeExp_inter p A (fun G' : Finset α => if G' = ∅ then (1 : ℝ) else 0),
    Finset.inter_eq_right.mpr hA]
  unfold edgeExp
  rw [Finset.sum_eq_single_of_mem ∅ (by simp) (by intro G _ hG; simp [hG])]
  simp [edgeWeight]

/-- The number of present edges in a set with constant probability is binomial. -/
theorem edgeExp_card {E A : Finset α} (p : α → ℝ) (hA : A ⊆ E) {x : ℝ}
    (hx : ∀ e ∈ A, p e = x) (t : ℕ) :
    edgeExp E p (fun G => if (G ∩ A).card = t then 1 else 0) =
      (A.card.choose t : ℝ) * x ^ t * (1 - x) ^ (A.card - t) := by
  rw [edgeExp_inter p A (fun G => if G.card = t then (1 : ℝ) else 0),
    Finset.inter_eq_right.mpr hA]
  unfold edgeExp
  simp only [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter, ← Finset.powersetCard_eq_filter]
  have : ∀ G ∈ A.powersetCard t, edgeWeight A p G = x ^ t * (1 - x) ^ (A.card - t) := by
    intro G hG
    rw [Finset.mem_powersetCard] at hG
    unfold edgeWeight
    have h1 : ∏ e ∈ G, p e = ∏ _e ∈ G, x := Finset.prod_congr rfl fun e he => hx e (hG.1 he)
    have h2 : ∏ e ∈ A \ G, (1 - p e) = ∏ _e ∈ A \ G, (1 - x) :=
      Finset.prod_congr rfl fun e he => by rw [hx e (Finset.sdiff_subset he)]
    rw [h1, h2, Finset.prod_const, Finset.prod_const, Finset.card_sdiff_of_subset hG.1, hG.2]
  rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
  ring

/-- The marginal probability of a single edge. -/
theorem edgeExp_mem {E : Finset α} (p : α → ℝ) {e : α} (he : e ∈ E) :
    edgeExp E p (fun G => if e ∈ G then 1 else 0) = p e := by
  have h := edgeExp_avoid p (Finset.singleton_subset_iff.mpr he)
  simp only [Finset.prod_singleton, Finset.disjoint_singleton_right] at h
  have h1 := edgeExp_sub E p (fun _ => 1) (fun G => if e ∉ G then 1 else 0)
  rw [h, edgeExp_const] at h1
  have h2 : (fun G : Finset α => (1 : ℝ) - if e ∉ G then 1 else 0) =
      fun G => if e ∈ G then 1 else 0 := by
    funext G; by_cases heG : e ∈ G <;> simp [heG]
  rw [h2] at h1
  linarith

/-- Union of two independent random sets (exact union coupling). -/
theorem edgeWeight_union (E : Finset α) (p r : α → ℝ) (F : Finset α → ℝ) :
    edgeExp E p (fun H => edgeExp E r (fun B => F (H ∪ B))) =
      edgeExp E (fun e => p e + (1 - p e) * r e) F := by
  induction E using Finset.induction_on generalizing F with
  | empty => simp [edgeExp_empty]
  | insert e E he ih =>
    rw [edgeExp_insert he, edgeExp_insert he]
    simp only [edgeExp_insert he]
    rw [edgeExp_add, edgeExp_const_mul, edgeExp_const_mul, edgeExp_add, edgeExp_const_mul,
      edgeExp_const_mul]
    simp only [Finset.union_insert, Finset.insert_union, Finset.insert_idem]
    rw [ih F, ih fun G => F (insert e G)]
    ring

end InfoTheory.PaperProofs.HypergraphSbmSubksThreshold
