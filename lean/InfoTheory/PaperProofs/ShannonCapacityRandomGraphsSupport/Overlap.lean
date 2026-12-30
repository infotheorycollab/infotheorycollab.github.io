import InfoTheory.PaperProofs.ShannonCapacityRandomGraphsSupport.Density
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fintype.CardEmbedding

/-!
# Counting overlapping queries among the words of a code
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.ShannonCapacityRandomGraphs

variable {n k : ℕ}

/-- Weight `q^h 1[h > 0]` of the overlap of two word pairs. -/
noncomputable def phi (q : ℝ) (x y z w : Fin k → Fin n) : ℝ :=
  ind (0 < (query x y ∩ query z w).card) * q ^ (query x y ∩ query z w).card

lemma phi_nonneg {q : ℝ} (hq : 0 ≤ q) (x y z w : Fin k → Fin n) : 0 ≤ phi q x y z w :=
  mul_nonneg (ind_nonneg _) (pow_nonneg hq _)

lemma phi_comm_left (q : ℝ) (x y z w : Fin k → Fin n) : phi q x y z w = phi q y x z w := by
  unfold phi; rw [query_comm x y]

lemma phi_comm_right (q : ℝ) (x y z w : Fin k → Fin n) : phi q x y z w = phi q x y w z := by
  unfold phi; rw [query_comm z w]

/-- The coordinates in `S` of `(z,w)` repeat the edges at coordinates `t` of `(x,y)`. -/
def Matches (x y z w : Fin k → Fin n) (S : Finset (Fin k)) (t : S ↪ Fin k) : Prop :=
  ∀ s : S, s(z s, w s) = s(x (t s), y (t s))

lemma exists_matches {x y z w : Fin k → Fin n} (h : 0 < (query x y ∩ query z w).card) :
    ∃ S : Finset (Fin k), S.card = (query x y ∩ query z w).card ∧
      ∃ t : S ↪ Fin k, Matches x y z w S t := by
  classical
  set E := query x y ∩ query z w with hE
  have hθ : ∀ e : E, ∃ t, s(x t, y t) = e.1 := fun e => by
    obtain ⟨t, -, ht⟩ := mem_query.1 (Finset.mem_inter.1 e.2).1; exact ⟨t, ht⟩
  have hσ : ∀ e : E, ∃ t, s(z t, w t) = e.1 := fun e => by
    obtain ⟨t, -, ht⟩ := mem_query.1 (Finset.mem_inter.1 e.2).2; exact ⟨t, ht⟩
  choose θ hθ using hθ
  choose σ hσ using hσ
  have hσi : Function.Injective σ := fun a b hab => Subtype.ext (by rw [← hσ a, ← hσ b, hab])
  have hθi : Function.Injective θ := fun a b hab => Subtype.ext (by rw [← hθ a, ← hθ b, hab])
  set S : Finset (Fin k) := Finset.univ.image σ with hS
  have hmem : ∀ s : S, ∃ e : E, σ e = s := fun s => by
    obtain ⟨e, -, he⟩ := Finset.mem_image.1 s.2; exact ⟨e, he⟩
  choose τ hτ using hmem
  have hτi : Function.Injective τ := fun a b hab => Subtype.ext (by rw [← hτ a, ← hτ b, hab])
  refine ⟨S, ?_, ⟨fun s => θ (τ s), hθi.comp hτi⟩, fun s => ?_⟩
  · rw [hS, Finset.card_image_of_injective _ hσi, Finset.card_univ, Fintype.card_coe]
  · change s(z s, w s) = s(x (θ (τ s)), y (θ (τ s)))
    rw [hθ, ← hσ, hτ]

lemma phi_le_sum {q : ℝ} (hq : 0 ≤ q) (x y z w : Fin k → Fin n) :
    phi q x y z w ≤ ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset, ∑ t : S ↪ Fin k,
      (if 1 ≤ S.card then q ^ S.card else 0) * ind (Matches x y z w S t) := by
  have hnn : ∀ S : Finset (Fin k), 0 ≤ if 1 ≤ S.card then q ^ S.card else 0 := fun S => by
    split_ifs <;> positivity
  by_cases h : 0 < (query x y ∩ query z w).card
  · obtain ⟨S, hS, t, ht⟩ := exists_matches h
    have h1 : phi q x y z w = (if 1 ≤ S.card then q ^ S.card else 0) *
        ind (Matches x y z w S t) := by
      rw [phi, ind_true h, ind_true ht, hS, ite_eq_left (by omega)]; ring
    rw [h1]
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun S : Finset (Fin k) => ∑ t : S ↪ Fin k,
        (if 1 ≤ S.card then q ^ S.card else 0) * ind (Matches x y z w S t))
      (fun S _ => Finset.sum_nonneg fun t _ => mul_nonneg (hnn S) (ind_nonneg _))
      (Finset.mem_powerset.2 (Finset.subset_univ S)))
    exact Finset.single_le_sum (f := fun t : S ↪ Fin k =>
        (if 1 ≤ S.card then q ^ S.card else 0) * ind (Matches x y z w S t))
      (fun t _ => mul_nonneg (hnn S) (ind_nonneg _)) (Finset.mem_univ t)
  · rw [phi, ind_false h, zero_mul]
    exact Finset.sum_nonneg fun S _ => Finset.sum_nonneg fun t _ =>
      mul_nonneg (hnn S) (ind_nonneg _)

/-- Version in which single coincidences are listed separately. -/
lemma phi_le_sum' {q : ℝ} (hq : 0 ≤ q) (x y z w : Fin k → Fin n) :
    phi q x y z w ≤ (∑ s : Fin k, ∑ t : Fin k, q * ind (s(z s, w s) = s(x t, y t))) +
      ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset, ∑ t : S ↪ Fin k,
      (if 2 ≤ S.card then q ^ S.card else 0) * ind (Matches x y z w S t) := by
  have hnn : ∀ S : Finset (Fin k), 0 ≤ if 2 ≤ S.card then q ^ S.card else 0 := fun S => by
    split_ifs <;> positivity
  have hA : 0 ≤ ∑ s : Fin k, ∑ t : Fin k, q * ind (s(z s, w s) = s(x t, y t)) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg hq (ind_nonneg _)
  have hB : 0 ≤ ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset, ∑ t : S ↪ Fin k,
      (if 2 ≤ S.card then q ^ S.card else 0) * ind (Matches x y z w S t) :=
    Finset.sum_nonneg fun S _ => Finset.sum_nonneg fun t _ => mul_nonneg (hnn S) (ind_nonneg _)
  by_cases h : 0 < (query x y ∩ query z w).card
  · obtain ⟨S, hS, t, ht⟩ := exists_matches h
    by_cases h2 : 2 ≤ S.card
    · have h1 : phi q x y z w = (if 2 ≤ S.card then q ^ S.card else 0) *
          ind (Matches x y z w S t) := by
        rw [phi, ind_true h, ind_true ht, hS, ite_eq_left (by omega)]; ring
      rw [h1]
      refine le_trans ?_ (le_add_of_nonneg_left hA)
      refine le_trans ?_ (Finset.single_le_sum
        (f := fun S : Finset (Fin k) => ∑ t : S ↪ Fin k,
          (if 2 ≤ S.card then q ^ S.card else 0) * ind (Matches x y z w S t))
        (fun S _ => Finset.sum_nonneg fun t _ => mul_nonneg (hnn S) (ind_nonneg _))
        (Finset.mem_powerset.2 (Finset.subset_univ S)))
      exact Finset.single_le_sum (f := fun t : S ↪ Fin k =>
          (if 2 ≤ S.card then q ^ S.card else 0) * ind (Matches x y z w S t))
        (fun t _ => mul_nonneg (hnn S) (ind_nonneg _)) (Finset.mem_univ t)
    · have hc : (query x y ∩ query z w).card = 1 := by omega
      obtain ⟨s, hs⟩ := Finset.card_pos.1 (by omega : 0 < S.card)
      have h1 : phi q x y z w = q * ind (s(z s, w s) = s(x (t ⟨s, hs⟩), y (t ⟨s, hs⟩))) := by
        rw [phi, ind_true h, hc, ind_true (ht ⟨s, hs⟩)]; ring
      rw [h1]
      refine le_trans ?_ (le_add_of_nonneg_right hB)
      refine le_trans ?_ (Finset.single_le_sum
        (f := fun s : Fin k => ∑ t : Fin k, q * ind (s(z s, w s) = s(x t, y t)))
        (fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg hq (ind_nonneg _))
        (Finset.mem_univ s))
      exact Finset.single_le_sum (f := fun t' : Fin k => q * ind (s(z s, w s) = s(x t', y t')))
        (fun _ _ => mul_nonneg hq (ind_nonneg _)) (Finset.mem_univ (t ⟨s, hs⟩))
  · rw [phi, ind_false h, zero_mul]
    exact add_nonneg hA hB

/-- Point-fiber bound: fixing the coordinates in `S` leaves at most `|C| R(|S|)` words. -/
def FiberBound (C : Finset (Fin k → Fin n)) (R : ℕ → ℝ) : Prop :=
  ∀ S : Finset (Fin k), ∀ u : Fin k → Fin n,
    ((C.filter fun z => ∀ s ∈ S, z s = u s).card : ℝ) ≤ C.card * R S.card

lemma sum_ind_eq_card {α : Type*} (C : Finset α) (Q : α → Prop) [DecidablePred Q] :
    ∑ z ∈ C, ind (Q z) = ((C.filter Q).card : ℝ) := by
  rw [Finset.card_filter]; push_cast
  exact Finset.sum_congr rfl fun z _ => by by_cases h : Q z <;> simp [ind, h]

/-- Sums over `(S,t)` of a quantity depending on `|S|` only. -/
lemma sum_matches_const (F : ℕ → ℝ) :
    ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset, ∑ _t : S ↪ Fin k, F S.card =
      ∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * ((k.descFactorial r : ℝ) * F r) := by
  have h1 : ∀ S : Finset (Fin k), ∑ _t : S ↪ Fin k, F S.card =
      (fun r => (k.descFactorial r : ℝ) * F r) S.card := fun S => by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, nsmul_eq_mul]
    simp
  rw [Finset.sum_congr rfl fun S _ => h1 S]
  have h2 := Finset.sum_powerset_apply_card (fun r => (k.descFactorial r : ℝ) * F r)
    (x := (Finset.univ : Finset (Fin k)))
  rw [Finset.card_univ, Fintype.card_fin] at h2
  refine h2.trans (Finset.sum_congr rfl fun r _ => ?_)
  rw [nsmul_eq_mul]

section sums
variable {C : Finset (Fin k → Fin n)} {R : ℕ → ℝ} {q : ℝ}

/-- Pairs of row pairs sharing a row. -/
theorem sum_phi_shared (hq : 0 ≤ q) (hR : FiberBound C R) :
    ∑ x ∈ C, ∑ y ∈ C, ∑ z ∈ C, phi q x y x z ≤ (C.card : ℝ) ^ 3 *
      ∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * ((k.descFactorial r : ℝ) *
        ((if 1 ≤ r then q ^ r else 0) * R r)) := by
  classical
  have hc : ∀ x y : Fin k → Fin n, ∀ S : Finset (Fin k), ∀ t : S ↪ Fin k,
      ∑ z ∈ C, ind (Matches x y x z S t) ≤ C.card * R S.card := by
    intro x y S t
    rw [sum_ind_eq_card]
    rcases (C.filter fun z => Matches x y x z S t).eq_empty_or_nonempty with h | ⟨z0, hz0⟩
    · rw [h]
      simp only [Finset.card_empty, Nat.cast_zero]
      exact (Nat.cast_nonneg _).trans (hR S x)
    · refine le_trans ?_ (hR S z0)
      have hz0' := (Finset.mem_filter.1 hz0).2
      refine Nat.cast_le.2 (Finset.card_le_card fun z hz => ?_)
      obtain ⟨hzC, hz'⟩ := Finset.mem_filter.1 hz
      refine Finset.mem_filter.2 ⟨hzC, fun s hs => ?_⟩
      have h1 := (hz' ⟨s, hs⟩).trans (hz0' ⟨s, hs⟩).symm
      rcases Sym2.eq_iff.1 h1 with h | h
      · exact h.2
      · exact h.2.trans h.1
  have hnn : ∀ S : Finset (Fin k), 0 ≤ if 1 ≤ S.card then q ^ S.card else 0 := fun S => by
    split_ifs <;> positivity
  have hxy : ∀ x ∈ C, ∀ y ∈ C, ∑ z ∈ C, phi q x y x z ≤ C.card *
      ∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * ((k.descFactorial r : ℝ) *
        ((if 1 ≤ r then q ^ r else 0) * R r)) := by
    intro x _ y _
    refine (Finset.sum_le_sum fun z _ => phi_le_sum hq x y x z).trans ?_
    rw [Finset.sum_comm, ← sum_matches_const (fun r => (if 1 ≤ r then q ^ r else 0) * R r),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun S _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ => ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (hc x y S t) (hnn S)).trans (le_of_eq (by ring))
  refine (Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => hxy x hx y hy).trans ?_
  simp only [Finset.sum_const, nsmul_eq_mul]
  exact le_of_eq (by ring)

lemma sum_pair_collision (s t : Fin k) :
    ∑ x ∈ C, ∑ z ∈ C, ind (z s = x t) = ∑ v, (cnt C s v : ℝ) * cnt C t v := by
  classical
  have h1 : ∀ x z : Fin k → Fin n, ind (z s = x t) = ∑ v, ind (z s = v) * ind (x t = v) := by
    intro x z
    rw [Finset.sum_eq_single (x t)]
    · rw [ind_true (rfl : x t = x t), mul_one]
    · intro v _ hv; rw [ind_false (P := x t = v) fun h => hv h.symm, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [h1]
  rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [← Finset.sum_mul]
  rw [← Finset.mul_sum, sum_ind_eq_card, sum_ind_eq_card]
  rfl

/-- One coincidence between two disjoint row pairs, controlled by coordinate `L²` masses. -/
lemma sum_single_collision {lam : ℝ}
    (hl : ∀ i : Fin k, ∑ v, (cnt C i v : ℝ) ^ 2 ≤ lam) :
    ∑ s : Fin k, ∑ t : Fin k, ∑ x ∈ C, ∑ y ∈ C, ∑ z ∈ C, ∑ w ∈ C,
      ind (s(z s, w s) = s(x t, y t)) ≤ 2 * (k * lam) ^ 2 := by
  classical
  set c : Fin k → Fin n → ℝ := fun i v => (cnt C i v : ℝ) with hc
  have h1 : ∀ s t : Fin k, ∑ x ∈ C, ∑ y ∈ C, ∑ z ∈ C, ∑ w ∈ C,
      ind (s(z s, w s) = s(x t, y t)) ≤ 2 * (∑ v, c s v * c t v) ^ 2 := by
    intro s t
    have h2 : ∀ x y z w : Fin k → Fin n, ind (s(z s, w s) = s(x t, y t)) ≤
        ind (z s = x t) * ind (w s = y t) + ind (z s = y t) * ind (w s = x t) := by
      intro x y z w
      by_cases h : s(z s, w s) = s(x t, y t)
      · rw [ind_true h]
        rcases Sym2.eq_iff.1 h with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · rw [ind_true h3, ind_true h4]
          have := mul_nonneg (ind_nonneg (z s = y t)) (ind_nonneg (w s = x t)); linarith
        · rw [ind_true h3, ind_true h4]
          have := mul_nonneg (ind_nonneg (z s = x t)) (ind_nonneg (w s = y t)); linarith
      · rw [ind_false h]
        exact add_nonneg (mul_nonneg (ind_nonneg _) (ind_nonneg _))
          (mul_nonneg (ind_nonneg _) (ind_nonneg _))
    refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => Finset.sum_le_sum
      fun z _ => Finset.sum_le_sum fun w _ => h2 x y z w).trans (le_of_eq ?_)
    have hP := sum_pair_collision (C := C) s t
    rw [show ∑ v, c s v * c t v = ∑ x ∈ C, ∑ z ∈ C, ind (z s = x t) from hP.symm]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hlam : ∀ i, 0 ≤ ∑ v, c i v ^ 2 := fun i => Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc _ ≤ ∑ s : Fin k, ∑ t : Fin k, 2 * ((∑ v, c s v ^ 2) * ∑ v, c t v ^ 2) :=
        Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun t _ => (h1 s t).trans
          (mul_le_mul_of_nonneg_left (Finset.sum_mul_sq_le_sq_mul_sq _ _ _) (by norm_num))
    _ = 2 * (∑ s, ∑ v, c s v ^ 2) ^ 2 := by
        simp only [← Finset.mul_sum]
        rw [← Finset.sum_mul]; ring
    _ ≤ 2 * (k * lam) ^ 2 := by
        have h4 : ∑ s : Fin k, ∑ v, c s v ^ 2 ≤ k * lam := by
          refine (Finset.sum_le_sum fun s _ => hl s).trans (le_of_eq ?_)
          simp
        have h5 : 0 ≤ ∑ s : Fin k, ∑ v, c s v ^ 2 := Finset.sum_nonneg fun s _ => hlam s
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h5 h4 2) (by norm_num)

lemma sum_matches_disjoint (hR : FiberBound C R) (x y : Fin k → Fin n)
    (S : Finset (Fin k)) (t : S ↪ Fin k) :
    ∑ z ∈ C, ∑ w ∈ C, ind (Matches x y z w S t) ≤ 2 ^ S.card * (C.card * R S.card) ^ 2 := by
  classical
  let u : Finset (Fin k) → Fin k → Fin n := fun O s =>
    if h : s ∈ S then (if s ∈ O then x (t ⟨s, h⟩) else y (t ⟨s, h⟩)) else x s
  let v : Finset (Fin k) → Fin k → Fin n := fun O s =>
    if h : s ∈ S then (if s ∈ O then y (t ⟨s, h⟩) else x (t ⟨s, h⟩)) else x s
  have hpt : ∀ z w : Fin k → Fin n, ind (Matches x y z w S t) ≤
      ∑ O ∈ S.powerset, ind (∀ s ∈ S, z s = u O s) * ind (∀ s ∈ S, w s = v O s) := by
    intro z w
    by_cases h : Matches x y z w S t
    · set O := S.filter fun s => ∃ hs : s ∈ S, z s = x (t ⟨s, hs⟩) ∧ w s = y (t ⟨s, hs⟩) with hO
      have hz : ∀ s ∈ S, z s = u O s ∧ w s = v O s := by
        intro s hs
        by_cases hsO : s ∈ O
        · obtain ⟨-, hs', h1, h2⟩ := Finset.mem_filter.1 hsO
          simp only [u, v, dite_eq_left hs, ite_eq_left hsO]
          exact ⟨h1, h2⟩
        · simp only [u, v, dite_eq_left hs, ite_eq_right hsO]
          rcases Sym2.eq_iff.1 (h ⟨s, hs⟩) with h1 | h1
          · exact absurd (Finset.mem_filter.2 ⟨hs, hs, h1⟩) hsO
          · exact h1
      rw [ind_true h]
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum
        (f := fun O => ind (∀ s ∈ S, z s = u O s) * ind (∀ s ∈ S, w s = v O s))
        (fun O _ => mul_nonneg (ind_nonneg _) (ind_nonneg _))
        (Finset.mem_powerset.2 (Finset.filter_subset _ S : O ⊆ S)))
      rw [ind_true fun s hs => (hz s hs).1, ind_true fun s hs => (hz s hs).2, one_mul]
    · rw [ind_false h]
      exact Finset.sum_nonneg fun O _ => mul_nonneg (ind_nonneg _) (ind_nonneg _)
  refine (Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun w _ => hpt z w).trans ?_
  have hswap : ∑ z ∈ C, ∑ w ∈ C, ∑ O ∈ S.powerset,
      ind (∀ s ∈ S, z s = u O s) * ind (∀ s ∈ S, w s = v O s) =
      ∑ O ∈ S.powerset, (∑ z ∈ C, ind (∀ s ∈ S, z s = u O s)) *
        ∑ w ∈ C, ind (∀ s ∈ S, w s = v O s) := by
    rw [Finset.sum_congr rfl fun z _ => Finset.sum_comm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun O _ => (Finset.sum_mul_sum _ _ _ _).symm
  rw [hswap]
  calc _ ≤ ∑ O ∈ S.powerset, (C.card * R S.card) ^ 2 := by
        refine Finset.sum_le_sum fun O _ => ?_
        rw [sum_ind_eq_card, sum_ind_eq_card, sq]
        exact mul_le_mul (hR S _) (hR S _) (Nat.cast_nonneg _)
          ((Nat.cast_nonneg _).trans (hR S (u O)))
    _ = _ := by rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]; push_cast; ring

/-- Pairs of disjoint row pairs. -/
theorem sum_phi_disjoint (hq : 0 ≤ q) (hR : FiberBound C R) {lam : ℝ}
    (hl : ∀ i : Fin k, ∑ v, (cnt C i v : ℝ) ^ 2 ≤ lam) :
    ∑ x ∈ C, ∑ y ∈ C, ∑ z ∈ C, ∑ w ∈ C, phi q x y z w ≤ q * (2 * (k * lam) ^ 2) +
      (C.card : ℝ) ^ 4 * ∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) *
        ((k.descFactorial r : ℝ) * ((if 2 ≤ r then q ^ r else 0) * (2 ^ r * R r ^ 2))) := by
  classical
  have hnn : ∀ S : Finset (Fin k), 0 ≤ if 2 ≤ S.card then q ^ S.card else 0 := fun S => by
    split_ifs <;> positivity
  refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => Finset.sum_le_sum
    fun z _ => Finset.sum_le_sum fun w _ => phi_le_sum' hq x y z w).trans ?_
  simp only [Finset.sum_add_distrib]
  refine add_le_add ?_ ?_
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (sum_single_collision hl) hq)
    simp only [← Finset.mul_sum]
    congr 1
    have e1 : ∀ x y z : Fin k → Fin n, ∑ w ∈ C, ∑ s : Fin k, ∑ t : Fin k,
        ind (s(z s, w s) = s(x t, y t)) = ∑ s : Fin k, ∑ t : Fin k, ∑ w ∈ C,
        ind (s(z s, w s) = s(x t, y t)) := fun x y z => by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    simp only [e1]
    have e2 : ∀ x y : Fin k → Fin n, ∑ z ∈ C, ∑ s : Fin k, ∑ t : Fin k, ∑ w ∈ C,
        ind (s(z s, w s) = s(x t, y t)) = ∑ s : Fin k, ∑ t : Fin k, ∑ z ∈ C, ∑ w ∈ C,
        ind (s(z s, w s) = s(x t, y t)) := fun x y => by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    simp only [e2]
    have e3 : ∀ x : Fin k → Fin n, ∑ y ∈ C, ∑ s : Fin k, ∑ t : Fin k, ∑ z ∈ C, ∑ w ∈ C,
        ind (s(z s, w s) = s(x t, y t)) = ∑ s : Fin k, ∑ t : Fin k, ∑ y ∈ C, ∑ z ∈ C, ∑ w ∈ C,
        ind (s(z s, w s) = s(x t, y t)) := fun x => by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    simp only [e3]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  · have hxy : ∀ x ∈ C, ∀ y ∈ C, ∑ z ∈ C, ∑ w ∈ C,
        ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset, ∑ t : S ↪ Fin k,
          (if 2 ≤ S.card then q ^ S.card else 0) * ind (Matches x y z w S t) ≤
        (C.card : ℝ) ^ 2 * ∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) *
        ((k.descFactorial r : ℝ) * ((if 2 ≤ r then q ^ r else 0) * (2 ^ r * R r ^ 2))) := by
      intro x _ y _
      rw [← sum_matches_const (fun r => (if 2 ≤ r then q ^ r else 0) * (2 ^ r * R r ^ 2)),
        Finset.mul_sum, Finset.sum_congr rfl fun z _ => Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_le_sum fun S _ => ?_
      rw [Finset.sum_congr rfl fun z _ => Finset.sum_comm, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun t _ => ?_
      simp only [← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left (sum_matches_disjoint hR x y S t) (hnn S)).trans
        (le_of_eq (by ring))
    refine (Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => hxy x hx y hy).trans ?_
    simp only [Finset.sum_const, nsmul_eq_mul]
    exact le_of_eq (by ring)

end sums

end InfoTheory.PaperProofs.ShannonCapacityRandomGraphs
