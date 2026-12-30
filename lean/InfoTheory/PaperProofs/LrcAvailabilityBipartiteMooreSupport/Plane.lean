import InfoTheory.PaperProofs.LrcAvailabilityBipartiteMooreSupport.Girth

/-! The incidence graph of a projective plane of order `r` attains `B*(r, 2, 5)`. -/

open Finset Module Configuration

namespace InfoTheory.PaperProofs.LrcAvailabilityBipartiteMoore

open scoped Classical

/-- The point-line incidence graph. -/
def incGraph (P L : Type*) [Membership P L] : SimpleGraph (P ⊕ L) where
  Adj x y := match x, y with
    | Sum.inl p, Sum.inr l => p ∈ l
    | Sum.inr l, Sum.inl p => p ∈ l
    | _, _ => False
  symm := ⟨by rintro (p | l) (p' | l') h <;> simpa using h⟩
  loopless := ⟨by rintro (p | l) h <;> simpa using h⟩

@[simp] theorem incGraph_ll {P L : Type*} [Membership P L] (p p' : P) :
    ¬ (incGraph P L).Adj (Sum.inl p) (Sum.inl p') := fun h => h
@[simp] theorem incGraph_rr {P L : Type*} [Membership P L] (l l' : L) :
    ¬ (incGraph P L).Adj (Sum.inr l) (Sum.inr l') := fun h => h
@[simp] theorem incGraph_lr {P L : Type*} [Membership P L] (p : P) (l : L) :
    (incGraph P L).Adj (Sum.inl p) (Sum.inr l) ↔ p ∈ l := Iff.rfl
@[simp] theorem incGraph_rl {P L : Type*} [Membership P L] (p : P) (l : L) :
    (incGraph P L).Adj (Sum.inr l) (Sum.inl p) ↔ p ∈ l := Iff.rfl

theorem incGraph_egirth (P L : Type*) [Membership P L] [ProjectivePlane P L] :
    ((5 + 1 : ℕ) : ℕ∞) ≤ (incGraph P L).egirth := by
  rw [SimpleGraph.le_egirth]
  intro a w hw
  have h3 := hw.three_le_length
  have heven : Even w.length := by
    let c : (incGraph P L).Coloring Bool := SimpleGraph.Coloring.mk (fun x => x.isLeft) (by
      rintro (p | l) (p' | l') h <;> simp_all [incGraph])
    exact (c.even_length_iff_congr w).mpr Iff.rfl
  have h4 : w.length ≠ 4 := by
    intro h
    have key : ∀ (p p' : P) (l l' : L), p ∈ l → p' ∈ l → p ∈ l' → p' ∈ l' → p = p' ∨ l = l' :=
      fun _ _ _ _ h1 h2 h3 h4 => Nondegenerate.eq_or_eq h1 h2 h3 h4
    have hnd := hw.support_nodup
    match w, h with
    | .cons (v := b) h1 (.cons (v := c) h2 (.cons (v := d) h3 (.cons h4 .nil))), _ =>
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
        List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
      rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;>
        rcases d with d | d <;> simp only [incGraph] at h1 h2 h3 h4
      · rcases key a c b d h1 h2 h4 h3 with e | e
        · exact hnd.2.1.2 (by rw [e])
        · exact hnd.1.2.1 (by rw [e])
      · rcases key b d a c h1 h4 h2 h3 with e | e
        · exact hnd.1.2.1 (by rw [e])
        · exact hnd.2.1.2 (by rw [e])
  have : 6 ≤ w.length := by
    obtain ⟨m, hm⟩ := heven; omega
  exact_mod_cast this

theorem incGraph_regular (P L : Type*) [Membership P L] [ProjectivePlane P L] [Fintype P]
    [Fintype L] : (incGraph P L).IsRegularOfDegree (ProjectivePlane.order P L + 1) := by
  rintro (p | l)
  · rw [← ProjectivePlane.lineCount_eq (L := L) p, lineCount, Nat.card_eq_fintype_card,
      Fintype.card_subtype, SimpleGraph.degree,
      ← Finset.card_map (Function.Embedding.inr : L ↪ P ⊕ L)]
    congr 1
    ext x; rw [SimpleGraph.mem_neighborFinset]; rcases x with x | x <;> simp
  · rw [← ProjectivePlane.pointCount_eq (P := P) l, pointCount, Nat.card_eq_fintype_card,
      Fintype.card_subtype, SimpleGraph.degree,
      ← Finset.card_map (Function.Embedding.inl : P ↪ P ⊕ L)]
    congr 1
    ext x; rw [SimpleGraph.mem_neighborFinset]; rcases x with x | x <;> simp

/-- A projective plane of order `r` gives attainment of `B*(r, 2, 5)`. -/
theorem plane_attains (P L : Type*) [Membership P L] [ProjectivePlane P L] [Fintype P]
    [Fintype L] {r : ℕ} (ho : ProjectivePlane.order P L = r) :
    IsGreatest (distSet (Bstar r 2 5) (5 * r - 4) r 2) (dMax (Bstar r 2 5) (5 * r - 4) r 2) ∧
    (dMax (Bstar r 2 5) (5 * r - 4) r 2 : ℤ) = boundD (Bstar r 2 5) (5 * r - 4) r := by
  have hr : 2 ≤ r := ho ▸ ProjectivePlane.one_lt_order P L
  have hreg := incGraph_regular P L
  rw [ho] at hreg
  have hc : Fintype.card (P ⊕ L) = 2 * ∑ i ∈ range (2 + 1), r ^ i := by
    rw [Fintype.card_sum, ProjectivePlane.card_points P L, ProjectivePlane.card_lines P L, ho]
    simp [Finset.sum_range_succ]; ring
  have hne : Nonempty (P ⊕ L) := Fintype.card_pos_iff.mp (by
    rw [hc]; simp [Finset.sum_range_succ])
  have h := girth_attains (incGraph P L) hr (by norm_num : 4 ≤ 5) hreg (incGraph_egirth P L)
    (moore_edges (incGraph P L) (s := 2) hreg hc)
  rw [show 1 + 5 * (r - 1) = 5 * r - 4 by omega] at h
  exact ⟨h.1, h.2.1⟩

/-- For every prime power `r`, `B*(r, 2, 5) = (r+1)(r²+r+1)` is attained at `k = 5r - 4`. -/
theorem prime_power_attains {r : ℕ} (hr : IsPrimePow r) :
    Bstar r 2 5 = (r + 1) * (r ^ 2 + r + 1) ∧
    IsGreatest (distSet (Bstar r 2 5) (5 * r - 4) r 2) (dMax (Bstar r 2 5) (5 * r - 4) r 2) ∧
    (dMax (Bstar r 2 5) (5 * r - 4) r 2 : ℤ) = boundD (Bstar r 2 5) (5 * r - 4) r := by
  refine ⟨by simp [Bstar, Finset.sum_range_succ]; ring, ?_⟩
  obtain ⟨p, e, hp, he, rfl⟩ := hr
  have := Fact.mk hp.nat_prime
  let K := GaloisField p e
  have : Finite K := inferInstance
  let _ : Fintype K := Fintype.ofFinite K
  let P := Projectivization K (Fin 3 → K)
  have : Finite P := inferInstance
  let _ : Fintype P := Fintype.ofFinite P
  refine plane_attains P P ?_
  have h1 := ProjectivePlane.card_points P P
  have h2 : Nat.card P = ∑ i ∈ range 3, Nat.card K ^ i :=
    Projectivization.card_of_finrank K (Fin 3 → K) (by simp)
  rw [GaloisField.card p e he.ne', Nat.card_eq_fintype_card, h1] at h2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one] at h2
  generalize ProjectivePlane.order P P = o at h2
  generalize p ^ e = q at h2
  rcases Nat.lt_trichotomy o q with h | h | h
  · nlinarith
  · exact h
  · nlinarith

/-- The Heawood case `r = 2`: `d_max(21, 6, 2, 2) = 12`. -/
theorem heawood_attains : Bstar 2 2 5 = 21 ∧ IsGreatest (distSet 21 6 2 2) 12 := by
  have h := prime_power_attains (r := 2) Nat.prime_two.isPrimePow
  have hB : Bstar 2 2 5 = 21 := by rw [h.1]; norm_num
  rw [hB] at h
  have hj : jPar (5 * 2 - 4) 2 = 5 := jPar_crit (r := 2) (j := 5) le_rfl
  have h2 := h.2.2
  rw [boundD, hj] at h2
  have h3 : dMax 21 (5 * 2 - 4) 2 2 = 12 := by norm_num at h2 ⊢; omega
  have h4 := h.2.1
  rw [h3] at h4
  exact ⟨hB, h4⟩

end InfoTheory.PaperProofs.LrcAvailabilityBipartiteMoore
