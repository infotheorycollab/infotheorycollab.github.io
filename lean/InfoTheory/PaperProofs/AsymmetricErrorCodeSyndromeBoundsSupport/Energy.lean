import InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBoundsSupport.Defs
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Lemma 2: difference energy identity and the 2-torsion group-order bound
-/

open Finset

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBounds

variable {ι G : Type*} [DecidableEq ι] [AddCommGroup G] [DecidableEq G]

/-- Ordered pairs `(i,j)` of distinct coordinates (the `N = n(n-1)` arcs). -/
abbrev arcs (U : Finset ι) : Finset (ι × ι) := U.offDiag

/-- Difference `a_i - a_j` of an arc `(i,j)`. -/
def adiff (a : ι → G) (p : ι × ι) : G := a p.1 - a p.2

/-- Arcs with difference `d`. -/
def arcsD (a : ι → G) (U : Finset ι) (d : G) : Finset (ι × ι) :=
  (arcs U).filter (fun p => adiff a p = d)

/-- Ordered difference multiplicity `r_a(d) = |{(i,j) : i ≠ j, a_i - a_j = d}|`. -/
def rmult (a : ι → G) (U : Finset ι) (d : G) : ℕ := (arcsD a U d).card

/-- Ordered three-term progressions `(u,v,w)` of distinct indices with `a_u + a_w = 2 a_v`. -/
def apTriples (a : ι → G) (U : Finset ι) : Finset (ι × ι × ι) :=
  (U ×ˢ U ×ˢ U).filter (fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
    a t.1 + a t.2.2 = 2 • a t.2.1)

/-- Progressions with common difference `d = a_v - a_u`. -/
def apD (a : ι → G) (U : Finset ι) (d : G) : Finset (ι × ι × ι) :=
  (apTriples a U).filter (fun t => a t.2.1 - a t.1 = d)

/-- `Π(a)`, the number of ordered three-term progressions. -/
def piCount (a : ι → G) (U : Finset ι) : ℕ := (apTriples a U).card

variable [Fintype G]

/-- Difference energy `E(a) = ∑_{d ≠ 0} r_a(d)^2`. -/
def energy (a : ι → G) (U : Finset ι) : ℕ := ∑ d ∈ univ.erase (0 : G), rmult a U d ^ 2

/-- Involutive difference count `I(a) = ∑_{d ≠ 0, 2d = 0} r_a(d)`. -/
def invCount (a : ι → G) (U : Finset ι) : ℕ :=
  ∑ d ∈ univ.filter (fun d : G => d ≠ 0 ∧ 2 • d = 0), rmult a U d

variable {a : ι → G} {U : Finset ι}

theorem syn_singleton (a : ι → G) (i : ι) : syn a {i} = a i := by simp [syn]

theorem syn_pair (a : ι → G) {i j : ι} (h : i ≠ j) : syn a {i, j} = a i + a j := by
  simp [syn, sum_pair h]

theorem Admissible.inj (hadm : Admissible a U) {i j : ι} (hi : i ∈ U) (hj : j ∈ U)
    (h : a i = a j) : i = j := by
  have := hadm {i} (by simpa) {j} (by simpa) (by simp) (by simp)
    (by rw [syn_singleton, syn_singleton, h])
  simpa using this

theorem Admissible.ne_zero (hadm : Admissible a U) {i : ι} (hi : i ∈ U) : a i ≠ 0 := by
  intro h
  have := hadm {i} (by simpa) ∅ (empty_subset _) (by simp) (by simp)
    (by rw [syn_singleton, syn_empty, h])
  simp at this

/-- Two arcs with the same difference that are neither equal, reversed, nor chained are
excluded by admissibility. -/
theorem Admissible.arc_cases (hadm : Admissible a U) {p q : ι × ι} (hp : p ∈ arcs U)
    (hq : q ∈ arcs U) (hd : adiff a p = adiff a q) (h1 : p ≠ q) (h3 : q.2 ≠ p.1) :
    q.1 = p.2 := by
  obtain ⟨i, j⟩ := p; obtain ⟨k, l⟩ := q
  simp only [mem_offDiag] at hp hq
  simp only [adiff] at hd
  simp only at h3 ⊢
  by_contra h4
  have hsum : syn a {i, l} = syn a {k, j} := by
    rw [syn_pair a (Ne.symm h3), syn_pair a h4]
    exact sub_eq_sub_iff_add_eq_add.1 hd
  have hs := hadm {i, l} (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> tauto)
    {k, j} (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> tauto)
    (card_le_two) (card_le_two) hsum
  have hi : i ∈ ({k, j} : Finset ι) := by rw [← hs]; simp
  have hl : l ∈ ({k, j} : Finset ι) := by rw [← hs]; simp
  simp at hi hl
  rcases hi with rfl | rfl
  · rcases hl with rfl | rfl
    · exact hq.2.2 rfl
    · exact h1 rfl
  · exact hp.2.2 rfl

/-- Per-difference identity `r(d)^2 = r(d) + [2d = 0] r(d) + 2 π(d)`. -/
theorem Admissible.sq_rmult (hadm : Admissible a U) (d : G) :
    rmult a U d ^ 2 = rmult a U d + (if 2 • d = 0 then rmult a U d else 0) +
      2 * (apD a U d).card := by
  set A := arcsD a U d with hA
  set S := A ×ˢ A with hSdef
  have hS : S.card = rmult a U d ^ 2 := by simp [S, rmult, card_product, sq, A]
  have memA : ∀ p, p ∈ A ↔ (p.1 ∈ U ∧ p.2 ∈ U ∧ p.1 ≠ p.2) ∧ a p.1 - a p.2 = d := by
    intro p; show p ∈ arcsD a U d ↔ _
    unfold arcsD; rw [Finset.mem_filter, Finset.mem_offDiag]; simp only [adiff, and_assoc]
  have h1 := card_filter_add_card_filter_not (s := S) (fun pq => pq.1 = pq.2)
  have hD1 : (S.filter fun pq => pq.1 = pq.2).card = rmult a U d := by
    refine card_nbij' (fun pq => pq.1) (fun p => (p, p)) ?_ ?_ ?_ ?_
    · intro pq hpq; rw [mem_coe, mem_filter, mem_product] at hpq
      exact hpq.1.1
    · intro p hp; rw [mem_coe, mem_filter, mem_product]; exact ⟨⟨hp, hp⟩, rfl⟩
    · intro pq hpq; rw [mem_coe, mem_filter] at hpq
      ext <;> simp [hpq.2]
    · intro p _; rfl
  set S1 := S.filter fun pq => ¬ pq.1 = pq.2
  have memS1 : ∀ pq, pq ∈ S1 ↔ (pq.1 ∈ A ∧ pq.2 ∈ A) ∧ ¬ pq.1 = pq.2 := by
    intro pq; simp [S1, S]
  have h2 := card_filter_add_card_filter_not (s := S1) (fun pq => pq.2 = pq.1.swap)
  have hD2 : (S1.filter fun pq => pq.2 = pq.1.swap).card =
      if 2 • d = 0 then rmult a U d else 0 := by
    split_ifs with h2d
    · have hdd : -d = d := by
        rw [two_nsmul] at h2d; exact (neg_eq_of_add_eq_zero_left h2d)
      refine card_nbij' (fun pq => pq.1) (fun p => (p, p.swap)) ?_ ?_ ?_ ?_
      · intro pq hpq; rw [mem_coe, mem_filter, memS1] at hpq
        exact hpq.1.1.1
      · intro p hp
        have hp' := (memA p).1 hp
        rw [mem_coe, mem_filter, memS1]
        refine ⟨⟨⟨hp, (memA _).2 ⟨⟨hp'.1.2.1, hp'.1.1, Ne.symm hp'.1.2.2⟩, ?_⟩⟩, ?_⟩, rfl⟩
        · simp only [Prod.fst_swap, Prod.snd_swap]; rw [← neg_sub, hp'.2, hdd]
        · intro h
          have := (Prod.ext_iff.1 h).1; simp only [Prod.fst_swap] at this
          exact hp'.1.2.2 this
      · intro pq hpq; rw [mem_coe, mem_filter] at hpq
        ext <;> simp [hpq.2]
      · intro p _; rfl
    · rw [card_eq_zero, filter_eq_empty_iff]
      intro pq hpq heq
      rw [memS1] at hpq
      have e1 := ((memA _).1 hpq.1.1).2
      have e2 := ((memA _).1 hpq.1.2).2
      rw [heq] at e2; simp only [Prod.fst_swap, Prod.snd_swap] at e2
      apply h2d; rw [two_nsmul]
      calc d + d = (a pq.1.1 - a pq.1.2) + (a pq.1.2 - a pq.1.1) := by rw [e1, e2]
        _ = 0 := by abel
  set S2 := S1.filter fun pq => ¬ pq.2 = pq.1.swap
  have h3 := card_filter_add_card_filter_not (s := S2) (fun pq => pq.2.2 = pq.1.1)
  have memS2 : ∀ pq, pq ∈ S2 ↔ (pq.1 ∈ A ∧ pq.2 ∈ A) ∧ pq.1 ≠ pq.2 ∧ pq.2 ≠ pq.1.swap := by
    intro pq; simp [S2, S1, S, and_assoc]
  have memT : ∀ t, t ∈ apD a U d ↔ (t.1 ∈ U ∧ t.2.1 ∈ U ∧ t.2.2 ∈ U) ∧
      (t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧ a t.1 + a t.2.2 = 2 • a t.2.1) ∧
      a t.2.1 - a t.1 = d := by
    intro t; simp [apD, apTriples, and_assoc]
  -- from the progression condition, the second step also has difference `d`
  have step2 : ∀ {u v w : ι}, a u + a w = 2 • a v → a v - a u = d → a w - a v = d := by
    intro u v w h e
    rw [two_nsmul] at h
    calc a w - a v = (a u + a w) - a v - a u := by abel
      _ = (a v + a v) - a v - a u := by rw [h]
      _ = d := by rw [← e]; abel
  have hD3 : (S2.filter fun pq => pq.2.2 = pq.1.1).card = (apD a U d).card := by
    refine card_nbij' (fun pq => (pq.1.2, pq.1.1, pq.2.1))
      (fun t => ((t.2.1, t.1), (t.2.2, t.2.1))) ?_ ?_ ?_ ?_
    · rintro ⟨⟨i, j⟩, ⟨k, l⟩⟩ hpq
      dsimp only at hpq ⊢
      rw [mem_coe, mem_filter, memS2, memA, memA] at hpq
      obtain ⟨⟨⟨⟨⟨hiU, hjU, hij⟩, hd1⟩, ⟨⟨hkU, hlU, hkl⟩, hd2⟩⟩, hne, hsw⟩, hli⟩ := hpq
      simp only at hli; subst hli
      rw [mem_coe, memT]
      refine ⟨⟨hjU, hiU, hkU⟩, ⟨Ne.symm hij, ?_, Ne.symm hkl, ?_⟩, hd1⟩
      · intro h; dsimp only at h; subst h; exact hsw rfl
      · rw [two_nsmul]
        calc a j + a k = (a k - a l) - (a l - a j) + (a l + a l) := by abel
          _ = a l + a l := by rw [hd1, hd2]; abel
    · rintro ⟨u, v, w⟩ ht
      dsimp only at ht ⊢
      rw [mem_coe, memT] at ht
      obtain ⟨⟨hu, hv, hw⟩, ⟨huv, huw, hvw, hap⟩, hd⟩ := ht
      rw [mem_coe, mem_filter, memS2, memA, memA]
      refine ⟨⟨⟨⟨⟨hv, hu, Ne.symm huv⟩, hd⟩, ⟨⟨hw, hv, Ne.symm hvw⟩, step2 hap hd⟩⟩, ?_, ?_⟩, rfl⟩
      · intro h; simp only [Prod.mk.injEq, Prod.swap_prod_mk] at h; grind
      · intro h; simp only [Prod.mk.injEq, Prod.swap_prod_mk] at h; grind
    · rintro ⟨⟨i, j⟩, ⟨k, l⟩⟩ hpq
      dsimp only at hpq ⊢
      rw [mem_coe, mem_filter] at hpq
      have e : l = i := hpq.2
      subst e; rfl
    · rintro ⟨u, v, w⟩ _; rfl
  have hD4 : (S2.filter fun pq => ¬ pq.2.2 = pq.1.1).card = (apD a U d).card := by
    refine card_nbij' (fun pq => (pq.2.2, pq.1.2, pq.1.1))
      (fun t => ((t.2.2, t.2.1), (t.2.1, t.1))) ?_ ?_ ?_ ?_
    · rintro ⟨⟨i, j⟩, ⟨k, l⟩⟩ hpq
      dsimp only at hpq ⊢
      have hpq' := hpq
      rw [mem_coe, mem_filter, memS2] at hpq'
      have hkj : k = j := hadm.arc_cases (p := (i, j)) (q := (k, l))
        (by have := hpq'.1.1.1; simp only [A, arcsD, mem_filter] at this; exact this.1)
        (by have := hpq'.1.1.2; simp only [A, arcsD, mem_filter] at this; exact this.1)
        (by have h1 := hpq'.1.1.1; have h2 := hpq'.1.1.2
            simp only [A, arcsD, mem_filter] at h1 h2; rw [h1.2, h2.2])
        hpq'.1.2.1 hpq'.2
      rw [mem_coe, mem_filter, memS2, memA, memA] at hpq
      obtain ⟨⟨⟨⟨⟨hiU, hjU, hij⟩, hd1⟩, ⟨⟨hkU, hlU, hkl⟩, hd2⟩⟩, hne, hsw⟩, hli⟩ := hpq
      subst hkj
      rw [mem_coe, memT]
      refine ⟨⟨hlU, hjU, hiU⟩, ⟨Ne.symm hkl, ?_, Ne.symm hij, ?_⟩, hd2⟩
      · intro h; dsimp only at h; subst h; exact hli rfl
      · rw [two_nsmul]
        calc a l + a i = (a i - a k) - (a k - a l) + (a k + a k) := by abel
          _ = a k + a k := by rw [hd1, hd2]; abel
    · rintro ⟨u, v, w⟩ ht
      dsimp only at ht ⊢
      rw [mem_coe, memT] at ht
      obtain ⟨⟨hu, hv, hw⟩, ⟨huv, huw, hvw, hap⟩, hd⟩ := ht
      rw [mem_coe, mem_filter, memS2, memA, memA]
      refine ⟨⟨⟨⟨⟨hw, hv, Ne.symm hvw⟩, step2 hap hd⟩, ⟨⟨hv, hu, Ne.symm huv⟩, hd⟩⟩, ?_, ?_⟩, ?_⟩
      · intro h; simp only [Prod.mk.injEq, Prod.swap_prod_mk] at h; grind
      · intro h; simp only [Prod.mk.injEq, Prod.swap_prod_mk] at h; grind
      · simp only; exact huw
    · rintro ⟨⟨i, j⟩, ⟨k, l⟩⟩ hpq
      dsimp only at hpq ⊢
      have hpq' := hpq
      rw [mem_coe, mem_filter, memS2] at hpq'
      have hkj : k = j := hadm.arc_cases (p := (i, j)) (q := (k, l))
        (by have := hpq'.1.1.1; simp only [A, arcsD, mem_filter] at this; exact this.1)
        (by have := hpq'.1.1.2; simp only [A, arcsD, mem_filter] at this; exact this.1)
        (by have h1 := hpq'.1.1.1; have h2 := hpq'.1.1.2
            simp only [A, arcsD, mem_filter] at h1 h2; rw [h1.2, h2.2])
        hpq'.1.2.1 hpq'.2
      rw [hkj]
    · rintro ⟨u, v, w⟩ _; rfl
  have hS1 : S1.card = (S1.filter fun pq => pq.2 = pq.1.swap).card + S2.card := h2.symm
  omega


theorem Admissible.adiff_ne_zero (hadm : Admissible a U) {p : ι × ι} (hp : p ∈ arcs U) :
    adiff a p ≠ 0 := by
  rw [mem_offDiag] at hp
  intro h; exact hp.2.2 (hadm.inj hp.1 hp.2.1 (sub_eq_zero.1 h))

theorem sum_rmult (hadm : Admissible a U) :
    ∑ d ∈ univ.erase (0 : G), rmult a U d = (arcs U).card := by
  rw [card_eq_sum_card_fiberwise (f := adiff a) (t := univ.erase (0 : G))]
  · rfl
  · intro p hp; simp only [coe_erase, coe_univ, Set.mem_diff, Set.mem_univ, Set.mem_singleton_iff,
      true_and]; exact hadm.adiff_ne_zero hp

theorem sum_apD (hadm : Admissible a U) :
    ∑ d ∈ univ.erase (0 : G), (apD a U d).card = piCount a U := by
  rw [piCount, card_eq_sum_card_fiberwise (f := fun t : ι × ι × ι => a t.2.1 - a t.1)
    (t := univ.erase (0 : G))]
  · rfl
  · intro t ht
    simp only [mem_coe, apTriples, mem_filter, mem_product] at ht
    simp only [coe_erase, coe_univ, Set.mem_diff, Set.mem_univ, Set.mem_singleton_iff, true_and]
    intro h
    exact ht.2.1 (hadm.inj ht.1.1 ht.1.2.1 (sub_eq_zero.1 h).symm)

/-- **Lemma 2(1), identity.** `E(a) = N + I(a) + 2 Π(a)`. -/
theorem Admissible.energy_eq (hadm : Admissible a U) :
    energy a U = (arcs U).card + invCount a U + 2 * piCount a U := by
  unfold energy
  rw [sum_congr rfl (fun d _ => hadm.sq_rmult d), sum_add_distrib, sum_add_distrib,
    sum_rmult hadm, ← mul_sum, sum_apD hadm, sum_ite, sum_const_zero, add_zero]
  congr 2
  unfold invCount
  apply sum_congr _ (fun _ _ => rfl)
  ext d; simp [and_comm]

/-- **Lemma 2(1), bound.** `Π(a) ≤ 2n`. -/
theorem Admissible.piCount_le (hadm : Admissible a U) : piCount a U ≤ 2 * U.card := by
  have hmaps : Set.MapsTo (fun t : ι × ι × ι => t.2.1) (apTriples a U) U := by
    intro t ht; simp only [mem_coe, apTriples, mem_filter, mem_product] at ht; exact ht.1.2.1
  rw [piCount, card_eq_sum_card_fiberwise hmaps, mul_comm, ← smul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro v _
  set F := (apTriples a U).filter (fun t => t.2.1 = v)
  rcases F.eq_empty_or_nonempty with h | ⟨t0, ht0⟩
  · rw [h]; simp
  · have hsub : F ⊆ {t0, (t0.2.2, v, t0.1)} := by
      intro t ht
      simp only [F, apTriples, mem_filter, mem_product] at ht ht0
      obtain ⟨⟨hu, hv, hw⟩, ⟨huv, huw, hvw, hap⟩⟩ := ht.1
      obtain ⟨⟨hu0, hv0, hw0⟩, ⟨huv0, huw0, hvw0, hap0⟩⟩ := ht0.1
      have hs : syn a {t.1, t.2.2} = syn a {t0.1, t0.2.2} := by
        rw [syn_pair a huw, syn_pair a huw0, hap, hap0, ht.2, ht0.2]
      have := hadm {t.1, t.2.2} (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
        {t0.1, t0.2.2} (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
        card_le_two card_le_two hs
      have h1 : t.1 ∈ ({t0.1, t0.2.2} : Finset ι) := by rw [← this]; simp
      have h2 : t.2.2 ∈ ({t0.1, t0.2.2} : Finset ι) := by rw [← this]; simp
      simp only [mem_insert, mem_singleton] at h1 h2 ⊢
      obtain ⟨u, v', w⟩ := t; obtain ⟨u0, v0, w0⟩ := t0
      have e1 : v' = v := ht.2
      have e0 : v0 = v := ht0.2
      simp only at *
      subst e1; subst e0
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> simp_all
    calc F.card ≤ ({t0, (t0.2.2, v, t0.1)} : Finset _).card := card_le_card hsub
      _ ≤ 2 := card_le_two

/-- **Lemma 2(1).** For admissible `a`, `E(a) = N + I(a) + 2Π(a)` and `0 ≤ Π(a) ≤ 2n`. -/
theorem lemma2_energy (hadm : Admissible a U) :
    energy a U = (arcs U).card + invCount a U + 2 * piCount a U ∧ piCount a U ≤ 2 * U.card :=
  ⟨hadm.energy_eq, hadm.piCount_le⟩

/-- `N = n(n-1)`. -/
theorem card_arcs (U : Finset ι) : (arcs U).card = U.card * (U.card - 1) := by
  rw [arcs, offDiag_card, Nat.mul_sub_one]

/-- Per-difference bound `r(d) ≤ [2d=0 ? 2 : 1] + π(d)`. -/
theorem Admissible.rmult_le (hadm : Admissible a U) (d : G) :
    rmult a U d ≤ (if 2 • d = 0 then 2 else 1) + (apD a U d).card := by
  have h := hadm.sq_rmult d
  split_ifs at h ⊢ with hd <;> nlinarith [h]

section Torsion

variable (a U)

open scoped Classical in
/-- The subgroup `K = ⟨a_i : i ∈ U⟩` generated by the labels, as a finset. -/
noncomputable def genSet : Finset G := univ.filter (fun g => g ∈ AddSubgroup.closure (a '' (U : Set ι)))

/-- `T_2(K) = |K[2]|`. -/
noncomputable def torsCard : ℕ := ((genSet a U).filter (fun g => 2 • g = 0)).card

/-- `|2K|`. -/
noncomputable def doubleCard : ℕ := ((genSet a U).image (fun g => 2 • g)).card

variable {a U}

theorem mem_genSet {g : G} : g ∈ genSet a U ↔ g ∈ AddSubgroup.closure (a '' (U : Set ι)) := by
  simp [genSet]

theorem label_mem_genSet {i : ι} (hi : i ∈ U) : a i ∈ genSet a U :=
  mem_genSet.2 (AddSubgroup.subset_closure ⟨i, hi, rfl⟩)

/-- `|K| = T_2(K) |2K|` (doubling is a homomorphism of `K` onto `2K` with kernel `K[2]`). -/
theorem card_genSet_eq : (genSet a U).card = torsCard a U * doubleCard a U := by
  have hmaps : Set.MapsTo (fun g : G => 2 • g) (genSet a U) ((genSet a U).image (fun g => 2 • g)) :=
    fun g hg => mem_coe.2 (mem_image_of_mem _ (mem_coe.1 hg))
  rw [card_eq_sum_card_fiberwise hmaps, doubleCard, mul_comm, ← smul_eq_mul, ← sum_const]
  apply sum_congr rfl
  intro y hy
  obtain ⟨g0, hg0, rfl⟩ := mem_image.1 hy
  refine card_nbij' (fun g => g - g0) (fun h => g0 + h) ?_ ?_ ?_ ?_
  · intro g hg
    simp only [mem_coe, mem_filter, mem_genSet] at hg ⊢
    exact ⟨sub_mem hg.1 (mem_genSet.1 hg0), by rw [two_nsmul, show g - g0 + (g - g0) = (g + g) - (g0 + g0) by abel, ← two_nsmul, ← two_nsmul, hg.2, sub_self]⟩
  · intro h hh
    simp only [mem_coe, mem_filter, mem_genSet] at hh ⊢
    exact ⟨add_mem (mem_genSet.1 hg0) hh.1, by rw [two_nsmul, show g0 + h + (g0 + h) = (g0 + g0) + (h + h) by abel, ← two_nsmul, ← two_nsmul, hh.2, add_zero]⟩
  · intro g _; simp
  · intro h _; simp

/-- **Lemma 2(2).** `|K| + T_2(K) ≥ n^2 - 3n + 2` (stated without subtraction), and
`|K| = T_2(K) |2K|`. -/
theorem lemma2_group_order (hadm : Admissible a U) :
    U.card * (U.card - 1) + 2 ≤ (genSet a U).card + torsCard a U + 2 * U.card ∧
      (genSet a U).card = torsCard a U * doubleCard a U := by
  refine ⟨?_, card_genSet_eq⟩
  have h0 : (0 : G) ∈ genSet a U := mem_genSet.2 (zero_mem _)
  -- all differences lie in `K \ {0}`
  have hsum : ∑ d ∈ (genSet a U).erase 0, rmult a U d = U.card * (U.card - 1) := by
    rw [← card_arcs, card_eq_sum_card_fiberwise (f := adiff a) (t := (genSet a U).erase 0)]
    · rfl
    · intro p hp
      have hp' := mem_offDiag.1 (mem_coe.1 hp)
      simp only [coe_erase, Set.mem_diff, mem_coe, Set.mem_singleton_iff]
      exact ⟨mem_genSet.2 (sub_mem (mem_genSet.1 (label_mem_genSet hp'.1))
        (mem_genSet.1 (label_mem_genSet hp'.2.1))), hadm.adiff_ne_zero hp⟩
  have hle : ∑ d ∈ (genSet a U).erase 0, rmult a U d ≤
      ∑ d ∈ (genSet a U).erase 0, ((if 2 • d = 0 then 2 else 1) + (apD a U d).card) :=
    sum_le_sum fun d _ => hadm.rmult_le d
  rw [sum_add_distrib] at hle
  have hpi : ∑ d ∈ (genSet a U).erase 0, (apD a U d).card ≤ piCount a U := by
    rw [← sum_apD hadm]
    exact sum_le_sum_of_subset (erase_subset_erase _ (subset_univ _))
  have hite : ∑ d ∈ (genSet a U).erase 0, (if 2 • d = 0 then 2 else 1) =
      ((genSet a U).card - 1) + (torsCard a U - 1) := by
    have : ∀ d ∈ (genSet a U).erase 0, (if 2 • d = 0 then 2 else 1) =
        1 + (if 2 • d = 0 then 1 else 0) := by
      intro d _; split_ifs <;> rfl
    rw [sum_congr rfl this, sum_add_distrib, sum_const, smul_eq_mul, mul_one, card_erase_of_mem h0,
      sum_boole, Nat.cast_id]
    congr 1
    unfold torsCard
    rw [filter_erase]
    convert card_erase_of_mem (s := (genSet a U).filter (fun g => 2 • g = 0)) (a := 0) (by simp [h0])
  have hT : 1 ≤ torsCard a U := card_pos.2 ⟨0, mem_filter.2 ⟨h0, nsmul_zero _⟩⟩
  have hK : 1 ≤ (genSet a U).card := card_pos.2 ⟨0, h0⟩
  have := hadm.piCount_le
  omega

end Torsion

end InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBounds
