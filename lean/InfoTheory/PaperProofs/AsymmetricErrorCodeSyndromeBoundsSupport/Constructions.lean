import InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBoundsSupport.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Admissible constructions: parabola and exponential (Ruzsa) labels; pigeonhole
-/

open Finset

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBounds

/-! ### Pigeonhole -/

/-- Some class has size at least `2^n/|G|`. -/
theorem exists_large_fiber {ι G : Type*} [DecidableEq ι] [AddCommGroup G] [Fintype G]
    [DecidableEq G] (a : ι → G) (U : Finset ι) :
    ∃ s, 2 ^ U.card ≤ Fintype.card G * (fiber a U s).card := by
  have hsum : ∑ s : G, (fiber a U s).card = 2 ^ U.card := by
    rw [← card_powerset]
    exact (card_eq_sum_card_fiberwise (f := syn a) (fun _ _ => mem_univ _)).symm
  by_contra h
  push Not at h
  have : ∑ s : G, Fintype.card G * (fiber a U s).card < ∑ _s : G, 2 ^ U.card :=
    sum_lt_sum_of_nonempty univ_nonempty fun s _ => h s
  rw [← mul_sum, hsum, sum_const, card_univ, smul_eq_mul] at this
  exact lt_irrefl _ this

/-- Pigeonhole restricted to a subset `S` of syndromes carrying `m` words. -/
theorem exists_large_fiber_in {ι G : Type*} [DecidableEq ι] [AddCommGroup G] [DecidableEq G]
    (a : ι → G) (U : Finset ι) (S : Finset G) (hS : S.Nonempty) (m : ℕ)
    (hm : m ≤ ∑ s ∈ S, (fiber a U s).card) :
    ∃ s ∈ S, m ≤ S.card * (fiber a U s).card := by
  by_contra h
  push Not at h
  have : ∑ s ∈ S, S.card * (fiber a U s).card < ∑ _s ∈ S, m :=
    sum_lt_sum_of_nonempty hS fun s hs => h s hs
  rw [← mul_sum, sum_const, smul_eq_mul] at this
  have := Nat.mul_le_mul_left S.card hm
  omega

/-! ### Padding short subsets to pairs -/

section Pad

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Every subset of size `≤ 2` of `U ⊆ ℕ \ {0}` is `{i,j} \ {0}` with `i, j ∈ U ∪ {0}`. -/
theorem pad_rep (f : ℕ → G) (hf0 : f 0 = 0) {U A : Finset ℕ} (h0 : 0 ∉ U) (hA : A ⊆ U)
    (hc : A.card ≤ 2) :
    ∃ i j, i ∈ insert 0 U ∧ j ∈ insert 0 U ∧ A = ({i, j} : Finset ℕ).erase 0 ∧
      syn f A = f i + f j := by
  interval_cases h : A.card
  · rw [card_eq_zero] at h; subst h
    exact ⟨0, 0, mem_insert_self _ _, mem_insert_self _ _, by simp, by simp [syn, hf0]⟩
  · obtain ⟨k, rfl⟩ := card_eq_one.1 h
    have hk : k ∈ U := hA (mem_singleton_self k)
    have hk0 : k ≠ 0 := fun e => h0 (e ▸ hk)
    refine ⟨0, k, mem_insert_self _ _, mem_insert_of_mem hk, ?_, ?_⟩
    · ext x; simp only [mem_erase, mem_insert, mem_singleton]; constructor
      · rintro rfl; exact ⟨hk0, Or.inr rfl⟩
      · rintro ⟨hx0, hx | hx⟩; exact absurd hx hx0; exact hx
    · simp [syn, hf0]
  · obtain ⟨k, l, hkl, rfl⟩ := card_eq_two.1 h
    have hk : k ∈ U := hA (by simp)
    have hl : l ∈ U := hA (by simp)
    have hk0 : k ≠ 0 := fun e => h0 (e ▸ hk)
    have hl0 : l ≠ 0 := fun e => h0 (e ▸ hl)
    refine ⟨k, l, mem_insert_of_mem hk, mem_insert_of_mem hl, ?_, ?_⟩
    · rw [erase_eq_of_notMem]; simp [hk0.symm, hl0.symm]
    · rw [syn, sum_pair hkl]

/-- Pair-sum uniqueness on `U ∪ {0}` (with `f 0 = 0`) implies admissibility on `U`. -/
theorem admissible_of_pairs (f : ℕ → G) (hf0 : f 0 = 0) {U : Finset ℕ} (h0 : 0 ∉ U)
    (huniq : ∀ i ∈ insert 0 U, ∀ j ∈ insert 0 U, ∀ i' ∈ insert 0 U, ∀ j' ∈ insert 0 U,
      f i + f j = f i' + f j' → (i = i' ∧ j = j') ∨ (i = j' ∧ j = i')) :
    Admissible f U := by
  intro A hA B hB hcA hcB hs
  obtain ⟨i, j, hi, hj, rfl, hsA⟩ := pad_rep f hf0 h0 hA hcA
  obtain ⟨i', j', hi', hj', rfl, hsB⟩ := pad_rep f hf0 h0 hB hcB
  rw [hsA, hsB] at hs
  rcases huniq i hi j hj i' hi' j' hj' hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · rw [pair_comm]

end Pad

/-- Multiset recovery from sum and product in a field. -/
theorem pair_of_sum_mul {K : Type*} [Field K] {x y x' y' : K} (hs : x + y = x' + y')
    (hp : x * y = x' * y') : (x = x' ∧ y = y') ∨ (x = y' ∧ y = x') := by
  have : (x - x') * (x - y') = 0 := by
    have hy : y = x' + y' - x := by rw [← hs]; ring
    have : (x - x') * (x - y') = x * x - x * (x' + y') + x' * y' := by ring
    rw [this, ← hp, hy]; ring
  rcases mul_eq_zero.1 this with h | h
  · left; refine ⟨sub_eq_zero.1 h, ?_⟩
    have := sub_eq_zero.1 h; rw [this] at hs; exact add_left_cancel hs
  · right; refine ⟨sub_eq_zero.1 h, ?_⟩
    have := sub_eq_zero.1 h; rw [this, add_comm x' y'] at hs; exact add_left_cancel hs

/-! ### The prime-field parabola -/

/-- Parabola labels `a_i = (i, i^2) ∈ 𝔽_q^2`. -/
def parab (q : ℕ) (i : ℕ) : ZMod q × ZMod q := ((i : ZMod q), (i : ZMod q) ^ 2)

theorem natCast_inj_of_lt {q i j : ℕ} (hi : i < q) (hj : j < q) (h : (i : ZMod q) = j) :
    i = j := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h

/-- **Parabola admissibility.** For an odd prime `q` and `n < q`, `(i, i^2)_{1 ≤ i ≤ n}` is
admissible in `𝔽_q^2`. -/
theorem parab_admissible (q : ℕ) [hq : Fact q.Prime] (hq2 : q ≠ 2) (n : ℕ) (hn : n < q) :
    Admissible (parab q) (Icc 1 n) := by
  have h0 : (0 : ℕ) ∉ Icc 1 n := by simp
  refine admissible_of_pairs (parab q) (by simp [parab]) h0 ?_
  have hlt : ∀ i ∈ insert 0 (Icc 1 n), i < q := by
    intro i hi; simp only [mem_insert, mem_Icc] at hi; omega
  have h2 : (2 : ZMod q) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have := (Nat.prime_dvd_prime_iff_eq hq.out Nat.prime_two).1 this
    exact hq2 this
  intro i hi j hj i' hi' j' hj' h
  simp only [parab, Prod.mk_add_mk, Prod.mk.injEq] at h
  obtain ⟨hs, hsq⟩ := h
  have hp : (i : ZMod q) * j = i' * j' := by
    have e1 : 2 * ((i : ZMod q) * j) = (i + j) ^ 2 - (i ^ 2 + j ^ 2) := by ring
    have e2 : 2 * ((i' : ZMod q) * j') = (i' + j') ^ 2 - (i' ^ 2 + j' ^ 2) := by ring
    have : 2 * ((i : ZMod q) * j) = 2 * ((i' : ZMod q) * j') := by rw [e1, e2, hs, hsq]
    exact mul_left_cancel₀ h2 this
  rcases pair_of_sum_mul hs hp with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact Or.inl ⟨natCast_inj_of_lt (hlt i hi) (hlt i' hi') e1,
      natCast_inj_of_lt (hlt j hj) (hlt j' hj') e2⟩
  · exact Or.inr ⟨natCast_inj_of_lt (hlt i hi) (hlt j' hj') e1,
      natCast_inj_of_lt (hlt j hj) (hlt i' hi') e2⟩

/-! ### Exponential labels `(c·i, g^i - 1)` in `ℤ_{c(q-1)} × 𝔽_q` -/

/-- Exponential labels with multiplier `c` (the paper uses `c = 1` in Theorem 1(2) and `c = 2`
for the even labels of Theorem 5). -/
def expLab (q c : ℕ) (g : ZMod q) (i : ℕ) : ZMod (c * (q - 1)) × ZMod q :=
  (((c * i : ℕ) : ZMod (c * (q - 1))), g ^ i - 1)

/-- A primitive root exists in `𝔽_q`. -/
theorem exists_primitive_root (q : ℕ) [Fact q.Prime] : ∃ g : ZMod q, orderOf g = q - 1 := by
  obtain ⟨u, hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod q)ˣ)
  refine ⟨u, ?_⟩
  rw [orderOf_units, hu, Nat.card_eq_fintype_card, ZMod.card_units]

theorem expLab_zero (q c : ℕ) (g : ZMod q) : expLab q c g 0 = 0 := by simp [expLab]

/-- **Exponential-label admissibility.** If `orderOf g = q - 1`, `1 ≤ c`, and `n ≤ q - 2`, then
`(c i, g^i - 1)_{1 ≤ i ≤ n}` is admissible in `ℤ_{c(q-1)} × 𝔽_q`. -/
theorem expLab_admissible (q : ℕ) [hq : Fact q.Prime] (c : ℕ) (hc : 1 ≤ c) (g : ZMod q)
    (hg : orderOf g = q - 1) (n : ℕ) (hn : n + 2 ≤ q) :
    Admissible (expLab q c g) (Icc 1 n) := by
  have h0 : (0 : ℕ) ∉ Icc 1 n := by simp
  refine admissible_of_pairs (expLab q c g) (expLab_zero q c g) h0 ?_
  have hlt : ∀ i ∈ insert 0 (Icc 1 n), i < q - 1 := by
    intro i hi; simp only [mem_insert, mem_Icc] at hi; omega
  have hg0 : g ≠ 0 := by
    intro h; rw [h, orderOf_eq_zero_iff'.2] at hg
    · have := hq.out.two_le; omega
    · intro k hk; simp [zero_pow hk.ne']
  have hgfin : IsOfFinOrder g := orderOf_pos_iff.1 (by rw [hg]; have := hq.out.two_le; omega)
  have hinj : ∀ i j, i < q - 1 → j < q - 1 → g ^ i = g ^ j → i = j := by
    intro i j hi hj h
    rw [hgfin.pow_eq_pow_iff_modEq, hg] at h
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h
  intro i hi j hj i' hi' j' hj' h
  simp only [expLab, Prod.mk_add_mk, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hs : g ^ i + g ^ j = g ^ i' + g ^ j' := by linear_combination h2
  have hp : g ^ i * g ^ j = g ^ i' * g ^ j' := by
    rw [← pow_add, ← pow_add, hgfin.pow_eq_pow_iff_modEq, hg]
    rw [← Nat.cast_add, ← Nat.cast_add, ZMod.natCast_eq_natCast_iff, ← mul_add,
      ← mul_add] at h1
    exact Nat.ModEq.mul_left_cancel' (by omega) h1
  rcases pair_of_sum_mul hs hp with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact Or.inl ⟨hinj _ _ (hlt i hi) (hlt i' hi') e1, hinj _ _ (hlt j hj) (hlt j' hj') e2⟩
  · exact Or.inr ⟨hinj _ _ (hlt i hi) (hlt j' hj') e1, hinj _ _ (hlt j hj) (hlt i' hi') e2⟩

/-- `ℤ_m × ℤ_k` is cyclic for coprime `m, k ≥ 1`. -/
theorem zmod_prod_cyclic (m k : ℕ) [NeZero m] [NeZero k] (h : m.Coprime k) :
    IsAddCyclic (ZMod m × ZMod k) := by
  rw [AddGroup.isAddCyclic_prod_iff]
  refine ⟨inferInstance, inferInstance, ?_⟩
  rwa [Nat.card_zmod, Nat.card_zmod]

/-- **Theorem 1(2), finite constructions.** For an odd prime `q` and `n < q`, the parabola is
admissible in the odd-order group `𝔽_q^2` and has a class of size `≥ 2^n/q^2`; for a prime `q`,
a primitive root `g` and `n ≤ q - 2`, the exponential labels are admissible in the cyclic group
`ℤ_{q-1} × 𝔽_q` of order `q(q-1)` and have a class of size `≥ 2^n/(q(q-1))`. -/
theorem thm1_constructions :
    (∀ (q : ℕ) [Fact q.Prime], q ≠ 2 → ∀ n, n < q →
      Admissible (parab q) (Icc 1 n) ∧ Odd (Fintype.card (ZMod q × ZMod q)) ∧
      ∃ s, 2 ^ n ≤ q ^ 2 * (fiber (parab q) (Icc 1 n) s).card) ∧
    (∀ (q : ℕ) [Fact q.Prime], ∃ g : ZMod q, orderOf g = q - 1 ∧ ∀ n, n + 2 ≤ q →
      Admissible (expLab q 1 g) (Icc 1 n) ∧ IsAddCyclic (ZMod (1 * (q - 1)) × ZMod q) ∧
      ∃ s, 2 ^ n ≤ q * (q - 1) * (fiber (expLab q 1 g) (Icc 1 n) s).card) := by
  refine ⟨fun q hq hq2 n hn => ⟨parab_admissible q hq2 n hn, ?_, ?_⟩, fun q hq => ?_⟩
  · rw [Fintype.card_prod, ZMod.card]
    exact (hq.out.eq_two_or_odd'.resolve_left hq2).mul (hq.out.eq_two_or_odd'.resolve_left hq2)
  · obtain ⟨s, hs⟩ := exists_large_fiber (parab q) (Icc 1 n)
    refine ⟨s, ?_⟩
    rw [Fintype.card_prod, ZMod.card, Nat.card_Icc] at hs
    simpa [sq] using hs
  · obtain ⟨g, hg⟩ := exists_primitive_root q
    have hq2 := hq.out.two_le
    refine ⟨g, hg, fun n hn => ⟨expLab_admissible q 1 le_rfl g hg n hn, ?_, ?_⟩⟩
    · haveI : NeZero (1 * (q - 1)) := ⟨by omega⟩
      haveI : NeZero q := ⟨by omega⟩
      apply zmod_prod_cyclic
      rw [one_mul]
      have : (q - 1).Coprime (q - 1 + 1) := Nat.coprime_self_add_right.2 (Nat.coprime_one_right _)
      rwa [Nat.sub_add_cancel (by omega)] at this
    · haveI : NeZero (1 * (q - 1)) := ⟨by omega⟩
      obtain ⟨s, hs⟩ := exists_large_fiber (expLab q 1 g) (Icc 1 n)
      refine ⟨s, ?_⟩
      have hc : Fintype.card (ZMod (1 * (q - 1)) × ZMod q) = q * (q - 1) := by
        rw [Fintype.card_prod, ZMod.card, ZMod.card]; ring
      rw [hc, Nat.card_Icc, Nat.add_sub_cancel] at hs
      exact hs

end InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBounds
