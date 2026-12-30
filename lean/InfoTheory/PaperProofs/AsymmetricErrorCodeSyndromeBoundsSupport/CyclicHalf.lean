import InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBoundsSupport.Constructions
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fin.VecNotation

/-!
# Theorem 5 (finite-`p` statement): the nonadmissible cyclic coefficient `1/2`
-/

open Finset

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBounds

namespace CyclicHalf

variable (p : ℕ) [hp : Fact p.Prime]

/-- The group `ℤ_{2(p-1)} × 𝔽_p`. -/
abbrev GG := ZMod (2 * (p - 1)) × ZMod p

/-- Odd labels `v_k = (1, -1 + w_k)`. -/
def oddLab (w : Fin 4 → ZMod p) (k : Fin 4) : GG p := (1, -1 + w k)

/-- Full label map on `ℕ ⊕ Fin 4`: even labels `u_i` on the left, odd labels on the right. -/
def lab (g : ZMod p) (w : Fin 4 → ZMod p) : ℕ ⊕ Fin 4 → GG p :=
  Sum.elim (expLab p 2 g) (oddLab p w)

/-- Index set: `u_1,…,u_{n-4}` and `v_1,…,v_4`. -/
def UU (n : ℕ) : Finset (ℕ ⊕ Fin 4) := (Icc 1 (n - 4)).disjSum univ

theorem card_UU (n : ℕ) (hn : 4 ≤ n) : (UU n).card = n := by
  rw [UU, card_disjSum, Nat.card_Icc, card_univ, Fintype.card_fin]; omega

variable {p}

theorem syn_lab (g : ZMod p) (w : Fin 4 → ZMod p) (A : Finset (ℕ ⊕ Fin 4)) :
    syn (lab p g w) A = syn (expLab p 2 g) A.toLeft + syn (oddLab p w) A.toRight := by
  conv_lhs => rw [← toLeft_disjSum_toRight (u := A)]
  rw [syn, sum_disjSum]; rfl

theorem syn_oddLab (w : Fin 4 → ZMod p) (B : Finset (Fin 4)) :
    syn (oddLab p w) B = ((B.card : ZMod (2 * (p - 1))), ∑ k ∈ B, (-1 + w k)) := by
  simp only [syn, oddLab]
  ext
  · rw [Prod.fst_sum]; simp
  · rw [Prod.snd_sum]

theorem two_dvd_mod : 2 ∣ 2 * (p - 1) := dvd_mul_right 2 _

/-- Parity of the first coordinate. -/
def par : GG p →+ ZMod 2 :=
  (ZMod.castHom (two_dvd_mod (p := p)) (ZMod 2)).toAddMonoidHom.comp (AddMonoidHom.fst _ _)

theorem par_expLab (g : ZMod p) (i : ℕ) : par (expLab p 2 g i) = 0 := by
  simp only [par, expLab, AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.coe_fst,
    RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, map_natCast]
  push_cast
  rw [show (2 : ZMod 2) = 0 from rfl, zero_mul]

theorem par_syn (g : ZMod p) (w : Fin 4 → ZMod p) (A : Finset (ℕ ⊕ Fin 4)) :
    par (syn (lab p g w) A) = (A.toRight.card : ZMod 2) := by
  rw [syn_lab, map_add, syn, syn, map_sum, map_sum]
  simp only [par_expLab, sum_const_zero, zero_add]
  simp only [par, oddLab, AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.coe_fst,
    RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, map_one, sum_const, nsmul_eq_mul,
    mul_one]

/-- Pair-sum recovery along `ℤ_{2(p-1)}`: `2a ≡ 2b (mod 2(p-1))` implies `a ≡ b (mod p-1)`. -/
theorem modEq_of_two_mul {a b : ℕ}
    (h : ((2 * a : ℕ) : ZMod (2 * (p - 1))) = ((2 * b : ℕ) : ZMod (2 * (p - 1)))) :
    a ≡ b [MOD p - 1] := by
  rw [ZMod.natCast_eq_natCast_iff] at h
  exact Nat.ModEq.mul_left_cancel' (by norm_num) h

/-- Single-element padding: a subset of size `≤ 1` of `U ⊆ ℕ \ {0}`. -/
theorem pad_one {G : Type*} [AddCommGroup G] (f : ℕ → G) (hf0 : f 0 = 0) {U A : Finset ℕ}
    (hA : A ⊆ U) (hc : A.card ≤ 1) : ∃ i ∈ insert 0 U, syn f A = f i := by
  interval_cases h : A.card
  · rw [card_eq_zero] at h; subst h; exact ⟨0, mem_insert_self _ _, by simp [syn, hf0]⟩
  · obtain ⟨k, rfl⟩ := card_eq_one.1 h
    exact ⟨k, mem_insert_of_mem (hA (mem_singleton_self k)), by simp [syn]⟩

/-- Hypotheses on `(g, w)`. -/
structure Good (g : ZMod p) (w : Fin 4 → ZMod p) : Prop where
  ord : orderOf g = p - 1
  inj : Function.Injective w
  nsq : ∀ k l : Fin 4, k ≠ l → ¬ IsSquare ((w k + w l) ^ 2 - 4 * g)
  pair : w 0 + w 1 = w 2 + w 3

theorem lt_of_mem_insert {n i : ℕ} (hnp : n ≤ p + 2) (hi : i ∈ insert 0 (Icc 1 (n - 4))) :
    i < p - 1 := by
  have := hp.out.two_le
  simp only [mem_insert, mem_Icc] at hi; omega

theorem pow_inj {g : ZMod p} (hg : orderOf g = p - 1) {i j : ℕ} (hi : i < p - 1)
    (hj : j < p - 1) (h : i ≡ j [MOD p - 1]) : i = j := by
  rwa [Nat.ModEq, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h

/-- **Collision classification.** Every disjoint short-sum collision uses exactly two odd labels on
each side. -/
theorem collision_class {g : ZMod p} {w : Fin 4 → ZMod p} (hG : Good g w) {n : ℕ}
    (hnp : n ≤ p + 2) {A B : Finset (ℕ ⊕ Fin 4)} (hc : IsCollision (lab p g w) (UU n) A B) :
    A.toRight.card = 2 ∧ B.toRight.card = 2 := by
  have hp2 := hp.out.two_le
  obtain ⟨hAU, hBU, hdis, hne, hcA, hcB, hs⟩ := hc
  have hAU' := subset_disjSum.1 hAU
  have hBU' := subset_disjSum.1 hBU
  have hA2 := card_toLeft_add_card_toRight (u := A)
  have hB2 := card_toLeft_add_card_toRight (u := B)
  -- parity
  have hpar := congrArg par hs
  rw [par_syn, par_syn] at hpar
  have hparity : A.toRight.card % 2 = B.toRight.card % 2 := by
    have := (ZMod.natCast_eq_natCast_iff' _ _ 2).1 hpar; exact this
  rw [syn_lab, syn_lab, syn_oddLab, syn_oddLab] at hs
  have hadmU : Admissible (expLab p 2 g) (Icc 1 (n - 4)) :=
    expLab_admissible p 2 (by norm_num) g hG.ord (n - 4) (by omega)
  have hdisR : Disjoint A.toRight B.toRight := by
    rw [disjoint_left]; intro k hkA hkB
    exact disjoint_left.1 hdis (mem_toRight.1 hkA) (mem_toRight.1 hkB)
  -- the `(2,0)` case
  have case20 : ∀ A B : Finset (ℕ ⊕ Fin 4), A.toLeft ⊆ Icc 1 (n - 4) →
      B.toLeft ⊆ Icc 1 (n - 4) → A.toRight.card = 2 → A.toLeft.card = 0 →
      B.toRight.card = 0 → B.toLeft.card ≤ 2 →
      syn (expLab p 2 g) A.toLeft +
        ((A.toRight.card : ZMod (2 * (p - 1))), ∑ k ∈ A.toRight, (-1 + w k)) =
      syn (expLab p 2 g) B.toLeft +
        ((B.toRight.card : ZMod (2 * (p - 1))), ∑ k ∈ B.toRight, (-1 + w k)) → False := by
    intro A B hAl hBl hAr hAl0 hBr hBl2 h
    obtain ⟨k, l, hkl, hkl'⟩ := card_eq_two.1 hAr
    rw [card_eq_zero] at hAl0 hBr
    rw [hAl0, hBr, hkl', syn_empty] at h
    obtain ⟨i, j, hi, hj, -, hsB⟩ := pad_rep (expLab p 2 g) (expLab_zero p 2 g)
      (by simp) hBl hBl2
    rw [hsB] at h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero, expLab, card_pair hkl,
      sum_pair hkl, card_empty, sum_empty, Nat.cast_zero, add_zero, zero_add] at h1 h2
    have h1' : ((2 * 1 : ℕ) : ZMod (2 * (p - 1))) = ((2 * (i + j) : ℕ) : ZMod (2 * (p - 1))) := by
      push_cast at h1 ⊢; linear_combination h1
    have hm := modEq_of_two_mul h1'
    have hprod : g ^ i * g ^ j = g := by
      rw [← pow_add]
      conv_rhs => rw [← pow_one g]
      have hgfin : IsOfFinOrder g := orderOf_pos_iff.1 (by rw [hG.ord]; omega)
      rw [hgfin.pow_eq_pow_iff_modEq, hG.ord]; exact hm.symm
    have hsum : g ^ i + g ^ j = w k + w l := by linear_combination -h2
    apply hG.nsq k l hkl
    refine ⟨2 * g ^ i - (w k + w l), ?_⟩
    linear_combination 4 * hprod - 4 * g ^ i * hsum
  -- main case split
  have hAr2 : A.toRight.card ≤ 2 := by omega
  have hBr2 : B.toRight.card ≤ 2 := by omega
  interval_cases hra : A.toRight.card <;> interval_cases hrb : B.toRight.card <;>
    simp only [Nat.reduceMod] at hparity <;> try omega
  · -- (0,0)
    exfalso
    rw [card_eq_zero] at hra hrb
    rw [hra, hrb] at hs
    simp only [card_empty, sum_empty, Nat.cast_zero, add_zero] at hs
    have hs' : syn (expLab p 2 g) A.toLeft = syn (expLab p 2 g) B.toLeft := by
      have := congrArg id hs
      simpa [Prod.ext_iff] using this
    have heq := hadmU _ hAU'.1 _ hBU'.1 (by omega) (by omega) hs'
    have hAB : A = B := by
      rw [← toLeft_disjSum_toRight (u := A), ← toLeft_disjSum_toRight (u := B), heq, hra, hrb]
    subst hAB
    rw [disjoint_self_iff_empty] at hdis
    rw [hdis, union_empty] at hne
    exact not_nonempty_empty hne
  · -- (0,2)
    exact (case20 B A hBU'.1 hAU'.1 hrb (by omega) hra (by omega) (by rw [hrb, hra]; exact hs.symm)).elim
  · -- (1,1)
    exfalso
    obtain ⟨k, hk⟩ := card_eq_one.1 hra
    obtain ⟨l, hl⟩ := card_eq_one.1 hrb
    obtain ⟨i, hi, hsi⟩ := pad_one (expLab p 2 g) (expLab_zero p 2 g) hAU'.1 (by omega)
    obtain ⟨j, hj, hsj⟩ := pad_one (expLab p 2 g) (expLab_zero p 2 g) hBU'.1 (by omega)
    rw [hsi, hsj, hk, hl] at hs
    simp only [expLab, card_singleton, sum_singleton, Prod.mk_add_mk, Prod.mk.injEq,
      Nat.cast_one] at hs
    obtain ⟨h1, h2⟩ := hs
    have h1' : ((2 * i : ℕ) : ZMod (2 * (p - 1))) = ((2 * j : ℕ) : ZMod (2 * (p - 1))) :=
      add_right_cancel h1
    have hij := pow_inj hG.ord (lt_of_mem_insert hnp hi) (lt_of_mem_insert hnp hj)
      (modEq_of_two_mul h1')
    subst hij
    have hkl : w k = w l := by linear_combination h2
    have := hG.inj hkl
    subst this
    rw [hk, hl] at hdisR
    exact disjoint_singleton.1 hdisR rfl
  · -- (2,0)
    exact (case20 A B hAU'.1 hBU'.1 hra (by omega) hrb (by omega) (by rw [hra, hrb]; exact hs)).elim

/-! ### Odd classes are valid; one even class is invalid -/

theorem odd_class_valid {g : ZMod p} {w : Fin 4 → ZMod p} (hG : Good g w) {n : ℕ}
    (hnp : n ≤ p + 2) (s : GG p) (hs : par s = 1) :
    IsTwoAEC (fiber (lab p g w) (UU n) s) := by
  rw [lemma1_valid_iff]
  intro A B hc x hx
  obtain ⟨hA2, hB2⟩ := collision_class hG hnp hc
  have hdisR : Disjoint A.toRight B.toRight := by
    rw [disjoint_left]; intro k hkA hkB
    exact disjoint_left.1 hc.2.2.1 (mem_toRight.1 hkA) (mem_toRight.1 hkB)
  have hxpar : (x.toRight.card : ZMod 2) = 1 := by
    rw [← par_syn g w x, (mem_fiber.1 hx).2, hs]
  have hABr : A.toRight ∪ B.toRight = univ := by
    apply eq_univ_of_card
    rw [card_union_of_disjoint hdisR, hA2, hB2]; rfl
  have hcover : ∀ k : Fin 4, Sum.inr k ∈ A ∪ B := by
    intro k
    have : k ∈ A.toRight ∪ B.toRight := hABr ▸ mem_univ k
    rcases mem_union.1 this with h1 | h1
    · exact mem_union_left _ (mem_toRight.1 h1)
    · exact mem_union_right _ (mem_toRight.1 h1)
  have key : ∀ C : Finset (ℕ ⊕ Fin 4), x ∩ (A ∪ B) = C → x.toRight = C.toRight := by
    intro C h
    ext k; simp only [mem_toRight]; constructor
    · intro hk
      have : Sum.inr k ∈ x ∩ (A ∪ B) := mem_inter.2 ⟨hk, hcover k⟩
      rwa [h] at this
    · intro hk
      have : Sum.inr k ∈ x ∩ (A ∪ B) := by rw [h]; exact hk
      exact (mem_inter.1 this).1
  constructor
  · intro h
    rw [key A h, hA2] at hxpar
    exact absurd hxpar (by decide)
  · intro h
    rw [key B h, hB2] at hxpar
    exact absurd hxpar (by decide)

theorem pair_sets_mem (n : ℕ) (k l : Fin 4) : ({Sum.inr k, Sum.inr l} : Finset (ℕ ⊕ Fin 4)) ⊆ UU n := by
  intro z hz
  simp only [mem_insert, mem_singleton] at hz
  rcases hz with rfl | rfl <;> simp [UU]

theorem syn_pair_eq {g : ZMod p} {w : Fin 4 → ZMod p} (hG : Good g w) :
    syn (lab p g w) {Sum.inr 0, Sum.inr 1} = syn (lab p g w) {Sum.inr 2, Sum.inr 3} := by
  rw [syn, syn, sum_pair (by decide), sum_pair (by decide)]
  simp only [lab, Sum.elim_inr, oddLab, Prod.mk_add_mk]
  congr 1
  linear_combination hG.pair

theorem not_admissible {g : ZMod p} {w : Fin 4 → ZMod p} (hG : Good g w) (n : ℕ) :
    ¬ Admissible (lab p g w) (UU n) := by
  intro h
  have := h _ (pair_sets_mem n 0 1) _ (pair_sets_mem n 2 3) (card_le_two) (card_le_two)
    (syn_pair_eq hG)
  revert this; decide

theorem even_class_invalid {g : ZMod p} {w : Fin 4 → ZMod p} (hG : Good g w) (n : ℕ) :
    ¬ IsTwoAEC (fiber (lab p g w) (UU n) (syn (lab p g w) {Sum.inr 0, Sum.inr 1})) := by
  intro h
  have h1 : ({Sum.inr 0, Sum.inr 1} : Finset (ℕ ⊕ Fin 4)) ∈
      fiber (lab p g w) (UU n) (syn (lab p g w) {Sum.inr 0, Sum.inr 1}) :=
    mem_fiber.2 ⟨pair_sets_mem n 0 1, rfl⟩
  have h2 : ({Sum.inr 2, Sum.inr 3} : Finset (ℕ ⊕ Fin 4)) ∈
      fiber (lab p g w) (UU n) (syn (lab p g w) {Sum.inr 0, Sum.inr 1}) :=
    mem_fiber.2 ⟨pair_sets_mem n 2 3, (syn_pair_eq hG).symm⟩
  have := h _ h1 _ h2 (by decide)
  revert this; unfold dA; decide

/-! ### Counting odd words and odd syndromes -/

/-- Toggling `i0` with `π(a_{i0}) = 1` pairs odd and even words. -/
theorem card_odd_words {ι G : Type*} [DecidableEq ι] [AddCommGroup G] [DecidableEq G]
    (a : ι → G) (U : Finset ι) (π : G →+ ZMod 2) {i0 : ι} (hi0 : i0 ∈ U)
    (hπ : π (a i0) = 1) :
    2 * (U.powerset.filter (fun x => π (syn a x) = 1)).card = 2 ^ U.card := by
  set O := U.powerset.filter (fun x => π (syn a x) = 1)
  set E := U.powerset.filter (fun x => ¬ π (syn a x) = 1)
  have htot : O.card + E.card = 2 ^ U.card := by
    rw [card_filter_add_card_filter_not, card_powerset]
  set τ : Finset ι → Finset ι := fun x => if i0 ∈ x then x.erase i0 else insert i0 x
  have hττ : ∀ x, τ (τ x) = x := by
    intro x; by_cases h : i0 ∈ x
    · simp [τ, h, insert_erase h]
    · simp [τ, h, erase_insert h]
  have hz : ∀ z : ZMod 2, z ≠ 1 ↔ z = 0 := by decide
  have hpar : ∀ x, π (syn a (τ x)) = π (syn a x) + 1 := by
    intro x
    by_cases h : i0 ∈ x
    · simp only [τ, h, if_true]
      have e : syn a x = syn a (x.erase i0) + a i0 := by
        rw [syn, syn, ← sum_erase_add _ _ h]
      rw [e, map_add, hπ, add_assoc]
      rw [show (1 : ZMod 2) + 1 = 0 from rfl, add_zero]
    · simp only [τ, h, if_false]
      rw [syn, sum_insert h, ← syn, add_comm, map_add, hπ]
  have hsub : ∀ x ∈ U.powerset, τ x ∈ U.powerset := by
    intro x hx; rw [mem_powerset] at hx ⊢
    by_cases h : i0 ∈ x
    · simp only [τ, h, if_true]; exact (erase_subset _ _).trans hx
    · simp only [τ, h, if_false]; exact insert_subset hi0 hx
  have hinj : ∀ S : Finset (Finset ι), Set.InjOn τ S := fun S x _ y _ h => by
    rw [← hττ x, h, hττ y]
  have h1 : O.card ≤ E.card := by
    refine card_le_card_of_injOn τ (fun x hx => ?_) (hinj _)
    rw [mem_coe, mem_filter] at hx ⊢
    refine ⟨hsub x hx.1, ?_⟩
    rw [hpar, hx.2]; decide
  have h2 : E.card ≤ O.card := by
    refine card_le_card_of_injOn τ (fun x hx => ?_) (hinj _)
    rw [mem_coe, mem_filter] at hx ⊢
    refine ⟨hsub x hx.1, ?_⟩
    rw [hpar, (hz _).1 hx.2]; rfl
  omega

/-- Translating by `t` with `π t = 1` pairs odd and even group elements. -/
theorem card_odd_elems {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (π : G →+ ZMod 2) {t : G} (ht : π t = 1) :
    2 * (univ.filter (fun s => π s = 1)).card = Fintype.card G := by
  set O := (univ : Finset G).filter (fun s => π s = 1)
  set E := (univ : Finset G).filter (fun s => ¬ π s = 1)
  have htot : O.card + E.card = Fintype.card G := by
    rw [card_filter_add_card_filter_not, card_univ]
  have hz : ∀ z : ZMod 2, z ≠ 1 ↔ z = 0 := by decide
  have hinj : ∀ S : Finset G, Set.InjOn (· + t) S := fun S x _ y _ h => add_right_cancel h
  have h1 : O.card ≤ E.card := by
    refine card_le_card_of_injOn (· + t) (fun x hx => ?_) (hinj _)
    rw [mem_coe, mem_filter] at hx ⊢
    refine ⟨mem_univ _, ?_⟩
    rw [map_add, hx.2, ht]; decide
  have h2 : E.card ≤ O.card := by
    refine card_le_card_of_injOn (· + t) (fun x hx => ?_) (hinj _)
    rw [mem_coe, mem_filter] at hx ⊢
    refine ⟨mem_univ _, ?_⟩
    rw [map_add, (hz _).1 hx.2, ht]; rfl
  omega

/-! ### Existence of good parameters -/

theorem isSquare_of_mul_self {z c : ZMod p} (hc : c ≠ 0) (h : IsSquare (c * c * z)) :
    IsSquare z := by
  obtain ⟨r, hr⟩ := h
  refine ⟨r * c⁻¹, ?_⟩
  have : z = c⁻¹ * c⁻¹ * (c * c * z) := by field_simp
  rw [this, hr]; ring

theorem two_ne_zero' (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 this)

theorem g_nonsquare {g : ZMod p} (hg : orderOf g = p - 1) (hp13 : 13 ≤ p) : ¬ IsSquare g := by
  rintro ⟨r, rfl⟩
  have hodd : p % 2 = 1 := by
    rcases hp.out.eq_two_or_odd with h | h
    · omega
    · exact h
  by_cases hr : r = 0
  · have := pow_orderOf_eq_one (r * r)
    rw [hg, hr, mul_zero, zero_pow (by omega)] at this
    exact zero_ne_one this
  have key : (r * r) ^ ((p - 1) / 2) = 1 := by
    rw [← sq, ← pow_mul, show 2 * ((p - 1) / 2) = p - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hr
  have hdvd := orderOf_dvd_of_pow_eq_one key
  rw [hg] at hdvd
  have := Nat.le_of_dvd (by omega) hdvd
  omega

open scoped Classical in
theorem card_sq_le {g : ZMod p} (h4 : ¬ IsSquare (4 * g)) (h2 : (2 : ZMod p) ≠ 0) :
    2 * (univ.filter (fun d : ZMod p => IsSquare (d ^ 2 - 4 * g))).card ≤ p - 1 := by
  set S0 := (univ : Finset (ZMod p)).erase 0
  have hS0 : S0.card = p - 1 := by rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
  have h4g : (4 : ZMod p) * g ≠ 0 := by
    intro h; exact h4 ⟨0, by rw [h]; ring⟩
  have hg0 : g ≠ 0 := by rintro rfl; exact h4g (mul_zero _)
  have h40 : (4 : ZMod p) ≠ 0 := by
    intro h; exact h4g (by rw [h, zero_mul])
  set φ : ZMod p → ZMod p := fun u => (u + 4 * g * u⁻¹) * 2⁻¹
  have hsub : univ.filter (fun d : ZMod p => IsSquare (d ^ 2 - 4 * g)) ⊆ S0.image φ := by
    intro d hd
    obtain ⟨z, hz⟩ := (mem_filter.1 hd).2
    have hu : (d - z) * (d + z) = 4 * g := by linear_combination hz
    have hu0 : d - z ≠ 0 := by
      intro h; rw [h, zero_mul] at hu; exact h4g hu.symm
    refine mem_image.2 ⟨d - z, mem_erase.2 ⟨hu0, mem_univ _⟩, ?_⟩
    have e : 4 * g * (d - z)⁻¹ = d + z := by
      rw [← hu]; field_simp
    simp only [φ]; rw [e]
    have : (2 : ZMod p) * 2⁻¹ = 1 := mul_inv_cancel₀ h2
    linear_combination d * this
  have hfib : ∀ b ∈ S0.image φ, 2 ≤ (S0.filter (fun u => φ u = b)).card := by
    intro b hb
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hb
    have hu0 : u ≠ 0 := (mem_erase.1 hu).1
    have hu'0 : 4 * g * u⁻¹ ≠ 0 := mul_ne_zero h4g (inv_ne_zero hu0)
    have hne : u ≠ 4 * g * u⁻¹ := by
      intro h; apply h4; refine ⟨u, ?_⟩
      calc 4 * g = u * (4 * g * u⁻¹) := by field_simp
        _ = u * u := by rw [← h]
    have hφ : φ (4 * g * u⁻¹) = φ u := by
      simp only [φ]; field_simp; ring
    exact one_lt_card_iff.2 ⟨u, 4 * g * u⁻¹, mem_filter.2 ⟨hu, rfl⟩,
      mem_filter.2 ⟨mem_erase.2 ⟨hu'0, mem_univ _⟩, hφ⟩, hne⟩
  have hcount : 2 * (S0.image φ).card ≤ S0.card := by
    rw [card_eq_sum_card_image φ S0, mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum hfib
  have := card_le_card hsub
  omega

theorem vec_injective {x y : ZMod p} (h1 : x ≠ -x) (h2 : x ≠ y) (h3 : x ≠ -y) (h4 : -x ≠ y)
    (h5 : -x ≠ -y) (h6 : y ≠ -y) : Function.Injective ![x, -x, y, -y] := by
  intro k l h
  fin_cases k <;> fin_cases l <;>
    first
      | rfl
      | exact absurd h h1 | exact absurd h.symm h1
      | exact absurd h h2 | exact absurd h.symm h2
      | exact absurd h h3 | exact absurd h.symm h3
      | exact absurd h h4 | exact absurd h.symm h4
      | exact absurd h h5 | exact absurd h.symm h5
      | exact absurd h h6 | exact absurd h.symm h6

theorem vec_nsq {x y g : ZMod p} (n1 : ¬ IsSquare ((x + -x) ^ 2 - 4 * g))
    (n2 : ¬ IsSquare ((x + y) ^ 2 - 4 * g)) (n3 : ¬ IsSquare ((x + -y) ^ 2 - 4 * g))
    (n4 : ¬ IsSquare ((-x + y) ^ 2 - 4 * g)) (n5 : ¬ IsSquare ((-x + -y) ^ 2 - 4 * g))
    (n6 : ¬ IsSquare ((y + -y) ^ 2 - 4 * g)) :
    ∀ k l : Fin 4, k ≠ l → ¬ IsSquare ((![x, -x, y, -y] k + ![x, -x, y, -y] l) ^ 2 - 4 * g) := by
  intro k l hkl
  fin_cases k <;> fin_cases l <;>
    first
      | exact absurd rfl hkl
      | exact n1 | exact n2 | exact n3 | exact n4 | exact n5 | exact n6
      | (rw [add_comm]; first | exact n1 | exact n2 | exact n3 | exact n4 | exact n5 | exact n6)

theorem exists_good (hp4 : p % 4 = 1) (hp13 : 13 ≤ p) :
    ∃ g : ZMod p, ∃ w : Fin 4 → ZMod p, Good g w := by
  classical
  obtain ⟨g, hg⟩ := exists_primitive_root p
  have hgn := g_nonsquare hg hp13
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero' (by omega)
  obtain ⟨i, hi⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := p)).2 (by omega)
  have h4 : ¬ IsSquare (4 * g) := fun h =>
    hgn (isSquare_of_mul_self h2 (by rwa [show (2 : ZMod p) * 2 * g = 4 * g by ring]))
  have h2i : 2 * i ≠ 0 := by
    intro h
    rcases mul_eq_zero.1 h with h | h
    · exact h2 h
    · rw [h, mul_zero] at hi; exact neg_ne_zero.2 one_ne_zero hi
  have hm4 : ¬ IsSquare (-4 * g) := fun h =>
    hgn (isSquare_of_mul_self h2i (by
      rwa [show 2 * i * (2 * i) * g = -4 * g by linear_combination (-4 * g) * hi]))
  have hcard := card_sq_le h4 h2
  set N := (univ : Finset (ZMod p)).filter (fun d => ¬ IsSquare (d ^ 2 - 4 * g))
  have hN : (univ.filter (fun d : ZMod p => IsSquare (d ^ 2 - 4 * g))).card + N.card = p := by
    rw [card_filter_add_card_filter_not, card_univ, ZMod.card]
  have h0N : (0 : ZMod p) ∈ N := by
    simp only [N, mem_filter, mem_univ, true_and]
    rwa [show (0 : ZMod p) ^ 2 - 4 * g = -4 * g by ring]
  have hN0 : 6 ≤ (N.erase 0).card := by
    rw [card_erase_of_mem h0N]; omega
  obtain ⟨d, hd⟩ : (N.erase 0).Nonempty := card_pos.1 (by omega)
  have hrest : 0 < (((N.erase 0).erase d).erase (-d)).card := by
    have e1 := pred_card_le_card_erase (s := N.erase 0) (a := d)
    have e2 := pred_card_le_card_erase (s := (N.erase 0).erase d) (a := -d)
    omega
  obtain ⟨e, he⟩ := card_pos.1 hrest
  simp only [mem_erase, N, mem_filter, mem_univ, true_and] at hd he
  obtain ⟨hd0, hdn⟩ := hd
  obtain ⟨hemd, hed, he0, hen⟩ := he
  have ht : (2 : ZMod p) * 2⁻¹ = 1 := mul_inv_cancel₀ h2
  set x := (d + e) * 2⁻¹ with hx
  set y := (d - e) * 2⁻¹ with hy
  have hA : d + e ≠ 0 := fun h => hemd (by linear_combination h)
  have hB : d - e ≠ 0 := fun h => hed (by linear_combination -h)
  refine ⟨g, ![x, -x, y, -y], ⟨hg, ?_, ?_, ?_⟩⟩
  · apply vec_injective
    · intro h; apply hA; linear_combination h - (d + e) * ht
    · intro h; apply he0; linear_combination h - e * ht
    · intro h; apply hd0; linear_combination h - d * ht
    · intro h; apply hd0; linear_combination -h - d * ht
    · intro h; apply he0; linear_combination -h - e * ht
    · intro h; apply hB; linear_combination h - (d - e) * ht
  · apply vec_nsq
    · rwa [show (x + -x) ^ 2 - 4 * g = -4 * g by ring]
    · rwa [show x + y = d by linear_combination d * ht]
    · rwa [show x + -y = e by linear_combination e * ht]
    · rwa [show (-x + y) ^ 2 - 4 * g = e ^ 2 - 4 * g by
        rw [show -x + y = -e by linear_combination -e * ht]; ring]
    · rwa [show (-x + -y) ^ 2 - 4 * g = d ^ 2 - 4 * g by
        rw [show -x + -y = -d by linear_combination -d * ht]; ring]
    · rwa [show (y + -y) ^ 2 - 4 * g = -4 * g by ring]
  · show x + -x = y + -y
    ring

/-! ### Theorem 5 -/

theorem coprime_two_mul (hp2 : p ≠ 2) : (2 * (p - 1)).Coprime p := by
  have hp1 := hp.out.two_le
  apply Nat.coprime_mul_iff_left.2
  refine ⟨?_, ?_⟩
  · exact (Nat.coprime_primes Nat.prime_two hp.out).2 (Ne.symm hp2)
  · have : (p - 1).Coprime (p - 1 + 1) := Nat.coprime_self_add_right.2 (Nat.coprime_one_right _)
    rwa [Nat.sub_add_cancel (by omega)] at this

/-- **Theorem 5 (finite `p`).** For every prime `p ≡ 1 (mod 4)`, `p ≥ 13`, and `4 ≤ n ≤ p + 2`,
there is a nonadmissible length-`n` tuple in the cyclic group `ℤ_{2(p-1)} × 𝔽_p` (order
`2p(p-1)`) whose odd classes are all valid, which has an invalid even class, and whose largest
valid class has size at least `2^n/(2p(p-1))`. -/
theorem thm5_finite (hp4 : p % 4 = 1) (hp13 : 13 ≤ p) (n : ℕ) (hn4 : 4 ≤ n)
    (hnp : n ≤ p + 2) :
    IsAddCyclic (GG p) ∧ Nat.card (GG p) = 2 * p * (p - 1) ∧
    ∃ a : ℕ ⊕ Fin 4 → GG p, (UU n).card = n ∧ ¬ Admissible a (UU n) ∧
      (∀ s : GG p, Odd s.1.val → IsTwoAEC (fiber a (UU n) s)) ∧
      (∃ s, ¬ IsTwoAEC (fiber a (UU n) s)) ∧
      ∃ s, IsTwoAEC (fiber a (UU n) s) ∧
        2 ^ n ≤ 2 * p * (p - 1) * (fiber a (UU n) s).card := by
  have hp2 : p ≠ 2 := by omega
  haveI : NeZero (2 * (p - 1)) := ⟨by omega⟩
  haveI : NeZero p := ⟨by omega⟩
  obtain ⟨g, w, hG⟩ := exists_good hp4 hp13
  have hparodd : ∀ s : GG p, Odd s.1.val → par s = 1 := by
    intro s hs
    simp only [par, AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.coe_fst,
      RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, ZMod.castHom_apply]
    rw [ZMod.cast_eq_val, ZMod.natCast_eq_one_iff_odd]; exact hs
  have hcardG : Fintype.card (GG p) = 2 * p * (p - 1) := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card]; ring
  refine ⟨zmod_prod_cyclic _ _ (coprime_two_mul hp2), by
    rw [Nat.card_prod, Nat.card_zmod, Nat.card_zmod]; ring, lab p g w, card_UU n hn4,
    not_admissible hG n, fun s hs => odd_class_valid hG hnp s (hparodd s hs),
    ⟨_, even_class_invalid hG n⟩, ?_⟩
  -- pigeonhole over odd syndromes
  set S := (univ : Finset (GG p)).filter (fun s => par s = 1)
  have hpar1 : par ((1, 0) : GG p) = 1 := by
    simp only [par, AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.coe_fst,
      RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, map_one]
  have hS := card_odd_elems (par (p := p)) hpar1
  rw [hcardG] at hS
  have hv : par (lab p g w (Sum.inr 0)) = 1 := by
    simp only [lab, Sum.elim_inr, oddLab, par, AddMonoidHom.coe_comp, Function.comp_apply,
      AddMonoidHom.coe_fst, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, map_one]
  have hW := card_odd_words (lab p g w) (UU n) par (i0 := Sum.inr 0) (by simp [UU]) hv
  rw [card_UU n hn4] at hW
  set O := (UU n).powerset.filter (fun x => par (syn (lab p g w) x) = 1)
  have hOsum : O.card = ∑ s ∈ S, (fiber (lab p g w) (UU n) s).card := by
    rw [card_eq_sum_card_fiberwise (f := syn (lab p g w)) (t := S)]
    · refine sum_congr rfl fun s hs => ?_
      congr 1
      ext x
      simp only [O, fiber, mem_filter, mem_powerset]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩
        refine ⟨⟨h1, ?_⟩, h3⟩
        rw [h3]; exact (mem_filter.1 hs).2
    · intro x hx
      exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2⟩
  have hSne : S.Nonempty := ⟨(1, 0), mem_filter.2 ⟨mem_univ _, hpar1⟩⟩
  obtain ⟨s, hsS, hs⟩ := exists_large_fiber_in (lab p g w) (UU n) S hSne (2 ^ (n - 1))
    (by rw [← hOsum]
        have : 2 ^ n = 2 * 2 ^ (n - 1) := by
          rw [← pow_succ']; congr 1; omega
        omega)
  refine ⟨s, odd_class_valid hG hnp s (mem_filter.1 hsS).2, ?_⟩
  have : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
  have hSc : 2 * S.card = 2 * p * (p - 1) := hS
  calc 2 ^ n = 2 * 2 ^ (n - 1) := this
    _ ≤ 2 * (S.card * (fiber (lab p g w) (UU n) s).card) := Nat.mul_le_mul_left 2 hs
    _ = 2 * p * (p - 1) * (fiber (lab p g w) (UU n) s).card := by rw [← mul_assoc, hSc]

end CyclicHalf

end InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBounds
