import InfoTheory.PaperProofs.HigherOrderMds3BoundsSupport.GeomChar
import InfoTheory.PaperProofs.HigherOrderMds3BoundsSupport.TwistedCubic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic

/-!
# Theorem 4: Characteristic-Two Twisted-Cubic Projection Family

Formalizes Theorem 4 of the manuscript completely unconditionally (using a short elementary
character-sum proof for the existence of `z ∈ F \ {0, 1}` with `tr(z) = 1`, `tr(z⁻¹) = tr(1)`
in place of Weil's Kloosterman sum bound):
1. `thm4_quadratic_ext_density_bound`: for `q = 2^h ≥ 8` and `[F(λ) : F] = 2`, if
   `P_λ(S)` (or `P̄_λ(S)`) is `MDS(3)`, then `8 * S.card ≤ 7 * q`.
2. `thm4_full_family_ge8`: for `q = 2^h ≥ 8`, `P̄_λ(F)` is `MDS(3) ↔ 3 ≤ [F(λ) : F]`.
3. `thm4_full_family_q4`: for `q = 4`, `P̄_λ(F₄)` is `MDS(3) ↔ 2 ≤ [F(λ) : F]`.
4. `thm4_full_family_q2`: for `q = 2`, `P̄_λ(F₂)` is `MDS(3)` for every `λ : K`.
-/

open scoped BigOperators Matrix

namespace InfoTheory.PaperProofs.HigherOrderMds3Bounds

universe u v

section Char2Basic

variable {F : Type u} [Field F]

/-- Absolute trace `tr(x) = ∑_{i=0}^{h-1} x^{2^i}` on a finite field of order `2^h`. -/
def absTr (h : ℕ) (x : F) : F :=
  ∑ i ∈ Finset.range h, x ^ (2 ^ i)

theorem char2_add_self [CharP F 2] (x : F) : x + x = 0 := by
  have h2 : (2 : F) = 0 := by exact_mod_cast CharP.cast_eq_zero F 2
  rw [← two_mul, h2, zero_mul]

theorem char2_two_eq_zero [CharP F 2] : (2 : F) = 0 := CharP.cast_eq_zero F 2

theorem char2_four_eq_zero [CharP F 2] : (4 : F) = 0 := by
  rw [show (4 : F) = 2 * 2 by norm_num, char2_two_eq_zero, zero_mul]

theorem char2_three_eq_one [CharP F 2] : (3 : F) = 1 := by
  rw [show (3 : F) = 2 + 1 by norm_num, char2_two_eq_zero, zero_add]

theorem char2_six_eq_zero [CharP F 2] : (6 : F) = 0 := by
  rw [show (6 : F) = 2 * 3 by norm_num, char2_two_eq_zero, zero_mul]

theorem char2_five_eq_one [CharP F 2] : (5 : F) = 1 := by
  rw [show (5 : F) = 2 * 2 + 1 by norm_num, char2_two_eq_zero, zero_mul, zero_add]

theorem char2_neg_eq [CharP F 2] (x : F) : -x = x :=
  neg_eq_iff_add_eq_zero.mpr (char2_add_self x)

theorem char2_sub_eq_add [CharP F 2] (x y : F) : x - y = x + y := by
  rw [sub_eq_add_neg, char2_neg_eq]

theorem char2_add_sq [CharP F 2] (x y : F) : (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  rw [sq, mul_add, add_mul, add_mul, ← sq, ← sq]
  have h : x * y + y * x = 0 := by rw [mul_comm y x]; exact char2_add_self _
  linear_combination h

theorem char2_eq_of_add_eq_zero [CharP F 2] {x y : F} (h : x + y = 0) : x = y := by
  have := congrArg (· + y) h
  simpa [add_assoc, char2_add_self] using this

theorem char2_pow_two_inj [CharP F 2] : Function.Injective (fun x : F => x ^ 2) := by
  intro x y h
  dsimp only at h
  have : (x + y) ^ 2 = 0 := by rw [char2_add_sq, h, char2_add_self]
  exact char2_eq_of_add_eq_zero (eq_zero_of_pow_eq_zero this)

theorem char2_add_pow_two_pow [CharP F 2] (i : ℕ) (x y : F) :
    (x + y) ^ (2 ^ i) = x ^ (2 ^ i) + y ^ (2 ^ i) := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ, pow_mul, ih, char2_add_sq, ← pow_mul, ← pow_mul]

theorem absTr_add [CharP F 2] (h : ℕ) (x y : F) :
    absTr h (x + y) = absTr h x + absTr h y := by
  simp only [absTr, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => char2_add_pow_two_pow i x y

theorem absTr_zero (h : ℕ) : absTr h (0 : F) = 0 := by
  simp only [absTr]
  exact Finset.sum_eq_zero fun i _ => zero_pow (by positivity)

end Char2Basic

section Char2TraceBasics

variable {F : Type u} [Field F] [Fintype F] [DecidableEq F]

theorem char2_pow_two_surj [CharP F 2] : Function.Surjective (fun x : F => x ^ 2) :=
  Finite.injective_iff_surjective.mp char2_pow_two_inj

theorem absTr_sq [CharP F 2] {h : ℕ} (hq : Fintype.card F = 2 ^ h) (x : F) :
    absTr h (x ^ 2) = absTr h x := by
  haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have hxq : x ^ (2 ^ h) = x := by rw [← hq]; exact FiniteField.pow_card x
  have hterm : ∀ i : ℕ, (x ^ 2) ^ (2 ^ i) = x ^ (2 ^ (i + 1)) := fun i => by
    rw [← pow_mul, pow_succ, mul_comm]
  simp only [absTr]
  simp_rw [hterm]
  cases h with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ' (fun i => x ^ 2 ^ i)]
    simp [hxq, add_comm]

theorem absTr_pow_two [CharP F 2] {h : ℕ} (hq : Fintype.card F = 2 ^ h) (k : ℕ) (x : F) :
    absTr h (x ^ (2 ^ k)) = absTr h x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, absTr_sq hq, ih]

theorem absTr_sq_eq_self [CharP F 2] {h : ℕ} (hq : Fintype.card F = 2 ^ h) (x : F) :
    (absTr h x) ^ 2 = absTr h x := by
  haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  simp only [absTr]
  have hsum_sq : ∀ (s : Finset ℕ) (f : ℕ → F), (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, (f i) ^ 2 := by
    intro s f; induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, char2_add_sq, ih, Finset.sum_insert ha]
  rw [hsum_sq]
  change absTr h (x ^ 2) = absTr h x |> fun _ => _
  have := absTr_sq hq x
  simpa only [absTr, ← pow_mul, mul_comm 2] using this

theorem absTr_eq_zero_or_one [CharP F 2] {h : ℕ} (hq : Fintype.card F = 2 ^ h) (x : F) :
    absTr h x = 0 ∨ absTr h x = 1 := by
  have hsq := absTr_sq_eq_self hq x
  have hfac : absTr h x * (absTr h x + 1) = 0 := by
    rw [mul_add, mul_one, ← sq, hsq, char2_add_self]
  rcases mul_eq_zero.mp hfac with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (char2_eq_of_add_eq_zero h1)

theorem absTr_one [CharP F 2] (h : ℕ) :
    absTr h (1 : F) = if h % 2 = 0 then 0 else 1 := by
  simp only [absTr, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have h2 := CharP.cast_eq_zero F 2
  have hdm := Nat.div_add_mod h 2
  rw [← hdm, Nat.cast_add, Nat.cast_mul, h2, zero_mul, zero_add]
  have : h % 2 = 0 ∨ h % 2 = 1 := by omega
  rcases this with hr | hr <;> simp [hr]

theorem absTr_wp [CharP F 2] {h : ℕ} (hq : Fintype.card F = 2 ^ h) (x : F) :
    absTr h (x ^ 2 + x) = 0 := by
  rw [absTr_add, absTr_sq hq, char2_add_self]

/-- Helper: `absTr h` is surjective onto `{0, 1}` (since it is a nonzero polynomial of degree `2^{h-1} < 2^h`). -/
theorem absTr_surjective [CharP F 2] {h : ℕ} (hh : 1 ≤ h) (hq : Fintype.card F = 2 ^ h) :
    ∃ x : F, absTr h x = 1 := by
  have hex_nz : ∃ x : F, absTr h x ≠ 0 := by
    by_contra hall
    push Not at hall
    let P : Polynomial F := ∑ i ∈ Finset.range h, Polynomial.X ^ (2 ^ i)
    have hP_ne : P ≠ 0 := by
      intro h0
      have hc := congrArg (fun p : Polynomial F => p.coeff 1) h0
      have hsc : P.coeff 1 = ∑ i ∈ Finset.range h, ((Polynomial.X : Polynomial F) ^ (2 ^ i)).coeff 1 := by
        simpa [P, Polynomial.lcoeff_apply] using
          (map_sum (Polynomial.lcoeff F 1) (fun i => (Polynomial.X : Polynomial F) ^ (2 ^ i)) (Finset.range h))
      rw [hsc, Polynomial.coeff_zero] at hc
      simp only [Polynomial.coeff_X_pow] at hc
      have hsum1 : ∑ i ∈ Finset.range h, (if (1 : ℕ) = 2 ^ i then (1 : F) else 0) = 1 := by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro i _ hi
          have : 1 < 2 ^ i := by
            have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : 1 ≤ i)
            omega
          simp [ne_of_lt this]
        · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0
      rw [hsum1] at hc; exact one_ne_zero hc
    have hdeg : P.natDegree < 2 ^ h := by
      refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
      rw [Finset.fold_max_lt]
      refine ⟨by positivity, fun i hi => ?_⟩
      simp only [Finset.mem_range] at hi
      calc (Polynomial.X ^ (2 ^ i) : Polynomial F).natDegree ≤ 2 ^ i := Polynomial.natDegree_X_pow_le _
        _ < 2 ^ h := Nat.pow_lt_pow_right (by norm_num) hi
    have hsub : (Finset.univ : Finset F) ⊆ P.roots.toFinset := fun x _ =>
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr (by
        have hev : P.eval x = absTr h x := by
          change Polynomial.evalRingHom x P = absTr h x
          rw [show P = ∑ i ∈ Finset.range h, (Polynomial.X : Polynomial F) ^ (2 ^ i) from rfl, map_sum]
          simp [Polynomial.coe_evalRingHom, absTr]
        rw [Polynomial.IsRoot.def, hev, hall x]))
    have hle : 2 ^ h ≤ P.natDegree := calc
      2 ^ h = (Finset.univ : Finset F).card := hq.symm
      _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
    omega
  obtain ⟨x, hx⟩ := hex_nz
  exact ⟨x, (absTr_eq_zero_or_one hq x).resolve_left hx⟩

/-- Artin–Schreier exact sequence: `absTr h x = 0 ↔ ∃ y : F, y^2 + y = x`. -/
theorem absTr_eq_zero_iff_wp [CharP F 2] {h : ℕ} (hh : 1 ≤ h) (hq : Fintype.card F = 2 ^ h)
    (x : F) : absTr h x = 0 ↔ ∃ y : F, y ^ 2 + y = x := by
  constructor
  · intro hx
    let wp : F →+ F :=
      { toFun := fun y => y ^ 2 + y
        map_zero' := by simp
        map_add' := fun a b => by rw [char2_add_sq]; ring }
    let trMap : F →+ F :=
      { toFun := absTr h
        map_zero' := absTr_zero h
        map_add' := absTr_add h }
    -- `wp.range ≤ trMap.ker`, and both have cardinality `2^(h-1)`!
    have hle : wp.range ≤ trMap.ker := by
      rintro _ ⟨y, rfl⟩; exact absTr_wp hq y
    have hker_wp : Fintype.card wp.ker = 2 := by
      have heq : (Finset.univ.filter (fun y : F => y ^ 2 + y = 0)) = {0, 1} := by
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hy
          have : y * (y + 1) = 0 := by linear_combination hy
          rcases mul_eq_zero.mp this with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (char2_eq_of_add_eq_zero h1)
        · rintro (rfl | rfl) <;> simp [char2_add_self]
      have hcard_eq : Fintype.card wp.ker = (Finset.univ.filter (fun y : F => y ^ 2 + y = 0)).card := by
        rw [← Fintype.card_subtype]; congr 1
      rw [hcard_eq, heq, Finset.card_pair zero_ne_one]
    have hrange_card : Nat.card wp.range * 2 = 2 ^ h := by
      have h1 := AddSubgroup.card_mul_index wp.ker
      have h2 := Nat.card_congr (QuotientAddGroup.quotientKerEquivRange wp).toEquiv
      have hix : wp.ker.index = Nat.card wp.range := by
        change Nat.card (F ⧸ wp.ker) = Nat.card wp.range; exact h2
      rw [hix, Nat.card_eq_fintype_card (α := wp.ker), hker_wp,
          Nat.card_eq_fintype_card (α := F), hq] at h1
      linarith
    have hker_tr_card : Nat.card trMap.ker * 2 = 2 ^ h := by
      obtain ⟨u, hu⟩ := absTr_surjective hh hq
      have hq_card : Nat.card (F ⧸ trMap.ker) = 2 := by
        have hsub_rng : (trMap.range : Set F) = ({0, 1} : Set F) := by
          ext z; simp only [SetLike.mem_coe, AddMonoidHom.mem_range, trMap, AddMonoidHom.coe_mk,
            ZeroHom.coe_mk, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨y, rfl⟩; exact absTr_eq_zero_or_one hq y
          · rintro (rfl | rfl)
            · exact ⟨0, absTr_zero h⟩
            · exact ⟨u, hu⟩
        have h2 := Nat.card_congr (QuotientAddGroup.quotientKerEquivRange trMap).toEquiv
        rw [h2, show Nat.card trMap.range = (trMap.range : Set F).ncard from Nat.card_coe_set_eq _,
            hsub_rng]
        have : ({0, 1} : Set F) = (({0, 1} : Finset F) : Set F) := by simp
        rw [this, Set.ncard_coe_finset, Finset.card_pair zero_ne_one]
      have h1 := AddSubgroup.card_mul_index trMap.ker
      change Nat.card trMap.ker * Nat.card (F ⧸ trMap.ker) = Nat.card F at h1
      rw [hq_card, Nat.card_eq_fintype_card (α := F), hq] at h1
      exact h1
    have hcard_eq : Nat.card wp.range = Nat.card trMap.ker := by omega
    have hset_eq : wp.range = trMap.ker :=
      SetLike.coe_injective (Set.eq_of_subset_of_ncard_le hle (by
        rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]; exact hcard_eq.ge)
        (Set.toFinite _))
    have hx_mem : x ∈ wp.range := hset_eq ▸ hx
    exact hx_mem
  · rintro ⟨y, rfl⟩; exact absTr_wp hq y

/-- Non-degenerate pairing: `absTr h (a * x) = 0` for all `x ∈ F` implies `a = 0`. -/
theorem absTr_mul_eq_zero_imp_zero [CharP F 2] {h : ℕ} (hh : 1 ≤ h) (hq : Fintype.card F = 2 ^ h)
    {a : F} (ha : ∀ x : F, absTr h (a * x) = 0) : a = 0 := by
  by_contra hne
  obtain ⟨y, hy⟩ := absTr_surjective hh hq
  have := ha (a⁻¹ * y)
  rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul, hy] at this
  exact one_ne_zero this

/-- Adjoint identity for Artin–Schreier: `tr(α (x² + x)) = tr((α^{q/2} + α) x)`. -/
theorem absTr_mul_wp [CharP F 2] {h : ℕ} (hh : 1 ≤ h) (hq : Fintype.card F = 2 ^ h) (α x : F) :
    absTr h (α * (x ^ 2 + x)) = absTr h ((α ^ (2 ^ (h - 1)) + α) * x) := by
  rw [mul_add, absTr_add, add_mul, absTr_add]
  congr 1
  have hsq : (α ^ (2 ^ (h - 1)) * x) ^ 2 = α * x ^ 2 := by
    rw [mul_pow, ← pow_mul, ← pow_succ, show h - 1 + 1 = h by omega, ← hq, FiniteField.pow_card]
  rw [← hsq, absTr_sq hq]

/-- Adjoint identity for `x ↦ x² + σ x`: `tr(w (x² + σ x)) = tr((w^{q/2} + σ w) x)`. -/
theorem absTr_mul_quad [CharP F 2] {h : ℕ} (hh : 1 ≤ h) (hq : Fintype.card F = 2 ^ h) (w σ x : F) :
    absTr h (w * (x ^ 2 + σ * x)) = absTr h ((w ^ (2 ^ (h - 1)) + σ * w) * x) := by
  rw [mul_add, absTr_add, add_mul, absTr_add]
  congr 1
  · have hsq : (w ^ (2 ^ (h - 1)) * x) ^ 2 = w * x ^ 2 := by
      rw [mul_pow, ← pow_mul, ← pow_succ, show h - 1 + 1 = h by omega, ← hq, FiniteField.pow_card]
    rw [← hsq, absTr_sq hq]
  · congr 1; ring

private theorem char2_zmod2_three {F : Type u} [Field F] [CharP F 2]
    (a0 a1 a2 : ZMod 2) (h : a0 + a1 + a2 = 0) :
    (if a0 = 0 then (0 : F) else 1) + (if a1 = 0 then 0 else 1) + (if a2 = 0 then 0 else 1) = 0 := by
  have hz : ∀ x : ZMod 2, x = 0 ∨ x = 1 := fun x => by fin_cases x <;> [left; right] <;> rfl
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases hz a0 with rfl | rfl <;> rcases hz a1 with rfl | rfl <;> rcases hz a2 with rfl | rfl
  all_goals first | exact absurd h (by decide) | simp [h10, char2_add_self]

/-- Cardinality of the intersection of 3 independent trace hyperplanes in `F_{2^h}` equals `2^{h-3}`. -/
theorem card_three_trace_hyperplanes [CharP F 2] {h : ℕ} (hh : 3 ≤ h) (hq : Fintype.card F = 2 ^ h)
    {n1 n2 n3 : F}
    (hind : ∀ c1 c2 c3 : F, (c1 = 0 ∨ c1 = 1) → (c2 = 0 ∨ c2 = 1) → (c3 = 0 ∨ c3 = 1) →
      c1 * n1 + c2 * n2 + c3 * n3 = 0 → c1 = 0 ∧ c2 = 0 ∧ c3 = 0)
    (b1 b2 b3 : F) (hb1 : b1 = 0 ∨ b1 = 1) (hb2 : b2 = 0 ∨ b2 = 1) (hb3 : b3 = 0 ∨ b3 = 1) :
    (Finset.univ.filter (fun z : F =>
      absTr h (n1 * z) = b1 ∧ absTr h (n2 * z) = b2 ∧ absTr h (n3 * z) = b3)).card = 2 ^ (h - 3) := by
  -- View `F` as an `F_2`-vector space (i.e. `ZMod 2`); the map `z ↦ (tr(n1 z), tr(n2 z), tr(n3 z))`
  -- is a surjective linear map `F →+ (ZMod 2)^3` (by `absTr_mul_eq_zero_imp_zero` and `hind`)!
  let φ : F →+ (Fin 3 → ZMod 2) :=
    { toFun := fun z => ![if absTr h (n1 * z) = 0 then 0 else 1,
                          if absTr h (n2 * z) = 0 then 0 else 1,
                          if absTr h (n3 * z) = 0 then 0 else 1]
      map_zero' := by ext i; fin_cases i <;> simp [absTr_zero]
      map_add' := fun x y => by
        ext i
        have hstep : ∀ n : F,
            (if absTr h (n * (x + y)) = 0 then (0 : ZMod 2) else 1) =
            (if absTr h (n * x) = 0 then 0 else 1) + (if absTr h (n * y) = 0 then 0 else 1) := by
          intro n
          rw [mul_add, absTr_add]
          rcases absTr_eq_zero_or_one hq (n * x) with hx | hx <;>
            rcases absTr_eq_zero_or_one hq (n * y) with hy | hy <;>
            simp [hx, hy, char2_add_self]
        fin_cases i <;> exact hstep _ }
  have hsurj : Function.Surjective φ := by
    -- If `φ` were not surjective, some nonzero linear functional `c1 φ₀ + c2 φ₁ + c3 φ₂` vanishes,
    -- meaning `absTr h ((c1 n1 + c2 n2 + c3 n3) * z) = 0` for all `z`, contradicting `hind`!
    letI : Algebra (ZMod 2) F := ZMod.algebra F 2
    let φL : F →ₗ[ZMod 2] (Fin 3 → ZMod 2) :=
      { toFun := φ
        map_add' := φ.map_add'
        map_smul' := fun c x => by
          fin_cases c
          · change φ ((0 : ZMod 2) • x) = (0 : ZMod 2) • φ x; simp
          · change φ ((1 : ZMod 2) • x) = (1 : ZMod 2) • φ x; simp }
    by_contra hns
    have hlt : LinearMap.range φL ≠ ⊤ := fun ht => hns (LinearMap.range_eq_top.mp ht)
    have hrk_lt : Module.finrank (ZMod 2) (LinearMap.range φL) < 3 := by
      have hle := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hlt)
      simpa [Module.finrank_pi_fintype] using hle
    -- Find a nonzero linear functional `ψ : (Fin 3 → ZMod 2) →ₗ[ZMod 2] ZMod 2` vanishing on `range φL`
    have hex_orth : ∃ c : Fin 3 → ZMod 2, c ≠ 0 ∧ ∀ z : F, ∑ i : Fin 3, c i * φ z i = 0 := by
      let ev : (Fin 3 → ZMod 2) →ₗ[ZMod 2] (LinearMap.range φL →ₗ[ZMod 2] ZMod 2) :=
        { toFun := fun c =>
            { toFun := fun y => ∑ i : Fin 3, c i * y.1 i
              map_add' := fun a b => by simp [mul_add, Finset.sum_add_distrib]
              map_smul' := fun r a => by simp [Finset.mul_sum, mul_left_comm] }
          map_add' := fun a b => by ext y; simp [add_mul, Finset.sum_add_distrib]
          map_smul' := fun r a => by ext y; simp [Finset.mul_sum, mul_assoc] }
      have hker_ne : LinearMap.ker ev ≠ ⊥ := by
        intro hbot
        have hinj : Function.Injective ev := LinearMap.ker_eq_bot.mp hbot
        have hle := LinearMap.finrank_le_finrank_of_injective hinj
        have hdom : Module.finrank (ZMod 2) (Fin 3 → ZMod 2) = 3 := by
          simp [Module.finrank_pi_fintype]
        have hcod : Module.finrank (ZMod 2) (LinearMap.range φL →ₗ[ZMod 2] ZMod 2) =
            Module.finrank (ZMod 2) (LinearMap.range φL) := by
          rw [Module.finrank_linearMap, Module.finrank_self, mul_one]
        omega
      obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
      refine ⟨c, hc_ne, fun z => ?_⟩
      have := congrFun (congrArg DFunLike.coe hc_mem) ⟨φL z, ⟨z, rfl⟩⟩
      exact this
    obtain ⟨c, hc_ne, hc_orth⟩ := hex_orth
    let lift : ZMod 2 → F := fun x => if x = 0 then 0 else 1
    have hlift_val : ∀ x : ZMod 2, lift x = 0 ∨ lift x = 1 := fun x => by
      fin_cases x
      · left; rfl
      · right; rfl
    have hsum_tr : ∀ z : F, absTr h ((lift (c 0) * n1 + lift (c 1) * n2 + lift (c 2) * n3) * z) = 0 := by
      intro z
      rw [add_mul, add_mul, absTr_add, absTr_add]
      have ho := hc_orth z
      rw [Fin.sum_univ_three] at ho
      have hterm : ∀ (ci : ZMod 2) (ni : F),
          absTr h (lift ci * ni * z) =
            if ci * (if absTr h (ni * z) = 0 then (0 : ZMod 2) else 1) = 0 then 0 else 1 := by
        intro ci ni
        fin_cases ci
        · change absTr h (lift 0 * ni * z) = if (0 : ZMod 2) * _ = 0 then 0 else 1
          simp [lift, absTr_zero]
        · change absTr h (lift 1 * ni * z) = if (1 : ZMod 2) * _ = 0 then 0 else 1
          have h10 : (1 : ZMod 2) ≠ 0 := by decide
          rcases absTr_eq_zero_or_one hq (ni * z) with hz0 | ho1
          · simp [lift, h10, hz0]
          · simp [lift, h10, ho1]
      rw [hterm (c 0) n1, hterm (c 1) n2, hterm (c 2) n3]
      change (if c 0 * φ z 0 = 0 then (0 : F) else 1) +
        (if c 1 * φ z 1 = 0 then 0 else 1) + (if c 2 * φ z 2 = 0 then 0 else 1) = 0
      exact char2_zmod2_three _ _ _ ho
    have hcomb0 := absTr_mul_eq_zero_imp_zero (by omega) hq hsum_tr
    have h0 := hind (lift (c 0)) (lift (c 1)) (lift (c 2))
      (hlift_val _) (hlift_val _) (hlift_val _) hcomb0
    have hlift_eq0 : ∀ x : ZMod 2, lift x = 0 → x = 0 := fun x hx => by
      fin_cases x
      · rfl
      · exfalso; change (1 : F) = 0 at hx; exact one_ne_zero hx
    apply hc_ne; ext i
    fin_cases i
    · exact hlift_eq0 _ h0.1
    · exact hlift_eq0 _ h0.2.1
    · exact hlift_eq0 _ h0.2.2
  -- Every fiber of a surjective `AddMonoidHom` has the same cardinality `|F| / 8 = 2^(h - 3)`!
  set target : Fin 3 → ZMod 2 := ![if b1 = 0 then 0 else 1, if b2 = 0 then 0 else 1, if b3 = 0 then 0 else 1]
  have hfib_eq : Finset.univ.filter (fun z : F =>
      absTr h (n1 * z) = b1 ∧ absTr h (n2 * z) = b2 ∧ absTr h (n3 * z) = b3) =
      Finset.univ.filter (fun z : F => φ z = target) := by
    ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, φ, target,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    constructor
    · rintro ⟨h1, h2, h3⟩; ext i; fin_cases i <;> simp [h1, h2, h3]
    · intro he
      have h0 := congrFun he 0; have h1 := congrFun he 1; have h2 := congrFun he 2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
      refine ⟨?_, ?_, ?_⟩
      · rcases absTr_eq_zero_or_one hq (n1 * z) with hz | ho <;> rcases hb1 with rfl | rfl
        · exact hz
        · simp [hz] at h0
        · simp [ho] at h0
        · exact ho
      · rcases absTr_eq_zero_or_one hq (n2 * z) with hz | ho <;> rcases hb2 with rfl | rfl
        · exact hz
        · simp [hz] at h1
        · simp [ho] at h1
        · exact ho
      · rcases absTr_eq_zero_or_one hq (n3 * z) with hz | ho <;> rcases hb3 with rfl | rfl
        · exact hz
        · simp [hz] at h2
        · simp [ho] at h2
        · exact ho
  rw [hfib_eq]
  obtain ⟨z0, hz0⟩ := hsurj target
  have hshift : (Finset.univ.filter (fun z : F => φ z = target)).card =
      (Finset.univ.filter (fun z : F => φ z = 0)).card := by
    refine Finset.card_bij (fun z _ => z - z0) ?_ ?_ ?_
    · intro z hz; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      rw [map_sub, hz, hz0, sub_self]
    · intro a _ b _ he; exact sub_left_injective he
    · intro z hz; refine ⟨z + z0, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      rw [map_add, hz, hz0, zero_add]
  rw [hshift]
  have hker_mul : (Finset.univ.filter (fun z : F => φ z = 0)).card * 8 = 2 ^ h := by
    have h1 := AddSubgroup.card_mul_index φ.ker
    rw [AddSubgroup.index_eq_card] at h1
    have h2 := Nat.card_congr (QuotientAddGroup.quotientKerEquivRange φ).toEquiv
    have hrng : φ.range = ⊤ := by
      ext y; simp only [AddMonoidHom.mem_range, AddSubgroup.mem_top, iff_true]; exact hsurj y
    rw [h2, hrng, Nat.card_congr (AddSubgroup.topEquiv (G := Fin 3 → ZMod 2)).toEquiv,
        Nat.card_eq_fintype_card (α := Fin 3 → ZMod 2), Fintype.card_pi_const, ZMod.card,
        show 2 ^ 3 = 8 by norm_num] at h1
    have hkc : Nat.card φ.ker = (Finset.univ.filter (fun z : F => φ z = 0)).card := by
      rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]; congr 1
    rw [hkc, Nat.card_eq_fintype_card (α := F), hq] at h1
    exact h1
  have hpow : 2 ^ h = 2 ^ (h - 3) * 8 := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add, Nat.sub_add_cancel hh]
  omega

/-- Elementary character sum over `Fˣ`: if `¬ (q - 1) ∣ d`, then `∑_{z : Fˣ} z^d = 0`. -/
theorem sum_units_zpow_eq_zero {q : ℕ} (hq : Fintype.card F = q) (d : ℤ)
    (hndvd : ¬ ((q - 1 : ℤ) ∣ d)) :
    ∑ z : Fˣ, (z : F) ^ d = 0 := by
  have hcyc : IsCyclic Fˣ := inferInstance
  obtain ⟨g, hg⟩ := hcyc.exists_generator
  have hord : orderOf g = q - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
        Fintype.card_units, hq]
  have hgd_ne : (g : F) ^ d ≠ 1 := by
    intro h1
    have hu : g ^ d = 1 := Units.ext (by simpa using h1)
    have hdvd := orderOf_dvd_iff_zpow_eq_one.mpr hu
    rw [hord] at hdvd
    have hq1 : 1 ≤ q := by rw [← hq]; exact Fintype.card_pos
    rw [Nat.cast_sub hq1, Nat.cast_one] at hdvd
    exact hndvd hdvd
  have hsum_mul : (g : F) ^ d * ∑ z : Fˣ, (z : F) ^ d = ∑ z : Fˣ, (z : F) ^ d := by
    rw [Finset.mul_sum]
    conv_rhs => rw [← Equiv.sum_comp (Equiv.mulLeft g)]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp [mul_zpow]
  have hzero : ((g : F) ^ d - 1) * ∑ z : Fˣ, (z : F) ^ d = 0 := by
    rw [sub_mul, one_mul, hsum_mul, sub_self]
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hgd_ne)

/-- Unconditional elementary replacement for Weil's Kloosterman bound:
for every `h ≥ 4` (`q = 2^h ≥ 16`), there exists `z ∈ F \ {0, 1}` with
`absTr h z = 1` and `absTr h z⁻¹ = absTr h 1`. -/
theorem exists_good_z_char2 [CharP F 2] {h : ℕ} (hh : 4 ≤ h) (hq : Fintype.card F = 2 ^ h) :
    ∃ z : F, z ≠ 0 ∧ z ≠ 1 ∧ absTr h z = 1 ∧ absTr h z⁻¹ = absTr h 1 := by
  set q := 2 ^ h
  have hq_ge : 16 ≤ q := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) hh
  by_cases hev : h % 2 = 0
  · -- Even `h`: `absTr 1 = 0`. If no `z` exists, `absTr z + absTr z⁻¹ = 0` for all `z ≠ 0`.
    rw [absTr_one, if_pos hev]
    by_contra hnone
    push Not at hnone
    have heq_all : ∀ z : Fˣ, absTr h (z : F) + absTr h (z : F)⁻¹ = 0 := fun z => by
      rcases absTr_eq_zero_or_one hq (z : F) with h0 | h1
      · rcases absTr_eq_zero_or_one hq (z : F)⁻¹ with hi0 | hi1
        · rw [h0, hi0, add_zero]
        · exfalso
          have hne1 : (z : F)⁻¹ ≠ 1 := fun h => by
            have hz1 : (z : F) = 1 := inv_eq_one.mp h
            rw [hz1, inv_one, absTr_one, if_pos hev] at hi1; exact zero_ne_one hi1
          have := hnone (z : F)⁻¹ (inv_ne_zero z.ne_zero) hne1 hi1
          rw [inv_inv] at this; exact this h0
      · have hne1 : (z : F) ≠ 1 := fun h => by
          rw [h, absTr_one, if_pos hev] at h1; exact zero_ne_one h1
        have hi_ne0 : absTr h (z : F)⁻¹ ≠ 0 := hnone (z : F) z.ne_zero hne1 h1
        have hi1 : absTr h (z : F)⁻¹ = 1 := (absTr_eq_zero_or_one hq _).resolve_left hi_ne0
        rw [h1, hi1, char2_add_self]
    have hsum0 : ∑ z : Fˣ, (z : F) ^ (-1 : ℤ) * (absTr h (z : F) + absTr h (z : F)⁻¹) = 0 :=
      Finset.sum_eq_zero fun z _ => by rw [heq_all z, mul_zero]
    have hsum1 : ∑ z : Fˣ, (z : F) ^ (-1 : ℤ) * (absTr h (z : F) + absTr h (z : F)⁻¹) = 1 := by
      simp_rw [mul_add, Finset.sum_add_distrib, absTr, Finset.mul_sum]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range h),
          Finset.sum_comm (s := Finset.univ) (t := Finset.range h)]
      have hpart1 : ∑ i ∈ Finset.range h, ∑ z : Fˣ, (z : F) ^ (-1 : ℤ) * (z : F) ^ (2 ^ i) = 1 := by
        rw [Finset.sum_eq_single 0]
        · have hterm : ∀ z : Fˣ, (z : F) ^ (-1 : ℤ) * (z : F) ^ (2 ^ 0) = (1 : F) := fun z => by
            simp [zpow_neg_one, inv_mul_cancel₀ z.ne_zero]
          simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_units, hq,
            nsmul_eq_mul, mul_one]
          have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
          have hq0 : (q : F) = 0 := by
            dsimp only [q]
            rw [Nat.cast_pow, Nat.cast_ofNat, h2, zero_pow (by omega)]
          rw [Nat.cast_sub (by omega : 1 ≤ q), hq0, Nat.cast_one, zero_sub, char2_neg_eq]
        · intro i hi hne
          have hpow_ge : 2 ≤ 2 ^ i := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
          have hpow_lt : 2 ^ i < q := Nat.pow_lt_pow_right (by norm_num) (Finset.mem_range.mp hi)
          have hlt : 0 < ((2 ^ i : ℕ) : ℤ) - 1 := by omega
          have hub : ((2 ^ i : ℕ) : ℤ) - 1 < (q - 1 : ℤ) := by omega
          have hnd : ¬ ((q - 1 : ℤ) ∣ (((2 ^ i : ℕ) : ℤ) - 1)) := fun hd => by
            have := Int.le_of_dvd hlt hd; omega
          have := sum_units_zpow_eq_zero hq (((2 ^ i : ℕ) : ℤ) - 1) hnd
          rw [← this]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [show (((2 ^ i : ℕ) : ℤ) - 1) = (-1 : ℤ) + ((2 ^ i : ℕ) : ℤ) by ring,
              zpow_add₀ z.ne_zero, zpow_natCast]
        · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0
      have hpart2 : ∑ i ∈ Finset.range h, ∑ z : Fˣ, (z : F) ^ (-1 : ℤ) * ((z : F)⁻¹) ^ (2 ^ i) = 0 := by
        apply Finset.sum_eq_zero; intro i hi
        have hneg : -(((2 ^ i : ℕ) : ℤ) + 1) = (-1 : ℤ) + -((2 ^ i : ℕ) : ℤ) := by ring
        have hnd : ¬ ((q - 1 : ℤ) ∣ -(((2 ^ i : ℕ) : ℤ) + 1)) := fun hd => by
          have hd' : (q - 1 : ℤ) ∣ ((2 ^ i : ℕ) : ℤ) + 1 := dvd_neg.mp hd
          have hpos : 0 < ((2 ^ i : ℕ) : ℤ) + 1 := by positivity
          have hle := Int.le_of_dvd hpos hd'
          have hlt : 2 ^ i ≤ 2 ^ (h - 1) :=
            Nat.pow_le_pow_right (by norm_num) (by have := Finset.mem_range.mp hi; omega)
          have hq2 : q = 2 * 2 ^ (h - 1) := by
            dsimp only [q]; conv_lhs => rw [show h = (h - 1) + 1 by omega]
            rw [pow_succ]; ring
          have h2_ge : 8 ≤ 2 ^ (h - 1) := by omega
          omega
        have := sum_units_zpow_eq_zero hq (-(((2 ^ i : ℕ) : ℤ) + 1)) hnd
        rw [← this]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [hneg, zpow_add₀ z.ne_zero]
        congr 1
        rw [zpow_neg, zpow_natCast, inv_pow]
      rw [hpart1, hpart2, add_zero]
    rw [hsum1] at hsum0
    exact one_ne_zero hsum0
  · -- Odd `h ≥ 5`: `absTr 1 = 1`.
    have hh5 : 5 ≤ h := by omega
    rw [absTr_one, if_neg hev]
    by_contra hnone
    push Not at hnone
    have hprod_eq : ∀ z : Fˣ, absTr h (z : F) * absTr h (z : F)⁻¹ =
        if (z : F) = 1 then 1 else 0 := fun z => by
      by_cases hz1 : (z : F) = 1
      · simp [hz1, absTr_one, hev]
      · rw [if_neg hz1]
        rcases absTr_eq_zero_or_one hq (z : F) with h0 | h1
        · simp [h0]
        · have hi_ne1 : absTr h (z : F)⁻¹ ≠ 1 := hnone (z : F) z.ne_zero hz1 h1
          have hi0 : absTr h (z : F)⁻¹ = 0 := (absTr_eq_zero_or_one hq _).resolve_right hi_ne1
          simp [hi0]
    -- Show `h^2 < 2^h - 1` for all `h ≥ 5`, so there exists `d ∈ [1, q - 2]` avoiding all `2^i - 2^j (mod q-1)`!
    have hh2_lt : h * h < q - 2 := by
      clear hnone hprod_eq hev hq_ge hh hq
      change h * h < 2 ^ h - 2
      induction h, hh5 using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
        have h2m : 2 * m + 1 < m * m := by nlinarith
        have hpow_ge : 32 ≤ 2 ^ m := calc 32 = 2 ^ 5 := by norm_num
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
        have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
        calc (m + 1) * (m + 1) = m * m + (2 * m + 1) := by ring
          _ < m * m + m * m := Nat.add_lt_add_left h2m _
          _ < (2 ^ m - 2) + (2 ^ m - 2) := Nat.add_lt_add ih ih
          _ ≤ 2 ^ (m + 1) - 2 := by rw [hp]; omega
    set bad : Finset ℕ := (Finset.range h ×ˢ Finset.range h).image
      (fun p => ((2 ^ p.1 + q - 1 - 2 ^ p.2) % (q - 1)))
    have hbad_card : bad.card < (Finset.Ico 1 (q - 1)).card := by
      calc bad.card ≤ (Finset.range h ×ˢ Finset.range h).card := Finset.card_image_le
        _ = h * h := by simp
        _ < q - 2 := hh2_lt
        _ = (Finset.Ico 1 (q - 1)).card := by rw [Nat.card_Ico]; omega
    obtain ⟨d, hd_mem, hd_not_bad⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_card
    have hd1 : 1 ≤ d := (Finset.mem_Ico.mp hd_mem).1
    have hd2 : d < q - 1 := (Finset.mem_Ico.mp hd_mem).2
    have hsum_rhs : ∑ z : Fˣ, (z : F) ^ (-(d : ℤ)) * (if (z : F) = 1 then (1 : F) else 0) = 1 := by
      rw [Finset.sum_eq_single (1 : Fˣ)]
      · simp
      · intro z _ hne; have : (z : F) ≠ 1 := fun h => hne (Units.ext h); simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsum_lhs : ∑ z : Fˣ, (z : F) ^ (-(d : ℤ)) * (absTr h (z : F) * absTr h (z : F)⁻¹) = 0 := by
      simp_rw [absTr, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero; intro i hi
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero; intro j hj
      have hnd : ¬ ((q - 1 : ℤ) ∣ (((2 ^ i : ℕ) : ℤ) - ((2 ^ j : ℕ) : ℤ) - (d : ℤ))) := fun hdvd => by
        have hlt_i : 2 ^ i < q := Nat.pow_lt_pow_right (by norm_num) (Finset.mem_range.mp hi)
        have hlt_j : 2 ^ j < q := Nat.pow_lt_pow_right (by norm_num) (Finset.mem_range.mp hj)
        have hcong : ((2 ^ i + q - 1 - 2 ^ j) % (q - 1) : ℕ) = d := by
          have hz : ((2 ^ i + q - 1 - 2 ^ j : ℕ) : ℤ) ≡ (d : ℤ) [ZMOD (q - 1 : ℤ)] := by
            rw [Int.modEq_iff_dvd]
            have hcast : ((2 ^ i + q - 1 - 2 ^ j : ℕ) : ℤ) =
                ((2 ^ i : ℕ) : ℤ) + ((q : ℤ) - 1) - ((2 ^ j : ℕ) : ℤ) := by
              have hq16 : 16 ≤ q := by
                dsimp only [q]
                calc 16 = 2 ^ 4 := by norm_num
                  _ ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) (by omega)
              have hge1 : 1 ≤ 2 ^ i + q := le_trans (by omega : 1 ≤ q) (Nat.le_add_left q (2 ^ i))
              have hge2 : 2 ^ j ≤ 2 ^ i + q - 1 :=
                le_trans (Nat.le_sub_one_of_lt hlt_j) (Nat.sub_le_sub_right (Nat.le_add_left q (2 ^ i)) 1)
              rw [Nat.cast_sub hge2, Nat.cast_sub hge1, Nat.cast_add, Nat.cast_one]
              ring
            rw [hcast]
            have : (d : ℤ) - (((2 ^ i : ℕ) : ℤ) + ((q : ℤ) - 1) - ((2 ^ j : ℕ) : ℤ)) =
                -(((2 ^ i : ℕ) : ℤ) - ((2 ^ j : ℕ) : ℤ) - (d : ℤ)) - ((q : ℤ) - 1) := by ring
            rw [this]
            exact dvd_sub (dvd_neg.mpr hdvd) dvd_rfl
          have hm : (2 ^ i + q - 1 - 2 ^ j) % (q - 1) = d % (q - 1) := by
            have := hz.symm
            rw [Int.ModEq] at this
            have hcast_q : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
            rw [← hcast_q] at this
            exact_mod_cast this.symm
          rw [hm, Nat.mod_eq_of_lt hd2]
        exact hd_not_bad (Finset.mem_image.mpr ⟨(i, j),
          Finset.mem_product.mpr ⟨hi, hj⟩, hcong⟩)
      have := sum_units_zpow_eq_zero hq (((2 ^ i : ℕ) : ℤ) - ((2 ^ j : ℕ) : ℤ) - (d : ℤ)) hnd
      rw [← this]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [show (((2 ^ i : ℕ) : ℤ) - ((2 ^ j : ℕ) : ℤ) - (d : ℤ)) =
          (-(d : ℤ)) + ((2 ^ i : ℕ) : ℤ) + -((2 ^ j : ℕ) : ℤ) by ring,
          zpow_add₀ z.ne_zero, zpow_add₀ z.ne_zero, zpow_natCast,
          zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, inv_pow, ← mul_assoc]
    have heq : ∑ z : Fˣ, (z : F) ^ (-(d : ℤ)) * (absTr h (z : F) * absTr h (z : F)⁻¹) =
        ∑ z : Fˣ, (z : F) ^ (-(d : ℤ)) * (if (z : F) = 1 then (1 : F) else 0) :=
      Finset.sum_congr rfl fun z _ => by rw [hprod_eq z]
    rw [hsum_lhs, hsum_rhs] at heq
    exact zero_ne_one heq

end Char2TraceBasics

section Theorem4

/-- The characteristic-two projected twisted-cubic point `P_λ(u) = (1, u², u³ + λ u)`. -/
def char2Pt {F : Type u} {K : Type v} [Field F] [Field K] [Algebra F K]
    (lam : K) (u : F) : Fin 3 → K :=
  ![1, (algebraMap F K u) ^ 2, (algebraMap F K u) ^ 3 + lam * algebraMap F K u]

/-- Extended point set `P̄_λ(S)` indexed by `Option F` (`none ↦ (0, 0, 1)`, `some u ↦ P_λ(u)`). -/
def char2ExtPt {F : Type u} {K : Type v} [Field F] [Field K] [Algebra F K]
    (lam : K) : Option F → Fin 3 → K
  | none => ![0, 0, 1]
  | some u => char2Pt lam u

/-- Helper: quadratic normalization of `λ ∈ K \ F` with `[F(λ) : F] = 2`. -/
private theorem char2_quad_normalize {F : Type u} {K : Type v} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    [Field K] [Algebra F K] {h : ℕ} (hq : Fintype.card F = 2 ^ h)
    (lam : K) (hdeg : Module.finrank F (IntermediateField.adjoin F {lam}) = 2) :
    ∃ (T δ : F), T ≠ 0 ∧ absTr h δ = 1 ∧ (lam / algebraMap F K T) ^ 2 + (lam / algebraMap F K T) = algebraMap F K δ := by
  haveI : CharP K 2 := charP_of_injective_ringHom (algebraMap F K).injective 2
  haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have hlam_notF : lam ∉ Set.range (algebraMap F K) := by
    rintro ⟨a, rfl⟩
    have hbot : IntermediateField.adjoin F {algebraMap F K a} = ⊥ :=
      IntermediateField.adjoin_eq_bot_iff.mpr (by rintro _ rfl; exact ⟨a, rfl⟩)
    rw [hbot, IntermediateField.finrank_bot] at hdeg
    norm_num at hdeg
  have hfin : Module.Finite F (IntermediateField.adjoin F {lam}) :=
    Module.finite_of_finrank_pos (by omega)
  have hint : IsIntegral F lam := by
    have hmem : lam ∈ IntermediateField.adjoin F {lam} :=
      IntermediateField.mem_adjoin_simple_self F lam
    have hsub := Algebra.IsIntegral.isIntegral (R := F)
      (⟨lam, hmem⟩ : IntermediateField.adjoin F {lam})
    exact hsub.map (IntermediateField.adjoin F {lam}).val
  have hmp_deg : (minpoly F lam).natDegree = 2 := by
    rw [← IntermediateField.adjoin.finrank hint, hdeg]
  have hmp_monic : (minpoly F lam).Monic := minpoly.monic hint
  set mp := minpoly F lam
  set T : F := mp.coeff 1
  set c0 : F := mp.coeff 0
  have hlam_eq : lam ^ 2 + algebraMap F K T * lam + algebraMap F K c0 = 0 := by
    have hev := minpoly.aeval F lam
    have hpoly : mp = Polynomial.X ^ 2 + Polynomial.C T * Polynomial.X + Polynomial.C c0 := by
      ext d
      match d with
      | 0 => simp [c0]
      | 1 => simp [T]
      | 2 =>
        have hc2 : mp.coeff 2 = 1 := by
          rw [← hmp_deg]; exact hmp_monic.leadingCoeff
        simp [hc2]
      | d + 3 =>
        have hz : mp.coeff (d + 3) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        simp [hz]
    change Polynomial.aeval lam mp = 0 at hev
    rw [hpoly] at hev
    simpa [Polynomial.aeval_def, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C] using hev
  have hT_ne : T ≠ 0 := by
    intro hT0
    -- In char 2, `λ² = c0 = (√c0)²` implies `λ = √c0 ∈ F`, contradiction!
    obtain ⟨s, hs⟩ := char2_pow_two_surj (F := F) c0
    have hsq : lam ^ 2 = (algebraMap F K s) ^ 2 := by
      rw [hT0, map_zero, zero_mul, add_zero] at hlam_eq
      dsimp only at hs
      rw [← map_pow, hs]
      exact char2_eq_of_add_eq_zero hlam_eq
    exact hlam_notF ⟨s, char2_pow_two_inj (F := K) hsq.symm⟩
  set δ : F := c0 / T ^ 2
  have hnorm : (lam / algebraMap F K T) ^ 2 + (lam / algebraMap F K T) = algebraMap F K δ := by
    have hTK : algebraMap F K T ≠ 0 := (map_ne_zero (algebraMap F K)).mpr hT_ne
    have h1 : lam ^ 2 + algebraMap F K T * lam = algebraMap F K c0 :=
      char2_eq_of_add_eq_zero hlam_eq
    dsimp only [δ]
    rw [map_div₀, map_pow, div_pow]
    field_simp [hTK]
    linear_combination h1
  have htr1 : absTr h δ = 1 := by
    rcases absTr_eq_zero_or_one hq δ with h0 | h1
    · exfalso
      obtain ⟨y, hy⟩ := (absTr_eq_zero_iff_wp (by
        have : 2 ≤ 2 ^ h := by rw [← hq]; exact Fintype.one_lt_card
        by_contra hh0; push Not at hh0; interval_cases h; simp at this) hq δ).mp h0
      set μ := lam / algebraMap F K T
      have hfac : (μ + algebraMap F K y) * (μ + algebraMap F K y + 1) = 0 := by
        have hμ : μ ^ 2 + μ = algebraMap F K δ := hnorm
        have hyK : (algebraMap F K y) ^ 2 + algebraMap F K y = algebraMap F K δ := by
          rw [← map_pow, ← map_add, hy]
        have : (μ + algebraMap F K y) * (μ + algebraMap F K y + 1) =
            (μ ^ 2 + μ) + ((algebraMap F K y) ^ 2 + algebraMap F K y) := by
          rw [mul_add, mul_one, ← sq, char2_add_sq]; ring
        rw [this, hμ, hyK, char2_add_self]
      rcases mul_eq_zero.mp hfac with hz | ho
      · have hμy : μ = algebraMap F K y := char2_eq_of_add_eq_zero hz
        have hTK : algebraMap F K T ≠ 0 := (map_ne_zero (algebraMap F K)).mpr hT_ne
        exact hlam_notF ⟨T * y, by rw [map_mul, ← hμy]; dsimp only [μ]; field_simp [hTK]⟩
      · have hμy : μ = algebraMap F K (y + 1) := by
          rw [map_add, map_one]; exact char2_eq_of_add_eq_zero (by simpa [add_assoc] using ho)
        have hTK : algebraMap F K T ≠ 0 := (map_ne_zero (algebraMap F K)).mpr hT_ne
        exact hlam_notF ⟨T * (y + 1), by rw [map_mul, ← hμy]; dsimp only [μ]; field_simp [hTK]⟩
    · exact h1
  exact ⟨T, δ, hT_ne, htr1, hnorm⟩

set_option maxHeartbeats 800000 in
/-- **Theorem 4(1) (Quadratic-extension density bound in characteristic two):**
For `q = 2^h ≥ 8`, `λ` quadratic over `F`, and any `S ⊆ F` such that `P_λ(S)` is `MDS(3)`,
we have `8 * S.card ≤ 7 * q` (i.e., `|S| ≤ 7q / 8`). -/
theorem thm4_quadratic_ext_density_bound {F : Type u} {K : Type v}
    [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    [Field K] [DecidableEq K] [Algebra F K] {h : ℕ} (hh : 3 ≤ h) (hq : Fintype.card F = 2 ^ h)
    (lam : K) (hdeg : Module.finrank F (IntermediateField.adjoin F {lam}) = 2)
    (S : Finset F) (hmds3 : IsMds3 (fun i : Fin S.card => char2Pt lam (S.equivFin.symm i).1)) :
    8 * S.card ≤ 7 * Fintype.card F := by
  haveI : CharP K 2 := charP_of_injective_ringHom (algebraMap F K).injective 2
  haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  -- Step 1: Normalize `λ` so `λ² + λ = δ ∈ F` with `absTr h δ = 1`, keeping `|S|` unchanged!
  obtain ⟨T, δ, hT_ne, htrδ, hlam_sq⟩ := char2_quad_normalize hq lam hdeg
  obtain ⟨sqrtT, hsqrtT⟩ := char2_pow_two_surj (F := F) T
  have hsqrtT_ne : sqrtT ≠ 0 := fun h0 => hT_ne (by dsimp only at hsqrtT; rw [← hsqrtT, h0, zero_pow (by norm_num)])
  set μ : K := lam / algebraMap F K T
  have hμ_sq : μ ^ 2 = μ + algebraMap F K δ := char2_eq_of_add_eq_zero (by
    rw [← add_assoc, hlam_sq, char2_add_self])
  have hμ_notF : μ ∉ Set.range (algebraMap F K) := by
    rintro ⟨a, ha⟩
    have hTK : algebraMap F K T ≠ 0 := (map_ne_zero (algebraMap F K)).mpr hT_ne
    have hlam_eq : lam = algebraMap F K (T * a) := by
      rw [map_mul, ha]; dsimp only [μ]; field_simp [hTK]
    have hbot : IntermediateField.adjoin F {lam} = ⊥ :=
      IntermediateField.adjoin_eq_bot_iff.mpr (by rintro _ rfl; exact ⟨T * a, hlam_eq.symm⟩)
    rw [hbot, IntermediateField.finrank_bot] at hdeg
    norm_num at hdeg
  let S' : Finset F := S.image (· / sqrtT)
  have hS'_card : S'.card = S.card :=
    Finset.card_image_of_injective S (fun a b hab => by
      have := congrArg (· * sqrtT) hab; simpa [div_mul_cancel₀ _ hsqrtT_ne] using this)
  have hmds_S' : IsMds3 (fun i : Fin S'.card => char2Pt μ (S'.equivFin.symm i).1) := by
    -- Diagonal projectivity `diag(1, T⁻¹, (sqrtT * T)⁻¹)` maps `char2Pt lam (sqrtT * v)` to `char2Pt μ v`!
    let eDiag : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K) :=
      { toFun := fun w => ![w 0, (algebraMap F K T)⁻¹ * w 1, (algebraMap F K (sqrtT * T))⁻¹ * w 2]
        invFun := fun w => ![w 0, algebraMap F K T * w 1, algebraMap F K (sqrtT * T) * w 2]
        map_add' := fun a b => by ext r; fin_cases r <;> simp <;> ring
        map_smul' := fun c a => by ext r; fin_cases r <;> simp <;> ring
        left_inv := fun w => by
          have hTK : algebraMap F K T ≠ 0 := (map_ne_zero _).mpr hT_ne
          have hST : algebraMap F K (sqrtT * T) ≠ 0 := (map_ne_zero _).mpr (mul_ne_zero hsqrtT_ne hT_ne)
          ext r; fin_cases r
          · simp
          · simp [hTK]
          · change algebraMap F K (sqrtT * T) * ((algebraMap F K (sqrtT * T))⁻¹ * w 2) = w 2
            exact mul_inv_cancel_left₀ hST _
        right_inv := fun w => by
          have hTK : algebraMap F K T ≠ 0 := (map_ne_zero _).mpr hT_ne
          have hST : algebraMap F K (sqrtT * T) ≠ 0 := (map_ne_zero _).mpr (mul_ne_zero hsqrtT_ne hT_ne)
          ext r; fin_cases r
          · simp
          · simp [hTK]
          · change (algebraMap F K (sqrtT * T))⁻¹ * (algebraMap F K (sqrtT * T) * w 2) = w 2
            exact inv_mul_cancel_left₀ hST _ }
    let φ : Fin S'.card → Fin S.card := fun i =>
      S.equivFin ⟨(S'.equivFin.symm i).1 * sqrtT, by
        obtain ⟨u, hu, he⟩ := Finset.mem_image.mp (S'.equivFin.symm i).2
        have : u = (S'.equivFin.symm i).1 * sqrtT := by
          rw [← he, div_mul_cancel₀ _ hsqrtT_ne]
        rwa [← this]⟩
    have hφ_inj : Function.Injective φ := fun a b hab => by
      have hv := congrArg (fun x => (S.equivFin.symm x).1) hab
      simp only [φ, Equiv.symm_apply_apply] at hv
      exact S'.equivFin.symm.injective (Subtype.ext (mul_right_cancel₀ hsqrtT_ne hv))
    have hstep := isMdsL_comp_linearEquiv _ eDiag (isMdsL_comp_injective _ φ hφ_inj hmds3)
    have hfun : (fun i : Fin S'.card => char2Pt μ (S'.equivFin.symm i).1) =
        (fun i : Fin S'.card => eDiag (char2Pt lam (S.equivFin.symm (φ i)).1)) := by
      ext i r
      have hTK : algebraMap F K T ≠ 0 := (map_ne_zero _).mpr hT_ne
      have hsqK : (algebraMap F K sqrtT) ^ 2 = algebraMap F K T := by dsimp only at hsqrtT; rw [← map_pow, hsqrtT]
      have hST : algebraMap F K (sqrtT * T) ≠ 0 := (map_ne_zero _).mpr (mul_ne_zero hsqrtT_ne hT_ne)
      change char2Pt μ (S'.equivFin.symm i).1 r = eDiag (char2Pt lam (S.equivFin.symm (φ i)).1) r
      have hvi : (S.equivFin.symm (φ i)).1 = (S'.equivFin.symm i).1 * sqrtT := by
        simp [φ]
      rw [hvi]
      fin_cases r
      · simp [eDiag, char2Pt]
      · simp [eDiag, char2Pt, map_mul, mul_pow, hsqK]; field_simp [hTK]
      · simp only [eDiag, char2Pt, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          Matrix.cons_val, map_mul, μ]
        rw [← hsqK]; field_simp [(map_ne_zero (algebraMap F K)).mpr hsqrtT_ne]
    rw [hfun]; exact hstep
  -- Step 2: Shared helper — given `(r, a)` with `r ∉ {0, 1}`, `a ≠ 0`, `R = r/a² + 1 ≠ 0`,
  -- `c = r + a²` (`tr c = 0`), `c' = r⁻¹ + a²/r²` (`tr c' = 1`), and `r^(q/2) + r ≠ c`,
  -- every `z ∈ W_s ∩ W_t` produces a concurrent triple of pairwise-disjoint secants.
  have htriple_of_W : ∀ (r a : F),
      r ≠ 0 → r ≠ 1 → a ≠ 0 →
      r / a ^ 2 + 1 ≠ 0 →
      absTr h (r + a ^ 2) = 0 →
      absTr h (r⁻¹ + a ^ 2 / r ^ 2) = 1 →
      r ^ (2 ^ (h - 1)) + r ≠ r + a ^ 2 →
      let s := a⁻¹
      let t := r * a⁻¹
      let R := r / a ^ 2 + 1
      let Zs0 := (s ^ 2 * R + δ) / R ^ 2
      let Zt0 := (s * t * R + δ * r⁻¹) / R ^ 2
      let W := Finset.univ.filter (fun z : F =>
        ∃ x x' : F, absTr h ((R / s ^ 2) * x) = 0 ∧ absTr h ((R / t ^ 2) * x') = 0 ∧
          z = Zs0 + (x ^ 2 + x) ∧ z = Zt0 + r⁻¹ * (x' ^ 2 + x'))
      W.card = 2 ^ (h - 3) ∧
      ∀ z ∈ W, ∃ (u1 v1 u2 v2 u3 v3 : F),
        ({u1, v1, u2, v2, u3, v3} : Finset F).card = 6 ∧
        u1 + v1 = s ∧ u2 + v2 = s ∧ u3 + v3 = t ∧
        z = Zs0 + ((u1 * v1) / R) ^ 2 + (u1 * v1) / R ∧
        z = Zs0 + ((u2 * v2) / R) ^ 2 + (u2 * v2) / R ∧
        z = Zt0 + r⁻¹ * (((u3 * v3) / R) ^ 2 + (u3 * v3) / R) ∧
        ∃ P : Fin 3 → K, P ≠ 0 ∧
          P ∈ Submodule.span K {char2Pt μ u1, char2Pt μ v1} ∧
          P ∈ Submodule.span K {char2Pt μ u2, char2Pt μ v2} ∧
          P ∈ Submodule.span K {char2Pt μ u3, char2Pt μ v3} := by
    intro r a hr0 hr1 ha0 hR0 htr_c htr_c' hne_c
    dsimp only
    set s := a⁻¹
    set t := r * a⁻¹
    set R := r / a ^ 2 + 1
    set c := R / s ^ 2
    set c' := R / t ^ 2
    set Zs0 := (s ^ 2 * R + δ) / R ^ 2
    set Zt0 := (s * t * R + δ * r⁻¹) / R ^ 2
    have hs0 : s ≠ 0 := inv_ne_zero ha0
    have ht0 : t ≠ 0 := mul_ne_zero hr0 hs0
    have hst_ne : s ≠ t := fun he => hr1 (mul_right_cancel₀ hs0 (by simpa [t] using he.symm))
    have hc_eq : c = r + a ^ 2 := by
      dsimp only [c, R, s]; field_simp [ha0]
    have hc'_eq : c' = r⁻¹ + a ^ 2 / r ^ 2 := by
      dsimp only [c', R, t]; field_simp [hr0, ha0]
    have hR_eq : R = s * t + 1 := by
      dsimp only [R, s, t]; field_simp [ha0]
    have hc_ne0 : c ≠ 0 := by
      intro h0
      rw [hc_eq] at h0
      have : r / a ^ 2 + 1 = 0 := by
        have := char2_eq_of_add_eq_zero h0
        rw [this]; field_simp [ha0]; exact char2_add_self _
      exact hR0 this
    rw [← hc_eq] at htr_c hne_c
    rw [← hc'_eq] at htr_c'
    -- Find `β ∈ F` with `β^(q/2) + β = c`.
    obtain ⟨β, hβ⟩ := (absTr_eq_zero_iff_wp (by omega) hq (c ^ 2)).mp
      (by rwa [absTr_sq hq])
    have hβ_adj : β ^ (2 ^ (h - 1)) + β = c := by
      apply char2_pow_two_inj (F := F)
      dsimp only
      rw [char2_add_sq, ← pow_mul, ← pow_succ, show h - 1 + 1 = h by omega,
          ← hq, FiniteField.pow_card, add_comm, hβ]
    -- Check `1, β, r` are `F₂`-independent!
    have hind : ∀ c1 c2 c3 : F, (c1 = 0 ∨ c1 = 1) → (c2 = 0 ∨ c2 = 1) → (c3 = 0 ∨ c3 = 1) →
        c1 * 1 + c2 * β + c3 * r = 0 → c1 = 0 ∧ c2 = 0 ∧ c3 = 0 := by
      intro c1 c2 c3 h1 h2 h3 hlin
      have hbad_adj : ∀ x : F, x ^ (2 ^ (h - 1)) + x = 0 → x = 0 ∨ x = 1 := fun x hx => by
        have hsq : x ^ 2 = x := by
          have := congrArg (· ^ 2) (char2_eq_of_add_eq_zero hx)
          rw [← pow_mul, ← pow_succ, show h - 1 + 1 = h by omega, ← hq, FiniteField.pow_card] at this
          exact this.symm
        have : x * (x + 1) = 0 := by rw [mul_add, mul_one, ← sq, hsq, char2_add_self]
        rcases mul_eq_zero.mp this with h0 | h1'
        · exact Or.inl h0
        · exact Or.inr (char2_eq_of_add_eq_zero h1')
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl
      · exact ⟨rfl, rfl, rfl⟩
      · simp at hlin; exact absurd hlin hr0
      · simp at hlin; rw [hlin, zero_pow (by positivity), add_zero] at hβ_adj
        exact absurd hβ_adj.symm hc_ne0
      · simp at hlin
        have hrb : r = β := char2_eq_of_add_eq_zero (by linear_combination hlin)
        rw [hrb, hβ_adj] at hne_c; exact absurd rfl hne_c
      · simp at hlin
      · simp at hlin; exact absurd (char2_eq_of_add_eq_zero (by linear_combination hlin)) hr1.symm
      · simp at hlin
        have hb1 : β = 1 := char2_eq_of_add_eq_zero (by linear_combination hlin)
        rw [hb1, one_pow, char2_add_self] at hβ_adj
        exact absurd hβ_adj.symm hc_ne0
      · simp at hlin
        have hrb : r = β + 1 := char2_eq_of_add_eq_zero (by linear_combination hlin)
        have : r ^ (2 ^ (h - 1)) + r = c := by
          rw [hrb, char2_add_pow_two_pow, one_pow, ← hβ_adj]
          have h11 : (1 : F) + 1 = 0 := char2_add_self 1
          linear_combination h11
        exact absurd this hne_c
    -- Characterize `W` as the intersection of 3 affine trace hyperplanes!
    have hW_eq : (Finset.univ.filter (fun z : F =>
        ∃ x x' : F, absTr h (c * x) = 0 ∧ absTr h (c' * x') = 0 ∧
          z = Zs0 + (x ^ 2 + x) ∧ z = Zt0 + r⁻¹ * (x' ^ 2 + x'))) =
        Finset.univ.filter (fun z : F =>
          absTr h (1 * z) = absTr h Zs0 ∧
          absTr h (β * z) = absTr h (β * Zs0) ∧
          absTr h (r * z) = absTr h (r * Zt0)) := by
      ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, x', hx, _, hz1, hz2⟩
        refine ⟨?_, ?_, ?_⟩
        · rw [one_mul, hz1, absTr_add, absTr_wp hq x, add_zero]
        · rw [hz1, mul_add, absTr_add, absTr_mul_wp (by omega) hq β x, hβ_adj, hx, add_zero]
        · rw [hz2, mul_add, absTr_add, ← mul_assoc, mul_inv_cancel₀ hr0, one_mul,
              absTr_wp hq x', add_zero]
      · rintro ⟨h1, h2, h3⟩
        rw [one_mul] at h1
        have htr_z1 : absTr h (z + Zs0) = 0 := by rw [absTr_add, h1, char2_add_self]
        obtain ⟨x, hx⟩ := (absTr_eq_zero_iff_wp (by omega) hq (z + Zs0)).mp htr_z1
        have hcx : absTr h (c * x) = 0 := by
          rw [← hβ_adj, ← absTr_mul_wp (by omega) hq β x, hx, mul_add, absTr_add, h2, char2_add_self]
        have htr_z2 : absTr h (r * (z + Zt0)) = 0 := by rw [mul_add, absTr_add, h3, char2_add_self]
        obtain ⟨x', hx'⟩ := (absTr_eq_zero_iff_wp (by omega) hq (r * (z + Zt0))).mp htr_z2
        have hx'_good : ∃ x'' : F, absTr h (c' * x'') = 0 ∧ x'' ^ 2 + x'' = r * (z + Zt0) := by
          rcases absTr_eq_zero_or_one hq (c' * x') with h0 | h1'
          · exact ⟨x', h0, hx'⟩
          · refine ⟨x' + 1, ?_, ?_⟩
            · rw [mul_add, mul_one, absTr_add, h1', htr_c', char2_add_self]
            · rw [char2_add_sq, one_pow, ← hx']
              have h11 : (1 : F) + 1 = 0 := char2_add_self 1
              linear_combination h11
        obtain ⟨x'', hx'', hx''_eq⟩ := hx'_good
        refine ⟨x, x'', hcx, hx'', ?_, ?_⟩
        · exact char2_eq_of_add_eq_zero (by rw [← add_assoc, hx, char2_add_self])
        · have : r⁻¹ * (x'' ^ 2 + x'') = z + Zt0 := by
            rw [hx''_eq, ← mul_assoc, inv_mul_cancel₀ hr0, one_mul]
          exact char2_eq_of_add_eq_zero (by rw [← add_assoc, ← this, add_comm (r⁻¹ * _), char2_add_self])
    refine ⟨?_, ?_⟩
    · rw [hW_eq]
      exact card_three_trace_hyperplanes hh hq hind _ _ _
        (absTr_eq_zero_or_one hq _) (absTr_eq_zero_or_one hq _) (absTr_eq_zero_or_one hq _)
    · intro z hz
      obtain ⟨x, x', hx, hx', hz1, hz2⟩ := (Finset.mem_filter.mp hz).2
      -- Two disjoint `s`-pairs from `x` and `x + 1` (since `tr(c) = 0`), one `t`-pair from `x'`.
      have hp1_tr : absTr h ((R * x) / s ^ 2) = 0 := by
        simpa [c, div_mul_eq_mul_div] using hx
      have hp2_tr : absTr h ((R * (x + 1)) / s ^ 2) = 0 := by
        have : (R * (x + 1)) / s ^ 2 = c * x + c := by dsimp only [c]; ring
        rw [this, absTr_add, hx, htr_c, add_zero]
      have hp3_tr : absTr h ((R * x') / t ^ 2) = 0 := by
        simpa [c', div_mul_eq_mul_div] using hx'
      obtain ⟨w1, hw1⟩ := (absTr_eq_zero_iff_wp (by omega) hq ((R * x) / s ^ 2)).mp hp1_tr
      obtain ⟨w2, hw2⟩ := (absTr_eq_zero_iff_wp (by omega) hq ((R * (x + 1)) / s ^ 2)).mp hp2_tr
      obtain ⟨w3, hw3⟩ := (absTr_eq_zero_iff_wp (by omega) hq ((R * x') / t ^ 2)).mp hp3_tr
      set u1 := s * w1; set v1 := u1 + s
      set u2 := s * w2; set v2 := u2 + s
      set u3 := t * w3; set v3 := u3 + t
      have huv1 : u1 * v1 = R * x := by
        have : u1 * v1 = s ^ 2 * (w1 ^ 2 + w1) := by dsimp only [u1, v1]; ring
        rw [this, hw1]; field_simp [hs0]
      have huv2 : u2 * v2 = R * (x + 1) := by
        have : u2 * v2 = s ^ 2 * (w2 ^ 2 + w2) := by dsimp only [u2, v2]; ring
        rw [this, hw2]; field_simp [hs0]
      have huv3 : u3 * v3 = R * x' := by
        have : u3 * v3 = t ^ 2 * (w3 ^ 2 + w3) := by dsimp only [u3, v3]; ring
        rw [this, hw3]; field_simp [ht0]
      have hs1 : u1 + v1 = s := by dsimp only [v1]; rw [← add_assoc, char2_add_self, zero_add]
      have hs2 : u2 + v2 = s := by dsimp only [v2]; rw [← add_assoc, char2_add_self, zero_add]
      have hs3 : u3 + v3 = t := by dsimp only [v3]; rw [← add_assoc, char2_add_self, zero_add]
      have hne_12 : u1 * v1 ≠ u2 * v2 := by
        rw [huv1, huv2]; intro he
        have : x = x + 1 := mul_left_cancel₀ hR0 he
        exact one_ne_zero (add_left_cancel (a := x) (by simpa using this.symm))
      -- Concurrency point `P = (1, R + μ, (R² / s) * z + μ * (s + t))`
      let P : Fin 3 → K := ![1, algebraMap F K R + μ,
        algebraMap F K (R ^ 2 / s * z) + μ * algebraMap F K (s + t)]
      have hP_ne : P ≠ 0 := fun h0 => by have := congrFun h0 0; simp [P] at this
      have hP_on_secant : ∀ (u v σ : F), u ≠ v → u + v = σ →
          algebraMap F K (R ^ 2 / s * z) + μ * algebraMap F K (s + t) =
            (algebraMap F K (σ + (u * v) / σ) + μ / algebraMap F K σ) *
              (algebraMap F K R + μ) +
            (algebraMap F K ((u * v) ^ 2 / σ) + μ * algebraMap F K ((u * v) / σ)) →
          P ∈ Submodule.span K {char2Pt μ u, char2Pt μ v} := by
        intro u v σ huv hsum hline
        set p := u * v
        have hσ0 : σ ≠ 0 := fun h0 => huv (char2_eq_of_add_eq_zero (hsum.trans h0))
        have hden : (algebraMap F K v) ^ 2 + (algebraMap F K u) ^ 2 ≠ 0 := by
          rw [← char2_add_sq (F := K), ← map_add, show v + u = u + v from add_comm v u, hsum]
          exact pow_ne_zero 2 ((map_ne_zero _).mpr hσ0)
        set m : K := algebraMap F K (σ + p / σ) + μ / algebraMap F K σ
        set b : K := algebraMap F K (p ^ 2 / σ) + μ * algebraMap F K (p / σ)
        have hon : ∀ w : F, w ^ 2 + σ * w = p →
            (algebraMap F K w) ^ 3 + μ * algebraMap F K w = m * (algebraMap F K w) ^ 2 + b := by
          intro w hw
          have hσK : algebraMap F K σ ≠ 0 := (map_ne_zero _).mpr hσ0
          have hwK : (algebraMap F K w) ^ 2 + algebraMap F K σ * algebraMap F K w = algebraMap F K p := by
            rw [← map_pow, ← map_mul, ← map_add, hw]
          have h1 : (algebraMap F K w) ^ 3 =
              (algebraMap F K σ + algebraMap F K p / algebraMap F K σ) * (algebraMap F K w) ^ 2 +
              algebraMap F K (p ^ 2 / σ) := by
            simp only [map_div₀, map_pow]
            field_simp [hσK]
            -- `σ w³ = (σ² + p) w² + p²`: since `w² + σ w = p`, `σ w = w² + p`, so `σ w³ = w⁴ + p w²`!
            have h4 : (algebraMap F K w) ^ 4 + (algebraMap F K σ) ^ 2 * (algebraMap F K w) ^ 2 =
                (algebraMap F K p) ^ 2 := by
              have := congrArg (· ^ 2) hwK
              rw [char2_add_sq, mul_pow, ← pow_mul, show 2 * 2 = 4 by norm_num] at this
              exact this
            have hpw : algebraMap F K σ * algebraMap F K w = (algebraMap F K w) ^ 2 + algebraMap F K p := by
              have h2K : (2 : K) = 0 := char2_two_eq_zero
              exact char2_eq_of_add_eq_zero (by linear_combination hwK + h2K * (algebraMap F K p))
            have h4' : (algebraMap F K w) ^ 4 = (algebraMap F K σ) ^ 2 * (algebraMap F K w) ^ 2 + (algebraMap F K p) ^ 2 :=
              char2_eq_of_add_eq_zero (by rw [← add_assoc, h4, char2_add_self])
            have hstep : (algebraMap F K w) ^ 3 * algebraMap F K σ =
                (algebraMap F K w) ^ 2 * (algebraMap F K σ * algebraMap F K w) := by ring
            rw [hstep, hpw, mul_add, ← pow_add, show 2 + 2 = 4 by norm_num, h4']
            ring
          have h2 : μ * algebraMap F K w =
              (μ / algebraMap F K σ) * (algebraMap F K w) ^ 2 + μ * algebraMap F K (p / σ) := by
            simp only [map_div₀]
            field_simp [hσK]
            have hpw : algebraMap F K σ * algebraMap F K w = (algebraMap F K w) ^ 2 + algebraMap F K p := by
              have h2K : (2 : K) = 0 := char2_two_eq_zero
              exact char2_eq_of_add_eq_zero (by linear_combination hwK + h2K * (algebraMap F K p))
            rw [mul_assoc, mul_comm (algebraMap F K w), hpw, mul_add]
          dsimp only [m, b]; simp only [map_add, map_div₀] at h1 h2 ⊢
          linear_combination h1 + h2
        have hpu : (algebraMap F K u) ^ 2 + algebraMap F K σ * algebraMap F K u = algebraMap F K p := by
          rw [← map_pow, ← map_mul, ← map_add, ← hsum]; congr 1; dsimp only [p]
          ring_nf; simp [char2_two_eq_zero]
        have hpv : (algebraMap F K v) ^ 2 + algebraMap F K σ * algebraMap F K v = algebraMap F K p := by
          rw [← map_pow, ← map_mul, ← map_add, ← hsum]; congr 1; dsimp only [p]
          ring_nf; simp [char2_two_eq_zero]
        have hx_ne : (algebraMap F K v) ^ 2 + (algebraMap F K u) ^ 2 ≠ 0 := hden
        set xP : K := algebraMap F K R + μ
        set α : K := ((algebraMap F K v) ^ 2 + xP) / ((algebraMap F K v) ^ 2 + (algebraMap F K u) ^ 2)
        set βc : K := (xP + (algebraMap F K u) ^ 2) / ((algebraMap F K v) ^ 2 + (algebraMap F K u) ^ 2)
        have hcomb : α • char2Pt μ u + βc • char2Pt μ v = P := by
          ext i; fin_cases i
          · change α * 1 + βc * 1 = 1
            dsimp only [α, βc]; field_simp [hx_ne]; ring_nf; simp [char2_two_eq_zero]
          · change α * (algebraMap F K u) ^ 2 + βc * (algebraMap F K v) ^ 2 = xP
            dsimp only [α, βc]; field_simp [hx_ne]; ring_nf; simp [char2_two_eq_zero]
          · change α * ((algebraMap F K u) ^ 3 + μ * algebraMap F K u) +
                βc * ((algebraMap F K v) ^ 3 + μ * algebraMap F K v) =
                algebraMap F K (R ^ 2 / s * z) + μ * algebraMap F K (s + t)
            have h1 := hon u (by rw [← map_pow, ← map_mul, ← map_add] at hpu; exact (algebraMap F K).injective hpu)
            have h2 := hon v (by rw [← map_pow, ← map_mul, ← map_add] at hpv; exact (algebraMap F K).injective hpv)
            rw [h1, h2, hline]
            dsimp only [α, βc, xP]
            field_simp [hx_ne]
            ring_nf; simp [char2_two_eq_zero]
        rw [← hcomb, Submodule.mem_span_pair]
        exact ⟨α, βc, rfl⟩
      -- Show `P` lies on all 3 secants and the 6 vertices are pairwise distinct!
      have hline_s : ∀ p : F, z = Zs0 + ((p / R) ^ 2 + p / R) →
          algebraMap F K (R ^ 2 / s * z) + μ * algebraMap F K (s + t) =
            (algebraMap F K (s + p / s) + μ / algebraMap F K s) * (algebraMap F K R + μ) +
            (algebraMap F K (p ^ 2 / s) + μ * algebraMap F K (p / s)) := by
        intro p hp
        have h1 : (algebraMap F K (s + p / s) + μ / algebraMap F K s) * (algebraMap F K R + μ) +
            (algebraMap F K (p ^ 2 / s) + μ * algebraMap F K (p / s)) =
            algebraMap F K (s * R + (p ^ 2 + R * p + δ) / s) +
              μ * algebraMap F K (s + (R + 1) / s) := by
          have hsK : algebraMap F K s ≠ 0 := (map_ne_zero _).mpr hs0
          simp only [map_add, map_mul, map_div₀, map_pow, map_one]
          have hμ_use : μ * μ = μ + algebraMap F K δ := by rw [← sq, hμ_sq]
          field_simp [hsK]
          have h2K : (2 : K) = 0 := char2_two_eq_zero
          linear_combination hμ_use + h2K * (algebraMap F K p * μ)
        rw [h1]
        congr 1
        · congr 1
          rw [hp]; dsimp only [Zs0]; field_simp [hs0, hR0]
          ring_nf
        · congr 1; congr 1
          rw [hR_eq]; field_simp [hs0]
          ring_nf; simp [char2_two_eq_zero]
      have hline_t : ∀ p : F, z = Zt0 + r⁻¹ * ((p / R) ^ 2 + p / R) →
          algebraMap F K (R ^ 2 / s * z) + μ * algebraMap F K (s + t) =
            (algebraMap F K (t + p / t) + μ / algebraMap F K t) * (algebraMap F K R + μ) +
            (algebraMap F K (p ^ 2 / t) + μ * algebraMap F K (p / t)) := by
        intro p hp
        have h1 : (algebraMap F K (t + p / t) + μ / algebraMap F K t) * (algebraMap F K R + μ) +
            (algebraMap F K (p ^ 2 / t) + μ * algebraMap F K (p / t)) =
            algebraMap F K (t * R + (p ^ 2 + R * p + δ) / t) +
              μ * algebraMap F K (t + (R + 1) / t) := by
          have htK : algebraMap F K t ≠ 0 := (map_ne_zero _).mpr ht0
          simp only [map_add, map_mul, map_div₀, map_pow, map_one]
          have hμ_use : μ * μ = μ + algebraMap F K δ := by rw [← sq, hμ_sq]
          field_simp [htK]
          have h2K : (2 : K) = 0 := char2_two_eq_zero
          linear_combination hμ_use + h2K * (algebraMap F K p * μ)
        rw [h1]
        congr 1
        · congr 1
          have ht_eq : t = r * s := rfl
          rw [hp, ht_eq]; dsimp only [Zt0]; field_simp [hr0, hs0, hR0]
          ring_nf; simp [char2_add_self, char2_two_eq_zero, char2_four_eq_zero, char2_neg_eq]; ring
        · congr 1; congr 1
          rw [hR_eq]; field_simp [ht0]
          ring_nf; simp [char2_add_self, char2_two_eq_zero, char2_four_eq_zero, char2_neg_eq]
      -- Check: if `u ∈ {u1, v1, u2, v2}` and `u ∈ {u3, v3}`, then the `s`-line and
      -- `t`-line through `u` have distinct slopes (different `μ`-coeffs `1/s ≠ 1/t`), hence meet
      -- only at `x = u² ∈ F`, contradicting `xP = R + μ ∉ F`!
      have hno_share : ∀ (p p' : F),
          (algebraMap F K (s + p / s) + μ / algebraMap F K s) * (algebraMap F K R + μ) +
            (algebraMap F K (p ^ 2 / s) + μ * algebraMap F K (p / s)) =
          (algebraMap F K (t + p' / t) + μ / algebraMap F K t) * (algebraMap F K R + μ) +
            (algebraMap F K (p' ^ 2 / t) + μ * algebraMap F K (p' / t)) →
          ∀ u0 : F, u0 ^ 2 + s * u0 = p → u0 ^ 2 + t * u0 = p' → False := by
        intro p p' hyeq u0 hp1 hp2
        have hdiff_line : ((algebraMap F K (s + p / s) + μ / algebraMap F K s) +
            (algebraMap F K (t + p' / t) + μ / algebraMap F K t)) *
            ((algebraMap F K R + μ) + (algebraMap F K u0) ^ 2) = 0 := by
          have hsK : algebraMap F K s ≠ 0 := (map_ne_zero _).mpr hs0
          have htK : algebraMap F K t ≠ 0 := (map_ne_zero _).mpr ht0
          have h1 : algebraMap F K (u0 ^ 3) + μ * algebraMap F K u0 =
              (algebraMap F K (s + p / s) + μ / algebraMap F K s) * (algebraMap F K u0) ^ 2 +
              (algebraMap F K (p ^ 2 / s) + μ * algebraMap F K (p / s)) := by
            rw [← hp1]; simp only [map_add, map_mul, map_div₀, map_pow]
            field_simp [hsK]; ring_nf; simp [char2_two_eq_zero, char2_three_eq_one, char2_four_eq_zero, char2_sub_eq_add, char2_neg_eq]
          have h2 : algebraMap F K (u0 ^ 3) + μ * algebraMap F K u0 =
              (algebraMap F K (t + p' / t) + μ / algebraMap F K t) * (algebraMap F K u0) ^ 2 +
              (algebraMap F K (p' ^ 2 / t) + μ * algebraMap F K (p' / t)) := by
            rw [← hp2]; simp only [map_add, map_mul, map_div₀, map_pow]
            field_simp [htK]; ring_nf; simp [char2_two_eq_zero, char2_three_eq_one, char2_four_eq_zero, char2_sub_eq_add, char2_neg_eq]
          set m1 := algebraMap F K (s + p / s) + μ / algebraMap F K s
          set b1 := algebraMap F K (p ^ 2 / s) + μ * algebraMap F K (p / s)
          set m2 := algebraMap F K (t + p' / t) + μ / algebraMap F K t
          set b2 := algebraMap F K (p' ^ 2 / t) + μ * algebraMap F K (p' / t)
          have h12 : m1 * (algebraMap F K u0) ^ 2 + b1 = m2 * (algebraMap F K u0) ^ 2 + b2 :=
            h1.symm.trans h2
          have hsum := congrArg₂ (· + ·) hyeq h12
          have h3 : (m1 + m2) * ((algebraMap F K R + μ) + (algebraMap F K u0) ^ 2) =
              (m1 * (algebraMap F K R + μ) + b1 + (m1 * (algebraMap F K u0) ^ 2 + b1)) +
              (m2 * (algebraMap F K R + μ) + b2 + (m2 * (algebraMap F K u0) ^ 2 + b2)) := by
            ring_nf; simp [char2_two_eq_zero]
          rw [h3, hsum, char2_add_self]
        rcases mul_eq_zero.mp hdiff_line with hslope | hx
        · have hcoeff_μ : μ * algebraMap F K (s⁻¹ + t⁻¹) =
              algebraMap F K ((s + p / s) + (t + p' / t)) := by
            simp only [map_add, map_inv₀, map_div₀]
            exact char2_eq_of_add_eq_zero (by
              simp only [map_add, map_mul, map_inv₀, map_div₀, div_eq_mul_inv] at hslope ⊢
              linear_combination hslope)
          have hinv_ne : s⁻¹ + t⁻¹ ≠ 0 := fun h0 =>
            hst_ne (inv_injective (char2_eq_of_add_eq_zero h0))
          exact hμ_notF ⟨((s + p / s) + (t + p' / t)) / (s⁻¹ + t⁻¹), by
            rw [map_div₀, ← hcoeff_μ, mul_div_cancel_right₀ _ ((map_ne_zero _).mpr hinv_ne)]⟩
        · exact hμ_notF ⟨u0 ^ 2 + R, by
            rw [map_add, map_pow]
            exact char2_eq_of_add_eq_zero (by linear_combination hx)⟩
      have hcard6 : ({u1, v1, u2, v2, u3, v3} : Finset F).card = 6 := by
        have h1v1 : u1 ≠ v1 := fun he => hs0 (by rw [← hs1, he, char2_add_self])
        have h2v2 : u2 ≠ v2 := fun he => hs0 (by rw [← hs2, he, char2_add_self])
        have h3v3 : u3 ≠ v3 := fun he => ht0 (by rw [← hs3, he, char2_add_self])
        have h12_u : u1 ≠ u2 := fun he => hne_12 (by dsimp only [v1, v2]; rw [he])
        have h12_uv : u1 ≠ v2 := fun he => hne_12 (by
          have hv1 : v1 = u2 := by
            dsimp only [v1]; rw [he]; dsimp only [v2]; rw [add_assoc, char2_add_self, add_zero]
          rw [he, hv1, mul_comm])
        have h12_vu : v1 ≠ u2 := fun he => hne_12 (by
          have hu1e : u1 = v2 := by
            dsimp only [v2]; rw [← he]; dsimp only [v1]; rw [add_assoc, char2_add_self, add_zero]
          rw [he, hu1e, mul_comm])
        have h12_v : v1 ≠ v2 := fun he => h12_u (add_right_cancel he)
        have hls1 : z = Zs0 + ((u1 * v1) / R) ^ 2 + (u1 * v1) / R := by
          rw [huv1, mul_div_cancel_left₀ _ hR0, hz1, add_assoc]
        have hls2 : z = Zs0 + ((u2 * v2) / R) ^ 2 + (u2 * v2) / R := by
          rw [huv2, mul_div_cancel_left₀ _ hR0, hz1, add_assoc, char2_add_sq, one_pow]
          ring_nf; simp [char2_add_self, char2_two_eq_zero]
        have hlt3 : z = Zt0 + r⁻¹ * (((u3 * v3) / R) ^ 2 + (u3 * v3) / R) := by
          rw [huv3, mul_div_cancel_left₀ _ hR0, hz2]
        have hnot_13 : ∀ a ∈ ({u1, v1} : Finset F), ∀ b ∈ ({u3, v3} : Finset F), a ≠ b := by
          intro a ha b hb he; subst he
          apply hno_share (u1 * v1) (u3 * v3)
            ((hline_s (u1 * v1) (by rw [← add_assoc]; exact hls1)).symm.trans (hline_t (u3 * v3) hlt3))
            a
          · rcases (by simpa using ha : a = u1 ∨ a = v1) with rfl | rfl
            · dsimp only [v1]; ring
            · rw [← hs1]; ring_nf; simp [char2_add_self, char2_two_eq_zero]
          · rcases (by simpa using hb : a = u3 ∨ a = v3) with rfl | rfl
            · dsimp only [v3]; ring
            · rw [← hs3]; ring_nf; simp [char2_add_self, char2_two_eq_zero]
        have hnot_23 : ∀ a ∈ ({u2, v2} : Finset F), ∀ b ∈ ({u3, v3} : Finset F), a ≠ b := by
          intro a ha b hb he; subst he
          apply hno_share (u2 * v2) (u3 * v3)
            ((hline_s (u2 * v2) (by rw [← add_assoc]; exact hls2)).symm.trans (hline_t (u3 * v3) hlt3))
            a
          · rcases (by simpa using ha : a = u2 ∨ a = v2) with rfl | rfl
            · dsimp only [v2]; ring
            · rw [← hs2]; ring_nf; simp [char2_add_self, char2_two_eq_zero]
          · rcases (by simpa using hb : a = u3 ∨ a = v3) with rfl | rfl
            · dsimp only [v3]; ring
            · rw [← hs3]; ring_nf; simp [char2_add_self, char2_two_eq_zero]
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [h3v3]
        · simp [hnot_23 v2 (by simp) u3 (by simp), hnot_23 v2 (by simp) v3 (by simp)]
        · simp [h2v2, hnot_23 u2 (by simp) u3 (by simp), hnot_23 u2 (by simp) v3 (by simp)]
        · simp [h12_vu, h12_v, hnot_13 v1 (by simp) u3 (by simp), hnot_13 v1 (by simp) v3 (by simp)]
        · simp [h1v1, h12_u, h12_uv, hnot_13 u1 (by simp) u3 (by simp), hnot_13 u1 (by simp) v3 (by simp)]
      have hls1' : z = Zs0 + ((u1 * v1) / R) ^ 2 + (u1 * v1) / R := by
        rw [huv1, mul_div_cancel_left₀ _ hR0, hz1, add_assoc]
      have hls2' : z = Zs0 + ((u2 * v2) / R) ^ 2 + (u2 * v2) / R := by
        rw [huv2, mul_div_cancel_left₀ _ hR0, hz1, add_assoc, char2_add_sq, one_pow]
        ring_nf; simp [char2_add_self, char2_two_eq_zero]
      have hlt3' : z = Zt0 + r⁻¹ * (((u3 * v3) / R) ^ 2 + (u3 * v3) / R) := by
        rw [huv3, mul_div_cancel_left₀ _ hR0, hz2]
      exact ⟨u1, v1, u2, v2, u3, v3, hcard6, hs1, hs2, hs3, hls1', hls2', hlt3', P, hP_ne,
        hP_on_secant u1 v1 s (fun he => hs0 (by rw [← hs1, he, char2_add_self])) hs1
          (hline_s (u1 * v1) (by rw [← add_assoc]; exact hls1')),
        hP_on_secant u2 v2 s (fun he => hs0 (by rw [← hs2, he, char2_add_self])) hs2
          (hline_s (u2 * v2) (by rw [← add_assoc]; exact hls2')),
        hP_on_secant u3 v3 t (fun he => ht0 (by rw [← hs3, he, char2_add_self])) hs3
          (hline_t (u3 * v3) hlt3')⟩
  -- Helper: any concurrent 6-tuple in `F` cannot be fully contained in `S'`.
  have hmiss_six : ∀ (u1 v1 u2 v2 u3 v3 : F),
      ({u1, v1, u2, v2, u3, v3} : Finset F).card = 6 →
      (∃ P : Fin 3 → K, P ≠ 0 ∧
        P ∈ Submodule.span K {char2Pt μ u1, char2Pt μ v1} ∧
        P ∈ Submodule.span K {char2Pt μ u2, char2Pt μ v2} ∧
        P ∈ Submodule.span K {char2Pt μ u3, char2Pt μ v3}) →
      ¬ ({u1, v1, u2, v2, u3, v3} : Finset F) ⊆ S' := by
    intro u1 v1 u2 v2 u3 v3 hc6 ⟨P, hP_ne, hp1, hp2, hp3⟩ hsub
    have hidx : ∀ u ∈ ({u1, v1, u2, v2, u3, v3} : Finset F), u ∈ S' := fun u hu => hsub hu
    let e := S'.equivFin
    let i1 := e ⟨u1, hidx u1 (by simp)⟩; let j1 := e ⟨v1, hidx v1 (by simp)⟩
    let i2 := e ⟨u2, hidx u2 (by simp)⟩; let j2 := e ⟨v2, hidx v2 (by simp)⟩
    let i3 := e ⟨u3, hidx u3 (by simp)⟩; let j3 := e ⟨v3, hidx v3 (by simp)⟩
    have hne : ∀ {a b : F} (ha : a ∈ S') (hb : b ∈ S'), a ≠ b → e ⟨a, ha⟩ ≠ e ⟨b, hb⟩ :=
      fun _ _ hab he => hab (congrArg Subtype.val (e.injective he))
    -- Extract pairwise distinctness from `hc6 = 6`.
    have hnodup : [u1, v1, u2, v2, u3, v3].Nodup := by
      have hlen : [u1, v1, u2, v2, u3, v3].dedup.length = [u1, v1, u2, v2, u3, v3].length := by
        rw [← List.card_toFinset]
        simpa [List.toFinset_cons] using hc6
      exact List.dedup_eq_self.mp ((List.dedup_sublist _).eq_of_length hlen)
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup
    obtain ⟨⟨h12, h13, h14, h15, h16⟩, ⟨h23, h24, h25, h26⟩, ⟨h34, h35, h36⟩, ⟨h45, h46⟩, h56, _⟩ := hnodup
    have hsec := (mds3_k3_iff_arc_no_concurrent_secants _
      (by have h6 : 6 ≤ S'.card := hc6 ▸ Finset.card_le_card hsub; omega)).mp hmds_S' |>.2
    have hbot := hsec {i1, j1} {i2, j2} {i3, j3}
      (Finset.card_pair (hne _ _ h12)) (Finset.card_pair (hne _ _ h34)) (Finset.card_pair (hne _ _ h56))
      (Finset.disjoint_left.mpr fun x hx1 hx2 => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
        rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
        · exact hne _ _ h13 h
        · exact hne _ _ h14 h
        · exact hne _ _ h23 h
        · exact hne _ _ h24 h)
      (Finset.disjoint_left.mpr fun x hx1 hx2 => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
        rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
        · exact hne _ _ h15 h
        · exact hne _ _ h16 h
        · exact hne _ _ h25 h
        · exact hne _ _ h26 h)
      (Finset.disjoint_left.mpr fun x hx1 hx2 => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
        rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
        · exact hne _ _ h35 h
        · exact hne _ _ h36 h
        · exact hne _ _ h45 h
        · exact hne _ _ h46 h)
    have hmem_col : ∀ {a b : F} (ha : a ∈ S') (hb : b ∈ S'),
        P ∈ Submodule.span K {char2Pt μ a, char2Pt μ b} →
        P ∈ colSpan (fun i : Fin S'.card => char2Pt μ (e.symm i).1) {e ⟨a, ha⟩, e ⟨b, hb⟩} := by
      intro a b ha hb hP
      rw [Submodule.mem_span_pair] at hP
      obtain ⟨α, β, rfl⟩ := hP
      have ha_mem := mem_colSpan_of_mem (fun i : Fin S'.card => char2Pt μ (e.symm i).1)
        (show e ⟨a, ha⟩ ∈ ({e ⟨a, ha⟩, e ⟨b, hb⟩} : Finset _) by simp)
      have hb_mem := mem_colSpan_of_mem (fun i : Fin S'.card => char2Pt μ (e.symm i).1)
        (show e ⟨b, hb⟩ ∈ ({e ⟨a, ha⟩, e ⟨b, hb⟩} : Finset _) by simp)
      simp only [Equiv.symm_apply_apply] at ha_mem hb_mem
      exact Submodule.add_mem _ (Submodule.smul_mem _ α ha_mem) (Submodule.smul_mem _ β hb_mem)
    have hPin : P ∈ colSpan _ {i1, j1} ⊓ colSpan _ {i2, j2} ⊓ colSpan _ {i3, j3} :=
      ⟨⟨hmem_col _ _ hp1, hmem_col _ _ hp2⟩, hmem_col _ _ hp3⟩
    rw [hbot] at hPin
    exact hP_ne hPin
  -- Step 3: Split `h = 3` (`q = 8`, 1 triple suffices!) vs `h ≥ 4` (`q ≥ 16`, `q/8` disjoint 6-tuples!).
  by_cases hh3 : h = 3
  · subst hh3
    have hq8 : Fintype.card F = 8 := by norm_num [hq]
    obtain ⟨r, hr0, hr1, htr_r, htr_rinv⟩ :
        ∃ r : F, r ≠ 0 ∧ r ≠ 1 ∧ absTr 3 r = 1 ∧ absTr 3 r⁻¹ = 0 := by
      have hcount : (Finset.univ.filter (fun x : F => absTr 3 x = 1)).card = 4 := by
        obtain ⟨u, hu⟩ := absTr_surjective (by norm_num : 1 ≤ 3) hq
        have hsum : (Finset.univ.filter (fun x : F => absTr 3 x = 0)).card +
            (Finset.univ.filter (fun x : F => absTr 3 x = 1)).card = 8 := by
          rw [← hq8, ← Finset.card_univ]
          have hcomp : Finset.univ.filter (fun x : F => absTr 3 x = 1) =
              Finset.univ.filter (fun x : F => ¬ absTr 3 x = 0) := by
            ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rcases absTr_eq_zero_or_one hq x with h0 | h1
            · simp [h0]
            · simp [h1]
          rw [hcomp, Finset.card_filter_add_card_filter_not]
        have hbij : (Finset.univ.filter (fun x : F => absTr 3 x = 1)).card =
            (Finset.univ.filter (fun x : F => absTr 3 x = 0)).card := by
          refine Finset.card_bij (fun x _ => x + u) ?_ ?_ ?_
          · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            rw [absTr_add, hx, hu, char2_add_self]
          · intro a _ b _ he; exact add_right_cancel he
          · intro x hx; refine ⟨x + u, ?_, by rw [add_assoc, char2_add_self, add_zero]⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            rw [absTr_add, hx, hu, zero_add]
        omega
      set S1 := Finset.univ.filter (fun x : F => x ≠ 0 ∧ x ≠ 1 ∧ absTr 3 x = 1)
      have hS1_card : S1.card = 3 := by
        have heq : Finset.univ.filter (fun x : F => absTr 3 x = 1) = insert 1 S1 := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, S1]
          constructor
          · intro hx; by_cases h1 : x = 1
            · exact Or.inl h1
            · exact Or.inr ⟨fun h0 => by rw [h0, absTr_zero] at hx; exact zero_ne_one hx, h1, hx⟩
          · rintro (rfl | ⟨_, _, hx⟩)
            · simp [absTr_one]
            · exact hx
        rw [heq, Finset.card_insert_of_notMem (by simp [S1])] at hcount; omega
      by_contra hall; push Not at hall
      obtain ⟨r, hr⟩ := Finset.card_pos.mp (by omega : 0 < S1.card)
      obtain ⟨hr0, hr1, htr_r⟩ := (Finset.mem_filter.mp hr).2
      have hr7 : r ^ 7 = 1 := by
        have := FiniteField.pow_card_sub_one_eq_one r hr0; rwa [hq8] at this
      have hS1_eq : S1 = {r, r ^ 2, r ^ 4} := by
        have hsub : ({r, r ^ 2, r ^ 4} : Finset F) ⊆ S1 := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact hr
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, pow_ne_zero 2 hr0,
              fun h => hr1 (char2_pow_two_inj (by simpa using h)), by rwa [absTr_sq hq]⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, pow_ne_zero 4 hr0,
              fun h => hr1 (char2_pow_two_inj (char2_pow_two_inj (by
                dsimp only; rw [← pow_mul]; simpa using h))),
              by rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, absTr_sq hq, absTr_sq hq, htr_r]⟩
        have h12 : r ≠ r ^ 2 := fun h => hr1 (mul_left_cancel₀ hr0 (by simpa [sq] using h.symm))
        have h24 : r ^ 2 ≠ r ^ 4 := fun h => h12 (char2_pow_two_inj (by simpa [← pow_mul] using h))
        have h14 : r ≠ r ^ 4 := fun h => by
          have h3 : r ^ 3 = 1 := mul_left_cancel₀ hr0 (by linear_combination -h)
          exact hr1 (by have := hr7; rw [show r ^ 7 = (r ^ 3) ^ 2 * r by ring, h3, one_pow, one_mul] at this; exact this)
        have hcard3 : ({r, r ^ 2, r ^ 4} : Finset F).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [h12, h14]),
              Finset.card_insert_of_notMem (by simp [h24]), Finset.card_singleton]
        exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      have hi1 : r⁻¹ ∈ S1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, inv_ne_zero hr0,
        fun h => hr1 (inv_eq_one.mp h), (absTr_eq_zero_or_one hq _).resolve_left (hall r hr0 hr1 htr_r)⟩
      rw [hS1_eq] at hi1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi1
      rcases hi1 with h1 | h2 | h4
      · exact hr1 (char2_pow_two_inj (by
          dsimp only; calc r ^ 2 = r * r := sq r
            _ = r * r⁻¹ := by rw [h1]
            _ = 1 := mul_inv_cancel₀ hr0
            _ = 1 ^ 2 := by ring))
      · have h3 : r ^ 3 = 1 := by calc r ^ 3 = r * r ^ 2 := by ring
          _ = r * r⁻¹ := by rw [← h2]
          _ = 1 := mul_inv_cancel₀ hr0
        exact hr1 (by have := hr7; rw [show r ^ 7 = (r ^ 3) ^ 2 * r by ring, h3, one_pow, one_mul] at this; exact this)
      · have h5 : r ^ 5 = 1 := by calc r ^ 5 = r * r ^ 4 := by ring
          _ = r * r⁻¹ := by rw [← h4]
          _ = 1 := mul_inv_cancel₀ hr0
        have h2 : r ^ 2 = 1 := by have := hr7; rw [show r ^ 7 = r ^ 5 * r ^ 2 by ring, h5, one_mul] at this; exact this
        exact hr1 (char2_pow_two_inj (by simpa using h2))
    obtain ⟨hW_card, hW_trip⟩ := htriple_of_W r r hr0 hr1 hr0
      (by intro h0; have : r + r ^ 2 = 0 := by
            have := congrArg (· * r ^ 2) h0; simp only [add_mul, one_mul, zero_mul,
              div_mul_cancel₀ _ (pow_ne_zero 2 hr0)] at this; exact this
          exact hr1 (mul_left_cancel₀ hr0 (by simpa [sq] using (char2_eq_of_add_eq_zero this).symm)))
      (by rw [absTr_add, htr_r, absTr_sq hq, htr_r, char2_add_self])
      (by simp [hr0, htr_rinv, absTr_add, absTr_one])
      (by intro he
          have h42 : r ^ 4 = r ^ 2 := by
            have : r ^ 4 + r = r ^ 2 + r := by simpa [add_comm] using he
            exact add_right_cancel this
          have : r ^ 2 = r := char2_pow_two_inj (by dsimp only; rw [← pow_mul]; exact h42)
          exact hr1 (mul_left_cancel₀ hr0 (by simpa [sq] using this)))
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (by rw [hW_card]; norm_num)
    obtain ⟨u1, v1, u2, v2, u3, v3, hc6, _, _, _, _, _, _, P, hP⟩ := hW_trip z hz
    have hlt : S'.card < 8 := by
      by_contra hge
      have hfull : S' = Finset.univ := Finset.eq_univ_of_card S' (by
        have := Finset.card_le_univ S'; omega)
      exact hmiss_six u1 v1 u2 v2 u3 v3 hc6 ⟨P, hP⟩ (by rw [hfull]; exact Finset.subset_univ _)
    omega
  · -- `h ≥ 4` (`q = 2^h ≥ 16`): `q/8` pairwise vertex-disjoint 6-tuples via `exists_good_z_char2`!
    have hh4 : 4 ≤ h := by omega
    obtain ⟨z0, hz0, hz1, htrz, htrzi⟩ := exists_good_z_char2 hh4 hq
    set y := z0 + 1
    have hy0 : y ≠ 0 := fun h0 => hz1 (char2_eq_of_add_eq_zero h0)
    have hy1 : y ≠ 1 := fun h1 => hz0 (by have := congrArg (· + 1) h1; simpa [y, add_assoc, char2_add_self] using this)
    set u := y⁻¹ + 1
    have hu0 : u ≠ 0 := fun h0 => hy1 (inv_eq_one.mp (char2_eq_of_add_eq_zero h0))
    have hu1 : u ≠ 1 := fun h1 => inv_ne_zero hy0 (by have := congrArg (· + 1) h1; simpa [u, add_assoc, char2_add_self] using this)
    have hu1_ne : u + 1 ≠ 0 := fun h0 => hu1 (char2_eq_of_add_eq_zero h0)
    have htru_inv : absTr h u⁻¹ = 0 := by
      have hy0' : z0 + 1 ≠ 0 := hy0
      have hu_eq : u = z0 / (z0 + 1) := by
        dsimp only [u, y]; field_simp [hy0']; rw [add_comm 1 (z0 + 1), add_assoc, char2_add_self, add_zero]
      have h1 : u⁻¹ = 1 + z0⁻¹ := by
        rw [hu_eq, inv_div, add_div, div_self hz0, one_div]
      rw [h1, absTr_add, htrzi, char2_add_self]
    have htr_frac : absTr h (u / (u + 1)) = 1 := by
      have hy0' : z0 + 1 ≠ 0 := hy0
      have hu_eq : u = z0 / (z0 + 1) := by
        dsimp only [u, y]; field_simp [hy0']; rw [add_comm 1 (z0 + 1), add_assoc, char2_add_self, add_zero]
      have hu1_eq : u + 1 = (z0 + 1)⁻¹ := by
        dsimp only [u, y]; rw [add_assoc, char2_add_self, add_zero]
      have h1 : u / (u + 1) = z0 := by
        rw [hu1_eq, hu_eq]; field_simp [hy0']
      rw [h1, htrz]
    obtain ⟨w, hw⟩ := (absTr_eq_zero_iff_wp (by omega) hq (u⁻¹ ^ 2)).mp
      (by rw [absTr_sq hq, htru_inv])
    set r0 := u * w
    have hr0_quad : r0 ^ 2 + r0 * u + 1 = 0 := by
      have : (u * w) ^ 2 + u * w * u + 1 = u ^ 2 * (w ^ 2 + w + u⁻¹ ^ 2) := by
        field_simp [hu0]
      dsimp only [r0]; rw [this, hw, char2_add_self, mul_zero]
    have hr0_ne0 : r0 ≠ 0 := fun h0 => by rw [h0] at hr0_quad; simp at hr0_quad
    have hr0_ne1 : r0 ≠ 1 := fun h1 => by
      rw [h1, one_pow, one_mul, add_right_comm, char2_add_self, zero_add] at hr0_quad
      exact hu0 hr0_quad
    have hr0_sum : r0 + r0⁻¹ = u := mul_left_cancel₀ hr0_ne0 (by
      rw [mul_add, mul_inv_cancel₀ hr0_ne0, ← sq]
      exact char2_eq_of_add_eq_zero (by linear_combination hr0_quad))
    have hstep : ∀ r : F, r ≠ 0 → r ≠ 1 → r + r⁻¹ = u →
        ∃ a : F, a ≠ 0 ∧ a ^ 4 = r ^ 3 / (r ^ 2 + r + 1) ∧
          r ^ 2 + r + 1 ≠ 0 ∧ r / a ^ 2 + 1 ≠ 0 ∧
          (r / a ^ 2 + 1) ^ 2 = r + r⁻¹ ∧
          (r ^ (2 ^ (h - 1)) + r ≠ r + a ^ 2) ∧
          (r + a ^ 2) ^ 2 = r ^ 2 * (u / (u + 1)) ∧
          (r⁻¹ + a ^ 2 / r ^ 2) ^ 2 = r⁻¹ ^ 2 * (u / (u + 1)) := by
      intro r hr0 hr1 hrsum
      have hpoly_ne : r ^ 2 + r + 1 ≠ 0 := fun h0 => hu1 (hrsum.symm.trans (mul_left_cancel₀ hr0 (by
        rw [mul_add, mul_inv_cancel₀ hr0, mul_one, ← sq]
        exact char2_eq_of_add_eq_zero (by linear_combination h0))))
      have ha4_eq : r ^ 3 / (r ^ 2 + r + 1) = r ^ 2 / (u + 1) := by
        have hden : r ^ 2 + r + 1 = r * (u + 1) := by rw [← hrsum]; field_simp [hr0]; ring
        rw [hden]; field_simp [hr0, hu1_ne]
      obtain ⟨a2, ha2⟩ := char2_pow_two_surj (F := F) (r ^ 3 / (r ^ 2 + r + 1))
      obtain ⟨a, ha⟩ := char2_pow_two_surj (F := F) a2
      have ha4 : a ^ 4 = r ^ 3 / (r ^ 2 + r + 1) := by
        dsimp only at ha ha2; rw [show a ^ 4 = (a ^ 2) ^ 2 by ring, ha, ha2]
      have ha_ne : a ≠ 0 := fun h0 => by
        rw [h0, zero_pow (by norm_num)] at ha4; exact div_ne_zero (pow_ne_zero 3 hr0) hpoly_ne ha4.symm
      have ha4_u : a ^ 4 = r ^ 2 / (u + 1) := ha4.trans ha4_eq
      have hR_sq : (r / a ^ 2 + 1) ^ 2 = r + r⁻¹ := by
        rw [hrsum, char2_add_sq, one_pow, div_pow, ← pow_mul, show 2 * 2 = 4 by norm_num, ha4_u]
        field_simp [hr0, hu1_ne]; ring_nf; simp [char2_add_self, char2_two_eq_zero]
      have hR_ne : r / a ^ 2 + 1 ≠ 0 := fun h0 => hu0 (by rw [← hrsum, ← hR_sq, h0, zero_pow (by norm_num)])
      have hne_c : r ^ (2 ^ (h - 1)) + r ≠ r + a ^ 2 := fun he => by
        have hsq : (r ^ (2 ^ (h - 1))) ^ 2 = a ^ 4 := by
          have : r ^ (2 ^ (h - 1)) = a ^ 2 := add_right_cancel (b := r) (by simpa [add_comm] using he)
          rw [this]; ring
        rw [← pow_mul, ← pow_succ, show h - 1 + 1 = h by omega, ← hq, FiniteField.pow_card, ha4_u] at hsq
        have h2 : u + 1 = r := mul_left_cancel₀ hr0 (by
          have : r * (u + 1) = r ^ 2 := ((div_eq_iff hu1_ne).mp hsq.symm).symm
          simpa [sq] using this)
        rw [← hrsum] at h2
        exact hr1 (inv_eq_one.mp (char2_eq_of_add_eq_zero (by linear_combination h2)))
      have hc_sq : (r + a ^ 2) ^ 2 = r ^ 2 * (u / (u + 1)) := by
        rw [char2_add_sq, ← pow_mul, show 2 * 2 = 4 by norm_num, ha4_u]
        field_simp [hu1_ne]; ring_nf; simp [char2_add_self, char2_two_eq_zero]
      have hc'_sq : (r⁻¹ + a ^ 2 / r ^ 2) ^ 2 = r⁻¹ ^ 2 * (u / (u + 1)) := by
        rw [char2_add_sq, div_pow, ← pow_mul, show 2 * 2 = 4 by norm_num,
            show (r ^ 2) ^ 2 = r ^ 4 by ring, ha4_u]
        field_simp [hr0, hu1_ne]; ring_nf; simp [char2_add_self, char2_two_eq_zero]
      exact ⟨a, ha_ne, ha4, hpoly_ne, hR_ne, hR_sq, hne_c, hc_sq, hc'_sq⟩
    obtain ⟨a0, ha0_ne, ha0_4, hp0_ne, hR0_ne, hR0_sq, hne0, hc0_sq, hc0'_sq⟩ :=
      hstep r0 hr0_ne0 hr0_ne1 hr0_sum
    have htr_sum : absTr h (r0 + a0 ^ 2) + absTr h (r0⁻¹ + a0 ^ 2 / r0 ^ 2) = 1 := by
      rw [← absTr_sq hq (r0 + a0 ^ 2), ← absTr_sq hq (r0⁻¹ + a0 ^ 2 / r0 ^ 2),
          ← absTr_add, hc0_sq, hc0'_sq]
      have halg : r0 ^ 2 * (u / (u + 1)) + r0⁻¹ ^ 2 * (u / (u + 1)) = (u ^ 2 + u) + u / (u + 1) := by
        have hrsq : r0 ^ 2 + r0⁻¹ ^ 2 = u ^ 2 := by rw [← hr0_sum, char2_add_sq]
        calc _ = u ^ 2 * (u / (u + 1)) := by rw [← add_mul, hrsq]
          _ = (u ^ 2 + u) + u / (u + 1) := by field_simp [hu1_ne]; ring_nf; simp [char2_add_self, char2_two_eq_zero]
      rw [halg, absTr_add, absTr_wp hq u, zero_add, htr_frac]
    obtain ⟨r, a, hr0, hr1, ha0, ha4, hpoly_ne, hR0, hR_sq, htr_c, htr_c', hne_c⟩ :
        ∃ r a : F, r ≠ 0 ∧ r ≠ 1 ∧ a ≠ 0 ∧ a ^ 4 = r ^ 3 / (r ^ 2 + r + 1) ∧
          r ^ 2 + r + 1 ≠ 0 ∧ r / a ^ 2 + 1 ≠ 0 ∧ (r / a ^ 2 + 1) ^ 2 = r + r⁻¹ ∧
          absTr h (r + a ^ 2) = 0 ∧ absTr h (r⁻¹ + a ^ 2 / r ^ 2) = 1 ∧
          (r ^ (2 ^ (h - 1)) + r ≠ r + a ^ 2) := by
      rcases absTr_eq_zero_or_one hq (r0 + a0 ^ 2) with htr0 | htr1
      · exact ⟨r0, a0, hr0_ne0, hr0_ne1, ha0_ne, ha0_4, hp0_ne, hR0_ne, hR0_sq, htr0,
          by rwa [htr0, zero_add] at htr_sum, hne0⟩
      · have htr0' : absTr h (r0⁻¹ + a0 ^ 2 / r0 ^ 2) = 0 := by
          rw [htr1] at htr_sum; exact add_left_cancel (htr_sum.trans (add_zero 1).symm)
        obtain ⟨a1, ha1_ne, ha1_4, hp1_ne, hR1_ne, hR1_sq, hne1, hc1_sq, hc1'_sq⟩ :=
          hstep r0⁻¹ (inv_ne_zero hr0_ne0) (fun h => hr0_ne1 (inv_eq_one.mp h)) (by rw [inv_inv, add_comm, hr0_sum])
        exact ⟨r0⁻¹, a1, inv_ne_zero hr0_ne0, fun h => hr0_ne1 (inv_eq_one.mp h), ha1_ne, ha1_4, hp1_ne,
          hR1_ne, hR1_sq, by rw [← absTr_sq hq, hc1_sq, ← hc0'_sq, absTr_sq hq, htr0'],
          by rw [← absTr_sq hq, hc1'_sq, inv_inv, ← hc0_sq, absTr_sq hq, htr1], hne1⟩
    set s := a⁻¹
    set t := r * a⁻¹
    set R := r / a ^ 2 + 1
    set Zs0 := (s ^ 2 * R + δ) / R ^ 2
    set Zt0 := (s * t * R + δ * r⁻¹) / R ^ 2
    have hs0 : s ≠ 0 := inv_ne_zero ha0
    have ht0 : t ≠ 0 := mul_ne_zero hr0 hs0
    have hR_eq : R = s * t + 1 := by dsimp only [R, s, t]; field_simp [ha0]
    obtain ⟨hW_card, hW_trip⟩ := htriple_of_W r a hr0 hr1 ha0 hR0 htr_c htr_c' hne_c
    set W := Finset.univ.filter (fun z : F =>
      ∃ x x' : F, absTr h ((R / s ^ 2) * x) = 0 ∧ absTr h ((R / t ^ 2) * x') = 0 ∧
        z = Zs0 + (x ^ 2 + x) ∧ z = Zt0 + r⁻¹ * (x' ^ 2 + x'))
    -- Prove `μ_s = μ_1` and `C_s + C_1 = 1`!
    set w_s := (r ^ (2 ^ (h - 1)) + r) / R
    set μ_s := w_s ^ (2 ^ (h - 1)) + s * w_s
    set w_1 := ((r⁻¹) ^ (2 ^ (h - 1)) + r⁻¹) / R
    set μ_1 := w_1 ^ (2 ^ (h - 1)) + t * w_1
    set C_s := absTr h ((r + 1) / R ^ 2 * (s * t * R + δ))
    set C_1 := absTr h ((1 + r⁻¹) / R ^ 2 * (s * t * R + δ))
    have hμ_eq : μ_s = μ_1 := by
      apply char2_pow_two_inj (F := F)
      have hsq_half : ∀ x : F, (x ^ (2 ^ (h - 1))) ^ 2 = x := fun x => by
        rw [← pow_mul, ← pow_succ, show h - 1 + 1 = h by omega, ← hq, FiniteField.pow_card]
      have ha2R : a ^ 2 * R = r + a ^ 2 := by dsimp only [R]; field_simp [ha0]
      have hc_ne : r + a ^ 2 ≠ 0 := fun h0 => hR0 (by
        have hReq : R = (r + a ^ 2) / a ^ 2 := by dsimp only [R]; field_simp [ha0]
        rw [hReq, h0, zero_div])
      have hμs_sq : μ_s ^ 2 = (r ^ (2 ^ (h - 1)) + r) / R * ((r ^ (2 ^ (h - 1)) + a ^ 2) / (r + a ^ 2)) := by
        dsimp only [μ_s, w_s, s]
        rw [char2_add_sq, hsq_half, mul_pow, show (a⁻¹) ^ 2 = (a ^ 2)⁻¹ by ring]
        rw [show ((r ^ (2 ^ (h - 1)) + r) / R) + (a ^ 2)⁻¹ * ((r ^ (2 ^ (h - 1)) + r) / R) ^ 2 =
            ((r ^ (2 ^ (h - 1)) + r) / R) * (1 + (r ^ (2 ^ (h - 1)) + r) / (a ^ 2 * R)) by
            field_simp [ha0, hR0]]
        rw [ha2R]; field_simp [hc_ne]
        ring_nf; simp [char2_two_eq_zero, char2_three_eq_one, char2_sub_eq_add, char2_neg_eq]
      have hμ1_sq : μ_1 ^ 2 = (r ^ (2 ^ (h - 1)) + r) / R *
          ((r⁻¹) ^ (2 ^ (h - 1)) * r⁻¹ * (r ^ 2 * (r⁻¹) ^ (2 ^ (h - 1)) + a ^ 2) / (r + a ^ 2)) := by
        dsimp only [μ_1, w_1, t]
        have hws_rel : (r⁻¹) ^ (2 ^ (h - 1)) + r⁻¹ =
            (r⁻¹) ^ (2 ^ (h - 1)) * r⁻¹ * (r ^ (2 ^ (h - 1)) + r) := by
          rw [inv_pow]
          field_simp [hr0, pow_ne_zero (2 ^ (h - 1)) hr0]
          ring
        rw [char2_add_sq, hsq_half, mul_pow,
            show (r * a⁻¹) ^ 2 = r ^ 2 / a ^ 2 by ring,
            show ((r⁻¹) ^ (2 ^ (h - 1)) + r⁻¹) / R + r ^ 2 / a ^ 2 * (((r⁻¹) ^ (2 ^ (h - 1)) + r⁻¹) / R) ^ 2 =
              (((r⁻¹) ^ (2 ^ (h - 1)) + r⁻¹) / R) * (1 + r ^ 2 * ((r⁻¹) ^ (2 ^ (h - 1)) + r⁻¹) / (a ^ 2 * R)) by
              field_simp [ha0, hR0]]
        rw [ha2R, hws_rel]
        have hrr : r ^ 2 * ((r⁻¹) ^ (2 ^ (h - 1)) * r⁻¹ * (r ^ (2 ^ (h - 1)) + r)) =
            r ^ 2 * (r⁻¹) ^ (2 ^ (h - 1)) + r := by
          rw [inv_pow]
          field_simp [hr0, pow_ne_zero (2 ^ (h - 1)) hr0]
          ring
        rw [hrr]
        field_simp [hR0, hc_ne]
        ring_nf; simp [char2_two_eq_zero, char2_neg_eq]
      dsimp only
      rw [hμs_sq, hμ1_sq]
      congr 1
      rw [div_eq_div_iff hc_ne hc_ne]
      congr 1
      -- Show `r^(q/2) + a² = r^(-q/2-1) * (r^(2-q/2) + a²)`, which squares to `a⁴(r³ + 1) = r³(r + 1)`!
      apply char2_pow_two_inj (F := F)
      have hrh : (r ^ (2 ^ (h - 1))) ^ 2 = r := hsq_half r
      have hrih : ((r⁻¹) ^ (2 ^ (h - 1))) ^ 2 = r⁻¹ := hsq_half r⁻¹
      have hstep1 : a ^ 2 * (r * r ^ (2 ^ (h - 1)) + 1) = r * r ^ (2 ^ (h - 1)) * (r ^ (2 ^ (h - 1)) + 1) →
          r ^ (2 ^ (h - 1)) + a ^ 2 =
          (r⁻¹) ^ (2 ^ (h - 1)) * r⁻¹ * (r ^ 2 * (r⁻¹) ^ (2 ^ (h - 1)) + a ^ 2) := by
        have h1 : (r⁻¹) ^ (2 ^ (h - 1)) * r ^ (2 ^ (h - 1)) = 1 := by
          rw [← mul_pow, inv_mul_cancel₀ hr0, one_pow]
        intro he
        apply mul_left_cancel₀ (mul_ne_zero hr0 (pow_ne_zero (2 ^ (h - 1)) hr0))
        have hrhs : r * r ^ (2 ^ (h - 1)) *
            ((r⁻¹) ^ (2 ^ (h - 1)) * r⁻¹ * (r ^ 2 * (r⁻¹) ^ (2 ^ (h - 1)) + a ^ 2)) =
            r ^ 2 * (r⁻¹) ^ (2 ^ (h - 1)) + a ^ 2 := by
          rw [← mul_assoc, show r * r ^ (2 ^ (h - 1)) * ((r⁻¹) ^ (2 ^ (h - 1)) * r⁻¹) =
              (r * r⁻¹) * ((r⁻¹) ^ (2 ^ (h - 1)) * r ^ (2 ^ (h - 1))) by ring,
              mul_inv_cancel₀ hr0, h1, mul_one, one_mul]
        have h3 : r ^ 2 * (r⁻¹) ^ (2 ^ (h - 1)) = r * r ^ (2 ^ (h - 1)) := by
          apply mul_left_cancel₀ (pow_ne_zero (2 ^ (h - 1)) hr0)
          linear_combination r ^ 2 * h1 - r * hsq_half r
        rw [hrhs, h3]
        apply char2_eq_of_add_eq_zero
        have he0 : a ^ 2 * (r * r ^ (2 ^ (h - 1)) + 1) + r * r ^ (2 ^ (h - 1)) * (r ^ (2 ^ (h - 1)) + 1) = 0 := by
          rw [he, char2_add_self]
        linear_combination he0
      -- Just apply `hstep1` after proving the squared identity from `ha4`!
      suffices a ^ 2 * (r * r ^ (2 ^ (h - 1)) + 1) = r * r ^ (2 ^ (h - 1)) * (r ^ (2 ^ (h - 1)) + 1) by
        exact congrArg (· ^ 2) (hstep1 this)
      apply char2_pow_two_inj (F := F)
      dsimp only
      rw [mul_pow, mul_pow, char2_add_sq, char2_add_sq, mul_pow, hrh, one_pow,
          show (a ^ 2) ^ 2 = a ^ 4 by ring, ha4]
      apply mul_right_cancel₀ hpoly_ne
      rw [mul_right_comm, div_mul_cancel₀ _ hpoly_ne]
      ring_nf; simp [char2_two_eq_zero]
    have hC_sum : C_s + C_1 = 1 := by
      dsimp only [C_s, C_1]
      rw [← absTr_add, ← add_mul, ← add_div,
          show (r + 1) + (1 + r⁻¹) = r + r⁻¹ by rw [add_assoc, ← add_assoc 1 1, char2_add_self, zero_add],
          ← hR_sq, div_self (pow_ne_zero 2 hR0), one_mul, absTr_add, hR_eq,
          show s * t * (s * t + 1) = (s * t) ^ 2 + s * t by ring,
          absTr_wp hq (s * t), zero_add, htrδ]
    -- Each `z ∈ W` yields a 6-tuple `T(z) ⊆ F`; prove `T(z1)` and `T(z2)` are disjoint for `z1 ≠ z2`!
    choose u1 v1 u2 v2 u3 v3 hcard6 hs1 hs2 hs3 hls hls2 hlt hconc using hW_trip
    have hU_s_tr : ∀ (z : F) (hz : z ∈ W) (u0 : F),
        u0 ∈ ({u1 z hz, v1 z hz, u2 z hz, v2 z hz} : Finset F) →
        absTr h (μ_s * u0) = C_s := by
      intro z hz u0 hu0
      have hz_s : ∃ p : F, z = Zs0 + ((p / R) ^ 2 + p / R) ∧ p = u0 ^ 2 + s * u0 := by
        have hsum_eq : u0 ∈ ({u1 z hz, v1 z hz} : Finset F) ∨ u0 ∈ ({u2 z hz, v2 z hz} : Finset F) := by
          simpa [or_assoc] using hu0
        rcases hsum_eq with h1 | h2
        · refine ⟨u1 z hz * v1 z hz, by rw [← add_assoc]; exact hls z hz, ?_⟩
          rcases (by simpa using h1 : u0 = u1 z hz ∨ u0 = v1 z hz) with rfl | rfl
          · rw [show s = u1 z hz + v1 z hz from (hs1 z hz).symm]; ring_nf; simp [char2_two_eq_zero]
          · rw [show s = u1 z hz + v1 z hz from (hs1 z hz).symm]; ring_nf; simp [char2_two_eq_zero]
        · refine ⟨u2 z hz * v2 z hz, by rw [← add_assoc]; exact hls2 z hz, ?_⟩
          rcases (by simpa using h2 : u0 = u2 z hz ∨ u0 = v2 z hz) with rfl | rfl
          · rw [show s = u2 z hz + v2 z hz from (hs2 z hz).symm]; ring_nf; simp [char2_two_eq_zero]
          · rw [show s = u2 z hz + v2 z hz from (hs2 z hz).symm]; ring_nf; simp [char2_two_eq_zero]
      obtain ⟨p, hzp, hp_eq⟩ := hz_s
      have htr_rz : absTr h (r * z) = absTr h (r * Zt0) := by
        obtain ⟨_, x', _, _, _, hz2⟩ := (Finset.mem_filter.mp hz).2
        rw [hz2, mul_add, absTr_add, ← mul_assoc, mul_inv_cancel₀ hr0, one_mul, absTr_wp hq x', add_zero]
      rw [hzp, mul_add, absTr_add] at htr_rz
      have h1 : absTr h (r * ((p / R) ^ 2 + p / R)) = absTr h (μ_s * u0) := by
        rw [absTr_mul_wp (by omega) hq r (p / R), hp_eq,
            show (r ^ (2 ^ (h - 1)) + r) * ((u0 ^ 2 + s * u0) / R) =
              w_s * (u0 ^ 2 + s * u0) by dsimp only [w_s]; ring,
            absTr_mul_quad (by omega) hq w_s s u0]
      rw [← h1]
      have hC_eq : C_s = absTr h (r * Zs0) + absTr h (r * Zt0) := by
        rw [← absTr_add]; dsimp only [C_s, Zs0, Zt0]
        congr 1; have ht_eq : t = r * s := rfl
        rw [ht_eq]; field_simp [hr0, hs0, hR0]; ring_nf
      rw [hC_eq]
      exact char2_eq_of_add_eq_zero (by
        have h2F : (2 : F) = 0 := char2_two_eq_zero
        linear_combination htr_rz + h2F * absTr h (r * Zt0))
    have hU_t_tr : ∀ (z : F) (hz : z ∈ W) (u0 : F),
        u0 ∈ ({u3 z hz, v3 z hz} : Finset F) →
        absTr h (μ_s * u0) = C_s + 1 := by
      intro z hz u0 hu0
      rw [hμ_eq, ← hC_sum, ← add_assoc, char2_add_self, zero_add]
      have hp_eq : u3 z hz * v3 z hz = u0 ^ 2 + t * u0 := by
        rcases (by simpa using hu0 : u0 = u3 z hz ∨ u0 = v3 z hz) with rfl | rfl
        · rw [show t = u3 z hz + v3 z hz from (hs3 z hz).symm]; ring_nf; simp [char2_two_eq_zero]
        · rw [show t = u3 z hz + v3 z hz from (hs3 z hz).symm]; ring_nf; simp [char2_two_eq_zero]
      have htr_z : absTr h z = absTr h Zs0 := by
        obtain ⟨x, _, _, _, hz1, _⟩ := (Finset.mem_filter.mp hz).2
        rw [hz1, absTr_add, absTr_wp hq x, add_zero]
      rw [hlt z hz, absTr_add] at htr_z
      have h1 : absTr h (r⁻¹ * (((u3 z hz * v3 z hz) / R) ^ 2 + (u3 z hz * v3 z hz) / R)) =
          absTr h (μ_1 * u0) := by
        rw [absTr_mul_wp (by omega) hq r⁻¹ _, hp_eq,
            show ((r⁻¹) ^ (2 ^ (h - 1)) + r⁻¹) * ((u0 ^ 2 + t * u0) / R) =
              w_1 * (u0 ^ 2 + t * u0) by dsimp only [w_1]; ring,
            absTr_mul_quad (by omega) hq w_1 t u0]
      rw [← h1]
      have hC1_eq : C_1 = absTr h Zt0 + absTr h Zs0 := by
        rw [← absTr_add]; dsimp only [C_1, Zs0, Zt0]
        congr 1; have ht_eq : t = r * s := rfl
        rw [ht_eq]; field_simp [hr0, hs0, hR0]; ring_nf
      rw [hC1_eq]
      exact char2_eq_of_add_eq_zero (by
        have h2F : (2 : F) = 0 := char2_two_eq_zero
        linear_combination htr_z + h2F * absTr h Zs0)
    -- Every `z ∈ W` has at least one vertex NOT in `S'`; since the `W.card = 2^(h-3)` six-tuples
    -- are pairwise disjoint, `|F \ S'| ≥ 2^(h-3)`, hence `|S'| ≤ 7 * 2^(h-3)`!
    have hmiss : ∀ (z : F) (hz : z ∈ W), ∃ u ∈ ({u1 z hz, v1 z hz, u2 z hz, v2 z hz, u3 z hz, v3 z hz} : Finset F), u ∉ S' := by
      intro z hz
      by_contra hall; push Not at hall
      exact hmiss_six _ _ _ _ _ _ (hcard6 z hz) (hconc z hz) (fun u hu => hall u hu)
    -- Clean bound: count `|S'ᶜ|` ≥ `W.card` via injectivity of `z ↦ miss(z)`!
    let miss : W → F := fun z => (hmiss z.1 z.2).choose
    have hmiss_in_T : ∀ z : W, miss z ∈ ({u1 z.1 z.2, v1 z.1 z.2, u2 z.1 z.2, v2 z.1 z.2, u3 z.1 z.2, v3 z.1 z.2} : Finset F) :=
      fun z => (hmiss z.1 z.2).choose_spec.1
    have hmiss_not_S' : ∀ z : W, miss z ∉ S' := fun z => (hmiss z.1 z.2).choose_spec.2
    have hmiss_inj : Function.Injective miss := by
      intro z1 z2 heq
      set u0 := miss z1
      have h1 := hmiss_in_T z1
      have h2 : u0 ∈ ({u1 z2.1 z2.2, v1 z2.1 z2.2, u2 z2.1 z2.2, v2 z2.1 z2.2, u3 z2.1 z2.2, v3 z2.1 z2.2} : Finset F) :=
        heq ▸ hmiss_in_T z2
      have hpart : ∀ (z : W), u0 ∈ ({u1 z.1 z.2, v1 z.1 z.2, u2 z.1 z.2, v2 z.1 z.2, u3 z.1 z.2, v3 z.1 z.2} : Finset F) →
          u0 ∈ ({u1 z.1 z.2, v1 z.1 z.2, u2 z.1 z.2, v2 z.1 z.2} : Finset F) ∨
          u0 ∈ ({u3 z.1 z.2, v3 z.1 z.2} : Finset F) := fun _ hu => by
        simpa [or_assoc] using hu
      apply Subtype.ext
      rcases hpart z1 h1 with hs_1 | ht_1 <;> rcases hpart z2 h2 with hs_2 | ht_2
      · -- Both in `U_s`: `z = Zs0 + ((u0² + s u0)/R)² + (u0² + s u0)/R`!
        have hz_of : ∀ (z : W), u0 ∈ ({u1 z.1 z.2, v1 z.1 z.2, u2 z.1 z.2, v2 z.1 z.2} : Finset F) →
            z.1 = Zs0 + ((u0 ^ 2 + s * u0) / R) ^ 2 + (u0 ^ 2 + s * u0) / R := fun z hu => by
          have : u0 ∈ ({u1 z.1 z.2, v1 z.1 z.2} : Finset F) ∨ u0 ∈ ({u2 z.1 z.2, v2 z.1 z.2} : Finset F) := by
            simpa [or_assoc] using hu
          rcases this with ha | hb
          · have hp : u1 z.1 z.2 * v1 z.1 z.2 = u0 ^ 2 + s * u0 := by
              rcases (by simpa using ha : u0 = u1 z.1 z.2 ∨ u0 = v1 z.1 z.2) with hu0 | hu0
              · rw [hu0, show s = u1 z.1 z.2 + v1 z.1 z.2 from (hs1 z.1 z.2).symm]; ring_nf; simp [char2_two_eq_zero]
              · rw [hu0, show s = u1 z.1 z.2 + v1 z.1 z.2 from (hs1 z.1 z.2).symm]; ring_nf; simp [char2_two_eq_zero]
            rw [← hp]; exact hls z.1 z.2
          · have hp : u2 z.1 z.2 * v2 z.1 z.2 = u0 ^ 2 + s * u0 := by
              rcases (by simpa using hb : u0 = u2 z.1 z.2 ∨ u0 = v2 z.1 z.2) with hu0 | hu0
              · rw [hu0, show s = u2 z.1 z.2 + v2 z.1 z.2 from (hs2 z.1 z.2).symm]; ring_nf; simp [char2_two_eq_zero]
              · rw [hu0, show s = u2 z.1 z.2 + v2 z.1 z.2 from (hs2 z.1 z.2).symm]; ring_nf; simp [char2_two_eq_zero]
            rw [← hp]; exact hls2 z.1 z.2
        exact (hz_of z1 hs_1).trans (hz_of z2 hs_2).symm
      · exfalso
        have htr1 := hU_s_tr z1.1 z1.2 u0 hs_1
        have htr2 := hU_t_tr z2.1 z2.2 u0 ht_2
        rw [htr1] at htr2
        have h10 : (1 : F) = 0 := by linear_combination htr2.symm
        exact one_ne_zero h10
      · exfalso
        have htr1 := hU_t_tr z1.1 z1.2 u0 ht_1
        have htr2 := hU_s_tr z2.1 z2.2 u0 hs_2
        rw [htr2] at htr1
        have h10 : (1 : F) = 0 := by linear_combination htr1.symm
        exact one_ne_zero h10
      · -- Both in `U_t`: `z = Zt0 + r⁻¹ * (((u0² + t u0)/R)² + (u0² + t u0)/R)`!
        have hz_of : ∀ (z : W), u0 ∈ ({u3 z.1 z.2, v3 z.1 z.2} : Finset F) →
            z.1 = Zt0 + r⁻¹ * (((u0 ^ 2 + t * u0) / R) ^ 2 + (u0 ^ 2 + t * u0) / R) := fun z hu => by
          have hp : u3 z.1 z.2 * v3 z.1 z.2 = u0 ^ 2 + t * u0 := by
            rcases (by simpa using hu : u0 = u3 z.1 z.2 ∨ u0 = v3 z.1 z.2) with hu0 | hu0
            · rw [hu0, show t = u3 z.1 z.2 + v3 z.1 z.2 from (hs3 z.1 z.2).symm]; ring_nf; simp [char2_two_eq_zero]
            · rw [hu0, show t = u3 z.1 z.2 + v3 z.1 z.2 from (hs3 z.1 z.2).symm]; ring_nf; simp [char2_two_eq_zero]
          rw [← hp]; exact hlt z.1 z.2
        exact (hz_of z1 ht_1).trans (hz_of z2 ht_2).symm
    have hcomp_ge : W.card ≤ S'ᶜ.card := by
      refine Finset.card_le_card_of_injOn (fun z => if hz : z ∈ W then miss ⟨z, hz⟩ else 0) ?_ ?_
      · intro z hz
        simp only [Finset.mem_coe] at hz
        simp only [Finset.mem_coe, Finset.mem_compl]
        rw [dif_pos hz]
        exact hmiss_not_S' ⟨z, hz⟩
      · intro z1 hz1 z2 hz2 he
        simp only [Finset.mem_coe] at hz1 hz2
        dsimp only at he
        rw [dif_pos hz1, dif_pos hz2] at he
        exact congrArg Subtype.val (hmiss_inj he)
    have hsum : S'.card + S'ᶜ.card = 2 ^ h := by
      rw [Finset.card_add_card_compl, hq]
    have hpow : 2 ^ h = 8 * 2 ^ (h - 3) := by
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add, show 3 + (h - 3) = h by omega]
    rw [hq, ← hS'_card]
    omega

/-- **Theorem 4(2) helper:** for `q = 2^h ≥ 2` and `λ ∉ F`, `char2ExtPt lam` is always a `(q+1)`-arc! -/
theorem char2ExtPt_isMds_of_not_mem {F : Type u} {K : Type v}
    [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    [Field K] [DecidableEq K] [Algebra F K]
    (lam : K) (hlam : lam ∉ Set.range (algebraMap F K)) :
    let e := (Fintype.equivFin (Option F)).symm
    IsMds (fun i => char2ExtPt lam (e i)) := by
  haveI : CharP K 2 := charP_of_injective_ringHom (algebraMap F K).injective 2
  dsimp only
  set e := (Fintype.equivFin (Option F)).symm
  intro S hScard
  obtain ⟨i1, i2, i3, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp hScard
  -- `det` of 3 distinct columns is nonzero!
  have hdet_ne : ∀ (a b c : Option F), a ≠ b → a ≠ c → b ≠ c →
      (Matrix.of ![char2ExtPt lam a, char2ExtPt lam b, char2ExtPt lam c]).det ≠ 0 := by
    intro a b c hab hac hbc
    cases a with
    | none =>
      cases b with
      | none => exact absurd rfl hab
      | some u =>
        cases c with
        | none => exact absurd rfl hac
        | some v =>
          have huv : u ≠ v := fun h => hbc (by rw [h])
          have hdet : (Matrix.of ![char2ExtPt (F := F) lam none, char2ExtPt lam (some u),
              char2ExtPt lam (some v)]).det = (algebraMap F K (u + v)) ^ 2 := by
            simp [Matrix.det_fin_three, char2ExtPt, char2Pt, map_add, char2_add_sq]
            rw [char2_sub_eq_add, add_comm]
          rw [hdet]
          exact pow_ne_zero 2 ((map_ne_zero _).mpr (fun h => huv (char2_eq_of_add_eq_zero h)))
    | some u =>
      cases b with
      | none =>
        cases c with
        | none => exact absurd rfl hbc
        | some v =>
          have huv : u ≠ v := fun h => hac (by rw [h])
          have hdet : (Matrix.of ![char2ExtPt lam (some u), char2ExtPt (F := F) lam none,
              char2ExtPt lam (some v)]).det = (algebraMap F K (u + v)) ^ 2 := by
            simp [Matrix.det_fin_three, char2ExtPt, char2Pt, map_add, char2_add_sq, char2_neg_eq]
            exact add_comm _ _
          rw [hdet]
          exact pow_ne_zero 2 ((map_ne_zero _).mpr (fun h => huv (char2_eq_of_add_eq_zero h)))
      | some v =>
        cases c with
        | none =>
          have huv : u ≠ v := fun h => hab (by rw [h])
          have hdet : (Matrix.of ![char2ExtPt lam (some u), char2ExtPt lam (some v),
              char2ExtPt (F := F) lam none]).det = (algebraMap F K (u + v)) ^ 2 := by
            simp [Matrix.det_fin_three, char2ExtPt, char2Pt, map_add, char2_add_sq]
            rw [char2_sub_eq_add, add_comm]
          rw [hdet]
          exact pow_ne_zero 2 ((map_ne_zero _).mpr (fun h => huv (char2_eq_of_add_eq_zero h)))
        | some w =>
          have huv : u ≠ v := fun h => hab (by rw [h])
          have huw : u ≠ w := fun h => hac (by rw [h])
          have hvw : v ≠ w := fun h => hbc (by rw [h])
          -- Vandermonde-like factorization:
          -- `det = (u + v)(u + w)(v + w) * (uv + uw + vw + λ)`!
          have hdet : (Matrix.of ![char2ExtPt lam (some u), char2ExtPt lam (some v),
              char2ExtPt lam (some w)]).det =
              algebraMap F K ((u + v) * (u + w) * (v + w)) *
              (lam + algebraMap F K (u * v + u * w + v * w)) := by
            simp [Matrix.det_fin_three, char2ExtPt, char2Pt, map_add, map_mul]
            ring_nf
            simp only [char2_two_eq_zero, char2_four_eq_zero, char2_sub_eq_add, char2_neg_eq,
              mul_zero, zero_mul, add_zero, zero_add]
          rw [hdet]
          have h1 : (u + v) * (u + w) * (v + w) ≠ 0 :=
            mul_ne_zero (mul_ne_zero (fun h => huv (char2_eq_of_add_eq_zero h))
              (fun h => huw (char2_eq_of_add_eq_zero h)))
              (fun h => hvw (char2_eq_of_add_eq_zero h))
          refine mul_ne_zero ((map_ne_zero _).mpr h1) (fun h0 => hlam ?_)
          exact ⟨u * v + u * w + v * w,
            (char2_eq_of_add_eq_zero h0).symm⟩
  let M : Matrix (Fin 3) (Fin 3) K :=
    Matrix.of ![char2ExtPt lam (e i1), char2ExtPt lam (e i2), char2ExtPt lam (e i3)]
  have hli_rows : LinearIndependent K M.row :=
    Matrix.linearIndependent_rows_of_det_ne_zero
      (hdet_ne (e i1) (e i2) (e i3)
        (fun h => h12 (e.injective h)) (fun h => h13 (e.injective h)) (fun h => h23 (e.injective h)))
  rw [Fintype.linearIndependent_iff]
  intro w hw
  let eqv : Fin 3 ≃ ↥({i1, i2, i3} : Finset (Fin (Fintype.card (Option F)))) :=
    Equiv.ofBijective
      (fun r => match r with | 0 => ⟨i1, by simp⟩ | 1 => ⟨i2, by simp⟩ | 2 => ⟨i3, by simp⟩)
      ⟨fun a b h => by fin_cases a <;> fin_cases b <;> simp_all [h12, h13, h23, h12.symm, h13.symm, h23.symm],
       fun ⟨x, hx⟩ => by
         simp only [Finset.mem_insert, Finset.mem_singleton] at hx
         rcases hx with rfl | rfl | rfl
         · exact ⟨0, rfl⟩
         · exact ⟨1, rfl⟩
         · exact ⟨2, rfl⟩⟩
  have hsum : ∑ r : Fin 3, w (eqv r) • M.row r = 0 := by
    rw [← hw]
    symm
    rw [← Equiv.sum_comp eqv]
    refine Finset.sum_congr rfl fun r _ => ?_
    fin_cases r <;> rfl
  have hz := Fintype.linearIndependent_iff.mp hli_rows _ hsum
  rintro ⟨x, hx⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact hz 0
  · exact hz 1
  · exact hz 2

/-- **Theorem 4(2a) (`q = 2`):** `P̄_λ(F₂)` is `MDS(3)` for every `λ ∈ K`. -/
theorem thm4_full_family_q2 {F : Type u} {K : Type v}
    [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    [Field K] [DecidableEq K] [Algebra F K] (hq : Fintype.card F = 2) (lam : K) :
    let e := (Fintype.equivFin (Option F)).symm
    IsMds3 (fun i => char2ExtPt lam (e i)) := by
  haveI : CharP K 2 := charP_of_injective_ringHom (algebraMap F K).injective 2
  dsimp only
  set e := (Fintype.equivFin (Option F)).symm
  have hcard : Fintype.card (Option F) = 3 := by simp [hq]
  rw [mds3_k3_iff_arc_no_concurrent_secants _ (by omega)]
  refine ⟨?_, fun A1 A2 A3 h1 h2 h3 d12 d13 _ => by
    have := Finset.card_le_univ (A1 ∪ A2 ∪ A3)
    have hdisj : Disjoint (A1 ∪ A2) A3 := Finset.disjoint_union_left.mpr ⟨d13, by assumption⟩
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_union_of_disjoint d12,
        h1, h2, h3, Fintype.card_fin] at this
    omega⟩
  -- For `q = 2`, `F = {0, 1}` and `P̄_λ(F₂)` is `{(0,0,1), (1,0,0), (1,1,1+λ)}` (det = 1 ≠ 0!).
  intro S hScard
  have hS_univ : S = Finset.univ := Finset.eq_univ_of_card S (by simp [hScard, hcard])
  have hF2 : ∀ x : F, x = 0 ∨ x = 1 := fun x => by
    have hpair : ({0, 1} : Finset F) = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Finset.card_pair zero_ne_one, hq])
    have : x ∈ ({0, 1} : Finset F) := hpair ▸ Finset.mem_univ x
    simpa using this
  let M : Matrix (Fin 3) (Fin 3) K :=
    Matrix.of ![char2ExtPt (F := F) lam none, char2ExtPt lam (some (0 : F)), char2ExtPt lam (some (1 : F))]
  have hM_det : M.det = 1 := by
    simp [M, Matrix.det_fin_three, char2ExtPt, char2Pt]
  have hli := Matrix.linearIndependent_rows_of_det_ne_zero (hM_det.symm ▸ one_ne_zero)
  rw [Fintype.linearIndependent_iff]
  intro w hw
  have hmap_idx : ∀ x : Option F, x = none ∨ x = some 0 ∨ x = some 1 := fun x => by
    cases x with
    | none => exact Or.inl rfl
    | some u => rcases hF2 u with rfl | rfl <;> simp
  have h0_mem : e.symm none ∈ S := by rw [hS_univ]; exact Finset.mem_univ _
  have h1_mem : e.symm (some 0) ∈ S := by rw [hS_univ]; exact Finset.mem_univ _
  have h2_mem : e.symm (some 1) ∈ S := by rw [hS_univ]; exact Finset.mem_univ _
  have hsum : w ⟨e.symm none, h0_mem⟩ • M.row 0 +
      w ⟨e.symm (some 0), h1_mem⟩ • M.row 1 +
      w ⟨e.symm (some 1), h2_mem⟩ • M.row 2 = 0 := by
    have hne01 : e.symm none ≠ e.symm (some 0) := fun h => by simpa using e.symm.injective h
    have hne02 : e.symm none ≠ e.symm (some 1) := fun h => by simpa using e.symm.injective h
    have hne12 : e.symm (some 0) ≠ e.symm (some 1) := fun h => by
      have := e.symm.injective h; simp at this
    let eqv : Fin 3 ≃ ↥S :=
      Equiv.ofBijective
        (fun r => match r with
          | 0 => ⟨e.symm none, h0_mem⟩
          | 1 => ⟨e.symm (some 0), h1_mem⟩
          | 2 => ⟨e.symm (some 1), h2_mem⟩)
        ⟨fun a b h => by fin_cases a <;> fin_cases b <;> simp_all [hne01, hne02, hne12, hne01.symm, hne02.symm, hne12.symm],
         fun ⟨i, hi⟩ => by
           rcases hmap_idx (e i) with h | h | h
           · exact ⟨0, Subtype.ext (e.symm_apply_eq.mpr h.symm)⟩
           · exact ⟨1, Subtype.ext (e.symm_apply_eq.mpr h.symm)⟩
           · exact ⟨2, Subtype.ext (e.symm_apply_eq.mpr h.symm)⟩⟩
    have hsum' : ∑ r : Fin 3, w (eqv r) • M.row r = 0 := by
      rw [← hw]; symm; rw [← Equiv.sum_comp eqv]
      refine Finset.sum_congr rfl fun r _ => ?_
      fin_cases r
      · change w ⟨e.symm none, h0_mem⟩ • char2ExtPt lam (e (e.symm none)) = w ⟨e.symm none, h0_mem⟩ • M.row 0
        rw [Equiv.apply_symm_apply]; rfl
      · change w ⟨e.symm (some 0), h1_mem⟩ • char2ExtPt lam (e (e.symm (some 0))) = w ⟨e.symm (some 0), h1_mem⟩ • M.row 1
        rw [Equiv.apply_symm_apply]; rfl
      · change w ⟨e.symm (some 1), h2_mem⟩ • char2ExtPt lam (e (e.symm (some 1))) = w ⟨e.symm (some 1), h2_mem⟩ • M.row 2
        rw [Equiv.apply_symm_apply]; rfl
    rw [Fin.sum_univ_three] at hsum'
    exact hsum'
  have hz := Fintype.linearIndependent_iff.mp hli
    ![w ⟨e.symm none, h0_mem⟩, w ⟨e.symm (some 0), h1_mem⟩, w ⟨e.symm (some 1), h2_mem⟩]
    (by rw [Fin.sum_univ_three]; simpa [add_assoc] using hsum)
  rintro ⟨i, hi⟩
  rcases hmap_idx (e i) with h | h | h
  · have : i = e.symm none := (e.symm_apply_eq.mpr h.symm).symm
    subst this; exact hz 0
  · have : i = e.symm (some 0) := (e.symm_apply_eq.mpr h.symm).symm
    subst this; exact hz 1
  · have : i = e.symm (some 1) := (e.symm_apply_eq.mpr h.symm).symm
    subst this; exact hz 2

/-- **Theorem 4(2b) (`q = 4`):** `P̄_λ(F₄)` is `MDS(3)` iff `[F(λ) : F] ≥ 2`. -/
theorem thm4_full_family_q4 {F : Type u} {K : Type v}
    [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    [Field K] [DecidableEq K] [Algebra F K] [Algebra.IsIntegral F K]
    (hq : Fintype.card F = 4) (lam : K) :
    let e := (Fintype.equivFin (Option F)).symm
    IsMds3 (fun i => char2ExtPt lam (e i)) ↔
      2 ≤ Module.finrank F (IntermediateField.adjoin F {lam}) := by
  haveI : CharP K 2 := charP_of_injective_ringHom (algebraMap F K).injective 2
  dsimp only
  set e := (Fintype.equivFin (Option F)).symm
  have hcard : Fintype.card (Option F) = 5 := by simp [hq]
  constructor
  · intro hmds3
    by_contra hlt
    have hlamF : lam ∈ Set.range (algebraMap F K) := by
      have hint : IsIntegral F lam := Algebra.IsIntegral.isIntegral lam
      have hdeg1 : Module.finrank F (IntermediateField.adjoin F {lam}) = 1 := by
        have hpos : 0 < Module.finrank F (IntermediateField.adjoin F {lam}) :=
          Module.finrank_pos
        omega
      have hbot : IntermediateField.adjoin F {lam} = ⊥ :=
        IntermediateField.finrank_eq_one_iff.mp hdeg1
      have hmem : lam ∈ (⊥ : IntermediateField F K) :=
        hbot ▸ IntermediateField.subset_adjoin F {lam} (Set.mem_singleton lam)
      exact IntermediateField.mem_bot.mp hmem
    obtain ⟨lam0, rfl⟩ := hlamF
    -- For `lam0 ∈ F₄`, exhibit 3 collinear points in `P_{lam0}(F₄)`!
    have hmds := mds3_implies_mds _ hmds3
    by_cases h0 : lam0 = 0
    · subst h0
      -- All 3 elements of `F₄*` satisfy `u³ = 1`, so `(1, u², 1)` lie on the line `y₂ = y₀`!
      set U := Finset.univ.erase (0 : F)
      have hU_card : U.card = 3 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hq]
      let S : Finset (Fin (Fintype.card (Option F))) := U.image (fun u => e.symm (some u))
      have hScard : S.card = 3 := by
        rw [Finset.card_image_of_injective _ (fun a b h => by simpa using e.symm.injective h), hU_card]
      have hker : ∀ i ∈ S, char2ExtPt (algebraMap F K 0) (e i) 2 =
          char2ExtPt (algebraMap F K 0) (e i) 0 := fun i hi => by
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hi
        simp only [Equiv.apply_symm_apply, char2ExtPt, char2Pt, map_zero, zero_mul, add_zero,
          Matrix.cons_val, Matrix.cons_val_zero]
        have hu3 : u ^ 3 = 1 := by
          have := FiniteField.pow_card_sub_one_eq_one u (Finset.mem_erase.mp hu).1
          rwa [hq] at this
        rw [← map_pow, hu3, map_one]
      have htop := isMds_colSpan_eq_top _ hmds hScard
      let L : (Fin 3 → K) →ₗ[K] K :=
        { toFun := fun v => v 2 - v 0
          map_add' := fun a b => by simp; ring
          map_smul' := fun c a => by simp; ring }
      have hle : colSpan (fun i => char2ExtPt (algebraMap F K 0) (e i)) S ≤ LinearMap.ker L := by
        rw [colSpan, Submodule.span_le]; rintro _ ⟨i, hi, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker]
        simp only [L, LinearMap.coe_mk, AddHom.coe_mk]
        rw [hker i hi, sub_self]
      rw [htop, top_le_iff] at hle
      have : L ![0, 0, 1] = 0 := by
        have hmem : (![0, 0, 1] : Fin 3 → K) ∈ LinearMap.ker L := by rw [hle]; trivial
        exact hmem
      simp [L] at this
    · -- `lam0 ∈ F₄*`: `0` and the two elements `v1, v2 ∈ F₄* \ {lam0⁻¹}` satisfy `v1 * v2 = lam0`,
      -- so `(0, 0)`, `(v1², v1³ + lam0 v1)`, `(v2², v2³ + lam0 v2)` all lie on `y₂ = (v1 + v2) y₁`!
      set P2 := (Finset.univ.erase (0 : F)).erase lam0⁻¹
      have hP2_card : P2.card = 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨inv_ne_zero h0, Finset.mem_univ _⟩),
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hq]
      obtain ⟨v1, v2, hv12, hP2_eq⟩ := Finset.card_eq_two.mp hP2_card
      have hv1_ne0 : v1 ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp (show v1 ∈ P2 by rw [hP2_eq]; simp)).2).1
      have hv2_ne0 : v2 ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp (show v2 ∈ P2 by rw [hP2_eq]; simp)).2).1
      have hprod_eq : v1 * v2 = lam0 := by
        have h3 : ∏ x ∈ (Finset.univ.erase (0 : F)), x = -1 := by
          have hu := congrArg (Units.coeHom F) (FiniteField.prod_univ_units_id_eq_neg_one (K := F))
          rw [map_prod] at hu
          simp only [Units.coeHom_apply, Units.val_neg, Units.val_one] at hu
          rw [← hu]
          refine Finset.prod_bij (fun x hx => Units.mk0 x (Finset.mem_erase.mp hx).1) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro _ _ _ _ h; exact congrArg Units.val h
          · intro u _; exact ⟨(u : F), Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩, Units.ext rfl⟩
          · intro _ _; rfl
        rw [char2_neg_eq] at h3
        have hsplit : (Finset.univ.erase (0 : F)) = insert lam0⁻¹ P2 := by
          ext x; simp [P2, inv_ne_zero h0]
        rw [hsplit, Finset.prod_insert (by simp [P2]), hP2_eq, Finset.prod_pair hv12] at h3
        exact mul_left_cancel₀ (inv_ne_zero h0) (by rw [h3, inv_mul_cancel₀ h0])
      let S : Finset (Fin (Fintype.card (Option F))) := {e.symm (some 0), e.symm (some v1), e.symm (some v2)}
      have hScard : S.card = 3 := by
        have h01 : e.symm (some 0) ≠ e.symm (some v1) := fun h => hv1_ne0 (by simpa using (e.symm.injective h).symm)
        have h02 : e.symm (some 0) ≠ e.symm (some v2) := fun h => hv2_ne0 (by simpa using (e.symm.injective h).symm)
        have h12 : e.symm (some v1) ≠ e.symm (some v2) := fun h => hv12 (by simpa using e.symm.injective h)
        rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
            Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
      have htop := isMds_colSpan_eq_top _ hmds hScard
      let L : (Fin 3 → K) →ₗ[K] K :=
        { toFun := fun v => v 2 + algebraMap F K (v1 + v2) * v 1
          map_add' := fun a b => by simp; ring
          map_smul' := fun c a => by simp; ring }
      have hle : colSpan (fun i => char2ExtPt (algebraMap F K lam0) (e i)) S ≤ LinearMap.ker L := by
        rw [colSpan, Submodule.span_le]; rintro _ ⟨i, hi, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker]
        simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl
        · simp [L, char2ExtPt, char2Pt]
        · simp only [L, Equiv.apply_symm_apply, char2ExtPt, char2Pt, LinearMap.coe_mk, AddHom.coe_mk,
            Matrix.cons_val, Matrix.cons_val_one, Matrix.cons_val_zero, ← hprod_eq]
          rw [← map_pow, ← map_mul, ← map_add, ← map_pow, ← map_mul, ← map_add]
          rw [show v1 ^ 3 + v1 * v2 * v1 + (v1 + v2) * v1 ^ 2 = 0 by ring_nf; simp [char2_two_eq_zero],
              map_zero]
        · simp only [L, Equiv.apply_symm_apply, char2ExtPt, char2Pt, LinearMap.coe_mk, AddHom.coe_mk,
            Matrix.cons_val, Matrix.cons_val_one, Matrix.cons_val_zero, ← hprod_eq]
          rw [← map_pow, ← map_mul, ← map_add, ← map_pow, ← map_mul, ← map_add]
          rw [show v2 ^ 3 + v1 * v2 * v2 + (v1 + v2) * v2 ^ 2 = 0 by ring_nf; simp [char2_two_eq_zero],
              map_zero]
      rw [htop, top_le_iff] at hle
      have : L ![0, 0, 1] = 0 := by
        have hmem : (![0, 0, 1] : Fin 3 → K) ∈ LinearMap.ker L := by rw [hle]; trivial
        exact hmem
      simp [L] at this
  · intro hdeg
    have hlam : lam ∉ Set.range (algebraMap F K) := by
      rintro ⟨a, rfl⟩
      have hbot : IntermediateField.adjoin F {algebraMap F K a} = ⊥ :=
        IntermediateField.adjoin_eq_bot_iff.mpr (by rintro _ rfl; exact ⟨a, rfl⟩)
      rw [hbot, IntermediateField.finrank_bot] at hdeg
      norm_num at hdeg
    rw [mds3_k3_iff_arc_no_concurrent_secants _ (by omega)]
    exact ⟨char2ExtPt_isMds_of_not_mem lam hlam, fun A1 A2 A3 h1 h2 h3 d12 d13 d23 => by
      have := Finset.card_le_univ (A1 ∪ A2 ∪ A3)
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨d13, d23⟩),
          Finset.card_union_of_disjoint d12, h1, h2, h3, Fintype.card_fin] at this
      omega⟩

private theorem det_fin3_poly_natDegree_le_two {F : Type u} [Field F]
    (L00 L01 L10 L11 L20 L21 : Polynomial F)
    (h00 : L00.natDegree ≤ 1) (h01 : L01.natDegree ≤ 1) (h10 : L10.natDegree ≤ 1)
    (h11 : L11.natDegree ≤ 1) (h20 : L20.natDegree ≤ 1) (h21 : L21.natDegree ≤ 1) :
    (!![L00, L01, 1; L10, L11, 1; L20, L21, 1] : Matrix (Fin 3) (Fin 3) (Polynomial F)).det.natDegree ≤ 2 := by
  have hmul : ∀ {p q : Polynomial F}, p.natDegree ≤ 1 → q.natDegree ≤ 1 → (p * q).natDegree ≤ 2 :=
    fun hp hq => Polynomial.natDegree_mul_le.trans (by omega)
  have hdet : (!![L00, L01, 1; L10, L11, 1; L20, L21, 1] : Matrix (Fin 3) (Fin 3) (Polynomial F)).det =
      L00 * L11 + L01 * L20 + L10 * L21 - L00 * L21 - L01 * L10 - L11 * L20 := by
    simp [Matrix.det_fin_three]; ring
  rw [hdet]
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (hmul h11 h20))
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (hmul h01 h10))
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (hmul h00 h21))
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (hmul h10 h21))
  refine (Polynomial.natDegree_add_le _ _).trans (max_le (hmul h00 h11) (hmul h01 h20))

set_option maxHeartbeats 800000 in
/-- **Theorem 4(2c) (`q = 2^h ≥ 8`):** `P̄_λ(F)` is `MDS(3)` iff `[F(λ) : F] ≥ 3`,
proved unconditionally via the elementary quadratic-form argument on three skew chords. -/
theorem thm4_full_family_ge8 {F : Type u} {K : Type v}
    [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    [Field K] [DecidableEq K] [Algebra F K] [Algebra.IsIntegral F K]
    {h : ℕ} (hh : 3 ≤ h) (hq : Fintype.card F = 2 ^ h)
    (lam : K) :
    let e := (Fintype.equivFin (Option F)).symm
    IsMds3 (fun i => char2ExtPt lam (e i)) ↔
      3 ≤ Module.finrank F (IntermediateField.adjoin F {lam}) := by
  haveI : CharP K 2 := charP_of_injective_ringHom (algebraMap F K).injective 2
  haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have hq_ge8 : 8 ≤ Fintype.card F := by
    rw [hq]; calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) hh
  dsimp only
  set e := (Fintype.equivFin (Option F)).symm
  have hcard : Fintype.card (Option F) = Fintype.card F + 1 := by simp
  constructor
  · intro hmds3
    by_contra hlt
    have hpos : 0 < Module.finrank F (IntermediateField.adjoin F {lam}) := Module.finrank_pos
    have hcases : Module.finrank F (IntermediateField.adjoin F {lam}) = 1 ∨
        Module.finrank F (IntermediateField.adjoin F {lam}) = 2 := by omega
    rcases hcases with h1 | h2
    · -- `λ ∈ F`: violates Lemma 1(2) (`q ≥ 1 + C(q - 1, 2)` false for `q ≥ 8`)!
      have hbot := IntermediateField.finrank_eq_one_iff.mp h1
      obtain ⟨a, rfl⟩ := IntermediateField.mem_bot.mp
        (hbot ▸ IntermediateField.subset_adjoin F {lam} (Set.mem_singleton lam))
      let gF : Fin (Fintype.card (Option F)) → Fin 3 → F := fun i =>
        char2ExtPt (F := F) (K := F) a (e i)
      have hgF_mds3 : IsMds3 gF := by
        -- `algebraMap F K` maps `gF` to `char2ExtPt (algebraMap F K a) ∘ e`, preserving `IsMds3`!
        intro A hA
        have hli_gF : ∀ i, LinearIndependent F (fun s : A i => gF s.1) := by
          intro i
          have hliK := isMds_linearIndependent_of_le _ (mds3_implies_mds _ hmds3) (by omega) (hA i)
          rw [Fintype.linearIndependent_iff]
          intro c hc
          have hsumK : ∑ s : A i, algebraMap F K (c s) • char2ExtPt (algebraMap F K a) (e s.1) = 0 := by
            ext r
            have hr := congrFun hc r
            have := congrArg (algebraMap F K) hr
            simp only [map_sum, map_mul, map_zero, Finset.sum_apply, Pi.smul_apply,
              smul_eq_mul, Pi.zero_apply] at this ⊢
            convert this using 1
            refine Finset.sum_congr rfl fun s _ => ?_
            congr 1; cases h : e s.1 <;> fin_cases r <;> simp [gF, char2ExtPt, char2Pt, h]
          intro s
          exact (algebraMap F K).injective (by simpa using Fintype.linearIndependent_iff.mp hliK _ hsumK s)
        have hmap := finrank_iInf_colSpan_map_ringHom (algebraMap F K) gF A hli_gF
        have hgen := finrank_generic_map_ringHom (algebraMap F K) A hA
        have heq_col : (fun j r => algebraMap F K (gF j r)) =
            (fun j => char2ExtPt (algebraMap F K a) (e j)) := by
          ext j r; cases h : e j <;> fin_cases r <;> simp [gF, char2ExtPt, char2Pt, h]
        rw [heq_col] at hmap
        rw [← hmap, ← hgen]
        exact hmds3 A hA
      have hq_lb := mds3_field_size_ge_binom_add_one gF hgF_mds3 (le_refl 3) (by omega)
      rw [hcard, show Fintype.card F + 1 - 2 = Fintype.card F - 1 by omega] at hq_lb
      have hch : (Fintype.card F - 1).choose 2 = (Fintype.card F - 1) * (Fintype.card F - 2) / 2 :=
        Nat.choose_two_right _
      rw [hch] at hq_lb
      have hdvd : 2 ∣ (Fintype.card F - 1) * (Fintype.card F - 2) := by
        rw [hq]
        have : 2 ∣ 2 ^ h - 2 := by
          have : 2 ∣ 2 ^ h := dvd_pow_self 2 (by omega)
          exact Nat.dvd_sub this dvd_rfl
        exact dvd_mul_of_dvd_right this _
      have := Nat.mul_le_mul_left 2 hq_lb
      rw [mul_add, mul_one, Nat.mul_div_cancel' hdvd] at this
      zify [show 1 ≤ Fintype.card F by omega, show 2 ≤ Fintype.card F by omega] at this hq_ge8
      nlinarith
    · -- `[F(λ) : F] = 2`: puncture `(0, 0, 1)` and apply Theorem 4(1) (`|F| ≤ 7|F|/8`, contradiction!).
      let φ : Fin (Finset.univ : Finset F).card → Fin (Fintype.card (Option F)) :=
        fun i => e.symm (some ((Finset.univ : Finset F).equivFin.symm i).1)
      have hφ_inj : Function.Injective φ := fun a b hab => by
        have := e.symm.injective hab
        simp only [Option.some.injEq] at this
        exact (Finset.univ : Finset F).equivFin.symm.injective (Subtype.ext this)
      have hcomp := isMdsL_comp_injective _ φ hφ_inj hmds3
      have hcomp' : IsMds3 (fun i : Fin (Finset.univ : Finset F).card =>
          char2Pt lam ((Finset.univ : Finset F).equivFin.symm i).1) := by
        have hfun : (fun i : Fin (Finset.univ : Finset F).card =>
            char2Pt lam ((Finset.univ : Finset F).equivFin.symm i).1) =
            (fun i => char2ExtPt lam (e (φ i))) := by
          ext i r; simp [φ, char2ExtPt]
        rw [hfun]; exact hcomp
      have hbd := thm4_quadratic_ext_density_bound hh hq lam h2 Finset.univ hcomp'
      rw [Finset.card_univ] at hbd
      have hpos : 0 < Fintype.card F := Fintype.card_pos
      omega
  · -- Sufficiency: `[F(λ) : F] ≥ 3` implies `P̄_λ(F)` is `MDS(3)`!
    intro hdeg
    have hlam : lam ∉ Set.range (algebraMap F K) := by
      rintro ⟨a, rfl⟩
      have hbot : IntermediateField.adjoin F {algebraMap F K a} = ⊥ :=
        IntermediateField.adjoin_eq_bot_iff.mpr (by rintro _ rfl; exact ⟨a, rfl⟩)
      rw [hbot, IntermediateField.finrank_bot] at hdeg
      norm_num at hdeg
    have hno_lin : ∀ a b : F, algebraMap F K a + algebraMap F K b * lam = 0 → a = 0 ∧ b = 0 := by
      intro a b hab
      by_cases hb : b = 0
      · subst hb; simp at hab; exact ⟨hab, rfl⟩
      · exfalso; apply hlam
        exact ⟨a / b, by
          rw [map_div₀]
          have := char2_eq_of_add_eq_zero hab
          rw [this, mul_div_cancel_left₀ _ ((map_ne_zero _).mpr hb)]⟩
    have hno_quad : ∀ a b c : F,
        algebraMap F K a + algebraMap F K b * lam + algebraMap F K c * lam ^ 2 = 0 →
        a = 0 ∧ b = 0 ∧ c = 0 := by
      intro a b c hq0
      by_cases hc : c = 0
      · subst hc; simp only [map_zero, zero_mul, add_zero] at hq0
        exact ⟨(hno_lin a b hq0).1, (hno_lin a b hq0).2, rfl⟩
      · exfalso
        have hint : IsIntegral F lam := Algebra.IsIntegral.isIntegral lam
        have hmp_deg : 3 ≤ (minpoly F lam).natDegree := by
          rw [← IntermediateField.adjoin.finrank hint]; exact hdeg
        let P : Polynomial F := Polynomial.C a + Polynomial.C b * Polynomial.X +
          Polynomial.C c * Polynomial.X ^ 2
        have hP_ne : P ≠ 0 := by
          intro h0
          have := congrArg (fun p : Polynomial F => p.coeff 2) h0
          simp [P] at this; exact hc this
        have hP_ev : Polynomial.aeval lam P = 0 := by
          simpa [P, Polynomial.aeval_def, Polynomial.eval₂_add, Polynomial.eval₂_mul,
            Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C] using hq0
        have hdvd := minpoly.dvd F lam hP_ev
        have hle := Polynomial.natDegree_le_of_dvd hdvd hP_ne
        have hP_deg : P.natDegree ≤ 2 := by
          refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
          · refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
            exact (Polynomial.natDegree_C_mul_le b _).trans (by simp)
          · exact (Polynomial.natDegree_C_mul_le c _).trans (by simp [Polynomial.natDegree_X_pow])
        omega
    rw [mds3_k3_iff_arc_no_concurrent_secants _ (by omega)]
    refine ⟨char2ExtPt_isMds_of_not_mem lam hlam, ?_⟩
    -- Prove no three pairwise-disjoint secants concur!
    intro A1 A2 A3 hc1 hc2 hc3 d12 d13 d23
    rw [eq_bot_iff]
    intro P ⟨⟨hP1, hP2⟩, hP3⟩
    by_contra hP_ne
    -- Extract the 6 distinct elements of `Option F`
    obtain ⟨i1, j1, h1, rfl⟩ := Finset.card_eq_two.mp hc1
    obtain ⟨i2, j2, h2, rfl⟩ := Finset.card_eq_two.mp hc2
    obtain ⟨i3, j3, h3, rfl⟩ := Finset.card_eq_two.mp hc3
    have hnone_case : ∀ (u1 v1 u2 v2 u0 : F),
        u1 ≠ v1 → u2 ≠ v2 → u1 ≠ u2 → u1 ≠ v2 → v1 ≠ u2 → v1 ≠ v2 →
        u0 ≠ u1 → u0 ≠ v1 → u0 ≠ u2 → u0 ≠ v2 →
        P ∈ Submodule.span K {char2ExtPt lam (some u1), char2ExtPt lam (some v1)} →
        P ∈ Submodule.span K {char2ExtPt lam (some u2), char2ExtPt lam (some v2)} →
        P ∈ Submodule.span K {char2ExtPt (F := F) lam none, char2ExtPt lam (some u0)} →
        False := by
      intro u1 v1 u2 v2 u0 h1v1 h2v2 h12u h12uv h12vu h12v h01 h0v1 h02 h0v2 hp1 hp2 hp0
      -- Shift `x ↦ x + u0` reduces to `u0 = 0`, where vertical line `x = u0²` meets both finite secants!
      rw [Submodule.mem_span_pair] at hp0
      obtain ⟨α0, β0, hP0⟩ := hp0
      have hβ0_ne : β0 ≠ 0 := by
        intro hb; subst hb
        simp only [zero_smul, add_zero, char2ExtPt] at hP0
        -- `P = α0 • ![0, 0, 1]` lies on secant `{u1, v1}` whose first two coords `(1, u1²)` and `(1, v1²)` are distinct!
        rw [Submodule.mem_span_pair] at hp1
        obtain ⟨a1, b1, hab1⟩ := hp1
        have h0c := congrFun (hab1.trans hP0.symm) 0
        have h1c := congrFun (hab1.trans hP0.symm) 1
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, char2ExtPt, char2Pt,
          Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero] at h0c h1c
        have ha1 : a1 = b1 := char2_eq_of_add_eq_zero h0c
        rw [ha1, ← mul_add, ← char2_add_sq, ← map_add] at h1c
        have hb1 : b1 = 0 := (mul_eq_zero.mp h1c).resolve_right
          (pow_ne_zero 2 ((map_ne_zero _).mpr (fun h => h1v1 (char2_eq_of_add_eq_zero h))))
        exact hP_ne (by rw [← hab1, ha1, hb1]; simp)
      -- Rescale `P` so `P 0 = 1`, `P 1 = u0²`, and shift variables `u' = u + u0`!
      have hb_eq : ∀ (u v : F), u ≠ v →
          P ∈ Submodule.span K {char2ExtPt lam (some u), char2ExtPt lam (some v)} →
          let u' := u + u0; let v' := v + u0
          let s := u' + v'; let p := u' * v'
          (β0⁻¹ * P 2 + algebraMap F K (u0 ^ 3) + lam * algebraMap F K u0) =
            algebraMap F K (p ^ 2 / s + u0 ^ 2 * (p / s)) + lam * algebraMap F K (p / s) := by
        intro u v huv hp
        dsimp only
        rw [Submodule.mem_span_pair] at hp
        obtain ⟨a1, b1, hab1⟩ := hp
        have hc0 := congrFun (hab1.trans hP0.symm) 0
        have hc1 := congrFun (hab1.trans hP0.symm) 1
        have hc2 := congrFun (hab1.trans hP0.symm) 2
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, char2ExtPt, char2Pt,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_one, mul_zero,
          zero_add] at hc0 hc1 hc2
        have hP2_eq : β0⁻¹ * P 2 = β0⁻¹ * (a1 * ((algebraMap F K u) ^ 3 + lam * algebraMap F K u) +
            b1 * ((algebraMap F K v) ^ 3 + lam * algebraMap F K v)) := by
          have h2 := congrFun hab1 2
          change a1 * ((algebraMap F K u) ^ 3 + lam * algebraMap F K u) +
              b1 * ((algebraMap F K v) ^ 3 + lam * algebraMap F K v) = P 2 at h2
          rw [← h2]
        have hs_ne : u + u0 + (v + u0) ≠ 0 := by
          have : u + u0 + (v + u0) = u + v := by ring_nf; simp [char2_two_eq_zero]
          rw [this]; exact fun h => huv (char2_eq_of_add_eq_zero h)
        have hden : (algebraMap F K v) ^ 2 + (algebraMap F K u) ^ 2 ≠ 0 := by
          rw [← char2_add_sq, ← map_add]
          exact pow_ne_zero 2 ((map_ne_zero _).mpr (fun h => huv (char2_eq_of_add_eq_zero h).symm))
        -- Wait: `β0⁻¹ * (a1 + b1) = 1` and `β0⁻¹ * (a1 u² + b1 v²) = u0²`!
        have hsum1 : β0⁻¹ * a1 + β0⁻¹ * b1 = 1 := by
          rw [← mul_add, hc0, inv_mul_cancel₀ hβ0_ne]
        have hsum2 : β0⁻¹ * a1 * (algebraMap F K u) ^ 2 + β0⁻¹ * b1 * (algebraMap F K v) ^ 2 =
            (algebraMap F K u0) ^ 2 := by
          have := congrArg (β0⁻¹ * ·) hc1
          rw [mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hβ0_ne, one_mul] at this
          exact this
        set A := β0⁻¹ * a1; set B := β0⁻¹ * b1
        have hA_val : A = ((algebraMap F K v) ^ 2 + (algebraMap F K u0) ^ 2) /
            ((algebraMap F K v) ^ 2 + (algebraMap F K u) ^ 2) := by
          rw [eq_div_iff hden]
          have h2K : (2 : K) = 0 := char2_two_eq_zero
          linear_combination hsum2 + (algebraMap F K v) ^ 2 * hsum1 - h2K * B * (algebraMap F K v) ^ 2
        have hB_val : B = ((algebraMap F K u) ^ 2 + (algebraMap F K u0) ^ 2) /
            ((algebraMap F K v) ^ 2 + (algebraMap F K u) ^ 2) := by
          rw [eq_div_iff hden]
          have h2K : (2 : K) = 0 := char2_two_eq_zero
          linear_combination hsum2 + (algebraMap F K u) ^ 2 * hsum1 - h2K * A * (algebraMap F K u) ^ 2
        have hP2' : β0⁻¹ * P 2 =
            A * ((algebraMap F K u) ^ 3 + lam * algebraMap F K u) +
            B * ((algebraMap F K v) ^ 3 + lam * algebraMap F K v) := by
          rw [hP2_eq]; dsimp only [A, B]; ring
        rw [hP2', hA_val, hB_val]
        simp only [map_add, map_mul, map_div₀, map_pow]
        have hden' : algebraMap F K u + algebraMap F K u0 + (algebraMap F K v + algebraMap F K u0) ≠ 0 := by
          rw [← map_add, ← map_add, ← map_add]; exact (map_ne_zero _).mpr hs_ne
        field_simp [hden, hden']
        ring_nf
        simp only [char2_two_eq_zero, char2_three_eq_one, char2_five_eq_one, mul_zero, add_zero, mul_one]
      have h1_eq := hb_eq u1 v1 h1v1 hp1
      have h2_eq := hb_eq u2 v2 h2v2 hp2
      dsimp only at h1_eq h2_eq
      set u1' := u1 + u0; set v1' := v1 + u0; set u2' := u2 + u0; set v2' := v2 + u0
      set s1 := u1' + v1'; set p1 := u1' * v1'
      set s2 := u2' + v2'; set p2 := u2' * v2'
      have hs1_ne : s1 ≠ 0 := fun h => h1v1 (char2_eq_of_add_eq_zero (by
        have h2F : (2 : F) = 0 := char2_two_eq_zero
        dsimp only [s1, u1', v1'] at h; linear_combination h - h2F * u0))
      have hs2_ne : s2 ≠ 0 := fun h => h2v2 (char2_eq_of_add_eq_zero (by
        have h2F : (2 : F) = 0 := char2_two_eq_zero
        dsimp only [s2, u2', v2'] at h; linear_combination h - h2F * u0))
      have hlin := h1_eq.symm.trans h2_eq
      have hlin0 : algebraMap F K ((p1 ^ 2 / s1 + u0 ^ 2 * (p1 / s1)) + (p2 ^ 2 / s2 + u0 ^ 2 * (p2 / s2))) +
          algebraMap F K (p1 / s1 + p2 / s2) * lam = 0 := by
        simp only [map_add] at hlin ⊢
        have h2K : (2 : K) = 0 := char2_two_eq_zero
        linear_combination hlin + h2K * (algebraMap F K (p2 ^ 2 / s2) + algebraMap F K (u0 ^ 2 * (p2 / s2)) + lam * algebraMap F K (p2 / s2))
      obtain ⟨hc_const, hc_lam⟩ := hno_lin _ _ hlin0
      have hγ_eq : p1 / s1 = p2 / s2 := char2_eq_of_add_eq_zero hc_lam
      have hγp_eq : p1 ^ 2 / s1 = p2 ^ 2 / s2 := by
        have h1 := char2_eq_of_add_eq_zero hc_const
        rw [hγ_eq] at h1
        exact add_right_cancel h1
      have hp1_ne : p1 ≠ 0 := mul_ne_zero (fun h => h01 (char2_eq_of_add_eq_zero h).symm)
        (fun h => h0v1 (char2_eq_of_add_eq_zero h).symm)
      have hγ_ne : p1 / s1 ≠ 0 := div_ne_zero hp1_ne hs1_ne
      have hp_eq : p1 = p2 := mul_left_cancel₀ hγ_ne (by
        have h1 : p1 / s1 * p1 = p1 ^ 2 / s1 := by ring
        have h2 : p1 / s1 * p2 = p2 ^ 2 / s2 := by rw [hγ_eq]; ring
        rw [h1, h2, hγp_eq])
      have hs_eq : s1 = s2 := by
        have := hγ_eq; rw [hp_eq] at this
        have hp2_ne : p2 ≠ 0 := hp_eq ▸ hp1_ne
        exact inv_injective (mul_left_cancel₀ hp2_ne (by simpa [div_eq_mul_inv] using this))
      -- Same sum and product forces `{u1', v1'} = {u2', v2'}`, contradiction!
      have hfac : (u1' + u2') * (u1' + v2') = 0 := by
        have : (u1' + u2') * (u1' + v2') = u1' ^ 2 + u1' * s2 + p2 := by dsimp only [s2, p2]; ring
        rw [this, ← hs_eq, ← hp_eq]
        dsimp only [s1, p1]; ring_nf; simp [char2_two_eq_zero]
      rcases mul_eq_zero.mp hfac with hu | hv
      · exact h12u (add_right_cancel (char2_eq_of_add_eq_zero hu))
      · exact h12uv (add_right_cancel (char2_eq_of_add_eq_zero hv))
    -- Helper: convert `colSpan g {i, j}` to `Submodule.span K {char2ExtPt lam (e i), char2ExtPt lam (e j)}`
    have hsp : ∀ i j : Fin (Fintype.card (Option F)),
        colSpan (fun t => char2ExtPt lam (e t)) {i, j} =
        Submodule.span K {char2ExtPt lam (e i), char2ExtPt lam (e j)} := fun i j => by
      rw [colSpan]; simp
    rw [hsp] at hP1 hP2 hP3
    have hne : ∀ {a b : Fin (Fintype.card (Option F))}, a ≠ b → e a ≠ e b := fun h he => h (e.injective he)
    have h12_1 : e i1 ≠ e i2 := hne (fun h => Finset.disjoint_left.mp d12 (show i1 ∈ {i1, j1} by simp) (by rw [h]; simp))
    have h12_2 : e i1 ≠ e j2 := hne (fun h => Finset.disjoint_left.mp d12 (show i1 ∈ {i1, j1} by simp) (by rw [h]; simp))
    have h12_3 : e j1 ≠ e i2 := hne (fun h => Finset.disjoint_left.mp d12 (show j1 ∈ {i1, j1} by simp) (by rw [h]; simp))
    have h12_4 : e j1 ≠ e j2 := hne (fun h => Finset.disjoint_left.mp d12 (show j1 ∈ {i1, j1} by simp) (by rw [h]; simp))
    have h13_1 : e i1 ≠ e i3 := hne (fun h => Finset.disjoint_left.mp d13 (show i1 ∈ {i1, j1} by simp) (by rw [h]; simp))
    have h13_2 : e i1 ≠ e j3 := hne (fun h => Finset.disjoint_left.mp d13 (show i1 ∈ {i1, j1} by simp) (by rw [h]; simp))
    have h13_3 : e j1 ≠ e i3 := hne (fun h => Finset.disjoint_left.mp d13 (show j1 ∈ {i1, j1} by simp) (by rw [h]; simp))
    have h13_4 : e j1 ≠ e j3 := hne (fun h => Finset.disjoint_left.mp d13 (show j1 ∈ {i1, j1} by simp) (by rw [h]; simp))
    have h23_1 : e i2 ≠ e i3 := hne (fun h => Finset.disjoint_left.mp d23 (show i2 ∈ {i2, j2} by simp) (by rw [h]; simp))
    have h23_2 : e i2 ≠ e j3 := hne (fun h => Finset.disjoint_left.mp d23 (show i2 ∈ {i2, j2} by simp) (by rw [h]; simp))
    have h23_3 : e j2 ≠ e i3 := hne (fun h => Finset.disjoint_left.mp d23 (show j2 ∈ {i2, j2} by simp) (by rw [h]; simp))
    have h23_4 : e j2 ≠ e j3 := hne (fun h => Finset.disjoint_left.mp d23 (show j2 ∈ {i2, j2} by simp) (by rw [h]; simp))
    -- Case split on whether `none` is among the 6 points.
    have hfin_case : ∀ (u1 v1 u2 v2 u3 v3 : F),
        u1 ≠ v1 → u2 ≠ v2 → u3 ≠ v3 →
        ({u1, v1, u2, v2, u3, v3} : Finset F).card = 6 →
        P ∈ Submodule.span K {char2Pt lam u1, char2Pt lam v1} →
        P ∈ Submodule.span K {char2Pt lam u2, char2Pt lam v2} →
        P ∈ Submodule.span K {char2Pt lam u3, char2Pt lam v3} →
        False := by
      intro u1 v1 u2 v2 u3 v3 h1v1 h2v2 h3v3 hc6 hp1 hp2 hp3
      -- Each secant line vector is `(b_i(λ), m_i(λ), 1)` where `m_i, b_i` have degree `≤ 1` in `λ`.
      have hline_vec : ∀ (u v : F), u ≠ v →
          P ∈ Submodule.span K {char2Pt lam u, char2Pt lam v} →
          let s := u + v; let p := u * v
          (algebraMap F K (p ^ 2 / s) + lam * algebraMap F K (p / s)) * P 0 +
          (algebraMap F K (s + p / s) + lam * algebraMap F K s⁻¹) * P 1 + P 2 = 0 := by
        intro u v huv hp
        dsimp only
        have hs0 : u + v ≠ 0 := fun h => huv (char2_eq_of_add_eq_zero h)
        rw [Submodule.mem_span_pair] at hp
        obtain ⟨a, b, rfl⟩ := hp
        have hon : ∀ w : F, w = u ∨ w = v →
            (algebraMap F K ((u * v) ^ 2 / (u + v)) + lam * algebraMap F K (u * v / (u + v))) * 1 +
            (algebraMap F K (u + v + u * v / (u + v)) + lam * algebraMap F K (u + v)⁻¹) *
              (algebraMap F K w) ^ 2 +
            ((algebraMap F K w) ^ 3 + lam * algebraMap F K w) = 0 := by
          intro w hw
          have hsK' : algebraMap F K u + algebraMap F K v ≠ 0 := by rw [← map_add]; exact (map_ne_zero _).mpr hs0
          simp only [map_add, map_mul, map_div₀, map_pow, map_inv₀, mul_one]
          rcases hw with rfl | rfl <;> (field_simp [hsK']; ring_nf; simp [char2_two_eq_zero, char2_four_eq_zero])
        have ha := hon u (Or.inl rfl)
        have hb := hon v (Or.inr rfl)
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, char2Pt,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination a * ha + b * hb
      let s1 := u1 + v1; let p1 := u1 * v1
      let s2 := u2 + v2; let p2 := u2 * v2
      let s3 := u3 + v3; let p3 := u3 * v3
      let M_poly : Matrix (Fin 3) (Fin 3) (Polynomial F) :=
        !![Polynomial.C (p1 ^ 2 / s1) + Polynomial.C (p1 / s1) * Polynomial.X,
           Polynomial.C (s1 + p1 / s1) + Polynomial.C s1⁻¹ * Polynomial.X, 1;
           Polynomial.C (p2 ^ 2 / s2) + Polynomial.C (p2 / s2) * Polynomial.X,
           Polynomial.C (s2 + p2 / s2) + Polynomial.C s2⁻¹ * Polynomial.X, 1;
           Polynomial.C (p3 ^ 2 / s3) + Polynomial.C (p3 / s3) * Polynomial.X,
           Polynomial.C (s3 + p3 / s3) + Polynomial.C s3⁻¹ * Polynomial.X, 1]
      set detP : Polynomial F := M_poly.det
      -- `detP.natDegree ≤ 2` and `aeval lam detP = 0`! Since `[F(λ) : F] ≥ 3`, `detP = 0`!
      have hdetP_deg : detP.natDegree ≤ 2 := by
        have hlin_deg : ∀ a b : F, (Polynomial.C a + Polynomial.C b * Polynomial.X).natDegree ≤ 1 :=
          fun a b => (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
            ((Polynomial.natDegree_C_mul_le b _).trans (by simp)))
        exact det_fin3_poly_natDegree_le_two _ _ _ _ _ _ (hlin_deg _ _) (hlin_deg _ _)
          (hlin_deg _ _) (hlin_deg _ _) (hlin_deg _ _) (hlin_deg _ _)
      have hdetP_eval : Polynomial.aeval lam detP = 0 := by
        have hmat : (M_poly.map (Polynomial.aeval lam)).mulVec P = 0 := by
          ext i; fin_cases i
          · simpa [M_poly, s1, p1, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
              Polynomial.aeval_def, Polynomial.eval₂_add, Polynomial.eval₂_mul,
              Polynomial.eval₂_X, Polynomial.eval₂_C, mul_comm lam] using
              hline_vec u1 v1 h1v1 hp1
          · simpa [M_poly, s2, p2, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
              Polynomial.aeval_def, Polynomial.eval₂_add, Polynomial.eval₂_mul,
              Polynomial.eval₂_X, Polynomial.eval₂_C, mul_comm lam] using
              hline_vec u2 v2 h2v2 hp2
          · simpa [M_poly, s3, p3, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
              Polynomial.aeval_def, Polynomial.eval₂_add, Polynomial.eval₂_mul,
              Polynomial.eval₂_X, Polynomial.eval₂_C, mul_comm lam] using
              hline_vec u3 v3 h3v3 hp3
        have hmap_det : Polynomial.aeval lam detP = (M_poly.map (Polynomial.aeval lam)).det := by
          change (Polynomial.aeval lam).toRingHom M_poly.det =
            ((Polynomial.aeval lam).toRingHom.mapMatrix M_poly).det
          exact RingHom.map_det _ _
        rw [hmap_det]
        by_contra hne0
        have hcols := Matrix.linearIndependent_cols_of_det_ne_zero hne0
        have hsum : ∑ j : Fin 3, P j • (M_poly.map (Polynomial.aeval lam)).col j = 0 := by
          ext i
          have hi := congrFun hmat i
          simpa [Matrix.mulVec, dotProduct, Matrix.col_apply, mul_comm] using hi
        exact hP_ne (funext (Fintype.linearIndependent_iff.mp hcols P hsum))
      have hdetP_zero : detP = 0 := by
        have hc0 := hno_quad (detP.coeff 0) (detP.coeff 1) (detP.coeff 2) (by
          have hp_eq : detP = Polynomial.C (detP.coeff 0) +
              Polynomial.C (detP.coeff 1) * Polynomial.X +
              Polynomial.C (detP.coeff 2) * Polynomial.X ^ 2 := by
            ext d; match d with
            | 0 => simp | 1 => simp | 2 => simp
            | d + 3 => simp [Polynomial.coeff_eq_zero_of_natDegree_lt (show detP.natDegree < d + 3 by omega)]
          rw [hp_eq] at hdetP_eval
          simpa [Polynomial.aeval_def, Polynomial.eval₂_add, Polynomial.eval₂_mul,
            Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C, mul_comm lam] using hdetP_eval)
        ext d; match d with
        | 0 => exact hc0.1 | 1 => exact hc0.2.1 | 2 => exact hc0.2.2
        | d + 3 => exact Polynomial.coeff_eq_zero_of_natDegree_lt (show detP.natDegree < d + 3 by omega)
      -- Elementary quadratic-form proof on the three skew chords `L₁, L₂, L₃`!
      -- Impose 9 homogeneous linear conditions on the 10 coefficients `c : Fin 10 → F` of
      -- `Q(X) = c0 X0² + c1 X0 X1 + c2 X0 X2 + c3 X0 X3 + c4 X1² + c5 X1 X2 + c6 X1 X3 + c7 X2² + c8 X2 X3 + c9 X3²`
      -- vanishing at `D(u_i)`, `D(v_i)`, and `D(u_i) + D(v_i)` (`i = 1, 2, 3`).
      let evalQ : (Fin 10 → F) → (Fin 4 → F) → F := fun c X =>
        c 0 * X 0 ^ 2 + c 1 * X 0 * X 1 + c 2 * X 0 * X 2 + c 3 * X 0 * X 3 +
        c 4 * X 1 ^ 2 + c 5 * X 1 * X 2 + c 6 * X 1 * X 3 +
        c 7 * X 2 ^ 2 + c 8 * X 2 * X 3 + c 9 * X 3 ^ 2
      have hQ_polar : ∀ c A B (α β : F),
          evalQ c (α • A + β • B) =
            α ^ 2 * evalQ c A + β ^ 2 * evalQ c B +
            α * β * (evalQ c (A + B) + evalQ c A + evalQ c B) := by
        intro c A B α β
        simp only [evalQ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring_nf; simp [char2_two_eq_zero]
      let pts9 : Fin 9 → Fin 4 → F :=
        ![twistedCubic (some u1), twistedCubic (some v1), twistedCubic (some u1) + twistedCubic (some v1),
          twistedCubic (some u2), twistedCubic (some v2), twistedCubic (some u2) + twistedCubic (some v2),
          twistedCubic (some u3), twistedCubic (some v3), twistedCubic (some u3) + twistedCubic (some v3)]
      let linSys : (Fin 10 → F) →ₗ[F] (Fin 9 → F) :=
        { toFun := fun c i => evalQ c (pts9 i)
          map_add' := fun a b => by ext i; simp [evalQ]; ring
          map_smul' := fun r a => by ext i; simp [evalQ]; ring }
      have hker_ne : LinearMap.ker linSys ≠ ⊥ := by
        intro hbot
        have hle := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hbot)
        simp [Module.finrank_pi_fintype] at hle
      obtain ⟨cQ, hcQ_mem, hcQ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
      have hQ_van9 : ∀ i : Fin 9, evalQ cQ (pts9 i) = 0 := fun i => congrFun hcQ_mem i
      have hQ_L : ∀ (i : Fin 3) (α β : F),
          evalQ cQ (α • (match i with | 0 => twistedCubic (some u1) | 1 => twistedCubic (some u2) | 2 => twistedCubic (some u3)) +
                    β • (match i with | 0 => twistedCubic (some v1) | 1 => twistedCubic (some v2) | 2 => twistedCubic (some v3))) = 0 := by
        intro i α β; rw [hQ_polar]
        fin_cases i
        · have h0 := hQ_van9 0; have h1 := hQ_van9 1; have h2 := hQ_van9 2
          simp [pts9] at h0 h1 h2; simp [h0, h1, h2]
        · have h0 := hQ_van9 3; have h1 := hQ_van9 4; have h2 := hQ_van9 5
          simp [pts9] at h0 h1 h2; simp [h0, h1, h2]
        · have h0 := hQ_van9 6; have h1 := hQ_van9 7; have h2 := hQ_van9 8
          simp [pts9] at h0 h1 h2; simp [h0, h1, h2]
      -- For every `μ : F`, `detP.eval μ = 0` means the three projected lines `π_{O_μ}(L_i)` concur
      -- at a point `R_μ ∈ PG(2, F)`. Its preimage line `T_μ` through `O_μ = (0, 1, 0, μ)` meets
      -- `L_1, L_2, L_3` in three distinct points, so `Q(O_μ) = c4 + c6 * μ + c9 * μ² = 0` for all `μ : F`!
      have hQ_O : ∀ μ : F, evalQ cQ ![0, 1, 0, μ] = 0 := by
        intro μ
        have hdet_μ : (M_poly.map (Polynomial.evalRingHom μ)).det = 0 := by
          have hmd : ((Polynomial.evalRingHom μ).mapMatrix M_poly).det = (Polynomial.evalRingHom μ) M_poly.det :=
            (RingHom.map_det (Polynomial.evalRingHom μ) M_poly).symm
          change ((Polynomial.evalRingHom μ).mapMatrix M_poly).det = 0
          rw [hmd, show M_poly.det = detP from rfl, hdetP_zero, map_zero]
        -- Find a nonzero vector `Rμ ∈ ker (M_poly.map (eval μ))`
        have hker_μ : LinearMap.ker (M_poly.map (Polynomial.evalRingHom μ)).mulVecLin ≠ ⊥ := by
          intro hbot
          have hinj := LinearMap.ker_eq_bot.mp hbot
          have hbij : Function.Bijective (M_poly.map (Polynomial.evalRingHom μ)).mulVecLin :=
            ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
          let eμ := LinearEquiv.ofBijective _ hbij
          let Minv : Matrix (Fin 3) (Fin 3) F := LinearMap.toMatrix' eμ.symm.toLinearMap
          have hmul : M_poly.map (Polynomial.evalRingHom μ) * Minv = 1 := by
            apply LinearMap.toMatrix'.symm.injective
            apply LinearMap.ext; intro x; ext i
            change ((M_poly.map (Polynomial.evalRingHom μ) * Minv).mulVec x) i = (LinearMap.toMatrix'.symm 1) x i
            rw [← Matrix.mulVec_mulVec]
            have : Minv.mulVec x = eμ.symm x := by simp [Minv, LinearMap.toMatrix'_mulVec]
            rw [this]; change (eμ (eμ.symm x)) i = _; rw [eμ.apply_symm_apply]; simp
          have h1 := congrArg Matrix.det hmul
          rw [Matrix.det_mul, hdet_μ, zero_mul, Matrix.det_one] at h1
          exact zero_ne_one h1
        obtain ⟨Rμ, hRμ_ker, hRμ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_μ
        -- `π_μ : (X0, X1, X2, X3) ↦ (X0, X2, X3 + μ X1)` has kernel `span {![0, 1, 0, μ]}`.
        -- Lift `Rμ` to `Wμ = ![Rμ 0, 0, Rμ 1, Rμ 2]`; then for each `i`, `∃ α_i, β_i, t_i` with
        -- `α_i D(u_i) + β_i D(v_i) = Wμ + t_i • O_μ`!
        let Oμ : Fin 4 → F := ![0, 1, 0, μ]
        let Wμ : Fin 4 → F := ![Rμ 0, 0, Rμ 1, Rμ 2]
        have hlift : ∀ (u v : F), u ≠ v →
            (p : F) → p = u * v →
            (p ^ 2 / (u + v) + p / (u + v) * μ) * Rμ 0 +
            (u + v + p / (u + v) + (u + v)⁻¹ * μ) * Rμ 1 + Rμ 2 = 0 →
            ∃ (α β t : F), α • twistedCubic (some u) + β • twistedCubic (some v) = Wμ + t • Oμ := by
          intro u v huv p hp hrow
          have hs0 : u + v ≠ 0 := fun h => huv (char2_eq_of_add_eq_zero h)
          have hden : v ^ 2 + u ^ 2 ≠ 0 := by rw [← char2_add_sq, add_comm]; exact pow_ne_zero 2 hs0
          set α := (v ^ 2 * Rμ 0 + Rμ 1) / (v ^ 2 + u ^ 2)
          set β := (Rμ 1 + u ^ 2 * Rμ 0) / (v ^ 2 + u ^ 2)
          set t := α * u + β * v
          refine ⟨α, β, t, ?_⟩
          ext r; fin_cases r
          · change α * 1 + β * 1 = Rμ 0 + t * 0
            dsimp only [α, β]; field_simp [hden]; ring_nf; simp [char2_two_eq_zero]
          · change α * u + β * v = 0 + t * 1
            dsimp only [t]; ring
          · change α * u ^ 2 + β * v ^ 2 = Rμ 1 + t * 0
            dsimp only [α, β]; field_simp [hden]; ring_nf; simp [char2_two_eq_zero]
          · change α * u ^ 3 + β * v ^ 3 = Rμ 2 + t * μ
            rw [hp] at hrow
            have hR2 : Rμ 2 = ((u * v) ^ 2 / (u + v) + u * v / (u + v) * μ) * Rμ 0 +
                (u + v + u * v / (u + v) + (u + v)⁻¹ * μ) * Rμ 1 :=
              char2_eq_of_add_eq_zero (by linear_combination hrow)
            rw [hR2]; dsimp only [t, α, β]; field_simp [hden, hs0]
            ring_nf; simp [char2_two_eq_zero, char2_three_eq_one, char2_four_eq_zero, char2_sub_eq_add, char2_neg_eq]
        obtain ⟨a1, b1, t1, hP1_eq⟩ := hlift u1 v1 h1v1 (u1 * v1) rfl (by
          have := congrFun hRμ_ker 0
          simpa [M_poly, Matrix.mulVec, dotProduct, Fin.sum_univ_three, s1, p1] using this)
        obtain ⟨a2, b2, t2, hP2_eq⟩ := hlift u2 v2 h2v2 (u2 * v2) rfl (by
          have := congrFun hRμ_ker 1
          simpa [M_poly, Matrix.mulVec, dotProduct, Fin.sum_univ_three, s2, p2] using this)
        obtain ⟨a3, b3, t3, hP3_eq⟩ := hlift u3 v3 h3v3 (u3 * v3) rfl (by
          have := congrFun hRμ_ker 2
          simpa [M_poly, Matrix.mulVec, dotProduct, Fin.sum_univ_three, s3, p3] using this)
        -- The 3 scalars `t1, t2, t3` are pairwise distinct (otherwise 4 distinct points of `D` are linearly dependent!).
        have hdistinct_t : ∀ (ua va ub vb aa ba ab bb ta tb : F),
            ua ≠ va → ub ≠ vb → ua ≠ ub → ua ≠ vb → va ≠ ub → va ≠ vb →
            aa • twistedCubic (some ua) + ba • twistedCubic (some va) = Wμ + ta • Oμ →
            ab • twistedCubic (some ub) + bb • twistedCubic (some vb) = Wμ + tb • Oμ →
            ta ≠ tb := by
          intro ua va ub vb aa ba ab bb ta tb h1' h2' h3' h4' h5' h6' hea heb hte
          subst hte
          have hdep : aa • twistedCubic (some ua) + ba • twistedCubic (some va) +
              ab • twistedCubic (some ub) + bb • twistedCubic (some vb) = 0 := by
            rw [add_assoc (aa • _ + ba • _), hea, heb]
            ext r; exact char2_add_self _
          -- Wait: `aa, ba, ab, bb` are not all 0 because `Wμ + ta • Oμ ≠ 0`!
          have hW_ne : Wμ + ta • Oμ ≠ 0 := by
            intro h0
            have h0c : Rμ 0 = 0 := by have := congrFun h0 0; simpa [Wμ, Oμ] using this
            have h1c : ta = 0 := by have := congrFun h0 1; simpa [Wμ, Oμ] using this
            have h2c : Rμ 1 = 0 := by have := congrFun h0 2; simpa [Wμ, Oμ] using this
            have h3c : Rμ 2 = 0 := by have := congrFun h0 3; simpa [Wμ, Oμ, h1c] using this
            have : Rμ = 0 := by ext i; fin_cases i <;> assumption
            exact hRμ_ne this
          have hV_det : (Matrix.of ![twistedCubic (some ua), twistedCubic (some va),
              twistedCubic (some ub), twistedCubic (some vb)]).det ≠ 0 := by
            have hVm : Matrix.of ![twistedCubic (some ua), twistedCubic (some va),
                twistedCubic (some ub), twistedCubic (some vb)] =
                Matrix.vandermonde ![ua, va, ub, vb] := by
              ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.vandermonde, twistedCubic]
            rw [hVm, Matrix.det_vandermonde]
            refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
            simp only [Finset.mem_Ioi] at hj
            fin_cases i <;> fin_cases j <;>
              first
              | exact absurd hj (by decide)
              | exact sub_ne_zero.mpr h1'.symm
              | exact sub_ne_zero.mpr h2'.symm
              | exact sub_ne_zero.mpr h3'.symm
              | exact sub_ne_zero.mpr h4'.symm
              | exact sub_ne_zero.mpr h5'.symm
              | exact sub_ne_zero.mpr h6'.symm
          have hli4 := Matrix.linearIndependent_rows_of_det_ne_zero hV_det
          have hz := Fintype.linearIndependent_iff.mp hli4 ![aa, ba, ab, bb] (by
            rw [Fin.sum_univ_four]
            change aa • twistedCubic (some ua) + ba • twistedCubic (some va) +
              ab • twistedCubic (some ub) + bb • twistedCubic (some vb) = 0
            exact hdep)
          exact hW_ne (by rw [← hea, show aa = 0 from hz 0, show ba = 0 from hz 1]; simp)
        have hnodup6 : [u1, v1, u2, v2, u3, v3].Nodup := by
          have hlen : [u1, v1, u2, v2, u3, v3].dedup.length = [u1, v1, u2, v2, u3, v3].length := by
            rw [← List.card_toFinset]
            simpa [List.toFinset_cons] using hc6
          exact List.dedup_eq_self.mp ((List.dedup_sublist _).eq_of_length hlen)
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup6
        obtain ⟨⟨_, h12u, h12uv, h13u, h13uv⟩, ⟨h12vu, h12v, h13vu, h13v⟩, ⟨_, h23u, h23uv⟩, ⟨h23vu, h23v⟩, _, _⟩ := hnodup6
        have ht12 := hdistinct_t u1 v1 u2 v2 a1 b1 a2 b2 t1 t2 h1v1 h2v2 h12u h12uv h12vu h12v hP1_eq hP2_eq
        have ht13 := hdistinct_t u1 v1 u3 v3 a1 b1 a3 b3 t1 t3 h1v1 h3v3 h13u h13uv h13vu h13v hP1_eq hP3_eq
        have ht23 := hdistinct_t u2 v2 u3 v3 a2 b2 a3 b3 t2 t3 h2v2 h3v3 h23u h23uv h23vu h23v hP2_eq hP3_eq
        -- `t ↦ evalQ cQ (Wμ + t • Oμ)` is a polynomial of degree `≤ 2` with 3 distinct roots `t1, t2, t3`,
        -- hence identically `0`, so its leading coefficient `evalQ cQ Oμ = 0`!
        let gQ : Polynomial F :=
          Polynomial.C (evalQ cQ Wμ) +
          Polynomial.C (evalQ cQ (Wμ + Oμ) + evalQ cQ Wμ + evalQ cQ Oμ) * Polynomial.X +
          Polynomial.C (evalQ cQ Oμ) * Polynomial.X ^ 2
        have hgQ_ev : ∀ t : F, gQ.eval t = evalQ cQ (Wμ + t • Oμ) := fun t => by
          have hp := hQ_polar cQ Wμ Oμ 1 t
          simp only [one_smul, one_pow, one_mul] at hp
          rw [hp]
          simp [gQ]; ring
        have hr1 : gQ.eval t1 = 0 := by rw [hgQ_ev, ← hP1_eq]; exact hQ_L 0 a1 b1
        have hr2 : gQ.eval t2 = 0 := by rw [hgQ_ev, ← hP2_eq]; exact hQ_L 1 a2 b2
        have hr3 : gQ.eval t3 = 0 := by rw [hgQ_ev, ← hP3_eq]; exact hQ_L 2 a3 b3
        have hgQ_zero : gQ = 0 := by
          by_contra hne0
          have hsub : ({t1, t2, t3} : Finset F) ⊆ gQ.roots.toFinset := fun x hx =>
            Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne0).mpr (by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl <;> assumption))
          have hcard3 : ({t1, t2, t3} : Finset F).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [ht12, ht13]),
                Finset.card_insert_of_notMem (by simp [ht23]), Finset.card_singleton]
          have hdeg2 : gQ.natDegree ≤ 2 := by
            refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
            · refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
              exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
            · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp [Polynomial.natDegree_X_pow])
          have hle := calc 3 = ({t1, t2, t3} : Finset F).card := hcard3.symm
            _ ≤ gQ.roots.toFinset.card := Finset.card_le_card hsub
            _ ≤ gQ.roots.card := Multiset.toFinset_card_le _
            _ ≤ gQ.natDegree := Polynomial.card_roots' gQ
          omega
        have hc2 := congrArg (fun p : Polynomial F => p.coeff 2) hgQ_zero
        simpa [gQ] using hc2
      -- `cQ 4 + cQ 6 * μ + cQ 9 * μ² = 0` for all `|F| ≥ 8 > 2` elements `μ`, so `c4 = c6 = c9 = 0`!
      have hpoly_O : ∀ (a b c : F), (∀ μ : F, a + b * μ + c * μ ^ 2 = 0) → a = 0 ∧ b = 0 ∧ c = 0 := by
        intro a b c hall
        let R : Polynomial F := Polynomial.C a + Polynomial.C b * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2
        have hR0 : R = 0 := by
          by_contra hne0
          have hsub : (Finset.univ : Finset F) ⊆ R.roots.toFinset := fun μ _ =>
            Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne0).mpr (by simp [R, hall μ]))
          have hdeg : R.natDegree ≤ 2 := by
            refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
            · refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
              exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
            · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
          have hle := calc Fintype.card F = (Finset.univ : Finset F).card := Finset.card_univ.symm
            _ ≤ R.roots.toFinset.card := Finset.card_le_card hsub
            _ ≤ R.roots.card := Multiset.toFinset_card_le _
            _ ≤ R.natDegree := Polynomial.card_roots' R
          omega
        exact ⟨by simpa [R] using congrArg (fun p : Polynomial F => p.coeff 0) hR0,
               by simpa [R] using congrArg (fun p : Polynomial F => p.coeff 1) hR0,
               by simpa [R] using congrArg (fun p : Polynomial F => p.coeff 2) hR0⟩
      obtain ⟨hc4, hcQ6, hc9⟩ := hpoly_O (cQ 4) (cQ 6) (cQ 9) (fun μ => by
        simpa [evalQ] using hQ_O μ)
      -- Now `f(t) = Q(1, t, t², t³)` has degree `≤ 5` (since `c9 = 0`) and 6 distinct roots, so `f ≡ 0`!
      let fQ : Polynomial F :=
        Polynomial.C (cQ 0) +
        Polynomial.C (cQ 1) * Polynomial.X +
        Polynomial.C (cQ 2 + cQ 4) * Polynomial.X ^ 2 +
        Polynomial.C (cQ 3 + cQ 5) * Polynomial.X ^ 3 +
        Polynomial.C (cQ 6 + cQ 7) * Polynomial.X ^ 4 +
        Polynomial.C (cQ 8) * Polynomial.X ^ 5
      have hfQ_ev : ∀ t : F, fQ.eval t = evalQ cQ (twistedCubic (some t)) := fun t => by
        simp [fQ, evalQ, twistedCubic, hc9]; ring
      have hfQ_zero : fQ = 0 := by
        by_contra hne0
        have hsub : ({u1, v1, u2, v2, u3, v3} : Finset F) ⊆ fQ.roots.toFinset := fun x hx =>
          Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne0).mpr (by
            rw [Polynomial.IsRoot.def, hfQ_ev]
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
            · exact hQ_van9 0
            · exact hQ_van9 1
            · exact hQ_van9 3
            · exact hQ_van9 4
            · exact hQ_van9 6
            · exact hQ_van9 7))
        have hdeg : fQ.natDegree ≤ 5 := by
          dsimp only [fQ]
          refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
          refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
          refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
          refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
          refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
        have hle := calc 6 = ({u1, v1, u2, v2, u3, v3} : Finset F).card := hc6.symm
          _ ≤ fQ.roots.toFinset.card := Finset.card_le_card hsub
          _ ≤ fQ.roots.card := Multiset.toFinset_card_le _
          _ ≤ fQ.natDegree := Polynomial.card_roots' fQ
        omega
      have hc0 : cQ 0 = 0 := by
        have := congrArg (fun p : Polynomial F => p.coeff 0) hfQ_zero
        simp only [fQ, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_zero] at this
        simpa using this
      have hc1 : cQ 1 = 0 := by
        have := congrArg (fun p : Polynomial F => p.coeff 1) hfQ_zero
        simp only [fQ, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_zero] at this
        simpa using this
      have hc2 : cQ 2 = 0 := by
        have := congrArg (fun p : Polynomial F => p.coeff 2) hfQ_zero
        simp only [fQ, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_zero] at this
        simpa [hc4] using this
      have hc7 : cQ 7 = 0 := by
        have := congrArg (fun p : Polynomial F => p.coeff 4) hfQ_zero
        simp only [fQ, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_zero] at this
        simpa [hcQ6] using this
      have hc8 : cQ 8 = 0 := by
        have := congrArg (fun p : Polynomial F => p.coeff 5) hfQ_zero
        simp only [fQ, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_zero] at this
        simpa using this
      have hc5 : cQ 5 = cQ 3 := char2_eq_of_add_eq_zero (by
        have := congrArg (fun p : Polynomial F => p.coeff 3) hfQ_zero
        simp only [fQ, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_zero] at this
        simpa [add_comm] using this)
      have hc3_ne : cQ 3 ≠ 0 := fun h30 => hcQ_ne (by
        ext i; fin_cases i <;> simp [hc0, hc1, hc2, h30, hc4, hc5, hcQ6, hc7, hc8, hc9])
      -- Evaluate `Q(D(u1) + D(v1)) = c3 * (u1 + v1)^3 ≠ 0`, contradiction!
      have hQ_bad := hQ_van9 2
      simp only [pts9, evalQ, twistedCubic, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        hc0, hc1, hc2, hc4, hc5, hcQ6, hc7, hc8, hc9, zero_mul, add_zero, zero_add, Pi.add_apply] at hQ_bad
      have hfac : cQ 3 * (u1 + v1) ^ 3 = 0 := by
        have : cQ 3 * (1 + 1) * (u1 ^ 3 + v1 ^ 3) + cQ 3 * (u1 + v1) * (u1 ^ 2 + v1 ^ 2) =
            cQ 3 * (u1 + v1) ^ 3 := by
          rw [char2_add_self, mul_zero, zero_mul, zero_add]; ring_nf; simp [char2_three_eq_one]
        rw [← this]; linear_combination hQ_bad
      exact (mul_ne_zero hc3_ne (pow_ne_zero 3 (fun h => h1v1 (char2_eq_of_add_eq_zero h)))) hfac
    -- Dispatch all cases of `none` appearing in one of the three pairs (or none of them).
    have hcard6_of : ∀ (a b c d f g : F),
        a ≠ b → c ≠ d → f ≠ g →
        a ≠ c → a ≠ d → b ≠ c → b ≠ d →
        a ≠ f → a ≠ g → b ≠ f → b ≠ g →
        c ≠ f → c ≠ g → d ≠ f → d ≠ g →
        ({a, b, c, d, f, g} : Finset F).card = 6 := by
      intro a b c d f g h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
      rw [Finset.card_insert_of_notMem (by simp [h1, h4, h5, h8, h9]),
          Finset.card_insert_of_notMem (by simp [h6, h7, h10, h11]),
          Finset.card_insert_of_notMem (by simp [h2, h12, h13]),
          Finset.card_insert_of_notMem (by simp [h14, h15]),
          Finset.card_insert_of_notMem (by simp [h3]),
          Finset.card_singleton]
    have hnone_any : ∀ (a b c d u0 : F),
        a ≠ b → c ≠ d → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
        u0 ≠ a → u0 ≠ b → u0 ≠ c → u0 ≠ d →
        P ∈ Submodule.span K {char2ExtPt lam (some a), char2ExtPt lam (some b)} →
        P ∈ Submodule.span K {char2ExtPt lam (some c), char2ExtPt lam (some d)} →
        P ∈ Submodule.span K {char2ExtPt (F := F) lam none, char2ExtPt lam (some u0)} →
        False := hnone_case
    have h1v1' : e i1 ≠ e j1 := hne h1
    have h2v2' : e i2 ≠ e j2 := hne h2
    have h3v3' : e i3 ≠ e j3 := hne h3
    cases h_i1 : e i1 with
    | none =>
      cases h_j1 : e j1 with
      | none => exact absurd (h_i1.trans h_j1.symm) h1v1'
      | some u0 =>
        cases h_i2 : e i2 with
        | none => exact absurd (h_i1.trans h_i2.symm) h12_1
        | some u1 => cases h_j2 : e j2 with
          | none => exact absurd (h_i1.trans h_j2.symm) h12_2
          | some v1 => cases h_i3 : e i3 with
            | none => exact absurd (h_i1.trans h_i3.symm) h13_1
            | some u2 => cases h_j3 : e j3 with
              | none => exact absurd (h_i1.trans h_j3.symm) h13_2
              | some v2 =>
                rw [h_i1, h_j1] at hP1; rw [h_i2, h_j2] at hP2; rw [h_i3, h_j3] at hP3
                exact hnone_any u1 v1 u2 v2 u0
                  (fun h => h2v2' (by rw [h_i2, h_j2, h]))
                  (fun h => h3v3' (by rw [h_i3, h_j3, h]))
                  (fun h => h23_1 (by rw [h_i2, h_i3, h]))
                  (fun h => h23_2 (by rw [h_i2, h_j3, h]))
                  (fun h => h23_3 (by rw [h_j2, h_i3, h]))
                  (fun h => h23_4 (by rw [h_j2, h_j3, h]))
                  (fun h => h12_3 (by rw [h_j1, h_i2, h]))
                  (fun h => h12_4 (by rw [h_j1, h_j2, h]))
                  (fun h => h13_3 (by rw [h_j1, h_i3, h]))
                  (fun h => h13_4 (by rw [h_j1, h_j3, h]))
                  hP2 hP3 hP1
    | some u1 =>
      cases h_j1 : e j1 with
      | none =>
        cases h_i2 : e i2 with
        | none => exact absurd (h_j1.trans h_i2.symm) h12_3
        | some u2 => cases h_j2 : e j2 with
          | none => exact absurd (h_j1.trans h_j2.symm) h12_4
          | some v2 => cases h_i3 : e i3 with
            | none => exact absurd (h_j1.trans h_i3.symm) h13_3
            | some u3 => cases h_j3 : e j3 with
              | none => exact absurd (h_j1.trans h_j3.symm) h13_4
              | some v3 =>
                rw [h_i1, h_j1, Set.pair_comm] at hP1; rw [h_i2, h_j2] at hP2; rw [h_i3, h_j3] at hP3
                exact hnone_any u2 v2 u3 v3 u1
                  (fun h => h2v2' (by rw [h_i2, h_j2, h]))
                  (fun h => h3v3' (by rw [h_i3, h_j3, h]))
                  (fun h => h23_1 (by rw [h_i2, h_i3, h]))
                  (fun h => h23_2 (by rw [h_i2, h_j3, h]))
                  (fun h => h23_3 (by rw [h_j2, h_i3, h]))
                  (fun h => h23_4 (by rw [h_j2, h_j3, h]))
                  (fun h => h12_1 (by rw [h_i1, h_i2, h]))
                  (fun h => h12_2 (by rw [h_i1, h_j2, h]))
                  (fun h => h13_1 (by rw [h_i1, h_i3, h]))
                  (fun h => h13_2 (by rw [h_i1, h_j3, h]))
                  hP2 hP3 hP1
      | some v1 =>
        cases h_i2 : e i2 with
        | none =>
          cases h_j2 : e j2 with
          | none => exact absurd (h_i2.trans h_j2.symm) h2v2'
          | some u0 => cases h_i3 : e i3 with
            | none => exact absurd (h_i2.trans h_i3.symm) h23_1
            | some u3 => cases h_j3 : e j3 with
              | none => exact absurd (h_i2.trans h_j3.symm) h23_2
              | some v3 =>
                rw [h_i1, h_j1] at hP1; rw [h_i2, h_j2] at hP2; rw [h_i3, h_j3] at hP3
                exact hnone_any u1 v1 u3 v3 u0
                  (fun h => h1v1' (by rw [h_i1, h_j1, h]))
                  (fun h => h3v3' (by rw [h_i3, h_j3, h]))
                  (fun h => h13_1 (by rw [h_i1, h_i3, h]))
                  (fun h => h13_2 (by rw [h_i1, h_j3, h]))
                  (fun h => h13_3 (by rw [h_j1, h_i3, h]))
                  (fun h => h13_4 (by rw [h_j1, h_j3, h]))
                  (fun h => h12_2 (by rw [h_i1, h_j2, h]))
                  (fun h => h12_4 (by rw [h_j1, h_j2, h]))
                  (fun h => h23_3 (by rw [h_j2, h_i3, h]))
                  (fun h => h23_4 (by rw [h_j2, h_j3, h]))
                  hP1 hP3 hP2
        | some u2 =>
          cases h_j2 : e j2 with
          | none =>
            cases h_i3 : e i3 with
            | none => exact absurd (h_j2.trans h_i3.symm) h23_3
            | some u3 => cases h_j3 : e j3 with
              | none => exact absurd (h_j2.trans h_j3.symm) h23_4
              | some v3 =>
                rw [h_i1, h_j1] at hP1; rw [h_i2, h_j2, Set.pair_comm] at hP2; rw [h_i3, h_j3] at hP3
                exact hnone_any u1 v1 u3 v3 u2
                  (fun h => h1v1' (by rw [h_i1, h_j1, h]))
                  (fun h => h3v3' (by rw [h_i3, h_j3, h]))
                  (fun h => h13_1 (by rw [h_i1, h_i3, h]))
                  (fun h => h13_2 (by rw [h_i1, h_j3, h]))
                  (fun h => h13_3 (by rw [h_j1, h_i3, h]))
                  (fun h => h13_4 (by rw [h_j1, h_j3, h]))
                  (fun h => h12_1 (by rw [h_i1, h_i2, h]))
                  (fun h => h12_3 (by rw [h_j1, h_i2, h]))
                  (fun h => h23_1 (by rw [h_i2, h_i3, h]))
                  (fun h => h23_2 (by rw [h_i2, h_j3, h]))
                  hP1 hP3 hP2
          | some v2 =>
            cases h_i3 : e i3 with
            | none =>
              cases h_j3 : e j3 with
              | none => exact absurd (h_i3.trans h_j3.symm) h3v3'
              | some u0 =>
                rw [h_i1, h_j1] at hP1; rw [h_i2, h_j2] at hP2; rw [h_i3, h_j3] at hP3
                exact hnone_any u1 v1 u2 v2 u0
                  (fun h => h1v1' (by rw [h_i1, h_j1, h]))
                  (fun h => h2v2' (by rw [h_i2, h_j2, h]))
                  (fun h => h12_1 (by rw [h_i1, h_i2, h]))
                  (fun h => h12_2 (by rw [h_i1, h_j2, h]))
                  (fun h => h12_3 (by rw [h_j1, h_i2, h]))
                  (fun h => h12_4 (by rw [h_j1, h_j2, h]))
                  (fun h => h13_2 (by rw [h_i1, h_j3, h]))
                  (fun h => h13_4 (by rw [h_j1, h_j3, h]))
                  (fun h => h23_2 (by rw [h_i2, h_j3, h]))
                  (fun h => h23_4 (by rw [h_j2, h_j3, h]))
                  hP1 hP2 hP3
            | some u3 =>
              cases h_j3 : e j3 with
              | none =>
                rw [h_i1, h_j1] at hP1; rw [h_i2, h_j2] at hP2; rw [h_i3, h_j3, Set.pair_comm] at hP3
                exact hnone_any u1 v1 u2 v2 u3
                  (fun h => h1v1' (by rw [h_i1, h_j1, h]))
                  (fun h => h2v2' (by rw [h_i2, h_j2, h]))
                  (fun h => h12_1 (by rw [h_i1, h_i2, h]))
                  (fun h => h12_2 (by rw [h_i1, h_j2, h]))
                  (fun h => h12_3 (by rw [h_j1, h_i2, h]))
                  (fun h => h12_4 (by rw [h_j1, h_j2, h]))
                  (fun h => h13_1 (by rw [h_i1, h_i3, h]))
                  (fun h => h13_3 (by rw [h_j1, h_i3, h]))
                  (fun h => h23_1 (by rw [h_i2, h_i3, h]))
                  (fun h => h23_3 (by rw [h_j2, h_i3, h]))
                  hP1 hP2 hP3
              | some v3 =>
                rw [h_i1, h_j1] at hP1; rw [h_i2, h_j2] at hP2; rw [h_i3, h_j3] at hP3
                have huv1 : u1 ≠ v1 := fun h => h1v1' (by rw [h_i1, h_j1, h])
                have huv2 : u2 ≠ v2 := fun h => h2v2' (by rw [h_i2, h_j2, h])
                have huv3 : u3 ≠ v3 := fun h => h3v3' (by rw [h_i3, h_j3, h])
                exact hfin_case u1 v1 u2 v2 u3 v3 huv1 huv2 huv3
                  (hcard6_of u1 v1 u2 v2 u3 v3 huv1 huv2 huv3
                    (fun h => h12_1 (by rw [h_i1, h_i2, h]))
                    (fun h => h12_2 (by rw [h_i1, h_j2, h]))
                    (fun h => h12_3 (by rw [h_j1, h_i2, h]))
                    (fun h => h12_4 (by rw [h_j1, h_j2, h]))
                    (fun h => h13_1 (by rw [h_i1, h_i3, h]))
                    (fun h => h13_2 (by rw [h_i1, h_j3, h]))
                    (fun h => h13_3 (by rw [h_j1, h_i3, h]))
                    (fun h => h13_4 (by rw [h_j1, h_j3, h]))
                    (fun h => h23_1 (by rw [h_i2, h_i3, h]))
                    (fun h => h23_2 (by rw [h_i2, h_j3, h]))
                    (fun h => h23_3 (by rw [h_j2, h_i3, h]))
                    (fun h => h23_4 (by rw [h_j2, h_j3, h])))
                  hP1 hP2 hP3

end Theorem4

end InfoTheory.PaperProofs.HigherOrderMds3Bounds

