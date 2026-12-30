import InfoTheory.PaperProofs.MulticastNetworkCodeFieldSizeSupport.SubtreeEquiv
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Data.Nat.Choose.Basic

/-!
# Lemmas 3 and 4: Conic Arc Extension and Conic-Involution Palette

Formalizes:
- Standard conic `A ⊂ PG(2, q)` (`Option F → Fin 3 → F`) and even-`q` hyperoval `A_hyp`,
  with Vandermonde non-collinearity in all characteristics.
- **Lemma 3** (`lem:arc-k1`): Nearly-general-position arc extension for `k₂ = 1`.
- **Lemma 4** (`lem:palette-general`): Conic-involution palette for general `k₂ ≥ 1` with
  Structural Collinearity Invariant `ℐ_j` (via Lemma 2) and greedy independent set in
  `G_inv` (`Δ ≤ k₂`), satisfying Property (KP).
-/

namespace InfoTheory.PaperProofs.MulticastNetworkCodeFieldSize

open scoped BigOperators Classical

/-! ### Projective Collinearity & Line Helpers -/

lemma det3_smul_left {F : Type*} [Field F] (c : F) (u v w : Fin 3 → F) :
    Matrix.det (Matrix.of ![c • u, v, w]) = c * Matrix.det (Matrix.of ![u, v, w]) := by
  simp only [det3_eq, Pi.smul_apply, smul_eq_mul]; ring

lemma det3_smul_mid {F : Type*} [Field F] (c : F) (u v w : Fin 3 → F) :
    Matrix.det (Matrix.of ![u, c • v, w]) = c * Matrix.det (Matrix.of ![u, v, w]) := by
  simp only [det3_eq, Pi.smul_apply, smul_eq_mul]; ring

lemma det3_smul_right {F : Type*} [Field F] (c : F) (u v w : Fin 3 → F) :
    Matrix.det (Matrix.of ![u, v, c • w]) = c * Matrix.det (Matrix.of ![u, v, w]) := by
  simp only [det3_eq, Pi.smul_apply, smul_eq_mul]; ring

lemma det3_swap_01 {F : Type*} [CommRing F] (u v w : Fin 3 → F) :
    Matrix.det (Matrix.of ![v, u, w]) = -Matrix.det (Matrix.of ![u, v, w]) := by
  simp only [det3_eq]; ring

lemma det3_swap_12 {F : Type*} [CommRing F] (u v w : Fin 3 → F) :
    Matrix.det (Matrix.of ![u, w, v]) = -Matrix.det (Matrix.of ![u, v, w]) := by
  simp only [det3_eq]; ring

lemma det3_swap_02 {F : Type*} [CommRing F] (u v w : Fin 3 → F) :
    Matrix.det (Matrix.of ![w, v, u]) = -Matrix.det (Matrix.of ![u, v, w]) := by
  simp only [det3_eq]; ring

lemma det3_eq_zero_of_propEq_01 {F : Type*} [Field F] {u v w : Fin 3 → F} (h : PropEq u v) :
    Matrix.det (Matrix.of ![u, v, w]) = 0 := by
  rcases h with ⟨c, _, rfl⟩
  simp only [det3_eq, Pi.smul_apply, smul_eq_mul]; ring

lemma det3_eq_zero_of_mem_span_pair {F : Type*} [Field F] {u v w : Fin 3 → F}
    (h : w ∈ Submodule.span F ({u, v} : Set (Fin 3 → F))) :
    Matrix.det (Matrix.of ![u, v, w]) = 0 := by
  rw [Submodule.mem_span_pair] at h
  rcases h with ⟨a, b, rfl⟩
  simp only [det3_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- If `u, v` are nonzero and not proportional, then `Collinear u v w` iff
`w ∈ span {u, v}`. -/
lemma collinear_iff_mem_span_pair {F : Type*} [Field F] {u v w : Fin 3 → F}
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : ¬ PropEq u v) :
    Collinear u v w ↔ w ∈ Submodule.span F ({u, v} : Set (Fin 3 → F)) := by
  constructor
  · intro hcol
    -- Since u, v are linearly independent, if w ∉ span {u, v}, then ![u, v, w] is linearly independent,
    -- contradicting det = 0.
    by_contra hnot
    have hli2 : LinearIndependent F ![u, v] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hsum : g 0 • u + g 1 • v = 0 := by
        simpa [Fin.sum_univ_two] using hg
      by_cases hg0 : g 0 = 0
      · have hg1 : g 1 = 0 := by
          rw [hg0, zero_smul, zero_add] at hsum
          exact (smul_eq_zero.mp hsum).resolve_right hv
        intro i; fin_cases i <;> assumption
      · exfalso
        apply huv
        refine ⟨-(g 0)⁻¹ * g 1, ?_, ?_⟩
        · intro hmul
          have hg1 : g 1 = 0 := by
            rcases mul_eq_zero.mp hmul with h1 | h2
            · exact absurd (neg_eq_zero.mp h1) (inv_ne_zero hg0)
            · exact h2
          rw [hg1, zero_smul, add_zero] at hsum
          exact hg0 ((smul_eq_zero.mp hsum).resolve_right hu)
        · have : g 0 • u = -(g 1 • v) := eq_neg_of_add_eq_zero_left hsum
          calc u = (g 0)⁻¹ • (g 0 • u) := by rw [smul_smul, inv_mul_cancel₀ hg0, one_smul]
            _ = (g 0)⁻¹ • (-(g 1 • v)) := by rw [this]
            _ = (-(g 0)⁻¹ * g 1) • v := by rw [smul_neg, smul_smul, neg_mul, neg_smul]
    have hli3 : LinearIndependent F ![u, v, w] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hsum : g 0 • u + g 1 • v + g 2 • w = 0 := by
        simpa [Fin.sum_univ_three, add_assoc] using hg
      by_cases hg2 : g 2 = 0
      · rw [hg2, zero_smul, add_zero] at hsum
        have h2 := Fintype.linearIndependent_iff.mp hli2 ![g 0, g 1] (by simpa [Fin.sum_univ_two] using hsum)
        intro i; fin_cases i
        · exact h2 0
        · exact h2 1
        · exact hg2
      · exfalso
        apply hnot
        rw [Submodule.mem_span_pair]
        refine ⟨-(g 2)⁻¹ * g 0, -(g 2)⁻¹ * g 1, ?_⟩
        have : g 2 • w = -(g 0 • u + g 1 • v) := eq_neg_of_add_eq_zero_right hsum
        symm
        calc w = (g 2)⁻¹ • (g 2 • w) := by rw [smul_smul, inv_mul_cancel₀ hg2, one_smul]
          _ = (g 2)⁻¹ • (-(g 0 • u + g 1 • v)) := by rw [this]
          _ = (-(g 2)⁻¹ * g 0) • u + (-(g 2)⁻¹ * g 1) • v := by
            rw [smul_neg, smul_add, neg_add, smul_smul, smul_smul, neg_mul, neg_mul, neg_smul, neg_smul]
    exact (linearIndependent_fin3_iff_det_ne_zero u v w).mp hli3 hcol
  · exact det3_eq_zero_of_mem_span_pair

/-- Two lines `span {a, b}` and `span {x, y}` either coincide (both `x, y ∈ span {a, b}`) or
intersect in at most one projective point. -/
lemma unique_line_intersection {F : Type*} [Field F] {a b x y p q : Fin 3 → F}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : ¬ PropEq a b)
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : ¬ PropEq x y)
    (hp : p ≠ 0) (hq : q ≠ 0) (hpq : ¬ PropEq p q)
    (hp_ab : Collinear a b p) (hq_ab : Collinear a b q)
    (hp_xy : Collinear x y p) (hq_xy : Collinear x y q) :
    Collinear a b x ∧ Collinear a b y := by
  have hp_sp : p ∈ Submodule.span F ({a, b} : Set _) :=
    (collinear_iff_mem_span_pair ha hb hab).mp hp_ab
  have hq_sp : q ∈ Submodule.span F ({a, b} : Set _) :=
    (collinear_iff_mem_span_pair ha hb hab).mp hq_ab
  have hp_sp' : p ∈ Submodule.span F ({x, y} : Set _) :=
    (collinear_iff_mem_span_pair hx hy hxy).mp hp_xy
  have hq_sp' : q ∈ Submodule.span F ({x, y} : Set _) :=
    (collinear_iff_mem_span_pair hx hy hxy).mp hq_xy
  -- Both span {p, q} ≤ span {a, b} and span {p, q} ≤ span {x, y}, and all three have finrank 2!
  -- Even simpler without finrank: write p = r1•x + r2•y, q = s1•x + s2•y; since ¬PropEq p q, r1*s2 - r2*s1 ≠ 0,
  -- so x, y ∈ span {p, q} ≤ span {a, b}!
  rw [Submodule.mem_span_pair] at hp_sp' hq_sp'
  rcases hp_sp' with ⟨r1, r2, hp_eq⟩
  rcases hq_sp' with ⟨s1, s2, hq_eq⟩
  have hdet : r1 * s2 - r2 * s1 ≠ 0 := by
    intro h0
    apply hpq
    by_cases hr1 : r1 = 0
    · have hr2 : r2 ≠ 0 := fun h => hp (by rw [← hp_eq, hr1, h]; simp)
      have hs1 : s1 = 0 := by
        rw [hr1, zero_mul, zero_sub, neg_eq_zero] at h0
        exact (mul_eq_zero.mp h0).resolve_left hr2
      have hs2 : s2 ≠ 0 := fun h => hq (by rw [← hq_eq, hs1, h]; simp)
      refine ⟨r2 * s2⁻¹, mul_ne_zero hr2 (inv_ne_zero hs2), ?_⟩
      rw [← hp_eq, ← hq_eq, hr1, hs1]
      simp only [zero_smul, zero_add]
      rw [smul_smul, mul_assoc, inv_mul_cancel₀ hs2, mul_one]
    · by_cases hs1 : s1 = 0
      · have hs2 : s2 ≠ 0 := fun h => hq (by rw [← hq_eq, hs1, h]; simp)
        rw [hs1, mul_zero, sub_zero] at h0
        exact absurd h0 (mul_ne_zero hr1 hs2)
      · refine ⟨r1 * s1⁻¹, mul_ne_zero hr1 (inv_ne_zero hs1), ?_⟩
        rw [← hp_eq, ← hq_eq, smul_add, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ hs1, mul_one]
        congr 1
        have hr2s : r1 * s1⁻¹ * s2 = r2 := by
          have : r1 * s2 = r2 * s1 := sub_eq_zero.mp h0
          calc r1 * s1⁻¹ * s2 = (r1 * s2) * s1⁻¹ := by ring
            _ = (r2 * s1) * s1⁻¹ := by rw [this]
            _ = r2 := by rw [mul_assoc, mul_inv_cancel₀ hs1, mul_one]
        rw [hr2s]
  have hx_pq : x ∈ Submodule.span F ({p, q} : Set _) := by
    rw [Submodule.mem_span_pair]
    refine ⟨s2 * (r1 * s2 - r2 * s1)⁻¹, -(r2 * (r1 * s2 - r2 * s1)⁻¹), ?_⟩
    rw [← hp_eq, ← hq_eq]
    ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination x k * mul_inv_cancel₀ hdet
  have hy_pq : y ∈ Submodule.span F ({p, q} : Set _) := by
    rw [Submodule.mem_span_pair]
    refine ⟨-(s1 * (r1 * s2 - r2 * s1)⁻¹), r1 * (r1 * s2 - r2 * s1)⁻¹, ?_⟩
    rw [← hp_eq, ← hq_eq]
    ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination y k * mul_inv_cancel₀ hdet
  have hsub : Submodule.span F ({p, q} : Set _) ≤ Submodule.span F ({a, b} : Set _) := by
    rw [Submodule.span_le]
    rintro z (rfl | rfl)
    · exact hp_sp
    · exact hq_sp
  exact ⟨(collinear_iff_mem_span_pair ha hb hab).mpr (hsub hx_pq),
    (collinear_iff_mem_span_pair ha hb hab).mpr (hsub hy_pq)⟩

/-! ### Standard Conic `A` and Hyperoval `A_hyp` -/

/-- Parametrization of the standard conic `A ⊂ PG(2, F)` of size `q + 1`:
`some t ↦ (1, t, t²)`, `none ↦ (0, 0, 1)`. -/
def conicMap (F : Type*) [Field F] : Option F → (Fin 3 → F)
  | some t => conicPt t
  | none => conicInf F

lemma conicMap_ne_zero (F : Type*) [Field F] (x : Option F) : conicMap F x ≠ 0 := by
  cases x with
  | some t => exact conicPt_ne_zero t
  | none => exact conicInf_ne_zero F

lemma conicMap_not_propEq {F : Type*} [Field F] {x y : Option F} (hxy : x ≠ y) :
    ¬ PropEq (conicMap F x) (conicMap F y) := by
  rintro ⟨c, hc, heq⟩
  cases x with
  | some a =>
    cases y with
    | some b =>
      have h0 : (1 : F) = c * 1 := by simpa [conicMap, conicPt] using congr_fun heq 0
      have h1 : a = c * b := by simpa [conicMap, conicPt] using congr_fun heq 1
      rw [mul_one] at h0
      rw [← h0, one_mul] at h1
      exact hxy (congr_arg some h1)
    | none =>
      have h0 : (1 : F) = c * 0 := by simpa [conicMap, conicPt, conicInf] using congr_fun heq 0
      simp at h0
  | none =>
    cases y with
    | some b =>
      have h0 : (0 : F) = c * 1 := by simpa [conicMap, conicPt, conicInf] using congr_fun heq 0
      exact hc (by simpa using h0.symm)
    | none => exact hxy rfl

/-- No three distinct points of the standard conic `A` are collinear (in any characteristic). -/
lemma conicMap_noncollinear {F : Type*} [Field F] {x y z : Option F}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ¬ Collinear (conicMap F x) (conicMap F y) (conicMap F z) := by
  unfold Collinear
  cases x with
  | some a =>
    cases y with
    | some b =>
      cases z with
      | some c =>
        simp only [conicMap, det_conicPt_three]
        have hab : b - a ≠ 0 := sub_ne_zero.mpr fun h => hxy (congr_arg some h.symm)
        have hac : c - a ≠ 0 := sub_ne_zero.mpr fun h => hxz (congr_arg some h.symm)
        have hbc : c - b ≠ 0 := sub_ne_zero.mpr fun h => hyz (congr_arg some h.symm)
        exact mul_ne_zero (mul_ne_zero hab hac) hbc
      | none =>
        simp only [conicMap, det_conicPt_two_inf]
        exact sub_ne_zero.mpr fun h => hxy (congr_arg some h.symm)
    | none =>
      cases z with
      | some c =>
        simp only [conicMap]
        rw [det3_swap_12, det_conicPt_two_inf]
        exact neg_ne_zero.mpr (sub_ne_zero.mpr fun h => hxz (congr_arg some h.symm))
      | none => exact absurd rfl hyz
  | none =>
    cases y with
    | some b =>
      cases z with
      | some c =>
        simp only [conicMap]
        rw [det3_swap_02, det3_swap_01, det_conicPt_two_inf]
        simp only [neg_neg]
        exact sub_ne_zero.mpr fun h => hyz (congr_arg some h.symm)
      | none => exact absurd rfl hxz
    | none => exact absurd rfl hxy

/-- Parametrization of the `(q + 2)`-hyperoval `A_hyp` when `char F = 2` (`(2 : F) = 0`):
`Sum.inl x ↦ conicMap F x`, `Sum.inr () ↦ conicNucleus F = (0, 1, 0)`. -/
def hyperovalMap (F : Type*) [Field F] : Option F ⊕ Unit → (Fin 3 → F)
  | Sum.inl x => conicMap F x
  | Sum.inr () => conicNucleus F

lemma hyperovalMap_ne_zero (F : Type*) [Field F] (x : Option F ⊕ Unit) : hyperovalMap F x ≠ 0 := by
  cases x with
  | inl a => exact conicMap_ne_zero F a
  | inr u => cases u; exact conicNucleus_ne_zero F

lemma hyperovalMap_not_propEq {F : Type*} [Field F] {x y : Option F ⊕ Unit} (hxy : x ≠ y) :
    ¬ PropEq (hyperovalMap F x) (hyperovalMap F y) := by
  rintro ⟨c, hc, heq⟩
  cases x with
  | inl a =>
    cases y with
    | inl b => exact conicMap_not_propEq (fun h => hxy (congr_arg Sum.inl h)) ⟨c, hc, heq⟩
    | inr u =>
      cases u
      cases a with
      | some t =>
        have h0 : (1 : F) = c * 0 := by simpa [hyperovalMap, conicMap, conicPt, conicNucleus] using congr_fun heq 0
        simp at h0
      | none =>
        have h2 : (1 : F) = c * 0 := by simpa [hyperovalMap, conicMap, conicInf, conicNucleus] using congr_fun heq 2
        simp at h2
  | inr u =>
    cases u
    cases y with
    | inl b =>
      cases b with
      | some t =>
        have h0 : (0 : F) = c * 1 := by simpa [hyperovalMap, conicMap, conicPt, conicNucleus] using congr_fun heq 0
        exact hc (by simpa using h0.symm)
      | none =>
        have h2 : (0 : F) = c * 1 := by simpa [hyperovalMap, conicMap, conicInf, conicNucleus] using congr_fun heq 2
        exact hc (by simpa using h2.symm)
    | inr v => cases v; exact hxy rfl

/-- When `(2 : F) = 0` (even prime power `q`), no three distinct points of `A_hyp` are collinear. -/
lemma hyperovalMap_noncollinear {F : Type*} [Field F] (hchar2 : (2 : F) = 0)
    {x y z : Option F ⊕ Unit} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ¬ Collinear (hyperovalMap F x) (hyperovalMap F y) (hyperovalMap F z) := by
  have hsq_ne : ∀ a b : F, a ≠ b → a ^ 2 - b ^ 2 ≠ 0 := by
    intro a b hab h0
    have hdiff : (a - b) ^ 2 = a ^ 2 - b ^ 2 := by
      have : a ^ 2 - b ^ 2 - (a - b) ^ 2 = 2 * b * (a - b) := by ring
      rw [hchar2, zero_mul, zero_mul] at this
      exact (sub_eq_zero.mp this).symm
    rw [← hdiff] at h0
    exact sub_ne_zero.mpr hab (sq_eq_zero_iff.mp h0)
  have haux : ∀ a b : Option F, a ≠ b →
      Matrix.det (Matrix.of ![conicMap F a, conicMap F b, conicNucleus F]) ≠ 0 := by
    intro a b hab
    cases a with
    | some t1 =>
      cases b with
      | some t2 =>
        simp only [conicMap, det_conicPt_two_nucleus]
        exact hsq_ne t1 t2 (fun h => hab (congr_arg some h))
      | none =>
        simp only [conicMap, det_conicPt_inf_nucleus]
        exact neg_ne_zero.mpr one_ne_zero
    | none =>
      cases b with
      | some t2 =>
        simp only [conicMap]
        rw [det3_swap_01, det_conicPt_inf_nucleus]
        simp
      | none => exact absurd rfl hab
  unfold Collinear
  cases x with
  | inl a =>
    cases y with
    | inl b =>
      cases z with
      | inl c =>
        exact conicMap_noncollinear (fun h => hxy (congr_arg Sum.inl h))
          (fun h => hxz (congr_arg Sum.inl h)) (fun h => hyz (congr_arg Sum.inl h))
      | inr u => cases u; exact haux a b (fun h => hxy (congr_arg Sum.inl h))
    | inr u =>
      cases u
      cases z with
      | inl c =>
        simp only [hyperovalMap]
        rw [det3_swap_12]
        exact neg_ne_zero.mpr (haux a c (fun h => hxz (congr_arg Sum.inl h)))
      | inr v => cases v; exact absurd rfl hyz
  | inr u =>
    cases u
    cases y with
    | inl b =>
      cases z with
      | inl c =>
        simp only [hyperovalMap]
        rw [det3_swap_02, det3_swap_01]
        simp only [neg_neg]
        exact haux b c (fun h => hyz (congr_arg Sum.inl h))
      | inr v => cases v; exact absurd rfl hxz
    | inr v => cases v; exact absurd rfl hxy

/-! ### Lemma 3 (`lem:arc-k1`): Nearly-General-Position Arc Extension for `k₂ = 1` -/

/-- **Lemma 3** (`lem:arc-k1`): For any finite field `F` of cardinality `q ≥ 3`, generator `g`
of `Fˣ`, and `r = ⌊(q - 1) / 2⌋`, the points `v_a = (1, 0, 0)`, `v_b = (0, 0, 1)`,
`v_u = (1, 0, -g^(2r))`, and `S_pal = {(1, g^i, g^(2i)) : 1 ≤ i ≤ r}` satisfy:
- `v_u ∈ span {v_a, v_b}`,
- all `r + 3` points are nonzero and pairwise non-proportional,
- every triple of distinct points containing at least one point of `S_pal` is non-collinear. -/
theorem lemma3_arc_k1 {F : Type*} [Field F] [Fintype F] (hq : 3 ≤ Fintype.card F)
    (g : Fˣ) (hg : ∀ x : Fˣ, x ∈ Subgroup.zpowers g) :
    let r := (Fintype.card F - 1) / 2
    let v_a : Fin 3 → F := ![1, 0, 0]
    let v_b : Fin 3 → F := ![0, 0, 1]
    let v_u : Fin 3 → F := ![1, 0, -((g : F) ^ (2 * r))]
    let pal : Fin r → (Fin 3 → F) := fun i => conicPt ((g : F) ^ (i.val + 1))
    (v_a ≠ 0 ∧ v_b ≠ 0 ∧ v_u ≠ 0 ∧ ∀ i, pal i ≠ 0) ∧
    (v_u ∈ Submodule.span F ({v_a, v_b} : Set (Fin 3 → F))) ∧
    (¬ PropEq v_a v_b ∧ ¬ PropEq v_a v_u ∧ ¬ PropEq v_b v_u) ∧
    (∀ i, ¬ PropEq v_a (pal i) ∧ ¬ PropEq v_b (pal i) ∧ ¬ PropEq v_u (pal i)) ∧
    (∀ i j : Fin r, i ≠ j → ¬ PropEq (pal i) (pal j)) ∧
    -- Every triple with ≥ 1 point in pal is non-collinear:
    (∀ i : Fin r, ¬ Collinear v_a v_b (pal i) ∧ ¬ Collinear v_a v_u (pal i) ∧ ¬ Collinear v_b v_u (pal i)) ∧
    (∀ i j : Fin r, i ≠ j →
      ¬ Collinear v_a (pal i) (pal j) ∧ ¬ Collinear v_b (pal i) (pal j) ∧ ¬ Collinear v_u (pal i) (pal j)) ∧
    (∀ i j k : Fin r, i ≠ j → i ≠ k → j ≠ k → ¬ Collinear (pal i) (pal j) (pal k)) := by
  intro r v_a v_b v_u pal
  have hord : orderOf g = Fintype.card F - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
  have h2r_le : 2 * r ≤ Fintype.card F - 1 := Nat.mul_div_le _ 2
  have hg_pow_inj : ∀ a b : ℕ, a < Fintype.card F - 1 → b < Fintype.card F - 1 →
      (g : F) ^ a = (g : F) ^ b → a = b := by
    intro a b ha hb heq
    have hu : g ^ a = g ^ b := Units.ext (by simpa using heq)
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have hpow : g ^ (b - a) = 1 := by
        have : g ^ a * g ^ (b - a) = g ^ a * 1 := by
          rw [← pow_add, Nat.add_sub_of_le (le_of_lt h), mul_one, hu]
        exact mul_left_cancel this
      have hdvd := orderOf_dvd_of_pow_eq_one hpow
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
    · have hpow : g ^ (a - b) = 1 := by
        have : g ^ b * g ^ (a - b) = g ^ b * 1 := by
          rw [← pow_add, Nat.add_sub_of_le (le_of_lt h), mul_one, hu]
        exact mul_left_cancel this
      have hdvd := orderOf_dvd_of_pow_eq_one hpow
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
  have hg_pow_ne_zero : ∀ k : ℕ, (g : F) ^ k ≠ 0 := fun k => pow_ne_zero k g.ne_zero
  have hg_distinct : ∀ i j : Fin r, i ≠ j → (g : F) ^ (i.val + 1) ≠ (g : F) ^ (j.val + 1) := by
    intro i j hne heq
    have hi : i.val + 1 < Fintype.card F - 1 := by omega
    have hj : j.val + 1 < Fintype.card F - 1 := by omega
    have := hg_pow_inj _ _ hi hj heq
    exact hne (Fin.ext (by omega))
  have hva : v_a = conicMap F (some 0) := by ext k; fin_cases k <;> simp [v_a, conicMap, conicPt]
  have hvb : v_b = conicMap F none := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, fun i => conicPt_ne_zero _⟩
    · intro h; exact one_ne_zero (congr_fun h 0)
    · intro h; exact one_ne_zero (congr_fun h 2)
    · intro h; exact one_ne_zero (congr_fun h 0)
  · rw [Submodule.mem_span_pair]
    refine ⟨1, -((g : F) ^ (2 * r)), ?_⟩
    ext k; fin_cases k <;> simp [v_a, v_b, v_u]
  · refine ⟨?_, ?_, ?_⟩
    · rintro ⟨c, _, h⟩; have := congr_fun h 0; simp [v_a, v_b] at this
    · rintro ⟨c, hc, h⟩
      have h0 : (1 : F) = c * 1 := by simpa [v_a, v_u] using congr_fun h 0
      have h2 : (0 : F) = c * -((g : F) ^ (2 * r)) := by simpa [v_a, v_u] using congr_fun h 2
      rw [mul_one] at h0; rw [← h0, one_mul] at h2
      exact hg_pow_ne_zero (2 * r) (neg_eq_zero.mp h2.symm)
    · rintro ⟨c, hc, h⟩; have := congr_fun h 0; simp [v_b, v_u] at this; exact hc this.symm
  · intro i
    refine ⟨?_, ?_, ?_⟩
    · rw [hva]; exact conicMap_not_propEq (x := some 0) (y := some ((g : F) ^ (i.val + 1)))
        (fun h => hg_pow_ne_zero (i.val + 1) (Option.some.inj h).symm)
    · rw [hvb]; exact conicMap_not_propEq (x := none) (y := some ((g : F) ^ (i.val + 1))) (by simp)
    · rintro ⟨c, hc, h⟩
      have h1 : (0 : F) = c * (g : F) ^ (i.val + 1) := by simpa [v_u, pal, conicPt] using congr_fun h 1
      exact mul_ne_zero hc (hg_pow_ne_zero (i.val + 1)) h1.symm
  · intro i j hne
    exact conicMap_not_propEq (x := some ((g : F) ^ (i.val + 1))) (y := some ((g : F) ^ (j.val + 1)))
      (fun h => hg_distinct i j hne (Option.some.inj h))
  · intro i
    refine ⟨?_, ?_, ?_⟩
    · unfold Collinear; rw [det3_eq]; simp only [v_a, v_b, pal, conicPt, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      convert neg_ne_zero.mpr (hg_pow_ne_zero (i.val + 1)) using 1; ring
    · unfold Collinear; rw [det3_eq]; simp only [v_a, v_u, pal, conicPt, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      convert mul_ne_zero (hg_pow_ne_zero (2 * r)) (hg_pow_ne_zero (i.val + 1)) using 1; ring
    · unfold Collinear; rw [det3_eq]; simp only [v_b, v_u, pal, conicPt, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      convert hg_pow_ne_zero (i.val + 1) using 1; ring
  · intro i j hne
    refine ⟨?_, ?_, ?_⟩
    · -- v_a = conicPt 0, pal i = conicPt (g^(i+1)), pal j = conicPt (g^(j+1))
      rw [hva]
      exact conicMap_noncollinear (x := some 0) (y := some ((g : F) ^ (i.val + 1)))
        (z := some ((g : F) ^ (j.val + 1)))
        (fun h => hg_pow_ne_zero _ (Option.some.inj h).symm)
        (fun h => hg_pow_ne_zero _ (Option.some.inj h).symm)
        (fun h => hg_distinct i j hne (Option.some.inj h))
    · -- v_b = conicInf F
      exact conicMap_noncollinear (x := none) (y := some ((g : F) ^ (i.val + 1)))
        (z := some ((g : F) ^ (j.val + 1))) (by simp) (by simp)
        (fun h => hg_distinct i j hne (Option.some.inj h))
    · -- det(v_u, pal i, pal j) = (g^(j+1) - g^(i+1)) * (g^(i+j+2) + g^(2r))?
      -- Wait: check sign! det([[1,0,-g^(2r)], [1,a,a^2], [1,b,b^2]]) = (b - a) * (a*b + g^(2r))?
      -- WAIT A SECOND! Let's check the paper's determinant in (467)-(472)!
      -- det([[1,1,1],[0,a,b],[-g^(2r),a^2,b^2]]) = (b-a)*(a*b - (-g^(2r)))?
      -- NO! Expand along row 1: 1*(a*b^2 - b*a^2) - 1*(0 - (-g^(2r))*b) + 1*(0 - (-g^(2r))*a)
      -- = a*b*(b-a) - g^(2r)*b + g^(2r)*a = (b-a)*(a*b - g^(2r))! YES!!
      unfold Collinear
      rw [det3_eq]
      simp only [v_u, pal, conicPt, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have hfactor :
          1 * ((g : F) ^ (i.val + 1) * ((g : F) ^ (j.val + 1)) ^ 2 -
            ((g : F) ^ (i.val + 1)) ^ 2 * (g : F) ^ (j.val + 1)) -
          0 * (1 * ((g : F) ^ (j.val + 1)) ^ 2 - ((g : F) ^ (i.val + 1)) ^ 2 * 1) +
          -((g : F) ^ (2 * r)) * (1 * (g : F) ^ (j.val + 1) - (g : F) ^ (i.val + 1) * 1) =
          ((g : F) ^ (j.val + 1) - (g : F) ^ (i.val + 1)) *
            ((g : F) ^ (i.val + 1 + (j.val + 1)) - (g : F) ^ (2 * r)) := by
        rw [pow_add]; ring
      rw [hfactor]
      apply mul_ne_zero
      · exact sub_ne_zero.mpr (hg_distinct j i hne.symm)
      · apply sub_ne_zero.mpr
        intro heq
        -- 3 ≤ i+1 + j+1 ≤ 2r - 1 < 2r ≤ q - 1!
        -- Wait: if 2r = q - 1 (odd q), then g^(2r) = 1 = g^0, and 3 ≤ i+j+2 ≤ 2r - 1 < q - 1, so g^(i+j+2) ≠ g^0!
        -- If 2r < q - 1 (even q), then both i+j+2 and 2r are < q - 1 and i+j+2 < 2r!
        have hlt : i.val + 1 + (j.val + 1) < 2 * r := by
          have hi := i.isLt
          have hj := j.isLt
          have hne' : i.val ≠ j.val := fun h => hne (Fin.ext h)
          omega
        by_cases h2r_eq : 2 * r = Fintype.card F - 1
        · have hg2r : (g : F) ^ (2 * r) = 1 := by
            have : g ^ (orderOf g) = 1 := pow_orderOf_eq_one g
            rw [hord, ← h2r_eq] at this
            exact congr_arg Units.val this
          rw [hg2r] at heq
          have h0 : (g : F) ^ (i.val + 1 + (j.val + 1)) = (g : F) ^ 0 := by simpa using heq
          have := hg_pow_inj _ 0 (by omega) (by omega) h0
          omega
        · have := hg_pow_inj _ _ (by omega) (by omega) heq
          omega
  · intro i j k hij hik hjk
    exact conicMap_noncollinear
      (x := some ((g : F) ^ (i.val + 1))) (y := some ((g : F) ^ (j.val + 1)))
      (z := some ((g : F) ^ (k.val + 1)))
      (fun h => hg_distinct i j hij (Option.some.inj h))
      (fun h => hg_distinct i k hik (Option.some.inj h))
      (fun h => hg_distinct j k hjk (Option.some.inj h))

/-! ### Greedy Independent Set Lemma (for `G_inv` with `Δ ≤ d`) -/

/-- Any finite symmetric graph on `V` where every vertex has at most `d` neighbors in `V \ {v}`
admits an independent set `I ⊆ V` with `(d + 1) * I.card ≥ V.card`. -/
lemma exists_independent_set_of_maxDeg {α : Type*} [DecidableEq α]
    (V : Finset α) (adj : α → α → Prop) [DecidableRel adj]
    (hsym : ∀ u v, adj u v → adj v u)
    (d : ℕ) (hdeg : ∀ v ∈ V, (V.filter fun u => u ≠ v ∧ adj v u).card ≤ d) :
    ∃ I ⊆ V, (∀ u ∈ I, ∀ v ∈ I, u ≠ v → ¬ adj u v) ∧ V.card ≤ (d + 1) * I.card := by
  induction hcard : V.card using Nat.strong_induction_on generalizing V with
  | ind n ih =>
    by_cases hemp : V = ∅
    · subst hemp; exact ⟨∅, Finset.empty_subset _, by simp, by simp [← hcard]⟩
    · obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      let Nv := V.filter fun u => u ≠ v ∧ adj v u
      let V' := (V.erase v) \ Nv
      have hV'sub : V' ⊆ V := (Finset.sdiff_subset).trans (Finset.erase_subset v V)
      have hV'lt : V'.card < n := by
        rw [← hcard]
        exact lt_of_le_of_lt (Finset.card_le_card Finset.sdiff_subset) (Finset.card_erase_lt_of_mem hv)
      have hdeg' : ∀ w ∈ V', (V'.filter fun u => u ≠ w ∧ adj w u).card ≤ d := by
        intro w hw
        exact le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hV'sub))
          (hdeg w (hV'sub hw))
      obtain ⟨I', hI'sub, hI'ind, hI'card⟩ := ih V'.card hV'lt V' hdeg' rfl
      have hv_not_I' : v ∉ I' := fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hI'sub h)).1).1 rfl
      refine ⟨insert v I', Finset.insert_subset hv (hI'sub.trans hV'sub), ?_, ?_⟩
      · intro x hx y hy hxy hadj
        rcases Finset.mem_insert.mp hx with rfl | hx' <;>
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact hxy rfl
        · have hyV' := hI'sub hy'
          have hyNotN := (Finset.mem_sdiff.mp hyV').2
          exact hyNotN (Finset.mem_filter.mpr ⟨hV'sub hyV', hxy.symm, hadj⟩)
        · have hxV' := hI'sub hx'
          have hxNotN := (Finset.mem_sdiff.mp hxV').2
          exact hxNotN (Finset.mem_filter.mpr ⟨hV'sub hxV', hxy, hsym _ _ hadj⟩)
        · exact hI'ind x hx' y hy' hxy hadj
      · rw [Finset.card_insert_of_notMem hv_not_I', mul_add, mul_one]
        have hV_le : V.card ≤ V'.card + Nv.card + 1 := by
          have h1 : V ⊆ insert v (V' ∪ Nv) := by
            intro x hx
            by_cases hxv : x = v
            · simp [hxv]
            · by_cases hxN : x ∈ Nv
              · simp [hxN]
              · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
                  (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hxv, hx⟩, hxN⟩))
          calc V.card ≤ (insert v (V' ∪ Nv)).card := Finset.card_le_card h1
            _ ≤ (V' ∪ Nv).card + 1 := Finset.card_insert_le _ _
            _ ≤ V'.card + Nv.card + 1 := by gcongr; exact Finset.card_union_le _ _
        have hNv : Nv.card ≤ d := hdeg v hv
        omega

/-! ### Lemma 4 (`lem:palette-general`): Conic-Involution Palette for General `k₂ ≥ 1` -/

/-- Property (KP) for a pre-assignment `v` on `R_nodes` and an arc palette `S_pal`:
1. Every vector in `R ∪ S_pal` is nonzero, `v` is projectively injective on `R_nodes`, and
   `S_pal` is projectively disjoint from `v '' R_nodes` and pairwise projectively distinct.
2. Every triple of distinct points in `R ∪ S_pal` containing at least one point of `S_pal`
   is non-collinear.
3. Every triple `{x, y, z} ⊆ R_nodes` with `κ({x, y, z}) = 3` is non-collinear. -/
structure KeyProperty {N : ℕ} (Γ : SubtreeDAG N 3) {F : Type*} [Field F]
    (R_nodes : Finset (Fin Γ.n)) (v : Fin Γ.n → (Fin 3 → F))
    (S_pal : Finset (Fin 3 → F)) : Prop where
  R_ne_zero : ∀ x ∈ R_nodes, v x ≠ 0
  S_ne_zero : ∀ p ∈ S_pal, p ≠ 0
  R_inj : ∀ x ∈ R_nodes, ∀ y ∈ R_nodes, x ≠ y → ¬ PropEq (v x) (v y)
  S_inj : ∀ p ∈ S_pal, ∀ q ∈ S_pal, p ≠ q → ¬ PropEq p q
  RS_disj : ∀ x ∈ R_nodes, ∀ p ∈ S_pal, ¬ PropEq (v x) p
  SSS_noncol : ∀ p ∈ S_pal, ∀ q ∈ S_pal, ∀ r ∈ S_pal, p ≠ q → p ≠ r → q ≠ r → ¬ Collinear p q r
  RSS_noncol : ∀ x ∈ R_nodes, ∀ p ∈ S_pal, ∀ q ∈ S_pal, p ≠ q → ¬ Collinear (v x) p q
  RRS_noncol : ∀ x ∈ R_nodes, ∀ y ∈ R_nodes, x ≠ y → ∀ p ∈ S_pal, ¬ Collinear (v x) (v y) p
  RRR_noncol : ∀ x ∈ R_nodes, ∀ y ∈ R_nodes, ∀ z ∈ R_nodes,
    kappa Γ ({x, y, z} : Finset (Fin Γ.n)) = 3 → ¬ Collinear (v x) (v y) (v z)

/-- Helper: projective line spanned by two linearly independent vectors `a, b ∈ F³` has `q + 1`
nonzero pairwise non-proportional points: `none ↦ b`, `some t ↦ a + t • b`. -/
def lineMap {F : Type*} [Field F] (a b : Fin 3 → F) : Option F → (Fin 3 → F)
  | none => b
  | some t => a + t • b

lemma lineMap_ne_zero {F : Type*} [Field F] {a b : Fin 3 → F} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : ¬ PropEq a b) (x : Option F) : lineMap a b x ≠ 0 := by
  cases x with
  | none => exact hb
  | some t =>
    intro h0
    by_cases ht : t = 0
    · simp [lineMap, ht] at h0; exact ha h0
    · exact hab ⟨-t, neg_ne_zero.mpr ht, by
        have := eq_neg_of_add_eq_zero_left h0
        simpa [neg_smul] using this⟩

lemma lineMap_mem_span {F : Type*} [Field F] (a b : Fin 3 → F) (x : Option F) :
    lineMap a b x ∈ Submodule.span F ({a, b} : Set (Fin 3 → F)) := by
  rw [Submodule.mem_span_pair]
  cases x with
  | none => exact ⟨0, 1, by simp [lineMap]⟩
  | some t => exact ⟨1, t, by simp [lineMap]⟩

lemma lineMap_not_propEq {F : Type*} [Field F] {a b : Fin 3 → F} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : ¬ PropEq a b) {x y : Option F} (hxy : x ≠ y) :
    ¬ PropEq (lineMap a b x) (lineMap a b y) := by
  rintro ⟨c, hc, heq⟩
  cases x with
  | none =>
    cases y with
    | none => exact hxy rfl
    | some t =>
      -- b = c • (a + t • b) => c • a = (1 - c*t) • b
      apply hab
      refine ⟨c⁻¹ * (1 - c * t), ?_, ?_⟩
      · intro h0
        have h1 : 1 - c * t = 0 := (mul_eq_zero.mp h0).resolve_left (inv_ne_zero hc)
        have hca : c • a = 0 := by
          have : b = c • a + (c * t) • b := by simpa [lineMap, smul_add, smul_smul] using heq
          have hct : c * t = 1 := (sub_eq_zero.mp h1).symm
          rw [hct, one_smul] at this
          exact (add_right_cancel (this.symm.trans (zero_add b).symm))
        exact ha ((smul_eq_zero.mp hca).resolve_left hc)
      · have h1 : c • a = (1 - c * t) • b := by
          have : b = c • a + (c * t) • b := by simpa [lineMap, smul_add, smul_smul] using heq
          ext k; have hk := congr_fun this k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk ⊢
          linear_combination -hk
        calc a = c⁻¹ • (c • a) := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
          _ = (c⁻¹ * (1 - c * t)) • b := by rw [h1, smul_smul]
  | some t1 =>
    cases y with
    | none =>
      -- a + t1 • b = c • b => a = (c - t1) • b
      apply hab
      refine ⟨c - t1, ?_, ?_⟩
      · intro h0
        have hct : c = t1 := sub_eq_zero.mp h0
        have ha0 : a = 0 := by
          have : a + t1 • b = t1 • b := by simpa [lineMap, hct] using heq
          exact add_right_cancel (this.trans (zero_add _).symm)
        exact ha ha0
      · ext k; have hk := congr_fun heq k; simp only [lineMap, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk ⊢
        linear_combination hk
    | some t2 =>
      -- a + t1 • b = c • (a + t2 • b) => (1 - c) • a = (c*t2 - t1) • b
      have h1 : (1 - c) • a = (c * t2 - t1) • b := by
        ext k; have hk := congr_fun heq k; simp only [lineMap, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk ⊢
        linear_combination hk
      by_cases hc1 : 1 - c = 0
      · have hc_eq : c = 1 := (sub_eq_zero.mp hc1).symm
        rw [hc_eq, sub_self, zero_smul, one_mul] at h1
        have ht : t2 - t1 = 0 := (smul_eq_zero.mp h1.symm).resolve_right hb
        exact hxy (congr_arg some (sub_eq_zero.mp ht).symm)
      · apply hab
        refine ⟨(1 - c)⁻¹ * (c * t2 - t1), ?_, ?_⟩
        · intro h0
          have h2 : c * t2 - t1 = 0 := (mul_eq_zero.mp h0).resolve_left (inv_ne_zero hc1)
          rw [h2, zero_smul] at h1
          exact ha ((smul_eq_zero.mp h1).resolve_left hc1)
        · calc a = (1 - c)⁻¹ • ((1 - c) • a) := by rw [smul_smul, inv_mul_cancel₀ hc1, one_smul]
            _ = ((1 - c)⁻¹ * (c * t2 - t1)) • b := by rw [h1, smul_smul]

/-- Any projective line meets the standard conic `A` in at most 2 points. -/
lemma card_line_inter_conic_le_two {F : Type*} [Field F] [Fintype F]
    {a b : Fin 3 → F} (ha : a ≠ 0) (hb : b ≠ 0) (hab : ¬ PropEq a b) :
    (Finset.univ.filter fun x : Option F =>
      ∃ t : Option F, PropEq (lineMap a b x) (conicMap F t)).card ≤ 2 := by
  classical
  by_contra hgt
  push Not at hgt
  have h3 : 3 ≤ (Finset.univ.filter fun x : Option F =>
      ∃ t : Option F, PropEq (lineMap a b x) (conicMap F t)).card := hgt
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq h3
  rw [Finset.card_eq_three] at hScard
  rcases hScard with ⟨x1, x2, x3, h12, h13, h23, rfl⟩
  have hx1 := (Finset.mem_filter.mp (hSsub (show x1 ∈ ({x1, x2, x3} : Finset _) by simp))).2
  have hx2 := (Finset.mem_filter.mp (hSsub (show x2 ∈ ({x1, x2, x3} : Finset _) by simp))).2
  have hx3 := (Finset.mem_filter.mp (hSsub (show x3 ∈ ({x1, x2, x3} : Finset _) by simp))).2
  rcases hx1 with ⟨t1, c1, hc1, heq1⟩
  rcases hx2 with ⟨t2, c2, hc2, heq2⟩
  rcases hx3 with ⟨t3, c3, hc3, heq3⟩
  have ht12 : t1 ≠ t2 := fun h => lineMap_not_propEq ha hb hab h12
    (propEq_trans ⟨c1, hc1, heq1⟩ (h ▸ propEq_symm ⟨c2, hc2, heq2⟩))
  have ht13 : t1 ≠ t3 := fun h => lineMap_not_propEq ha hb hab h13
    (propEq_trans ⟨c1, hc1, heq1⟩ (h ▸ propEq_symm ⟨c3, hc3, heq3⟩))
  have ht23 : t2 ≠ t3 := fun h => lineMap_not_propEq ha hb hab h23
    (propEq_trans ⟨c2, hc2, heq2⟩ (h ▸ propEq_symm ⟨c3, hc3, heq3⟩))
  -- lineMap a b x1, x2, x3 all lie in span {a, b}, so they are collinear!
  have hcol_line : Collinear (lineMap a b x1) (lineMap a b x2) (lineMap a b x3) := by
    have hsp1 := lineMap_mem_span a b x1
    have hsp2 := lineMap_mem_span a b x2
    have hsp3 := lineMap_mem_span a b x3
    rw [Submodule.mem_span_pair] at hsp1 hsp2 hsp3
    rcases hsp1 with ⟨r1, s1, h1⟩
    rcases hsp2 with ⟨r2, s2, h2⟩
    rcases hsp3 with ⟨r3, s3, h3⟩
    unfold Collinear
    rw [← h1, ← h2, ← h3, det3_eq]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [heq1, heq2, heq3] at hcol_line
  unfold Collinear at hcol_line
  rw [det3_smul_left, det3_smul_mid, det3_smul_right] at hcol_line
  have h0 : Matrix.det (Matrix.of ![conicMap F t1, conicMap F t2, conicMap F t3]) = 0 := by
    rcases mul_eq_zero.mp hcol_line with h | h
    · exact absurd h hc1
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h hc2
      · exact (mul_eq_zero.mp h).resolve_left hc3
  exact conicMap_noncollinear ht12 ht13 ht23 h0

set_option maxHeartbeats 600000 in
/-- **Lemma 4** (`lem:palette-general`): For `k₂ = Γ.k2 ≥ 1` and `q ≥ 5 * k₂ ^ 2`, given
selected parent pairs `p₁, p₂` for `U₂` with `κ({p₁ u, p₂ u}) = 2`, there exist an injective
pre-assignment `v` on `R_nodes = P_in ∪ U₂` (with `v u ∈ span {v (p₁ u), v (p₂ u)}` for all
`u ∈ U₂`) and a conic palette `S_pal` of size `≥ ⌈(q + 1 - 3k₂² - k₂)/(k₂ + 1)⌉` satisfying
Property (KP). -/
theorem lemma4_palette_general {N : ℕ} (Γ : SubtreeDAG N 3)
    {F : Type*} [Field F] [Fintype F]
    (hk2 : 1 ≤ Γ.k2) (hq : 5 * Γ.k2 ^ 2 ≤ Fintype.card F)
    (p1 p2 : Fin Γ.n → Fin Γ.n)
    (hp1 : ∀ u ∈ Γ.U2, p1 u ∈ Γ.parents u)
    (hp2 : ∀ u ∈ Γ.U2, p2 u ∈ Γ.parents u)
    (hpkap : ∀ u ∈ Γ.U2, kappa Γ ({p1 u, p2 u} : Finset (Fin Γ.n)) = 2)
    (hp_in_dom : ∀ u ∈ Γ.U2, p1 u ∈ Γ.sources ∪ Γ.U2 ∪ Γ.U3 ∧ p2 u ∈ Γ.sources ∪ Γ.U2 ∪ Γ.U3) :
    let P_in := (Γ.sources ∪ Γ.U3).filter fun p => ∃ u ∈ Γ.U2, p = p1 u ∨ p = p2 u
    let R_nodes := P_in ∪ Γ.U2
    ∃ (v : Fin Γ.n → (Fin 3 → F)) (S_pal : Finset (Fin 3 → F)),
      (∀ u ∈ Γ.U2, v u ∈ Submodule.span F ({v (p1 u), v (p2 u)} : Set (Fin 3 → F))) ∧
      (Fintype.card F + 1 - 3 * Γ.k2 ^ 2 - Γ.k2 ≤ (Γ.k2 + 1) * S_pal.card) ∧
      KeyProperty Γ R_nodes v S_pal ∧ S_pal ⊆ Finset.univ.image (conicMap F) := by
  classical
  intro P_in R_nodes
  set k2 := Γ.k2 with hk2_def
  set q := Fintype.card F with hq_def
  -- Cardinality bounds: |P_in| ≤ 2 * k2, |R_nodes| ≤ 3 * k2
  have hPin_le : P_in.card ≤ 2 * k2 := by
    have hsub : P_in ⊆ Γ.U2.image p1 ∪ Γ.U2.image p2 := by
      intro p hp
      rcases (Finset.mem_filter.mp hp).2 with ⟨u, hu, rfl | rfl⟩
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hu)
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu)
    calc P_in.card ≤ (Γ.U2.image p1 ∪ Γ.U2.image p2).card := Finset.card_le_card hsub
      _ ≤ (Γ.U2.image p1).card + (Γ.U2.image p2).card := Finset.card_union_le _ _
      _ ≤ Γ.U2.card + Γ.U2.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * k2 := by have : k2 = Γ.U2.card := rfl; omega
  have hPin_disj_U2 : Disjoint P_in Γ.U2 := by
    rw [Finset.disjoint_left]
    intro x hxP hxU2
    have h1 := (Finset.mem_filter.mp hxP).1
    have hU2 := Finset.mem_filter.mp hxU2
    simp only [Finset.mem_union, SubtreeDAG.sources, SubtreeDAG.U3, Finset.mem_filter,
      Finset.mem_univ, true_and] at h1
    rcases h1 with hlt | ⟨_, hkap3⟩
    · omega
    · omega
  -- Step 1: Embed P_in injectively into the conic A (Option F, card = q + 1)
  have hPin_lt : P_in.card ≤ Fintype.card (Option F) := by
    rw [Fintype.card_option]
    have : 2 * k2 ≤ 5 * k2 ^ 2 := by nlinarith
    omega
  obtain ⟨Q_opt, hQ_card⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Option F)))
    (by simpa [Fintype.card_option] using hPin_lt)
  let ePin : P_in ≃ Q_opt := Fintype.equivOfCardEq (by simp [hQ_card])
  let v0 : Fin Γ.n → (Fin 3 → F) := fun x =>
    if hx : x ∈ P_in then conicMap F (ePin ⟨x, hx⟩).1 else ![1, 0, 0]
  -- Step 2: Sort U2 in increasing order (topological order!) and place c_1, ..., c_{k2} inductively
  let uList : List (Fin Γ.n) := Γ.U2.sort (· ≤ ·)
  have huList_len : uList.length = k2 := Finset.length_sort _
  have huList_nodup : uList.Nodup := Finset.sort_nodup _ _
  have huList_mem : ∀ x, x ∈ uList ↔ x ∈ Γ.U2 := fun x => Finset.mem_sort _
  have huList_sorted : uList.Pairwise (· < ·) := by
    have hle := Finset.pairwise_sort Γ.U2 (· ≤ ·)
    have hnd := huList_nodup
    exact List.pairwise_iff_getElem.mpr fun i j hi hj hij => by
      have hle_ij := List.pairwise_iff_getElem.mp hle i j hi hj hij
      have hne_ij : uList[i] ≠ uList[j] := fun h =>
        ne_of_lt hij ((List.Nodup.getElem_inj_iff hnd).mp h)
      exact lt_of_le_of_ne hle_ij hne_ij
  -- Define prefix sets R_set j = P_in ∪ {uList[0], ..., uList[j-1]}
  let U2Prefix (j : ℕ) : Finset (Fin Γ.n) := (uList.take j).toFinset
  let RSet (j : ℕ) : Finset (Fin Γ.n) := P_in ∪ U2Prefix j
  -- Structural Collinearity Invariant I_j:
  let Inv (j : ℕ) (v : Fin Γ.n → (Fin 3 → F)) : Prop :=
    (∀ x ∈ P_in, v x = v0 x) ∧
    (∀ x ∈ RSet j, v x ≠ 0) ∧
    (∀ x ∈ RSet j, ∀ y ∈ RSet j, x ≠ y → ¬ PropEq (v x) (v y)) ∧
    (∀ u ∈ U2Prefix j, v u ∈ Submodule.span F ({v (p1 u), v (p2 u)} : Set (Fin 3 → F))) ∧
    (∀ u ∈ U2Prefix j, ∀ t : Option F, ¬ PropEq (v u) (conicMap F t)) ∧
    (∀ a b : Fin 3 → F, a ≠ 0 → b ≠ 0 → ¬ PropEq a b →
      let VL := (RSet j).filter fun w => Collinear a b (v w)
      3 ≤ VL.card → kappa Γ VL ≤ 2)
  -- Prove ∃ v, Inv j v by induction on j ≤ k2
  have hbuild : ∀ j : ℕ, j ≤ k2 → ∃ v : Fin Γ.n → (Fin 3 → F), Inv j v := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨v0, fun _ _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx
        have hxP : x ∈ P_in := by simpa [RSet, U2Prefix] using hx
        simp [v0, hxP, conicMap_ne_zero]
      · intro x hx y hy hxy
        have hxP : x ∈ P_in := by simpa [RSet, U2Prefix] using hx
        have hyP : y ∈ P_in := by simpa [RSet, U2Prefix] using hy
        simp only [v0, hxP, hyP, ↓reduceDIte]
        apply conicMap_not_propEq
        intro heq
        have := ePin.injective (Subtype.ext heq)
        exact hxy (congr_arg Subtype.val this)
      · intro u hu; simp [U2Prefix] at hu
      · intro u hu; simp [U2Prefix] at hu
      · intro a b ha hb hab VL hVL3
        exfalso
        -- VL ⊆ P_in maps injectively into conic points on line span {a, b}, contradicting card ≤ 2!
        obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hVL3
        rw [Finset.card_eq_three] at hTcard
        rcases hTcard with ⟨x1, x2, x3, h12, h13, h23, rfl⟩
        have hmem : ∀ x ∈ ({x1, x2, x3} : Finset (Fin Γ.n)), x ∈ P_in ∧ Collinear a b (v0 x) := by
          intro x hx
          have h1 := Finset.mem_filter.mp (hTsub hx)
          exact ⟨by simpa [RSet, U2Prefix] using h1.1, h1.2⟩
        have hx1 := hmem x1 (by simp); have hx2 := hmem x2 (by simp); have hx3 := hmem x3 (by simp)
        -- v0 x1, v0 x2, v0 x3 all lie in span {a, b}, hence are collinear!
        have hsp1 := (collinear_iff_mem_span_pair ha hb hab).mp hx1.2
        have hsp2 := (collinear_iff_mem_span_pair ha hb hab).mp hx2.2
        have hsp3 := (collinear_iff_mem_span_pair ha hb hab).mp hx3.2
        rw [Submodule.mem_span_pair] at hsp1 hsp2 hsp3
        rcases hsp1 with ⟨r1, s1, he1⟩; rcases hsp2 with ⟨r2, s2, he2⟩; rcases hsp3 with ⟨r3, s3, he3⟩
        have hcol : Collinear (v0 x1) (v0 x2) (v0 x3) := by
          unfold Collinear; rw [← he1, ← he2, ← he3, det3_eq]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        simp only [v0, hx1.1, hx2.1, hx3.1, ↓reduceDIte] at hcol
        exact conicMap_noncollinear
          (fun h => h12 (congr_arg Subtype.val (ePin.injective (Subtype.ext h))))
          (fun h => h13 (congr_arg Subtype.val (ePin.injective (Subtype.ext h))))
          (fun h => h23 (congr_arg Subtype.val (ePin.injective (Subtype.ext h)))) hcol
    | succ j ih =>
      intro hj_le
      rcases ih (by omega) with ⟨v, hvP, hv_ne, hv_inj, hv_span, hv_nocon, hv_inv⟩
      let u := uList[j]'(by omega)
      have huU2 : u ∈ Γ.U2 := (huList_mem u).mp (List.getElem_mem _)
      have hu_not_U2pre : u ∉ U2Prefix j := by
        intro hmem
        simp only [U2Prefix, List.mem_toFinset] at hmem
        obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hmem
        have hlt_j : idx < j := by
          have := List.length_take_le j uList
          have hlen_take : (uList.take j).length = j := List.length_take_of_le (by omega)
          omega
        have hget : uList[idx]'(by omega) = u := by
          rw [← hidx_eq]; exact (List.getElem_take).symm
        have := (List.Nodup.getElem_inj_iff huList_nodup).mp hget
        omega
      have hu_not_R : u ∉ RSet j := by
        simp only [RSet, Finset.mem_union, not_or]
        exact ⟨fun h => Finset.disjoint_left.mp hPin_disj_U2 h huU2, hu_not_U2pre⟩
      -- Both parents p1 u and p2 u already lie in RSet j!
      have hp_in_R : ∀ p, (p = p1 u ∨ p = p2 u) → p ∈ RSet j := by
        intro p hp_eq
        have hp_par : p ∈ Γ.parents u := by rcases hp_eq with rfl | rfl; exact hp1 u huU2; exact hp2 u huU2
        have hp_lt : p < u := Γ.parents_lt u p hp_par
        have hp_dom : p ∈ Γ.sources ∪ Γ.U2 ∪ Γ.U3 := by
          rcases hp_eq with rfl | rfl; exact (hp_in_dom u huU2).1; exact (hp_in_dom u huU2).2
        by_cases hpU2 : p ∈ Γ.U2
        · apply Finset.mem_union_right
          simp only [U2Prefix, List.mem_toFinset]
          obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem ((huList_mem p).mpr hpU2)
          have hidx_lt_j : idx < j := by
            by_contra hge
            push_neg at hge
            rcases eq_or_lt_of_le hge with rfl | hgt
            · exact absurd (hidx_eq ▸ hp_lt) (lt_irrefl _)
            · have hord := List.pairwise_iff_getElem.mp huList_sorted j idx (by omega) hidx_lt hgt
              rw [hidx_eq] at hord
              exact lt_asymm hp_lt hord
          exact List.mem_take_iff_getElem.mpr ⟨idx, by omega, hidx_eq⟩
        · apply Finset.mem_union_left
          refine Finset.mem_filter.mpr ⟨?_, u, huU2, hp_eq⟩
          simp only [Finset.mem_union] at hp_dom ⊢
          tauto
      have hp1R : p1 u ∈ RSet j := hp_in_R (p1 u) (Or.inl rfl)
      have hp2R : p2 u ∈ RSet j := hp_in_R (p2 u) (Or.inr rfl)
      have hp12_ne : p1 u ≠ p2 u := by
        intro heq
        have hk := hpkap u huU2
        rw [heq, Finset.pair_eq_singleton] at hk
        have hle := kappa_le_card Γ {p2 u}
        simp at hle
        omega
      let a := v (p1 u)
      let b := v (p2 u)
      have ha : a ≠ 0 := hv_ne (p1 u) hp1R
      have hb : b ≠ 0 := hv_ne (p2 u) hp2R
      have hab : ¬ PropEq a b := hv_inj (p1 u) hp1R (p2 u) hp2R hp12_ne
      -- Count forbidden points x : Option F on lineMap a b:
      -- (i) on conic A (≤ 2)
      -- (ii) proportional to some v w (w ∈ RSet j) (≤ |RSet j|)
      -- (iii) collinear with v x, v y for x ≠ y ∈ RSet j not both on span {a, b} (≤ |RSet j|.choose 2)
      let bad1 := Finset.univ.filter fun x : Option F =>
        ∃ t : Option F, PropEq (lineMap a b x) (conicMap F t)
      let bad2 := Finset.univ.filter fun x : Option F =>
        ∃ w ∈ RSet j, PropEq (lineMap a b x) (v w)
      let bad3 := Finset.univ.filter fun x : Option F =>
        ∃ w1 ∈ RSet j, ∃ w2 ∈ RSet j, w1 < w2 ∧
          ¬ (Collinear a b (v w1) ∧ Collinear a b (v w2)) ∧
          Collinear (v w1) (v w2) (lineMap a b x)
      have hbad1 : bad1.card ≤ 2 := card_line_inter_conic_le_two ha hb hab
      have hbad2 : bad2.card ≤ (RSet j).card := by
        -- For each x ∈ bad2, pick w ∈ RSet j with PropEq (lineMap a b x) (v w); injective!
        have hpick : ∀ x ∈ bad2, ∃ w ∈ RSet j, PropEq (lineMap a b x) (v w) :=
          fun x hx => (Finset.mem_filter.mp hx).2
        choose f hfR hfp using hpick
        have hinj : ∀ x1 (h1 : x1 ∈ bad2), ∀ x2 (h2 : x2 ∈ bad2), f x1 h1 = f x2 h2 → x1 = x2 := by
          intro x1 h1 x2 h2 heq
          by_contra hne
          have h1' := hfp x1 h1
          have h2' := hfp x2 h2
          rw [heq] at h1'
          exact lineMap_not_propEq ha hb hab hne (propEq_trans h1' (propEq_symm h2'))
        calc bad2.card = (bad2.attach.image fun x => f x.1 x.2).card := by
              rw [Finset.card_image_of_injective]
              · simp
              · intro ⟨x1, h1⟩ ⟨x2, h2⟩ heq; exact Subtype.ext (hinj x1 h1 x2 h2 heq)
          _ ≤ (RSet j).card := Finset.card_le_card (Finset.image_subset_iff.mpr fun x _ => hfR x.1 x.2)
      have hbad3 : bad3.card ≤ ((RSet j).powersetCard 2).card := by
        have hpick : ∀ x ∈ bad3, ∃ s ∈ (RSet j).powersetCard 2,
            ∃ w1 w2, s = {w1, w2} ∧ w1 < w2 ∧
              ¬ (Collinear a b (v w1) ∧ Collinear a b (v w2)) ∧
              Collinear (v w1) (v w2) (lineMap a b x) := by
          intro x hx
          rcases (Finset.mem_filter.mp hx).2 with ⟨w1, hw1, w2, hw2, hlt, hnot, hcol⟩
          refine ⟨{w1, w2}, Finset.mem_powersetCard.mpr ⟨Finset.insert_subset hw1 (Finset.singleton_subset_iff.mpr hw2),
            Finset.card_pair (ne_of_lt hlt)⟩, w1, w2, rfl, hlt, hnot, hcol⟩
        choose f hfP hfw using hpick
        have hinj : ∀ x1 (h1 : x1 ∈ bad3), ∀ x2 (h2 : x2 ∈ bad3), f x1 h1 = f x2 h2 → x1 = x2 := by
          intro x1 h1 x2 h2 heq
          by_contra hne
          rcases hfw x1 h1 with ⟨w1, w2, hs1, hlt1, hnot1, hcol1⟩
          rcases hfw x2 h2 with ⟨w1', w2', hs2, hlt2, _, hcol2⟩
          rw [← heq, hs1] at hs2
          have hpair : w1 = w1' ∧ w2 = w2' := by
            have hmem1 : w1 ∈ ({w1', w2'} : Finset _) := hs2 ▸ by simp
            have hmem2 : w2 ∈ ({w1', w2'} : Finset _) := hs2 ▸ by simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
            rcases hmem1 with rfl | rfl <;> rcases hmem2 with rfl | rfl
            · exact absurd rfl (ne_of_lt hlt1)
            · exact ⟨rfl, rfl⟩
            · exact absurd (lt_trans hlt1 hlt2) (lt_irrefl _)
            · exact absurd rfl (ne_of_lt hlt1)
          rcases hpair with ⟨rfl, rfl⟩
          have hw1R : w1 ∈ RSet j := (Finset.mem_powersetCard.mp (hfP x1 h1)).1 (hs1 ▸ by simp)
          have hw2R : w2 ∈ RSet j := (Finset.mem_powersetCard.mp (hfP x1 h1)).1 (hs1 ▸ by simp)
          have hboth := unique_line_intersection ha hb hab (hv_ne w1 hw1R) (hv_ne w2 hw2R)
            (hv_inj w1 hw1R w2 hw2R (ne_of_lt hlt1))
            (lineMap_ne_zero ha hb hab x1) (lineMap_ne_zero ha hb hab x2)
            (lineMap_not_propEq ha hb hab hne)
            (det3_eq_zero_of_mem_span_pair (lineMap_mem_span a b x1))
            (det3_eq_zero_of_mem_span_pair (lineMap_mem_span a b x2))
            hcol1 hcol2
          exact hnot1 hboth
        calc bad3.card = (bad3.attach.image fun x => f x.1 x.2).card := by
              rw [Finset.card_image_of_injective]
              · simp
              · intro ⟨x1, h1⟩ ⟨x2, h2⟩ heq; exact Subtype.ext (hinj x1 h1 x2 h2 heq)
          _ ≤ ((RSet j).powersetCard 2).card :=
              Finset.card_le_card (Finset.image_subset_iff.mpr fun x _ => hfP x.1 x.2)
      -- Total bad points ≤ 2 + |RSet j| + |RSet j|.choose 2 ≤ 5 * k2^2 < q + 1
      have hR_le : (RSet j).card ≤ 3 * k2 - 1 := by
        have hU2pre : (U2Prefix j).card ≤ j := by
          calc (U2Prefix j).card ≤ (uList.take j).length := List.toFinset_card_le _
            _ ≤ j := List.length_take_le j uList
        have h1 : (RSet j).card ≤ P_in.card + (U2Prefix j).card := Finset.card_union_le _ _
        omega
      have hbad_lt : (bad1 ∪ bad2 ∪ bad3).card < Fintype.card (Option F) := by
        rw [Fintype.card_option]
        have hchoose : ((RSet j).powersetCard 2).card = (RSet j).card.choose 2 := Finset.card_powersetCard 2 _
        have hle1 : (bad1 ∪ bad2 ∪ bad3).card ≤ 2 + (RSet j).card + (RSet j).card.choose 2 := by
          calc (bad1 ∪ bad2 ∪ bad3).card
              ≤ (bad1 ∪ bad2).card + bad3.card := Finset.card_union_le _ _
            _ ≤ bad1.card + bad2.card + bad3.card := by gcongr; exact Finset.card_union_le _ _
            _ ≤ 2 + (RSet j).card + (RSet j).card.choose 2 := by rw [← hchoose]; omega
        have hch_le : (RSet j).card + (RSet j).card.choose 2 ≤ (3 * k2).choose 2 := by
          have h1 : (RSet j).card + (RSet j).card.choose 2 = ((RSet j).card + 1).choose 2 := by
            rw [Nat.choose_succ_succ, Nat.choose_one_right]
          rw [h1]
          exact Nat.choose_le_choose 2 (by omega)
        have h3k2 : 2 + (3 * k2).choose 2 ≤ 5 * k2 ^ 2 := by
          rw [Nat.choose_two_right]
          have : 3 * k2 * (3 * k2 - 1) + 4 ≤ 10 * k2 ^ 2 := by
            obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hk2
            have hsub : 3 * k2 - 1 = 3 * m + 2 := by omega
            rw [hsub, hm]
            nlinarith
          omega
        omega
      have hex_good : ∃ x : Option F, x ∉ bad1 ∪ bad2 ∪ bad3 := by
        by_contra hno; push Not at hno
        have : (Finset.univ : Finset (Option F)) ⊆ bad1 ∪ bad2 ∪ bad3 := fun x _ => hno x
        have := Finset.card_le_card this
        rw [Finset.card_univ] at this
        omega
      rcases hex_good with ⟨xGood, hxGood⟩
      simp only [Finset.mem_union, not_or] at hxGood
      rcases hxGood with ⟨⟨hnot1, hnot2⟩, hnot3⟩
      -- Define v' = Function.update v u (lineMap a b xGood)
      let c_j := lineMap a b xGood
      let v' := Function.update v u c_j
      have hU2_succ : U2Prefix (j + 1) = insert u (U2Prefix j) := by
        ext z
        simp only [U2Prefix, List.mem_toFinset, Finset.mem_insert]
        rw [List.take_succ_eq_append_getElem (by omega : j < uList.length)]
        simp only [List.mem_append, List.mem_singleton, u]; tauto
      have hR_succ : RSet (j + 1) = insert u (RSet j) := by
        ext z; simp only [RSet, hU2_succ, Finset.mem_union, Finset.mem_insert]; tauto
      have hv'_eq : ∀ w ∈ RSet j, v' w = v w := fun w hw =>
        Function.update_of_ne (show w ≠ u from fun h => hu_not_R (h ▸ hw)) c_j v
      have hv'_u : v' u = c_j := Function.update_self u c_j v
      have hcj_ne : c_j ≠ 0 := lineMap_ne_zero ha hb hab xGood
      have hcj_not_R : ∀ w ∈ RSet j, ¬ PropEq c_j (v w) := by
        intro w hw hpeq
        exact hnot2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, hw, hpeq⟩)
      have hcj_nocon : ∀ t : Option F, ¬ PropEq c_j (conicMap F t) := by
        intro t hpeq
        exact hnot1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, t, hpeq⟩)
      refine ⟨v', ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx
        rw [hv'_eq x (Finset.mem_union_left _ hx), hvP x hx]
      · intro x hx
        rw [hR_succ, Finset.mem_insert] at hx
        rcases hx with rfl | hx'
        · rw [hv'_u]; exact hcj_ne
        · rw [hv'_eq x hx']; exact hv_ne x hx'
      · intro x hx y hy hxy
        rw [hR_succ, Finset.mem_insert] at hx hy
        rcases hx with rfl | hx' <;> rcases hy with rfl | hy'
        · exact absurd rfl hxy
        · rw [hv'_u, hv'_eq y hy']; exact hcj_not_R y hy'
        · rw [hv'_eq x hx', hv'_u]; exact fun h => hcj_not_R x hx' (propEq_symm h)
        · rw [hv'_eq x hx', hv'_eq y hy']; exact hv_inj x hx' y hy' hxy
      · intro w hw
        rw [hU2_succ, Finset.mem_insert] at hw
        rcases hw with rfl | hw'
        · rw [hv'_u, hv'_eq (p1 u) hp1R, hv'_eq (p2 u) hp2R]
          exact lineMap_mem_span a b xGood
        · have hw_ne : w ≠ u := fun h => hu_not_U2pre (h ▸ hw')
          have hp1w_ne : p1 w ≠ u := by
            intro h
            have hlt : p1 w < w := Γ.parents_lt w (p1 w) (hp1 w ((huList_mem w).mp (List.mem_of_mem_take (List.mem_toFinset.mp hw'))))
            obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem (List.mem_toFinset.mp hw')
            have hlt_j : idx < j := by
              have : (uList.take j).length = j := List.length_take_of_le (by omega)
              omega
            have hget : uList[idx]'(by omega) = w := by rw [← hidx_eq]; exact (List.getElem_take).symm
            have hwu : w < u := by
              rw [← hget]; exact List.pairwise_iff_getElem.mp huList_sorted idx j (by omega) (by omega) hlt_j
            rw [h] at hlt; exact lt_asymm hlt hwu
          have hp2w_ne : p2 w ≠ u := by
            intro h
            have hlt : p2 w < w := Γ.parents_lt w (p2 w) (hp2 w ((huList_mem w).mp (List.mem_of_mem_take (List.mem_toFinset.mp hw'))))
            obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem (List.mem_toFinset.mp hw')
            have hlt_j : idx < j := by
              have : (uList.take j).length = j := List.length_take_of_le (by omega)
              omega
            have hget : uList[idx]'(by omega) = w := by rw [← hidx_eq]; exact (List.getElem_take).symm
            have hwu : w < u := by
              rw [← hget]; exact List.pairwise_iff_getElem.mp huList_sorted idx j (by omega) (by omega) hlt_j
            rw [h] at hlt; exact lt_asymm hlt hwu
          dsimp only [v']
          rw [Function.update_of_ne hw_ne, Function.update_of_ne hp1w_ne, Function.update_of_ne hp2w_ne]
          exact hv_span w hw'
      · intro w hw t
        rw [hU2_succ, Finset.mem_insert] at hw
        rcases hw with rfl | hw'
        · rw [hv'_u]; exact hcj_nocon t
        · rw [hv'_eq w (Finset.mem_union_right _ hw')]; exact hv_nocon w hw' t
      · -- Structural Collinearity Invariant I_{j+1}:
        intro xL yL hxL hyL hxyL VL hVL3
        let W := (RSet j).filter fun w => Collinear xL yL (v w)
        by_cases huVL : u ∈ VL
        · -- u lies on line span {xL, yL}, and VL = insert u W
          have hVL_eq : VL = insert u W := by
            ext w
            simp only [VL, W, hR_succ, Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hwR, hcol⟩
              · exact Or.inl rfl
              · right; exact ⟨hwR, by rwa [hv'_eq w hwR] at hcol⟩
            · rintro (rfl | ⟨hwR, hcol⟩)
              · exact ⟨Or.inl rfl, (Finset.mem_filter.mp huVL).2⟩
              · exact ⟨Or.inr hwR, by rwa [hv'_eq w hwR]⟩
          have hu_not_W : u ∉ W := fun h => hu_not_R (Finset.mem_filter.mp h).1
          have hW_ge2 : 2 ≤ W.card := by
            rw [hVL_eq, Finset.card_insert_of_notMem hu_not_W] at hVL3; omega
          -- Pick two distinct elements w1 < w2 in W; then c_j is collinear with v w1, v w2!
          obtain ⟨T2, hT2sub, hT2card⟩ := Finset.exists_subset_card_eq hW_ge2
          rw [Finset.card_eq_two] at hT2card
          rcases hT2card with ⟨w1, w2, hw12, rfl⟩
          have hw1W : w1 ∈ W := hT2sub (by simp)
          have hw2W : w2 ∈ W := hT2sub (by simp)
          have hw1R : w1 ∈ RSet j := (Finset.mem_filter.mp hw1W).1
          have hw2R : w2 ∈ RSet j := (Finset.mem_filter.mp hw2W).1
          have hcol_w12_cj : Collinear (v w1) (v w2) c_j := by
            have h1 := (collinear_iff_mem_span_pair hxL hyL hxyL).mp (Finset.mem_filter.mp hw1W).2
            have h2 := (collinear_iff_mem_span_pair hxL hyL hxyL).mp (Finset.mem_filter.mp hw2W).2
            have h3 := (collinear_iff_mem_span_pair hxL hyL hxyL).mp (by simpa [hv'_u] using (Finset.mem_filter.mp huVL).2)
            rw [Submodule.mem_span_pair] at h1 h2 h3
            rcases h1 with ⟨r1, s1, he1⟩; rcases h2 with ⟨r2, s2, he2⟩; rcases h3 with ⟨r3, s3, he3⟩
            unfold Collinear; rw [← he1, ← he2, ← he3, det3_eq]
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
          -- By hnot3, both v w1 and v w2 MUST lie on L_j = span {a, b}!
          have hboth_ab : Collinear a b (v w1) ∧ Collinear a b (v w2) := by
            by_contra hnot
            rcases lt_or_gt_of_ne hw12 with hlt | hgt
            · exact hnot3 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, w1, hw1R, w2, hw2R, hlt, hnot, hcol_w12_cj⟩)
            · have hcol' : Collinear (v w2) (v w1) c_j := by
                unfold Collinear at hcol_w12_cj ⊢; rw [det3_swap_01, hcol_w12_cj, neg_zero]
              exact hnot3 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, w2, hw2R, w1, hw1R, hgt,
                fun ⟨h2, h1⟩ => hnot ⟨h1, h2⟩, hcol'⟩)
          -- Hence span {xL, yL} = span {a, b}, so W = {w ∈ RSet j | Collinear a b (v w)}!
          have hW_eq_Lj : W = (RSet j).filter fun w => Collinear a b (v w) := by
            have hxLyL_ab := unique_line_intersection ha hb hab hxL hyL hxyL
              (hv_ne w1 hw1R) (hv_ne w2 hw2R) (hv_inj w1 hw1R w2 hw2R hw12)
              hboth_ab.1 hboth_ab.2 (Finset.mem_filter.mp hw1W).2 (Finset.mem_filter.mp hw2W).2
            have hab_xLyL := unique_line_intersection hxL hyL hxyL ha hb hab
              (hv_ne w1 hw1R) (hv_ne w2 hw2R) (hv_inj w1 hw1R w2 hw2R hw12)
              (Finset.mem_filter.mp hw1W).2 (Finset.mem_filter.mp hw2W).2 hboth_ab.1 hboth_ab.2
            ext w
            simp only [W, Finset.mem_filter]
            refine and_congr_right fun _ => ?_
            rw [collinear_iff_mem_span_pair hxL hyL hxyL, collinear_iff_mem_span_pair ha hb hab]
            have hsub1 : Submodule.span F ({xL, yL} : Set _) ≤ Submodule.span F ({a, b} : Set _) := by
              rw [Submodule.span_le]; rintro z (rfl | rfl)
              · exact (collinear_iff_mem_span_pair ha hb hab).mp hxLyL_ab.1
              · exact (collinear_iff_mem_span_pair ha hb hab).mp hxLyL_ab.2
            have hsub2 : Submodule.span F ({a, b} : Set _) ≤ Submodule.span F ({xL, yL} : Set _) := by
              rw [Submodule.span_le]; rintro z (rfl | rfl)
              · exact (collinear_iff_mem_span_pair hxL hyL hxyL).mp hab_xLyL.1
              · exact (collinear_iff_mem_span_pair hxL hyL hxyL).mp hab_xLyL.2
            exact ⟨fun h => hsub1 h, fun h => hsub2 h⟩
          -- Therefore p1 u, p2 u ∈ W!
          have hp1W : p1 u ∈ W := by
            rw [hW_eq_Lj]; refine Finset.mem_filter.mpr ⟨hp1R, ?_⟩
            unfold Collinear; rw [det3_eq]; simp [a]; ring
          have hp2W : p2 u ∈ W := by
            rw [hW_eq_Lj]; refine Finset.mem_filter.mpr ⟨hp2R, ?_⟩
            unfold Collinear; rw [det3_eq]; simp [b]; ring
          -- By Lemma 2(1), κ(parents u ∪ {u}) = κ(parents u) = 2
          have hu_ge3 : 3 ≤ u.val := (Finset.mem_filter.mp huU2).2.1
          have hkap_u : kappa Γ (Γ.parents u ∪ {u}) = 2 := by
            rw [lemma2_part1 Γ u hu_ge3]
            exact (Finset.mem_filter.mp huU2).2.2
          rw [hVL_eq]
          by_cases hW2 : W.card = 2
          · -- W = {p1 u, p2 u} ⊆ parents u, so insert u W ⊆ parents u ∪ {u}
            have hW_eq : W = {p1 u, p2 u} := by
              apply (Finset.eq_of_subset_of_card_le _ _).symm
              · exact Finset.insert_subset hp1W (Finset.singleton_subset_iff.mpr hp2W)
              · rw [Finset.card_pair hp12_ne, hW2]
            have hsub : insert u W ⊆ Γ.parents u ∪ {u} := by
              rw [hW_eq]
              intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at hz ⊢
              rcases hz with rfl | rfl | rfl
              · exact Or.inr rfl
              · exact Or.inl (hp1 u huU2)
              · exact Or.inl (hp2 u huU2)
            exact (kappa_mono Γ hsub).trans (le_of_eq hkap_u)
          · -- |W| ≥ 3, so κ(W) ≤ 2 by I_j, and submodularity (Lemma 2(2)) gives κ(W ∪ {u}) ≤ 2!
            have hW3 : 3 ≤ W.card := by omega
            have hkapW : kappa Γ W ≤ 2 := hv_inv xL yL hxL hyL hxyL hW3
            have hsub_inter : ({p1 u, p2 u} : Finset (Fin Γ.n)) ⊆ W ∩ (Γ.parents u ∪ {u}) := by
              intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl
              · exact Finset.mem_inter.mpr ⟨hp1W, Finset.mem_union_left _ (hp1 u huU2)⟩
              · exact Finset.mem_inter.mpr ⟨hp2W, Finset.mem_union_left _ (hp2 u huU2)⟩
            have hkap_inter : 2 ≤ kappa Γ (W ∩ (Γ.parents u ∪ {u})) := by
              rw [← hpkap u huU2]; exact kappa_mono Γ hsub_inter
            have hsubm := lemma2_part2 Γ W (Γ.parents u ∪ {u})
            have hsub_union : insert u W ⊆ W ∪ (Γ.parents u ∪ {u}) := by
              intro z hz
              rcases Finset.mem_insert.mp hz with rfl | hzW
              · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_singleton_self u))
              · exact Finset.mem_union_left _ hzW
            have h1 := kappa_mono Γ hsub_union
            omega
        · -- u ∉ VL, so VL = W directly!
          have hVL_eq : VL = W := by
            ext w
            simp only [VL, W, hR_succ, Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hwR, hcol⟩
              · exact absurd (Finset.mem_filter.mpr ⟨show u ∈ RSet (j + 1) by rw [hR_succ]; exact Finset.mem_insert_self _ _, hcol⟩) huVL
              · exact ⟨hwR, by rwa [hv'_eq w hwR] at hcol⟩
            · rintro ⟨hwR, hcol⟩
              exact ⟨Or.inr hwR, by rwa [hv'_eq w hwR]⟩
          rw [hVL_eq] at hVL3 ⊢
          exact hv_inv xL yL hxL hyL hxyL hVL3
  -- Extract final pre-assignment v on RSet k2 = R_nodes!
  rcases hbuild k2 (le_refl _) with ⟨v, hvP, hv_ne, hv_inj, hv_span, hv_nocon, hv_inv⟩
  have hU2_full : U2Prefix k2 = Γ.U2 := by
    ext x
    simp only [U2Prefix, List.mem_toFinset]
    rw [List.take_of_length_le (by omega), huList_mem]
  have hR_full : RSet k2 = R_nodes := by simp [RSet, hU2_full, R_nodes]
  rw [hR_full] at hv_ne hv_inj hv_inv
  rw [hU2_full] at hv_span hv_nocon
  -- Step 3: Carve out A' ⊆ (Option F \ Q_opt) avoiding all lines spanned by pairs of R_nodes
  let A_rem : Finset (Option F) := Finset.univ \ Q_opt
  let A' : Finset (Option F) := A_rem.filter fun t =>
    ∀ x ∈ R_nodes, ∀ y ∈ R_nodes, x ≠ y → ¬ Collinear (v x) (v y) (conicMap F t)
  -- Bound |A_rem \ A'| ≤ 2*k2^2 + k2*(k2 - 1)
  have hA'_card : q + 1 - 3 * k2 ^ 2 - k2 ≤ A'.card := by
    let badPair := A_rem.filter fun t =>
      ∃ x ∈ R_nodes, ∃ y ∈ R_nodes, x ≠ y ∧ Collinear (v x) (v y) (conicMap F t)
    have hA'_eq : A'.card + badPair.card = A_rem.card := by
      have hdisj : Disjoint A' badPair := by
        rw [Finset.disjoint_left]
        intro t ht1 ht2
        rcases (Finset.mem_filter.mp ht2).2 with ⟨x, hx, y, hy, hxy, hcol⟩
        exact (Finset.mem_filter.mp ht1).2 x hx y hy hxy hcol
      have hunion : A' ∪ badPair = A_rem := by
        ext t
        simp only [A', badPair, Finset.mem_union, Finset.mem_filter]
        by_cases ht : t ∈ A_rem
        · simp only [ht, true_and, iff_true]
          by_cases hall : ∀ x ∈ R_nodes, ∀ y ∈ R_nodes, x ≠ y → ¬ Collinear (v x) (v y) (conicMap F t)
          · exact Or.inl hall
          · push Not at hall; exact Or.inr hall
        · simp [ht]
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hArem_card : A_rem.card = q + 1 - P_in.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_option, hQ_card.2]
    -- Split badPair into (P_in × U2) and (U2 × U2) pairs! (Pairs in P_in × P_in never hit A_rem!)
    let badPU := A_rem.filter fun t =>
      ∃ x ∈ P_in, ∃ u ∈ Γ.U2, Collinear (v x) (v u) (conicMap F t)
    let badUU := A_rem.filter fun t =>
      ∃ u1 ∈ Γ.U2, ∃ u2 ∈ Γ.U2, u1 < u2 ∧ Collinear (v u1) (v u2) (conicMap F t)
    have hbad_sub : badPair ⊆ badPU ∪ badUU := by
      intro t ht
      rcases Finset.mem_filter.mp ht with ⟨htRem, x, hx, y, hy, hxy, hcol⟩
      have hx_or := Finset.mem_union.mp hx
      have hy_or := Finset.mem_union.mp hy
      rcases hx_or with hxP | hxU <;> rcases hy_or with hyP | hyU
      · -- Both x, y ∈ P_in => both on Q_opt ⊂ A, while t ∈ A_rem = univ \ Q_opt, so 3 distinct conic points collinear!
        exfalso
        have htx : (ePin ⟨x, hxP⟩).1 ≠ t := fun h => (Finset.mem_sdiff.mp htRem).2 (h ▸ (ePin ⟨x, hxP⟩).2)
        have hty : (ePin ⟨y, hyP⟩).1 ≠ t := fun h => (Finset.mem_sdiff.mp htRem).2 (h ▸ (ePin ⟨y, hyP⟩).2)
        have hxy' : (ePin ⟨x, hxP⟩).1 ≠ (ePin ⟨y, hyP⟩).1 := fun h =>
          hxy (congr_arg Subtype.val (ePin.injective (Subtype.ext h)))
        rw [hvP x hxP, hvP y hyP] at hcol
        simp only [v0, hxP, hyP, ↓reduceDIte] at hcol
        exact conicMap_noncollinear hxy' htx hty hcol
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨htRem, x, hxP, y, hyU, hcol⟩)
      · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨htRem, y, hyP, x, hxU, ?_⟩)
        unfold Collinear at hcol ⊢; rw [det3_swap_01, hcol, neg_zero]
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨htRem, ?_⟩)
        rcases lt_or_gt_of_ne hxy with hlt | hgt
        · exact ⟨x, hxU, y, hyU, hlt, hcol⟩
        · exact ⟨y, hyU, x, hxU, hgt, by unfold Collinear at hcol ⊢; rw [det3_swap_01, hcol, neg_zero]⟩
    -- Bound |badPU| ≤ |P_in| * k2 ≤ 2 * k2^2: each (x, u) has at most 1 t ∈ A_rem!
    have hbadPU_le : badPU.card ≤ P_in.card * k2 := by
      have hpick : ∀ t ∈ badPU, ∃ p ∈ P_in ×ˢ Γ.U2, Collinear (v p.1) (v p.2) (conicMap F t) := by
        intro t ht
        rcases (Finset.mem_filter.mp ht).2 with ⟨x, hx, u, hu, hcol⟩
        exact ⟨(x, u), Finset.mem_product.mpr ⟨hx, hu⟩, hcol⟩
      choose f hfP hfcol using hpick
      have hinj : ∀ t1 (h1 : t1 ∈ badPU), ∀ t2 (h2 : t2 ∈ badPU), f t1 h1 = f t2 h2 → t1 = t2 := by
        intro t1 h1 t2 h2 heq
        by_contra hne
        have hmem := Finset.mem_product.mp (hfP t1 h1)
        set x := (f t1 h1).1; set u := (f t1 h1).2
        have hc1 : Collinear (v x) (v u) (conicMap F t1) := hfcol t1 h1
        have hc2 : Collinear (v x) (v u) (conicMap F t2) := by
          rw [show x = (f t2 h2).1 from congr_arg Prod.fst heq, show u = (f t2 h2).2 from congr_arg Prod.snd heq]
          exact hfcol t2 h2
        -- v x = conicMap F t_x, and t_x ≠ t1, t_x ≠ t2, t1 ≠ t2, all 3 on line span {v x, v u}!
        have hxR : x ∈ R_nodes := Finset.mem_union_left _ hmem.1
        have huR : u ∈ R_nodes := Finset.mem_union_right _ hmem.2
        have hxu : x ≠ u := fun h => Finset.disjoint_left.mp hPin_disj_U2 hmem.1 (h ▸ hmem.2)
        have hsp1 := (collinear_iff_mem_span_pair (hv_ne x hxR) (hv_ne u huR) (hv_inj x hxR u huR hxu)).mp hc1
        have hsp2 := (collinear_iff_mem_span_pair (hv_ne x hxR) (hv_ne u huR) (hv_inj x hxR u huR hxu)).mp hc2
        rw [Submodule.mem_span_pair] at hsp1 hsp2
        rcases hsp1 with ⟨r1, s1, he1⟩; rcases hsp2 with ⟨r2, s2, he2⟩
        have hcol3 : Collinear (v x) (conicMap F t1) (conicMap F t2) := by
          unfold Collinear; rw [← he1, ← he2, det3_eq]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [hvP x hmem.1] at hcol3
        simp only [v0, hmem.1, ↓reduceDIte] at hcol3
        have ht1R := (Finset.mem_filter.mp h1).1
        have ht2R := (Finset.mem_filter.mp h2).1
        exact conicMap_noncollinear
          (show (ePin ⟨x, hmem.1⟩).1 ≠ t1 from fun h => (Finset.mem_sdiff.mp ht1R).2 (h ▸ (ePin ⟨x, hmem.1⟩).2))
          (show (ePin ⟨x, hmem.1⟩).1 ≠ t2 from fun h => (Finset.mem_sdiff.mp ht2R).2 (h ▸ (ePin ⟨x, hmem.1⟩).2))
          hne hcol3
      calc badPU.card = (badPU.attach.image fun t => f t.1 t.2).card := by
            rw [Finset.card_image_of_injective]; · simp
            · intro ⟨t1, h1⟩ ⟨t2, h2⟩ heq; exact Subtype.ext (hinj t1 h1 t2 h2 heq)
        _ ≤ (P_in ×ˢ Γ.U2).card := Finset.card_le_card (Finset.image_subset_iff.mpr fun t _ => hfP t.1 t.2)
        _ = P_in.card * k2 := Finset.card_product _ _
    -- Bound |badUU| ≤ 2 * k2.choose 2 = k2 * (k2 - 1): each pair {u1, u2} ⊆ U2 hits A in ≤ 2 points!
    have hbadUU_le : badUU.card ≤ k2 * (k2 - 1) := by
      have hsub : badUU ⊆ (Γ.U2.powersetCard 2).biUnion fun s =>
          Finset.univ.filter fun t : Option F =>
            ∃ u1 ∈ s, ∃ u2 ∈ s, u1 < u2 ∧ Collinear (v u1) (v u2) (conicMap F t) := by
        intro t ht
        rcases (Finset.mem_filter.mp ht).2 with ⟨u1, hu1, u2, hu2, hlt, hcol⟩
        refine Finset.mem_biUnion.mpr ⟨{u1, u2}, Finset.mem_powersetCard.mpr
          ⟨Finset.insert_subset hu1 (Finset.singleton_subset_iff.mpr hu2), Finset.card_pair (ne_of_lt hlt)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, u1, by simp, u2, by simp, hlt, hcol⟩⟩
      have hper : ∀ s ∈ Γ.U2.powersetCard 2,
          (Finset.univ.filter fun t : Option F =>
            ∃ u1 ∈ s, ∃ u2 ∈ s, u1 < u2 ∧ Collinear (v u1) (v u2) (conicMap F t)).card ≤ 2 := by
        intro s hs
        rcases Finset.mem_powersetCard.mp hs with ⟨hsubU, hcard2⟩
        rw [Finset.card_eq_two] at hcard2
        rcases hcard2 with ⟨a1, a2, hne, rfl⟩
        by_contra hgt; push_neg at hgt
        obtain ⟨T3, hT3sub, hT3card⟩ := Finset.exists_subset_card_eq hgt
        rw [Finset.card_eq_three] at hT3card
        rcases hT3card with ⟨t1, t2, t3, h12, h13, h23, rfl⟩
        have hcol_a : ∀ t ∈ ({t1, t2, t3} : Finset (Option F)), Collinear (v a1) (v a2) (conicMap F t) := by
          intro t ht
          rcases (Finset.mem_filter.mp (hT3sub ht)).2 with ⟨u1, hu1, u2, hu2, hlt, hcol⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu1 hu2
          rcases hu1 with rfl | rfl <;> rcases hu2 with rfl | rfl
          · exact absurd rfl (ne_of_lt hlt)
          · exact hcol
          · unfold Collinear at hcol ⊢; rw [det3_swap_01, hcol, neg_zero]
          · exact absurd rfl (ne_of_lt hlt)
        have ha1R : a1 ∈ R_nodes := Finset.mem_union_right _ (hsubU (by simp))
        have ha2R : a2 ∈ R_nodes := Finset.mem_union_right _ (hsubU (by simp))
        have hsp1 := (collinear_iff_mem_span_pair (hv_ne a1 ha1R) (hv_ne a2 ha2R) (hv_inj a1 ha1R a2 ha2R hne)).mp (hcol_a t1 (by simp))
        have hsp2 := (collinear_iff_mem_span_pair (hv_ne a1 ha1R) (hv_ne a2 ha2R) (hv_inj a1 ha1R a2 ha2R hne)).mp (hcol_a t2 (by simp))
        have hsp3 := (collinear_iff_mem_span_pair (hv_ne a1 ha1R) (hv_ne a2 ha2R) (hv_inj a1 ha1R a2 ha2R hne)).mp (hcol_a t3 (by simp))
        rw [Submodule.mem_span_pair] at hsp1 hsp2 hsp3
        rcases hsp1 with ⟨r1, s1, he1⟩; rcases hsp2 with ⟨r2, s2, he2⟩; rcases hsp3 with ⟨r3, s3, he3⟩
        have hcol3 : Collinear (conicMap F t1) (conicMap F t2) (conicMap F t3) := by
          unfold Collinear; rw [← he1, ← he2, ← he3, det3_eq]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        exact conicMap_noncollinear h12 h13 h23 hcol3
      calc badUU.card
          ≤ ((Γ.U2.powersetCard 2).biUnion fun s => Finset.univ.filter fun t : Option F =>
              ∃ u1 ∈ s, ∃ u2 ∈ s, u1 < u2 ∧ Collinear (v u1) (v u2) (conicMap F t)).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ s ∈ Γ.U2.powersetCard 2, (Finset.univ.filter fun t : Option F =>
              ∃ u1 ∈ s, ∃ u2 ∈ s, u1 < u2 ∧ Collinear (v u1) (v u2) (conicMap F t)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _s ∈ Γ.U2.powersetCard 2, 2 := Finset.sum_le_sum hper
        _ = (Γ.U2.powersetCard 2).card * 2 := by simp
        _ = k2.choose 2 * 2 := by rw [Finset.card_powersetCard]; rfl
        _ = k2 * (k2 - 1) := by
          rw [Nat.choose_two_right, Nat.div_mul_cancel (Nat.even_mul_pred_self k2).two_dvd]
    have hbad_le : badPair.card ≤ 2 * k2 ^ 2 + k2 * (k2 - 1) := by
      have h1 : badPair.card ≤ badPU.card + badUU.card :=
        (Finset.card_le_card hbad_sub).trans (Finset.card_union_le _ _)
      have h2 : P_in.card * k2 ≤ 2 * k2 ^ 2 := by nlinarith
      omega
    have hmul_sub : k2 * (k2 - 1) + k2 = k2 ^ 2 := by
      cases k2 with
      | zero => omega
      | succ m => simp; ring
    omega
  -- Step 4: Conic-involution conflict graph G_inv on A' with Δ ≤ k2
  let adjInv : Option F → Option F → Prop := fun t1 t2 =>
    ∃ u ∈ Γ.U2, Collinear (conicMap F t1) (conicMap F t2) (v u)
  have hadj_sym : ∀ t1 t2, adjInv t1 t2 → adjInv t2 t1 := by
    rintro t1 t2 ⟨u, hu, hcol⟩
    exact ⟨u, hu, by unfold Collinear at hcol ⊢; rw [det3_swap_01, hcol, neg_zero]⟩
  have hdeg_inv : ∀ t ∈ A', (A'.filter fun t' => t' ≠ t ∧ adjInv t t').card ≤ k2 := by
    intro t ht
    have hpick : ∀ t' ∈ A'.filter (fun t' => t' ≠ t ∧ adjInv t t'),
        ∃ u ∈ Γ.U2, Collinear (conicMap F t) (conicMap F t') (v u) :=
      fun t' ht' => (Finset.mem_filter.mp ht').2.2
    choose f hfU hfcol using hpick
    have hinj : ∀ t1 (h1 : t1 ∈ A'.filter (fun t' => t' ≠ t ∧ adjInv t t')),
        ∀ t2 (h2 : t2 ∈ A'.filter (fun t' => t' ≠ t ∧ adjInv t t')),
        f t1 h1 = f t2 h2 → t1 = t2 := by
      intro t1 h1 t2 h2 heq
      by_contra hne
      set u := f t1 h1
      have huU : u ∈ Γ.U2 := hfU t1 h1
      have huR : u ∈ R_nodes := Finset.mem_union_right _ huU
      have ht1_ne : t1 ≠ t := (Finset.mem_filter.mp h1).2.1
      have ht2_ne : t2 ≠ t := (Finset.mem_filter.mp h2).2.1
      have hc1 : Collinear (conicMap F t) (v u) (conicMap F t1) := by
        have h := hfcol t1 h1; unfold Collinear at h ⊢; rw [det3_swap_12, h, neg_zero]
      have hc2 : Collinear (conicMap F t) (v u) (conicMap F t2) := by
        have h : Collinear (conicMap F t) (conicMap F t2) (v u) := by
          rw [show u = f t2 h2 from heq]; exact hfcol t2 h2
        unfold Collinear at h ⊢; rw [det3_swap_12, h, neg_zero]
      have hnp : ¬ PropEq (conicMap F t) (v u) := fun h => hv_nocon u huU t (propEq_symm h)
      have hsp1 := (collinear_iff_mem_span_pair (conicMap_ne_zero F t) (hv_ne u huR) hnp).mp hc1
      have hsp2 := (collinear_iff_mem_span_pair (conicMap_ne_zero F t) (hv_ne u huR) hnp).mp hc2
      rw [Submodule.mem_span_pair] at hsp1 hsp2
      rcases hsp1 with ⟨r1, s1, he1⟩; rcases hsp2 with ⟨r2, s2, he2⟩
      have hcol3 : Collinear (conicMap F t) (conicMap F t1) (conicMap F t2) := by
        unfold Collinear; rw [← he1, ← he2, det3_eq]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      exact conicMap_noncollinear ht1_ne.symm ht2_ne.symm hne hcol3
    calc (A'.filter fun t' => t' ≠ t ∧ adjInv t t').card
        = ((A'.filter fun t' => t' ≠ t ∧ adjInv t t').attach.image fun x => f x.1 x.2).card := by
          rw [Finset.card_image_of_injective]; · simp
          · intro ⟨t1, h1⟩ ⟨t2, h2⟩ heq; exact Subtype.ext (hinj t1 h1 t2 h2 heq)
      _ ≤ Γ.U2.card := Finset.card_le_card (Finset.image_subset_iff.mpr fun x _ => hfU x.1 x.2)
      _ = k2 := rfl
  obtain ⟨I, hIsub, hIind, hIcard⟩ :=
    exists_independent_set_of_maxDeg A' adjInv hadj_sym k2 hdeg_inv
  -- Map I to S_pal := I.image (conicMap F)
  let S_pal : Finset (Fin 3 → F) := I.image (conicMap F)
  have hconic_inj : Function.Injective (conicMap F) := by
    intro t1 t2 heq
    by_contra hne
    exact conicMap_not_propEq hne (heq ▸ propEq_refl _)
  have hSpal_card : S_pal.card = I.card := Finset.card_image_of_injective I hconic_inj
  refine ⟨v, S_pal, hv_span, by rw [hSpal_card]; omega, ?_,
    Finset.image_mono (conicMap F) (Finset.subset_univ I)⟩
  -- Verify Property (KP)
  refine ⟨hv_ne, ?_, hv_inj, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_image.mp hp with ⟨t, _, rfl⟩
    exact conicMap_ne_zero F t
  · intro p hp q' hq' hpq
    rcases Finset.mem_image.mp hp with ⟨t1, _, rfl⟩
    rcases Finset.mem_image.mp hq' with ⟨t2, _, rfl⟩
    exact conicMap_not_propEq fun h => hpq (congr_arg _ h)
  · intro x hx p hp
    rcases Finset.mem_image.mp hp with ⟨t, htI, rfl⟩
    have htRem := (Finset.mem_filter.mp (hIsub htI)).1
    rcases Finset.mem_union.mp hx with hxP | hxU
    · rw [hvP x hxP]; simp only [v0, hxP, ↓reduceDIte]
      exact conicMap_not_propEq fun h => (Finset.mem_sdiff.mp htRem).2 (h ▸ (ePin ⟨x, hxP⟩).2)
    · exact hv_nocon x hxU t
  · intro p hp q' hq' r' hr' hpq hpr hqr
    rcases Finset.mem_image.mp hp with ⟨t1, _, rfl⟩
    rcases Finset.mem_image.mp hq' with ⟨t2, _, rfl⟩
    rcases Finset.mem_image.mp hr' with ⟨t3, _, rfl⟩
    exact conicMap_noncollinear (fun h => hpq (congr_arg _ h))
      (fun h => hpr (congr_arg _ h)) (fun h => hqr (congr_arg _ h))
  · intro x hx p hp q' hq' hpq
    rcases Finset.mem_image.mp hp with ⟨t1, ht1I, rfl⟩
    rcases Finset.mem_image.mp hq' with ⟨t2, ht2I, rfl⟩
    have ht12 : t1 ≠ t2 := fun h => hpq (congr_arg _ h)
    rcases Finset.mem_union.mp hx with hxP | hxU
    · have ht1Rem := (Finset.mem_filter.mp (hIsub ht1I)).1
      have ht2Rem := (Finset.mem_filter.mp (hIsub ht2I)).1
      rw [hvP x hxP]; simp only [v0, hxP, ↓reduceDIte]
      exact conicMap_noncollinear
        (fun h => (Finset.mem_sdiff.mp ht1Rem).2 (h ▸ (ePin ⟨x, hxP⟩).2))
        (fun h => (Finset.mem_sdiff.mp ht2Rem).2 (h ▸ (ePin ⟨x, hxP⟩).2))
        ht12
    · intro hcol
      apply hIind t1 ht1I t2 ht2I ht12
      refine ⟨x, hxU, ?_⟩
      unfold Collinear at hcol ⊢; rw [det3_eq] at hcol ⊢; linear_combination hcol
  · intro x hx y hy hxy p hp
    rcases Finset.mem_image.mp hp with ⟨t, htI, rfl⟩
    exact (Finset.mem_filter.mp (hIsub htI)).2 x hx y hy hxy
  · intro x hx y hy z hz hkap hcol
    -- Since κ({x, y, z}) = 3, x, y, z are pairwise distinct!
    have hcard3 : ({x, y, z} : Finset (Fin Γ.n)).card = 3 := by
      have h1 := kappa_le_card Γ ({x, y, z} : Finset (Fin Γ.n))
      have h2 : ({x, y, z} : Finset (Fin Γ.n)).card ≤ 3 := by
        calc ({x, y, z} : Finset (Fin Γ.n)).card ≤ ({y, z} : Finset _).card + 1 := Finset.card_insert_le _ _
          _ ≤ 2 + 1 := by gcongr; exact Finset.card_le_two
      omega
    have hxy : x ≠ y := by
      intro h; rw [h, Finset.insert_idem] at hcard3
      have : ({y, z} : Finset _).card ≤ 2 := Finset.card_le_two; omega
    have hxz : x ≠ z := by
      intro h; rw [h] at hcard3
      have : ({z, y, z} : Finset _) = {z, y} := by ext w; simp; tauto
      rw [this] at hcard3
      have : ({z, y} : Finset _).card ≤ 2 := Finset.card_le_two; omega
    have hyz : y ≠ z := by
      intro h; rw [h] at hcard3
      have : ({x, z, z} : Finset _) = {x, z} := by ext w; simp
      rw [this] at hcard3
      have : ({x, z} : Finset _).card ≤ 2 := Finset.card_le_two; omega
    -- All three lie on line span {v x, v y}, so VL = {w ∈ R_nodes | Collinear (v x) (v y) (v w)} contains {x, y, z}
    let VL := R_nodes.filter fun w => Collinear (v x) (v y) (v w)
    have hsub : ({x, y, z} : Finset (Fin Γ.n)) ⊆ VL := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hx, by unfold Collinear; rw [det3_eq]; ring⟩
      · exact Finset.mem_filter.mpr ⟨hy, by unfold Collinear; rw [det3_eq]; ring⟩
      · exact Finset.mem_filter.mpr ⟨hz, hcol⟩
    have hVL3 : 3 ≤ VL.card := le_trans (le_of_eq hcard3.symm) (Finset.card_le_card hsub)
    have hkap_le : kappa Γ VL ≤ 2 := hv_inv (v x) (v y) (hv_ne x hx) (hv_ne y hy) (hv_inj x hx y hy hxy) hVL3
    have h3_le : 3 ≤ kappa Γ VL := le_trans (le_of_eq hkap.symm) (kappa_mono Γ hsub)
    omega

end InfoTheory.PaperProofs.MulticastNetworkCodeFieldSize
