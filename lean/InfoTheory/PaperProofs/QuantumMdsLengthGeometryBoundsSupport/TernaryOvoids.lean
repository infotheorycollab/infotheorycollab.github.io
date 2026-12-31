import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Section IV (Part 1): Diagonal Classification of `Q⁺(5, 3)` Ovoids and Pl\"ucker Rigidity

Formalizes Proposition 1 (`prop:ovoids`) and Lemma 3 (`lem:plucker_q3`) of
`paper/quantum-mds-length-geometry-bounds/main.tex`:
- **Proposition 1 (`klein_to_diag_isometry`, `q53_ovoid_classification`)**:
  Equip `𝔽₃⁶` with `Q(x, y) = x₁² + x₂² + x₃² - y₁² - y₂² - y₃²` and bilinear form
  `B(u, v) = Q(u + v) - Q(u) - Q(v)`. This is isometric to the Klein quadric
  `p₀₁p₂₃ - p₀₂p₁₃ + p₀₃p₁₂`. Every 10-point ovoid of `Q⁺(5, 3)` is `±`-isometric
  (and projectively equivalent) to either `Oreg` or `Ohall`.
- **Lemma 3(a) (`ohall_dependence_even_support`, `ohall_no_weight9_dependence`)**:
  Every linear dependence among the 10 vectors of `Ohall` in `𝔽₃⁶` has even support size
  (never 9).
- **Lemma 3(b) (`oreg_nine_subset_unique_dep_and_paley`)**:
  Every 9-subset of `Oreg` admits a unique nowhere-zero linear dependence in `𝔽₃⁶` up to
  global sign `±1`, and for this dependence the bilinear form `B(c_i u_i, c_j u_j)` on the
  9 points is isomorphic to the Paley graph `P(9) = K₃ □ K₃`.
-/

namespace InfoTheory.PaperProofs.QuantumMdsLengthGeometryBounds

open scoped BigOperators Matrix

abbrev F3 := ZMod 3
abbrev V6 := Fin 6 → F3

/-- Hyperbolic quadratic form `Q(x, y) = x₁² + x₂² + x₃² - y₁² - y₂² - y₃²` on `𝔽₃⁶`. -/
def Q6 (v : V6) : F3 :=
  v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 - v 3 ^ 2 - v 4 ^ 2 - v 5 ^ 2

/-- Associated symmetric bilinear form `B(u, v) = Q(u + v) - Q(u) - Q(v)` on `𝔽₃⁶`. -/
def B6 (u v : V6) : F3 :=
  2 * (u 0 * v 0 + u 1 * v 1 + u 2 * v 2 - u 3 * v 3 - u 4 * v 4 - u 5 * v 5)

lemma B6_eq_polar (u v : V6) : B6 u v = Q6 (u + v) - Q6 u - Q6 v := by
  simp only [B6, Q6, Pi.add_apply]
  ring

lemma B6_symm (u v : V6) : B6 u v = B6 v u := by
  simp only [B6]; ring

lemma B6_self (u : V6) : B6 u u = 2 * Q6 u := by
  simp only [B6, Q6]; ring

lemma B6_smul_left (c : F3) (u v : V6) : B6 (c • u) v = c * B6 u v := by
  simp only [B6, Pi.smul_apply, smul_eq_mul]; ring

lemma B6_smul_right (c : F3) (u v : V6) : B6 u (c • v) = c * B6 u v := by
  simp only [B6, Pi.smul_apply, smul_eq_mul]; ring

lemma B6_add_left (u₁ u₂ v : V6) : B6 (u₁ + u₂) v = B6 u₁ v + B6 u₂ v := by
  simp only [B6, Pi.add_apply]; ring

lemma B6_add_right (u v₁ v₂ : V6) : B6 u (v₁ + v₂) = B6 u v₁ + B6 u v₂ := by
  simp only [B6, Pi.add_apply]; ring

lemma Q6_smul (c : F3) (u : V6) : Q6 (c • u) = c ^ 2 * Q6 u := by
  simp only [Q6, Pi.smul_apply, smul_eq_mul]; ring

lemma Q6_add (u v : V6) : Q6 (u + v) = Q6 u + Q6 v + B6 u v := by
  rw [B6_eq_polar]; ring

lemma B6_single_ne {p q : Fin 6} (hpq : p ≠ q) :
    B6 (Pi.single p (1 : F3)) (Pi.single q (1 : F3)) = 0 := by
  have h : ∀ a b : Fin 6, a ≠ b → B6 (Pi.single a (1 : F3)) (Pi.single b (1 : F3)) = 0 := by decide
  exact h p q hpq

lemma B6_type2_disjoint (r₁ r₂ c₁ c₂ : Fin 3) (d₁ d₂ : F3) (hr : r₁ ≠ r₂) (hc : c₁ ≠ c₂) :
    B6 (Pi.single (⟨r₁.1, by omega⟩ : Fin 6) (1 : F3) +
        d₁ • Pi.single (⟨c₁.1 + 3, by omega⟩ : Fin 6) (1 : F3))
       (Pi.single (⟨r₂.1, by omega⟩ : Fin 6) (1 : F3) +
        d₂ • Pi.single (⟨c₂.1 + 3, by omega⟩ : Fin 6) (1 : F3)) = 0 := by
  rw [B6_add_left, B6_add_right, B6_add_right, B6_smul_left, B6_smul_left, B6_smul_right, B6_smul_right]
  rw [B6_single_ne (by intro h; apply hr; ext; simpa using congr_arg Fin.val h)]
  rw [B6_single_ne (by intro h; have := congr_arg Fin.val h; simp at this; omega)]
  rw [B6_single_ne (by intro h; have := congr_arg Fin.val h; simp at this; omega)]
  rw [B6_single_ne (by intro h; apply hc; ext; have := congr_arg Fin.val h; simp at this; omega)]
  ring

lemma Q6_type2 (r c : Fin 3) (d : F3) (hd : d = 1 ∨ d = -1) :
    Q6 (Pi.single (⟨r.1, by omega⟩ : Fin 6) (1 : F3) +
        d • Pi.single (⟨c.1 + 3, by omega⟩ : Fin 6) (1 : F3)) = 0 := by
  have h : ∀ (a b : Fin 3) (e : F3), (e = 1 ∨ e = -1) →
      Q6 (Pi.single (⟨a.1, by omega⟩ : Fin 6) (1 : F3) +
          e • Pi.single (⟨b.1 + 3, by omega⟩ : Fin 6) (1 : F3)) = 0 := by decide
  exact h r c d hd

/-- Klein quadratic form `p₀₁p₂₃ - p₀₂p₁₃ + p₀₃p₁₂` on `𝔽₃⁶`. -/
def QKlein (p : V6) : F3 :=
  p 0 * p 1 - p 2 * p 3 + p 4 * p 5

/-- Explicit linear equivalence sending diagonal coordinates `(x, y)` to Pl\"ucker coordinates
`p₀₁ = x₁ + y₁, p₂₃ = x₁ - y₁, p₀₂ = y₂ + x₂, p₁₃ = y₂ - x₂, p₀₃ = x₃ + y₃, p₁₂ = x₃ - y₃`. -/
def diagToKlein : V6 ≃ₗ[F3] V6 :=
  { toFun := fun v => ![v 0 + v 3, v 0 - v 3, v 4 + v 1, v 4 - v 1, v 2 + v 5, v 2 - v 5]
    invFun := fun p => ![2 * (p 0 + p 1), 2 * (p 2 - p 3), 2 * (p 4 + p 5),
                         2 * (p 0 - p 1), 2 * (p 2 + p 3), 2 * (p 4 - p 5)]
    map_add' := fun u v => by
      ext i; fin_cases i <;> simp <;> ring
    map_smul' := fun c v => by
      ext i; fin_cases i <;> simp <;> ring
    left_inv := fun v => by
      have h4 : (4 : F3) = 1 := by decide
      ext i; fin_cases i <;> simp
      · linear_combination h4 * v 0
      · linear_combination h4 * v 1
      · linear_combination h4 * v 2
      · linear_combination h4 * v 3
      · linear_combination h4 * v 4
      · linear_combination h4 * v 5
    right_inv := fun p => by
      have h4 : (4 : F3) = 1 := by decide
      ext i; fin_cases i <;> simp
      · linear_combination h4 * p 0
      · linear_combination h4 * p 1
      · linear_combination h4 * p 2
      · linear_combination h4 * p 3
      · linear_combination h4 * p 4
      · linear_combination h4 * p 5 }

/-- **Proposition 1 (Klein-to-Diagonal Isometry)**: `QKlein (diagToKlein v) = Q6 v`. -/
theorem klein_to_diag_isometry (v : V6) : QKlein (diagToKlein v) = Q6 v := by
  simp only [QKlein, Q6, diagToKlein, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Canonical regular ovoid `Oreg` of `Q⁺(5, 3)`. -/
def Oreg : Fin 10 → V6 :=
  ![ ![1, 1, 1, 0, 0, 0],
     ![1, 1, -1, 0, 0, 0],
     ![1, -1, 1, 0, 0, 0],
     ![1, -1, -1, 0, 0, 0],
     ![1, 0, 0, 1, 0, 0],
     ![1, 0, 0, -1, 0, 0],
     ![0, 1, 0, 1, 0, 0],
     ![0, 1, 0, -1, 0, 0],
     ![0, 0, 1, 1, 0, 0],
     ![0, 0, 1, -1, 0, 0] ]

/-- Canonical Hall ovoid `Ohall` of `Q⁺(5, 3)`. -/
def Ohall : Fin 10 → V6 :=
  ![ ![1, 1, 1, 0, 0, 0],
     ![1, 1, -1, 0, 0, 0],
     ![1, -1, 1, 0, 0, 0],
     ![1, -1, -1, 0, 0, 0],
     ![1, 0, 0, 1, 0, 0],
     ![1, 0, 0, -1, 0, 0],
     ![1, 0, 0, 0, 1, 0],
     ![1, 0, 0, 0, -1, 0],
     ![1, 0, 0, 0, 0, 1],
     ![1, 0, 0, 0, 0, -1] ]

/-- A 10-point ovoid of `Q⁺(5, 3)`: 10 nonzero isotropic vectors pairwise non-orthogonal under `B6`. -/
def IsOvoid (O : Fin 10 → V6) : Prop :=
  (∀ i, O i ≠ 0 ∧ Q6 (O i) = 0) ∧ (∀ i j, i ≠ j → B6 (O i) (O j) ≠ 0)

/-- A `±`-isometry of `(𝔽₃⁶, Q6)`: a linear automorphism sending `Q6 ↦ s * Q6` (`s ∈ {±1}`). -/
def IsPmIsometry (T : V6 ≃ₗ[F3] V6) : Prop :=
  ∃ s : F3, (s = 1 ∨ s = -1) ∧ ∀ v : V6, Q6 (T v) = s * Q6 v

lemma IsPmIsometry.comp {T₁ T₂ : V6 ≃ₗ[F3] V6} (h1 : IsPmIsometry T₁) (h2 : IsPmIsometry T₂) :
    IsPmIsometry (T₁.trans T₂) := by
  rcases h1 with ⟨s₁, hs₁, hQ1⟩
  rcases h2 with ⟨s₂, hs₂, hQ2⟩
  refine ⟨s₂ * s₁, ?_, fun v => by simp [hQ2, hQ1, mul_assoc]⟩
  rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> decide

lemma IsPmIsometry.B6_eq {T : V6 ≃ₗ[F3] V6} (h : IsPmIsometry T) :
    ∃ s : F3, (s = 1 ∨ s = -1) ∧ ∀ u v : V6, B6 (T u) (T v) = s * B6 u v := by
  rcases h with ⟨s, hs, hQ⟩
  refine ⟨s, hs, fun u v => ?_⟩
  rw [B6_eq_polar, B6_eq_polar, ← map_add, hQ, hQ, hQ]; ring

lemma Oreg_isOvoid : IsOvoid Oreg := by
  constructor
  · intro i; fin_cases i <;> decide
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all <;> decide

lemma Ohall_isOvoid : IsOvoid Ohall := by
  constructor
  · intro i; fin_cases i <;> decide
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all <;> decide

/-! ### Lemma 3 (`lem:plucker_q3`): Diagonal-Basis Pl\"ucker Rigidity on `Q⁺(5, 3)` -/

/-- **Lemma 3(a) (`lem:plucker_q3`)**: Every linear dependence among the 10 vectors of `Ohall`
in `𝔽₃⁶` has **even** support size (never 9). -/
theorem ohall_dependence_even_support (c : Fin 10 → F3)
    (hdep : ∑ i : Fin 10, c i • Ohall i = 0) :
    Even (Finset.univ.filter (fun i : Fin 10 => c i ≠ 0)).card := by
  have hcoord : ∀ k : Fin 6, (∑ i : Fin 10, c i • Ohall i) k = 0 := fun k => by
    rw [hdep]; rfl
  have hsum10 : ∀ (g : Fin 10 → F3),
      (∑ i : Fin 10, g i) = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 + g 9 := fun g => by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, add_zero, add_assoc]
    rfl
  -- Reading coordinates y₁ (3), y₂ (4), y₃ (5), x₂ (1), x₃ (2)
  have hcoord' : ∀ k : Fin 6,
      c 0 * Ohall 0 k + c 1 * Ohall 1 k + c 2 * Ohall 2 k + c 3 * Ohall 3 k +
      c 4 * Ohall 4 k + c 5 * Ohall 5 k + c 6 * Ohall 6 k + c 7 * Ohall 7 k +
      c 8 * Ohall 8 k + c 9 * Ohall 9 k = 0 := fun k => by
    have := hcoord k
    rw [Finset.sum_apply] at this
    simpa only [Pi.smul_apply, smul_eq_mul, hsum10] using this
  have h3 := hcoord' 3
  have h4 := hcoord' 4
  have h5 := hcoord' 5
  have h1 := hcoord' 1
  have h2 := hcoord' 2
  have hOh : Ohall 0 1 = 1 ∧ Ohall 1 1 = 1 ∧ Ohall 2 1 = -1 ∧ Ohall 3 1 = -1 ∧
      Ohall 4 1 = 0 ∧ Ohall 5 1 = 0 ∧ Ohall 6 1 = 0 ∧ Ohall 7 1 = 0 ∧ Ohall 8 1 = 0 ∧ Ohall 9 1 = 0 ∧
      Ohall 0 2 = 1 ∧ Ohall 1 2 = -1 ∧ Ohall 2 2 = 1 ∧ Ohall 3 2 = -1 ∧
      Ohall 4 2 = 0 ∧ Ohall 5 2 = 0 ∧ Ohall 6 2 = 0 ∧ Ohall 7 2 = 0 ∧ Ohall 8 2 = 0 ∧ Ohall 9 2 = 0 ∧
      Ohall 0 3 = 0 ∧ Ohall 1 3 = 0 ∧ Ohall 2 3 = 0 ∧ Ohall 3 3 = 0 ∧
      Ohall 4 3 = 1 ∧ Ohall 5 3 = -1 ∧ Ohall 6 3 = 0 ∧ Ohall 7 3 = 0 ∧ Ohall 8 3 = 0 ∧ Ohall 9 3 = 0 ∧
      Ohall 0 4 = 0 ∧ Ohall 1 4 = 0 ∧ Ohall 2 4 = 0 ∧ Ohall 3 4 = 0 ∧
      Ohall 4 4 = 0 ∧ Ohall 5 4 = 0 ∧ Ohall 6 4 = 1 ∧ Ohall 7 4 = -1 ∧ Ohall 8 4 = 0 ∧ Ohall 9 4 = 0 ∧
      Ohall 0 5 = 0 ∧ Ohall 1 5 = 0 ∧ Ohall 2 5 = 0 ∧ Ohall 3 5 = 0 ∧
      Ohall 4 5 = 0 ∧ Ohall 5 5 = 0 ∧ Ohall 6 5 = 0 ∧ Ohall 7 5 = 0 ∧ Ohall 8 5 = 1 ∧ Ohall 9 5 = -1 := by
    decide
  rcases hOh with ⟨h01, h11, h21, h31, h41, h51, h61, h71, h81, h91,
    h02, h12, h22, h32, h42, h52, h62, h72, h82, h92,
    h03, h13, h23, h33, h43, h53, h63, h73, h83, h93,
    h04, h14, h24, h34, h44, h54, h64, h74, h84, h94,
    h05, h15, h25, h35, h45, h55, h65, h75, h85, h95⟩
  rw [h01, h11, h21, h31, h41, h51, h61, h71, h81, h91] at h1
  rw [h02, h12, h22, h32, h42, h52, h62, h72, h82, h92] at h2
  rw [h03, h13, h23, h33, h43, h53, h63, h73, h83, h93] at h3
  rw [h04, h14, h24, h34, h44, h54, h64, h74, h84, h94] at h4
  rw [h05, h15, h25, h35, h45, h55, h65, h75, h85, h95] at h5
  -- Deduce the 5 paired equalities: c 0 = c 3, c 1 = c 2, c 4 = c 5, c 6 = c 7, c 8 = c 9
  have hp1 : c 4 = c 5 := by
    have : c 4 - c 5 = 0 := by linear_combination h3
    exact sub_eq_zero.mp this
  have hp2 : c 6 = c 7 := by
    have : c 6 - c 7 = 0 := by linear_combination h4
    exact sub_eq_zero.mp this
  have hp3 : c 8 = c 9 := by
    have : c 8 - c 9 = 0 := by linear_combination h5
    exact sub_eq_zero.mp this
  have hp4 : c 0 = c 3 := by
    have : 2 * (c 0 - c 3) = 0 := by linear_combination h1 + h2
    have h20 : (2 : F3) ≠ 0 := by decide
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h20)
  have hp5 : c 1 = c 2 := by
    have : 2 * (c 1 - c 2) = 0 := by linear_combination h1 - h2
    have h20 : (2 : F3) ≠ 0 := by decide
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h20)
  -- Partition Fin 10 into 5 pairs: {0,3}, {1,2}, {4,5}, {6,7}, {8,9}
  let supp := Finset.univ.filter (fun i : Fin 10 => c i ≠ 0)
  have hcard : supp.card =
      (if c 0 ≠ 0 then 2 else 0) + (if c 1 ≠ 0 then 2 else 0) +
      (if c 4 ≠ 0 then 2 else 0) + (if c 6 ≠ 0 then 2 else 0) +
      (if c 8 ≠ 0 then 2 else 0) := by
    have hsum_ind : supp.card = ∑ i : Fin 10, if c i ≠ 0 then 1 else 0 := by
      rw [Finset.card_filter]
    have hsum10_nat : ∀ (g : Fin 10 → ℕ),
        (∑ i : Fin 10, g i) = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 + g 9 := fun g => by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one,
        Fin.succ_one_eq_two, add_zero, add_assoc]
      rfl
    rw [hsum_ind, hsum10_nat]
    rw [← hp4, ← hp5, ← hp1, ← hp2, ← hp3]
    have h2 (p : Prop) [Decidable p] :
        (if p then (1 : ℕ) else 0) + (if p then 1 else 0) = if p then 2 else 0 := by
      split_ifs <;> rfl
    linarith [h2 (c 0 ≠ 0), h2 (c 1 ≠ 0), h2 (c 4 ≠ 0), h2 (c 6 ≠ 0), h2 (c 8 ≠ 0)]
  rw [hcard]
  have hev : ∀ (P : Prop) [Decidable P], Even (if P then (2 : ℕ) else 0) := fun P _ => by
    split_ifs
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩
  exact (((hev _).add (hev _)).add (hev _)).add (hev _) |>.add (hev _)

/-- Corollary of Lemma 3(a): `Ohall` admits no weight-9 linear dependence. -/
theorem ohall_no_weight9_dependence (c : Fin 10 → F3)
    (hdep : ∑ i : Fin 10, c i • Ohall i = 0) :
    (Finset.univ.filter (fun i : Fin 10 => c i ≠ 0)).card ≠ 9 := by
  have hev := ohall_dependence_even_support c hdep
  rintro h9
  rw [h9] at hev
  rcases hev with ⟨k, hk⟩
  omega

/-- The Paley graph `P(9) = K₃ □ K₃` on `F3 × F3`, encoded as a `{±1}`-valued symmetric matrix
with `-1` on rows/columns and `+1` on non-adjacent pairs (`0` on the diagonal). -/
def paley9 (x y : F3 × F3) : F3 :=
  if x = y then 0 else if x.1 = y.1 ∨ x.2 = y.2 then -1 else 1

/-- Orthogonal reflection `r_w(z) = z - (B6 z w / Q6 w) • w` for non-isotropic `w`. -/
def orthoRefl (w : V6) (hw : Q6 w ≠ 0) : V6 ≃ₗ[F3] V6 :=
  { toFun := fun z => z - (B6 z w / Q6 w) • w
    invFun := fun z => z - (B6 z w / Q6 w) • w
    map_add' := fun u v => by
      ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, B6_add_left]
      ring
    map_smul' := fun c v => by
      ext i; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, RingHom.id_apply, B6_smul_left]
      ring
    left_inv := fun z => by
      have h1 : B6 (z - (B6 z w / Q6 w) • w) w = -B6 z w := by
        rw [sub_eq_add_neg, B6_add_left, ← neg_smul, B6_smul_left, B6_self]
        have hdiv : -(B6 z w / Q6 w) * (2 * Q6 w) = -2 * B6 z w := by
          field_simp
        rw [hdiv]
        -- In F3, 1 + (-2) = -1
        have : (1 : F3) + (-2 : F3) = -1 := by decide
        calc B6 z w + -2 * B6 z w = (1 + -2) * B6 z w := by ring
          _ = -1 * B6 z w := by rw [this]
          _ = -B6 z w := by ring
      dsimp only
      rw [h1]
      ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    right_inv := fun z => by
      have h1 : B6 (z - (B6 z w / Q6 w) • w) w = -B6 z w := by
        rw [sub_eq_add_neg, B6_add_left, ← neg_smul, B6_smul_left, B6_self]
        have hdiv : -(B6 z w / Q6 w) * (2 * Q6 w) = -2 * B6 z w := by field_simp
        rw [hdiv]
        have : (1 : F3) + (-2 : F3) = -1 := by decide
        calc B6 z w + -2 * B6 z w = (1 + -2) * B6 z w := by ring
          _ = -1 * B6 z w := by rw [this]
          _ = -B6 z w := by ring
      dsimp only
      rw [h1]
      ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring }

lemma orthoRefl_Q6 (w : V6) (hw : Q6 w ≠ 0) (z : V6) : Q6 (orthoRefl w hw z) = Q6 z := by
  show Q6 (z - (B6 z w / Q6 w) • w) = Q6 z
  rw [sub_eq_add_neg, Q6_add, ← neg_smul, Q6_smul, B6_smul_right]
  have hcancel : (-(B6 z w / Q6 w)) ^ 2 * Q6 w + -(B6 z w / Q6 w) * B6 z w = 0 := by
    field_simp; ring
  rw [add_assoc, hcancel, add_zero]

lemma orthoRefl_B6 (w : V6) (hw : Q6 w ≠ 0) (u v : V6) :
    B6 (orthoRefl w hw u) (orthoRefl w hw v) = B6 u v := by
  rw [B6_eq_polar, B6_eq_polar, ← map_add, orthoRefl_Q6, orthoRefl_Q6, orthoRefl_Q6]

/-- Affine chart `P(m) = (1, m₁, m₂, m₁² + m₂²)` of `Oreg \ {e₁ - f₁}`. -/
def oregAffine (m : F3 × F3) : V6 :=
  -- Inverse of z₀ = x₁ + y₁, z₁ = x₂, z₂ = x₃, z₃ = y₁ - x₁:
  -- x₁ = 2(z₀ - z₃) = 2(1 - m₁² - m₂²), x₂ = m₁, x₃ = m₂, y₁ = 2(z₀ + z₃) = 2(1 + m₁² + m₂²), y₂ = 0, y₃ = 0
  ![2 * (1 - (m.1 ^ 2 + m.2 ^ 2)), m.1, m.2, 2 * (1 + (m.1 ^ 2 + m.2 ^ 2)), 0, 0]

lemma oregAffine_B6 (x y : F3 × F3) :
    B6 (oregAffine x) (oregAffine y) = -((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) := by
  simp only [B6, oregAffine, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h15 : (15 : F3) = 0 := by decide
  linear_combination -h15 * (x.1 ^ 2 + x.2 ^ 2 + y.1 ^ 2 + y.2 ^ 2)

lemma oregAffine_B6_eq_paley (x y : F3 × F3) :
    B6 (oregAffine x) (oregAffine y) = paley9 x y := by
  rw [oregAffine_B6]
  rcases x with ⟨x₁, x₂⟩
  rcases y with ⟨y₁, y₂⟩
  fin_cases x₁ <;> fin_cases x₂ <;> fin_cases y₁ <;> fin_cases y₂ <;> decide

lemma oregAffine_sum_zero : ∑ m : F3 × F3, oregAffine m = 0 := by
  ext i; fin_cases i <;> decide

/-- Uniqueness of nowhere-zero linear dependence on the 9 affine points `oregAffine`. -/
lemma oregAffine_unique_dep (c : F3 × F3 → F3) (hc_ne : ∀ m, c m ≠ 0)
    (hdep : ∑ m : F3 × F3, c m • oregAffine m = 0) :
    (∀ m, c m = 1) ∨ (∀ m, c m = -1) := by
  -- Set S = {m | c m = 2} so c m = 1 + 1_S(m) in F3
  let S : Finset (F3 × F3) := Finset.univ.filter (fun m => c m = 2)
  have hc_eq : ∀ m, c m = 1 + if m ∈ S then 1 else 0 := by
    intro m
    have h1 : c m = 1 ∨ c m = 2 := by
      have hm := hc_ne m
      have haux : ∀ a : F3, a ≠ 0 → a = 1 ∨ a = 2 := by decide
      exact haux (c m) hm
    rcases h1 with h | h
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, h]
      have : (1 : F3) ≠ 2 := by decide
      simp [this]
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, h, ↓reduceIte]
      decide
  -- Subtracting ∑ oregAffine m = 0 gives ∑_{m ∈ S} oregAffine m = 0
  have hS_sum : ∑ m ∈ S, oregAffine m = 0 := by
    have h1 : ∑ m : F3 × F3, c m • oregAffine m =
        (∑ m : F3 × F3, oregAffine m) + ∑ m ∈ S, oregAffine m := by
      have h2 : ∑ m : F3 × F3, c m • oregAffine m =
          ∑ m : F3 × F3, (oregAffine m + if m ∈ S then oregAffine m else 0) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [hc_eq m, add_smul, one_smul]
        split_ifs <;> simp
      rw [h2, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter]
    rw [hdep, oregAffine_sum_zero, zero_add] at h1
    exact h1.symm
  -- Reading z₀ = x₁ + y₁ = 1, x₂ = m.1, x₃ = m.2, z₃ = y₁ - x₁ = m₁² + m₂²:
  have hS_card0 : (S.card : F3) = 0 := by
    have h0 := congr_fun hS_sum 0
    have h3 := congr_fun hS_sum 3
    simp only [Finset.sum_apply, Pi.zero_apply, oregAffine, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h0 h3
    have hadd : ∑ m ∈ S, (2 * (1 - (m.1 ^ 2 + m.2 ^ 2)) + 2 * (1 + (m.1 ^ 2 + m.2 ^ 2))) = 0 := by
      rw [Finset.sum_add_distrib, h0, h3, add_zero]
    have hsimp : ∑ m ∈ S, (2 * (1 - (m.1 ^ 2 + m.2 ^ 2)) + 2 * (1 + (m.1 ^ 2 + m.2 ^ 2))) =
        (S.card : F3) := by
      calc _ = ∑ _m ∈ S, (1 : F3) := Finset.sum_congr rfl fun m _ => by
            have : (4 : F3) = 1 := by decide
            linear_combination this
        _ = (S.card : F3) := by simp
    rw [← hsimp]; exact hadd
  have hS_norm : ∑ m ∈ S, (m.1 ^ 2 + m.2 ^ 2) = 0 := by
    have h0 := congr_fun hS_sum 0
    have h3 := congr_fun hS_sum 3
    simp only [Finset.sum_apply, Pi.zero_apply, oregAffine, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h0 h3
    have hsub : ∑ m ∈ S, (2 * (1 + (m.1 ^ 2 + m.2 ^ 2)) - 2 * (1 - (m.1 ^ 2 + m.2 ^ 2))) = 0 := by
      rw [Finset.sum_sub_distrib, h3, h0, sub_self]
    have hsimp : ∑ m ∈ S, (2 * (1 + (m.1 ^ 2 + m.2 ^ 2)) - 2 * (1 - (m.1 ^ 2 + m.2 ^ 2))) =
        ∑ m ∈ S, (m.1 ^ 2 + m.2 ^ 2) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      have : (4 : F3) = 1 := by decide
      linear_combination this * (m.1 ^ 2 + m.2 ^ 2)
    rw [← hsimp]; exact hsub
  have hS_sum1 : ∑ m ∈ S, m.1 = 0 := by
    have h1 := congr_fun hS_sum 1
    simpa [Finset.sum_apply, oregAffine] using h1
  have hS_sum2 : ∑ m ∈ S, m.2 = 0 := by
    have h2 := congr_fun hS_sum 2
    simpa [Finset.sum_apply, oregAffine] using h2
  -- Show no 3-element subset of F3 × F3 has sum = (0,0) and norm sum = 0
  have hno3 : ∀ T : Finset (F3 × F3), T.card = 3 →
      ∑ m ∈ T, m.1 = 0 → ∑ m ∈ T, m.2 = 0 → ∑ m ∈ T, (m.1 ^ 2 + m.2 ^ 2) ≠ 0 := by
    intro T hT h1 h2
    rw [Finset.card_eq_three] at hT
    rcases hT with ⟨a, b, e, hab, hae, hbe, rfl⟩
    simp only [Finset.sum_insert (by simp [hab, hae] : a ∉ ({b, e} : Finset _)),
      Finset.sum_insert (Finset.notMem_singleton.mpr hbe), Finset.sum_singleton] at h1 h2 ⊢
    -- Since a + b + e = 0 in F3², b - a = e - b = d ≠ 0, so a, b, e = a, a+d, a+2d
    have hne : (b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2 ≠ 0 := by
      have hne_pair : b ≠ a := hab.symm
      rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
      fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;> simp_all <;> decide
    have he1 : e.1 = -a.1 - b.1 := by linear_combination h1
    have he2 : e.2 = -a.2 - b.2 := by linear_combination h2
    rw [he1, he2]
    have hident : (a.1 ^ 2 + a.2 ^ 2) + ((b.1 ^ 2 + b.2 ^ 2) + ((-a.1 - b.1) ^ 2 + (-a.2 - b.2) ^ 2)) =
        -((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2) := by
      have h30 : (3 : F3) = 0 := by decide
      linear_combination h30 * (a.1 ^ 2 + a.2 ^ 2 + b.1 ^ 2 + b.2 ^ 2)
    rw [hident]
    exact neg_ne_zero.mpr hne
  -- Since |S| ∈ {0, 3, 6, 9} (mod 3 = 0, ≤ 9), rule out 3 and 6 (via Sᶜ)
  have hS_le : S.card ≤ 9 := by
    have := Finset.card_le_univ S
    simpa using this
  have hS_mod : S.card % 3 = 0 := by
    have := (ZMod.natCast_eq_zero_iff S.card 3).mp hS_card0
    omega
  have h0_or_9 : S.card = 0 ∨ S.card = 9 := by
    by_contra hneither
    have h3_or_6 : S.card = 3 ∨ S.card = 6 := by omega
    rcases h3_or_6 with h3 | h6
    · exact hno3 S h3 hS_sum1 hS_sum2 hS_norm
    · -- Complement Sᶜ has card 3 and same zero sums!
      have hSc_card : Sᶜ.card = 3 := by rw [Finset.card_compl]; simp [h6]
      have hall1 : ∑ m : F3 × F3, m.1 = 0 := by decide
      have hall2 : ∑ m : F3 × F3, m.2 = 0 := by decide
      have halln : ∑ m : F3 × F3, (m.1 ^ 2 + m.2 ^ 2) = 0 := by decide
      have hSc1 : ∑ m ∈ Sᶜ, m.1 = 0 := by
        have := Finset.sum_add_sum_compl S (fun m : F3 × F3 => m.1)
        rw [hS_sum1, zero_add, hall1] at this; exact this
      have hSc2 : ∑ m ∈ Sᶜ, m.2 = 0 := by
        have := Finset.sum_add_sum_compl S (fun m : F3 × F3 => m.2)
        rw [hS_sum2, zero_add, hall2] at this; exact this
      have hScn : ∑ m ∈ Sᶜ, (m.1 ^ 2 + m.2 ^ 2) = 0 := by
        have := Finset.sum_add_sum_compl S (fun m : F3 × F3 => m.1 ^ 2 + m.2 ^ 2)
        rw [hS_norm, zero_add, halln] at this; exact this
      exact hno3 Sᶜ hSc_card hSc1 hSc2 hScn
  rcases h0_or_9 with h0 | h9
  · left
    intro m
    have hm : m ∉ S := by rw [Finset.card_eq_zero.mp h0]; simp
    rw [hc_eq m, if_neg hm, add_zero]
  · right
    intro m
    have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using h9)
    have hm : m ∈ S := by rw [hSuniv]; exact Finset.mem_univ m
    rw [hc_eq m, if_pos hm]; decide

/-- Explicit bijection between `{i : Fin 10 // i ≠ 5}` (dropping `e₁ - f₁ = Oreg 5`)
and `F3 × F3`, matching `Oreg` up to `±1` with `oregAffine`. -/
lemma oreg_drop5_matches_affine :
    ∃ (e : {i : Fin 10 // i ≠ 5} ≃ F3 × F3) (s : {i : Fin 10 // i ≠ 5} → F3),
      (∀ i, s i = 1 ∨ s i = -1) ∧
      ∀ i, s i • Oreg i.1 = oregAffine (e i) := by
  let f : Fin 10 → F3 × F3 :=
    ![ (1, 1), (1, -1), (-1, 1), (-1, -1), (0, 0), (0, 0), (1, 0), (2, 0), (0, 1), (0, 2) ]
  let sg : Fin 10 → F3 := ![1, 1, 1, 1, -1, 1, 1, -1, 1, -1]
  have hmatch : ∀ i : Fin 10, i ≠ 5 → sg i • Oreg i = oregAffine (f i) := by decide
  have hinj : Function.Injective (fun i : {i : Fin 10 // i ≠ 5} => f i.1) := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩ heq
    have haux : ∀ a b : Fin 10, a ≠ 5 → b ≠ 5 → f a = f b → a = b := by decide
    exact Subtype.ext (haux i j hi hj heq)
  let e : {i : Fin 10 // i ≠ 5} ≃ F3 × F3 :=
    Equiv.ofBijective (fun i => f i.1)
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by decide⟩)
  have hsg : ∀ i : Fin 10, sg i = 1 ∨ sg i = -1 := by decide
  refine ⟨e, fun i => sg i.1, fun ⟨i, _⟩ => hsg i, fun ⟨i, hi⟩ => hmatch i hi⟩

/-- Orthogonal reflection `orthoRefl (Oreg k - Oreg 5)` swaps `Oreg k` and `Oreg 5` and maps
`Oreg` onto itself up to `±1`. -/
lemma oreg_transitive_to_5 (k : Fin 10) :
    ∃ (T : V6 ≃ₗ[F3] V6) (π : Equiv.Perm (Fin 10)) (s : Fin 10 → F3),
      (∀ u v, B6 (T u) (T v) = B6 u v) ∧
      π k = 5 ∧
      (∀ i, s i = 1 ∨ s i = -1) ∧
      ∀ i, T (Oreg i) = s i • Oreg (π i) := by
  by_cases hk : k = 5
  · subst hk
    exact ⟨LinearEquiv.refl F3 V6, Equiv.refl _, fun _ => 1, fun _ _ => rfl, rfl,
      fun _ => Or.inl rfl, fun i => by simp⟩
  · -- Use orthogonal reflection across w = Oreg k - Oreg 5
    have hQw_all : ∀ k : Fin 10, k ≠ 5 → Q6 (Oreg k - Oreg 5) ≠ 0 := by decide
    have hQw : Q6 (Oreg k - Oreg 5) ≠ 0 := hQw_all k hk
    let T := orthoRefl (Oreg k - Oreg 5) hQw
    have hTB : ∀ u v, B6 (T u) (T v) = B6 u v := orthoRefl_B6 _ hQw
    have hinv_f3 : ∀ x : F3, x ≠ 0 → x⁻¹ = x := fun x hx => by
      have h : ∀ a : F3, a ≠ 0 → a = 1 ∨ a = -1 := by decide
      rcases h x hx with rfl | rfl <;> simp
    have hT_mem_all : ∀ k : Fin 10, k ≠ 5 → ∀ i : Fin 10,
        ∃ j : Fin 10, ∃ ε : F3, (ε = 1 ∨ ε = -1) ∧
          Oreg i - (B6 (Oreg i) (Oreg k - Oreg 5) * Q6 (Oreg k - Oreg 5)) • (Oreg k - Oreg 5) = ε • Oreg j := by
      decide
    have hT_mem : ∀ i : Fin 10, ∃ j : Fin 10, ∃ ε : F3, (ε = 1 ∨ ε = -1) ∧ T (Oreg i) = ε • Oreg j := fun i => by
      obtain ⟨j, ε, hε, hEq⟩ := hT_mem_all k hk i
      refine ⟨j, ε, hε, ?_⟩
      show Oreg i - (B6 (Oreg i) (Oreg k - Oreg 5) / Q6 (Oreg k - Oreg 5)) • (Oreg k - Oreg 5) = ε • Oreg j
      rw [div_eq_mul_inv, hinv_f3 _ hQw]
      exact hEq
    have hTk_all : ∀ k : Fin 10, k ≠ 5 →
        ∃ ε : F3, (ε = 1 ∨ ε = -1) ∧
          Oreg k - (B6 (Oreg k) (Oreg k - Oreg 5) * Q6 (Oreg k - Oreg 5)) • (Oreg k - Oreg 5) = ε • Oreg 5 := by
      decide
    have hTk : ∃ ε : F3, (ε = 1 ∨ ε = -1) ∧ T (Oreg k) = ε • Oreg 5 := by
      obtain ⟨ε, hε, hEq⟩ := hTk_all k hk
      refine ⟨ε, hε, ?_⟩
      show Oreg k - (B6 (Oreg k) (Oreg k - Oreg 5) / Q6 (Oreg k - Oreg 5)) • (Oreg k - Oreg 5) = ε • Oreg 5
      rw [div_eq_mul_inv, hinv_f3 _ hQw]
      exact hEq
    choose π_fn s hs hTeq using hT_mem
    have hπ_inj : Function.Injective π_fn := by
      intro i j hij
      by_contra hne
      have hBne : B6 (Oreg i) (Oreg j) ≠ 0 := Oreg_isOvoid.2 i j hne
      rw [← hTB, hTeq i, hTeq j, hij, B6_smul_left, B6_smul_right, B6_self,
        (Oreg_isOvoid.1 (π_fn j)).2] at hBne
      simp at hBne
    let π : Equiv.Perm (Fin 10) := Equiv.ofBijective π_fn ⟨hπ_inj, Finite.injective_iff_surjective.mp hπ_inj⟩
    have hπk : π k = 5 := by
      obtain ⟨ε, hε, hTk_eq⟩ := hTk
      by_contra hne
      have hBne : B6 (Oreg (π k)) (Oreg 5) ≠ 0 := Oreg_isOvoid.2 (π k) 5 hne
      have h1 : B6 (s k • Oreg (π k)) (ε • Oreg 5) = 0 := by
        have hπ_eq : π k = π_fn k := Equiv.ofBijective_apply _ _ k
        rw [hπ_eq, ← hTeq k, ← hTk_eq, B6_self, orthoRefl_Q6, (Oreg_isOvoid.1 k).2, mul_zero]
      rw [B6_smul_left, B6_smul_right] at h1
      have hs0 : s k ≠ 0 := by rcases hs k with h | h <;> rw [h] <;> decide
      have hε0 : ε ≠ 0 := by rcases hε with h | h <;> rw [h] <;> decide
      exact hBne ((mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hs0)).resolve_left hε0)
    exact ⟨T, π, s, hTB, hπk, hs, hTeq⟩

/-- **Lemma 3(b) (`lem:plucker_q3`)**:
Every 9-subset of `Oreg` (dropping any `k : Fin 10`) admits a **unique** nowhere-zero linear
dependence `c` in `𝔽₃⁶` up to a global sign `±1`, and for this dependence the scaled bilinear
form `(i, j) ↦ B6 (c i • Oreg i) (c j • Oreg j)` is isomorphic to the Paley graph `P(9) = K₃ □ K₃`. -/
theorem oreg_nine_subset_unique_dep_and_paley (k : Fin 10) :
    ∃ c₀ : {i : Fin 10 // i ≠ k} → F3,
      (∀ i, c₀ i ≠ 0) ∧
      (∑ i : {i : Fin 10 // i ≠ k}, c₀ i • Oreg i.1 = 0) ∧
      (∀ c : {i : Fin 10 // i ≠ k} → F3, (∀ i, c i ≠ 0) →
        (∑ i : {i : Fin 10 // i ≠ k}, c i • Oreg i.1 = 0) →
        (∀ i, c i = c₀ i) ∨ (∀ i, c i = -c₀ i)) ∧
      ∃ e : {i : Fin 10 // i ≠ k} ≃ F3 × F3,
        ∀ i j : {i : Fin 10 // i ≠ k},
          B6 (c₀ i • Oreg i.1) (c₀ j • Oreg j.1) = paley9 (e i) (e j) := by
  obtain ⟨T, π, s, hTB, hπk, hs, hTeq⟩ := oreg_transitive_to_5 k
  obtain ⟨e5, s5, hs5, h5eq⟩ := oreg_drop5_matches_affine
  -- Bijection {i // i ≠ k} ≃ {j // j ≠ 5} via π
  let eπ : {i : Fin 10 // i ≠ k} ≃ {j : Fin 10 // j ≠ 5} :=
    { toFun := fun i => ⟨π i.1, fun h => i.2 (π.injective (h.trans hπk.symm))⟩
      invFun := fun j => ⟨π.symm j.1, fun h => j.2 (by
        have h1 : π (π.symm j.1) = π k := congr_arg π h
        rw [π.apply_symm_apply, hπk] at h1; exact h1)⟩
      left_inv := fun i => Subtype.ext (π.symm_apply_apply i.1)
      right_inv := fun j => Subtype.ext (π.apply_symm_apply j.1) }
  let e : {i : Fin 10 // i ≠ k} ≃ F3 × F3 := eπ.trans e5
  -- For each i ≠ k, T (s i * s5 (eπ i) • Oreg i) = oregAffine (e i) (since s i ^ 2 = 1)
  let c₀ : {i : Fin 10 // i ≠ k} → F3 := fun i => s i.1 * s5 (eπ i)
  have hc₀_sign : ∀ i, c₀ i = 1 ∨ c₀ i = -1 := fun i => by
    rcases hs i.1 with h1 | h1 <;> rcases hs5 (eπ i) with h2 | h2 <;> simp [c₀, h1, h2]
  have hc₀_ne : ∀ i, c₀ i ≠ 0 := fun i => by
    rcases hc₀_sign i with h | h <;> rw [h] <;> decide
  have hT_c₀ : ∀ i : {i : Fin 10 // i ≠ k}, T (c₀ i • Oreg i.1) = oregAffine (e i) := by
    intro i
    rw [map_smul, hTeq i.1, smul_smul]
    have hsq : s i.1 * s i.1 = 1 := by rcases hs i.1 with h | h <;> rw [h] <;> decide
    have hsc : c₀ i * s i.1 = s5 (eπ i) := by
      dsimp only [c₀]; rw [mul_comm (s i.1), mul_assoc, hsq, mul_one]
    rw [hsc]
    exact h5eq (eπ i)
  refine ⟨c₀, hc₀_ne, ?_, ?_, e, ?_⟩
  · -- ∑ c₀ i • Oreg i = 0 (apply injective T)
    apply T.injective
    rw [map_sum, map_zero]
    calc ∑ i : {i : Fin 10 // i ≠ k}, T (c₀ i • Oreg i.1)
        = ∑ i : {i : Fin 10 // i ≠ k}, oregAffine (e i) := Finset.sum_congr rfl (fun i _ => hT_c₀ i)
      _ = ∑ m : F3 × F3, oregAffine m := Equiv.sum_comp e oregAffine
      _ = 0 := oregAffine_sum_zero
  · -- Uniqueness up to ±1
    intro c hc_ne hdep
    -- Apply T to ∑ c i • Oreg i = 0; since c i = (c i / c₀ i) * c₀ i, get dependence on oregAffine
    let c' : F3 × F3 → F3 := fun m => c (e.symm m) * c₀ (e.symm m)
    have hc'_ne : ∀ m, c' m ≠ 0 := fun m => mul_ne_zero (hc_ne _) (hc₀_ne _)
    have hc'_dep : ∑ m : F3 × F3, c' m • oregAffine m = 0 := by
      have h1 : ∑ i : {i : Fin 10 // i ≠ k}, (c i * c₀ i) • oregAffine (e i) = 0 := by
        have h2 : ∑ i : {i : Fin 10 // i ≠ k}, T (c i • Oreg i.1) = 0 := by
          rw [← map_sum, hdep, map_zero]
        rw [← h2]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← hT_c₀ i, ← map_smul, smul_smul]
        have hsq : c₀ i * c₀ i = 1 := by rcases hc₀_sign i with h | h <;> rw [h] <;> decide
        rw [mul_assoc, hsq, mul_one]
      rw [← Equiv.sum_comp e.symm (fun i => (c i * c₀ i) • oregAffine (e i))] at h1
      simpa [c'] using h1
    rcases oregAffine_unique_dep c' hc'_ne hc'_dep with hpos | hneg
    · left
      intro i
      have h1 := hpos (e i)
      simp only [c', Equiv.symm_apply_apply] at h1
      have hsq : c₀ i * c₀ i = 1 := by rcases hc₀_sign i with h | h <;> rw [h] <;> decide
      calc c i = c i * (c₀ i * c₀ i) := by rw [hsq, mul_one]
        _ = (c i * c₀ i) * c₀ i := (mul_assoc _ _ _).symm
        _ = 1 * c₀ i := by rw [h1]
        _ = c₀ i := one_mul _
    · right
      intro i
      have h1 := hneg (e i)
      simp only [c', Equiv.symm_apply_apply] at h1
      have hsq : c₀ i * c₀ i = 1 := by rcases hc₀_sign i with h | h <;> rw [h] <;> decide
      calc c i = c i * (c₀ i * c₀ i) := by rw [hsq, mul_one]
        _ = (c i * c₀ i) * c₀ i := (mul_assoc _ _ _).symm
        _ = (-1) * c₀ i := by rw [h1]
        _ = -c₀ i := by ring
  · -- Bilinear form equals paley9
    intro i j
    rw [← hTB, hT_c₀ i, hT_c₀ j, oregAffine_B6_eq_paley]

/-! ### Proposition 1 (`prop:ovoids`): Full Diagonal Classification of `Q⁺(5, 3)` Ovoids -/

/-- Helper: every nonzero element of `F3` squares to `1`. -/
lemma f3_sq_eq_one {x : F3} (hx : x ≠ 0) : x * x = 1 := by
  have h : ∀ a : F3, a ≠ 0 → a * a = 1 := by decide
  exact h x hx

/-- Helper: every nonzero element of `F3` is `1` or `-1`. -/
lemma f3_eq_one_or_neg_one {x : F3} (hx : x ≠ 0) : x = 1 ∨ x = -1 := by
  have h : ∀ a : F3, a ≠ 0 → a = 1 ∨ a = -1 := by decide
  exact h x hx

/-- Given 3 pairwise orthogonal vectors `u₁, u₂, u₃` with `Q6 u_i ∈ {±1}`, we can form
3 pairwise orthogonal vectors in their span all having the SAME value `s ∈ {±1}` of `Q6`. -/
lemma ortho_triple_uniform_sign {u₁ u₂ u₃ : V6}
    (h12 : B6 u₁ u₂ = 0) (h13 : B6 u₁ u₃ = 0) (h23 : B6 u₂ u₃ = 0)
    (hQ1 : Q6 u₁ ≠ 0) (hQ2 : Q6 u₂ ≠ 0) (hQ3 : Q6 u₃ ≠ 0) :
    ∃ (e₁ e₂ e₃ : V6) (s : F3),
      (s = 1 ∨ s = -1) ∧
      Q6 e₁ = s ∧ Q6 e₂ = s ∧ Q6 e₃ = s ∧
      B6 e₁ e₂ = 0 ∧ B6 e₁ e₃ = 0 ∧ B6 e₂ e₃ = 0 ∧
      Submodule.span F3 ({e₁, e₂, e₃} : Set V6) = Submodule.span F3 ({u₁, u₂, u₃} : Set V6) := by
  -- Flipping a pair (v, w) with Q6 v = Q6 w = t to (v + w, v - w) gives Q6 = -t and preserves span
  have hflip : ∀ (v w z : V6) (t : F3),
      Q6 v = t → Q6 w = t → Q6 z = -t →
      B6 v w = 0 → B6 v z = 0 → B6 w z = 0 →
      Q6 (v + w) = -t ∧ Q6 (v - w) = -t ∧ Q6 z = -t ∧
      B6 (v + w) (v - w) = 0 ∧ B6 (v + w) z = 0 ∧ B6 (v - w) z = 0 ∧
      Submodule.span F3 ({v + w, v - w, z} : Set V6) = Submodule.span F3 ({v, w, z} : Set V6) := by
    intro v w z t hQv hQw hQz hvw hvz hwz
    refine ⟨?_, ?_, hQz, ?_, ?_, ?_, ?_⟩
    · rw [Q6_add, hQv, hQw, hvw, add_zero]
      have h3 : (3 : F3) = 0 := by decide
      linear_combination h3 * t
    · rw [sub_eq_add_neg, Q6_add, show -w = (-1 : F3) • w by simp, Q6_smul, B6_smul_right,
        hQv, hQw, hvw]
      have h3 : (3 : F3) = 0 := by decide
      linear_combination h3 * t
    · rw [sub_eq_add_neg, B6_add_left, B6_add_right, B6_add_right,
        show -w = (-1 : F3) • w by simp, B6_smul_right, B6_smul_right, B6_self, B6_self,
        hQv, hQw, hvw, B6_symm w v, hvw]; ring
    · rw [B6_add_left, hvz, hwz, add_zero]
    · rw [sub_eq_add_neg, B6_add_left, show -w = (-1 : F3) • w by simp, B6_smul_left, hvz, hwz]; ring
    · apply le_antisymm
      · rw [Submodule.span_le]
        rintro x (rfl | rfl | rfl)
        · exact Submodule.add_mem _ (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
        · exact Submodule.sub_mem _ (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
        · exact Submodule.subset_span (by simp)
      · rw [Submodule.span_le]
        rintro x (hx | hx | hx)
        · have hv : x = (2 : F3) • ((v + w) + (v - w)) := by
            rw [hx]; ext i; simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
            have h4 : (4 : F3) = 1 := by decide
            calc v i = 1 * v i := (one_mul _).symm
              _ = 4 * v i := by rw [h4]
              _ = 2 * ((v i + w i) + (v i - w i)) := by ring
          rw [hv]
          exact Submodule.smul_mem _ _ (Submodule.add_mem _
            (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp)))
        · have hw : x = (2 : F3) • ((v + w) - (v - w)) := by
            rw [hx]; ext i; simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
            have h4 : (4 : F3) = 1 := by decide
            calc w i = 1 * w i := (one_mul _).symm
              _ = 4 * w i := by rw [h4]
              _ = 2 * ((v i + w i) - (v i - w i)) := by ring
          rw [hw]
          exact Submodule.smul_mem _ _ (Submodule.sub_mem _
            (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp)))
        · rw [hx]; exact Submodule.subset_span (by simp)
  have hset_swap23 : ∀ a b c : V6, ({a, c, b} : Set V6) = {a, b, c} := fun a b c => by
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have hset_rot : ∀ a b c : V6, ({b, c, a} : Set V6) = {a, b, c} := fun a b c => by
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  rcases f3_eq_one_or_neg_one hQ1 with h1 | h1 <;>
  rcases f3_eq_one_or_neg_one hQ2 with h2 | h2 <;>
  rcases f3_eq_one_or_neg_one hQ3 with h3 | h3
  · exact ⟨u₁, u₂, u₃, 1, Or.inl rfl, h1, h2, h3, h12, h13, h23, rfl⟩
  · obtain ⟨a, b, c, d, e, f, g⟩ := hflip u₁ u₂ u₃ 1 h1 h2 h3 h12 h13 h23
    exact ⟨u₁ + u₂, u₁ - u₂, u₃, -1, Or.inr rfl, a, b, c, d, e, f, g⟩
  · obtain ⟨a, b, c, d, e, f, g⟩ := hflip u₁ u₃ u₂ 1 h1 h3 h2 h13 h12 (B6_symm u₂ u₃ ▸ h23)
    exact ⟨u₁ + u₃, u₁ - u₃, u₂, -1, Or.inr rfl, a, b, c, d, e, f, by rw [g, hset_swap23]⟩
  · obtain ⟨a, b, c, d, e, f, g⟩ := hflip u₂ u₃ u₁ (-1) h2 h3 (by simpa using h1) h23
      (B6_symm u₁ u₂ ▸ h12) (B6_symm u₁ u₃ ▸ h13)
    exact ⟨u₂ + u₃, u₂ - u₃, u₁, 1, Or.inl rfl, by simpa using a, by simpa using b,
      by simpa using c, d, e, f, by rw [g, hset_rot]⟩
  · obtain ⟨a, b, c, d, e, f, g⟩ := hflip u₂ u₃ u₁ 1 h2 h3 h1 h23
      (B6_symm u₁ u₂ ▸ h12) (B6_symm u₁ u₃ ▸ h13)
    exact ⟨u₂ + u₃, u₂ - u₃, u₁, -1, Or.inr rfl, a, b, c, d, e, f, by rw [g, hset_rot]⟩
  · obtain ⟨a, b, c, d, e, f, g⟩ := hflip u₁ u₃ u₂ (-1) h1 h3 (by simpa using h2) h13 h12
      (B6_symm u₂ u₃ ▸ h23)
    exact ⟨u₁ + u₃, u₁ - u₃, u₂, 1, Or.inl rfl, by simpa using a, by simpa using b,
      by simpa using c, d, e, f, by rw [g, hset_swap23]⟩
  · obtain ⟨a, b, c, d, e, f, g⟩ := hflip u₁ u₂ u₃ (-1) h1 h2 (by simpa using h3) h12 h13 h23
    exact ⟨u₁ + u₂, u₁ - u₂, u₃, 1, Or.inl rfl, by simpa using a, by simpa using b,
      by simpa using c, d, e, f, g⟩
  · exact ⟨u₁, u₂, u₃, -1, Or.inr rfl, h1, h2, h3, h12, h13, h23, rfl⟩

set_option maxHeartbeats 800000 in
/-- Any orthogonal triple `e₁, e₂, e₃` with `Q6 e_i = s ∈ {±1}` extends to a `±`-isometry
sending `e₁, e₂, e₃` to the first three standard basis vectors. -/
lemma exists_pmIsometry_of_ortho_triple {e₁ e₂ e₃ : V6} {s : F3}
    (hs : s = 1 ∨ s = -1)
    (hQ1 : Q6 e₁ = s) (hQ2 : Q6 e₂ = s) (hQ3 : Q6 e₃ = s)
    (h12 : B6 e₁ e₂ = 0) (h13 : B6 e₁ e₃ = 0) (h23 : B6 e₂ e₃ = 0) :
    ∃ T : V6 ≃ₗ[F3] V6, IsPmIsometry T ∧
      T e₁ = (![1, 0, 0, 0, 0, 0] : V6) ∧
      T e₂ = (![0, 1, 0, 0, 0, 0] : V6) ∧
      T e₃ = (![0, 0, 1, 0, 0, 0] : V6) := by
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> decide
  have hs2 : s * s = 1 := f3_sq_eq_one hs0
  -- Orthogonal complement π⊥ = {w | B6 w e₁ = 0 ∧ B6 w e₂ = 0 ∧ B6 w e₃ = 0}
  let L : V6 →ₗ[F3] (Fin 3 → F3) :=
    { toFun := fun w => ![B6 w e₁, B6 w e₂, B6 w e₃]
      map_add' := fun u v => by ext i; fin_cases i <;> simp [B6_add_left]
      map_smul' := fun c v => by ext i; fin_cases i <;> simp [B6_smul_left] }
  have hL_surj : Function.Surjective L := by
    intro y
    refine ⟨(2 * s * y 0) • e₁ + (2 * s * y 1) • e₂ + (2 * s * y 2) • e₃, ?_⟩
    ext i; fin_cases i <;>
      simp [L, B6_add_left, B6_smul_left, B6_self, hQ1, hQ2, hQ3, h12, h13, h23,
        B6_symm e₂ e₁, B6_symm e₃ e₁, B6_symm e₃ e₂]
    · have : (4 : F3) = 1 := by decide
      calc 2 * s * y 0 * (2 * s) = 4 * (s * s) * y 0 := by ring
        _ = y 0 := by rw [this, hs2]; ring
    · have : (4 : F3) = 1 := by decide
      calc 2 * s * y 1 * (2 * s) = 4 * (s * s) * y 1 := by ring
        _ = y 1 := by rw [this, hs2]; ring
    · have : (4 : F3) = 1 := by decide
      calc 2 * s * y 2 * (2 * s) = 4 * (s * s) * y 2 := by ring
        _ = y 2 := by rw [this, hs2]; ring
  let πperp : Submodule F3 V6 := LinearMap.ker L
  have hπperp_dim : Module.finrank F3 πperp = 3 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker L
    have hrange : LinearMap.range L = ⊤ := LinearMap.range_eq_top.mpr hL_surj
    rw [hrange, finrank_top] at h1
    have hV6 : Module.finrank F3 V6 = 6 := by simp [V6]
    have hF3 : Module.finrank F3 (Fin 3 → F3) = 3 := by simp
    change Module.finrank F3 (Fin 3 → F3) + Module.finrank F3 πperp = Module.finrank F3 V6 at h1
    rw [hV6, hF3] at h1
    omega
  -- Nondegeneracy of B6 on π⊥: if w ∈ π⊥ and ∀ z ∈ π⊥, B6 w z = 0, then w = 0
  have hnondeg : ∀ w ∈ πperp, (∀ z ∈ πperp, B6 w z = 0) → w = 0 := by
    intro w hw hzw
    have hwe : B6 w e₁ = 0 ∧ B6 w e₂ = 0 ∧ B6 w e₃ = 0 := by
      have hLw : L w = 0 := hw
      exact ⟨congr_fun hLw 0, congr_fun hLw 1, congr_fun hLw 2⟩
    -- Every v ∈ V6 decomposes as v = v_π + v_⊥ with v_⊥ ∈ π⊥
    have hall : ∀ v : V6, B6 w v = 0 := by
      intro v
      let v_pi : V6 := (2 * s * B6 v e₁) • e₁ + (2 * s * B6 v e₂) • e₂ + (2 * s * B6 v e₃) • e₃
      have hv_perp : v - v_pi ∈ πperp := by
        show L (v - v_pi) = 0
        have h4 : (4 : F3) = 1 := by decide
        have hmul : (2 : F3) * s * (2 * s) = 1 := by
          calc (2 : F3) * s * (2 * s) = 4 * (s * s) := by ring
            _ = 1 := by rw [h4, hs2]; ring
        have hneg : ∀ u : V6, -u = (-1 : F3) • u := fun u => by simp
        ext i; fin_cases i
        · change B6 (v - v_pi) e₁ = 0
          simp only [v_pi, sub_eq_add_neg, hneg, B6_add_left, B6_smul_left, B6_self,
            hQ1, h12, h13, B6_symm e₂ e₁, B6_symm e₃ e₁]
          linear_combination -B6 v e₁ * hmul
        · change B6 (v - v_pi) e₂ = 0
          simp only [v_pi, sub_eq_add_neg, hneg, B6_add_left, B6_smul_left, B6_self,
            hQ2, h12, h23, B6_symm e₂ e₁, B6_symm e₃ e₂]
          linear_combination -B6 v e₂ * hmul
        · change B6 (v - v_pi) e₃ = 0
          simp only [v_pi, sub_eq_add_neg, hneg, B6_add_left, B6_smul_left, B6_self,
            hQ3, h13, h23, B6_symm e₃ e₁, B6_symm e₃ e₂]
          linear_combination -B6 v e₃ * hmul
      have hw_pi : B6 w v_pi = 0 := by
        simp [v_pi, B6_add_right, B6_smul_right, hwe.1, hwe.2.1, hwe.2.2]
      have hw_perp : B6 w (v - v_pi) = 0 := hzw (v - v_pi) hv_perp
      rw [sub_eq_add_neg, B6_add_right, show -v_pi = (-1 : F3) • v_pi by simp,
        B6_smul_right, hw_pi] at hw_perp
      simpa using hw_perp
    ext i
    have hi := hall (Pi.single i 1)
    fin_cases i <;> simp [B6, Pi.single_apply] at hi <;>
      exact hi.resolve_left (by decide)
  -- Pick orthogonal basis {f₁, f₂, f₃} of π⊥ with Q6 f_j ≠ 0
  have hex_noniso : ∀ (U : Submodule F3 V6), U ≤ πperp →
      (∀ w ∈ U, (∀ z ∈ U, B6 w z = 0) → w = 0) → 0 < Module.finrank F3 U →
      ∃ f ∈ U, Q6 f ≠ 0 := by
    classical
    intro U _ hnd hpos
    by_contra hnone
    push Not at hnone
    have hU_ne : ∃ w ∈ U, w ≠ 0 := by
      have hcard : 1 < Fintype.card U := by
        rw [Module.card_eq_pow_finrank (K := F3) (V := U)]
        have : 3 ^ 1 ≤ 3 ^ Module.finrank F3 U := Nat.pow_le_pow_right (by omega) hpos
        simpa using (by omega : 1 < 3 ^ Module.finrank F3 U)
      obtain ⟨w₁, w₂, hne⟩ := Fintype.one_lt_card_iff.mp hcard
      by_cases h1 : (w₁ : V6) = 0
      · exact ⟨(w₂ : V6), Subtype.property w₂, fun h2 => hne (Subtype.ext (h1.trans h2.symm))⟩
      · exact ⟨(w₁ : V6), Subtype.property w₁, h1⟩
    obtain ⟨w, hwU, hw0⟩ := hU_ne
    apply hw0
    apply hnd w hwU
    intro z hzU
    rw [B6_eq_polar, hnone (w + z) (U.add_mem hwU hzU), hnone w hwU, hnone z hzU]; ring
  obtain ⟨f₁, hf₁_mem, hf₁_Q⟩ := hex_noniso πperp le_rfl hnondeg (by omega)
  -- U₂ = {z ∈ π⊥ | B6 z f₁ = 0} has finrank 2 and is nondegenerate
  let L₁ : πperp →ₗ[F3] F3 :=
    { toFun := fun z => B6 z.1 f₁
      map_add' := fun u v => B6_add_left u.1 v.1 f₁
      map_smul' := fun c v => by simp [B6_smul_left] }
  let U₂ : Submodule F3 V6 := (LinearMap.ker L₁).map πperp.subtype
  have hU₂_mem : ∀ z, z ∈ U₂ ↔ z ∈ πperp ∧ B6 z f₁ = 0 := by
    intro z; simp [U₂, L₁, Submodule.mem_map, and_comm]
  have hU₂_dim : Module.finrank F3 U₂ = 2 := by
    have hL₁_surj : Function.Surjective L₁ := by
      intro y
      refine ⟨⟨(2 * Q6 f₁ * y) • f₁, πperp.smul_mem _ hf₁_mem⟩, ?_⟩
      show B6 ((2 * Q6 f₁ * y) • f₁) f₁ = y
      rw [B6_smul_left, B6_self]
      have hq2 := f3_sq_eq_one hf₁_Q
      have h4 : (4 : F3) = 1 := by decide
      calc 2 * Q6 f₁ * y * (2 * Q6 f₁) = 4 * (Q6 f₁ * Q6 f₁) * y := by ring
        _ = y := by rw [h4, hq2]; ring
    have h1 := LinearMap.finrank_range_add_finrank_ker L₁
    rw [LinearMap.range_eq_top.mpr hL₁_surj, finrank_top, Module.finrank_self, hπperp_dim] at h1
    have h2 : Module.finrank F3 U₂ = Module.finrank F3 (LinearMap.ker L₁) :=
      Submodule.finrank_map_subtype_eq πperp (LinearMap.ker L₁)
    omega
  have hU₂_nd : ∀ w ∈ U₂, (∀ z ∈ U₂, B6 w z = 0) → w = 0 := by
    intro w hw hzw
    obtain ⟨hwπ, hwf1⟩ := (hU₂_mem w).mp hw
    apply hnondeg w hwπ
    intro z hzπ
    let z' := z - (2 * Q6 f₁ * B6 z f₁) • f₁
    have hz'_U2 : z' ∈ U₂ := by
      rw [hU₂_mem]
      refine ⟨πperp.sub_mem hzπ (πperp.smul_mem _ hf₁_mem), ?_⟩
      simp only [z', sub_eq_add_neg, B6_add_left, ← neg_smul, B6_smul_left, B6_self]
      have hq2 := f3_sq_eq_one hf₁_Q
      have h4 : (4 : F3) = 1 := by decide
      calc B6 z f₁ + -(2 * Q6 f₁ * B6 z f₁) * (2 * Q6 f₁)
          = B6 z f₁ * (1 - 4 * (Q6 f₁ * Q6 f₁)) := by ring
        _ = 0 := by rw [h4, hq2]; ring
    have hwz' := hzw z' hz'_U2
    simp only [z', sub_eq_add_neg, B6_add_right, ← neg_smul, B6_smul_right, hwf1, mul_zero,
      add_zero] at hwz'
    exact hwz'
  obtain ⟨f₂, hf₂_mem, hf₂_Q⟩ := hex_noniso U₂ (fun z hz => ((hU₂_mem z).mp hz).1) hU₂_nd (by omega)
  obtain ⟨hf₂_π, hf₂₁⟩ := (hU₂_mem f₂).mp hf₂_mem
  -- U₃ = {z ∈ U₂ | B6 z f₂ = 0} has finrank 1 and is nondegenerate
  let L₂ : U₂ →ₗ[F3] F3 :=
    { toFun := fun z => B6 z.1 f₂
      map_add' := fun u v => B6_add_left u.1 v.1 f₂
      map_smul' := fun c v => by simp [B6_smul_left] }
  let U₃ : Submodule F3 V6 := (LinearMap.ker L₂).map U₂.subtype
  have hU₃_mem : ∀ z, z ∈ U₃ ↔ z ∈ U₂ ∧ B6 z f₂ = 0 := by
    intro z; simp [U₃, L₂, Submodule.mem_map, and_comm]
  have hU₃_dim : Module.finrank F3 U₃ = 1 := by
    have hL₂_surj : Function.Surjective L₂ := by
      intro y
      refine ⟨⟨(2 * Q6 f₂ * y) • f₂, U₂.smul_mem _ hf₂_mem⟩, ?_⟩
      show B6 ((2 * Q6 f₂ * y) • f₂) f₂ = y
      rw [B6_smul_left, B6_self]
      have hq2 := f3_sq_eq_one hf₂_Q
      have h4 : (4 : F3) = 1 := by decide
      calc 2 * Q6 f₂ * y * (2 * Q6 f₂) = 4 * (Q6 f₂ * Q6 f₂) * y := by ring
        _ = y := by rw [h4, hq2]; ring
    have h1 := LinearMap.finrank_range_add_finrank_ker L₂
    rw [LinearMap.range_eq_top.mpr hL₂_surj, finrank_top, Module.finrank_self, hU₂_dim] at h1
    have h2 : Module.finrank F3 U₃ = Module.finrank F3 (LinearMap.ker L₂) :=
      Submodule.finrank_map_subtype_eq U₂ (LinearMap.ker L₂)
    omega
  have hU₃_nd : ∀ w ∈ U₃, (∀ z ∈ U₃, B6 w z = 0) → w = 0 := by
    intro w hw hzw
    obtain ⟨hwU₂, hwf2⟩ := (hU₃_mem w).mp hw
    apply hU₂_nd w hwU₂
    intro z hzU₂
    let z' := z - (2 * Q6 f₂ * B6 z f₂) • f₂
    have hz'_U3 : z' ∈ U₃ := by
      rw [hU₃_mem]
      refine ⟨U₂.sub_mem hzU₂ (U₂.smul_mem _ hf₂_mem), ?_⟩
      simp only [z', sub_eq_add_neg, B6_add_left, ← neg_smul, B6_smul_left, B6_self]
      have hq2 := f3_sq_eq_one hf₂_Q
      have h4 : (4 : F3) = 1 := by decide
      calc B6 z f₂ + -(2 * Q6 f₂ * B6 z f₂) * (2 * Q6 f₂)
          = B6 z f₂ * (1 - 4 * (Q6 f₂ * Q6 f₂)) := by ring
        _ = 0 := by rw [h4, hq2]; ring
    have hwz' := hzw z' hz'_U3
    simp only [z', sub_eq_add_neg, B6_add_right, ← neg_smul, B6_smul_right, hwf2, mul_zero,
      add_zero] at hwz'
    exact hwz'
  obtain ⟨f₃, hf₃_mem, hf₃_Q⟩ := hex_noniso U₃ (fun z hz => ((hU₂_mem z).mp ((hU₃_mem z).mp hz).1).1) hU₃_nd (by omega)
  obtain ⟨hf₃_U₂, hf₃₂⟩ := (hU₃_mem f₃).mp hf₃_mem
  obtain ⟨hf₃_π, hf₃₁⟩ := (hU₂_mem f₃).mp hf₃_U₂
  -- Uniformize the signs of {f₁, f₂, f₃} inside π⊥
  obtain ⟨g₁, g₂, g₃, t, ht, hQg1, hQg2, hQg3, hg12, hg13, hg23, hg_span⟩ :=
    ortho_triple_uniform_sign (B6_symm f₂ f₁ ▸ hf₂₁) (B6_symm f₃ f₁ ▸ hf₃₁) (B6_symm f₃ f₂ ▸ hf₃₂)
      hf₁_Q hf₂_Q hf₃_Q
  have hg_in_πperp : g₁ ∈ πperp ∧ g₂ ∈ πperp ∧ g₃ ∈ πperp := by
    have hle : Submodule.span F3 ({g₁, g₂, g₃} : Set V6) ≤ πperp := by
      rw [hg_span, Submodule.span_le]
      rintro x (rfl | rfl | rfl) <;> assumption
    exact ⟨hle (Submodule.subset_span (by simp)), hle (Submodule.subset_span (by simp)),
      hle (Submodule.subset_span (by simp))⟩
  -- Build the 6-vector orthogonal basis B = ![e₁, e₂, e₃, g₁, g₂, g₃]
  let bas : Fin 6 → V6 := ![e₁, e₂, e₃, g₁, g₂, g₃]
  have hbas_Q : ∀ i : Fin 6, Q6 (bas i) = if i.1 < 3 then s else t := by
    intro i; fin_cases i <;> simp [bas, hQ1, hQ2, hQ3, hQg1, hQg2, hQg3]
  have hbas_B : ∀ i j : Fin 6, i ≠ j → B6 (bas i) (bas j) = 0 := by
    have hge : ∀ g ∈ πperp, B6 g e₁ = 0 ∧ B6 g e₂ = 0 ∧ B6 g e₃ = 0 := fun g hg =>
      ⟨congr_fun hg 0, congr_fun hg 1, congr_fun hg 2⟩
    obtain ⟨h1e1, h1e2, h1e3⟩ := hge g₁ hg_in_πperp.1
    obtain ⟨h2e1, h2e2, h2e3⟩ := hge g₂ hg_in_πperp.2.1
    obtain ⟨h3e1, h3e2, h3e3⟩ := hge g₃ hg_in_πperp.2.2
    have hsym : ∀ u v, B6 u v = 0 → B6 v u = 0 := fun u v h => B6_symm u v ▸ h
    have h01 := h12; have h10 := hsym _ _ h12
    have h02 := h13; have h20 := hsym _ _ h13
    have h12' := h23; have h21 := hsym _ _ h23
    have h34 := hg12; have h43 := hsym _ _ hg12
    have h35 := hg13; have h53 := hsym _ _ hg13
    have h45 := hg23; have h54 := hsym _ _ hg23
    have h03 := hsym _ _ h1e1; have h13' := hsym _ _ h1e2; have h23' := hsym _ _ h1e3
    have h04 := hsym _ _ h2e1; have h14 := hsym _ _ h2e2; have h24 := hsym _ _ h2e3
    have h05 := hsym _ _ h3e1; have h15 := hsym _ _ h3e2; have h25 := hsym _ _ h3e3
    intro i j hij
    match i, j with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 => exact absurd rfl hij
    | 0, 1 => exact h01 | 0, 2 => exact h02 | 0, 3 => exact h03 | 0, 4 => exact h04 | 0, 5 => exact h05
    | 1, 0 => exact h10 | 1, 2 => exact h12' | 1, 3 => exact h13' | 1, 4 => exact h14 | 1, 5 => exact h15
    | 2, 0 => exact h20 | 2, 1 => exact h21 | 2, 3 => exact h23' | 2, 4 => exact h24 | 2, 5 => exact h25
    | 3, 0 => exact h1e1 | 3, 1 => exact h1e2 | 3, 2 => exact h1e3 | 3, 4 => exact h34 | 3, 5 => exact h35
    | 4, 0 => exact h2e1 | 4, 1 => exact h2e2 | 4, 2 => exact h2e3 | 4, 3 => exact h43 | 4, 5 => exact h45
    | 5, 0 => exact h3e1 | 5, 1 => exact h3e2 | 5, 2 => exact h3e3 | 5, 3 => exact h53 | 5, 4 => exact h54
  -- Discriminant check forces t = -s:
  -- The matrix M with rows `bas i` satisfies M * D * Mᵀ = diag(s, s, s, t, t, t) where D = diag(1,1,1,-1,-1,-1)
  let M : Matrix (Fin 6) (Fin 6) F3 := Matrix.of fun i j => bas i j
  let D : Matrix (Fin 6) (Fin 6) F3 := Matrix.diagonal ![1, 1, 1, -1, -1, -1]
  have hMDM : M * D * Mᵀ = Matrix.diagonal ![s, s, s, t, t, t] := by
    ext i j
    have hentry : (M * D * Mᵀ) i j =
        bas i 0 * bas j 0 + bas i 1 * bas j 1 + bas i 2 * bas j 2 -
        bas i 3 * bas j 3 - bas i 4 * bas j 4 - bas i 5 * bas j 5 := by
      rw [Matrix.mul_apply]
      simp only [D, Matrix.mul_diagonal, Matrix.transpose_apply, M, Matrix.of_apply,
        Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [hentry]
    by_cases hij : i = j
    · subst hij
      have h1 : bas i 0 * bas i 0 + bas i 1 * bas i 1 + bas i 2 * bas i 2 -
          bas i 3 * bas i 3 - bas i 4 * bas i 4 - bas i 5 * bas i 5 = Q6 (bas i) := by
        simp only [Q6]; ring
      rw [h1, hbas_Q i]
      fin_cases i <;> simp [Matrix.diagonal_apply]
    · have h2 : 2 * (bas i 0 * bas j 0 + bas i 1 * bas j 1 + bas i 2 * bas j 2 -
          bas i 3 * bas j 3 - bas i 4 * bas j 4 - bas i 5 * bas j 5) = B6 (bas i) (bas j) := rfl
      rw [hbas_B i j hij] at h2
      have h0 : bas i 0 * bas j 0 + bas i 1 * bas j 1 + bas i 2 * bas j 2 -
          bas i 3 * bas j 3 - bas i 4 * bas j 4 - bas i 5 * bas j 5 = 0 :=
        (mul_eq_zero.mp h2).resolve_left (by decide)
      rw [h0, Matrix.diagonal_apply_ne _ hij]
  have hdet_eq : M.det * M.det * (-1 : F3) = s * t := by
    have hd := congr_arg Matrix.det hMDM
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal,
      Matrix.det_diagonal] at hd
    simp only [Fin.prod_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hd
    have hs3 : s * (s * s) = s := by rw [hs2, mul_one]
    have ht0 : t ≠ 0 := by rcases ht with rfl | rfl <;> decide
    have ht2 : t * t = 1 := f3_sq_eq_one ht0
    have ht3 : t * (t * t) = t := by rw [ht2, mul_one]
    calc M.det * M.det * (-1 : F3) = M.det * (1 * 1 * 1 * -1 * -1 * -1) * M.det := by ring
      _ = s * s * s * t * t * t := hd
      _ = (s * (s * s)) * (t * (t * t)) := by ring
      _ = s * t := by rw [hs3, ht3]
  have hM_det_ne : M.det ≠ 0 := by
    intro h0; rw [h0, zero_mul, zero_mul] at hdet_eq
    have ht0 : t ≠ 0 := by rcases ht with rfl | rfl <;> decide
    exact mul_ne_zero hs0 ht0 hdet_eq.symm
  have ht_eq : t = -s := by
    have hM2 : M.det * M.det = 1 := f3_sq_eq_one hM_det_ne
    rw [hM2, one_mul] at hdet_eq
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;>
      first | rfl | exact absurd hdet_eq (by decide)
  -- Define the linear equivalence T sending v ↦ (s • M * D).mulVec v!
  -- Check: for v = bas j, (s • (M * D)).mulVec (bas j) = s * (M * D * Mᵀ) _ j = s * diag(s,s,s,-s,-s,-s) _ j = diag(1,1,1,-1,-1,-1) _ j!
  -- Better: T(v) = (D * (s • (M * D))).mulVec v = (s • (D * M * D)).mulVec v?
  -- Wait: (M * D) * Mᵀ = diag(s, s, s, -s, -s, -s) = s • D!
  -- So (s • (D * M * D)) * Mᵀ = s • D * (s • D) = (s^2) • D^2 = I₆!
  -- Hence A := s • (D * M * D) satisfies A * Mᵀ = 1, i.e., A.mulVec (bas j) = std j,
  -- AND Aᵀ * D * A = s • D (since A * D * Aᵀ = s² D M D D D Mᵀ D = D (M D Mᵀ) D = D (s D) D = s D)!
  let A : Matrix (Fin 6) (Fin 6) F3 := s • (D * M * D)
  have hD2 : D * D = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hMDM' : M * D * Mᵀ = s • D := by
    rw [hMDM, ht_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp [D, Matrix.diagonal_apply]
  have hAMt : A * Mᵀ = 1 := by
    calc A * Mᵀ = s • (D * (M * D * Mᵀ)) := by simp [A, Matrix.mul_assoc, Matrix.smul_mul]
      _ = s • (D * (s • D)) := by rw [hMDM']
      _ = (s * s) • (D * D) := by simp [Matrix.mul_smul, smul_smul]
      _ = 1 := by rw [hs2, hD2, one_smul]
  have hMtA : Mᵀ * A = 1 := by
    have hdetM : IsUnit Mᵀ.det := by rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.mpr hM_det_ne
    have hA_eq : A = Mᵀ⁻¹ := Matrix.inv_eq_left_inv hAMt |>.symm
    rw [hA_eq, Matrix.mul_nonsing_inv Mᵀ hdetM]
  have hAtDA : Aᵀ * D * A = s • D := by
    have h1 : Aᵀ * (M * D * Mᵀ) * A = Aᵀ * (s • D) * A := by rw [hMDM']
    have hAM_tr : Aᵀ * M = 1 := by
      have := congr_arg Matrix.transpose hMtA
      simpa [Matrix.transpose_mul] using this
    have hL : Aᵀ * (M * D * Mᵀ) * A = D := by
      calc Aᵀ * (M * D * Mᵀ) * A = (Aᵀ * M) * D * (Mᵀ * A) := by simp [Matrix.mul_assoc]
        _ = 1 * D * 1 := by rw [hAM_tr, hMtA]
        _ = D := by simp
    have hR : Aᵀ * (s • D) * A = s • (Aᵀ * D * A) := by
      rw [Matrix.mul_smul Aᵀ s D, Matrix.smul_mul]
    rw [hL, hR] at h1
    have h2 := congr_arg (s • ·) h1
    rw [smul_smul, hs2, one_smul] at h2
    exact h2.symm
  let T : V6 ≃ₗ[F3] V6 :=
    { toFun := fun v => A.mulVec v
      invFun := fun v => Mᵀ.mulVec v
      map_add' := fun u v => Matrix.mulVec_add A u v
      map_smul' := fun c v => Matrix.mulVec_smul A c v
      left_inv := fun v => by dsimp only; rw [Matrix.mulVec_mulVec, hMtA, Matrix.one_mulVec]
      right_inv := fun v => by dsimp only; rw [Matrix.mulVec_mulVec, hAMt, Matrix.one_mulVec] }
  have hT_Q : ∀ v : V6, Q6 (T v) = s * Q6 v := by
    intro v
    have hQ_dot : ∀ u : V6, Q6 u = dotProduct u (D.mulVec u) := by
      intro u
      simp only [Q6, dotProduct, D, Matrix.mulVec_diagonal, Fin.sum_univ_six,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    have hadj : ∀ (X : Matrix (Fin 6) (Fin 6) F3) (u w : V6),
        dotProduct (X.mulVec u) w = dotProduct u (Xᵀ.mulVec w) := fun X u w => by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hQ_dot (T v), hQ_dot v]
    show dotProduct (A.mulVec v) (D.mulVec (A.mulVec v)) = s * dotProduct v (D.mulVec v)
    rw [hadj A v _, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hAtDA,
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hT_bas : ∀ j : Fin 6, T (bas j) = Pi.single j 1 := by
    intro j
    ext i
    have h1 := congr_fun (congr_fun hAMt i) j
    simpa [T, Matrix.mulVec, dotProduct, Matrix.mul_apply, M, Matrix.one_apply,
      Pi.single_apply, eq_comm] using h1
  refine ⟨T, ⟨s, hs, hT_Q⟩, ?_, ?_, ?_⟩
  · rw [show e₁ = bas 0 from rfl, hT_bas 0]; ext i; fin_cases i <;> decide
  · rw [show e₂ = bas 1 from rfl, hT_bas 1]; ext i; fin_cases i <;> decide
  · rw [show e₃ = bas 2 from rfl, hT_bas 2]; ext i; fin_cases i <;> decide

set_option maxHeartbeats 800000 in
/-- Any nondegenerate 3-space `π = span{p₁, p₂, p₃}` spanned by 3 pairwise non-orthogonal
isotropic vectors of `Q⁺(5, 3)` can be sent by a `±`-isometry to `span{e₁, e₂, e₃}` with
`p₁, p₂, p₃` mapped to `±(1,1,1,0,0,0), ±(1,1,-1,0,0,0), ±(1,-1,1,0,0,0)`. -/
lemma exists_pmIsometry_std_triple {p₁ p₂ p₃ : V6}
    (hQ1 : Q6 p₁ = 0) (hQ2 : Q6 p₂ = 0) (hQ3 : Q6 p₃ = 0)
    (h12 : B6 p₁ p₂ ≠ 0) (h13 : B6 p₁ p₃ ≠ 0) (h23 : B6 p₂ p₃ ≠ 0) :
    ∃ (T : V6 ≃ₗ[F3] V6) (ε₁ ε₂ ε₃ : F3),
      IsPmIsometry T ∧
      (ε₁ = 1 ∨ ε₁ = -1) ∧ (ε₂ = 1 ∨ ε₂ = -1) ∧ (ε₃ = 1 ∨ ε₃ = -1) ∧
      T p₁ = ε₁ • (![1, 1, 1, 0, 0, 0] : V6) ∧
      T p₂ = ε₂ • (![1, 1, -1, 0, 0, 0] : V6) ∧
      T p₃ = ε₃ • (![1, -1, 1, 0, 0, 0] : V6) := by
  set a := B6 p₁ p₂
  set b := B6 p₁ p₃
  set c := B6 p₂ p₃
  have ha2 : a * a = 1 := f3_sq_eq_one h12
  have hb2 : b * b = 1 := f3_sq_eq_one h13
  have hc2 : c * c = 1 := f3_sq_eq_one h23
  let v₁ : V6 := p₁ + a • p₂
  let v₂ : V6 := p₁ - a • p₂
  have hQv₁ : Q6 v₁ = 1 := by
    simp only [v₁, Q6_add, hQ1, Q6_smul, hQ2, mul_zero, zero_add, B6_smul_right]; exact ha2
  have hQv₂ : Q6 v₂ = -1 := by
    simp only [v₂, sub_eq_add_neg, Q6_add, hQ1, ← neg_smul, Q6_smul, hQ2, mul_zero, zero_add,
      B6_smul_right, neg_mul]
    rw [show B6 p₁ p₂ = a from rfl, ha2]
  have hBv₁₂ : B6 v₁ v₂ = 0 := by
    simp only [v₁, v₂, sub_eq_add_neg, B6_add_left, B6_add_right, ← neg_smul, B6_smul_left,
      B6_smul_right, B6_self, hQ1, hQ2, mul_zero, zero_add, add_zero, B6_symm p₂ p₁]; ring
  let v₃ : V6 := p₃ + B6 p₃ v₁ • v₁ - B6 p₃ v₂ • v₂
  have hBv₃₁ : B6 v₃ v₁ = 0 := by
    simp only [v₃, sub_eq_add_neg, B6_add_left, ← neg_smul, B6_smul_left, B6_self, hQv₁, hBv₁₂,
      B6_symm v₂ v₁, mul_zero, add_zero]
    have h3 : (3 : F3) = 0 := by decide
    linear_combination h3 * B6 p₃ v₁
  have hBv₃₂ : B6 v₃ v₂ = 0 := by
    simp only [v₃, sub_eq_add_neg, B6_add_left, ← neg_smul, B6_smul_left, B6_self, hQv₂, hBv₁₂,
      mul_zero, add_zero]
    have h3 : (3 : F3) = 0 := by decide
    linear_combination h3 * B6 p₃ v₂
  have hQv₃_ne : Q6 v₃ ≠ 0 := by
    have hQ_val : Q6 v₃ = -((B6 p₃ v₁) ^ 2 - (B6 p₃ v₂) ^ 2) := by
      have h1 : B6 v₃ v₃ = B6 p₃ v₃ := by
        have hneg : -(B6 p₃ v₂ • v₂) = (-B6 p₃ v₂) • v₂ := by simp
        calc B6 v₃ v₃ = B6 ((p₃ + B6 p₃ v₁ • v₁) + (-B6 p₃ v₂) • v₂) v₃ := by
                simp only [v₃, sub_eq_add_neg, hneg]
          _ = B6 p₃ v₃ + B6 p₃ v₁ * B6 v₁ v₃ + (-B6 p₃ v₂) * B6 v₂ v₃ := by
                rw [B6_add_left, B6_add_left, B6_smul_left, B6_smul_left]
          _ = B6 p₃ v₃ := by rw [B6_symm v₁, B6_symm v₂, hBv₃₁, hBv₃₂]; ring
      rw [B6_self] at h1
      have h2 : B6 p₃ v₃ = (B6 p₃ v₁) ^ 2 - (B6 p₃ v₂) ^ 2 := by
        simp only [v₃, sub_eq_add_neg, B6_add_right, ← neg_smul, B6_smul_right, B6_self, hQ3,
          mul_zero, zero_add]; ring
      rw [h2] at h1
      have h3 : (3 : F3) = 0 := by decide
      linear_combination -h1 + h3 * Q6 v₃
    rw [hQ_val]
    have hv1_val : B6 p₃ v₁ = b + a * c := by
      simp only [v₁, B6_add_right, B6_smul_right, B6_symm p₃ p₁, B6_symm p₃ p₂]; ring
    have hv2_val : B6 p₃ v₂ = b - a * c := by
      simp only [v₂, sub_eq_add_neg, B6_add_right, ← neg_smul, B6_smul_right, B6_symm p₃ p₁,
        B6_symm p₃ p₂]; ring
    rw [hv1_val, hv2_val]
    have h4 : -((b + a * c) ^ 2 - (b - a * c) ^ 2) = -a * b * c := by
      have h3 : (3 : F3) = 0 := by decide
      linear_combination -h3 * (a * b * c)
    rw [h4]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h12) h13) h23
  -- Uniformize signs of {v₁, v₂, v₃} to {e₁, e₂, e₃} with Q6 e_i = s
  obtain ⟨e₁, e₂, e₃, s, hs, hQe1, hQe2, hQe3, he12, he13, he23, hspan_eq⟩ :=
    ortho_triple_uniform_sign hBv₁₂ (B6_symm v₃ v₁ ▸ hBv₃₁) (B6_symm v₃ v₂ ▸ hBv₃₂)
      (by rw [hQv₁]; decide) (by rw [hQv₂]; decide) hQv₃_ne
  obtain ⟨T₀, hT₀_iso, hT₀1, hT₀2, hT₀3⟩ :=
    exists_pmIsometry_of_ortho_triple hs hQe1 hQe2 hQe3 he12 he13 he23
  -- p₁, p₂, p₃ lie in span{v₁, v₂, v₃} = span{e₁, e₂, e₃}, so T₀ p_i have last 3 coords = 0!
  have hp_in_span : p₁ ∈ Submodule.span F3 ({e₁, e₂, e₃} : Set V6) ∧
      p₂ ∈ Submodule.span F3 ({e₁, e₂, e₃} : Set V6) ∧
      p₃ ∈ Submodule.span F3 ({e₁, e₂, e₃} : Set V6) := by
    rw [hspan_eq]
    have hv1_m : v₁ ∈ Submodule.span F3 ({v₁, v₂, v₃} : Set V6) := Submodule.subset_span (by simp)
    have hv2_m : v₂ ∈ Submodule.span F3 ({v₁, v₂, v₃} : Set V6) := Submodule.subset_span (by simp)
    have hv3_m : v₃ ∈ Submodule.span F3 ({v₁, v₂, v₃} : Set V6) := Submodule.subset_span (by simp)
    have hp1_eq : p₁ = (2 : F3) • (v₁ + v₂) := by
      ext i; simp only [v₁, v₂, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
      have h4 : (4 : F3) = 1 := by decide
      calc p₁ i = 1 * p₁ i := (one_mul _).symm
        _ = 4 * p₁ i := by rw [h4]
        _ = 2 * ((p₁ i + a * p₂ i) + (p₁ i - a * p₂ i)) := by ring
    have hp2_eq : p₂ = (2 * a) • (v₁ - v₂) := by
      ext i; simp only [v₁, v₂, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
      have h4 : (4 : F3) = 1 := by decide
      calc p₂ i = 1 * p₂ i := (one_mul _).symm
        _ = 4 * (a * a) * p₂ i := by rw [h4, ha2]; ring
        _ = 2 * a * (p₁ i + a * p₂ i - (p₁ i - a * p₂ i)) := by ring
    have hp3_eq : p₃ = v₃ - B6 p₃ v₁ • v₁ + B6 p₃ v₂ • v₂ := by
      ext i; simp only [v₃, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    exact ⟨hp1_eq ▸ Submodule.smul_mem _ _ (Submodule.add_mem _ hv1_m hv2_m),
      hp2_eq ▸ Submodule.smul_mem _ _ (Submodule.sub_mem _ hv1_m hv2_m),
      hp3_eq ▸ Submodule.add_mem _ (Submodule.sub_mem _ hv3_m (Submodule.smul_mem _ _ hv1_m))
        (Submodule.smul_mem _ _ hv2_m)⟩
  have hT₀_zero3 : ∀ x ∈ Submodule.span F3 ({e₁, e₂, e₃} : Set V6),
      T₀ x 3 = 0 ∧ T₀ x 4 = 0 ∧ T₀ x 5 = 0 := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro y (hy | hy | hy)
      · rw [hy, hT₀1]; simp
      · rw [hy, hT₀2]; simp
      · rw [hy, hT₀3]; simp
    · simp
    · intro u v _ _ hu hv; simp [hu.1, hu.2.1, hu.2.2, hv.1, hv.2.1, hv.2.2]
    · intro c u _ hu; simp [hu.1, hu.2.1, hu.2.2]
  -- Every nonzero isotropic vector in span{std 0, std 1, std 2} has coords (ε, s₁, s₂, 0, 0, 0) with all ±1!
  have hT₀_iso_B := hT₀_iso.B6_eq
  rcases hT₀_iso with ⟨s₀, hs₀, hT₀_Q⟩
  have hT₀_p_ne : T₀ p₁ ≠ 0 ∧ T₀ p₂ ≠ 0 ∧ T₀ p₃ ≠ 0 := by
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have : p₁ = 0 := T₀.injective (by simpa using h)
      apply h12; dsimp [a]; rw [this]; simp [B6]
    · have : p₂ = 0 := T₀.injective (by simpa using h)
      apply h12; dsimp [a]; rw [this]; simp [B6]
    · have : p₃ = 0 := T₀.injective (by simpa using h)
      apply h13; dsimp [b]; rw [this]; simp [B6]
  have hT₀_p_Q : Q6 (T₀ p₁) = 0 ∧ Q6 (T₀ p₂) = 0 ∧ Q6 (T₀ p₃) = 0 :=
    ⟨by rw [hT₀_Q, hQ1, mul_zero], by rw [hT₀_Q, hQ2, mul_zero], by rw [hT₀_Q, hQ3, mul_zero]⟩
  -- Apply sign-flip + permutation on coordinates (0, 1, 2) to map T₀ p₁, T₀ p₂, T₀ p₃ to ±(1,1,1), ±(1,1,-1), ±(1,-1,1)!
  -- First flip signs of coords 0, 1, 2 using q₁ := T₀ p₁ so that q₁ becomes (1, 1, 1, 0, 0, 0)!
  have hcoords_nz : ∀ q : V6, q ≠ 0 → Q6 q = 0 → q 3 = 0 → q 4 = 0 → q 5 = 0 →
      q 0 ≠ 0 ∧ q 1 ≠ 0 ∧ q 2 ≠ 0 := by
    intro q hq0 hQq h3 h4 h5
    have hsum : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 = 0 := by
      simp only [Q6, h3, h4, h5] at hQq; linear_combination hQq
    have h012 : ¬(q 0 = 0 ∧ q 1 = 0 ∧ q 2 = 0) := by
      rintro ⟨c0, c1, c2⟩
      apply hq0; ext i; fin_cases i <;> assumption
    have haux : ∀ a0 a1 a2 : F3, a0 ^ 2 + a1 ^ 2 + a2 ^ 2 = 0 →
        ¬(a0 = 0 ∧ a1 = 0 ∧ a2 = 0) → a0 ≠ 0 ∧ a1 ≠ 0 ∧ a2 ≠ 0 := by decide
    exact haux (q 0) (q 1) (q 2) hsum h012
  obtain ⟨h1_3, h1_4, h1_5⟩ := hT₀_zero3 p₁ hp_in_span.1
  obtain ⟨h2_3, h2_4, h2_5⟩ := hT₀_zero3 p₂ hp_in_span.2.1
  obtain ⟨h3_3, h3_4, h3_5⟩ := hT₀_zero3 p₃ hp_in_span.2.2
  obtain ⟨h1_0, h1_1, h1_2⟩ := hcoords_nz (T₀ p₁) hT₀_p_ne.1 hT₀_p_Q.1 h1_3 h1_4 h1_5
  -- Diagonal sign-flip isometry S₁ multiplying coords 0, 1, 2 by T₀ p₁ 0, T₀ p₁ 1, T₀ p₁ 2
  let S₁ : V6 ≃ₗ[F3] V6 :=
    { toFun := fun v => ![T₀ p₁ 0 * v 0, T₀ p₁ 1 * v 1, T₀ p₁ 2 * v 2, v 3, v 4, v 5]
      invFun := fun v => ![T₀ p₁ 0 * v 0, T₀ p₁ 1 * v 1, T₀ p₁ 2 * v 2, v 3, v 4, v 5]
      map_add' := fun u v => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c v => by ext i; fin_cases i <;> simp <;> ring
      left_inv := fun v => by
        ext i; fin_cases i <;> simp [← mul_assoc, f3_sq_eq_one h1_0, f3_sq_eq_one h1_1, f3_sq_eq_one h1_2]
      right_inv := fun v => by
        ext i; fin_cases i <;> simp [← mul_assoc, f3_sq_eq_one h1_0, f3_sq_eq_one h1_1, f3_sq_eq_one h1_2] }
  have hS₁_iso : IsPmIsometry S₁ := by
    refine ⟨1, Or.inl rfl, fun v => ?_⟩
    simp only [Q6, S₁, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul, mul_pow,
      show T₀ p₁ 0 ^ 2 = 1 by rw [sq]; exact f3_sq_eq_one h1_0,
      show T₀ p₁ 1 ^ 2 = 1 by rw [sq]; exact f3_sq_eq_one h1_1,
      show T₀ p₁ 2 ^ 2 = 1 by rw [sq]; exact f3_sq_eq_one h1_2, one_mul]
  let T₁ := T₀.trans S₁
  have hT₁_iso : IsPmIsometry T₁ := IsPmIsometry.comp ⟨s₀, hs₀, hT₀_Q⟩ hS₁_iso
  have hT₁_p1 : T₁ p₁ = ![1, 1, 1, 0, 0, 0] := by
    ext i; fin_cases i <;>
      simp [T₁, S₁, f3_sq_eq_one h1_0, f3_sq_eq_one h1_1, f3_sq_eq_one h1_2, h1_3, h1_4, h1_5]
  -- Now T₁ p₂ and T₁ p₃ are distinct projective points among {(1,1,-1), (1,-1,1), (1,-1,-1)}!
  -- Permuting coordinates (0, 1, 2) maps any two of {(1,1,-1), (1,-1,1), (1,-1,-1)} to (1,1,-1) and (1,-1,1)
  -- while fixing (1,1,1)!
  have hT₁_p2_zero : T₁ p₂ 3 = 0 ∧ T₁ p₂ 4 = 0 ∧ T₁ p₂ 5 = 0 := by simp [T₁, S₁, h2_3, h2_4, h2_5]
  have hT₁_p3_zero : T₁ p₃ 3 = 0 ∧ T₁ p₃ 4 = 0 ∧ T₁ p₃ 5 = 0 := by simp [T₁, S₁, h3_3, h3_4, h3_5]
  have hT₁_p2_nz : T₁ p₂ 0 ≠ 0 ∧ T₁ p₂ 1 ≠ 0 ∧ T₁ p₂ 2 ≠ 0 := by
    rcases hT₁_iso with ⟨s₁, _, hQ⟩
    exact hcoords_nz (T₁ p₂) (fun h => hT₀_p_ne.2.1 (S₁.injective (by simpa [T₁] using h)))
      (by rw [hQ, hQ2, mul_zero]) hT₁_p2_zero.1 hT₁_p2_zero.2.1 hT₁_p2_zero.2.2
  have hT₁_p3_nz : T₁ p₃ 0 ≠ 0 ∧ T₁ p₃ 1 ≠ 0 ∧ T₁ p₃ 2 ≠ 0 := by
    rcases hT₁_iso with ⟨s₁, _, hQ⟩
    exact hcoords_nz (T₁ p₃) (fun h => hT₀_p_ne.2.2 (S₁.injective (by simpa [T₁] using h)))
      (by rw [hQ, hQ3, mul_zero]) hT₁_p3_zero.1 hT₁_p3_zero.2.1 hT₁_p3_zero.2.2
  -- Normalize q₂ := (T₁ p₂ 0) • T₁ p₂ and q₃ := (T₁ p₃ 0) • T₁ p₃; check B6 ≠ 0
  have hT₁_B : B6 (T₁ p₁) (T₁ p₂) ≠ 0 ∧ B6 (T₁ p₁) (T₁ p₃) ≠ 0 ∧ B6 (T₁ p₂) (T₁ p₃) ≠ 0 := by
    obtain ⟨s₁, hs₁, hB⟩ := hT₁_iso.B6_eq
    have hs₁0 : s₁ ≠ 0 := by rcases hs₁ with rfl | rfl <;> decide
    exact ⟨by rw [hB]; exact mul_ne_zero hs₁0 h12,
      by rw [hB]; exact mul_ne_zero hs₁0 h13,
      by rw [hB]; exact mul_ne_zero hs₁0 h23⟩
  -- For any perm π : Equiv.Perm (Fin 3), permuting coords (0,1,2) is an isometry fixing (1,1,1,0,0,0)!
  let permIso (π : Equiv.Perm (Fin 3)) : V6 ≃ₗ[F3] V6 :=
    { toFun := fun v i => if h : i.1 < 3 then v ⟨(π ⟨i.1, h⟩).1, by omega⟩ else v i
      invFun := fun v i => if h : i.1 < 3 then v ⟨(π.symm ⟨i.1, h⟩).1, by omega⟩ else v i
      map_add' := fun u v => by ext i; by_cases h : i.1 < 3 <;> simp [h]
      map_smul' := fun c v => by ext i; by_cases h : i.1 < 3 <;> simp [h]
      left_inv := fun v => by
        ext i; by_cases h : i.1 < 3
        · simp [h]
        · simp [h]
      right_inv := fun v => by
        ext i; by_cases h : i.1 < 3
        · simp [h]
        · simp [h] }
  have hperm_iso : ∀ π : Equiv.Perm (Fin 3), IsPmIsometry (permIso π) := by
    intro π
    refine ⟨1, Or.inl rfl, fun v => ?_⟩
    have hsum : v ⟨(π 0).1, by omega⟩ ^ 2 + v ⟨(π 1).1, by omega⟩ ^ 2 + v ⟨(π 2).1, by omega⟩ ^ 2 =
        v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
      have := Equiv.sum_comp π (fun i : Fin 3 => v ⟨i.1, by omega⟩ ^ 2)
      simp only [Fin.sum_univ_three] at this
      exact this
    change (if h : (0 : Fin 6).1 < 3 then v ⟨(π ⟨0, h⟩).1, by omega⟩ else v 0) ^ 2 +
           (if h : (1 : Fin 6).1 < 3 then v ⟨(π ⟨1, h⟩).1, by omega⟩ else v 1) ^ 2 +
           (if h : (2 : Fin 6).1 < 3 then v ⟨(π ⟨2, h⟩).1, by omega⟩ else v 2) ^ 2 -
           (if h : (3 : Fin 6).1 < 3 then v ⟨(π ⟨3, h⟩).1, by omega⟩ else v 3) ^ 2 -
           (if h : (4 : Fin 6).1 < 3 then v ⟨(π ⟨4, h⟩).1, by omega⟩ else v 4) ^ 2 -
           (if h : (5 : Fin 6).1 < 3 then v ⟨(π ⟨5, h⟩).1, by omega⟩ else v 5) ^ 2 = 1 * Q6 v
    have h0' : (if h : (0 : Fin 6).1 < 3 then v ⟨(π ⟨0, h⟩).1, by omega⟩ else v 0) = v ⟨(π 0).1, by omega⟩ := by simp
    have h1' : (if h : (1 : Fin 6).1 < 3 then v ⟨(π ⟨1, h⟩).1, by omega⟩ else v 1) = v ⟨(π 1).1, by omega⟩ := by simp
    have h2' : (if h : (2 : Fin 6).1 < 3 then v ⟨(π ⟨2, h⟩).1, by omega⟩ else v 2) = v ⟨(π 2).1, by omega⟩ := by simp
    have h3' : (if h : (3 : Fin 6).1 < 3 then v ⟨(π ⟨3, h⟩).1, by omega⟩ else v 3) = v 3 := by simp
    have h4' : (if h : (4 : Fin 6).1 < 3 then v ⟨(π ⟨4, h⟩).1, by omega⟩ else v 4) = v 4 := by simp
    have h5' : (if h : (5 : Fin 6).1 < 3 then v ⟨(π ⟨5, h⟩).1, by omega⟩ else v 5) = v 5 := by simp
    rw [h0', h1', h2', h3', h4', h5', one_mul, Q6]
    linear_combination hsum
  have hunique_opp : ∀ q : V6, q 0 ≠ 0 → q 1 ≠ 0 → q 2 ≠ 0 → q 3 = 0 → q 4 = 0 → q 5 = 0 →
      B6 ![1, 1, 1, 0, 0, 0] q ≠ 0 →
      ∃ j : Fin 3, ∃ ε : F3, (ε = 1 ∨ ε = -1) ∧
        ∀ i : Fin 3, q ⟨i.1, by omega⟩ = if i = j then -ε else ε := by
    intro q h0 h1 h2 h3 h4 h5 hB
    simp only [B6, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h3, h4, h5] at hB
    rcases f3_eq_one_or_neg_one h0 with e0 | e0 <;>
    rcases f3_eq_one_or_neg_one h1 with e1 | e1 <;>
    rcases f3_eq_one_or_neg_one h2 with e2 | e2
    · exfalso; rw [e0, e1, e2] at hB; exact hB (by decide)
    · exact ⟨2, 1, Or.inl rfl, fun i => by fin_cases i <;> simp [e0, e1, e2]⟩
    · exact ⟨1, 1, Or.inl rfl, fun i => by fin_cases i <;> simp [e0, e1, e2]⟩
    · exact ⟨0, -1, Or.inr rfl, fun i => by fin_cases i <;> simp [e0, e1, e2]⟩
    · exact ⟨0, 1, Or.inl rfl, fun i => by fin_cases i <;> simp [e0, e1, e2]⟩
    · exact ⟨1, -1, Or.inr rfl, fun i => by fin_cases i <;> simp [e0, e1, e2]⟩
    · exact ⟨2, -1, Or.inr rfl, fun i => by fin_cases i <;> simp [e0, e1, e2]⟩
    · exfalso; rw [e0, e1, e2] at hB; exact hB (by decide)
  obtain ⟨j₂, ε₂, hε₂, hq₂⟩ := hunique_opp (T₁ p₂) hT₁_p2_nz.1 hT₁_p2_nz.2.1 hT₁_p2_nz.2.2
    hT₁_p2_zero.1 hT₁_p2_zero.2.1 hT₁_p2_zero.2.2 (hT₁_p1 ▸ hT₁_B.1)
  obtain ⟨j₃, ε₃, hε₃, hq₃⟩ := hunique_opp (T₁ p₃) hT₁_p3_nz.1 hT₁_p3_nz.2.1 hT₁_p3_nz.2.2
    hT₁_p3_zero.1 hT₁_p3_zero.2.1 hT₁_p3_zero.2.2 (hT₁_p1 ▸ hT₁_B.2.1)
  have hj₂₃ : j₂ ≠ j₃ := by
    intro heq; subst heq
    apply hT₁_B.2.2
    simp only [B6, hT₁_p2_zero.1, hT₁_p2_zero.2.1, hT₁_p2_zero.2.2,
      hT₁_p3_zero.1, hT₁_p3_zero.2.1, hT₁_p3_zero.2.2]
    have h0' := hq₂ 0; have h1' := hq₂ 1; have h2' := hq₂ 2
    have g0' := hq₃ 0; have g1' := hq₃ 1; have g2' := hq₃ 2
    fin_cases j₂ <;> rcases hε₂ with rfl | rfl <;> rcases hε₃ with rfl | rfl <;>
      simp_all <;> decide
  have hex_perm : ∃ π : Equiv.Perm (Fin 3), π 2 = j₂ ∧ π 1 = j₃ := by
    fin_cases j₂ <;> fin_cases j₃ <;> simp_all
    · exact ⟨Equiv.swap 0 2, by decide, by decide⟩
    · exact ⟨Equiv.swap 0 2 * Equiv.swap 0 1, by decide, by decide⟩
    · exact ⟨Equiv.swap 1 2 * Equiv.swap 0 1, by decide, by decide⟩
    · exact ⟨Equiv.swap 1 2, by decide, by decide⟩
    · exact ⟨Equiv.swap 0 1, by decide, by decide⟩
    · exact ⟨Equiv.refl _, by decide, by decide⟩
  obtain ⟨π, hπ2, hπ1⟩ := hex_perm
  have hπ0_ne2 : π 0 ≠ j₂ := fun h => by have := π.injective (h.trans hπ2.symm); exact absurd this (by decide)
  have hπ0_ne1 : π 0 ≠ j₃ := fun h => by have := π.injective (h.trans hπ1.symm); exact absurd this (by decide)
  have h111 : ∀ x : Fin 3, (![1, 1, 1, 0, 0, 0] : V6) ⟨x.1, by omega⟩ = 1 := by
    intro x; fin_cases x <;> rfl
  refine ⟨T₁.trans (permIso π), 1, ε₂, ε₃, hT₁_iso.comp (hperm_iso π), Or.inl rfl, hε₂, hε₃, ?_, ?_, ?_⟩
  · change permIso π (T₁ p₁) = (1 : F3) • ![1, 1, 1, 0, 0, 0]
    rw [hT₁_p1]
    ext i; simp only [permIso, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, one_smul]
    fin_cases i <;> simp [h111]
  · change permIso π (T₁ p₂) = ε₂ • ![1, 1, -1, 0, 0, 0]
    generalize T₁ p₂ = v₂ at hT₁_p2_zero hq₂
    ext i
    simp only [permIso, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      Pi.smul_apply, smul_eq_mul]
    rcases (by decide : ∀ k : Fin 6, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) i with
      rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [Fin.val_zero, show (0 : ℕ) < 3 by decide, dite_true]
      simpa using (hq₂ (π 0)).trans (if_neg hπ0_ne2)
    · simp only [Fin.val_one, show (1 : ℕ) < 3 by decide, dite_true]
      simpa using (hq₂ (π 1)).trans (if_neg (hπ1 ▸ hj₂₃.symm))
    · simp only [Fin.val_two, show (2 : ℕ) < 3 by decide, dite_true]
      simpa using (hq₂ (π 2)).trans (if_pos hπ2)
    · simp only [show ¬ ((3 : Fin 6).1 < 3) by decide, dite_false]
      simpa using hT₁_p2_zero.1
    · simp only [show ¬ ((4 : Fin 6).1 < 3) by decide, dite_false]
      simpa using hT₁_p2_zero.2.1
    · simp only [show ¬ ((5 : Fin 6).1 < 3) by decide, dite_false]
      simpa using hT₁_p2_zero.2.2
  · change permIso π (T₁ p₃) = ε₃ • ![1, -1, 1, 0, 0, 0]
    generalize T₁ p₃ = v₃ at hT₁_p3_zero hq₃
    ext i
    simp only [permIso, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      Pi.smul_apply, smul_eq_mul]
    rcases (by decide : ∀ k : Fin 6, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) i with
      rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [Fin.val_zero, show (0 : ℕ) < 3 by decide, dite_true]
      simpa using (hq₃ (π 0)).trans (if_neg hπ0_ne1)
    · simp only [Fin.val_one, show (1 : ℕ) < 3 by decide, dite_true]
      simpa using (hq₃ (π 1)).trans (if_pos hπ1)
    · simp only [Fin.val_two, show (2 : ℕ) < 3 by decide, dite_true]
      simpa using (hq₃ (π 2)).trans (if_neg (hπ2 ▸ hj₂₃))
    · simp only [show ¬ ((3 : Fin 6).1 < 3) by decide, dite_false]
      simpa using hT₁_p3_zero.1
    · simp only [show ¬ ((4 : Fin 6).1 < 3) by decide, dite_false]
      simpa using hT₁_p3_zero.2.1
    · simp only [show ¬ ((5 : Fin 6).1 < 3) by decide, dite_false]
      simpa using hT₁_p3_zero.2.2

/-- Classification of all nonzero isotropic vectors in `Q⁺(5, 3)` non-orthogonal to the three
standard conic points `(1,1,1,0,0,0)`, `(1,1,-1,0,0,0)`, `(1,-1,1,0,0,0)`:
up to `±1`, every such vector is either `p₄ = (1,-1,-1,0,0,0)`, Type I `(1,-1,-1; σ₁,σ₂,σ₃)`,
or Type II `e_i ± f_j`. -/
lemma classify_std_nonorth (z : V6) (hzQ : Q6 z = 0)
    (h1 : B6 z ![1, 1, 1, 0, 0, 0] ≠ 0)
    (h2 : B6 z ![1, 1, -1, 0, 0, 0] ≠ 0)
    (h3 : B6 z ![1, -1, 1, 0, 0, 0] ≠ 0) :
    (∃ ε : F3, (ε = 1 ∨ ε = -1) ∧ z = ε • ![1, -1, -1, 0, 0, 0]) ∨
    (∃ ε s₁ s₂ s₃ : F3, (ε = 1 ∨ ε = -1) ∧ s₁ ≠ 0 ∧ s₂ ≠ 0 ∧ s₃ ≠ 0 ∧
      z = ε • ![1, -1, -1, s₁, s₂, s₃]) ∨
    (∃ (i j : Fin 3) (ε δ : F3), (ε = 1 ∨ ε = -1) ∧ (δ = 1 ∨ δ = -1) ∧
      z = ε • (Pi.single (⟨i.1, by omega⟩ : Fin 6) (1 : F3) +
               δ • Pi.single (⟨j.1 + 3, by omega⟩ : Fin 6) (1 : F3))) := by
  -- Check the first 3 coordinates (z 0, z 1, z 2) directly in F3³ (27 cases)
  have hu : (∃ ε : F3, (ε = 1 ∨ ε = -1) ∧ z 0 = ε ∧ z 1 = -ε ∧ z 2 = -ε) ∨
      (∃ (i : Fin 3) (ε : F3), (ε = 1 ∨ ε = -1) ∧
        ∀ k : Fin 3, z ⟨k.1, by omega⟩ = if k = i then ε else 0) := by
    have haux_u : ∀ a0 a1 a2 : F3,
        2 * (a0 * 1 + a1 * 1 + a2 * 1 - 0 - 0 - 0) ≠ 0 →
        2 * (a0 * 1 + a1 * 1 + a2 * -1 - 0 - 0 - 0) ≠ 0 →
        2 * (a0 * 1 + a1 * -1 + a2 * 1 - 0 - 0 - 0) ≠ 0 →
        (∃ ε : F3, (ε = 1 ∨ ε = -1) ∧ a0 = ε ∧ a1 = -ε ∧ a2 = -ε) ∨
        (∃ (i : Fin 3) (ε : F3), (ε = 1 ∨ ε = -1) ∧
          a0 = (if (0 : Fin 3) = i then ε else 0) ∧
          a1 = (if (1 : Fin 3) = i then ε else 0) ∧
          a2 = (if (2 : Fin 3) = i then ε else 0)) := by decide
    simp only [B6, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero] at h1 h2 h3
    rcases haux_u (z 0) (z 1) (z 2) h1 h2 h3 with h | ⟨i, ε, hε, h0, h1', h2'⟩
    · exact Or.inl h
    · exact Or.inr ⟨i, ε, hε, fun k => by fin_cases k <;> assumption⟩
  rcases hu with ⟨ε, hε, h0, h1', h2'⟩ | ⟨i, ε, hε, hi⟩
  · -- Q6(u) = 0 => z 3 ^ 2 + z 4 ^ 2 + z 5 ^ 2 = 0
    have hwQ : z 3 ^ 2 + z 4 ^ 2 + z 5 ^ 2 = 0 := by
      simp only [Q6, h0, h1', h2'] at hzQ
      have h30 : (3 : F3) = 0 := by decide
      rcases hε with rfl | rfl <;> linear_combination h30 - hzQ
    by_cases hw0 : z 3 = 0 ∧ z 4 = 0 ∧ z 5 = 0
    · left
      refine ⟨ε, hε, ?_⟩
      ext k; fin_cases k <;> simp [h0, h1', h2', hw0.1, hw0.2.1, hw0.2.2]
    · right; left
      have hwnz : z 3 ≠ 0 ∧ z 4 ≠ 0 ∧ z 5 ≠ 0 := by
        have haux : ∀ b0 b1 b2 : F3, b0 ^ 2 + b1 ^ 2 + b2 ^ 2 = 0 →
            ¬(b0 = 0 ∧ b1 = 0 ∧ b2 = 0) → b0 ≠ 0 ∧ b1 ≠ 0 ∧ b2 ≠ 0 := by decide
        exact haux (z 3) (z 4) (z 5) hwQ hw0
      refine ⟨ε, ε * z 3, ε * z 4, ε * z 5, hε,
        mul_ne_zero (by rcases hε with rfl | rfl <;> decide) hwnz.1,
        mul_ne_zero (by rcases hε with rfl | rfl <;> decide) hwnz.2.1,
        mul_ne_zero (by rcases hε with rfl | rfl <;> decide) hwnz.2.2, ?_⟩
      have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> decide
      ext k; fin_cases k <;> simp [h0, h1', h2', ← mul_assoc, hε2]
  · -- Q6(u) = 1 => z 3 ^ 2 + z 4 ^ 2 + z 5 ^ 2 = 1 => exactly one of z 3, z 4, z 5 is nonzero
    have hwQ : z 3 ^ 2 + z 4 ^ 2 + z 5 ^ 2 = 1 := by
      have huQ : z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 = 1 := by
        have h0 := hi 0; have h1' := hi 1; have h2' := hi 2
        fin_cases i <;> rcases hε with rfl | rfl <;> simp_all <;> decide
      simp only [Q6] at hzQ; linear_combination huQ - hzQ
    have hw1 : ∃ (j : Fin 3) (η : F3), (η = 1 ∨ η = -1) ∧
        ∀ k : Fin 3, z ⟨k.1 + 3, by omega⟩ = if k = j then η else 0 := by
      have haux_w : ∀ b0 b1 b2 : F3, b0 ^ 2 + b1 ^ 2 + b2 ^ 2 = 1 →
          ∃ (j : Fin 3) (η : F3), (η = 1 ∨ η = -1) ∧
            b0 = (if (0 : Fin 3) = j then η else 0) ∧
            b1 = (if (1 : Fin 3) = j then η else 0) ∧
            b2 = (if (2 : Fin 3) = j then η else 0) := by decide
      obtain ⟨j, η, hη, hb0, hb1, hb2⟩ := haux_w (z 3) (z 4) (z 5) hwQ
      exact ⟨j, η, hη, fun k => by fin_cases k <;> assumption⟩
    obtain ⟨j, η, hη, hj⟩ := hw1
    right; right
    refine ⟨i, j, ε, ε * η, hε, ?_, ?_⟩
    · rcases hε with rfl | rfl <;> rcases hη with rfl | rfl <;> decide
    · have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> decide
      ext k; fin_cases k
      · have h : z 0 = if (0 : Fin 3) = i then ε else 0 := by simpa using hi 0
        change z 0 = _ ; rw [h]; fin_cases i <;> fin_cases j <;> simp [Pi.single_apply]
      · have h : z 1 = if (1 : Fin 3) = i then ε else 0 := by simpa using hi 1
        change z 1 = _ ; rw [h]; fin_cases i <;> fin_cases j <;> simp [Pi.single_apply]
      · have h : z 2 = if (2 : Fin 3) = i then ε else 0 := by simpa using hi 2
        change z 2 = _ ; rw [h]; fin_cases i <;> fin_cases j <;> simp [Pi.single_apply]
      · have h : z 3 = if (0 : Fin 3) = j then η else 0 := by simpa using hj 0
        change z 3 = _ ; rw [h]; fin_cases i <;> fin_cases j <;> simp [Pi.single_apply, ← mul_assoc, hε2]
      · have h : z 4 = if (1 : Fin 3) = j then η else 0 := by simpa using hj 1
        change z 4 = _ ; rw [h]; fin_cases i <;> fin_cases j <;> simp [Pi.single_apply, ← mul_assoc, hε2]
      · have h : z 5 = if (2 : Fin 3) = j then η else 0 := by simpa using hj 2
        change z 5 = _ ; rw [h]; fin_cases i <;> fin_cases j <;> simp [Pi.single_apply, ← mul_assoc, hε2]

set_option maxHeartbeats 800000 in
/-- Case 1 of Proposition 1: if an ovoid `O` already contains `±p₁, ±p₂, ±p₃, ±p₄` (the 4 conic
points of `C`), then `O` is isometric (via permuting `e_i` or `f_j`) to `Oreg` or `Ohall`. -/
lemma ovoid_case1_std (O : Fin 10 → V6) (hO : IsOvoid O)
    (h0 : ∃ ε : F3, (ε = 1 ∨ ε = -1) ∧ O 0 = ε • ![1, 1, 1, 0, 0, 0])
    (h1 : ∃ ε : F3, (ε = 1 ∨ ε = -1) ∧ O 1 = ε • ![1, 1, -1, 0, 0, 0])
    (h2 : ∃ ε : F3, (ε = 1 ∨ ε = -1) ∧ O 2 = ε • ![1, -1, 1, 0, 0, 0])
    (h3 : ∃ ε : F3, (ε = 1 ∨ ε = -1) ∧ O 3 = ε • ![1, -1, -1, 0, 0, 0]) :
    ∃ (T : V6 ≃ₗ[F3] V6) (σ : Equiv.Perm (Fin 10)) (ε : Fin 10 → F3),
      IsPmIsometry T ∧ (∀ i, ε i = 1 ∨ ε i = -1) ∧
      ((∀ i, T (O i) = ε i • Oreg (σ i)) ∨ (∀ i, T (O i) = ε i • Ohall (σ i))) := by
  -- Every O k (k ≥ 4) is Type II: ±(e_{i_k} + δ_k f_{j_k})
  have htype2 : ∀ k : Fin 10, 4 ≤ k.1 →
      ∃ (i j : Fin 3) (ε δ : F3), (ε = 1 ∨ ε = -1) ∧ (δ = 1 ∨ δ = -1) ∧
        O k = ε • (Pi.single (⟨i.1, by omega⟩ : Fin 6) (1 : F3) +
                   δ • Pi.single (⟨j.1 + 3, by omega⟩ : Fin 6) (1 : F3)) := by
    intro k hk
    obtain ⟨ε₀, hε₀, hO0⟩ := h0
    obtain ⟨ε₁, hε₁, hO1⟩ := h1
    obtain ⟨ε₂, hε₂, hO2⟩ := h2
    obtain ⟨ε₃, hε₃, hO3⟩ := h3
    have hB0 : B6 (O k) ![1, 1, 1, 0, 0, 0] ≠ 0 := by
      have hne := hO.2 k 0 (by intro h; subst h; omega)
      rw [hO0, B6_smul_right] at hne; exact right_ne_zero_of_mul hne
    have hB1 : B6 (O k) ![1, 1, -1, 0, 0, 0] ≠ 0 := by
      have hne := hO.2 k 1 (by intro h; subst h; omega)
      rw [hO1, B6_smul_right] at hne; exact right_ne_zero_of_mul hne
    have hB2 : B6 (O k) ![1, -1, 1, 0, 0, 0] ≠ 0 := by
      have hne := hO.2 k 2 (by intro h; subst h; omega)
      rw [hO2, B6_smul_right] at hne; exact right_ne_zero_of_mul hne
    have hB3 : B6 (O k) ![1, -1, -1, 0, 0, 0] ≠ 0 := by
      have hne := hO.2 k 3 (by intro h; subst h; omega)
      rw [hO3, B6_smul_right] at hne; exact right_ne_zero_of_mul hne
    rcases classify_std_nonorth (O k) (hO.1 k).2 hB0 hB1 hB2 with
      ⟨ε, _, hEq⟩ | ⟨ε, s₁, s₂, s₃, _, _, _, _, hEq⟩ | hT2
    · exfalso; apply hB3; rw [hEq, B6_smul_left]
      have h0 : B6 ![1, -1, -1, 0, 0, 0] ![1, -1, -1, 0, 0, 0] = 0 := by decide
      rw [h0, mul_zero]
    · exfalso; apply hB3; rw [hEq, B6_smul_left]
      have h0 : B6 ![1, -1, -1, s₁, s₂, s₃] ![1, -1, -1, 0, 0, 0] = 0 := by
        simp only [B6, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        have h30 : (3 : F3) = 0 := by decide
        linear_combination 2 * h30
      rw [h0, mul_zero]
    · exact hT2
  let idx := {k : Fin 10 // 4 ≤ k.1}
  have hex : ∀ k : idx, ∃ (i j : Fin 3) (ε δ : F3), (ε = 1 ∨ ε = -1) ∧ (δ = 1 ∨ δ = -1) ∧
      O k.1 = ε • (Pi.single (⟨i.1, by omega⟩ : Fin 6) (1 : F3) +
                   δ • Pi.single (⟨j.1 + 3, by omega⟩ : Fin 6) (1 : F3)) := fun k => htype2 k.1 k.2
  choose row col eps sgn heps hsgn hOk using hex
  -- Key orthogonality: for k₁ ≠ k₂ in idx, either row k₁ = row k₂ or col k₁ = col k₂!
  have hgrid : ∀ k₁ k₂ : idx, row k₁ = row k₂ ∨ col k₁ = col k₂ := by
    intro k₁ k₂
    by_cases h12 : k₁ = k₂
    · left; rw [h12]
    · by_contra hne
      push Not at hne
      have hBne := hO.2 k₁.1 k₂.1 (fun h => h12 (Subtype.ext h))
      rw [hOk k₁, hOk k₂, B6_smul_left, B6_smul_right] at hBne
      apply hBne
      have h0 : B6 (Pi.single (⟨(row k₁).1, by omega⟩ : Fin 6) (1 : F3) +
                    sgn k₁ • Pi.single (⟨(col k₁).1 + 3, by omega⟩ : Fin 6) (1 : F3))
                   (Pi.single (⟨(row k₂).1, by omega⟩ : Fin 6) (1 : F3) +
                    sgn k₂ • Pi.single (⟨(col k₂).1 + 3, by omega⟩ : Fin 6) (1 : F3)) = 0 :=
        B6_type2_disjoint (row k₁) (row k₂) (col k₁) (col k₂) (sgn k₁) (sgn k₂) hne.1 hne.2
      rw [h0, mul_zero, mul_zero]
  -- Moreover, (row k, col k, sgn k) is injective on idx (6 elements)!
  have hinj3 : Function.Injective (fun k : idx => (row k, col k, sgn k)) := by
    intro k₁ k₂ heq
    by_contra hne
    have hBne := hO.2 k₁.1 k₂.1 (fun h => hne (Subtype.ext h))
    have hr : row k₁ = row k₂ := congr_arg Prod.fst heq
    have hc : col k₁ = col k₂ := congr_arg (fun p => p.2.1) heq
    have hs : sgn k₁ = sgn k₂ := congr_arg (fun p => p.2.2) heq
    rw [hOk k₁, hOk k₂, hr, hc, hs, B6_smul_left, B6_smul_right, B6_self] at hBne
    have hQ0 := Q6_type2 (row k₂) (col k₂) (sgn k₂) (hsgn k₂)
    rw [hQ0, mul_zero, mul_zero, mul_zero] at hBne
    exact hBne rfl
  -- Therefore either all k have the same col (→ Oreg) or all k have the same row (→ Ohall)!
  have hall_row_or_col : (∃ j₀ : Fin 3, ∀ k : idx, col k = j₀) ∨
      (∃ i₀ : Fin 3, ∀ k : idx, row k = i₀) := by
    by_contra hneither
    push Not at hneither
    let k₀ : idx := ⟨4, by omega⟩
    obtain ⟨k₁, hk₁⟩ := hneither.1 (col k₀)
    obtain ⟨k₂, hk₂⟩ := hneither.2 (row k₀)
    have h1 : row k₁ = row k₀ := (hgrid k₁ k₀).resolve_right hk₁
    have h2 : col k₂ = col k₀ := (hgrid k₂ k₀).resolve_left hk₂
    -- Now k₁ has (row k₀, c₁ ≠ col k₀) and k₂ has (r₂ ≠ row k₀, col k₀), contradicting hgrid k₁ k₂!
    rcases hgrid k₁ k₂ with hr | hc
    · exact hk₂ (hr.symm.trans h1)
    · exact hk₁ (hc.trans h2)
  have hidx_card : Fintype.card idx = 6 := by decide
  rcases hall_row_or_col with ⟨j₀, hcol⟩ | ⟨i₀, hrow⟩
  · -- All 6 points lie in column j₀: swap f_0 and f_{j₀} to get Oreg!
    let swapF : V6 ≃ₗ[F3] V6 :=
      let π := Equiv.swap (0 : Fin 3) j₀
      { toFun := fun v k => if h : 3 ≤ k.1 then v ⟨(π ⟨k.1 - 3, by omega⟩).1 + 3, by omega⟩ else v k
        invFun := fun v k => if h : 3 ≤ k.1 then v ⟨(π ⟨k.1 - 3, by omega⟩).1 + 3, by omega⟩ else v k
        map_add' := fun u v => by ext k; by_cases h : 3 ≤ k.1 <;> simp [h]
        map_smul' := fun c v => by ext k; by_cases h : 3 ≤ k.1 <;> simp [h]
        left_inv := fun v => by
          ext k; by_cases h : 3 ≤ k.1
          · simp [h, π]
          · simp [h]
        right_inv := fun v => by
          ext k; by_cases h : 3 ≤ k.1
          · simp [h, π]
          · simp [h] }
    have hswapF_iso : IsPmIsometry swapF := by
      refine ⟨1, Or.inl rfl, fun v => ?_⟩
      fin_cases j₀ <;>
        (simp only [Q6, swapF, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, one_mul];
         simp [Equiv.swap_apply_def]; try ring)
    -- Map each k : Fin 10 to its target index in Oreg:
    -- 0,1,2,3 ↦ 0,1,2,3; k ≥ 4 ↦ 4 + 2 * (row k).1 + (if sgn k = 1 then 0 else 1)
    let tgt : Fin 10 → Fin 10 := fun k =>
      if h : 4 ≤ k.1 then
        ⟨4 + 2 * (row ⟨k, h⟩).1 + (if sgn ⟨k, h⟩ = 1 then 0 else 1), by
          have := (row ⟨k, h⟩).2; split_ifs <;> omega⟩
      else k
    have htgt_inj : Function.Injective tgt := by
      intro k₁ k₂ heq
      by_cases h1' : 4 ≤ k₁.1 <;> by_cases h2' : 4 ≤ k₂.1
      · simp only [tgt, h1', h2', dite_true, Fin.mk.injEq] at heq
        have hr : row ⟨k₁, h1'⟩ = row ⟨k₂, h2'⟩ := by
          ext; split_ifs at heq <;> omega
        have hs : sgn ⟨k₁, h1'⟩ = sgn ⟨k₂, h2'⟩ := by
          rcases hsgn ⟨k₁, h1'⟩ with h₁ | h₁ <;> rcases hsgn ⟨k₂, h2'⟩ with h₂ | h₂ <;>
            simp_all <;> omega
        have hc : col ⟨k₁, h1'⟩ = col ⟨k₂, h2'⟩ := (hcol _).trans (hcol _).symm
        exact congr_arg Subtype.val (hinj3 (Prod.ext hr (Prod.ext hc hs)))
      · simp only [tgt, h1', h2', dite_true, dite_false] at heq
        have := congr_arg Fin.val heq; simp at this; omega
      · simp only [tgt, h1', h2', dite_true, dite_false] at heq
        have := congr_arg Fin.val heq; simp at this; omega
      · simp only [tgt, h1', h2', dite_false] at heq; exact heq
    let σ : Equiv.Perm (Fin 10) := Equiv.ofBijective tgt ⟨htgt_inj, Finite.injective_iff_surjective.mp htgt_inj⟩
    obtain ⟨ε₀, hε₀, hO0⟩ := h0
    obtain ⟨ε₁, hε₁, hO1⟩ := h1
    obtain ⟨ε₂, hε₂, hO2⟩ := h2
    obtain ⟨ε₃, hε₃, hO3⟩ := h3
    let ε : Fin 10 → F3 := fun k =>
      if h : 4 ≤ k.1 then eps ⟨k, h⟩
      else if k = 0 then ε₀ else if k = 1 then ε₁ else if k = 2 then ε₂ else ε₃
    refine ⟨swapF, σ, ε, hswapF_iso, ?_, Or.inl ?_⟩
    · intro k
      by_cases h : 4 ≤ k.1
      · simp [ε, h, heps]
      · fin_cases k <;> simp_all [ε]
    · intro k
      by_cases h : 4 ≤ k.1
      · simp only [ε, h, dite_true]
        have hσk : σ k = ⟨4 + 2 * (row ⟨k, h⟩).1 + (if sgn ⟨k, h⟩ = 1 then 0 else 1), by
            have := (row ⟨k, h⟩).2; split_ifs <;> omega⟩ := by
          change tgt k = _; simp only [tgt, h, dite_true]
        rw [hσk, hOk ⟨k, h⟩, map_smul, hcol ⟨k, h⟩]
        congr 1
        have haux : ∀ (r j' : Fin 3) (d : F3), (d = 1 ∨ d = -1) →
            (fun m : Fin 6 => if hm : 3 ≤ m.1 then
                (Pi.single (⟨r.1, by omega⟩ : Fin 6) (1 : F3) +
                  d • Pi.single (⟨j'.1 + 3, by omega⟩ : Fin 6) (1 : F3) : V6)
                  ⟨(Equiv.swap (0 : Fin 3) j' ⟨m.1 - 3, by omega⟩).1 + 3, by omega⟩
              else (Pi.single (⟨r.1, by omega⟩ : Fin 6) (1 : F3) +
                  d • Pi.single (⟨j'.1 + 3, by omega⟩ : Fin 6) (1 : F3) : V6) m) =
            Oreg ⟨4 + 2 * r.1 + (if d = 1 then 0 else 1), by have := r.2; split_ifs <;> omega⟩ := by
          intro r j' d hd
          fin_cases r <;> fin_cases j' <;> rcases hd with rfl | rfl <;>
            (ext m; fin_cases m <;>
              (simp [Oreg, Equiv.swap_apply_def, Pi.single_apply, show (-1 : F3) ≠ 1 by decide]))
        exact haux (row ⟨k, h⟩) j₀ (sgn ⟨k, h⟩) (hsgn ⟨k, h⟩)
      · have hsw_fix : ∀ v : V6, v 3 = 0 → v 4 = 0 → v 5 = 0 → swapF v = v := by
          intro v h3 h4 h5; ext m
          simp only [swapF, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
          split_ifs with hm
          · have hv0 : ∀ x : Fin 3, v ⟨x.1 + 3, by omega⟩ = 0 := fun x => by
              fin_cases x <;> assumption
            rw [hv0]; have : m = ⟨(⟨m.1 - 3, by omega⟩ : Fin 3).1 + 3, by omega⟩ := by ext; simp; omega
            rw [this, hv0]
          · rfl
        have hσk : σ k = k := by change tgt k = k; simp [tgt, h]
        rw [hσk]
        have hk4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
          have : k.1 < 4 := by omega
          fin_cases k <;> simp_all
        rcases hk4 with rfl | rfl | rfl | rfl
        · rw [hO0, map_smul, hsw_fix _ rfl rfl rfl]; simp [ε, Oreg]
        · rw [hO1, map_smul, hsw_fix _ rfl rfl rfl]; simp [ε, Oreg]
        · rw [hO2, map_smul, hsw_fix _ rfl rfl rfl]; simp [ε, Oreg]
        · rw [hO3, map_smul, hsw_fix _ rfl rfl rfl]; simp [ε, Oreg]
  · -- All 6 points lie in row i₀: swap e_0 and e_{i₀} to get Ohall!
    -- Wait: swapping e_0 and e_{i₀} fixes C = {(1,±1,±1,0,0,0)} as a set (permuting its 4 points up to ±1)!
    let swapE : V6 ≃ₗ[F3] V6 :=
      let π := Equiv.swap (0 : Fin 3) i₀
      { toFun := fun v k => if h : k.1 < 3 then v ⟨(π ⟨k.1, h⟩).1, by omega⟩ else v k
        invFun := fun v k => if h : k.1 < 3 then v ⟨(π ⟨k.1, h⟩).1, by omega⟩ else v k
        map_add' := fun u v => by ext k; by_cases h : k.1 < 3 <;> simp [h]
        map_smul' := fun c v => by ext k; by_cases h : k.1 < 3 <;> simp [h]
        left_inv := fun v => by
          ext k; by_cases h : k.1 < 3
          · simp [h, π]
          · simp [h]
        right_inv := fun v => by
          ext k; by_cases h : k.1 < 3
          · simp [h, π]
          · simp [h] }
    have hswapE_iso : IsPmIsometry swapE := by
      refine ⟨1, Or.inl rfl, fun v => ?_⟩
      fin_cases i₀ <;>
        (simp only [Q6, swapE, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, one_mul];
         simp [Equiv.swap_apply_def]; try ring)
    -- For k ∈ {0, 1, 2, 3}, swapE (O k) = ± Ohall (πC k) where πC permutes {0, 1, 2, 3}!
    have hC_map : ∀ k : Fin 4, ∃ (m : Fin 4) (η : F3), (η = 1 ∨ η = -1) ∧
        swapE (O ⟨k.1, by omega⟩) = η • Ohall ⟨m.1, by omega⟩ := by
      obtain ⟨ε₀, hε₀, hO0⟩ := h0
      obtain ⟨ε₁, hε₁, hO1⟩ := h1
      obtain ⟨ε₂, hε₂, hO2⟩ := h2
      obtain ⟨ε₃, hε₃, hO3⟩ := h3
      intro k
      fin_cases k
      · refine ⟨0, ε₀, hε₀, ?_⟩
        rw [show (⟨0, _⟩ : Fin 10) = 0 from rfl, hO0, map_smul]; congr 1
        fin_cases i₀ <;> decide
      · fin_cases i₀
        · refine ⟨1, ε₁, hε₁, by rw [show (⟨1, _⟩ : Fin 10) = 1 from rfl, hO1, map_smul]; congr 1; decide⟩
        · refine ⟨1, ε₁, hε₁, by rw [show (⟨1, _⟩ : Fin 10) = 1 from rfl, hO1, map_smul]; congr 1; decide⟩
        · refine ⟨3, -ε₁, by rcases hε₁ with rfl | rfl <;> decide, ?_⟩
          rw [show (⟨1, _⟩ : Fin 10) = 1 from rfl, hO1, map_smul]
          ext r; fin_cases r <;> simp [swapE, Ohall, Equiv.swap_apply_def]
      · fin_cases i₀
        · refine ⟨2, ε₂, hε₂, by rw [show (⟨2, _⟩ : Fin 10) = 2 from rfl, hO2, map_smul]; congr 1; decide⟩
        · refine ⟨3, -ε₂, by rcases hε₂ with rfl | rfl <;> decide, ?_⟩
          rw [show (⟨2, _⟩ : Fin 10) = 2 from rfl, hO2, map_smul]
          ext r; fin_cases r <;> simp [swapE, Ohall, Equiv.swap_apply_def]
        · refine ⟨2, ε₂, hε₂, by rw [show (⟨2, _⟩ : Fin 10) = 2 from rfl, hO2, map_smul]; congr 1; decide⟩
      · fin_cases i₀
        · refine ⟨3, ε₃, hε₃, by rw [show (⟨3, _⟩ : Fin 10) = 3 from rfl, hO3, map_smul]; congr 1; decide⟩
        · refine ⟨2, -ε₃, by rcases hε₃ with rfl | rfl <;> decide, ?_⟩
          rw [show (⟨3, _⟩ : Fin 10) = 3 from rfl, hO3, map_smul]
          ext r; fin_cases r <;> simp [swapE, Ohall, Equiv.swap_apply_def]
        · refine ⟨1, -ε₃, by rcases hε₃ with rfl | rfl <;> decide, ?_⟩
          rw [show (⟨3, _⟩ : Fin 10) = 3 from rfl, hO3, map_smul]
          ext r; fin_cases r <;> simp [swapE, Ohall, Equiv.swap_apply_def]
    choose mC ηC hηC hCeq using hC_map
    let tgt : Fin 10 → Fin 10 := fun k =>
      if h : 4 ≤ k.1 then
        ⟨4 + 2 * (col ⟨k, h⟩).1 + (if sgn ⟨k, h⟩ = 1 then 0 else 1), by
          have := (col ⟨k, h⟩).2; split_ifs <;> omega⟩
      else ⟨(mC ⟨k.1, by omega⟩).1, by omega⟩
    let ε : Fin 10 → F3 := fun k =>
      if h : 4 ≤ k.1 then eps ⟨k, h⟩ else ηC ⟨k.1, by omega⟩
    have hmatch : ∀ k : Fin 10, swapE (O k) = ε k • Ohall (tgt k) := by
      intro k
      by_cases h : 4 ≤ k.1
      · simp only [ε, tgt, h, dite_true]
        rw [hOk ⟨k, h⟩, map_smul, hrow ⟨k, h⟩]
        congr 1
        have haux : ∀ (c i' : Fin 3) (d : F3), (d = 1 ∨ d = -1) →
            (fun m : Fin 6 => if hm : m.1 < 3 then
                (Pi.single (⟨i'.1, by omega⟩ : Fin 6) (1 : F3) +
                  d • Pi.single (⟨c.1 + 3, by omega⟩ : Fin 6) (1 : F3) : V6)
                  ⟨(Equiv.swap (0 : Fin 3) i' ⟨m.1, hm⟩).1, by omega⟩
              else (Pi.single (⟨i'.1, by omega⟩ : Fin 6) (1 : F3) +
                  d • Pi.single (⟨c.1 + 3, by omega⟩ : Fin 6) (1 : F3) : V6) m) =
            Ohall ⟨4 + 2 * c.1 + (if d = 1 then 0 else 1), by have := c.2; split_ifs <;> omega⟩ := by
          intro c i' d hd
          fin_cases c <;> fin_cases i' <;> rcases hd with rfl | rfl <;>
            (ext m; fin_cases m <;>
              (simp [Ohall, Equiv.swap_apply_def, Pi.single_apply, show (-1 : F3) ≠ 1 by decide]))
        exact haux (col ⟨k, h⟩) i₀ (sgn ⟨k, h⟩) (hsgn ⟨k, h⟩)
      · simp only [ε, tgt, h, dite_false]
        exact hCeq ⟨k.1, by omega⟩
    have htgt_inj : Function.Injective tgt := by
      intro k₁ k₂ heq
      by_contra hne
      have hBne := hO.2 k₁ k₂ hne
      obtain ⟨sE, hsE, hBE⟩ := hswapE_iso.B6_eq
      have hB1 : B6 (swapE (O k₁)) (swapE (O k₂)) ≠ 0 := by
        rw [hBE]; exact mul_ne_zero (by rcases hsE with rfl | rfl <;> decide) hBne
      rw [hmatch k₁, hmatch k₂, heq, B6_smul_left, B6_smul_right, B6_self,
        (Ohall_isOvoid.1 (tgt k₂)).2] at hB1
      simp at hB1
    let σ : Equiv.Perm (Fin 10) :=
      Equiv.ofBijective tgt ⟨htgt_inj, Finite.injective_iff_surjective.mp htgt_inj⟩
    refine ⟨swapE, σ, ε, hswapE_iso, ?_, Or.inr hmatch⟩
    intro k
    by_cases h : 4 ≤ k.1
    · simp [ε, h, heps]
    · simp [ε, h, hηC]

set_option maxHeartbeats 1200000 in
/-- **Proposition 1 (`prop:ovoids`, Diagonal Classification of `Q⁺(5, 3)` Ovoids)**:
Every 10-point ovoid `O` of `Q⁺(5, 3)` is `±`-isometric (up to permutation and nonzero signs)
to either `Oreg` or `Ohall`. -/
theorem q53_ovoid_classification (O : Fin 10 → V6) (hO : IsOvoid O) :
    ∃ (T : V6 ≃ₗ[F3] V6) (σ : Equiv.Perm (Fin 10)) (ε : Fin 10 → F3),
      IsPmIsometry T ∧ (∀ i, ε i = 1 ∨ ε i = -1) ∧
      ((∀ i, T (O i) = ε i • Oreg (σ i)) ∨ (∀ i, T (O i) = ε i • Ohall (σ i))) := by
  -- Helper: given an ovoid O' and 4 distinct indices whose images are ±p₁, ±p₂, ±p₃, ±p₄, we are done by ovoid_case1_std
  have hdone_of_4 : ∀ (O' : Fin 10 → V6), IsOvoid O' →
      (∃ (T₀ : V6 ≃ₗ[F3] V6), IsPmIsometry T₀ ∧ ∀ i, O' i = T₀ (O i)) →
      (∃ (i₀ i₁ i₂ i₃ : Fin 10), i₀ ≠ i₁ ∧ i₀ ≠ i₂ ∧ i₀ ≠ i₃ ∧ i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ ∧
        (∃ ε : F3, (ε = 1 ∨ ε = -1) ∧ O' i₀ = ε • ![1, 1, 1, 0, 0, 0]) ∧
        (∃ ε : F3, (ε = 1 ∨ ε = -1) ∧ O' i₁ = ε • ![1, 1, -1, 0, 0, 0]) ∧
        (∃ ε : F3, (ε = 1 ∨ ε = -1) ∧ O' i₂ = ε • ![1, -1, 1, 0, 0, 0]) ∧
        (∃ ε : F3, (ε = 1 ∨ ε = -1) ∧ O' i₃ = ε • ![1, -1, -1, 0, 0, 0])) →
      ∃ (T : V6 ≃ₗ[F3] V6) (σ : Equiv.Perm (Fin 10)) (ε : Fin 10 → F3),
        IsPmIsometry T ∧ (∀ i, ε i = 1 ∨ ε i = -1) ∧
        ((∀ i, T (O i) = ε i • Oreg (σ i)) ∨ (∀ i, T (O i) = ε i • Ohall (σ i))) := by
    rintro O' hO' ⟨T₀, hT₀, hO'eq⟩ ⟨i₀, i₁, i₂, i₃, h01, h02, h03, h12, h13, h23, c0, c1, c2, c3⟩
    -- Build permutation τ sending 0 ↦ i₀, 1 ↦ i₁, 2 ↦ i₂, 3 ↦ i₃
    let S4 : Finset (Fin 10) := {i₀, i₁, i₂, i₃}
    have hS4_card : S4.card = 4 := by
      simp [S4, Finset.card_insert_of_notMem, h01, h02, h03, h12, h13, h23]
    have hcomp_card : (Finset.univ \ S4).card = 6 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hS4_card]
    let e6 : Fin 6 ≃ {x : Fin 10 // x ∈ Finset.univ \ S4} :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcomp_card])).symm
    let τfn : Fin 10 → Fin 10 := fun k =>
      if k = 0 then i₀ else if k = 1 then i₁ else if k = 2 then i₂ else if k = 3 then i₃
      else (e6 ⟨k.1 - 4, by omega⟩).1
    have hτ_inj : Function.Injective τfn := by
      intro a b hab
      have he6_not : ∀ m : Fin 6, (e6 m).1 ∉ S4 := fun m => (Finset.mem_sdiff.mp (e6 m).2).2
      by_cases ha : a.1 < 4 <;> by_cases hb : b.1 < 4
      · fin_cases a <;> fin_cases b <;> simp_all [τfn, h01, h02, h03, h12, h13, h23]
      · exfalso
        have hnot := he6_not ⟨b.1 - 4, by omega⟩
        have hb0 : b ≠ 0 := by intro h; subst h; omega
        have hb1 : b ≠ 1 := by intro h; subst h; omega
        have hb2 : b ≠ 2 := by intro h; subst h; omega
        have hb3 : b ≠ 3 := by intro h; subst h; omega
        have htb : τfn b = (e6 ⟨b.1 - 4, by omega⟩).1 := by simp [τfn, hb0, hb1, hb2, hb3]
        rw [htb] at hab
        fin_cases a <;> simp_all [τfn, S4]
      · exfalso
        have hnot := he6_not ⟨a.1 - 4, by omega⟩
        have ha0 : a ≠ 0 := by intro h; subst h; omega
        have ha1 : a ≠ 1 := by intro h; subst h; omega
        have ha2 : a ≠ 2 := by intro h; subst h; omega
        have ha3 : a ≠ 3 := by intro h; subst h; omega
        have hta : τfn a = (e6 ⟨a.1 - 4, by omega⟩).1 := by simp [τfn, ha0, ha1, ha2, ha3]
        rw [hta] at hab
        fin_cases b <;> simp_all [τfn, S4]
      · simp only [τfn, show a ≠ 0 by intro h; subst h; omega,
          show a ≠ 1 by intro h; subst h; omega, show a ≠ 2 by intro h; subst h; omega,
          show a ≠ 3 by intro h; subst h; omega, show b ≠ 0 by intro h; subst h; omega,
          show b ≠ 1 by intro h; subst h; omega, show b ≠ 2 by intro h; subst h; omega,
          show b ≠ 3 by intro h; subst h; omega, ↓reduceIte] at hab
        have hsub : (⟨a.1 - 4, by omega⟩ : Fin 6) = ⟨b.1 - 4, by omega⟩ :=
          e6.injective (Subtype.ext hab)
        have := congr_arg Fin.val hsub; dsimp at this; exact Fin.ext (by omega)
    let τ : Equiv.Perm (Fin 10) := Equiv.ofBijective τfn ⟨hτ_inj, Finite.injective_iff_surjective.mp hτ_inj⟩
    have hO'τ : IsOvoid (O' ∘ τ) :=
      ⟨fun i => hO'.1 (τ i), fun i j hij => hO'.2 (τ i) (τ j) (fun h => hij (τ.injective h))⟩
    have hτ0 : τ 0 = i₀ := by change τfn 0 = i₀; simp [τfn]
    have hτ1 : τ 1 = i₁ := by change τfn 1 = i₁; simp [τfn]
    have hτ2 : τ 2 = i₂ := by change τfn 2 = i₂; simp [τfn]
    have hτ3 : τ 3 = i₃ := by change τfn 3 = i₃; simp [τfn]
    obtain ⟨T₁, σ₁, ε₁, hT₁, hε₁, hres⟩ := ovoid_case1_std (O' ∘ τ) hO'τ
      (by simpa [Function.comp, hτ0] using c0)
      (by simpa [Function.comp, hτ1] using c1)
      (by simpa [Function.comp, hτ2] using c2)
      (by simpa [Function.comp, hτ3] using c3)
    refine ⟨T₀.trans T₁, τ.symm.trans σ₁, fun i => ε₁ (τ.symm i), hT₀.comp hT₁,
      fun i => hε₁ (τ.symm i), ?_⟩
    rcases hres with hreg | hhall
    · left; intro i; have := hreg (τ.symm i); simp [hO'eq] at this; exact this
    · right; intro i; have := hhall (τ.symm i); simp [hO'eq] at this; exact this
  -- Apply exists_pmIsometry_std_triple to O 0, O 1, O 2
  obtain ⟨T₀, ε₀, ε₁, ε₂, hT₀, hε₀, hε₁, hε₂, hTp0, hTp1, hTp2⟩ :=
    exists_pmIsometry_std_triple (hO.1 0).2 (hO.1 1).2 (hO.1 2).2
      (hO.2 0 1 (by decide)) (hO.2 0 2 (by decide)) (hO.2 1 2 (by decide))
  let O' : Fin 10 → V6 := fun i => T₀ (O i)
  have hO' : IsOvoid O' := by
    obtain ⟨sB, hsB, hB₀⟩ := hT₀.B6_eq
    obtain ⟨s₀, hs₀, hQ₀⟩ := hT₀
    have hsB0 : sB ≠ 0 := by rcases hsB with rfl | rfl <;> decide
    refine ⟨fun i => ⟨fun h => (hO.1 i).1 (T₀.injective (by simpa [O'] using h)),
      by simp [O', hQ₀, (hO.1 i).2]⟩,
      fun i j hij => by simp [O', hB₀]; exact ⟨hsB0, hO.2 i j hij⟩⟩
  -- Case 1: Some O' k (k ≥ 3) is ±p₄ = ±(1, -1, -1, 0, 0, 0)
  by_cases hp4 : ∃ k : Fin 10, 3 ≤ k.1 ∧ ∃ ε : F3, (ε = 1 ∨ ε = -1) ∧ O' k = ε • ![1, -1, -1, 0, 0, 0]
  · obtain ⟨k, hk, ε₃, hε₃, hOk⟩ := hp4
    exact hdone_of_4 O' hO' ⟨T₀, hT₀, fun _ => rfl⟩
      ⟨0, 1, 2, k, by decide, by decide, fun h => by subst h; omega, by decide,
        fun h => by subst h; omega, fun h => by subst h; omega,
        ⟨ε₀, hε₀, hTp0⟩, ⟨ε₁, hε₁, hTp1⟩, ⟨ε₂, hε₂, hTp2⟩, ⟨ε₃, hε₃, hOk⟩⟩
  · -- Case 2: No O' k (k ≥ 3) is ±p₄. Partition {k ≥ 3} (size 7) into Type I and Type II
    push Not at hp4
    let rest : Finset (Fin 10) := Finset.univ.filter (fun k : Fin 10 => 3 ≤ k.1)
    have hrest_card : rest.card = 7 := by decide
    have hrest_cls : ∀ k ∈ rest,
        (∃ ε s₁ s₂ s₃ : F3, (ε = 1 ∨ ε = -1) ∧ s₁ ≠ 0 ∧ s₂ ≠ 0 ∧ s₃ ≠ 0 ∧
          O' k = ε • ![1, -1, -1, s₁, s₂, s₃]) ∨
        (∃ (i j : Fin 3) (ε δ : F3), (ε = 1 ∨ ε = -1) ∧ (δ = 1 ∨ δ = -1) ∧
          O' k = ε • (Pi.single (⟨i.1, by omega⟩ : Fin 6) (1 : F3) +
                      δ • Pi.single (⟨j.1 + 3, by omega⟩ : Fin 6) (1 : F3))) := by
      intro k hk
      have hk3 : 3 ≤ k.1 := (Finset.mem_filter.mp hk).2
      have hB0 : B6 (O' k) ![1, 1, 1, 0, 0, 0] ≠ 0 := by
        have hne := hO'.2 k 0 (fun h => by subst h; omega)
        rw [show O' 0 = ε₀ • ![1, 1, 1, 0, 0, 0] from hTp0, B6_smul_right] at hne
        exact right_ne_zero_of_mul hne
      have hB1 : B6 (O' k) ![1, 1, -1, 0, 0, 0] ≠ 0 := by
        have hne := hO'.2 k 1 (fun h => by subst h; omega)
        rw [show O' 1 = ε₁ • ![1, 1, -1, 0, 0, 0] from hTp1, B6_smul_right] at hne
        exact right_ne_zero_of_mul hne
      have hB2 : B6 (O' k) ![1, -1, 1, 0, 0, 0] ≠ 0 := by
        have hne := hO'.2 k 2 (fun h => by subst h; omega)
        rw [show O' 2 = ε₂ • ![1, -1, 1, 0, 0, 0] from hTp2, B6_smul_right] at hne
        exact right_ne_zero_of_mul hne
      rcases classify_std_nonorth (O' k) (hO'.1 k).2 hB0 hB1 hB2 with ⟨ε, hε, hEq⟩ | hT1 | hT2
      · exact absurd hEq (hp4 k hk3 ε hε)
      · exact Or.inl hT1
      · exact Or.inr hT2
    let T1 := rest.filter (fun k => ∃ ε s₁ s₂ s₃ : F3, (ε = 1 ∨ ε = -1) ∧ s₁ ≠ 0 ∧ s₂ ≠ 0 ∧ s₃ ≠ 0 ∧
      O' k = ε • ![1, -1, -1, s₁, s₂, s₃])
    let T2 := rest.filter (fun k => ¬∃ ε s₁ s₂ s₃ : F3, (ε = 1 ∨ ε = -1) ∧ s₁ ≠ 0 ∧ s₂ ≠ 0 ∧ s₃ ≠ 0 ∧
      O' k = ε • ![1, -1, -1, s₁, s₂, s₃])
    have hcard_sum : T1.card + T2.card = 7 := by
      rw [Finset.card_filter_add_card_filter_not, hrest_card]
    -- Show |T1| ≤ 4 (since opposite signs (s₁, s₂, s₃) and (-s₁, -s₂, -s₃) are orthogonal!)
    have hT1_le : T1.card ≤ 4 := by
      -- Map each k ∈ T1 to {s, -s} via canonical sign s₁' = 1: (s₁*s₂, s₁*s₃) ∈ {±1}² (size 4)!
      let f1 : Fin 10 → F3 × F3 := fun k => (O' k 3 * O' k 4, O' k 3 * O' k 5)
      have hf1_sub : T1.image f1 ⊆ {(1, 1), (1, -1), (-1, 1), (-1, -1)} := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨k, hk, rfl⟩
        obtain ⟨ε, s₁, s₂, s₃, hε, hs1, hs2, hs3, hEq⟩ := (Finset.mem_filter.mp hk).2
        have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> decide
        have hp1 : O' k 3 * O' k 4 = s₁ * s₂ := by rw [hEq]; simp; linear_combination s₁ * s₂ * hε2
        have hp2 : O' k 3 * O' k 5 = s₁ * s₃ := by rw [hEq]; simp; linear_combination s₁ * s₃ * hε2
        simp only [f1, hp1, hp2, Finset.mem_insert, Finset.mem_singleton]
        rcases f3_eq_one_or_neg_one hs1 with rfl | rfl <;>
        rcases f3_eq_one_or_neg_one hs2 with rfl | rfl <;>
        rcases f3_eq_one_or_neg_one hs3 with rfl | rfl <;> decide
      have hf1_inj : Set.InjOn f1 ↑T1 := by
        intro k₁ hk₁ k₂ hk₂ heq
        by_contra hne
        obtain ⟨ε₁, a₁, a₂, a₃, hε₁, ha1, ha2, ha3, hEq1⟩ := (Finset.mem_filter.mp hk₁).2
        obtain ⟨ε₂, b₁, b₂, b₃, hε₂, hb1, hb2, hb3, hEq2⟩ := (Finset.mem_filter.mp hk₂).2
        have hBne := hO'.2 k₁ k₂ hne
        rw [hEq1, hEq2, B6_smul_left, B6_smul_right] at hBne
        apply hBne
        have hε12 : ε₁ * ε₁ = 1 := by rcases hε₁ with rfl | rfl <;> decide
        have hε22 : ε₂ * ε₂ = 1 := by rcases hε₂ with rfl | rfl <;> decide
        have heq1 : a₁ * a₂ = b₁ * b₂ := by
          have := congr_arg Prod.fst heq
          simp only [f1, hEq1, hEq2, Pi.smul_apply, smul_eq_mul, Matrix.cons_val] at this
          linear_combination this - (a₁ * a₂) * hε12 + (b₁ * b₂) * hε22
        have heq2 : a₁ * a₃ = b₁ * b₃ := by
          have := congr_arg Prod.snd heq
          simp only [f1, hEq1, hEq2, Pi.smul_apply, smul_eq_mul, Matrix.cons_val] at this
          linear_combination this - (a₁ * a₃) * hε12 + (b₁ * b₃) * hε22
        have h0 : B6 ![1, -1, -1, a₁, a₂, a₃] ![1, -1, -1, b₁, b₂, b₃] = 0 := by
          have ha12 : a₁ * a₁ = 1 := f3_sq_eq_one ha1
          have hb12 : b₁ * b₁ = 1 := f3_sq_eq_one hb1
          have ha22 : a₂ * a₂ = 1 := f3_sq_eq_one ha2
          have ha32 : a₃ * a₃ = 1 := f3_sq_eq_one ha3
          have hb2_eq : b₂ = (a₁ * b₁) * a₂ := by
            calc b₂ = (b₁ * b₁) * b₂ := by rw [hb12, one_mul]
              _ = b₁ * (b₁ * b₂) := by ring
              _ = b₁ * (a₁ * a₂) := by rw [← heq1]
              _ = (a₁ * b₁) * a₂ := by ring
          have hb3_eq : b₃ = (a₁ * b₁) * a₃ := by
            calc b₃ = (b₁ * b₁) * b₃ := by rw [hb12, one_mul]
              _ = b₁ * (b₁ * b₃) := by ring
              _ = b₁ * (a₁ * a₃) := by rw [← heq2]
              _ = (a₁ * b₁) * a₃ := by ring
          simp only [B6, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hb2_eq, hb3_eq]
          have h30 : (3 : F3) = 0 := by decide
          linear_combination 2 * h30 - 2 * (a₁ * b₁) * (ha22 + ha32 + h30)
        rw [h0, mul_zero, mul_zero]
      have hle := Finset.card_le_card hf1_sub
      rw [Finset.card_image_of_injOn hf1_inj] at hle
      exact hle.trans (show ({(1, 1), (1, -1), (-1, 1), (-1, -1)} : Finset (F3 × F3)).card ≤ 4 by decide)
    -- Show |T2| ≤ 3 (since |T1| ≥ 1 implies at most 1 Type II point per cell, and all lie in 1 row or col!)
    have hT1_nonempty : T1.Nonempty := by
      -- If T1 = ∅, then |T2| = 7, impossible since all Type II points lie in 1 row or col (≤ 6 points)
      -- Wait: prove |T1| ≥ 1 directly by showing |T2| ≤ 6 always!
      apply Finset.card_pos.mp
      by_contra h0
      have hT2_7 : T2.card = 7 := by omega
      -- Every k ∈ T2 is Type II; map to (i, j, δ) (injective) and all lie in 1 row or col (≤ 6)
      have hT2_t2 : ∀ k ∈ T2, ∃ (i j : Fin 3) (ε δ : F3), (ε = 1 ∨ ε = -1) ∧ (δ = 1 ∨ δ = -1) ∧
          O' k = ε • (Pi.single (⟨i.1, by omega⟩ : Fin 6) (1 : F3) +
                      δ • Pi.single (⟨j.1 + 3, by omega⟩ : Fin 6) (1 : F3)) := fun k hk =>
        (hrest_cls k (Finset.mem_filter.mp hk).1).resolve_left (Finset.mem_filter.mp hk).2
      choose r2 c2 e2 d2 he2 hd2 hO2 using fun k : T2 => hT2_t2 k.1 k.2
      have hgrid : ∀ k₁ k₂ : T2, r2 k₁ = r2 k₂ ∨ c2 k₁ = c2 k₂ := by
        intro k₁ k₂
        by_cases h12 : k₁ = k₂
        · left; rw [h12]
        · by_contra hne; push Not at hne
          have hBne := hO'.2 k₁.1 k₂.1 (fun h => h12 (Subtype.ext h))
          rw [hO2 k₁, hO2 k₂, B6_smul_left, B6_smul_right] at hBne
          apply hBne
          have h0' := B6_type2_disjoint (r2 k₁) (r2 k₂) (c2 k₁) (c2 k₂) (d2 k₁) (d2 k₂) hne.1 hne.2
          rw [h0', mul_zero, mul_zero]
      have hinj : Function.Injective (fun k : T2 => (r2 k, c2 k, d2 k)) := by
        intro k₁ k₂ heq; by_contra hne
        have hBne := hO'.2 k₁.1 k₂.1 (fun h => hne (Subtype.ext h))
        have hr : r2 k₁ = r2 k₂ := congr_arg Prod.fst heq
        have hc : c2 k₁ = c2 k₂ := congr_arg (fun p => p.2.1) heq
        have hd : d2 k₁ = d2 k₂ := congr_arg (fun p => p.2.2) heq
        rw [hO2 k₁, hO2 k₂, hr, hc, hd, B6_smul_left, B6_smul_right, B6_self] at hBne
        have hQ0 := Q6_type2 (r2 k₂) (c2 k₂) (d2 k₂) (hd2 k₂)
        rw [hQ0, mul_zero, mul_zero, mul_zero] at hBne; exact hBne rfl
      -- All lie in 1 row or 1 col => at most 3 * 2 = 6 points!
      have hT2_ne : Nonempty T2 := Fintype.card_pos_iff.mp (by rw [Fintype.card_coe, hT2_7]; omega)
      let k₀ : T2 := Classical.arbitrary T2
      have hrc : (∀ k : T2, c2 k = c2 k₀) ∨ (∀ k : T2, r2 k = r2 k₀) := by
        by_contra hne; push Not at hne
        obtain ⟨k₁, hk₁⟩ := hne.1; obtain ⟨k₂, hk₂⟩ := hne.2
        have h1 := (hgrid k₁ k₀).resolve_right hk₁
        have h2 := (hgrid k₂ k₀).resolve_left hk₂
        rcases hgrid k₁ k₂ with hr | hc
        · exact hk₂ (hr.symm.trans h1)
        · exact hk₁ (hc.trans h2)
      have hle6 : Fintype.card T2 ≤ 6 := by
        rcases hrc with hc | hr
        · have hinj' : Function.Injective (fun k : T2 => (r2 k, decide (d2 k = 1))) := fun a b h => by
            have h1 : r2 a = r2 b := congr_arg Prod.fst h
            have h2 : decide (d2 a = 1) = decide (d2 b = 1) := congr_arg Prod.snd h
            apply hinj
            refine Prod.ext h1 (Prod.ext ((hc a).trans (hc b).symm) ?_)
            rcases hd2 a with ha | ha <;> rcases hd2 b with hb | hb <;> simp_all
          simpa using Fintype.card_le_of_injective _ hinj'
        · have hinj' : Function.Injective (fun k : T2 => (c2 k, decide (d2 k = 1))) := fun a b h => by
            have h1 : c2 a = c2 b := congr_arg Prod.fst h
            have h2 : decide (d2 a = 1) = decide (d2 b = 1) := congr_arg Prod.snd h
            apply hinj
            refine Prod.ext ((hr a).trans (hr b).symm) (Prod.ext h1 ?_)
            rcases hd2 a with ha | ha <;> rcases hd2 b with hb | hb <;> simp_all
          simpa using Fintype.card_le_of_injective _ hinj'
      rw [Fintype.card_coe, hT2_7] at hle6; omega
    -- Now with T1 nonempty, any k₁ ∈ T1 fixes the sign δ of every Type II point at cell (i, j)!
    -- So |T2| ≤ 3, hence |T1| = 4 and |T2| = 3!
    -- Moreover, the 4 Type I points satisfy v_{++} + v_{--} = v_{+-} + v_{-+}, so all 4 are coplanar!
    have hT1_card4 : T1.card = 4 := by
      -- Since |T1| ≤ 4 and |T1| + |T2| = 7, suffices to show |T2| ≤ 3
      have hT2_le3 : T2.card ≤ 3 := by
        obtain ⟨k₁, hk₁⟩ := hT1_nonempty
        obtain ⟨ε₁', s₁, s₂, s₃, _, hs1, hs2, hs3, hO1'⟩ := (Finset.mem_filter.mp hk₁).2
        have hT2_t2 : ∀ k ∈ T2, ∃ (i j : Fin 3) (ε δ : F3), (ε = 1 ∨ ε = -1) ∧ (δ = 1 ∨ δ = -1) ∧
            O' k = ε • (Pi.single (⟨i.1, by omega⟩ : Fin 6) (1 : F3) +
                        δ • Pi.single (⟨j.1 + 3, by omega⟩ : Fin 6) (1 : F3)) := fun k hk =>
          (hrest_cls k (Finset.mem_filter.mp hk).1).resolve_left (Finset.mem_filter.mp hk).2
        choose r2 c2 e2 d2 he2 hd2 hO2 using fun k : T2 => hT2_t2 k.1 k.2
        -- For each k : T2, B6 (O' k₁) (O' k) ≠ 0 fixes d2 k uniquely from (r2 k, c2 k)!
        have hcell_inj : Function.Injective (fun k : T2 => (r2 k, c2 k)) := by
          intro a b hab
          by_contra hne
          have hr : r2 a = r2 b := congr_arg Prod.fst hab
          have hc : c2 a = c2 b := congr_arg Prod.snd hab
          have hd_ne : d2 a ≠ d2 b := by
            intro hd
            have hBne := hO'.2 a.1 b.1 (fun h => hne (Subtype.ext h))
            rw [hO2 a, hO2 b, hr, hc, hd, B6_smul_left, B6_smul_right, B6_self] at hBne
            have hQ0 := Q6_type2 (r2 b) (c2 b) (d2 b) (hd2 b)
            rw [hQ0, mul_zero, mul_zero, mul_zero] at hBne; exact hBne rfl
          -- One of d2 a, d2 b makes B6 (O' k₁) (O' _) = 0!
          have hBa := hO'.2 k₁ a.1 (fun h => (Finset.mem_filter.mp a.2).2 (h ▸ (Finset.mem_filter.mp hk₁).2))
          have hBb := hO'.2 k₁ b.1 (fun h => (Finset.mem_filter.mp b.2).2 (h ▸ (Finset.mem_filter.mp hk₁).2))
          rw [hO1', hO2 a, B6_smul_left, B6_smul_right] at hBa
          rw [hO1', hO2 b, B6_smul_left, B6_smul_right] at hBb
          have hBa' := right_ne_zero_of_mul (right_ne_zero_of_mul hBa)
          have hBb' := right_ne_zero_of_mul (right_ne_zero_of_mul hBb)
          rw [hr, hc] at hBa'
          -- Since d2 a, d2 b ∈ {±1} and d2 a ≠ d2 b, we have d2 b = -d2 a!
          have hdb_eq : d2 b = -d2 a := by
            rcases hd2 a with ha | ha <;> rcases hd2 b with hb | hb <;>
              (rw [ha, hb] at hd_ne ⊢; try (first | exact absurd rfl hd_ne | decide))
          let v : V6 := ![1, -1, -1, s₁, s₂, s₃]
          have hBv : ∀ (r' c' : Fin 3) (d' : F3),
              B6 v (Pi.single (⟨r'.1, by omega⟩ : Fin 6) (1 : F3) +
                    d' • Pi.single (⟨c'.1 + 3, by omega⟩ : Fin 6) (1 : F3)) =
              2 * (v ⟨r'.1, by omega⟩ - d' * v ⟨c'.1 + 3, by omega⟩) := by
            intro r' c' d'
            fin_cases r' <;> fin_cases c' <;>
              (simp [B6, v, Pi.single_apply]; first | exact Or.inl trivial | (left; ring))
          have hmul0 : B6 v (Pi.single (⟨(r2 b).1, by omega⟩ : Fin 6) (1 : F3) +
                d2 a • Pi.single (⟨(c2 b).1 + 3, by omega⟩ : Fin 6) (1 : F3)) *
              B6 v (Pi.single (⟨(r2 b).1, by omega⟩ : Fin 6) (1 : F3) +
                d2 b • Pi.single (⟨(c2 b).1 + 3, by omega⟩ : Fin 6) (1 : F3)) = 0 := by
            rw [hBv, hBv, hdb_eq]
            have hvr : v ⟨(r2 b).1, by omega⟩ ^ 2 = 1 := by
              rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) (r2 b) with h | h | h <;>
                simp [h, v]
            have hvc : v ⟨(c2 b).1 + 3, by omega⟩ ^ 2 = 1 := by
              rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) (c2 b) with h | h | h
              · simp only [h, Fin.val_zero, zero_add]; change s₁ ^ 2 = 1; rw [sq, f3_sq_eq_one hs1]
              · simp only [h, Fin.val_one]; change s₂ ^ 2 = 1; rw [sq, f3_sq_eq_one hs2]
              · simp only [h, Fin.val_two]; change s₃ ^ 2 = 1; rw [sq, f3_sq_eq_one hs3]
            have hda2 : d2 a ^ 2 = 1 := by rcases hd2 a with h | h <;> rw [h] <;> decide
            calc 2 * (v ⟨(r2 b).1, by omega⟩ - d2 a * v ⟨(c2 b).1 + 3, by omega⟩) *
                 (2 * (v ⟨(r2 b).1, by omega⟩ - -d2 a * v ⟨(c2 b).1 + 3, by omega⟩))
                = 4 * (v ⟨(r2 b).1, by omega⟩ ^ 2 - d2 a ^ 2 * v ⟨(c2 b).1 + 3, by omega⟩ ^ 2) := by ring
              _ = 4 * (1 - 1 * 1) := by rw [hvr, hda2, hvc]
              _ = 0 := by ring
          exact mul_ne_zero hBa' hBb' hmul0
        -- All Type II points still lie in 1 row or 1 col => at most 3 cells!
        by_cases hT2e : T2.card = 0
        · omega
        · have hT2_ne : Nonempty T2 := Fintype.card_pos_iff.mp (by rw [Fintype.card_coe]; omega)
          let k₀ : T2 := Classical.arbitrary T2
          have hgrid : ∀ k₁' k₂' : T2, r2 k₁' = r2 k₂' ∨ c2 k₁' = c2 k₂' := by
            intro a b; by_cases h12 : a = b
            · left; rw [h12]
            · by_contra hne; push Not at hne
              have hBne := hO'.2 a.1 b.1 (fun h => h12 (Subtype.ext h))
              rw [hO2 a, hO2 b, B6_smul_left, B6_smul_right] at hBne; apply hBne
              have h0' := B6_type2_disjoint (r2 a) (r2 b) (c2 a) (c2 b) (d2 a) (d2 b) hne.1 hne.2
              rw [h0', mul_zero, mul_zero]
          have hrc : (∀ k : T2, c2 k = c2 k₀) ∨ (∀ k : T2, r2 k = r2 k₀) := by
            by_contra hne; push Not at hne
            obtain ⟨a, ha⟩ := hne.1; obtain ⟨b, hb⟩ := hne.2
            have h1 := (hgrid a k₀).resolve_right ha
            have h2 := (hgrid b k₀).resolve_left hb
            rcases hgrid a b with hr | hc
            · exact hb (hr.symm.trans h1)
            · exact ha (hc.trans h2)
          have hle3 : Fintype.card T2 ≤ 3 := by
            rcases hrc with hc | hr
            · have hinj' : Function.Injective r2 := fun a b h =>
                hcell_inj (Prod.ext h ((hc a).trans (hc b).symm))
              exact (Fintype.card_le_of_injective _ hinj').trans (by decide)
            · have hinj' : Function.Injective c2 := fun a b h =>
                hcell_inj (Prod.ext ((hr a).trans (hr b).symm) h)
              exact (Fintype.card_le_of_injective _ hinj').trans (by decide)
          rw [Fintype.card_coe] at hle3; exact hle3
      omega
    -- Now |T1| = 4 and |T2| = 3. The 4 Type I points satisfy O' k = ±(1, -1, -1; s₁, s₂, s₃)
    -- and the 3 Type II points force them to share one coordinate s_j = σ_j (so their span has dim 3)!
    -- In fact, even simpler: ANY 4 Type I points that share a single coordinate (say s_j = c) satisfy
    -- v₁ + v₂ + v₃ + v₄? Specifically, the 4 vectors (1, -1, -1, c, ±1, ±1) satisfy
    -- v_{++} + v_{--} = v_{+-} + v_{-+}, so the 4th lies in span of the first 3!
    -- Show that the 4 points of T1 have a common index j ∈ Fin 3 where their normalized y_j agrees:
    have hT2_card3 : T2.card = 3 := by omega
    have hT1_coplanar : ∃ (a b c d : Fin 10),
        a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        O' d ∈ Submodule.span F3 ({O' a, O' b, O' c} : Set V6) := by
      -- Since |T2| = 3, the 3 Type II points lie in a single column (if they lay in a row, all 3 s_j would be fixed, giving |T1| ≤ 1)
      have hT2_t2 : ∀ k ∈ T2, ∃ (i j : Fin 3) (ε δ : F3), (ε = 1 ∨ ε = -1) ∧ (δ = 1 ∨ δ = -1) ∧
          O' k = ε • (Pi.single (⟨i.1, by omega⟩ : Fin 6) (1 : F3) +
                      δ • Pi.single (⟨j.1 + 3, by omega⟩ : Fin 6) (1 : F3)) := fun k hk =>
        (hrest_cls k (Finset.mem_filter.mp hk).1).resolve_left (Finset.mem_filter.mp hk).2
      choose r2 c2 e2 d2 he2 hd2 hO2 using fun k : T2 => hT2_t2 k.1 k.2
      -- Pick any k₂ ∈ T2: it has some column j₀ = c2 k₂, and for every k ∈ T1 (with O' k = ε • (1,-1,-1, s₁, s₂, s₃)),
      -- B6 (O' k) (O' k₂) ≠ 0 fixes s_{j₀} = -(v_{r2 k₂} * d2 k₂)!
      have hT2_ne : T2.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨k₂_val, hk₂_mem⟩ := hT2_ne
      let k₂ : T2 := ⟨k₂_val, hk₂_mem⟩
      -- Normalize every k ∈ T1 to w k = (1, -1, -1, s₁, s₂, s₃) (i.e. multiply O' k by O' k 0)
      let w : Fin 10 → V6 := fun k => (O' k 0) • O' k
      have hw_form : ∀ k ∈ T1, w k 0 = 1 ∧ w k 1 = -1 ∧ w k 2 = -1 ∧
          w k 3 ≠ 0 ∧ w k 4 ≠ 0 ∧ w k 5 ≠ 0 := by
        intro k hk
        obtain ⟨ε, s₁, s₂, s₃, hε, hs1, hs2, hs3, hEq⟩ := (Finset.mem_filter.mp hk).2
        have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> decide
        have hw_eq : w k = ![1, -1, -1, s₁, s₂, s₃] := by
          ext r; simp only [w, hEq, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, mul_one]
          fin_cases r <;> simp [← mul_assoc, hε2]
        rw [hw_eq]; exact ⟨rfl, rfl, rfl, hs1, hs2, hs3⟩
      -- Every k ∈ T1 has the SAME value of w k (c2 k₂ + 3) (fixed by B6 (w k) (O' k₂) ≠ 0)!
      have hw_fix : ∀ k₁ ∈ T1, ∀ k₂' ∈ T1,
          w k₁ ⟨(c2 k₂).1 + 3, by omega⟩ = w k₂' ⟨(c2 k₂).1 + 3, by omega⟩ := by
        intro a ha b hb
        have hBa := hO'.2 a k₂.1 (fun h => (Finset.mem_filter.mp k₂.2).2 (h ▸ (Finset.mem_filter.mp ha).2))
        have hBb := hO'.2 b k₂.1 (fun h => (Finset.mem_filter.mp k₂.2).2 (h ▸ (Finset.mem_filter.mp hb).2))
        have ha0 : O' a 0 ≠ 0 := by
          obtain ⟨ε, _, _, _, hε, _, _, _, hEq⟩ := (Finset.mem_filter.mp ha).2
          rw [hEq]; rcases hε with rfl | rfl <;> simp
        have hb0 : O' b 0 ≠ 0 := by
          obtain ⟨ε, _, _, _, hε, _, _, _, hEq⟩ := (Finset.mem_filter.mp hb).2
          rw [hEq]; rcases hε with rfl | rfl <;> simp
        have hBa' : B6 (w a) (Pi.single (⟨(r2 k₂).1, by omega⟩ : Fin 6) (1 : F3) +
            d2 k₂ • Pi.single (⟨(c2 k₂).1 + 3, by omega⟩ : Fin 6) (1 : F3)) ≠ 0 := by
          rw [hO2 k₂, B6_smul_right] at hBa
          have := right_ne_zero_of_mul hBa
          simpa [w, B6_smul_left, ha0] using mul_ne_zero ha0 this
        have hBb' : B6 (w b) (Pi.single (⟨(r2 k₂).1, by omega⟩ : Fin 6) (1 : F3) +
            d2 k₂ • Pi.single (⟨(c2 k₂).1 + 3, by omega⟩ : Fin 6) (1 : F3)) ≠ 0 := by
          rw [hO2 k₂, B6_smul_right] at hBb
          have := right_ne_zero_of_mul hBb
          simpa [w, B6_smul_left, hb0] using mul_ne_zero hb0 this
        obtain ⟨ha_0, ha_1, ha_2, ha_3, ha_4, ha_5⟩ := hw_form a ha
        obtain ⟨hb_0, hb_1, hb_2, hb_3, hb_4, hb_5⟩ := hw_form b hb
        have hBv : ∀ (u : V6) (r' c' : Fin 3) (d' : F3),
            B6 u (Pi.single (⟨r'.1, by omega⟩ : Fin 6) (1 : F3) +
                  d' • Pi.single (⟨c'.1 + 3, by omega⟩ : Fin 6) (1 : F3)) =
            2 * (u ⟨r'.1, by omega⟩ - d' * u ⟨c'.1 + 3, by omega⟩) := by
          intro u r' c' d'
          fin_cases r' <;> fin_cases c' <;>
            (simp [B6, Pi.single_apply]; first | exact Or.inl trivial | (left; ring))
        rw [hBv] at hBa' hBb'
        have hwa_r : w a ⟨(r2 k₂).1, by omega⟩ = w b ⟨(r2 k₂).1, by omega⟩ := by
          rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) (r2 k₂) with hr | hr | hr
          · simp only [hr, Fin.val_zero]; exact ha_0.trans hb_0.symm
          · simp only [hr, Fin.val_one]; exact ha_1.trans hb_1.symm
          · simp only [hr, Fin.val_two]; exact ha_2.trans hb_2.symm
        have hwa_r_nz : w a ⟨(r2 k₂).1, by omega⟩ ≠ 0 := by
          rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) (r2 k₂) with hr | hr | hr
          · simp only [hr, Fin.val_zero]; change w a 0 ≠ 0; rw [ha_0]; decide
          · simp only [hr, Fin.val_one]; change w a 1 ≠ 0; rw [ha_1]; decide
          · simp only [hr, Fin.val_two]; change w a 2 ≠ 0; rw [ha_2]; decide
        have hwa_c_nz : w a ⟨(c2 k₂).1 + 3, by omega⟩ ≠ 0 := by
          rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) (c2 k₂) with hc | hc | hc
          · simp only [hc, Fin.val_zero, zero_add]; exact ha_3
          · simp only [hc, Fin.val_one]; exact ha_4
          · simp only [hc, Fin.val_two]; exact ha_5
        have hwb_c_nz : w b ⟨(c2 k₂).1 + 3, by omega⟩ ≠ 0 := by
          rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) (c2 k₂) with hc | hc | hc
          · simp only [hc, Fin.val_zero, zero_add]; exact hb_3
          · simp only [hc, Fin.val_one]; exact hb_4
          · simp only [hc, Fin.val_two]; exact hb_5
        have hfix_val : ∀ x y d : F3, x ≠ 0 → y ≠ 0 → (d = 1 ∨ d = -1) →
            2 * (x - d * y) ≠ 0 → y = -d * x := by decide
        have heq_a := hfix_val _ _ (d2 k₂) hwa_r_nz hwa_c_nz (hd2 k₂) hBa'
        have heq_b := hfix_val _ _ (d2 k₂) (hwa_r ▸ hwa_r_nz) hwb_c_nz (hd2 k₂) hBb'
        rw [heq_a, heq_b, hwa_r]
      -- Extract the 4 elements of T1: their w-vectors have 4 fixed coords (0, 1, 2, c2 k₂ + 3) and 2 free ±1 coords!
      -- Hence the 4 vectors {w a, w b, w c, w d} are all 4 combinations of (±1, ±1) on the 2 free coords,
      -- so their sum is (4, -4, -4, 4*σ, 0, 0) = (1, -1, -1, σ, 0, 0)? Better: w a + w b + w c + w d?
      -- No: in F3, the 4 points (1,-1,-1, σ, s, t) with (s, t) ∈ {(1,1), (1,-1), (-1,1), (-1,-1)} satisfy
      -- v_{++} + v_{--} = v_{+-} + v_{-+} (i.e. some pair sums to the other pair)!
      have hT1_4 : ∃ a b c d : Fin 10, a ∈ T1 ∧ b ∈ T1 ∧ c ∈ T1 ∧ d ∈ T1 ∧
          a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
        obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < T1.card)
        have hc1 : (T1.erase a).card = 3 := by rw [Finset.card_erase_of_mem ha, hT1_card4]
        obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (T1.erase a).card)
        have hc2 : ((T1.erase a).erase b).card = 2 := by rw [Finset.card_erase_of_mem hb, hc1]
        obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < ((T1.erase a).erase b).card)
        have hc3 : (((T1.erase a).erase b).erase c).card = 1 := by rw [Finset.card_erase_of_mem hc, hc2]
        obtain ⟨d, hd⟩ := Finset.card_pos.mp (by omega : 0 < (((T1.erase a).erase b).erase c).card)
        have hba : b ≠ a := Finset.ne_of_mem_erase hb
        have hcb : c ≠ b := Finset.ne_of_mem_erase hc
        have hca : c ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc)
        have hdc : d ≠ c := Finset.ne_of_mem_erase hd
        have hdb : d ≠ b := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hd)
        have hda : d ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hd))
        exact ⟨a, b, c, d, ha, Finset.mem_of_mem_erase hb,
          Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc),
          Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hd)),
          hba.symm, hca.symm, hda.symm, hcb.symm, hdb.symm, hdc.symm⟩
      obtain ⟨a, b, c, d, ha, hb, hc, hd, hab, hac, had, hbc, hbd, hcd⟩ := hT1_4
      -- Since w a, w b, w c, w d are 4 distinct vectors with fixed (0, 1, 2, c2 k₂ + 3) and ±1 on the other 2 coords,
      -- the 4 pairs on the other 2 coords are all 4 of {(1,1), (1,-1), (-1,1), (-1,-1)},
      -- so w a + w b + w c + w d = (4, -4, -4, 4*σ, 0, 0) = ... wait: their sum is NOT 0, rather
      -- w d = w a + w b - w c OR w a - w b + w c OR -w a + w b + w c!
      have hcomb : w d = w a + w b - w c ∨ w d = w a - w b + w c ∨ w d = -w a + w b + w c := by
        -- Pairwise distinctness of w on {a, b, c, d}:
        have hw_ne : ∀ x ∈ T1, ∀ y ∈ T1, x ≠ y → w x ≠ w y := by
          intro x hx y hy hxy hweq
          have hx0 : O' x 0 ≠ 0 := by
            obtain ⟨ε, _, _, _, hε, _, _, _, hEq⟩ := (Finset.mem_filter.mp hx).2
            rw [hEq]; rcases hε with rfl | rfl <;> simp
          have hy0 : O' y 0 ≠ 0 := by
            obtain ⟨ε, _, _, _, hε, _, _, _, hEq⟩ := (Finset.mem_filter.mp hy).2
            rw [hEq]; rcases hε with rfl | rfl <;> simp
          have hBne := hO'.2 x y hxy
          have hB0 : B6 (w x) (w y) = 0 := by
            rw [hweq, B6_self, show Q6 (w y) = 0 by simp [w, Q6_smul, (hO'.1 y).2], mul_zero]
          simp only [w, B6_smul_left, B6_smul_right] at hB0
          exact hBne ((mul_eq_zero.mp ((mul_eq_zero.mp hB0).resolve_left hy0)).resolve_left hx0)
        -- All 4 agree on coords 0, 1, 2 and on c2 k₂ + 3, and have ±1 on the remaining 2 coords!
        have hab_w := hw_ne a ha b hb hab
        have hac_w := hw_ne a ha c hc hac
        have had_w := hw_ne a ha d hd had
        have hbc_w := hw_ne b hb c hc hbc
        have hbd_w := hw_ne b hb d hd hbd
        have hcd_w := hw_ne c hc d hd hcd
        have hfa := hw_form a ha; have hfb := hw_form b hb
        have hfc := hw_form c hc; have hfd := hw_form d hd
        have hfix_ab := hw_fix a ha b hb
        have hfix_ac := hw_fix a ha c hc
        have hfix_ad := hw_fix a ha d hd
        -- Check the 3 cases of c2 k₂ ∈ Fin 3; in each case, the 2 remaining coords take all 4 distinct values in {±1}²!
        have h2free : ∀ (p q r s : F3 × F3),
            (p.1 = 1 ∨ p.1 = -1) → (p.2 = 1 ∨ p.2 = -1) →
            (q.1 = 1 ∨ q.1 = -1) → (q.2 = 1 ∨ q.2 = -1) →
            (r.1 = 1 ∨ r.1 = -1) → (r.2 = 1 ∨ r.2 = -1) →
            (s.1 = 1 ∨ s.1 = -1) → (s.2 = 1 ∨ s.2 = -1) →
            p ≠ q → p ≠ r → p ≠ s → q ≠ r → q ≠ s → r ≠ s →
            (s.1 = p.1 + q.1 - r.1 ∧ s.2 = p.2 + q.2 - r.2) ∨
            (s.1 = p.1 - q.1 + r.1 ∧ s.2 = p.2 - q.2 + r.2) ∨
            (s.1 = -p.1 + q.1 + r.1 ∧ s.2 = -p.2 + q.2 + r.2) := by
          intro p q r s hp1 hp2 hq1 hq2 hr1 hr2 hs1 hs2 h1 h2 h3 h4 h5 h6
          let S4 : Finset (F3 × F3) := {(1, 1), (1, -1), (-1, 1), (-1, -1)}
          have hmem : ∀ z : F3 × F3, (z.1 = 1 ∨ z.1 = -1) → (z.2 = 1 ∨ z.2 = -1) → z ∈ S4 := by
            rintro ⟨z1, z2⟩ h1' h2'; rcases h1' with rfl | rfl <;> rcases h2' with rfl | rfl <;> decide
          have heq4 : ({p, q, r, s} : Finset (F3 × F3)) = S4 := by
            apply Finset.eq_of_subset_of_card_le
            · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with hz | hz | hz | hz
              · rw [hz]; exact hmem p hp1 hp2
              · rw [hz]; exact hmem q hq1 hq2
              · rw [hz]; exact hmem r hr1 hr2
              · rw [hz]; exact hmem s hs1 hs2
            · have hcard4 : ({p, q, r, s} : Finset (F3 × F3)).card = 4 := by
                simp [Finset.card_insert_of_notMem, h1, h2, h3, h4, h5, h6]
              rw [hcard4]; decide
          have hsum1 : p.1 + q.1 + r.1 + s.1 = 0 := by
            have hS4_1 : ∑ z ∈ S4, z.1 = 0 := by decide
            rw [← heq4, Finset.sum_insert (by simp [h1, h2, h3]),
              Finset.sum_insert (by simp [h4, h5]), Finset.sum_insert (by simp [h6]),
              Finset.sum_singleton] at hS4_1
            linear_combination hS4_1
          have hsum2 : p.2 + q.2 + r.2 + s.2 = 0 := by
            have hS4_2 : ∑ z ∈ S4, z.2 = 0 := by decide
            rw [← heq4, Finset.sum_insert (by simp [h1, h2, h3]),
              Finset.sum_insert (by simp [h4, h5]), Finset.sum_insert (by simp [h6]),
              Finset.sum_singleton] at hS4_2
            linear_combination hS4_2
          have hns_mem : (-s.1, -s.2) ∈ ({p, q, r, s} : Finset (F3 × F3)) := by
            rw [heq4]; apply hmem
            · rcases hs1 with h | h <;> simp [h]
            · rcases hs2 with h | h <;> simp [h]
          have hns_ne : (-s.1, -s.2) ≠ s := by
            intro heq; have h1' := congr_arg Prod.fst heq
            rcases hs1 with h | h <;> (simp only [h] at h1'; exact absurd h1' (by decide))
          simp only [Finset.mem_insert, Finset.mem_singleton] at hns_mem
          rcases hns_mem with hp | hq | hr | hs'
          · right; right
            have hp1' : p.1 = -s.1 := (congr_arg Prod.fst hp).symm
            have hp2' : p.2 = -s.2 := (congr_arg Prod.snd hp).symm
            exact ⟨by linear_combination -hsum1 + 2 * hp1', by linear_combination -hsum2 + 2 * hp2'⟩
          · right; left
            have hq1' : q.1 = -s.1 := (congr_arg Prod.fst hq).symm
            have hq2' : q.2 = -s.2 := (congr_arg Prod.snd hq).symm
            exact ⟨by linear_combination -hsum1 + 2 * hq1', by linear_combination -hsum2 + 2 * hq2'⟩
          · left
            have hr1' : r.1 = -s.1 := (congr_arg Prod.fst hr).symm
            have hr2' : r.2 = -s.2 := (congr_arg Prod.snd hr).symm
            exact ⟨by linear_combination -hsum1 + 2 * hr1', by linear_combination -hsum2 + 2 * hr2'⟩
          · exact absurd hs' hns_ne
        have hj₀ : c2 k₂ = 0 ∨ c2 k₂ = 1 ∨ c2 k₂ = 2 := by
          have h : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
          exact h (c2 k₂)
        rcases hj₀ with hj₀ | hj₀ | hj₀
        · -- coord 3 is fixed; coords 4, 5 are free
          have hw3 : ∀ x ∈ T1, ∀ y ∈ T1, w x 3 = w y 3 := fun x hx y hy => by
            have := hw_fix x hx y hy; simp only [hj₀, Fin.val_zero, zero_add] at this; exact this
          have hne_pair : ∀ x y : Fin 10, x ∈ T1 → y ∈ T1 → w x ≠ w y →
              (w x 4, w x 5) ≠ (w y 4, w y 5) := fun x y hx hy hne hp => by
            apply hne; ext k
            have hfx := hw_form x hx; have hfy := hw_form y hy
            have h3 := hw3 x hx y hy
            have hp4 : w x 4 = w y 4 := congr_arg Prod.fst hp
            have hp5 : w x 5 = w y 5 := congr_arg Prod.snd hp
            fin_cases k
            · exact hfx.1.trans hfy.1.symm
            · exact hfx.2.1.trans hfy.2.1.symm
            · exact hfx.2.2.1.trans hfy.2.2.1.symm
            · exact h3
            · exact hp4
            · exact hp5
          have h3ab := hw3 a ha b hb; have h3ac := hw3 a ha c hc; have h3ad := hw3 a ha d hd
          have hmk6 : ∀ k : Fin 6, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by decide
          rcases h2free (w a 4, w a 5) (w b 4, w b 5) (w c 4, w c 5) (w d 4, w d 5)
            (f3_eq_one_or_neg_one hfa.2.2.2.2.1) (f3_eq_one_or_neg_one hfa.2.2.2.2.2)
            (f3_eq_one_or_neg_one hfb.2.2.2.2.1) (f3_eq_one_or_neg_one hfb.2.2.2.2.2)
            (f3_eq_one_or_neg_one hfc.2.2.2.2.1) (f3_eq_one_or_neg_one hfc.2.2.2.2.2)
            (f3_eq_one_or_neg_one hfd.2.2.2.2.1) (f3_eq_one_or_neg_one hfd.2.2.2.2.2)
            (hne_pair a b ha hb hab_w) (hne_pair a c ha hc hac_w) (hne_pair a d ha hd had_w)
            (hne_pair b c hb hc hbc_w) (hne_pair b d hb hd hbd_w) (hne_pair c d hc hd hcd_w) with
            ⟨e4, e5⟩ | ⟨e4, e5⟩ | ⟨e4, e5⟩
          · left; dsimp at e4 e5; ext k; rcases hmk6 k with rfl | rfl | rfl | rfl | rfl | rfl <;>
              simp only [Pi.add_apply, Pi.sub_apply, hfa.1, hfa.2.1, hfa.2.2.1, hfb.1, hfb.2.1,
                hfb.2.2.1, hfc.1, hfc.2.1, hfc.2.2.1, hfd.1, hfd.2.1, hfd.2.2.1,
                ← h3ab, ← h3ac, ← h3ad, e4, e5] <;> (try ring)
          · right; left; dsimp at e4 e5; ext k; rcases hmk6 k with rfl | rfl | rfl | rfl | rfl | rfl <;>
              simp only [Pi.add_apply, Pi.sub_apply, hfa.1, hfa.2.1, hfa.2.2.1, hfb.1, hfb.2.1,
                hfb.2.2.1, hfc.1, hfc.2.1, hfc.2.2.1, hfd.1, hfd.2.1, hfd.2.2.1,
                ← h3ab, ← h3ac, ← h3ad, e4, e5] <;> (try ring)
          · right; right; dsimp at e4 e5; ext k; rcases hmk6 k with rfl | rfl | rfl | rfl | rfl | rfl <;>
              simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, hfa.1, hfa.2.1, hfa.2.2.1, hfb.1, hfb.2.1,
                hfb.2.2.1, hfc.1, hfc.2.1, hfc.2.2.1, hfd.1, hfd.2.1, hfd.2.2.1,
                ← h3ab, ← h3ac, ← h3ad, e4, e5] <;> (try ring)
        · -- coord 4 is fixed; coords 3, 5 are free
          have hw4 : ∀ x ∈ T1, ∀ y ∈ T1, w x 4 = w y 4 := fun x hx y hy => by
            have := hw_fix x hx y hy; simp only [hj₀, Fin.val_one] at this; exact this
          have hne_pair : ∀ x y : Fin 10, x ∈ T1 → y ∈ T1 → w x ≠ w y →
              (w x 3, w x 5) ≠ (w y 3, w y 5) := fun x y hx hy hne hp => by
            apply hne; ext k
            have hfx := hw_form x hx; have hfy := hw_form y hy
            have h4 := hw4 x hx y hy
            have hp3 : w x 3 = w y 3 := congr_arg Prod.fst hp
            have hp5 : w x 5 = w y 5 := congr_arg Prod.snd hp
            fin_cases k
            · exact hfx.1.trans hfy.1.symm
            · exact hfx.2.1.trans hfy.2.1.symm
            · exact hfx.2.2.1.trans hfy.2.2.1.symm
            · exact hp3
            · exact h4
            · exact hp5
          have h4ab := hw4 a ha b hb; have h4ac := hw4 a ha c hc; have h4ad := hw4 a ha d hd
          have hmk6 : ∀ k : Fin 6, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by decide
          rcases h2free (w a 3, w a 5) (w b 3, w b 5) (w c 3, w c 5) (w d 3, w d 5)
            (f3_eq_one_or_neg_one hfa.2.2.2.1) (f3_eq_one_or_neg_one hfa.2.2.2.2.2)
            (f3_eq_one_or_neg_one hfb.2.2.2.1) (f3_eq_one_or_neg_one hfb.2.2.2.2.2)
            (f3_eq_one_or_neg_one hfc.2.2.2.1) (f3_eq_one_or_neg_one hfc.2.2.2.2.2)
            (f3_eq_one_or_neg_one hfd.2.2.2.1) (f3_eq_one_or_neg_one hfd.2.2.2.2.2)
            (hne_pair a b ha hb hab_w) (hne_pair a c ha hc hac_w) (hne_pair a d ha hd had_w)
            (hne_pair b c hb hc hbc_w) (hne_pair b d hb hd hbd_w) (hne_pair c d hc hd hcd_w) with
            ⟨e3, e5⟩ | ⟨e3, e5⟩ | ⟨e3, e5⟩
          · left; dsimp at e3 e5; ext k; rcases hmk6 k with rfl | rfl | rfl | rfl | rfl | rfl <;>
              simp only [Pi.add_apply, Pi.sub_apply, hfa.1, hfa.2.1, hfa.2.2.1, hfb.1, hfb.2.1,
                hfb.2.2.1, hfc.1, hfc.2.1, hfc.2.2.1, hfd.1, hfd.2.1, hfd.2.2.1,
                ← h4ab, ← h4ac, ← h4ad, e3, e5] <;> (try ring)
          · right; left; dsimp at e3 e5; ext k; rcases hmk6 k with rfl | rfl | rfl | rfl | rfl | rfl <;>
              simp only [Pi.add_apply, Pi.sub_apply, hfa.1, hfa.2.1, hfa.2.2.1, hfb.1, hfb.2.1,
                hfb.2.2.1, hfc.1, hfc.2.1, hfc.2.2.1, hfd.1, hfd.2.1, hfd.2.2.1,
                ← h4ab, ← h4ac, ← h4ad, e3, e5] <;> (try ring)
          · right; right; dsimp at e3 e5; ext k; rcases hmk6 k with rfl | rfl | rfl | rfl | rfl | rfl <;>
              simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, hfa.1, hfa.2.1, hfa.2.2.1, hfb.1, hfb.2.1,
                hfb.2.2.1, hfc.1, hfc.2.1, hfc.2.2.1, hfd.1, hfd.2.1, hfd.2.2.1,
                ← h4ab, ← h4ac, ← h4ad, e3, e5] <;> (try ring)
        · -- coord 5 is fixed; coords 3, 4 are free
          have hw5 : ∀ x ∈ T1, ∀ y ∈ T1, w x 5 = w y 5 := fun x hx y hy => by
            have := hw_fix x hx y hy; simp only [hj₀, Fin.val_two] at this; exact this
          have hne_pair : ∀ x y : Fin 10, x ∈ T1 → y ∈ T1 → w x ≠ w y →
              (w x 3, w x 4) ≠ (w y 3, w y 4) := fun x y hx hy hne hp => by
            apply hne; ext k
            have hfx := hw_form x hx; have hfy := hw_form y hy
            have h5 := hw5 x hx y hy
            have hp3 : w x 3 = w y 3 := congr_arg Prod.fst hp
            have hp4 : w x 4 = w y 4 := congr_arg Prod.snd hp
            fin_cases k
            · exact hfx.1.trans hfy.1.symm
            · exact hfx.2.1.trans hfy.2.1.symm
            · exact hfx.2.2.1.trans hfy.2.2.1.symm
            · exact hp3
            · exact hp4
            · exact h5
          have h5ab := hw5 a ha b hb; have h5ac := hw5 a ha c hc; have h5ad := hw5 a ha d hd
          have hmk6 : ∀ k : Fin 6, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by decide
          rcases h2free (w a 3, w a 4) (w b 3, w b 4) (w c 3, w c 4) (w d 3, w d 4)
            (f3_eq_one_or_neg_one hfa.2.2.2.1) (f3_eq_one_or_neg_one hfa.2.2.2.2.1)
            (f3_eq_one_or_neg_one hfb.2.2.2.1) (f3_eq_one_or_neg_one hfb.2.2.2.2.1)
            (f3_eq_one_or_neg_one hfc.2.2.2.1) (f3_eq_one_or_neg_one hfc.2.2.2.2.1)
            (f3_eq_one_or_neg_one hfd.2.2.2.1) (f3_eq_one_or_neg_one hfd.2.2.2.2.1)
            (hne_pair a b ha hb hab_w) (hne_pair a c ha hc hac_w) (hne_pair a d ha hd had_w)
            (hne_pair b c hb hc hbc_w) (hne_pair b d hb hd hbd_w) (hne_pair c d hc hd hcd_w) with
            ⟨e3, e4⟩ | ⟨e3, e4⟩ | ⟨e3, e4⟩
          · left; dsimp at e3 e4; ext k; rcases hmk6 k with rfl | rfl | rfl | rfl | rfl | rfl <;>
              simp only [Pi.add_apply, Pi.sub_apply, hfa.1, hfa.2.1, hfa.2.2.1, hfb.1, hfb.2.1,
                hfb.2.2.1, hfc.1, hfc.2.1, hfc.2.2.1, hfd.1, hfd.2.1, hfd.2.2.1,
                ← h5ab, ← h5ac, ← h5ad, e3, e4] <;> (try ring)
          · right; left; dsimp at e3 e4; ext k; rcases hmk6 k with rfl | rfl | rfl | rfl | rfl | rfl <;>
              simp only [Pi.add_apply, Pi.sub_apply, hfa.1, hfa.2.1, hfa.2.2.1, hfb.1, hfb.2.1,
                hfb.2.2.1, hfc.1, hfc.2.1, hfc.2.2.1, hfd.1, hfd.2.1, hfd.2.2.1,
                ← h5ab, ← h5ac, ← h5ad, e3, e4] <;> (try ring)
          · right; right; dsimp at e3 e4; ext k; rcases hmk6 k with rfl | rfl | rfl | rfl | rfl | rfl <;>
              simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, hfa.1, hfa.2.1, hfa.2.2.1, hfb.1, hfb.2.1,
                hfb.2.2.1, hfc.1, hfc.2.1, hfc.2.2.1, hfd.1, hfd.2.1, hfd.2.2.1,
                ← h5ab, ← h5ac, ← h5ad, e3, e4] <;> (try ring)
      -- Since O' d = (O' d 0) • w d and w a, w b, w c ∈ span{O' a, O' b, O' c}, we get O' d ∈ span{O' a, O' b, O' c}!
      refine ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, ?_⟩
      have hd0 : O' d 0 ≠ 0 := by
        obtain ⟨ε, _, _, _, hε, _, _, _, hEq⟩ := (Finset.mem_filter.mp hd).2
        rw [hEq]; rcases hε with rfl | rfl <;> simp
      have hOd_eq : O' d = (O' d 0) • w d := by
        simp only [w, smul_smul, f3_sq_eq_one hd0, one_smul]
      rw [hOd_eq]
      apply Submodule.smul_mem
      have hwa : w a ∈ Submodule.span F3 ({O' a, O' b, O' c} : Set V6) :=
        Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      have hwb : w b ∈ Submodule.span F3 ({O' a, O' b, O' c} : Set V6) :=
        Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      have hwc : w c ∈ Submodule.span F3 ({O' a, O' b, O' c} : Set V6) :=
        Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      rcases hcomb with h | h | h <;> rw [h]
      · exact Submodule.sub_mem _ (Submodule.add_mem _ hwa hwb) hwc
      · exact Submodule.add_mem _ (Submodule.sub_mem _ hwa hwb) hwc
      · exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.neg_mem _ hwa) hwb) hwc
    -- Now apply exists_pmIsometry_std_triple to O' a, O' b, O' c: then O' d automatically becomes ±p₄!
    obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hd_span⟩ := hT1_coplanar
    obtain ⟨T₁, δa, δb, δc, hT₁, hδa, hδb, hδc, hTa, hTb, hTc⟩ :=
      exists_pmIsometry_std_triple (hO'.1 a).2 (hO'.1 b).2 (hO'.1 c).2
        (hO'.2 a b hab) (hO'.2 a c hac) (hO'.2 b c hbc)
    let O'' : Fin 10 → V6 := fun i => T₁ (O' i)
    have hO'' : IsOvoid O'' := by
      obtain ⟨sB, hsB, hB₁⟩ := hT₁.B6_eq
      obtain ⟨s₁, _, hQ₁⟩ := hT₁
      have hsB0 : sB ≠ 0 := by rcases hsB with rfl | rfl <;> decide
      refine ⟨fun i => ⟨fun h => (hO'.1 i).1 (T₁.injective (by simpa [O''] using h)),
        by simp [O'', hQ₁, (hO'.1 i).2]⟩,
        fun i j hij => by simp [O'', hB₁]; exact ⟨hsB0, hO'.2 i j hij⟩⟩
    have hTd_zero : O'' d 3 = 0 ∧ O'' d 4 = 0 ∧ O'' d 5 = 0 := by
      have hTd_in : O'' d ∈ Submodule.span F3 ({O'' a, O'' b, O'' c} : Set V6) := by
        have := Submodule.mem_map_of_mem (f := T₁.toLinearMap) hd_span
        simpa [Submodule.map_span, Set.image_insert_eq, O''] using this
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hTd_in
      · rintro y (hy | hy | hy)
        · rw [hy]; simp [O'', hTa]
        · rw [hy]; simp [O'', hTb]
        · rw [hy]; simp [O'', hTc]
      · simp
      · intro u v _ _ hu hv; simp [hu.1, hu.2.1, hu.2.2, hv.1, hv.2.1, hv.2.2]
      · intro sc u _ hu; simp [hu.1, hu.2.1, hu.2.2]
    have hTd_p4 : ∃ ε : F3, (ε = 1 ∨ ε = -1) ∧ O'' d = ε • ![1, -1, -1, 0, 0, 0] := by
      have hB0 : B6 (O'' d) ![1, 1, 1, 0, 0, 0] ≠ 0 := by
        have hne := hO''.2 d a had.symm
        rw [show O'' a = δa • ![1, 1, 1, 0, 0, 0] from hTa, B6_smul_right] at hne
        exact right_ne_zero_of_mul hne
      have hB1 : B6 (O'' d) ![1, 1, -1, 0, 0, 0] ≠ 0 := by
        have hne := hO''.2 d b hbd.symm
        rw [show O'' b = δb • ![1, 1, -1, 0, 0, 0] from hTb, B6_smul_right] at hne
        exact right_ne_zero_of_mul hne
      have hB2 : B6 (O'' d) ![1, -1, 1, 0, 0, 0] ≠ 0 := by
        have hne := hO''.2 d c hcd.symm
        rw [show O'' c = δc • ![1, -1, 1, 0, 0, 0] from hTc, B6_smul_right] at hne
        exact right_ne_zero_of_mul hne
      rcases classify_std_nonorth (O'' d) (hO''.1 d).2 hB0 hB1 hB2 with h | ⟨ε, s₁, s₂, s₃, hε, hs1, _, _, hEq⟩ | ⟨i, j, ε, δ, hε, hδ, hEq⟩
      · exact h
      · exfalso; have := hTd_zero.1; rw [hEq] at this
        simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val] at this
        exact mul_ne_zero (by rcases hε with rfl | rfl <;> decide) hs1 this
      · exfalso
        have hval := congr_fun hEq ⟨j.1 + 3, by omega⟩
        have h0 : O'' d ⟨j.1 + 3, by omega⟩ = 0 := by
          fin_cases j
          · exact hTd_zero.1
          · exact hTd_zero.2.1
          · exact hTd_zero.2.2
        rw [h0] at hval
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Pi.single_apply,
          show (⟨j.1 + 3, by omega⟩ : Fin 6) ≠ ⟨i.1, by omega⟩ by
            intro h; have := congr_arg Fin.val h; simp at this; omega,
          ↓reduceIte, zero_add, mul_one] at hval
        have hne : ε * δ ≠ 0 := mul_ne_zero (by rcases hε with rfl | rfl <;> decide)
          (by rcases hδ with rfl | rfl <;> decide)
        exact hne hval.symm
    exact hdone_of_4 O'' hO'' ⟨T₀.trans T₁, hT₀.comp hT₁, fun _ => rfl⟩
      ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, ⟨δa, hδa, hTa⟩, ⟨δb, hδb, hTb⟩, ⟨δc, hδc, hTc⟩, hTd_p4⟩

end InfoTheory.PaperProofs.QuantumMdsLengthGeometryBounds
