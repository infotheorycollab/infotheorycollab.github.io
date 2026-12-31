import InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacitySupport.CycleFloor
import InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacitySupport.LinearScheme

/-!
# Theorem 7: Exact 2D Communication Region, `R_1 = 1` 3D Face, and Minimum Key Rate of `C_4`

This module formalizes Theorem 7 (`thm:c4-exact`) of `main.tex` on `C_4 = Hypergraph.cycleGraph 4`
at `(K, U, T) = (4, 3, 0)`:
1. Exact non-rectangular 2D communication capacity region:
   `CommCapacityRegion C_4 3 0 = {(R1, R2) | R1 ≥ 1 ∧ R2 ≥ 1/3 ∧ R1 + 3 R2 ≥ 3}`.
2. Exact `R_1 = 1` 3D cross-section of `JointCommonCapacityRegion C_4 3 0`:
   `{(R2, RZ) | R2 ≥ 2/3 ∧ RZ ≥ 5/4 ∧ RZ + R2 ≥ 2}`, and global minimum `RZ ≥ 5/4`
   (attained at `(1, 3/4, 5/4)`), plus `4 RZ + 11 R2 ≥ 11` throughout `JointCommonCapacityRegion`.
3. Explicit deterministic all-field linear schemes (`LinearSecAgg F C_4 3 0`) for all three
   extreme points `(1, 2/3, 4/3)` (`L = 3`), `(1, 3/4, 5/4)` (`L = 4`), and `(2, 1/3, 2)` (`L = 3`),
   valid over every finite field `F` (including `F_2`).
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacity

section C4Helpers

/-- The 4-cycle `C_4`. -/
abbrev C4 : Hypergraph 4 := Hypergraph.cycleGraph 4 (by omega)

/-- The `k`-th edge `{k, k + 1 mod 4}` of `C_4`. -/
def c4Edge (k : Fin 4) : ↥C4.edges := cycleEdgeSub 4 (by omega) k

lemma mem_c4Edge_left (k : Fin 4) : k ∈ (c4Edge k).1 := by
  dsimp only [c4Edge, cycleEdgeSub, cycleEdge]
  exact Finset.mem_insert_self k _

lemma mem_c4Edge_right (k : Fin 4) : finAdd k 1 ∈ (c4Edge k).1 := by
  dsimp only [c4Edge, cycleEdgeSub, cycleEdge]
  exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

lemma mem_c4Edge_prev (k : Fin 4) : k ∈ (c4Edge (finSub k 1)).1 := by
  fin_cases k <;> decide

lemma c4Edge_bij : Function.Bijective c4Edge := by
  refine ⟨fun a b h => ?_, fun e => ?_⟩
  · have h1 := congrArg Subtype.val h
    fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; revert h1; decide)
  · rcases Finset.mem_image.mp e.2 with ⟨k, _, hk⟩
    exact ⟨k, Subtype.ext hk⟩

lemma c4_edges_card : Fintype.card ↥C4.edges = 4 := by
  calc Fintype.card ↥C4.edges = Fintype.card (Fin 4) := (Fintype.card_of_bijective c4Edge_bij).symm
    _ = 4 := Fintype.card_fin 4

/-- Fast 5-way classifier for `C_4` survivor sets of size `≥ 3`. -/
def c4Case (A : Finset (Fin 4)) : Fin 5 :=
  if A = Finset.univ then 0
  else if A = ({0, 1, 2} : Finset (Fin 4)) then 1
  else if A = ({1, 2, 3} : Finset (Fin 4)) then 2
  else if A = ({0, 2, 3} : Finset (Fin 4)) then 3
  else 4

@[simp] lemma c4Case_univ : c4Case Finset.univ = 0 := by decide
@[simp] lemma c4Case_012 : c4Case ({0, 1, 2} : Finset (Fin 4)) = 1 := by decide
@[simp] lemma c4Case_123 : c4Case ({1, 2, 3} : Finset (Fin 4)) = 2 := by decide
@[simp] lemma c4Case_023 : c4Case ({0, 2, 3} : Finset (Fin 4)) = 3 := by decide
@[simp] lemma c4Case_013 : c4Case ({0, 1, 3} : Finset (Fin 4)) = 4 := by decide

lemma c4_sum_012 {M : Type*} [AddCommMonoid M] (f : Fin 4 → M) :
    ∑ k ∈ ({0, 1, 2} : Finset (Fin 4)), f k = f 0 + f 1 + f 2 := by
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, add_assoc]

lemma c4_sum_123 {M : Type*} [AddCommMonoid M] (f : Fin 4 → M) :
    ∑ k ∈ ({1, 2, 3} : Finset (Fin 4)), f k = f 1 + f 2 + f 3 := by
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, add_assoc]

lemma c4_sum_023 {M : Type*} [AddCommMonoid M] (f : Fin 4 → M) :
    ∑ k ∈ ({0, 2, 3} : Finset (Fin 4)), f k = f 0 + f 2 + f 3 := by
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, add_assoc]

lemma fin3_eq_012 (l : Fin 3) : l = 0 ∨ l = 1 ∨ l = 2 := by fin_cases l <;> simp
lemma fin4_eq_0123 (l : Fin 4) : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by fin_cases l <;> simp

lemma c4_sum_013 {M : Type*} [AddCommMonoid M] (f : Fin 4 → M) :
    ∑ k ∈ ({0, 1, 3} : Finset (Fin 4)), f k = f 0 + f 1 + f 3 := by
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, add_assoc]

/-- Case split on survivor sets `A ⊆ Fin 4` of size `≥ 3`. -/
lemma c4_survivor_cases (A : Finset (Fin 4)) (hA : 3 ≤ A.card) :
    A = Finset.univ ∨
    A = ({0, 1, 2} : Finset (Fin 4)) ∨
    A = ({1, 2, 3} : Finset (Fin 4)) ∨
    A = ({0, 2, 3} : Finset (Fin 4)) ∨
    A = ({0, 1, 3} : Finset (Fin 4)) := by
  have hle : A.card ≤ 4 := le_trans (Finset.card_le_univ A) (by simp)
  by_cases h4 : A.card = 4
  · left; exact Finset.eq_univ_of_card A (by simpa using h4)
  · have h3 : A.card = 3 := by omega
    have hcomp : (Finset.univ \ A).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, h3]
    obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hcomp
    have hAeq : A = Finset.univ.erase d := by
      ext x; constructor
      · intro hx; exact Finset.mem_erase.mpr ⟨fun hxd => by
          have : d ∈ Finset.univ \ A := by rw [hd]; exact Finset.mem_singleton_self d
          exact (Finset.mem_sdiff.mp this).2 (hxd ▸ hx), Finset.mem_univ _⟩
      · intro hx; by_contra hna
        have : x ∈ Finset.univ \ A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hna⟩
        rw [hd] at this; exact (Finset.mem_erase.mp hx).1 (Finset.mem_singleton.mp this)
    subst hAeq
    fin_cases d
    · right; right; left; decide
    · right; right; right; left; decide
    · right; right; right; right; decide
    · right; left; decide

/-- Read key vector of edge `c4Edge j` when `k ∈ (c4Edge j).1`. -/
def getK {F : Type} {d : ℕ} {k : Fin 4}
    (z : ∀ e : {e : ↥C4.edges // k ∈ e.1}, Fin d → F) (j : Fin 4) (hj : k ∈ (c4Edge j).1) :
    Fin d → F := z ⟨c4Edge j, hj⟩

lemma mem0_e0 : (0 : Fin 4) ∈ (c4Edge 0).1 := by decide
lemma mem0_e3 : (0 : Fin 4) ∈ (c4Edge 3).1 := by decide
lemma mem1_e0 : (1 : Fin 4) ∈ (c4Edge 0).1 := by decide
lemma mem1_e1 : (1 : Fin 4) ∈ (c4Edge 1).1 := by decide
lemma mem2_e1 : (2 : Fin 4) ∈ (c4Edge 1).1 := by decide
lemma mem2_e2 : (2 : Fin 4) ∈ (c4Edge 2).1 := by decide
lemma mem3_e2 : (3 : Fin 4) ∈ (c4Edge 2).1 := by decide
lemma mem3_e3 : (3 : Fin 4) ∈ (c4Edge 3).1 := by decide

/-- Helper to build a global key assignment `Δz : ∀ e : ↥C4.edges, Fin d → F` from 4 edge vectors. -/
def mkC4Z {F : Type} {d : ℕ} (v0 v1 v2 v3 : Fin d → F) : ∀ _e : ↥C4.edges, Fin d → F := fun e =>
  if e = c4Edge 0 then v0
  else if e = c4Edge 1 then v1
  else if e = c4Edge 2 then v2
  else v3

lemma mkC4Z_0 {F : Type} {d : ℕ} (v0 v1 v2 v3 : Fin d → F) : mkC4Z v0 v1 v2 v3 (c4Edge 0) = v0 := by
  simp [mkC4Z]
lemma mkC4Z_1 {F : Type} {d : ℕ} (v0 v1 v2 v3 : Fin d → F) : mkC4Z v0 v1 v2 v3 (c4Edge 1) = v1 := by
  have h10 : c4Edge 1 ≠ c4Edge 0 := fun h => by have := c4Edge_bij.1 h; exact absurd this (by decide)
  simp [mkC4Z, h10]
lemma mkC4Z_2 {F : Type} {d : ℕ} (v0 v1 v2 v3 : Fin d → F) : mkC4Z v0 v1 v2 v3 (c4Edge 2) = v2 := by
  have h20 : c4Edge 2 ≠ c4Edge 0 := fun h => by have := c4Edge_bij.1 h; exact absurd this (by decide)
  have h21 : c4Edge 2 ≠ c4Edge 1 := fun h => by have := c4Edge_bij.1 h; exact absurd this (by decide)
  simp [mkC4Z, h20, h21]
lemma mkC4Z_3 {F : Type} {d : ℕ} (v0 v1 v2 v3 : Fin d → F) : mkC4Z v0 v1 v2 v3 (c4Edge 3) = v3 := by
  have h30 : c4Edge 3 ≠ c4Edge 0 := fun h => by have := c4Edge_bij.1 h; exact absurd this (by decide)
  have h31 : c4Edge 3 ≠ c4Edge 1 := fun h => by have := c4Edge_bij.1 h; exact absurd this (by decide)
  have h32 : c4Edge 3 ≠ c4Edge 2 := fun h => by have := c4Edge_bij.1 h; exact absurd this (by decide)
  simp [mkC4Z, h30, h31, h32]

end C4Helpers

/-! ### 1. Corner 1: `(1, 2/3, 4/3)` at `L = 3` over EVERY finite field `F` -/

section C4Corner1

variable (F : Type) [Field F] [Fintype F] [DecidableEq F]

/-- Round-1 encoder of `C_4` Corner 1 (`L = 3`, `xDim = 3`, `keyDim = 4`). -/
def c4C1_enc1 (k : Fin 4) (w : Fin 3 → F)
    (z : ∀ e : {e : ↥C4.edges // k ∈ e.1}, Fin 4 → F) : Fin 3 → F :=
  match k with
  | ⟨0, _⟩ =>
    let e0 := getK z 0 mem0_e0; let e3 := getK z 3 mem0_e3
    ![w 0 + (-e3 0 - e3 2) + e0 2, w 1 + e0 3, w 2 + (-e3 1 - e3 3)]
  | ⟨1, _⟩ =>
    let e0 := getK z 0 mem1_e0; let e1 := getK z 1 mem1_e1
    ![w 0 + (e0 0 - e0 2) + e1 2, w 1 + (e0 0 - e0 3), w 2 + e1 3]
  | ⟨2, _⟩ =>
    let e1 := getK z 1 mem2_e1; let e2 := getK z 2 mem2_e2
    ![w 0 + (-e1 0 - e1 2) + e2 2, w 1 + e2 3, w 2 + (e1 1 - e1 3)]
  | ⟨3, _⟩ =>
    let e2 := getK z 2 mem3_e2; let e3 := getK z 3 mem3_e3
    ![w 0 + (e2 0 - e2 2) + e3 2, w 1 + (-e2 0 - e2 3), w 2 + e3 3]

/-- Round-2 encoder of `C_4` Corner 1 (`yDim = 2`). -/
def c4C1_enc2 (A : Finset (Fin 4)) (_hA : 3 ≤ A.card) (k : Fin 4) (_hk : k ∈ A)
    (_w : Fin 3 → F) (z : ∀ e : {e : ↥C4.edges // k ∈ e.1}, Fin 4 → F) : Fin 2 → F :=
  match c4Case A with
  | 0 =>
    match k with
    | ⟨0, _⟩ => let e0 := getK z 0 mem0_e0; let e3 := getK z 3 mem0_e3; ![e3 0 - e0 0, e3 1 - e0 1]
    | ⟨1, _⟩ => let e0 := getK z 0 mem1_e0; let e1 := getK z 1 mem1_e1; ![e0 0 - e1 0, e0 1 - e1 1]
    | ⟨2, _⟩ => let e1 := getK z 1 mem2_e1; let e2 := getK z 2 mem2_e2; ![e1 0 - e2 0, e1 1 - e2 1]
    | ⟨3, _⟩ => let e2 := getK z 2 mem3_e2; let e3 := getK z 3 mem3_e3; ![e2 0 - e3 0, e2 1 - e3 1]
  | 1 =>
    match k with
    | ⟨0, _⟩ => let e0 := getK z 0 mem0_e0; let e3 := getK z 3 mem0_e3; ![(-e3 0 - e3 2) + e0 0, (-e3 1 - e3 3) + e0 1]
    | ⟨1, _⟩ => let e0 := getK z 0 mem1_e0; let e1 := getK z 1 mem1_e1; ![e0 0 + e1 0, e1 1 - e0 1]
    | ⟨2, _⟩ => let e1 := getK z 1 mem2_e1; let e2 := getK z 2 mem2_e2; ![e2 2 - e1 0, e2 3 - e1 0]
    | ⟨3, _⟩ => ![0, 0]
  | 2 =>
    match k with
    | ⟨1, _⟩ => let e0 := getK z 0 mem1_e0; let e1 := getK z 1 mem1_e1; ![(e0 0 - e0 2) - e1 0, (e0 0 - e0 3) + e1 0]
    | ⟨2, _⟩ => let e1 := getK z 1 mem2_e1; let e2 := getK z 2 mem2_e2; ![-e2 0 - e1 0, e1 1 + e2 1]
    | ⟨3, _⟩ => let e2 := getK z 2 mem3_e2; let e3 := getK z 3 mem3_e3; ![e2 0 + e3 2, e3 3 - e2 1]
    | ⟨0, _⟩ => ![0, 0]
  | 3 =>
    match k with
    | ⟨2, _⟩ => let e1 := getK z 1 mem2_e1; let e2 := getK z 2 mem2_e2; ![(-e1 0 - e1 2) + e2 0, (e1 1 - e1 3) + e2 1]
    | ⟨3, _⟩ => let e2 := getK z 2 mem3_e2; let e3 := getK z 3 mem3_e3; ![-e2 0 + e3 0, -e3 1 - e2 1]
    | ⟨0, _⟩ => let e0 := getK z 0 mem0_e0; let e3 := getK z 3 mem0_e3; ![-e3 0 + e0 2, e0 3 - e3 0]
    | ⟨1, _⟩ => ![0, 0]
  | 4 =>
    match k with
    | ⟨3, _⟩ => let e2 := getK z 2 mem3_e2; let e3 := getK z 3 mem3_e3; ![(e2 0 - e2 2) - e3 0, (-e2 0 - e2 3) + e3 0]
    | ⟨0, _⟩ => let e0 := getK z 0 mem0_e0; let e3 := getK z 3 mem0_e3; ![e0 0 - e3 0, -e3 1 + e0 1]
    | ⟨1, _⟩ => let e0 := getK z 0 mem1_e0; let e1 := getK z 1 mem1_e1; ![e0 0 + e1 2, e1 3 - e0 1]
    | ⟨2, _⟩ => ![0, 0]

/-- `C_4` Corner 1 `LinearSecAgg` achieving `(1, 2/3, 4/3)` at `L = 3` over any field `F`. -/
abbrev c4Corner1 : LinearSecAgg F C4 3 0 where
  L := 3
  hL := by omega
  keyDim := fun _ => 4
  xDim := fun _ => 3
  yDim := fun _ _ _ => 2
  enc1 := c4C1_enc1 F
  enc2 := c4C1_enc2 F
  enc1_add := by
    intro k w₁ w₂ z₁ z₂; funext l
    fin_cases k <;> fin_cases l <;>
      simp [c4C1_enc1, getK, Pi.add_apply] <;> abel
  enc2_add := by
    intro A hA k hk w₁ w₂ z₁ z₂; funext l
    simp only [c4C1_enc2]
    generalize c4Case A = c
    fin_cases c <;> fin_cases k <;> fin_cases l <;>
      simp [getK, Pi.add_apply] <;> abel

lemma c4Corner1_dec :
    ∀ (U1 U2 : Finset (Fin 4)) (hU1 : 3 ≤ U1.card) (hsub : U2 ⊆ U1), 3 ≤ U2.card →
      ∃ dec : ((∀ k : ↥U1, Fin 3 → F) × (∀ k : ↥U2, Fin 2 → F)) → (Fin 3 → F),
        ∀ ω : (c4Corner1 F).toSecAggScheme.Omega,
          dec ((c4Corner1 F).toSecAggScheme.XSet U1 ω, (c4Corner1 F).toSecAggScheme.YSet U1 U2 hU1 hsub ω) =
            (c4Corner1 F).toSecAggScheme.Sigma U1 ω := by
  intro U1 U2 hU1 hsub hU2
  rcases c4_survivor_cases U1 hU1 with rfl | rfl | rfl | rfl | rfl
  · -- `U1 = Finset.univ`; `U2` has size `≥ 3`, so pick the 4 reconstructed `Y` values via zero-sum!
    have hYrec : ∀ (p : ∀ k : ↥U2, Fin 2 → F), ∃ Yfull : Fin 4 → Fin 2 → F,
        ∀ ω : (c4Corner1 F).toSecAggScheme.Omega,
          p = (c4Corner1 F).toSecAggScheme.YSet Finset.univ U2 hU1 hsub ω →
          ∀ k : Fin 4, Yfull k = (c4Corner1 F).toSecAggScheme.Y Finset.univ hU1 k (Finset.mem_univ k) ω := by
      intro p
      rcases c4_survivor_cases U2 hU2 with rfl | rfl | rfl | rfl | rfl
      · refine ⟨fun k => p ⟨k, Finset.mem_univ k⟩, fun ω hp k => ?_⟩; subst hp; rfl
      · refine ⟨fun k =>
          if h : k ∈ ({0, 1, 2} : Finset (Fin 4)) then p ⟨k, h⟩
          else -(p ⟨0, by decide⟩ + p ⟨1, by decide⟩ + p ⟨2, by decide⟩), fun ω hp k => ?_⟩
        subst hp; fin_cases k
        · rfl
        · rfl
        · rfl
        · funext l; fin_cases l <;>
            simp [SecAggScheme.YSet, SecAggScheme.Y, LinearSecAgg.toSecAggScheme, c4Corner1, c4C1_enc2, getK, SecAggScheme.ZUser, SecAggScheme.Z] <;> abel
      · refine ⟨fun k =>
          if h : k ∈ ({1, 2, 3} : Finset (Fin 4)) then p ⟨k, h⟩
          else -(p ⟨1, by decide⟩ + p ⟨2, by decide⟩ + p ⟨3, by decide⟩), fun ω hp k => ?_⟩
        subst hp; fin_cases k
        · funext l; fin_cases l <;>
            simp [SecAggScheme.YSet, SecAggScheme.Y, LinearSecAgg.toSecAggScheme, c4Corner1, c4C1_enc2, getK, SecAggScheme.ZUser, SecAggScheme.Z] <;> abel
        · rfl
        · rfl
        · rfl
      · refine ⟨fun k =>
          if h : k ∈ ({0, 2, 3} : Finset (Fin 4)) then p ⟨k, h⟩
          else -(p ⟨0, by decide⟩ + p ⟨2, by decide⟩ + p ⟨3, by decide⟩), fun ω hp k => ?_⟩
        subst hp; fin_cases k
        · rfl
        · funext l; fin_cases l <;>
            simp [SecAggScheme.YSet, SecAggScheme.Y, LinearSecAgg.toSecAggScheme, c4Corner1, c4C1_enc2, getK, SecAggScheme.ZUser, SecAggScheme.Z] <;> abel
        · rfl
        · rfl
      · refine ⟨fun k =>
          if h : k ∈ ({0, 1, 3} : Finset (Fin 4)) then p ⟨k, h⟩
          else -(p ⟨0, by decide⟩ + p ⟨1, by decide⟩ + p ⟨3, by decide⟩), fun ω hp k => ?_⟩
        subst hp; fin_cases k
        · rfl
        · rfl
        · funext l; fin_cases l <;>
            simp [SecAggScheme.YSet, SecAggScheme.Y, LinearSecAgg.toSecAggScheme, c4Corner1, c4C1_enc2, getK, SecAggScheme.ZUser, SecAggScheme.Z] <;> abel
        · rfl
    choose Yfull hYfull using hYrec
    refine ⟨fun p =>
      let X := p.1; let Y := Yfull p.2
      ![(X ⟨0, by decide⟩ 0 + X ⟨1, by decide⟩ 0 + X ⟨2, by decide⟩ 0 + X ⟨3, by decide⟩ 0) - Y 1 0 - Y 3 0,
        (X ⟨0, by decide⟩ 1 + X ⟨1, by decide⟩ 1 + X ⟨2, by decide⟩ 1 + X ⟨3, by decide⟩ 1) - Y 1 0 - Y 2 0,
        (X ⟨0, by decide⟩ 2 + X ⟨1, by decide⟩ 2 + X ⟨2, by decide⟩ 2 + X ⟨3, by decide⟩ 2) - Y 2 1 - Y 3 1], fun ω => ?_⟩
    funext l
    have hY := hYfull ((c4Corner1 F).toSecAggScheme.YSet Finset.univ U2 hU1 hsub ω) ω rfl
    change _ = ∑ k : Fin 4, (ω (Sum.inl k) : Fin 3 → F) l
    rw [Fin.sum_univ_four]
    dsimp only [SecAggScheme.XSet, SecAggScheme.YSet]
    rw [hY 1, hY 2, hY 3]
    rcases fin3_eq_012 l with rfl | rfl | rfl <;>
      simp [SecAggScheme.W, SecAggScheme.X, SecAggScheme.Y, SecAggScheme.ZUser, SecAggScheme.Z, LinearSecAgg.toSecAggScheme,
        c4Corner1, c4C1_enc1, c4C1_enc2, getK, Fin.sum_univ_four] <;> abel
  · -- `U1 = {0, 1, 2}`, so `U2 = U1`!
    have hEq : U2 = ({0, 1, 2} : Finset (Fin 4)) := Finset.eq_of_subset_of_card_le hsub (by simpa using hU2)
    subst hEq
    refine ⟨fun p =>
      ![(p.1 ⟨0, by decide⟩ 0 + p.1 ⟨1, by decide⟩ 0 + p.1 ⟨2, by decide⟩ 0) - (p.2 ⟨0, by decide⟩ 0 + p.2 ⟨2, by decide⟩ 0),
        (p.1 ⟨0, by decide⟩ 1 + p.1 ⟨1, by decide⟩ 1 + p.1 ⟨2, by decide⟩ 1) - (p.2 ⟨1, by decide⟩ 0 + p.2 ⟨2, by decide⟩ 1),
        (p.1 ⟨0, by decide⟩ 2 + p.1 ⟨1, by decide⟩ 2 + p.1 ⟨2, by decide⟩ 2) - (p.2 ⟨0, by decide⟩ 1 + p.2 ⟨1, by decide⟩ 1)], fun ω => ?_⟩
    funext l; change _ = ∑ k ∈ ({0, 1, 2} : Finset (Fin 4)), (ω (Sum.inl k) : Fin 3 → F) l; rw [c4_sum_012]
    rcases fin3_eq_012 l with rfl | rfl | rfl <;>
      simp [SecAggScheme.W, SecAggScheme.XSet, SecAggScheme.X, SecAggScheme.YSet,
        SecAggScheme.Y, SecAggScheme.ZUser, SecAggScheme.Z, LinearSecAgg.toSecAggScheme, c4Corner1, c4C1_enc1, c4C1_enc2, getK] <;> abel
  · -- `U1 = {1, 2, 3}`
    have hEq : U2 = ({1, 2, 3} : Finset (Fin 4)) := Finset.eq_of_subset_of_card_le hsub (by simpa using hU2)
    subst hEq
    refine ⟨fun p =>
      ![(p.1 ⟨1, by decide⟩ 0 + p.1 ⟨2, by decide⟩ 0 + p.1 ⟨3, by decide⟩ 0) - (p.2 ⟨1, by decide⟩ 0 + p.2 ⟨3, by decide⟩ 0),
        (p.1 ⟨1, by decide⟩ 1 + p.1 ⟨2, by decide⟩ 1 + p.1 ⟨3, by decide⟩ 1) - (p.2 ⟨1, by decide⟩ 1 + p.2 ⟨2, by decide⟩ 0),
        (p.1 ⟨1, by decide⟩ 2 + p.1 ⟨2, by decide⟩ 2 + p.1 ⟨3, by decide⟩ 2) - (p.2 ⟨2, by decide⟩ 1 + p.2 ⟨3, by decide⟩ 1)], fun ω => ?_⟩
    funext l; change _ = ∑ k ∈ ({1, 2, 3} : Finset (Fin 4)), (ω (Sum.inl k) : Fin 3 → F) l; rw [c4_sum_123]
    rcases fin3_eq_012 l with rfl | rfl | rfl <;>
      simp [SecAggScheme.W, SecAggScheme.XSet, SecAggScheme.X, SecAggScheme.YSet,
        SecAggScheme.Y, SecAggScheme.ZUser, SecAggScheme.Z, LinearSecAgg.toSecAggScheme, c4Corner1, c4C1_enc1, c4C1_enc2, getK] <;> abel
  · -- `U1 = {0, 2, 3}`
    have hEq : U2 = ({0, 2, 3} : Finset (Fin 4)) := Finset.eq_of_subset_of_card_le hsub (by simpa using hU2)
    subst hEq
    refine ⟨fun p =>
      ![(p.1 ⟨0, by decide⟩ 0 + p.1 ⟨2, by decide⟩ 0 + p.1 ⟨3, by decide⟩ 0) - (p.2 ⟨0, by decide⟩ 0 + p.2 ⟨2, by decide⟩ 0),
        (p.1 ⟨0, by decide⟩ 1 + p.1 ⟨2, by decide⟩ 1 + p.1 ⟨3, by decide⟩ 1) - (p.2 ⟨0, by decide⟩ 1 + p.2 ⟨3, by decide⟩ 0),
        (p.1 ⟨0, by decide⟩ 2 + p.1 ⟨2, by decide⟩ 2 + p.1 ⟨3, by decide⟩ 2) - (p.2 ⟨2, by decide⟩ 1 + p.2 ⟨3, by decide⟩ 1)], fun ω => ?_⟩
    funext l; change _ = ∑ k ∈ ({0, 2, 3} : Finset (Fin 4)), (ω (Sum.inl k) : Fin 3 → F) l; rw [c4_sum_023]
    rcases fin3_eq_012 l with rfl | rfl | rfl <;>
      simp [SecAggScheme.W, SecAggScheme.XSet, SecAggScheme.X, SecAggScheme.YSet,
        SecAggScheme.Y, SecAggScheme.ZUser, SecAggScheme.Z, LinearSecAgg.toSecAggScheme, c4Corner1, c4C1_enc1, c4C1_enc2, getK] <;> abel
  · -- `U1 = {0, 1, 3}`
    have hEq : U2 = ({0, 1, 3} : Finset (Fin 4)) := Finset.eq_of_subset_of_card_le hsub (by simpa using hU2)
    subst hEq
    refine ⟨fun p =>
      ![(p.1 ⟨0, by decide⟩ 0 + p.1 ⟨1, by decide⟩ 0 + p.1 ⟨3, by decide⟩ 0) - (p.2 ⟨1, by decide⟩ 0 + p.2 ⟨3, by decide⟩ 0),
        (p.1 ⟨0, by decide⟩ 1 + p.1 ⟨1, by decide⟩ 1 + p.1 ⟨3, by decide⟩ 1) - (p.2 ⟨0, by decide⟩ 0 + p.2 ⟨3, by decide⟩ 1),
        (p.1 ⟨0, by decide⟩ 2 + p.1 ⟨1, by decide⟩ 2 + p.1 ⟨3, by decide⟩ 2) - (p.2 ⟨0, by decide⟩ 1 + p.2 ⟨1, by decide⟩ 1)], fun ω => ?_⟩
    funext l; change _ = ∑ k ∈ ({0, 1, 3} : Finset (Fin 4)), (ω (Sum.inl k) : Fin 3 → F) l; rw [c4_sum_013]
    rcases fin3_eq_012 l with rfl | rfl | rfl <;>
      simp [SecAggScheme.W, SecAggScheme.XSet, SecAggScheme.X, SecAggScheme.YSet,
        SecAggScheme.Y, SecAggScheme.ZUser, SecAggScheme.Z, LinearSecAgg.toSecAggScheme, c4Corner1, c4C1_enc1, c4C1_enc2, getK] <;> abel

set_option maxHeartbeats 800000 in
lemma c4Corner1_keyShift :
    ∀ (U1 C : Finset (Fin 4)) (hU1 : 3 ≤ U1.card), C.card ≤ 0 →
      ∀ (Δw : Fin 4 → Fin 3 → F),
        (∀ k ∈ C, Δw k = 0) → (∀ l : Fin 3, ∑ k ∈ U1 \ C, Δw k l = 0) →
        ∃ (Δz : ∀ e : ↥C4.edges, Fin 4 → F),
          (∀ e, ¬ Disjoint e.1 C → Δz e = 0) ∧
          (∀ k : Fin 4, (c4Corner1 F).enc1 k (Δw k) (fun e => Δz e.1) = 0) ∧
          (∀ k : Fin 4, ∀ hk : k ∈ U1, (c4Corner1 F).enc2 U1 hU1 k hk (Δw k) (fun e => Δz e.1) = 0) := by
  intro U1 C hU1 hCT Δw _ hSum
  have hC : C = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hCT)
  subst hC
  simp only [Finset.sdiff_empty] at hSum
  let u0 := -Δw 0 1 - Δw 1 1; let p0 := -Δw 0 1
  let u2 := Δw 2 1 + Δw 3 1; let q2 := -Δw 2 1
  let v3 := Δw 0 2 + Δw 3 2; let t3 := -Δw 3 2
  let v1 := -Δw 1 2 - Δw 2 2; let s1 := -Δw 1 2
  rcases c4_survivor_cases U1 hU1 with rfl | rfl | rfl | rfl | rfl
  · have hs0 := hSum 0; have hs1 := hSum 1; have hs2 := hSum 2
    simp only [Fin.sum_univ_four] at hs0 hs1 hs2
    have h30 : Δw 3 0 = -(Δw 0 0 + Δw 1 0 + Δw 2 0) := by linear_combination hs0
    have h31 : Δw 3 1 = -(Δw 0 1 + Δw 1 1 + Δw 2 1) := by linear_combination hs1
    have h32 : Δw 3 2 = -(Δw 0 2 + Δw 1 2 + Δw 2 2) := by linear_combination hs2
    let Δz := mkC4Z ![u0, v1, u0 - Δw 0 0, p0] ![u0, v1, -Δw 0 0 - Δw 1 0, s1]
                    ![u2, v1, u2 + Δw 3 0, q2] ![u0, v3, 0, t3]
    refine ⟨Δz, fun e hnd => absurd (Finset.disjoint_empty_right _) hnd, fun k => ?_, fun k _ => ?_⟩
    · funext l; fin_cases k <;> fin_cases l <;>
        simp [c4Corner1, c4C1_enc1, getK, Δz, mkC4Z_0, mkC4Z_1, mkC4Z_2, mkC4Z_3,
          u0, p0, u2, q2, v3, t3, v1, s1, h30, h31, h32] <;> abel
    · funext l; fin_cases k <;> fin_cases l <;>
        simp [c4Corner1, c4C1_enc2, getK, Δz, mkC4Z_0, mkC4Z_1, mkC4Z_2, mkC4Z_3,
          u0, u2, v3, v1, h30, h31, h32] <;> abel
  · have hs0 := hSum 0; have hs1 := hSum 1; have hs2 := hSum 2
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Fin.reduceEq, or_self, not_false_eq_true] at hs0 hs1 hs2
    have h20 : Δw 2 0 = -(Δw 0 0 + Δw 1 0) := by linear_combination hs0
    have h21 : Δw 2 1 = -(Δw 0 1 + Δw 1 1) := by linear_combination hs1
    have h22 : Δw 2 2 = -(Δw 0 2 + Δw 1 2) := by linear_combination hs2
    let d3 := -u0 - u2 - Δw 3 0
    let Δz := mkC4Z ![u0, v1, u0 - Δw 0 0, p0] ![-u0, v1, -Δw 0 0 - Δw 1 0, s1]
                    ![u2, 0, -u0, q2] ![u0 - d3, v3, d3, t3]
    refine ⟨Δz, fun e hnd => absurd (Finset.disjoint_empty_right _) hnd, fun k => ?_, fun k hk => ?_⟩
    · funext l; fin_cases k <;> fin_cases l <;>
        simp [c4Corner1, c4C1_enc1, getK, Δz, mkC4Z_0, mkC4Z_1, mkC4Z_2, mkC4Z_3,
          u0, p0, u2, q2, v3, t3, v1, s1, d3, h20, h21, h22] <;> abel
    · funext l; fin_cases k <;> try (exfalso; revert hk; decide)
      all_goals fin_cases l <;>
        simp [c4Corner1, c4C1_enc2, getK, Δz, mkC4Z_0, mkC4Z_1, mkC4Z_2, mkC4Z_3,
          u0, p0, u2, q2, v3, t3, v1, s1, d3, h20, h21, h22] <;> ring
  · have hs0 := hSum 0; have hs1 := hSum 1; have hs2 := hSum 2
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Fin.reduceEq, or_self, not_false_eq_true] at hs0 hs1 hs2
    have h30 : Δw 3 0 = -(Δw 1 0 + Δw 2 0) := by linear_combination hs0
    have h31 : Δw 3 1 = -(Δw 1 1 + Δw 2 1) := by linear_combination hs1
    have h32 : Δw 3 2 = -(Δw 1 2 + Δw 2 2) := by linear_combination hs2
    let Δz := mkC4Z ![u0, 0, u0 + u2, p0] ![-u2, v1, u2 - Δw 1 0, s1]
                    ![u2, -v1, Δw 3 0, q2] ![u0 + 2 * u2 + Δw 0 0, v3, -u2, t3]
    refine ⟨Δz, fun e hnd => absurd (Finset.disjoint_empty_right _) hnd, fun k => ?_, fun k hk => ?_⟩
    · funext l; fin_cases k <;> fin_cases l <;>
        simp [c4Corner1, c4C1_enc1, getK, Δz, mkC4Z_0, mkC4Z_1, mkC4Z_2, mkC4Z_3,
          u0, p0, u2, q2, v3, t3, v1, s1, h30, h31, h32] <;> ring
    · funext l; fin_cases k <;> try (exfalso; revert hk; decide)
      all_goals fin_cases l <;>
        simp [c4Corner1, c4C1_enc2, getK, Δz, mkC4Z_0, mkC4Z_1, mkC4Z_2, mkC4Z_3,
          u0, p0, u2, q2, v3, t3, v1, s1, h30, h31, h32] <;> ring
  · have hs0 := hSum 0; have hs1 := hSum 1; have hs2 := hSum 2
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Fin.reduceEq, or_self, not_false_eq_true] at hs0 hs1 hs2
    have h30 : Δw 3 0 = -(Δw 0 0 + Δw 2 0) := by linear_combination hs0
    have h31 : Δw 3 1 = -(Δw 0 1 + Δw 2 1) := by linear_combination hs1
    have h32 : Δw 3 2 = -(Δw 0 2 + Δw 2 2) := by linear_combination hs2
    let b1 := u2 - u0 - Δw 1 0
    let Δz := mkC4Z ![u0, 0, u2, p0] ![-b1 + u2, v1, b1, s1]
                    ![u2, -v3, u2 + Δw 0 0 + Δw 3 0, q2] ![u2, v3, Δw 0 0, t3]
    refine ⟨Δz, fun e hnd => absurd (Finset.disjoint_empty_right _) hnd, fun k => ?_, fun k hk => ?_⟩
    · funext l; fin_cases k <;> fin_cases l <;>
        simp [c4Corner1, c4C1_enc1, getK, Δz, mkC4Z_0, mkC4Z_1, mkC4Z_2, mkC4Z_3,
          u0, p0, u2, q2, v3, t3, v1, s1, b1, h30, h31, h32] <;> abel
    · funext l; fin_cases k <;> try (exfalso; revert hk; decide)
      all_goals fin_cases l <;>
        simp [c4Corner1, c4C1_enc2, getK, Δz, mkC4Z_0, mkC4Z_1, mkC4Z_2, mkC4Z_3,
          u0, p0, u2, q2, v3, t3, v1, s1, b1, h30, h31, h32] <;> abel
  · have hs0 := hSum 0; have hs1 := hSum 1; have hs2 := hSum 2
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Fin.reduceEq, or_self, not_false_eq_true] at hs0 hs1 hs2
    have h30 : Δw 3 0 = -(Δw 0 0 + Δw 1 0) := by linear_combination hs0
    have h31 : Δw 3 1 = -(Δw 0 1 + Δw 1 1) := by linear_combination hs1
    have h32 : Δw 3 2 = -(Δw 0 2 + Δw 1 2) := by linear_combination hs2
    let Δz := mkC4Z ![u0, v3, Δw 1 0, p0] ![u2 + Δw 2 0, v1, -u0, s1]
                    ![u2, 0, u2 - u0, q2] ![u0, v3, Δw 0 0 + Δw 1 0 - u0, t3]
    refine ⟨Δz, fun e hnd => absurd (Finset.disjoint_empty_right _) hnd, fun k => ?_, fun k hk => ?_⟩
    · funext l; fin_cases k <;> fin_cases l <;>
        simp [c4Corner1, c4C1_enc1, getK, Δz, mkC4Z_0, mkC4Z_1, mkC4Z_2, mkC4Z_3,
          u0, p0, u2, q2, v3, t3, v1, s1, h30, h31, h32] <;> abel
    · funext l; fin_cases k <;> try (exfalso; revert hk; decide)
      all_goals fin_cases l <;>
        simp [c4Corner1, c4C1_enc2, getK, Δz, mkC4Z_0, mkC4Z_1, mkC4Z_2, mkC4Z_3,
          u0, p0, u2, q2, v3, t3, v1, s1, h30, h31, h32] <;> abel

lemma c4Corner1_achieves :
    (c4Corner1 F).toSecAggScheme.AchievesCommonRates 1 (2 / 3 : ℝ) (4 / 3 : ℝ) := by
  apply (c4Corner1 F).achievesRates_of_valid
    ⟨(c4Corner1 F).isDecodable_of_decoder (c4Corner1_dec F),
     (c4Corner1 F).isSecure_of_keyShift (c4Corner1_keyShift F)⟩
  · intro _; dsimp [c4Corner1]; norm_num
  · intro _ _ _ _; dsimp [c4Corner1]; norm_num
  · intro _; dsimp [c4Corner1]; norm_num

end C4Corner1

/-! ### 2. Corner 1': `(1, 3/4, 5/4)` at `L = 4` over EVERY finite field `F` -/

section C4Corner1Prime

variable (F : Type) [Field F] [Fintype F] [DecidableEq F]

/-- Round-1 encoder of `C_4` Corner 1' (`L = 4`, `xDim = 4`, `keyDim = 5`).
    Coordinate `4` on each edge `e_k` holds the extra key `(a'0, b'1, c'2, d'3)`. -/
def c4C1p_enc1 (k : Fin 4) (w : Fin 4 → F)
    (z : ∀ e : {e : ↥C4.edges // k ∈ e.1}, Fin 5 → F) : Fin 4 → F :=
  match k with
  | ⟨0, _⟩ =>
    let e0 := getK z 0 mem0_e0; let e3 := getK z 3 mem0_e3
    ![w 0 + (-e3 0 - e3 2) + e0 2, w 1 + (-e3 1 - e3 4) + e0 4, w 2 + e0 3, w 3 + (-e3 1 - e3 3)]
  | ⟨1, _⟩ =>
    let e0 := getK z 0 mem1_e0; let e1 := getK z 1 mem1_e1
    ![w 0 + (e0 0 - e0 2) + e1 2, w 1 + (e0 1 - e0 4) + e1 4, w 2 + (e0 0 - e0 3), w 3 + e1 3]
  | ⟨2, _⟩ =>
    let e1 := getK z 1 mem2_e1; let e2 := getK z 2 mem2_e2
    ![w 0 + (-e1 0 - e1 2) + e2 2, w 1 + (-e1 1 - e1 4) + e2 4, w 2 + e2 3, w 3 + (e1 1 - e1 3)]
  | ⟨3, _⟩ =>
    let e2 := getK z 2 mem3_e2; let e3 := getK z 3 mem3_e3
    ![w 0 + (e2 0 - e2 2) + e3 2, w 1 + (e2 1 - e2 4) + e3 4, w 2 + (-e2 0 - e2 3), w 3 + e3 3]

/-- Round-2 encoder of `C_4` Corner 1' (`yDim ≤ 3`, padded with `0` where only 2 symbols are sent). -/
def c4C1p_enc2 (A : Finset (Fin 4)) (_hA : 3 ≤ A.card) (k : Fin 4) (_hk : k ∈ A)
    (_w : Fin 4 → F) (z : ∀ e : {e : ↥C4.edges // k ∈ e.1}, Fin 5 → F) : Fin 3 → F :=
  match c4Case A with
  | 0 =>
    match k with
    | ⟨0, _⟩ => let e0 := getK z 0 mem0_e0; let e3 := getK z 3 mem0_e3; ![e3 0 - e0 0, e3 1 - e0 1, 0]
    | ⟨1, _⟩ => let e0 := getK z 0 mem1_e0; let e1 := getK z 1 mem1_e1; ![e0 0 - e1 0, e0 1 - e1 1, 0]
    | ⟨2, _⟩ => let e1 := getK z 1 mem2_e1; let e2 := getK z 2 mem2_e2; ![e1 0 - e2 0, e1 1 - e2 1, 0]
    | ⟨3, _⟩ => let e2 := getK z 2 mem3_e2; let e3 := getK z 3 mem3_e3; ![e2 0 - e3 0, e2 1 - e3 1, 0]
  | 1 =>
    match k with
    | ⟨0, _⟩ => let e0 := getK z 0 mem0_e0; let e3 := getK z 3 mem0_e3
        ![(-e3 0 - e3 2) + e0 0, (-e3 1 - e3 3) + e0 1, (-e3 1 - e3 4) + e0 1]
    | ⟨1, _⟩ => let e0 := getK z 0 mem1_e0; let e1 := getK z 1 mem1_e1; ![e0 0 + e1 0, e1 1 - e0 1, 0]
    | ⟨2, _⟩ => let e1 := getK z 1 mem2_e1; let e2 := getK z 2 mem2_e2; ![e2 2 - e1 0, e2 3 - e1 0, e2 4 - e1 1]
    | ⟨3, _⟩ => ![0, 0, 0]
  | 2 =>
    match k with
    | ⟨1, _⟩ => let e0 := getK z 0 mem1_e0; let e1 := getK z 1 mem1_e1
        ![(e0 0 - e0 2) - e1 0, (e0 0 - e0 3) + e1 0, (e0 1 - e0 4) - e1 1]
    | ⟨2, _⟩ => let e1 := getK z 1 mem2_e1; let e2 := getK z 2 mem2_e2; ![-e2 0 - e1 0, e1 1 + e2 1, 0]
    | ⟨3, _⟩ => let e2 := getK z 2 mem3_e2; let e3 := getK z 3 mem3_e3; ![e2 0 + e3 2, e3 3 - e2 1, e2 1 + e3 4]
    | ⟨0, _⟩ => ![0, 0, 0]
  | 3 =>
    match k with
    | ⟨2, _⟩ => let e1 := getK z 1 mem2_e1; let e2 := getK z 2 mem2_e2
        ![(-e1 0 - e1 2) + e2 0, (e1 1 - e1 3) + e2 1, (-e1 1 - e1 4) + e2 1]
    | ⟨3, _⟩ => let e2 := getK z 2 mem3_e2; let e3 := getK z 3 mem3_e3; ![-e2 0 + e3 0, -e3 1 - e2 1, 0]
    | ⟨0, _⟩ => let e0 := getK z 0 mem0_e0; let e3 := getK z 3 mem0_e3; ![-e3 0 + e0 2, e0 3 - e3 0, -e3 1 + e0 4]
    | ⟨1, _⟩ => ![0, 0, 0]
  | 4 =>
    match k with
    | ⟨3, _⟩ => let e2 := getK z 2 mem3_e2; let e3 := getK z 3 mem3_e3
        ![(e2 0 - e2 2) - e3 0, (-e2 0 - e2 3) + e3 0, (e2 1 - e2 4) - e3 1]
    | ⟨0, _⟩ => let e0 := getK z 0 mem0_e0; let e3 := getK z 3 mem0_e3; ![e0 0 - e3 0, -e3 1 + e0 1, 0]
    | ⟨1, _⟩ => let e0 := getK z 0 mem1_e0; let e1 := getK z 1 mem1_e1; ![e0 0 + e1 2, e1 3 - e0 1, e0 1 + e1 4]
    | ⟨2, _⟩ => ![0, 0, 0]

/-- `C_4` Corner 1' `LinearSecAgg` achieving `(1, 3/4, 5/4)` at `L = 4` over any field `F`. -/
abbrev c4Corner1Prime : LinearSecAgg F C4 3 0 where
  L := 4
  hL := by omega
  keyDim := fun _ => 5
  xDim := fun _ => 4
  yDim := fun _ _ _ => 3
  enc1 := c4C1p_enc1 F
  enc2 := c4C1p_enc2 F
  enc1_add := by
    intro k w₁ w₂ z₁ z₂; funext l
    fin_cases k <;> fin_cases l <;>
      simp [c4C1p_enc1, getK, Pi.add_apply] <;> abel
  enc2_add := by
    intro A hA k hk w₁ w₂ z₁ z₂; funext l
    simp only [c4C1p_enc2]
    generalize c4Case A = c
    fin_cases c <;> fin_cases k <;> fin_cases l <;>
      simp [getK, Pi.add_apply] <;> abel

lemma c4Corner1Prime_dec :
    ∀ (U1 U2 : Finset (Fin 4)) (hU1 : 3 ≤ U1.card) (hsub : U2 ⊆ U1), 3 ≤ U2.card →
      ∃ dec : ((∀ k : ↥U1, Fin 4 → F) × (∀ k : ↥U2, Fin 3 → F)) → (Fin 4 → F),
        ∀ ω : (c4Corner1Prime F).toSecAggScheme.Omega,
          dec ((c4Corner1Prime F).toSecAggScheme.XSet U1 ω, (c4Corner1Prime F).toSecAggScheme.YSet U1 U2 hU1 hsub ω) =
            (c4Corner1Prime F).toSecAggScheme.Sigma U1 ω := by
  intro U1 U2 hU1 hsub hU2
  rcases c4_survivor_cases U1 hU1 with rfl | rfl | rfl | rfl | rfl
  · have hYrec : ∀ (p : ∀ k : ↥U2, Fin 3 → F), ∃ Yfull : Fin 4 → Fin 3 → F,
        ∀ ω : (c4Corner1Prime F).toSecAggScheme.Omega,
          p = (c4Corner1Prime F).toSecAggScheme.YSet Finset.univ U2 hU1 hsub ω →
          ∀ k : Fin 4, Yfull k = (c4Corner1Prime F).toSecAggScheme.Y Finset.univ hU1 k (Finset.mem_univ k) ω := by
      intro p
      rcases c4_survivor_cases U2 hU2 with rfl | rfl | rfl | rfl | rfl
      · refine ⟨fun k => p ⟨k, Finset.mem_univ k⟩, fun ω hp k => ?_⟩; subst hp; rfl
      · refine ⟨fun k =>
          if h : k ∈ ({0, 1, 2} : Finset (Fin 4)) then p ⟨k, h⟩
          else -(p ⟨0, by decide⟩ + p ⟨1, by decide⟩ + p ⟨2, by decide⟩), fun ω hp k => ?_⟩
        subst hp; fin_cases k
        · rfl
        · rfl
        · rfl
        · funext l; fin_cases l <;>
            simp [SecAggScheme.YSet, SecAggScheme.Y, LinearSecAgg.toSecAggScheme, c4Corner1Prime, c4C1p_enc2, getK, SecAggScheme.ZUser, SecAggScheme.Z] <;> abel
      · refine ⟨fun k =>
          if h : k ∈ ({1, 2, 3} : Finset (Fin 4)) then p ⟨k, h⟩
          else -(p ⟨1, by decide⟩ + p ⟨2, by decide⟩ + p ⟨3, by decide⟩), fun ω hp k => ?_⟩
        subst hp; fin_cases k
        · funext l; fin_cases l <;>
            simp [SecAggScheme.YSet, SecAggScheme.Y, LinearSecAgg.toSecAggScheme, c4Corner1Prime, c4C1p_enc2, getK, SecAggScheme.ZUser, SecAggScheme.Z] <;> abel
        · rfl
        · rfl
        · rfl
      · refine ⟨fun k =>
          if h : k ∈ ({0, 2, 3} : Finset (Fin 4)) then p ⟨k, h⟩
          else -(p ⟨0, by decide⟩ + p ⟨2, by decide⟩ + p ⟨3, by decide⟩), fun ω hp k => ?_⟩
        subst hp; fin_cases k
        · rfl
        · funext l; fin_cases l <;>
            simp [SecAggScheme.YSet, SecAggScheme.Y, LinearSecAgg.toSecAggScheme, c4Corner1Prime, c4C1p_enc2, getK, SecAggScheme.ZUser, SecAggScheme.Z] <;> abel
        · rfl
        · rfl
      · refine ⟨fun k =>
          if h : k ∈ ({0, 1, 3} : Finset (Fin 4)) then p ⟨k, h⟩
          else -(p ⟨0, by decide⟩ + p ⟨1, by decide⟩ + p ⟨3, by decide⟩), fun ω hp k => ?_⟩
        subst hp; fin_cases k
        · rfl
        · rfl
        · funext l; fin_cases l <;>
            simp [SecAggScheme.YSet, SecAggScheme.Y, LinearSecAgg.toSecAggScheme, c4Corner1Prime, c4C1p_enc2, getK, SecAggScheme.ZUser, SecAggScheme.Z] <;> abel
        · rfl
    choose Yfull hYfull using hYrec
    refine ⟨fun p =>
      let X := p.1; let Y := Yfull p.2
      ![(X ⟨0, by decide⟩ 0 + X ⟨1, by decide⟩ 0 + X ⟨2, by decide⟩ 0 + X ⟨3, by decide⟩ 0) - Y 1 0 - Y 3 0,
        (X ⟨0, by decide⟩ 1 + X ⟨1, by decide⟩ 1 + X ⟨2, by decide⟩ 1 + X ⟨3, by decide⟩ 1) - Y 1 1 - Y 3 1,
        (X ⟨0, by decide⟩ 2 + X ⟨1, by decide⟩ 2 + X ⟨2, by decide⟩ 2 + X ⟨3, by decide⟩ 2) - Y 1 0 - Y 2 0,
        (X ⟨0, by decide⟩ 3 + X ⟨1, by decide⟩ 3 + X ⟨2, by decide⟩ 3 + X ⟨3, by decide⟩ 3) - Y 2 1 - Y 3 1], fun ω => ?_⟩
    funext l
    have hY := hYfull ((c4Corner1Prime F).toSecAggScheme.YSet Finset.univ U2 hU1 hsub ω) ω rfl
    change _ = ∑ k : Fin 4, (ω (Sum.inl k) : Fin 4 → F) l
    rw [Fin.sum_univ_four]
    dsimp only [SecAggScheme.XSet, SecAggScheme.YSet]
    rw [hY 1, hY 2, hY 3]
    rcases fin4_eq_0123 l with rfl | rfl | rfl | rfl <;>
      simp [SecAggScheme.W, SecAggScheme.X, SecAggScheme.Y, SecAggScheme.ZUser, SecAggScheme.Z, LinearSecAgg.toSecAggScheme,
        c4Corner1Prime, c4C1p_enc1, c4C1p_enc2, getK, Fin.sum_univ_four] <;> abel
  · have hEq : U2 = ({0, 1, 2} : Finset (Fin 4)) := Finset.eq_of_subset_of_card_le hsub (by simpa using hU2)
    subst hEq
    refine ⟨fun p =>
      ![(p.1 ⟨0, by decide⟩ 0 + p.1 ⟨1, by decide⟩ 0 + p.1 ⟨2, by decide⟩ 0) - (p.2 ⟨0, by decide⟩ 0 + p.2 ⟨2, by decide⟩ 0),
        (p.1 ⟨0, by decide⟩ 1 + p.1 ⟨1, by decide⟩ 1 + p.1 ⟨2, by decide⟩ 1) - (p.2 ⟨0, by decide⟩ 2 + p.2 ⟨2, by decide⟩ 2),
        (p.1 ⟨0, by decide⟩ 2 + p.1 ⟨1, by decide⟩ 2 + p.1 ⟨2, by decide⟩ 2) - (p.2 ⟨1, by decide⟩ 0 + p.2 ⟨2, by decide⟩ 1),
        (p.1 ⟨0, by decide⟩ 3 + p.1 ⟨1, by decide⟩ 3 + p.1 ⟨2, by decide⟩ 3) - (p.2 ⟨0, by decide⟩ 1 + p.2 ⟨1, by decide⟩ 1)], fun ω => ?_⟩
    funext l; change _ = ∑ k ∈ ({0, 1, 2} : Finset (Fin 4)), (ω (Sum.inl k) : Fin 4 → F) l; rw [c4_sum_012]
    rcases fin4_eq_0123 l with rfl | rfl | rfl | rfl <;>
      simp [SecAggScheme.W, SecAggScheme.XSet, SecAggScheme.X, SecAggScheme.YSet,
        SecAggScheme.Y, SecAggScheme.ZUser, SecAggScheme.Z, LinearSecAgg.toSecAggScheme, c4Corner1Prime, c4C1p_enc1, c4C1p_enc2, getK] <;> abel
  · have hEq : U2 = ({1, 2, 3} : Finset (Fin 4)) := Finset.eq_of_subset_of_card_le hsub (by simpa using hU2)
    subst hEq
    refine ⟨fun p =>
      ![(p.1 ⟨1, by decide⟩ 0 + p.1 ⟨2, by decide⟩ 0 + p.1 ⟨3, by decide⟩ 0) - (p.2 ⟨1, by decide⟩ 0 + p.2 ⟨3, by decide⟩ 0),
        (p.1 ⟨1, by decide⟩ 1 + p.1 ⟨2, by decide⟩ 1 + p.1 ⟨3, by decide⟩ 1) - (p.2 ⟨1, by decide⟩ 2 + p.2 ⟨3, by decide⟩ 2),
        (p.1 ⟨1, by decide⟩ 2 + p.1 ⟨2, by decide⟩ 2 + p.1 ⟨3, by decide⟩ 2) - (p.2 ⟨1, by decide⟩ 1 + p.2 ⟨2, by decide⟩ 0),
        (p.1 ⟨1, by decide⟩ 3 + p.1 ⟨2, by decide⟩ 3 + p.1 ⟨3, by decide⟩ 3) - (p.2 ⟨2, by decide⟩ 1 + p.2 ⟨3, by decide⟩ 1)], fun ω => ?_⟩
    funext l; change _ = ∑ k ∈ ({1, 2, 3} : Finset (Fin 4)), (ω (Sum.inl k) : Fin 4 → F) l; rw [c4_sum_123]
    rcases fin4_eq_0123 l with rfl | rfl | rfl | rfl <;>
      simp [SecAggScheme.W, SecAggScheme.XSet, SecAggScheme.X, SecAggScheme.YSet,
        SecAggScheme.Y, SecAggScheme.ZUser, SecAggScheme.Z, LinearSecAgg.toSecAggScheme, c4Corner1Prime, c4C1p_enc1, c4C1p_enc2, getK] <;> abel
  · have hEq : U2 = ({0, 2, 3} : Finset (Fin 4)) := Finset.eq_of_subset_of_card_le hsub (by simpa using hU2)
    subst hEq
    refine ⟨fun p =>
      ![(p.1 ⟨0, by decide⟩ 0 + p.1 ⟨2, by decide⟩ 0 + p.1 ⟨3, by decide⟩ 0) - (p.2 ⟨0, by decide⟩ 0 + p.2 ⟨2, by decide⟩ 0),
        (p.1 ⟨0, by decide⟩ 1 + p.1 ⟨2, by decide⟩ 1 + p.1 ⟨3, by decide⟩ 1) - (p.2 ⟨0, by decide⟩ 2 + p.2 ⟨2, by decide⟩ 2),
        (p.1 ⟨0, by decide⟩ 2 + p.1 ⟨2, by decide⟩ 2 + p.1 ⟨3, by decide⟩ 2) - (p.2 ⟨0, by decide⟩ 1 + p.2 ⟨3, by decide⟩ 0),
        (p.1 ⟨0, by decide⟩ 3 + p.1 ⟨2, by decide⟩ 3 + p.1 ⟨3, by decide⟩ 3) - (p.2 ⟨2, by decide⟩ 1 + p.2 ⟨3, by decide⟩ 1)], fun ω => ?_⟩
    funext l; change _ = ∑ k ∈ ({0, 2, 3} : Finset (Fin 4)), (ω (Sum.inl k) : Fin 4 → F) l; rw [c4_sum_023]
    rcases fin4_eq_0123 l with rfl | rfl | rfl | rfl <;>
      simp [SecAggScheme.W, SecAggScheme.XSet, SecAggScheme.X, SecAggScheme.YSet,
        SecAggScheme.Y, SecAggScheme.ZUser, SecAggScheme.Z, LinearSecAgg.toSecAggScheme, c4Corner1Prime, c4C1p_enc1, c4C1p_enc2, getK] <;> abel
  · have hEq : U2 = ({0, 1, 3} : Finset (Fin 4)) := Finset.eq_of_subset_of_card_le hsub (by simpa using hU2)
    subst hEq
    refine ⟨fun p =>
      ![(p.1 ⟨0, by decide⟩ 0 + p.1 ⟨1, by decide⟩ 0 + p.1 ⟨3, by decide⟩ 0) - (p.2 ⟨1, by decide⟩ 0 + p.2 ⟨3, by decide⟩ 0),
        (p.1 ⟨0, by decide⟩ 1 + p.1 ⟨1, by decide⟩ 1 + p.1 ⟨3, by decide⟩ 1) - (p.2 ⟨1, by decide⟩ 2 + p.2 ⟨3, by decide⟩ 2),
        (p.1 ⟨0, by decide⟩ 2 + p.1 ⟨1, by decide⟩ 2 + p.1 ⟨3, by decide⟩ 2) - (p.2 ⟨0, by decide⟩ 0 + p.2 ⟨3, by decide⟩ 1),
        (p.1 ⟨0, by decide⟩ 3 + p.1 ⟨1, by decide⟩ 3 + p.1 ⟨3, by decide⟩ 3) - (p.2 ⟨0, by decide⟩ 1 + p.2 ⟨1, by decide⟩ 1)], fun ω => ?_⟩
    funext l; change _ = ∑ k ∈ ({0, 1, 3} : Finset (Fin 4)), (ω (Sum.inl k) : Fin 4 → F) l; rw [c4_sum_013]
    rcases fin4_eq_0123 l with rfl | rfl | rfl | rfl <;>
      simp [SecAggScheme.W, SecAggScheme.XSet, SecAggScheme.X, SecAggScheme.YSet,
        SecAggScheme.Y, SecAggScheme.ZUser, SecAggScheme.Z, LinearSecAgg.toSecAggScheme, c4Corner1Prime, c4C1p_enc1, c4C1p_enc2, getK] <;> abel

set_option maxHeartbeats 800000 in
lemma c4Corner1Prime_keyShift :
    ∀ (U1 C : Finset (Fin 4)) (hU1 : 3 ≤ U1.card), C.card ≤ 0 →
      ∀ (Δw : Fin 4 → Fin 4 → F),
        (∀ k ∈ C, Δw k = 0) → (∀ l : Fin 4, ∑ k ∈ U1 \ C, Δw k l = 0) →
        ∃ (Δz : ∀ e : ↥C4.edges, Fin 5 → F),
          (∀ e, ¬ Disjoint e.1 C → Δz e = 0) ∧
          (∀ k : Fin 4, (c4Corner1Prime F).enc1 k (Δw k) (fun e => Δz e.1) = 0) ∧
          (∀ k : Fin 4, ∀ hk : k ∈ U1, (c4Corner1Prime F).enc2 U1 hU1 k hk (Δw k) (fun e => Δz e.1) = 0) := by
  intro U1 C hU1 hCT Δw _ hSum
  have hC : C = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hCT)
  subst hC
  simp only [Finset.sdiff_empty] at hSum
  let u0 := -Δw 0 2 - Δw 1 2; let p0 := -Δw 0 2
  let u2 := Δw 2 2 + Δw 3 2; let q2 := -Δw 2 2
  let v3 := Δw 0 3 + Δw 3 3; let t3 := -Δw 3 3
  let v1 := -Δw 1 3 - Δw 2 3; let s1 := -Δw 1 3
  rcases c4_survivor_cases U1 hU1 with rfl | rfl | rfl | rfl | rfl
  · have hs0 := hSum 0; have hs1 := hSum 1; have hs2 := hSum 2; have hs3 := hSum 3
    simp only [Fin.sum_univ_four] at hs0 hs1 hs2 hs3
    have h30 : Δw 3 0 = -(Δw 0 0 + Δw 1 0 + Δw 2 0) := by linear_combination hs0
    have h31 : Δw 3 1 = -(Δw 0 1 + Δw 1 1 + Δw 2 1) := by linear_combination hs1
    have h32 : Δw 3 2 = -(Δw 0 2 + Δw 1 2 + Δw 2 2) := by linear_combination hs2
    have h33 : Δw 3 3 = -(Δw 0 3 + Δw 1 3 + Δw 2 3) := by linear_combination hs3
    let Δz := mkC4Z ![u0, v1, u0 - Δw 0 0, p0, v3 - Δw 0 1]
                    ![u0, v1, -Δw 0 0 - Δw 1 0, s1, -Δw 0 1 - Δw 1 1]
                    ![u2, v1, u2 + Δw 3 0, q2, v1 + Δw 3 1]
                    ![u0, v3, 0, t3, 0]
    refine ⟨Δz, fun e hnd => absurd (Finset.disjoint_empty_right _) hnd, fun k => ?_, fun k _ => ?_⟩
    · funext l; fin_cases k <;> fin_cases l <;>
        simp [c4Corner1Prime, c4C1p_enc1, getK, Δz, mkC4Z_0, mkC4Z_1, mkC4Z_2, mkC4Z_3,
          u0, p0, u2, q2, v3, t3, v1, s1, h30, h31, h32, h33] <;> abel
    · funext l; fin_cases k <;> fin_cases l <;>
        simp [c4Corner1Prime, c4C1p_enc2, getK, Δz, mkC4Z_0, mkC4Z_1, mkC4Z_2, mkC4Z_3,
          u0, u2, v3, v1, h30, h31, h32, h33] <;> abel
  · have hs0 := hSum 0; have hs1 := hSum 1; have hs2 := hSum 2; have hs3 := hSum 3
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Fin.reduceEq, or_self, not_false_eq_true] at hs0 hs1 hs2 hs3
    have h20 : Δw 2 0 = -(Δw 0 0 + Δw 1 0) := by linear_combination hs0
    have h21 : Δw 2 1 = -(Δw 0 1 + Δw 1 1) := by linear_combination hs1
    have h22 : Δw 2 2 = -(Δw 0 2 + Δw 1 2) := by linear_combination hs2
    have h23 : Δw 2 3 = -(Δw 0 3 + Δw 1 3) := by linear_combination hs3
    let d3 := -u0 - u2 - Δw 3 0
    let d3' := v1 - v3
    let v2 := v1 - d3' - Δw 3 1
    let Δz := mkC4Z ![u0, v1, u0 - Δw 0 0, p0, v1 - Δw 0 1]
                    ![-u0, v1, -Δw 0 0 - Δw 1 0, s1, -Δw 0 1 - Δw 1 1]
                    ![u2, v2, -u0, q2, v1]
                    ![u0 - d3, v3, d3, t3, d3']
    refine ⟨Δz, fun e hnd => absurd (Finset.disjoint_empty_right _) hnd, fun k => ?_, fun k hk => ?_⟩
    · funext l; fin_cases k <;> fin_cases l <;>
        simp [c4Corner1Prime, c4C1p_enc1, getK, Δz, mkC4Z_0, mkC4Z_1, mkC4Z_2, mkC4Z_3,
          u0, p0, u2, q2, v3, t3, v1, s1, d3, d3', v2, h20, h21, h22, h23] <;> abel
    · funext l; fin_cases k <;> try (exfalso; revert hk; decide)
      all_goals fin_cases l <;>
        simp [c4Corner1Prime, c4C1p_enc2, getK, Δz, mkC4Z_0, mkC4Z_1, mkC4Z_2, mkC4Z_3,
          u0, p0, u2, q2, v3, t3, v1, s1, d3, d3', v2, h20, h21, h22, h23] <;> ring
  · have hs0 := hSum 0; have hs1 := hSum 1; have hs2 := hSum 2; have hs3 := hSum 3
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Fin.reduceEq, or_self, not_false_eq_true] at hs0 hs1 hs2 hs3
    have h30 : Δw 3 0 = -(Δw 1 0 + Δw 2 0) := by linear_combination hs0
    have h31 : Δw 3 1 = -(Δw 1 1 + Δw 2 1) := by linear_combination hs1
    have h32 : Δw 3 2 = -(Δw 1 2 + Δw 2 2) := by linear_combination hs2
    have h33 : Δw 3 3 = -(Δw 1 3 + Δw 2 3) := by linear_combination hs3
    let v0 := v3 + 2 * v1 - Δw 0 1
    let Δz := mkC4Z ![u0, v0, u0 + u2, p0, v0 - v1]
                    ![-u2, v1, u2 - Δw 1 0, s1, -v1 - Δw 1 1]
                    ![u2, -v1, Δw 3 0, q2, Δw 3 1]
                    ![u0 + 2 * u2 + Δw 0 0, v3, -u2, t3, v1]
    refine ⟨Δz, fun e hnd => absurd (Finset.disjoint_empty_right _) hnd, fun k => ?_, fun k hk => ?_⟩
    · funext l; fin_cases k <;> fin_cases l <;>
        simp [c4Corner1Prime, c4C1p_enc1, getK, Δz, mkC4Z_0, mkC4Z_1, mkC4Z_2, mkC4Z_3,
          u0, p0, u2, q2, v3, t3, v1, s1, v0, h30, h31, h32, h33] <;> ring
    · funext l; fin_cases k <;> try (exfalso; revert hk; decide)
      all_goals fin_cases l <;>
        simp [c4Corner1Prime, c4C1p_enc2, getK, Δz, mkC4Z_0, mkC4Z_1, mkC4Z_2, mkC4Z_3,
          u0, p0, u2, q2, v3, t3, v1, s1, v0, h30, h31, h32, h33] <;> ring
  · have hs0 := hSum 0; have hs1 := hSum 1; have hs2 := hSum 2; have hs3 := hSum 3
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Fin.reduceEq, or_self, not_false_eq_true] at hs0 hs1 hs2 hs3
    have h30 : Δw 3 0 = -(Δw 0 0 + Δw 2 0) := by linear_combination hs0
    have h31 : Δw 3 1 = -(Δw 0 1 + Δw 2 1) := by linear_combination hs1
    have h32 : Δw 3 2 = -(Δw 0 2 + Δw 2 2) := by linear_combination hs2
    have h33 : Δw 3 3 = -(Δw 0 3 + Δw 2 3) := by linear_combination hs3
    let b1 := u2 - u0 - Δw 1 0
    let b1' := -v1 - v3
    let v0 := v3 - b1' - Δw 1 1
    let Δz := mkC4Z ![u0, v0, u2, p0, v3]
                    ![-b1 + u2, v1, b1, s1, b1']
                    ![u2, -v3, u2 + Δw 0 0 + Δw 3 0, q2, -v3 + Δw 0 1 + Δw 3 1]
                    ![u2, v3, Δw 0 0, t3, Δw 0 1]
    refine ⟨Δz, fun e hnd => absurd (Finset.disjoint_empty_right _) hnd, fun k => ?_, fun k hk => ?_⟩
    · funext l; fin_cases k <;> fin_cases l <;>
        simp [c4Corner1Prime, c4C1p_enc1, getK, Δz, mkC4Z_0, mkC4Z_1, mkC4Z_2, mkC4Z_3,
          u0, p0, u2, q2, v3, t3, v1, s1, b1, b1', v0, h30, h31, h32, h33] <;> abel
    · funext l; fin_cases k <;> try (exfalso; revert hk; decide)
      all_goals fin_cases l <;>
        simp [c4Corner1Prime, c4C1p_enc2, getK, Δz, mkC4Z_0, mkC4Z_1, mkC4Z_2, mkC4Z_3,
          u0, p0, u2, q2, v3, t3, v1, s1, b1, b1', v0, h30, h31, h32, h33] <;> abel
  · have hs0 := hSum 0; have hs1 := hSum 1; have hs2 := hSum 2; have hs3 := hSum 3
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Fin.reduceEq, or_self, not_false_eq_true] at hs0 hs1 hs2 hs3
    have h30 : Δw 3 0 = -(Δw 0 0 + Δw 1 0) := by linear_combination hs0
    have h31 : Δw 3 1 = -(Δw 0 1 + Δw 1 1) := by linear_combination hs1
    have h32 : Δw 3 2 = -(Δw 0 2 + Δw 1 2) := by linear_combination hs2
    have h33 : Δw 3 3 = -(Δw 0 3 + Δw 1 3) := by linear_combination hs3
    let v2 := v1 - Δw 2 1
    let Δz := mkC4Z ![u0, v3, Δw 1 0, p0, Δw 1 1]
                    ![u2 + Δw 2 0, v1, -u0, s1, -v3]
                    ![u2, v2, u2 - u0, q2, v2 - v3]
                    ![u0, v3, Δw 0 0 + Δw 1 0 - u0, t3, Δw 0 1 + Δw 1 1 - v3]
    refine ⟨Δz, fun e hnd => absurd (Finset.disjoint_empty_right _) hnd, fun k => ?_, fun k hk => ?_⟩
    · funext l; fin_cases k <;> fin_cases l <;>
        simp [c4Corner1Prime, c4C1p_enc1, getK, Δz, mkC4Z_0, mkC4Z_1, mkC4Z_2, mkC4Z_3,
          u0, p0, u2, q2, v3, t3, v1, s1, v2, h30, h31, h32, h33] <;> abel
    · funext l; fin_cases k <;> try (exfalso; revert hk; decide)
      all_goals fin_cases l <;>
        simp [c4Corner1Prime, c4C1p_enc2, getK, Δz, mkC4Z_0, mkC4Z_1, mkC4Z_2, mkC4Z_3,
          u0, p0, u2, q2, v3, t3, v1, s1, v2, h30, h31, h32, h33] <;> abel

lemma c4Corner1Prime_achieves :
    (c4Corner1Prime F).toSecAggScheme.AchievesCommonRates 1 (3 / 4 : ℝ) (5 / 4 : ℝ) := by
  apply (c4Corner1Prime F).achievesRates_of_valid
    ⟨(c4Corner1Prime F).isDecodable_of_decoder (c4Corner1Prime_dec F),
     (c4Corner1Prime F).isSecure_of_keyShift (c4Corner1Prime_keyShift F)⟩
  · intro _; dsimp [c4Corner1Prime]; norm_num
  · intro _ _ _ _; dsimp [c4Corner1Prime]; norm_num
  · intro _; dsimp [c4Corner1Prime]; norm_num

end C4Corner1Prime

/-! ### 3. Corner 2: `(2, 1/3, 2)` at `L = 3` over EVERY finite field `F` -/

section C4Corner2

variable (F : Type) [Field F] [Fintype F] [DecidableEq F]

/-- Key layout on `e_k` (`Fin 6 → F`): `0=u_k, 1=a_k, 2=b_k, 3=s_k, 4=t_k, 5=r_k`.
    Zero-sum 4-tuple `M_k`:
    - `M_k[k]   = u_{k-1} - a_k - b_k - a_{k-1}`
    - `M_k[k+1] = a_k - b_{k-1}`
    - `M_k[k+2] = b_k`
    - `M_k[k+3] = a_{k-1} + b_{k-1} - u_{k-1}`. -/
def c4C2_M (ep en : Fin 6 → F) (k j : Fin 4) : F :=
  if j = k then ep 0 - en 1 - en 2 - ep 1
  else if j = finAdd k 1 then en 1 - ep 2
  else if j = finAdd k 2 then en 2
  else ep 1 + ep 2 - ep 0

def c4C2_enc1 (k : Fin 4) (w : Fin 3 → F)
    (z : ∀ e : {e : ↥C4.edges // k ∈ e.1}, Fin 6 → F) : Fin 6 → F :=
  let ep := getK z (finSub k 1) (mem_c4Edge_prev k)
  let en := getK z k (mem_c4Edge_left k)
  ![w 0 + c4C2_M F ep en k 0,
    w 1 + c4C2_M F ep en k 1,
    w 2 + c4C2_M F ep en k 2,
    ep 2 + en 3,
    en 2 + ep 4,
    en 4 - ep 5]

def c4C2_enc2 (A : Finset (Fin 4)) (_hA : 3 ≤ A.card) (k : Fin 4) (_hk : k ∈ A)
    (_w : Fin 3 → F) (z : ∀ e : {e : ↥C4.edges // k ∈ e.1}, Fin 6 → F) : Fin 1 → F :=
  let ep := getK z (finSub k 1) (mem_c4Edge_prev k)
  let en := getK z k (mem_c4Edge_left k)
  let yk := ep 0 - en 0
  match c4Case A with
  | 0 => ![yk]
  | 1 =>
    match k with
    | ⟨0, _⟩ => ![yk - ep 1 - en 5]
    | ⟨1, _⟩ => ![yk + ep 3]
    | ⟨2, _⟩ => ![yk - (en 1 + en 2 - en 0)]
    | ⟨3, _⟩ => ![0]
  | 2 =>
    match k with
    | ⟨1, _⟩ => ![yk - ep 1 - en 5]
    | ⟨2, _⟩ => ![yk + ep 3]
    | ⟨3, _⟩ => ![yk - (en 1 + en 2 - en 0)]
    | ⟨0, _⟩ => ![0]
  | 3 =>
    match k with
    | ⟨2, _⟩ => ![yk - ep 1 - en 5]
    | ⟨3, _⟩ => ![yk + ep 3]
    | ⟨0, _⟩ => ![yk - (en 1 + en 2 - en 0)]
    | ⟨1, _⟩ => ![0]
  | 4 =>
    match k with
    | ⟨3, _⟩ => ![yk - ep 1 - en 5]
    | ⟨0, _⟩ => ![yk + ep 3]
    | ⟨1, _⟩ => ![yk - (en 1 + en 2 - en 0)]
    | ⟨2, _⟩ => ![0]

/-- `C_4` Corner 2 `LinearSecAgg` achieving `(2, 1/3, 2)` at `L = 3` over any field `F`. -/
abbrev c4Corner2 : LinearSecAgg F C4 3 0 where
  L := 3
  hL := by omega
  keyDim := fun _ => 6
  xDim := fun _ => 6
  yDim := fun _ _ _ => 1
  enc1 := c4C2_enc1 F
  enc2 := c4C2_enc2 F
  enc1_add := by
    intro k w₁ w₂ z₁ z₂; funext l
    fin_cases k <;> fin_cases l <;>
      simp [c4C2_enc1, c4C2_M, getK, Pi.add_apply, finAdd, finSub] <;> abel
  enc2_add := by
    intro A hA k hk w₁ w₂ z₁ z₂; funext l
    simp only [c4C2_enc2]
    generalize c4Case A = c
    fin_cases c <;> fin_cases k <;> fin_cases l <;>
      simp [getK, Pi.add_apply, finSub] <;> abel

lemma c4Corner2_dec :
    ∀ (U1 U2 : Finset (Fin 4)) (hU1 : 3 ≤ U1.card) (hsub : U2 ⊆ U1), 3 ≤ U2.card →
      ∃ dec : ((∀ k : ↥U1, Fin 6 → F) × (∀ k : ↥U2, Fin 1 → F)) → (Fin 3 → F),
        ∀ ω : (c4Corner2 F).toSecAggScheme.Omega,
          dec ((c4Corner2 F).toSecAggScheme.XSet U1 ω, (c4Corner2 F).toSecAggScheme.YSet U1 U2 hU1 hsub ω) =
            (c4Corner2 F).toSecAggScheme.Sigma U1 ω := by
  intro U1 U2 hU1 hsub hU2
  rcases c4_survivor_cases U1 hU1 with rfl | rfl | rfl | rfl | rfl
  · have hYrec : ∀ (p : ∀ k : ↥U2, Fin 1 → F), ∃ Yfull : Fin 4 → Fin 1 → F,
        ∀ ω : (c4Corner2 F).toSecAggScheme.Omega,
          p = (c4Corner2 F).toSecAggScheme.YSet Finset.univ U2 hU1 hsub ω →
          ∀ k : Fin 4, Yfull k = (c4Corner2 F).toSecAggScheme.Y Finset.univ hU1 k (Finset.mem_univ k) ω := by
      intro p
      rcases c4_survivor_cases U2 hU2 with rfl | rfl | rfl | rfl | rfl
      · refine ⟨fun k => p ⟨k, Finset.mem_univ k⟩, fun ω hp k => ?_⟩; subst hp; rfl
      · refine ⟨fun k =>
          if h : k ∈ ({0, 1, 2} : Finset (Fin 4)) then p ⟨k, h⟩
          else -(p ⟨0, by decide⟩ + p ⟨1, by decide⟩ + p ⟨2, by decide⟩), fun ω hp k => ?_⟩
        subst hp; fin_cases k
        · rfl
        · rfl
        · rfl
        · funext l; fin_cases l
          simp [SecAggScheme.YSet, SecAggScheme.Y, LinearSecAgg.toSecAggScheme, c4Corner2, c4C2_enc2, getK, SecAggScheme.ZUser, SecAggScheme.Z, finSub]
      · refine ⟨fun k =>
          if h : k ∈ ({1, 2, 3} : Finset (Fin 4)) then p ⟨k, h⟩
          else -(p ⟨1, by decide⟩ + p ⟨2, by decide⟩ + p ⟨3, by decide⟩), fun ω hp k => ?_⟩
        subst hp; fin_cases k
        · funext l; fin_cases l
          simp [SecAggScheme.YSet, SecAggScheme.Y, LinearSecAgg.toSecAggScheme, c4Corner2, c4C2_enc2, getK, SecAggScheme.ZUser, SecAggScheme.Z, finSub]
        · rfl
        · rfl
        · rfl
      · refine ⟨fun k =>
          if h : k ∈ ({0, 2, 3} : Finset (Fin 4)) then p ⟨k, h⟩
          else -(p ⟨0, by decide⟩ + p ⟨2, by decide⟩ + p ⟨3, by decide⟩), fun ω hp k => ?_⟩
        subst hp; fin_cases k
        · rfl
        · funext l; fin_cases l
          simp [SecAggScheme.YSet, SecAggScheme.Y, LinearSecAgg.toSecAggScheme, c4Corner2, c4C2_enc2, getK, SecAggScheme.ZUser, SecAggScheme.Z, finSub]
          ring
        · rfl
        · rfl
      · refine ⟨fun k =>
          if h : k ∈ ({0, 1, 3} : Finset (Fin 4)) then p ⟨k, h⟩
          else -(p ⟨0, by decide⟩ + p ⟨1, by decide⟩ + p ⟨3, by decide⟩), fun ω hp k => ?_⟩
        subst hp; fin_cases k
        · rfl
        · rfl
        · funext l; fin_cases l
          simp [SecAggScheme.YSet, SecAggScheme.Y, LinearSecAgg.toSecAggScheme, c4Corner2, c4C2_enc2, getK, SecAggScheme.ZUser, SecAggScheme.Z, finSub]
        · rfl
    choose Yfull hYfull using hYrec
    refine ⟨fun p =>
      let X := p.1; let Y := Yfull p.2
      ![(X ⟨0, by decide⟩ 0 + X ⟨1, by decide⟩ 0 + X ⟨2, by decide⟩ 0 + X ⟨3, by decide⟩ 0) - Y 0 0,
        (X ⟨0, by decide⟩ 1 + X ⟨1, by decide⟩ 1 + X ⟨2, by decide⟩ 1 + X ⟨3, by decide⟩ 1) - Y 1 0,
        (X ⟨0, by decide⟩ 2 + X ⟨1, by decide⟩ 2 + X ⟨2, by decide⟩ 2 + X ⟨3, by decide⟩ 2) - Y 2 0], fun ω => ?_⟩
    funext l
    have hY := hYfull ((c4Corner2 F).toSecAggScheme.YSet Finset.univ U2 hU1 hsub ω) ω rfl
    change _ = ∑ k : Fin 4, (ω (Sum.inl k) : Fin 3 → F) l
    rw [Fin.sum_univ_four]
    dsimp only [SecAggScheme.XSet, SecAggScheme.YSet]
    rw [hY 0, hY 1, hY 2]
    rcases fin3_eq_012 l with rfl | rfl | rfl <;>
      simp [SecAggScheme.W, SecAggScheme.X, SecAggScheme.Y, SecAggScheme.ZUser, SecAggScheme.Z, LinearSecAgg.toSecAggScheme,
        c4Corner2, c4C2_enc1, c4C2_enc2, c4C2_M, getK, finAdd, finSub, Fin.sum_univ_four] <;> abel
  · have hEq : U2 = ({0, 1, 2} : Finset (Fin 4)) := Finset.eq_of_subset_of_card_le hsub (by simpa using hU2)
    subst hEq
    refine ⟨fun p =>
      let X := p.1; let Y := p.2
      ![(X ⟨0, by decide⟩ 0 + X ⟨1, by decide⟩ 0 + X ⟨2, by decide⟩ 0) - (Y ⟨0, by decide⟩ 0 - X ⟨1, by decide⟩ 5 + X ⟨2, by decide⟩ 4),
        (X ⟨0, by decide⟩ 1 + X ⟨1, by decide⟩ 1 + X ⟨2, by decide⟩ 1) - (Y ⟨1, by decide⟩ 0 - X ⟨0, by decide⟩ 3),
        (X ⟨0, by decide⟩ 2 + X ⟨1, by decide⟩ 2 + X ⟨2, by decide⟩ 2) - Y ⟨2, by decide⟩ 0], fun ω => ?_⟩
    funext l; change _ = ∑ k ∈ ({0, 1, 2} : Finset (Fin 4)), (ω (Sum.inl k) : Fin 3 → F) l; rw [c4_sum_012]
    rcases fin3_eq_012 l with rfl | rfl | rfl <;>
      simp [SecAggScheme.W, SecAggScheme.XSet, SecAggScheme.X, SecAggScheme.YSet,
        SecAggScheme.Y, SecAggScheme.ZUser, SecAggScheme.Z, LinearSecAgg.toSecAggScheme, c4Corner2, c4C2_enc1, c4C2_enc2, c4C2_M, getK, finAdd, finSub] <;> abel
  · have hEq : U2 = ({1, 2, 3} : Finset (Fin 4)) := Finset.eq_of_subset_of_card_le hsub (by simpa using hU2)
    subst hEq
    refine ⟨fun p =>
      let X := p.1; let Y := p.2
      let s1 := (X ⟨1, by decide⟩ 1 + X ⟨2, by decide⟩ 1 + X ⟨3, by decide⟩ 1) - (Y ⟨1, by decide⟩ 0 - X ⟨2, by decide⟩ 5 + X ⟨3, by decide⟩ 4)
      let s2 := (X ⟨1, by decide⟩ 2 + X ⟨2, by decide⟩ 2 + X ⟨3, by decide⟩ 2) - (Y ⟨2, by decide⟩ 0 - X ⟨1, by decide⟩ 3)
      let s012 := (X ⟨1, by decide⟩ 0 + X ⟨2, by decide⟩ 0 + X ⟨3, by decide⟩ 0) +
                  (X ⟨1, by decide⟩ 1 + X ⟨2, by decide⟩ 1 + X ⟨3, by decide⟩ 1) +
                  (X ⟨1, by decide⟩ 2 + X ⟨2, by decide⟩ 2 + X ⟨3, by decide⟩ 2) + Y ⟨3, by decide⟩ 0
      ![s012 - s1 - s2, s1, s2], fun ω => ?_⟩
    funext l; change _ = ∑ k ∈ ({1, 2, 3} : Finset (Fin 4)), (ω (Sum.inl k) : Fin 3 → F) l; rw [c4_sum_123]
    rcases fin3_eq_012 l with rfl | rfl | rfl <;>
      simp [SecAggScheme.W, SecAggScheme.XSet, SecAggScheme.X, SecAggScheme.YSet,
        SecAggScheme.Y, SecAggScheme.ZUser, SecAggScheme.Z, LinearSecAgg.toSecAggScheme, c4Corner2, c4C2_enc1, c4C2_enc2, c4C2_M, getK, finAdd, finSub] <;> abel
  · have hEq : U2 = ({0, 2, 3} : Finset (Fin 4)) := Finset.eq_of_subset_of_card_le hsub (by simpa using hU2)
    subst hEq
    refine ⟨fun p =>
      let X := p.1; let Y := p.2
      let s2 := (X ⟨0, by decide⟩ 2 + X ⟨2, by decide⟩ 2 + X ⟨3, by decide⟩ 2) - (Y ⟨2, by decide⟩ 0 - X ⟨3, by decide⟩ 5 + X ⟨0, by decide⟩ 4)
      let s0 := (X ⟨0, by decide⟩ 0 + X ⟨2, by decide⟩ 0 + X ⟨3, by decide⟩ 0) - Y ⟨0, by decide⟩ 0
      let s012 := (X ⟨0, by decide⟩ 0 + X ⟨2, by decide⟩ 0 + X ⟨3, by decide⟩ 0) +
                  (X ⟨0, by decide⟩ 1 + X ⟨2, by decide⟩ 1 + X ⟨3, by decide⟩ 1) +
                  (X ⟨0, by decide⟩ 2 + X ⟨2, by decide⟩ 2 + X ⟨3, by decide⟩ 2) + (Y ⟨3, by decide⟩ 0 - X ⟨2, by decide⟩ 3)
      ![s0, s012 - s0 - s2, s2], fun ω => ?_⟩
    funext l; change _ = ∑ k ∈ ({0, 2, 3} : Finset (Fin 4)), (ω (Sum.inl k) : Fin 3 → F) l; rw [c4_sum_023]
    rcases fin3_eq_012 l with rfl | rfl | rfl <;>
      simp [SecAggScheme.W, SecAggScheme.XSet, SecAggScheme.X, SecAggScheme.YSet,
        SecAggScheme.Y, SecAggScheme.ZUser, SecAggScheme.Z, LinearSecAgg.toSecAggScheme, c4Corner2, c4C2_enc1, c4C2_enc2, c4C2_M, getK, finAdd, finSub] <;> abel
  · have hEq : U2 = ({0, 1, 3} : Finset (Fin 4)) := Finset.eq_of_subset_of_card_le hsub (by simpa using hU2)
    subst hEq
    refine ⟨fun p =>
      let X := p.1; let Y := p.2
      let s0 := (X ⟨0, by decide⟩ 0 + X ⟨1, by decide⟩ 0 + X ⟨3, by decide⟩ 0) - (Y ⟨0, by decide⟩ 0 - X ⟨3, by decide⟩ 3)
      let s1 := (X ⟨0, by decide⟩ 1 + X ⟨1, by decide⟩ 1 + X ⟨3, by decide⟩ 1) - Y ⟨1, by decide⟩ 0
      let s012 := (X ⟨0, by decide⟩ 0 + X ⟨1, by decide⟩ 0 + X ⟨3, by decide⟩ 0) +
                  (X ⟨0, by decide⟩ 1 + X ⟨1, by decide⟩ 1 + X ⟨3, by decide⟩ 1) +
                  (X ⟨0, by decide⟩ 2 + X ⟨1, by decide⟩ 2 + X ⟨3, by decide⟩ 2) + (Y ⟨3, by decide⟩ 0 - X ⟨0, by decide⟩ 5 + X ⟨1, by decide⟩ 4)
      ![s0, s1, s012 - s0 - s1], fun ω => ?_⟩
    funext l; change _ = ∑ k ∈ ({0, 1, 3} : Finset (Fin 4)), (ω (Sum.inl k) : Fin 3 → F) l; rw [c4_sum_013]
    rcases fin3_eq_012 l with rfl | rfl | rfl <;>
      simp [SecAggScheme.W, SecAggScheme.XSet, SecAggScheme.X, SecAggScheme.YSet,
        SecAggScheme.Y, SecAggScheme.ZUser, SecAggScheme.Z, LinearSecAgg.toSecAggScheme, c4Corner2, c4C2_enc1, c4C2_enc2, c4C2_M, getK, finAdd, finSub] <;> abel

set_option maxHeartbeats 800000 in
lemma c4Corner2_keyShift :
    ∀ (U1 C : Finset (Fin 4)) (hU1 : 3 ≤ U1.card), C.card ≤ 0 →
      ∀ (Δw : Fin 4 → Fin 3 → F),
        (∀ k ∈ C, Δw k = 0) → (∀ l : Fin 3, ∑ k ∈ U1 \ C, Δw k l = 0) →
        ∃ (Δz : ∀ e : ↥C4.edges, Fin 6 → F),
          (∀ e, ¬ Disjoint e.1 C → Δz e = 0) ∧
          (∀ k : Fin 4, (c4Corner2 F).enc1 k (Δw k) (fun e => Δz e.1) = 0) ∧
          (∀ k : Fin 4, ∀ hk : k ∈ U1, (c4Corner2 F).enc2 U1 hU1 k hk (Δw k) (fun e => Δz e.1) = 0) := by
  intro U1 C hU1 hCT Δw _ hSum
  have hC : C = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hCT)
  subst hC
  simp only [Finset.sdiff_empty] at hSum
  -- Define `W k j` for `j : Fin 4` with `W k 3 := -(Δw k 0 + Δw k 1 + Δw k 2)`.
  -- From `X_k[0..2] = 0`, we want `M_k[j] = -W k j` for all `k, j`!
  -- Specifically:
  -- `b_k = M_k[k+2] = -W k (k+2)`
  -- `a_k = b_{k-1} + M_k[k+1] = -W (k-1) (k+1) - W k (k+1)`
  -- `u_k = a_k + b_k - M_{k+1}[k] = a_k + b_k + W (k+1) k`
  -- Check `M_k[k] = u_{k-1} - a_k - b_k - a_{k-1} = b_{k-1} + W k (k-1) - a_k - b_k`:
  -- Wait: `M_k[0]+M_k[1]+M_k[2]+M_k[3] = 0` ALWAYS, and `W k 0 + W k 1 + W k 2 + W k 3 = 0` ALWAYS,
  -- so once `M_k[k+1] = -W k (k+1)`, `M_k[k+2] = -W k (k+2)`, `M_k[k+3] = -W k (k+3)`,
  -- we AUTOMATICALLY get `M_k[k] = -W k k`!!
  -- And from `X_k[3..5] = 0`: `s_k = -b_{k-1}`, `t_k = -b_{k+1}`, `r_k = t_{k+1}`!
  -- Let's check `Y_k^A = 0`! Because `y_j = u_{j-1} - u_j = ∑_k M_k[j] = -∑_k W k j`,
  -- for `A = [4]`, `y_j = 0`!
  -- For `A = \ {d}`: `∑_{k ∈ A} W k j = 0`, so `y_j = -W d j = M_d[j]`!
  -- Then `Y_{d+1} = y_{d+1} - a_d - r_{d+1} = (a_d - b_{d-1}) - a_d - (-b_{d+3}) = 0`!
  -- `Y_{d+2} = y_{d+2} + s_{d+1} = b_d + (-b_d) = 0`!
  -- `Y_{d+3} = y_{d+3} - (a_{d-1} + b_{d-1} - u_{d-1}) = M_d[d+3] - M_d[d+3] = 0`!
  -- ONE SINGLE FORMULA WORKS FOR ALL 5 SETS `A` SIMULTANEOUSLY!!
  let W (k j : Fin 4) : F := match j with
    | ⟨0, _⟩ => Δw k 0 | ⟨1, _⟩ => Δw k 1 | ⟨2, _⟩ => Δw k 2
    | ⟨3, _⟩ => -(Δw k 0 + Δw k 1 + Δw k 2)
  let b (k : Fin 4) : F := -W k (finAdd k 2)
  let a (k : Fin 4) : F := b (finSub k 1) - W k (finAdd k 1)
  let u (k : Fin 4) : F := a k + b k + W (finAdd k 1) k
  let s (k : Fin 4) : F := -b (finSub k 1)
  let t (k : Fin 4) : F := -b (finAdd k 1)
  let r (k : Fin 4) : F := t (finAdd k 1)
  let v (k : Fin 4) : Fin 6 → F := ![u k, a k, b k, s k, t k, r k]
  let Δz := mkC4Z (v 0) (v 1) (v 2) (v 3)
  refine ⟨Δz, fun e hnd => absurd (Finset.disjoint_empty_right _) hnd, fun k => ?_, fun k hk => ?_⟩
  · funext l; fin_cases k <;> fin_cases l <;>
      simp [c4Corner2, c4C2_enc1, c4C2_M, getK, Δz, mkC4Z_0, mkC4Z_1, mkC4Z_2, mkC4Z_3,
        v, u, a, b, s, t, r, W, finAdd, finSub] <;> abel
  · rcases c4_survivor_cases U1 hU1 with rfl | rfl | rfl | rfl | rfl
    · have hs0 := hSum 0; have hs1 := hSum 1; have hs2 := hSum 2
      simp only [Fin.sum_univ_four] at hs0 hs1 hs2
      have h30 : Δw 3 0 = -(Δw 0 0 + Δw 1 0 + Δw 2 0) := by linear_combination hs0
      have h31 : Δw 3 1 = -(Δw 0 1 + Δw 1 1 + Δw 2 1) := by linear_combination hs1
      have h32 : Δw 3 2 = -(Δw 0 2 + Δw 1 2 + Δw 2 2) := by linear_combination hs2
      funext l; fin_cases k <;> fin_cases l <;>
        simp [c4Corner2, c4C2_enc2, getK, Δz, mkC4Z_0, mkC4Z_1, mkC4Z_2, mkC4Z_3,
          v, u, a, b, s, t, r, W, finAdd, finSub, h30, h31, h32] <;> abel
    · have hs0 := hSum 0; have hs1 := hSum 1; have hs2 := hSum 2
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        Fin.reduceEq, or_self, not_false_eq_true] at hs0 hs1 hs2
      have h20 : Δw 2 0 = -(Δw 0 0 + Δw 1 0) := by linear_combination hs0
      have h21 : Δw 2 1 = -(Δw 0 1 + Δw 1 1) := by linear_combination hs1
      have h22 : Δw 2 2 = -(Δw 0 2 + Δw 1 2) := by linear_combination hs2
      funext l; fin_cases k <;> try (exfalso; revert hk; decide)
      all_goals fin_cases l <;>
        simp [c4Corner2, c4C2_enc2, getK, Δz, mkC4Z_0, mkC4Z_1, mkC4Z_2, mkC4Z_3,
          v, u, a, b, s, t, r, W, finAdd, finSub, h20, h21, h22] <;> abel
    · have hs0 := hSum 0; have hs1 := hSum 1; have hs2 := hSum 2
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        Fin.reduceEq, or_self, not_false_eq_true] at hs0 hs1 hs2
      have h30 : Δw 3 0 = -(Δw 1 0 + Δw 2 0) := by linear_combination hs0
      have h31 : Δw 3 1 = -(Δw 1 1 + Δw 2 1) := by linear_combination hs1
      have h32 : Δw 3 2 = -(Δw 1 2 + Δw 2 2) := by linear_combination hs2
      funext l; fin_cases k <;> try (exfalso; revert hk; decide)
      all_goals fin_cases l <;>
        simp [c4Corner2, c4C2_enc2, getK, Δz, mkC4Z_0, mkC4Z_1, mkC4Z_2, mkC4Z_3,
          v, u, a, b, s, t, r, W, finAdd, finSub, h30, h31, h32] <;> abel
    · have hs0 := hSum 0; have hs1 := hSum 1; have hs2 := hSum 2
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        Fin.reduceEq, or_self, not_false_eq_true] at hs0 hs1 hs2
      have h30 : Δw 3 0 = -(Δw 0 0 + Δw 2 0) := by linear_combination hs0
      have h31 : Δw 3 1 = -(Δw 0 1 + Δw 2 1) := by linear_combination hs1
      have h32 : Δw 3 2 = -(Δw 0 2 + Δw 2 2) := by linear_combination hs2
      funext l; fin_cases k <;> try (exfalso; revert hk; decide)
      all_goals fin_cases l <;>
        simp [c4Corner2, c4C2_enc2, getK, Δz, mkC4Z_0, mkC4Z_1, mkC4Z_2, mkC4Z_3,
          v, u, a, b, s, t, r, W, finAdd, finSub, h30, h31, h32] <;> abel
    · have hs0 := hSum 0; have hs1 := hSum 1; have hs2 := hSum 2
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        Fin.reduceEq, or_self, not_false_eq_true] at hs0 hs1 hs2
      have h30 : Δw 3 0 = -(Δw 0 0 + Δw 1 0) := by linear_combination hs0
      have h31 : Δw 3 1 = -(Δw 0 1 + Δw 1 1) := by linear_combination hs1
      have h32 : Δw 3 2 = -(Δw 0 2 + Δw 1 2) := by linear_combination hs2
      funext l; fin_cases k <;> try (exfalso; revert hk; decide)
      all_goals fin_cases l <;>
        simp [c4Corner2, c4C2_enc2, getK, Δz, mkC4Z_0, mkC4Z_1, mkC4Z_2, mkC4Z_3,
          v, u, a, b, s, t, r, W, finAdd, finSub, h30, h31, h32] <;> abel

lemma c4Corner2_achieves :
    (c4Corner2 F).toSecAggScheme.AchievesCommonRates 2 (1 / 3 : ℝ) 2 := by
  apply (c4Corner2 F).achievesRates_of_valid
    ⟨(c4Corner2 F).isDecodable_of_decoder (c4Corner2_dec F),
     (c4Corner2 F).isSecure_of_keyShift (c4Corner2_keyShift F)⟩
  · intro _; dsimp [c4Corner2]; norm_num
  · intro _ _ _ _; dsimp [c4Corner2]; norm_num
  · intro _; dsimp [c4Corner2]; norm_num

end C4Corner2

/-! ### 4. Theorem 7 (`thm:c4-exact`): Exact 2D Region, `R_1 = 1` 3D Face, and Global Minimum `R_Z = 5/4` -/

section Theorem7

/-- **Theorem 7 (`thm:c4-exact`):**
    For the 4-cycle `C_4` at `(K, U, T) = (4, 3, 0)`:
    1. Exact non-rectangular 2D communication capacity region:
       `CommCapacityRegion C_4 3 0 = {(R1, R2) | R1 ≥ 1 ∧ R2 ≥ 1/3 ∧ R1 + 3 R2 ≥ 3}`.
    2. Exact `R_1 = 1` 3D cross-section of `JointCommonCapacityRegion C_4 3 0`:
       `{(R2, RZ) | R2 ≥ 2/3 ∧ RZ ≥ 5/4 ∧ RZ + R2 ≥ 2}`,
       global minimum key rate `∀ (R1, R2, RZ) ∈ JointCommonCapacityRegion C_4 3 0, RZ ≥ 5/4`
       (attained at `(1, 3/4, 5/4)`), and `4 RZ + 11 R2 ≥ 11` throughout `JointCommonCapacityRegion`. -/
theorem thm_c4_exact :
    (CommCapacityRegion C4 3 0 =
      {p : ℝ × ℝ | 1 ≤ p.1 ∧ 1 / 3 ≤ p.2 ∧ 3 ≤ p.1 + 3 * p.2}) ∧
    ({q : ℝ × ℝ | ((1 : ℝ), q.1, q.2) ∈ JointCommonCapacityRegion C4 3 0} =
      {q : ℝ × ℝ | 2 / 3 ≤ q.1 ∧ 5 / 4 ≤ q.2 ∧ 2 ≤ q.2 + q.1}) ∧
    (∀ p ∈ JointCommonCapacityRegion C4 3 0, 5 / 4 ≤ p.2.2 ∧ 11 ≤ 4 * p.2.2 + 11 * p.2.1) ∧
    ((1 : ℝ), (3 / 4 : ℝ), (5 / 4 : ℝ)) ∈ JointCommonCapacityRegion C4 3 0 := by
  -- Closed-set converse helpers:
  have h2d_sub : CommCapacityRegion C4 3 0 ⊆
      {p : ℝ × ℝ | 1 ≤ p.1 ∧ 1 / 3 ≤ p.2 ∧ 3 ≤ p.1 + 3 * p.2} := by
    have hclosed : IsClosed {p : ℝ × ℝ | 1 ≤ p.1 ∧ 1 / 3 ≤ p.2 ∧ 3 ≤ p.1 + 3 * p.2} :=
      (isClosed_le continuous_const continuous_fst).inter
        ((isClosed_le continuous_const continuous_snd).inter
          (isClosed_le continuous_const (continuous_fst.add (continuous_const.mul continuous_snd))))
    refine closure_minimal ?_ hclosed
    rintro ⟨R1, R2⟩ ⟨sch, Re, hach⟩
    have hprem := sch.lem_prelim_universal_bounds hach (by omega) (by omega) (by omega)
    have hcyc := (thm_separator_cycle_corollaries 4 (by omega) sch hach).1.1
    refine ⟨hprem.1, ?_, by linarith⟩
    simpa using hprem.2.1
  have h3d_conv : ∀ p ∈ JointCommonCapacityRegion C4 3 0,
      1 ≤ p.1 ∧ 1 / 3 ≤ p.2.1 ∧ 3 ≤ p.1 + 3 * p.2.1 ∧
      2 ≤ p.2.2 + p.2.1 ∧ 11 ≤ 4 * p.2.2 + 11 * p.2.1 ∧ 5 / 4 ≤ p.2.2 := by
    have hclosed : IsClosed {p : ℝ × ℝ × ℝ |
        1 ≤ p.1 ∧ 1 / 3 ≤ p.2.1 ∧ 3 ≤ p.1 + 3 * p.2.1 ∧
        2 ≤ p.2.2 + p.2.1 ∧ 11 ≤ 4 * p.2.2 + 11 * p.2.1 ∧ 5 / 4 ≤ p.2.2} :=
      (isClosed_le continuous_const continuous_fst).inter
        ((isClosed_le continuous_const (continuous_fst.comp continuous_snd)).inter
          ((isClosed_le continuous_const (continuous_fst.add (continuous_const.mul (continuous_fst.comp continuous_snd)))).inter
            ((isClosed_le continuous_const ((continuous_snd.comp continuous_snd).add (continuous_fst.comp continuous_snd))).inter
              ((isClosed_le continuous_const ((continuous_const.mul (continuous_snd.comp continuous_snd)).add
                (continuous_const.mul (continuous_fst.comp continuous_snd)))).inter
                (isClosed_le continuous_const (continuous_snd.comp continuous_snd))))))
    refine closure_minimal ?_ hclosed
    rintro ⟨R1, R2, RZ⟩ ⟨sch, hach⟩
    have hprem := sch.lem_prelim_universal_bounds hach (by omega) (by omega) (by omega)
    have hcyc := thm_separator_cycle_corollaries 4 (by omega) sch hach
    have hsum_RZ : ∑ _e : ↥C4.edges, RZ = 4 * RZ := by
      rw [Finset.sum_const, Finset.card_univ, c4_edges_card, nsmul_eq_mul]; ring
    have he0 := hcyc.1.2 (c4Edge 0)
    have h18 := hcyc.2.1; rw [hsum_RZ] at h18; norm_num at h18
    have h19 := hcyc.2.2; rw [hsum_RZ] at h19; norm_num at h19
    refine ⟨hprem.1, by simpa using hprem.2.1, by linarith [hcyc.1.1], by linarith, by linarith, by linarith⟩
  -- Time-sharing between Corner 1 and Corner 2 (for 2D):
  have hts_2d : ∀ (a b : ℕ), 0 < a + b →
      ((a + 2 * b : ℝ) / (a + b : ℝ), (2 * a + b : ℝ) / (3 * (a + b : ℝ))) ∈ AchievableComm C4 3 0 := by
    intro a b hab
    have habL : 0 < a * (c4Corner1 (ZMod 2)).L + b * (c4Corner2 (ZMod 2)).L := by
      dsimp [c4Corner1, c4Corner2]; omega
    let S := LinearSecAgg.timeShare (c4Corner1 (ZMod 2)) (c4Corner2 (ZMod 2)) a b habL
    have hval : S.toSecAggScheme.IsValid :=
      ⟨LinearSecAgg.timeShare_isDecodable _ _ a b habL (c4Corner1_dec (ZMod 2)) (c4Corner2_dec (ZMod 2)),
       LinearSecAgg.timeShare_isSecure _ _ a b habL (c4Corner1_keyShift (ZMod 2)) (c4Corner2_keyShift (ZMod 2))⟩
    have habR : (0 : ℝ) < (a : ℝ) + (b : ℝ) := by exact_mod_cast hab
    refine ⟨S.toSecAggScheme, fun _ => 2, S.achievesRates_of_valid hval ?_ ?_ ?_⟩
    · intro k; dsimp [S, LinearSecAgg.timeShare, c4Corner1, c4Corner2]
      push_cast; field_simp [ne_of_gt habR]; linarith
    · intro _ _ _ _; dsimp [S, LinearSecAgg.timeShare, c4Corner1, c4Corner2]
      push_cast; field_simp [ne_of_gt habR]; linarith
    · intro e; dsimp [S, LinearSecAgg.timeShare, c4Corner1, c4Corner2]
      push_cast; rw [div_le_iff₀ (by linarith)]; linarith
  -- Time-sharing between Corner 1 and Corner 1' (for `R_1 = 1` 3D face):
  have hts_3d : ∀ (a b : ℕ), 0 < 3 * a + 4 * b →
      ((1 : ℝ), (2 * a + 3 * b : ℝ) / (3 * a + 4 * b : ℝ), (4 * a + 5 * b : ℝ) / (3 * a + 4 * b : ℝ)) ∈
        AchievableCommon C4 3 0 := by
    intro a b hab
    have habL : 0 < a * (c4Corner1 (ZMod 2)).L + b * (c4Corner1Prime (ZMod 2)).L := by
      dsimp [c4Corner1, c4Corner1Prime]; omega
    let S := LinearSecAgg.timeShare (c4Corner1 (ZMod 2)) (c4Corner1Prime (ZMod 2)) a b habL
    have hval : S.toSecAggScheme.IsValid :=
      ⟨LinearSecAgg.timeShare_isDecodable _ _ a b habL (c4Corner1_dec (ZMod 2)) (c4Corner1Prime_dec (ZMod 2)),
       LinearSecAgg.timeShare_isSecure _ _ a b habL (c4Corner1_keyShift (ZMod 2)) (c4Corner1Prime_keyShift (ZMod 2))⟩
    have habR : (0 : ℝ) < 3 * (a : ℝ) + 4 * (b : ℝ) := by exact_mod_cast hab
    refine ⟨S.toSecAggScheme, S.achievesRates_of_valid hval ?_ ?_ ?_⟩
    · intro k; dsimp [S, LinearSecAgg.timeShare, c4Corner1, c4Corner1Prime]
      push_cast; rw [div_self (by linarith)]
    · intro _ _ _ _; dsimp [S, LinearSecAgg.timeShare, c4Corner1, c4Corner1Prime]
      push_cast; exact le_of_eq (by ring)
    · intro e; dsimp [S, LinearSecAgg.timeShare, c4Corner1, c4Corner1Prime]
      push_cast; exact le_of_eq (by ring)
  -- Part 1: 2D achievability via rational approximation of `λ ∈ [0, 1]`:
  have h2d_sup : {p : ℝ × ℝ | 1 ≤ p.1 ∧ 1 / 3 ≤ p.2 ∧ 3 ≤ p.1 + 3 * p.2} ⊆ CommCapacityRegion C4 3 0 := by
    rintro ⟨R1, R2⟩ ⟨hR1, hR2, hsum⟩
    -- Project onto the segment `{(1 + t, (2 - t)/3) : t ∈ [0, 1]}` with `t := min (R1 - 1) 1`:
    let t : ℝ := min (R1 - 1) 1
    have ht0 : 0 ≤ t := le_min (by linarith) (by norm_num)
    have ht1 : t ≤ 1 := min_le_right _ _
    have hR1_ge : 1 + t ≤ R1 := by dsimp [t]; linarith [min_le_left (R1 - 1) 1]
    have hR2_ge : (2 - t) / 3 ≤ R2 := by
      dsimp [t]
      rcases le_total (R1 - 1) 1 with hle | hge
      · rw [min_eq_left hle]; linarith
      · rw [min_eq_right hge]; linarith
    rw [CommCapacityRegion, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    have hNpos : 0 < N := by
      by_contra h0; push Not at h0
      have hN0 : N = 0 := by omega
      rw [hN0, Nat.cast_zero] at hN; exact absurd hN (not_lt.mpr (div_nonneg zero_le_one (le_of_lt hε)))
    let b : ℕ := Nat.floor (t * (N : ℝ))
    have hb_le : b ≤ N := by
      have h1 : (b : ℝ) ≤ t * (N : ℝ) := Nat.floor_le (mul_nonneg ht0 (Nat.cast_nonneg N))
      have h2 : t * (N : ℝ) ≤ (N : ℝ) := by nlinarith
      exact_mod_cast (h1.trans h2)
    let a : ℕ := N - b
    have hab_eq : a + b = N := Nat.sub_add_cancel hb_le
    have hab_pos : 0 < a + b := by omega
    have hts := hts_2d a b hab_pos
    have hNposR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
    have hbN_sub : |(b : ℝ) / (N : ℝ) - t| < ε := by
      have hfl1 : (b : ℝ) ≤ t * (N : ℝ) := Nat.floor_le (mul_nonneg ht0 (Nat.cast_nonneg N))
      have hfl2 : t * (N : ℝ) < (b : ℝ) + 1 := Nat.lt_floor_add_one _
      have hdiff1 : (b : ℝ) / (N : ℝ) - t ≤ 0 := by rw [sub_nonpos, div_le_iff₀ hNposR]; exact hfl1
      have hdiff2 : t - (b : ℝ) / (N : ℝ) < 1 / (N : ℝ) := by
        rw [lt_div_iff₀ hNposR, sub_mul, div_mul_cancel₀ _ (ne_of_gt hNposR)]; linarith
      have h1N : 1 / (N : ℝ) < ε := by
        rw [div_lt_iff₀ hNposR]; have := (div_lt_iff₀ hε).mp hN; linarith
      rw [abs_of_nonpos hdiff1]; linarith
    -- Shift upward to `(max R1 ((a + 2*b)/(a+b)), max R2 ((2*a + b)/(3*(a+b))))`:
    let r1' := (a + 2 * b : ℝ) / (a + b : ℝ)
    let r2' := (2 * a + b : ℝ) / (3 * (a + b : ℝ))
    refine ⟨(max R1 r1', max R2 r2'), achievableComm_mono hts (le_max_right _ _) (le_max_right _ _), ?_⟩
    have hr1'_eq : r1' = 1 + (b : ℝ) / (N : ℝ) := by
      have habR : (a : ℝ) + (b : ℝ) = (N : ℝ) := by exact_mod_cast hab_eq
      dsimp only [r1']; rw [habR]; field_simp [ne_of_gt hNposR]; linarith
    have hr2'_eq : r2' = (2 - (b : ℝ) / (N : ℝ)) / 3 := by
      have habR : (a : ℝ) + (b : ℝ) = (N : ℝ) := by exact_mod_cast hab_eq
      dsimp only [r2']; rw [habR]; field_simp [ne_of_gt hNposR]; linarith
    have hd1 : |R1 - max R1 r1'| < ε := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (le_max_left _ _))]
      rcases max_cases R1 r1' with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h, sub_self]; exact hε
      · rw [h, hr1'_eq]; linarith [(abs_lt.mp hbN_sub).2]
    have hd2 : |R2 - max R2 r2'| < ε := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (le_max_left _ _))]
      rcases max_cases R2 r2' with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h, sub_self]; exact hε
      · rw [h, hr2'_eq]; linarith [(abs_lt.mp hbN_sub).1]
    rw [Prod.dist_eq]
    exact max_lt (by simpa [Real.dist_eq] using hd1) (by simpa [Real.dist_eq] using hd2)
  -- Part 2: `R_1 = 1` 3D face achievability via rational approximation of `s ∈ [0, 1]`:
  have h3d_face_eq : {q : ℝ × ℝ | ((1 : ℝ), q.1, q.2) ∈ JointCommonCapacityRegion C4 3 0} =
      {q : ℝ × ℝ | 2 / 3 ≤ q.1 ∧ 5 / 4 ≤ q.2 ∧ 2 ≤ q.2 + q.1} := by
    ext ⟨R2, RZ⟩
    constructor
    · intro hmem
      have hc := h3d_conv (1, R2, RZ) hmem
      exact ⟨by linarith [hc.2.2.1], hc.2.2.2.2.2, hc.2.2.2.1⟩
    · rintro ⟨hR2, hRZ, hsum⟩
      -- Project onto segment `{(2/3 + s/12, 4/3 - s/12) : s ∈ [0, 1]}` with `s := min (12*(R2 - 2/3)) 1`:
      let s : ℝ := min (12 * (R2 - 2 / 3)) 1
      have hs0 : 0 ≤ s := le_min (by linarith) (by norm_num)
      have hs1 : s ≤ 1 := min_le_right _ _
      have hR2_ge : 2 / 3 + s / 12 ≤ R2 := by dsimp [s]; linarith [min_le_left (12 * (R2 - 2 / 3)) 1]
      have hRZ_ge : 4 / 3 - s / 12 ≤ RZ := by
        dsimp [s]
        rcases le_total (12 * (R2 - 2 / 3)) 1 with hle | hge
        · rw [min_eq_left hle]; linarith
        · rw [min_eq_right hge]; linarith
      rw [Set.mem_setOf_eq, JointCommonCapacityRegion, Metric.mem_closure_iff]
      intro ε hε
      -- Note: with `a = 4 * (N - k)` and `b = 3 * k`, `3 * a + 4 * b = 12 * N`!
      -- Then `(2*a + 3*b)/(3*a + 4*b) = (8*N + k)/(12*N) = 2/3 + (k/N)/12`
      -- and `(4*a + 5*b)/(3*a + 4*b) = (16*N - k)/(12*N) = 4/3 - (k/N)/12`!!
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      have hNpos : 0 < N := by
        by_contra h0; push Not at h0
        have hN0 : N = 0 := by omega
        rw [hN0, Nat.cast_zero] at hN; exact absurd hN (not_lt.mpr (div_nonneg zero_le_one (le_of_lt hε)))
      let k : ℕ := Nat.floor (s * (N : ℝ))
      have hk_le : k ≤ N := by
        have h1 : (k : ℝ) ≤ s * (N : ℝ) := Nat.floor_le (mul_nonneg hs0 (Nat.cast_nonneg N))
        have h2 : s * (N : ℝ) ≤ (N : ℝ) := by nlinarith
        exact_mod_cast (h1.trans h2)
      let a : ℕ := 4 * (N - k)
      let b : ℕ := 3 * k
      have hab_eq : 3 * a + 4 * b = 12 * N := by dsimp [a, b]; omega
      have hab_pos : 0 < 3 * a + 4 * b := by omega
      have hts := hts_3d a b hab_pos
      have hNposR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
      have hkN_sub : |(k : ℝ) / (N : ℝ) - s| < ε := by
        have hfl1 : (k : ℝ) ≤ s * (N : ℝ) := Nat.floor_le (mul_nonneg hs0 (Nat.cast_nonneg N))
        have hfl2 : s * (N : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
        have hdiff1 : (k : ℝ) / (N : ℝ) - s ≤ 0 := by rw [sub_nonpos, div_le_iff₀ hNposR]; exact hfl1
        have hdiff2 : s - (k : ℝ) / (N : ℝ) < 1 / (N : ℝ) := by
          rw [lt_div_iff₀ hNposR, sub_mul, div_mul_cancel₀ _ (ne_of_gt hNposR)]; linarith
        have h1N : 1 / (N : ℝ) < ε := by
          rw [div_lt_iff₀ hNposR]; have := (div_lt_iff₀ hε).mp hN; linarith
        rw [abs_of_nonpos hdiff1]; linarith
      let r2' := (2 * a + 3 * b : ℝ) / (3 * a + 4 * b : ℝ)
      let rZ' := (4 * a + 5 * b : ℝ) / (3 * a + 4 * b : ℝ)
      refine ⟨(1, max R2 r2', max RZ rZ'), achievableCommon_mono hts le_rfl (le_max_right _ _) (le_max_right _ _), ?_⟩
      have hr2'_eq : r2' = 2 / 3 + ((k : ℝ) / (N : ℝ)) / 12 := by
        have h1 : (a : ℝ) = 4 * ((N : ℝ) - (k : ℝ)) := by dsimp [a]; rw [Nat.cast_mul, Nat.cast_sub hk_le]; norm_num
        have h2 : (b : ℝ) = 3 * (k : ℝ) := by dsimp [b]; push_cast; rfl
        dsimp only [r2']; rw [h1, h2]; field_simp [ne_of_gt hNposR]; ring
      have hrZ'_eq : rZ' = 4 / 3 - ((k : ℝ) / (N : ℝ)) / 12 := by
        have h1 : (a : ℝ) = 4 * ((N : ℝ) - (k : ℝ)) := by dsimp [a]; rw [Nat.cast_mul, Nat.cast_sub hk_le]; norm_num
        have h2 : (b : ℝ) = 3 * (k : ℝ) := by dsimp [b]; push_cast; rfl
        dsimp only [rZ']; rw [h1, h2]; field_simp [ne_of_gt hNposR]; ring
      have hd2 : |R2 - max R2 r2'| < ε := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (le_max_left _ _))]
        rcases max_cases R2 r2' with ⟨h, _⟩ | ⟨h, _⟩
        · rw [h, sub_self]; exact hε
        · rw [h, hr2'_eq]; linarith [(abs_lt.mp hkN_sub).2]
      have hdZ : |RZ - max RZ rZ'| < ε := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (le_max_left _ _))]
        rcases max_cases RZ rZ' with ⟨h, _⟩ | ⟨h, _⟩
        · rw [h, sub_self]; exact hε
        · rw [h, hrZ'_eq]; linarith [(abs_lt.mp hkN_sub).1]
      rw [Prod.dist_eq, Prod.dist_eq]
      exact max_lt (by simpa [Real.dist_eq] using hε) (max_lt (by simpa [Real.dist_eq] using hd2) (by simpa [Real.dist_eq] using hdZ))
  refine ⟨Set.Subset.antisymm h2d_sub h2d_sup, h3d_face_eq,
    fun p hp => ⟨(h3d_conv p hp).2.2.2.2.2, (h3d_conv p hp).2.2.2.2.1⟩, ?_⟩
  exact subset_closure ⟨(c4Corner1Prime (ZMod 2)).toSecAggScheme, c4Corner1Prime_achieves (ZMod 2)⟩

end Theorem7

end InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacity
