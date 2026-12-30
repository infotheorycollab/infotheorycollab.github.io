import InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport.Sdpi
import InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport.MartingaleSdpi

/-!
# Frontier States, Heights, and the Bounded-Skip Profile Bound

Combinatorial vocabulary shared by the peeling proofs: frontier states `(A, B, I)`, gate heights, parents, the
ancestor invariant and its preservation under a peel, and the finite dynamic program for the profile bound
`L_D` of Theorem 5(2) with its exact values at `D = 1, 2, 3`.
-/

open scoped BigOperators
open InfoTheory
open InfoTheory.Problems.VonNeumannNoisyCircuitThreshold

namespace InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport

/-! ## Frontier States, Ancestor Relation, and Invariant `ℐ` -/

/-- A frontier state `σ = (A, B, I)` in a `G`-gate, `n`-input circuit:
- `A` = half-noised gates (`Ŵ_v`),
- `B` = fully noised gates (`W_v`),
- `I` = primary inputs (`X_i`). -/
structure FrontierState (n G : ℕ) where
  A : Finset (Fin G)
  B : Finset (Fin G)
  I : Finset (Fin n)

/-- Direct parent edge on gates `Fin G`: `g₁` is a direct parent of `g₂`. -/
def IsDirectGateParent {n K G : ℕ} (C : BoolCircuit n K G) (g₁ g₂ : Fin G) : Prop :=
  ∃ j : Fin K, (C.inputs g₂ j).1 = n + g₁.1

/-- Proper ancestor relation on gates `Fin G` (transitive closure of `IsDirectGateParent`). -/
def ProperAnc {n K G : ℕ} (C : BoolCircuit n K G) : Fin G → Fin G → Prop :=
  Relation.TransGen (IsDirectGateParent C)

/-- Gate height helper `gateHeight C g := wireHeight C (n + g.1)`. -/
def gateHeight {n K G : ℕ} (C : BoolCircuit n K G) (g : Fin G) : ℕ :=
  wireHeight C (n + g.1) (by omega)

lemma gateHeight_pos {n K G : ℕ} (C : BoolCircuit n K G) (g : Fin G) :
    1 ≤ gateHeight C g := by
  unfold gateHeight; rw [wireHeight_gate]; omega

lemma gateHeight_lt_of_directParent {n K G : ℕ} (C : BoolCircuit n K G) {g₁ g₂ : Fin G}
    (h : IsDirectGateParent C g₁ g₂) : gateHeight C g₁ < gateHeight C g₂ := by
  obtain ⟨j, hj⟩ := h
  have hlt := wireHeight_input_lt C g₂ j
  unfold gateHeight
  have hcast : wireHeight C (C.inputs g₂ j).1 (by have := (C.inputs g₂ j).2; omega) =
      wireHeight C (n + g₁.1) (by omega) := by
    congr 1
  linarith

lemma gateHeight_lt_of_properAnc {n K G : ℕ} (C : BoolCircuit n K G) {g₁ g₂ : Fin G}
    (h : ProperAnc C g₁ g₂) : gateHeight C g₁ < gateHeight C g₂ := by
  induction h with
  | single h1 => exact gateHeight_lt_of_directParent C h1
  | tail _ hstep ih => exact lt_trans ih (gateHeight_lt_of_directParent C hstep)

/-- Gate parents of `v : Fin G` as a `Finset (Fin G)`. -/
def gateParents {n K G : ℕ} (C : BoolCircuit n K G) (v : Fin G) : Finset (Fin G) :=
  Finset.univ.filter (fun g : Fin G => ∃ j : Fin K, (C.inputs v j).1 = n + g.1)

/-- Primary-input parents of `v : Fin G` as a `Finset (Fin n)`. -/
def primParents {n K G : ℕ} (C : BoolCircuit n K G) (v : Fin G) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => ∃ j : Fin K, (C.inputs v j).1 = i.1)

/-- Selected gate parents of `v` for a subset `S : Finset (Fin K)` of input coordinates. -/
def gateParentsOn {n K G : ℕ} (C : BoolCircuit n K G) (v : Fin G) (S : Finset (Fin K)) :
    Finset (Fin G) :=
  Finset.univ.filter (fun g : Fin G => ∃ j ∈ S, (C.inputs v j).1 = n + g.1)

/-- Selected primary-input parents of `v` for a subset `S : Finset (Fin K)` of input coordinates. -/
def primParentsOn {n K G : ℕ} (C : BoolCircuit n K G) (v : Fin G) (S : Finset (Fin K)) :
    Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => ∃ j ∈ S, (C.inputs v j).1 = i.1)

lemma card_gateParentsOn_add_primParentsOn_le {n K G : ℕ} (C : BoolCircuit n K G)
    (v : Fin G) (S : Finset (Fin K)) :
    (gateParentsOn C v S).card + (primParentsOn C v S).card ≤ S.card := by
  -- Map each `g ∈ gateParentsOn` to `n + g.1`, each `i ∈ primParentsOn` to `i.1`; their union is a subset of `S.image (fun j => (C.inputs v j).1)`.
  let fG : Fin G → ℕ := fun g => n + g.1
  let fP : Fin n → ℕ := fun i => i.1
  have hinjG : Function.Injective fG := fun a b h => Fin.ext (by dsimp [fG] at h; omega)
  have hinjP : Function.Injective fP := fun a b h => Fin.ext h
  have hdisj : Disjoint ((gateParentsOn C v S).image fG) ((primParentsOn C v S).image fP) := by
    rw [Finset.disjoint_left]; intro w h1 h2
    rw [Finset.mem_image] at h1 h2
    obtain ⟨g, _, rfl⟩ := h1; obtain ⟨i, _, hi⟩ := h2
    dsimp [fG, fP] at hi; omega
  have hsub : (gateParentsOn C v S).image fG ∪ (primParentsOn C v S).image fP ⊆
      S.image (fun j => (C.inputs v j).1) := by
    intro w hw
    rcases Finset.mem_union.mp hw with h1 | h2
    · rw [Finset.mem_image] at h1; obtain ⟨g, hg, rfl⟩ := h1
      rw [gateParentsOn, Finset.mem_filter] at hg; obtain ⟨j, hj, hEq⟩ := hg.2
      exact Finset.mem_image.mpr ⟨j, hj, hEq⟩
    · rw [Finset.mem_image] at h2; obtain ⟨i, hi, rfl⟩ := h2
      rw [primParentsOn, Finset.mem_filter] at hi; obtain ⟨j, hj, hEq⟩ := hi.2
      exact Finset.mem_image.mpr ⟨j, hj, hEq⟩
  calc (gateParentsOn C v S).card + (primParentsOn C v S).card
      = ((gateParentsOn C v S).image fG).card + ((primParentsOn C v S).image fP).card := by
        rw [Finset.card_image_of_injective _ hinjG, Finset.card_image_of_injective _ hinjP]
    _ = ((gateParentsOn C v S).image fG ∪ (primParentsOn C v S).image fP).card :=
        (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ (S.image (fun j => (C.inputs v j).1)).card := Finset.card_le_card hsub
    _ ≤ S.card := Finset.card_image_le

lemma card_gateParents_add_primParents_le {n K G : ℕ} (C : BoolCircuit n K G) (v : Fin G) :
    (gateParents C v).card + (primParents C v).card ≤ K := by
  have h1 : gateParents C v = gateParentsOn C v Finset.univ := by ext g; simp [gateParents, gateParentsOn]
  have h2 : primParents C v = primParentsOn C v Finset.univ := by ext i; simp [primParents, primParentsOn]
  rw [h1, h2]
  simpa using card_gateParentsOn_add_primParentsOn_le C v Finset.univ

/-- **Invariant `ℐ(A, B)`**: (i) `A` and `B` are disjoint, and (ii) no `a ∈ A` has any proper
descendant in `A ∪ B`. -/
def FrontierInv {n K G : ℕ} (C : BoolCircuit n K G) (σ : FrontierState n G) : Prop :=
  Disjoint σ.A σ.B ∧ ∀ a ∈ σ.A, ∀ b ∈ σ.A ∪ σ.B, ¬ ProperAnc C a b

/-- Maximum height bound `≤ H` on all gates in `σ.A ∪ σ.B`. -/
def HeightLe {n K G : ℕ} (C : BoolCircuit n K G) (H : ℕ) (σ : FrontierState n G) : Prop :=
  ∀ g ∈ σ.A ∪ σ.B, gateHeight C g ≤ H

lemma frontierInv_peel_B {n K G : ℕ} (C : BoolCircuit n K G) {σ : FrontierState n G} {H : ℕ}
    {v : Fin G} (hI : FrontierInv C σ) (hH : HeightLe C H σ) (hvB : v ∈ σ.B) (hvH : gateHeight C v = H) :
    FrontierInv C ⟨σ.A, σ.B.erase v, σ.I⟩ ∧
    HeightLe C H ⟨σ.A, σ.B.erase v, σ.I⟩ ∧
    FrontierInv C ⟨insert v σ.A, σ.B.erase v, σ.I⟩ ∧
    HeightLe C H ⟨insert v σ.A, σ.B.erase v, σ.I⟩ := by
  have hv_notA : v ∉ σ.A := Finset.disjoint_right.mp hI.1 hvB
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨Finset.disjoint_of_subset_right (Finset.erase_subset v σ.B) hI.1, fun a ha b hb => ?_⟩
    exact hI.2 a ha b (by
      rcases Finset.mem_union.mp hb with hbA | hbB
      · exact Finset.mem_union_left _ hbA
      · exact Finset.mem_union_right _ (Finset.mem_of_mem_erase hbB))
  · intro g hg; apply hH g
    rcases Finset.mem_union.mp hg with hgA | hgB
    · exact Finset.mem_union_left _ hgA
    · exact Finset.mem_union_right _ (Finset.mem_of_mem_erase hgB)
  · refine ⟨?_, fun a ha b hb => ?_⟩
    · rw [Finset.disjoint_left]; intro g hg1 hg2
      rcases Finset.mem_insert.mp hg1 with rfl | hgA
      · exact (Finset.mem_erase.mp hg2).1 rfl
      · exact Finset.disjoint_left.mp hI.1 hgA (Finset.mem_of_mem_erase hg2)
    · have hb_in : b ∈ σ.A ∪ σ.B := by
        rcases Finset.mem_union.mp hb with hbA | hbB
        · rcases Finset.mem_insert.mp hbA with rfl | hbA'
          · exact Finset.mem_union_right _ hvB
          · exact Finset.mem_union_left _ hbA'
        · exact Finset.mem_union_right _ (Finset.mem_of_mem_erase hbB)
      rcases Finset.mem_insert.mp ha with rfl | haA
      · intro hanc
        have hlt := gateHeight_lt_of_properAnc C hanc
        have hle := hH b hb_in
        omega
      · exact hI.2 a haA b hb_in
  · intro g hg; apply hH g
    rcases Finset.mem_union.mp hg with hgA | hgB
    · rcases Finset.mem_insert.mp hgA with rfl | hgA'
      · exact Finset.mem_union_right _ hvB
      · exact Finset.mem_union_left _ hgA'
    · exact Finset.mem_union_right _ (Finset.mem_of_mem_erase hgB)

lemma frontierInv_peel_A_bsc {n K G : ℕ} (C : BoolCircuit n K G) {σ : FrontierState n G} {H : ℕ}
    {v : Fin G} (hI : FrontierInv C σ) (hH : HeightLe C H σ) (hvA : v ∈ σ.A) (hvH : gateHeight C v = H) :
    FrontierInv C ⟨σ.A.erase v, σ.B, σ.I⟩ ∧
    HeightLe C H ⟨σ.A.erase v, σ.B, σ.I⟩ ∧
    FrontierInv C ⟨σ.A.erase v, σ.B ∪ gateParents C v, σ.I ∪ primParents C v⟩ ∧
    HeightLe C H ⟨σ.A.erase v, σ.B ∪ gateParents C v, σ.I ∪ primParents C v⟩ := by
  have hgp_notA : ∀ g ∈ gateParents C v, g ∉ σ.A.erase v := by
    intro g hg hgA
    rw [gateParents, Finset.mem_filter] at hg
    have hanc : ProperAnc C g v := Relation.TransGen.single hg.2
    exact hI.2 g (Finset.mem_of_mem_erase hgA) v (Finset.mem_union_left _ hvA) hanc
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨Finset.disjoint_of_subset_left (Finset.erase_subset v σ.A) hI.1, fun a ha b hb => ?_⟩
    exact hI.2 a (Finset.mem_of_mem_erase ha) b (by
      rcases Finset.mem_union.mp hb with hbA | hbB
      · exact Finset.mem_union_left _ (Finset.mem_of_mem_erase hbA)
      · exact Finset.mem_union_right _ hbB)
  · intro g hg; apply hH g
    rcases Finset.mem_union.mp hg with hgA | hgB
    · exact Finset.mem_union_left _ (Finset.mem_of_mem_erase hgA)
    · exact Finset.mem_union_right _ hgB
  · refine ⟨?_, fun a ha b hb => ?_⟩
    · rw [Finset.disjoint_left]; intro g hg1 hg2
      rcases Finset.mem_union.mp hg2 with hgB | hgP
      · exact Finset.disjoint_left.mp hI.1 (Finset.mem_of_mem_erase hg1) hgB
      · exact hgp_notA g hgP hg1
    · rcases Finset.mem_union.mp hb with hbA | hbBP
      · exact hI.2 a (Finset.mem_of_mem_erase ha) b (Finset.mem_union_left _ (Finset.mem_of_mem_erase hbA))
      · rcases Finset.mem_union.mp hbBP with hbB | hbP
        · exact hI.2 a (Finset.mem_of_mem_erase ha) b (Finset.mem_union_right _ hbB)
        · intro hanc
          rw [gateParents, Finset.mem_filter] at hbP
          have hanc_v : ProperAnc C a v := Relation.TransGen.tail hanc hbP.2
          exact hI.2 a (Finset.mem_of_mem_erase ha) v (Finset.mem_union_left _ hvA) hanc_v
  · intro g hg
    rcases Finset.mem_union.mp hg with hgA | hgBP
    · exact hH g (Finset.mem_union_left _ (Finset.mem_of_mem_erase hgA))
    · rcases Finset.mem_union.mp hgBP with hgB | hgP
      · exact hH g (Finset.mem_union_right _ hgB)
      · rw [gateParents, Finset.mem_filter] at hgP
        have hlt := gateHeight_lt_of_directParent C hgP.2
        omega

/-- **Finite DP for the Bounded-Skip Profile Bound `L_D` (Appendix A / Theorem 5(2)).**
Implements the exact dynamic program over `(d, e)` (`1 ≤ d ≤ D`, `0 ≤ e < d`) from Appendix A:
initialized at `R(d, e) = 1`, processing `d` downward from `D` to `1` and `e` upward from `0` to
`d - 1`, with `s_0 = 5/6` and `s_e = 1/3` for `e > 0`, `R' = 1 + R(d, e) / s_e`, propagating
`R(d, e') ← max(R(d, e'), R')` for `e < e' < d` and `R(e, e') ← max(R(e, e'), R(d, e))` for
`0 ≤ e' < e`, and `L_D = max(4, max R')`. -/
def profileBoundStep (R : ℕ → ℕ → ℚ) (d e : ℕ) : (ℕ → ℕ → ℚ) × ℚ :=
  let se : ℚ := if e = 0 then 5 / 6 else 1 / 3
  let cur : ℚ := R d e
  let r' : ℚ := 1 + cur / se
  let R' : ℕ → ℕ → ℚ := fun d' e' =>
    if d' = d ∧ e < e' ∧ e' < d then max (R d' e') r'
    else if d' = e ∧ e' < e then max (R d' e') cur
    else R d' e'
  (R', r')

def profileBoundInner (R : ℕ → ℕ → ℚ) (best : ℚ) (d : ℕ) : ℕ → (ℕ → ℕ → ℚ) × ℚ
  | 0 => (R, best)
  | k + 1 =>
      let (R₁, b₁) := profileBoundInner R best d k
      let (R₂, r') := profileBoundStep R₁ d k
      (R₂, max b₁ r')

def profileBoundOuter (R : ℕ → ℕ → ℚ) (best : ℚ) : ℕ → (ℕ → ℕ → ℚ) × ℚ
  | 0 => (R, best)
  | d + 1 =>
      let (R₁, b₁) := profileBoundInner R best (d + 1) (d + 1)
      profileBoundOuter R₁ b₁ d

/-- Exact rational profile bound `L_D` of Theorem 5(2) and Table II. -/
def profileBound (D : ℕ) : ℚ :=
  (profileBoundOuter (fun _ _ => 1) 4 D).2

/-- Machine-checked exact values `L_1 = 4`, `L_2 = 38/5`, `L_3 = 784/25` (Theorem 5(2) & Table II). -/
theorem profileBound_exact_1_2_3 :
    profileBound 1 = 4 ∧ profileBound 2 = 38 / 5 ∧ profileBound 3 = 784 / 25 := by
  norm_num [profileBound, profileBoundOuter, profileBoundInner, profileBoundStep]

end InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport
