import InfoTheory.Bridge.ContinuityAndShearer
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.ProtocolAndEnvelopes
import Mathlib.Tactic

/-!
# Dimension-Free Continuity Modulus (Lemma 1)

Formalizes **Lemma 1** (`lem:modulus`) of the manuscript:
- Leaf representation (`LeafType`, `treeKernel`, `treeLeafWeight`, `treeLeafPostA`, `treeLeafPostB`)
  for any finite alternating protocol tree `π : AltTree X Y q turn`.
- Dummy-symbol total-variation coupling on `(Option X) × (Option Y) × (Option (LeafType π))`.
- Uniform continuity modulus `ω_λ(v) = A₀(λ) min(1, 2v) + 2 h₂(min(2v, 1/2))` shared by
  `F_λ`, every `G_{λ, i}^{(q)}`, every `H_λ^{(r)}` and `H̃_λ^{(r)}`, and `G_λ = sconc(F_λ)`.
-/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

open Finset InfoTheory InfoTheory.Bridge Set

section LeafRepresentation

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- The finite type of leaves of an alternating protocol tree `π`. -/
@[reducible] def LeafType {q : ℕ} {turn : Bool} : AltTree X Y q turn → Type
  | .leaf _ _ _ => Unit
  | .nodeA m _ next => Σ j : Fin (m + 1), LeafType (next j)
  | .nodeB m _ next => Σ j : Fin (m + 1), LeafType (next j)

instance instFintypeLeafType {q : ℕ} {turn : Bool} : (π : AltTree X Y q turn) → Fintype (LeafType π)
  | .leaf _ _ _ => inferInstanceAs (Fintype Unit)
  | .nodeA _ _ next => by
      haveI := fun j => instFintypeLeafType (next j)
      exact inferInstanceAs (Fintype (Σ j, LeafType (next j)))
  | .nodeB _ _ next => by
      haveI := fun j => instFintypeLeafType (next j)
      exact inferInstanceAs (Fintype (Σ j, LeafType (next j)))

/-- Leaf-level conditional kernel `K(t | x, y)` induced by running `π`. -/
noncomputable def treeKernel {q : ℕ} {turn : Bool} : (π : AltTree X Y q turn) →
    X → Y → ProbDist (LeafType π)
  | .leaf _ _ _, _, _ => ProbDist.uniform
  | .nodeA _ K next, x, y =>
      { pmf := fun ⟨j, t⟩ => (K x).pmf j * (treeKernel (next j) x y).pmf t
        nonneg := fun ⟨j, t⟩ => mul_nonneg ((K x).nonneg j) ((treeKernel (next j) x y).nonneg t)
        sum_one := by
          rw [Fintype.sum_sigma]
          have hs : ∀ j, ∑ t, (K x).pmf j * (treeKernel (next j) x y).pmf t = (K x).pmf j := fun j => by
            rw [← mul_sum, (treeKernel (next j) x y).sum_one, mul_one]
          simp_rw [hs]; exact (K x).sum_one }
  | .nodeB _ K next, x, y =>
      { pmf := fun ⟨j, t⟩ => (K y).pmf j * (treeKernel (next j) x y).pmf t
        nonneg := fun ⟨j, t⟩ => mul_nonneg ((K y).nonneg j) ((treeKernel (next j) x y).nonneg t)
        sum_one := by
          rw [Fintype.sum_sigma]
          have hs : ∀ j, ∑ t, (K y).pmf j * (treeKernel (next j) x y).pmf t = (K y).pmf j := fun j => by
            rw [← mul_sum, (treeKernel (next j) x y).sum_one, mul_one]
          simp_rw [hs]; exact (K y).sum_one }

/-- Leaf Terminal-2 decoder `φ_{1, t} : Y → X`. -/
def treeDec1 {q : ℕ} {turn : Bool} : (π : AltTree X Y q turn) → LeafType π → Y → X
  | .leaf _ φ₁ _ => fun _ => φ₁
  | .nodeA _ _ next => fun ⟨j, t⟩ => treeDec1 (next j) t
  | .nodeB _ _ next => fun ⟨j, t⟩ => treeDec1 (next j) t

/-- Leaf Terminal-1 decoder `φ_{2, t} : X → Y`. -/
def treeDec2 {q : ℕ} {turn : Bool} : (π : AltTree X Y q turn) → LeafType π → X → Y
  | .leaf _ _ φ₂ => fun _ => φ₂
  | .nodeA _ _ next => fun ⟨j, t⟩ => treeDec2 (next j) t
  | .nodeB _ _ next => fun ⟨j, t⟩ => treeDec2 (next j) t

/-- Reference weight `ω_t` of leaf `t` starting from `(a, b)`. -/
noncomputable def treeLeafWeight {q : ℕ} {turn : Bool} (a : ProbDist X) (b : ProbDist Y) :
    (π : AltTree X Y q turn) → LeafType π → ℝ
  | .leaf _ _ _ => fun _ => 1
  | .nodeA _ K next => fun ⟨j, t⟩ =>
      splitWeight a K j * treeLeafWeight (splitPosterior a K j) b (next j) t
  | .nodeB _ K next => fun ⟨j, t⟩ =>
      splitWeight b K j * treeLeafWeight a (splitPosterior b K j) (next j) t

/-- Leaf posterior `a^{(t)}` on `X`. -/
noncomputable def treeLeafPostA {q : ℕ} {turn : Bool} (a : ProbDist X) (b : ProbDist Y) :
    (π : AltTree X Y q turn) → LeafType π → ProbDist X
  | .leaf _ _ _ => fun _ => a
  | .nodeA _ K next => fun ⟨j, t⟩ =>
      treeLeafPostA (splitPosterior a K j) b (next j) t
  | .nodeB _ K next => fun ⟨j, t⟩ =>
      treeLeafPostA a (splitPosterior b K j) (next j) t

/-- Leaf posterior `b^{(t)}` on `Y`. -/
noncomputable def treeLeafPostB {q : ℕ} {turn : Bool} (a : ProbDist X) (b : ProbDist Y) :
    (π : AltTree X Y q turn) → LeafType π → ProbDist Y
  | .leaf _ _ _ => fun _ => b
  | .nodeA _ K next => fun ⟨j, t⟩ =>
      treeLeafPostB (splitPosterior a K j) b (next j) t
  | .nodeB _ K next => fun ⟨j, t⟩ =>
      treeLeafPostB a (splitPosterior b K j) (next j) t

lemma treeLeafWeight_nonneg {q : ℕ} {turn : Bool} (a : ProbDist X) (b : ProbDist Y) :
    ∀ (π : AltTree X Y q turn) (t : LeafType π), 0 ≤ treeLeafWeight a b π t
  | .leaf _ _ _ => fun _ => zero_le_one
  | .nodeA _ K next => fun ⟨j, t⟩ =>
      mul_nonneg (splitWeight_nonneg a K j) (treeLeafWeight_nonneg _ _ (next j) t)
  | .nodeB _ K next => fun ⟨j, t⟩ =>
      mul_nonneg (splitWeight_nonneg b K j) (treeLeafWeight_nonneg _ _ (next j) t)

lemma treeLeafWeight_sum_one {q : ℕ} {turn : Bool} (a : ProbDist X) (b : ProbDist Y) :
    ∀ (π : AltTree X Y q turn), ∑ t : LeafType π, treeLeafWeight a b π t = 1
  | .leaf _ _ _ => by simp [treeLeafWeight]
  | .nodeA _ K next => by
      change ∑ p : Σ j, LeafType (next j), _ = 1
      rw [Fintype.sum_sigma]
      have hs : ∀ j, ∑ t, splitWeight a K j * treeLeafWeight (splitPosterior a K j) b (next j) t =
          splitWeight a K j := fun j => by
        rw [← mul_sum, treeLeafWeight_sum_one, mul_one]
      simp_rw [treeLeafWeight, hs]; exact splitWeight_sum_one a K
  | .nodeB _ K next => by
      change ∑ p : Σ j, LeafType (next j), _ = 1
      rw [Fintype.sum_sigma]
      have hs : ∀ j, ∑ t, splitWeight b K j * treeLeafWeight a (splitPosterior b K j) (next j) t =
          splitWeight b K j := fun j => by
        rw [← mul_sum, treeLeafWeight_sum_one, mul_one]
      simp_rw [treeLeafWeight, hs]; exact splitWeight_sum_one b K

/-- Exact leaf factorization: `u_s(x, y) K(t | x, y) = ω_t u_{s_t}(x, y)`. -/
lemma likelihoodTable_mul_treeKernel (P : ProbDist (X × Y)) {q : ℕ} {turn : Bool}
    (a : ProbDist X) (b : ProbDist Y) :
    ∀ (π : AltTree X Y q turn) (t : LeafType π) (x : X) (y : Y),
      likelihoodTable P a b x y * (treeKernel π x y).pmf t =
        treeLeafWeight a b π t *
          likelihoodTable P (treeLeafPostA a b π t) (treeLeafPostB a b π t) x y
  | .leaf _ _ _ => fun () x y => by
      simp [treeKernel, ProbDist.uniform, treeLeafWeight, treeLeafPostA, treeLeafPostB]
  | .nodeA _ K next => fun ⟨j, t⟩ x y => by
      simp only [treeKernel, treeLeafWeight, treeLeafPostA, treeLeafPostB]
      calc likelihoodTable P a b x y * ((K x).pmf j * (treeKernel (next j) x y).pmf t)
          = (likelihoodTable P a b x y * (K x).pmf j) * (treeKernel (next j) x y).pmf t := by ring
        _ = (splitWeight a K j * likelihoodTable P (splitPosterior a K j) b x y) *
              (treeKernel (next j) x y).pmf t := by rw [likelihoodTable_split]
        _ = splitWeight a K j * (likelihoodTable P (splitPosterior a K j) b x y *
              (treeKernel (next j) x y).pmf t) := by ring
        _ = _ := by rw [likelihoodTable_mul_treeKernel P (splitPosterior a K j) b (next j) t x y]; ring
  | .nodeB _ K next => fun ⟨j, t⟩ x y => by
      simp only [treeKernel, treeLeafWeight, treeLeafPostA, treeLeafPostB]
      have hsplitB : splitWeight b K j * likelihoodTable P a (splitPosterior b K j) x y =
          likelihoodTable P a b x y * (K y).pmf j := by
        unfold likelihoodTable
        calc splitWeight b K j * (P.pmf (x, y) * a.pmf x * (splitPosterior b K j).pmf y)
            = P.pmf (x, y) * a.pmf x * (splitWeight b K j * (splitPosterior b K j).pmf y) := by ring
          _ = P.pmf (x, y) * a.pmf x * (b.pmf y * (K y).pmf j) := by rw [splitPosterior_joint]
          _ = _ := by ring
      calc likelihoodTable P a b x y * ((K y).pmf j * (treeKernel (next j) x y).pmf t)
          = (likelihoodTable P a b x y * (K y).pmf j) * (treeKernel (next j) x y).pmf t := by ring
        _ = (splitWeight b K j * likelihoodTable P a (splitPosterior b K j) x y) *
              (treeKernel (next j) x y).pmf t := by rw [hsplitB]
        _ = splitWeight b K j * (likelihoodTable P a (splitPosterior b K j) x y *
              (treeKernel (next j) x y).pmf t) := by ring
        _ = _ := by rw [likelihoodTable_mul_treeKernel P a (splitPosterior b K j) (next j) t x y]; ring

lemma treeResidualEntropy_eq_leafSum (P : ProbDist (X × Y)) {q : ℕ} {turn : Bool}
    (a : ProbDist X) (b : ProbDist Y) :
    ∀ (π : AltTree X Y q turn),
      treeResidualEntropy P a b π =
        ∑ t : LeafType π, treeLeafWeight a b π t *
          residualEntropy P (treeLeafPostA a b π t) (treeLeafPostB a b π t)
  | .leaf _ _ _ => by simp [treeResidualEntropy, treeLeafWeight, treeLeafPostA, treeLeafPostB]
  | .nodeA _ K next => by
      change ∑ j, splitWeight a K j * treeResidualEntropy P (splitPosterior a K j) b (next j) =
        ∑ p : Σ j, LeafType (next j), _
      rw [Fintype.sum_sigma]
      refine sum_congr rfl fun j _ => ?_
      rw [treeResidualEntropy_eq_leafSum P (splitPosterior a K j) b (next j), mul_sum]
      refine sum_congr rfl fun t _ => by simp [treeLeafWeight, treeLeafPostA, treeLeafPostB, mul_assoc]
  | .nodeB _ K next => by
      change ∑ j, splitWeight b K j * treeResidualEntropy P a (splitPosterior b K j) (next j) =
        ∑ p : Σ j, LeafType (next j), _
      rw [Fintype.sum_sigma]
      refine sum_congr rfl fun j _ => ?_
      rw [treeResidualEntropy_eq_leafSum P a (splitPosterior b K j) (next j), mul_sum]
      refine sum_congr rfl fun t _ => by simp [treeLeafWeight, treeLeafPostA, treeLeafPostB, mul_assoc]

lemma treeDist1Unnorm_eq_leafSum (P : ProbDist (X × Y)) (d₁ : X → X → ℝ) {q : ℕ} {turn : Bool}
    (a : ProbDist X) (b : ProbDist Y) :
    ∀ (π : AltTree X Y q turn),
      treeDist1Unnorm P d₁ a b π =
        ∑ t : LeafType π, ∑ x : X, ∑ y : Y,
          likelihoodTable P a b x y * (treeKernel π x y).pmf t * d₁ x (treeDec1 π t y)
  | .leaf _ φ₁ _ => by
      simp [treeDist1Unnorm, leafLoss1, treeKernel, ProbDist.uniform, treeDec1]
  | .nodeA _ K next => by
      change ∑ j, splitWeight a K j * treeDist1Unnorm P d₁ (splitPosterior a K j) b (next j) =
        ∑ p : Σ j, LeafType (next j), _
      rw [Fintype.sum_sigma]
      refine sum_congr rfl fun j _ => ?_
      rw [treeDist1Unnorm_eq_leafSum P d₁ (splitPosterior a K j) b (next j), mul_sum]
      refine sum_congr rfl fun t _ => ?_
      simp_rw [mul_sum]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      simp only [treeKernel, treeDec1]
      have h := likelihoodTable_split P a b K j x y
      have hEq : splitWeight a K j * (likelihoodTable P (splitPosterior a K j) b x y *
            (treeKernel (next j) x y).pmf t * d₁ x (treeDec1 (next j) t y)) =
          (splitWeight a K j * likelihoodTable P (splitPosterior a K j) b x y) *
            ((treeKernel (next j) x y).pmf t * d₁ x (treeDec1 (next j) t y)) := by ring
      rw [hEq, h]; ring
  | .nodeB _ K next => by
      change ∑ j, splitWeight b K j * treeDist1Unnorm P d₁ a (splitPosterior b K j) (next j) =
        ∑ p : Σ j, LeafType (next j), _
      rw [Fintype.sum_sigma]
      refine sum_congr rfl fun j _ => ?_
      rw [treeDist1Unnorm_eq_leafSum P d₁ a (splitPosterior b K j) (next j), mul_sum]
      refine sum_congr rfl fun t _ => ?_
      simp_rw [mul_sum]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      simp only [treeKernel, treeDec1]
      have h : splitWeight b K j * likelihoodTable P a (splitPosterior b K j) x y =
          likelihoodTable P a b x y * (K y).pmf j := by
        unfold likelihoodTable
        calc splitWeight b K j * (P.pmf (x, y) * a.pmf x * (splitPosterior b K j).pmf y)
            = P.pmf (x, y) * a.pmf x * (splitWeight b K j * (splitPosterior b K j).pmf y) := by ring
          _ = P.pmf (x, y) * a.pmf x * (b.pmf y * (K y).pmf j) := by rw [splitPosterior_joint]
          _ = _ := by ring
      have hEq : splitWeight b K j * (likelihoodTable P a (splitPosterior b K j) x y *
            (treeKernel (next j) x y).pmf t * d₁ x (treeDec1 (next j) t y)) =
          (splitWeight b K j * likelihoodTable P a (splitPosterior b K j) x y) *
            ((treeKernel (next j) x y).pmf t * d₁ x (treeDec1 (next j) t y)) := by ring
      rw [hEq, h]; ring

lemma treeDist2Unnorm_eq_leafSum (P : ProbDist (X × Y)) (d₂ : Y → Y → ℝ) {q : ℕ} {turn : Bool}
    (a : ProbDist X) (b : ProbDist Y) :
    ∀ (π : AltTree X Y q turn),
      treeDist2Unnorm P d₂ a b π =
        ∑ t : LeafType π, ∑ x : X, ∑ y : Y,
          likelihoodTable P a b x y * (treeKernel π x y).pmf t * d₂ y (treeDec2 π t x)
  | .leaf _ _ φ₂ => by
      simp [treeDist2Unnorm, leafLoss2, treeKernel, ProbDist.uniform, treeDec2]
  | .nodeA _ K next => by
      change ∑ j, splitWeight a K j * treeDist2Unnorm P d₂ (splitPosterior a K j) b (next j) =
        ∑ p : Σ j, LeafType (next j), _
      rw [Fintype.sum_sigma]
      refine sum_congr rfl fun j _ => ?_
      rw [treeDist2Unnorm_eq_leafSum P d₂ (splitPosterior a K j) b (next j), mul_sum]
      refine sum_congr rfl fun t _ => ?_
      simp_rw [mul_sum]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      simp only [treeKernel, treeDec2]
      have h := likelihoodTable_split P a b K j x y
      have hEq : splitWeight a K j * (likelihoodTable P (splitPosterior a K j) b x y *
            (treeKernel (next j) x y).pmf t * d₂ y (treeDec2 (next j) t x)) =
          (splitWeight a K j * likelihoodTable P (splitPosterior a K j) b x y) *
            ((treeKernel (next j) x y).pmf t * d₂ y (treeDec2 (next j) t x)) := by ring
      rw [hEq, h]; ring
  | .nodeB _ K next => by
      change ∑ j, splitWeight b K j * treeDist2Unnorm P d₂ a (splitPosterior b K j) (next j) =
        ∑ p : Σ j, LeafType (next j), _
      rw [Fintype.sum_sigma]
      refine sum_congr rfl fun j _ => ?_
      rw [treeDist2Unnorm_eq_leafSum P d₂ a (splitPosterior b K j) (next j), mul_sum]
      refine sum_congr rfl fun t _ => ?_
      simp_rw [mul_sum]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      simp only [treeKernel, treeDec2]
      have h : splitWeight b K j * likelihoodTable P a (splitPosterior b K j) x y =
          likelihoodTable P a b x y * (K y).pmf j := by
        unfold likelihoodTable
        calc splitWeight b K j * (P.pmf (x, y) * a.pmf x * (splitPosterior b K j).pmf y)
            = P.pmf (x, y) * a.pmf x * (splitWeight b K j * (splitPosterior b K j).pmf y) := by ring
          _ = P.pmf (x, y) * a.pmf x * (b.pmf y * (K y).pmf j) := by rw [splitPosterior_joint]
          _ = _ := by ring
      have hEq : splitWeight b K j * (likelihoodTable P a (splitPosterior b K j) x y *
            (treeKernel (next j) x y).pmf t * d₂ y (treeDec2 (next j) t x)) =
          (splitWeight b K j * likelihoodTable P a (splitPosterior b K j) x y) *
            ((treeKernel (next j) x y).pmf t * d₂ y (treeDec2 (next j) t x)) := by ring
      rw [hEq, h]; ring

end LeafRepresentation

/-! ### Dummy-Symbol Coupling and Lemma 1 -/

section ContinuityModulus

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Continuity modulus prefactor `A₀(λ) = log₂(kℓ) + λ₁ D_{max, 1} + λ₂ D_{max, 2}`. -/
noncomputable def A0Const (X Y : Type*) [Fintype X] [Fintype Y]
    (Dmax₁ Dmax₂ : ℝ) (lam : ℝ × ℝ) : ℝ :=
  log2 (Fintype.card X * Fintype.card Y : ℝ) + lam.1 * Dmax₁ + lam.2 * Dmax₂

/-- Dimension-free continuity modulus `ω_λ(v) = A₀(λ) min(1, 2v) + 2 h₂(min(2v, 1/2))` (Eq. (10)). -/
noncomputable def omegaModulus (A0 v : ℝ) : ℝ :=
  A0 * min 1 (2 * v) + 2 * binaryEntropy (min (2 * v) (1 / 2))

/-- Dummy-augmented joint distribution `P^{(s)}` on `Option X × (Option Y × Option (LeafType π))`. -/
noncomputable def augDistXYT (P : ProbDist (X × Y)) (a : ProbDist X) (b : ProbDist Y)
    {q : ℕ} {turn : Bool} (π : AltTree X Y q turn) :
    ProbDist (Option X × (Option Y × Option (LeafType π))) where
  pmf := fun
    | (some x, (some y, some t)) => likelihoodTable P a b x y * (treeKernel π x y).pmf t
    | (none, (none, none)) => 1 - totalMass P a b
    | _ => 0
  nonneg := fun w => by
    rcases w with ⟨ox, oy, ot⟩
    cases ox <;> cases oy <;> cases ot <;> simp only [le_refl]
    · linarith [totalMass_le_one P a b]
    · exact mul_nonneg (likelihoodTable_nonneg P a b _ _) ((treeKernel π _ _).nonneg _)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Fintype.sum_option]
    have hsum : ∑ x : X, ∑ y : Y, ∑ t : LeafType π,
        likelihoodTable P a b x y * (treeKernel π x y).pmf t = totalMass P a b := by
      unfold totalMass
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      rw [← mul_sum, (treeKernel π x y).sum_one, mul_one]
    simp [hsum]

/-- Dummy-augmented joint distribution with `Y` first: `Option Y × (Option X × Option (LeafType π))`. -/
noncomputable def augDistYXT (P : ProbDist (X × Y)) (a : ProbDist X) (b : ProbDist Y)
    {q : ℕ} {turn : Bool} (π : AltTree X Y q turn) :
    ProbDist (Option Y × (Option X × Option (LeafType π))) :=
  (augDistXYT P a b π).map (fun w => (w.2.1, (w.1, w.2.2)))

private lemma negPLogP_mul_nonneg' {α t : ℝ} (hα : 0 ≤ α) (ht : 0 ≤ t) :
    negPLogP (α * t) = α * negPLogP t + t * negPLogP α := by
  by_cases hα0 : α = 0
  · subst hα0; simp [negPLogP_zero]
  by_cases ht0 : t = 0
  · subst ht0; simp [negPLogP_zero]
  have hαp : 0 < α := lt_of_le_of_ne hα (Ne.symm hα0)
  have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  have hprod : 0 < α * t := mul_pos hαp htp
  unfold negPLogP
  rw [if_neg (not_le.mpr hprod), if_neg (not_le.mpr htp), if_neg (not_le.mpr hαp),
    log2_mul_pos hαp htp]
  ring

/-- `treeResidualEntropy P a b π = H_{P^{(s)}}(X | Y, T) + H_{P^{(s)}}(Y | X, T)`. -/
lemma treeResidualEntropy_eq_augDist (P : ProbDist (X × Y)) (a : ProbDist X) (b : ProbDist Y)
    {q : ℕ} {turn : Bool} (π : AltTree X Y q turn) :
    treeResidualEntropy P a b π =
      condEntropy (augDistXYT P a b π) + condEntropy (augDistYXT P a b π) := by
  set Q := augDistXYT P a b π
  have hH_Q : shannonEntropy Q = negPLogP (1 - totalMass P a b) +
      ∑ t : LeafType π, ∑ x : X, ∑ y : Y,
        negPLogP (treeLeafWeight a b π t *
          likelihoodTable P (treeLeafPostA a b π t) (treeLeafPostB a b π t) x y) := by
    unfold shannonEntropy
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Fintype.sum_option]
    simp only [Q, augDistXYT, negPLogP_zero, sum_const_zero, add_zero, zero_add]
    congr 1
    simp_rw [likelihoodTable_mul_treeKernel]
    calc ∑ x : X, ∑ y : Y, ∑ t : LeafType π,
            negPLogP (treeLeafWeight a b π t *
              likelihoodTable P (treeLeafPostA a b π t) (treeLeafPostB a b π t) x y)
        = ∑ x : X, ∑ t : LeafType π, ∑ y : Y,
            negPLogP (treeLeafWeight a b π t *
              likelihoodTable P (treeLeafPostA a b π t) (treeLeafPostB a b π t) x y) :=
          sum_congr rfl fun x _ => sum_comm
      _ = ∑ t : LeafType π, ∑ x : X, ∑ y : Y,
            negPLogP (treeLeafWeight a b π t *
              likelihoodTable P (treeLeafPostA a b π t) (treeLeafPostB a b π t) x y) :=
          sum_comm
  have hH_YXT : shannonEntropy (augDistYXT P a b π) = shannonEntropy Q := by
    let e : (Option X × (Option Y × Option (LeafType π))) ≃
        (Option Y × (Option X × Option (LeafType π))) :=
      { toFun := fun w => (w.2.1, (w.1, w.2.2))
        invFun := fun w => (w.2.1, (w.1, w.2.2))
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    exact shannonEntropy_map_equiv e Q
  have hH_YT : shannonEntropy Q.snd = negPLogP (1 - totalMass P a b) +
      ∑ t : LeafType π, ∑ y : Y,
        negPLogP (treeLeafWeight a b π t *
          colMass P (treeLeafPostA a b π t) (treeLeafPostB a b π t) y) := by
    unfold shannonEntropy
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_option]
    have hnone : Q.snd.pmf (none, none) = 1 - totalMass P a b := by
      simp [ProbDist.snd, Q, augDistXYT, Fintype.sum_option]
    have hnone_some : ∀ t : LeafType π, Q.snd.pmf (none, some t) = 0 := fun t => by
      simp [ProbDist.snd, Q, augDistXYT, Fintype.sum_option]
    have hsome_none : ∀ y : Y, Q.snd.pmf (some y, none) = 0 := fun y => by
      simp [ProbDist.snd, Q, augDistXYT, Fintype.sum_option]
    have hsome_some : ∀ y (t : LeafType π), Q.snd.pmf (some y, some t) =
        treeLeafWeight a b π t * colMass P (treeLeafPostA a b π t) (treeLeafPostB a b π t) y := by
      intro y t
      simp only [ProbDist.snd, Q, augDistXYT, Fintype.sum_option, zero_add]
      simp_rw [likelihoodTable_mul_treeKernel, ← mul_sum]
      rfl
    simp only [hnone, hnone_some, hsome_none, hsome_some, negPLogP_zero, sum_const_zero, add_zero, zero_add]
    congr 1; exact sum_comm
  have hH_XT : shannonEntropy (augDistYXT P a b π).snd = negPLogP (1 - totalMass P a b) +
      ∑ t : LeafType π, ∑ x : X,
        negPLogP (treeLeafWeight a b π t *
          rowMass P (treeLeafPostA a b π t) (treeLeafPostB a b π t) x) := by
    unfold shannonEntropy
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_option]
    have hpmf : ∀ (ox : Option X) (ot : Option (LeafType π)),
        (augDistYXT P a b π).snd.pmf (ox, ot) = ∑ oy : Option Y, Q.pmf (ox, (oy, ot)) := by
      intro ox ot
      classical
      unfold ProbDist.snd augDistYXT ProbDist.map
      dsimp only
      rw [sum_comm]
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single ox]
      · refine sum_congr rfl fun oy _ => ?_
        rw [Finset.sum_eq_single ot]
        · rw [Finset.sum_eq_single oy]
          · simp [Q]
          · intro oy' _ hne; simp [hne.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro ot' _ hne; apply sum_eq_zero; intro oy' _; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro ox' _ hne; apply sum_eq_zero; intro oy' _; apply sum_eq_zero; intro ot' _
        apply sum_eq_zero; intro oy'' _; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hnone : (augDistYXT P a b π).snd.pmf (none, none) = 1 - totalMass P a b := by
      rw [hpmf]; simp [Q, augDistXYT, Fintype.sum_option]
    have hnone_some : ∀ t : LeafType π, (augDistYXT P a b π).snd.pmf (none, some t) = 0 := fun t => by
      rw [hpmf]; simp [Q, augDistXYT, Fintype.sum_option]
    have hsome_none : ∀ x : X, (augDistYXT P a b π).snd.pmf (some x, none) = 0 := fun x => by
      rw [hpmf]; simp [Q, augDistXYT, Fintype.sum_option]
    have hsome_some : ∀ x (t : LeafType π), (augDistYXT P a b π).snd.pmf (some x, some t) =
        treeLeafWeight a b π t * rowMass P (treeLeafPostA a b π t) (treeLeafPostB a b π t) x := by
      intro x t
      rw [hpmf]; simp only [Q, augDistXYT, Fintype.sum_option, zero_add]
      simp_rw [likelihoodTable_mul_treeKernel, ← mul_sum]
      rfl
    simp only [hnone, hnone_some, hsome_none, hsome_some, negPLogP_zero, sum_const_zero, add_zero, zero_add]
    congr 1; exact sum_comm
  unfold condEntropy
  rw [hH_YXT, hH_Q, hH_YT, hH_XT, treeResidualEntropy_eq_leafSum]
  have hleaf : ∀ t : LeafType π,
      2 * (∑ x : X, ∑ y : Y, negPLogP (treeLeafWeight a b π t *
            likelihoodTable P (treeLeafPostA a b π t) (treeLeafPostB a b π t) x y)) -
        (∑ y : Y, negPLogP (treeLeafWeight a b π t *
            colMass P (treeLeafPostA a b π t) (treeLeafPostB a b π t) y)) -
        (∑ x : X, negPLogP (treeLeafWeight a b π t *
            rowMass P (treeLeafPostA a b π t) (treeLeafPostB a b π t) x)) =
      treeLeafWeight a b π t * residualEntropy P (treeLeafPostA a b π t) (treeLeafPostB a b π t) := by
    intro t
    set w := treeLeafWeight a b π t
    set at' := treeLeafPostA a b π t
    set bt' := treeLeafPostB a b π t
    have hw : 0 ≤ w := treeLeafWeight_nonneg a b π t
    have h1 : ∀ x y, negPLogP (w * likelihoodTable P at' bt' x y) =
        w * negPLogP (likelihoodTable P at' bt' x y) + likelihoodTable P at' bt' x y * negPLogP w :=
      fun x y => negPLogP_mul_nonneg' hw (likelihoodTable_nonneg P at' bt' x y)
    have h2 : ∀ y, negPLogP (w * colMass P at' bt' y) =
        w * negPLogP (colMass P at' bt' y) + colMass P at' bt' y * negPLogP w :=
      fun y => negPLogP_mul_nonneg' hw (colMass_nonneg P at' bt' y)
    have h3 : ∀ x, negPLogP (w * rowMass P at' bt' x) =
        w * negPLogP (rowMass P at' bt' x) + rowMass P at' bt' x * negPLogP w :=
      fun x => negPLogP_mul_nonneg' hw (rowMass_nonneg P at' bt' x)
    simp_rw [h1, h2, h3, sum_add_distrib, ← mul_sum, ← sum_mul]
    rw [sum_colMass, sum_rowMass]
    have hZ : ∑ x : X, ∑ y : Y, likelihoodTable P at' bt' x y = totalMass P at' bt' := rfl
    rw [hZ]
    unfold residualEntropy
    ring
  rw [← sum_congr rfl fun t _ => hleaf t]
  simp_rw [sum_sub_distrib, ← mul_sum]
  ring

/-- Conditional entropy of any distribution on `Option X × (Option Y × Option T)` supported on
`{(some x, some y, some t)} ∪ {(none, none, none)}` is at most `log₂ |X|`. -/
private lemma condEntropy_paired_dummy_le [Nonempty X] {T : Type*} [Fintype T]
    (Q : ProbDist (Option X × (Option Y × Option T)))
    (hsupp : ∀ ox oy ot, (ox.isNone ≠ oy.isNone) → Q.pmf (ox, (oy, ot)) = 0) :
    condEntropy Q ≤ log2 (Fintype.card X : ℝ) := by
  -- Use Gibbs / Jensen on each `(oy, ot)`:
  -- when `oy = none`, `ox = none` deterministically (contribution `0`);
  -- when `oy = some y`, `ox` takes values in `some x` (at most `|X|` values, contribution `≤ q(oy, ot) * log₂ |X|`).
  -- Directly: `H(X | Y, T) = ∑_{oy, ot} (∑_{ox} negPLogP Q(ox, oy, ot) - negPLogP Q.snd(oy, ot))`.
  have hsplit : condEntropy Q =
      ∑ p : Option Y × Option T,
        ((∑ ox : Option X, negPLogP (Q.pmf (ox, p))) - negPLogP (Q.snd.pmf p)) := by
    unfold condEntropy shannonEntropy
    rw [Fintype.sum_prod_type, sum_comm, ← sum_sub_distrib]
  rw [hsplit]
  have hlog : 0 ≤ log2 (Fintype.card X : ℝ) := by
    unfold log2
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast Fintype.card_pos)) (Real.log_pos (by norm_num)).le
  calc ∑ p : Option Y × Option T,
        ((∑ ox : Option X, negPLogP (Q.pmf (ox, p))) - negPLogP (Q.snd.pmf p))
      ≤ ∑ p : Option Y × Option T, Q.snd.pmf p * log2 (Fintype.card X : ℝ) := by
        refine sum_le_sum fun ⟨oy, ot⟩ _ => ?_
        cases oy with
        | none =>
          have hsome : ∀ x : X, Q.pmf (some x, (none, ot)) = 0 := fun x => hsupp (some x) none ot (by simp)
          have hsnd : Q.snd.pmf (none, ot) = Q.pmf (none, (none, ot)) := by
            simp [ProbDist.snd, Fintype.sum_option, hsome]
          rw [Fintype.sum_option]
          simp [hsome, hsnd, negPLogP_zero]
          exact mul_nonneg (Q.nonneg _) hlog
        | some y =>
          have hnone : Q.pmf (none, (some y, ot)) = 0 := hsupp none (some y) ot (by simp)
          have hsnd : Q.snd.pmf (some y, ot) = ∑ x : X, Q.pmf (some x, (some y, ot)) := by
            simp [ProbDist.snd, Fintype.sum_option, hnone]
          rw [Fintype.sum_option, hnone, negPLogP_zero, zero_add]
          set Z := Q.snd.pmf (some y, ot)
          rcases eq_or_lt_of_le (Q.snd.nonneg (some y, ot)) with hZ0 | hZpos
          · have h0 : ∀ x : X, Q.pmf (some x, (some y, ot)) = 0 := fun x => by
              have hle : Q.pmf (some x, (some y, ot)) ≤ Z := by
                rw [hsnd]; exact single_le_sum (fun x' _ => Q.nonneg _) (mem_univ x)
              linarith [Q.nonneg (some x, (some y, ot))]
            simp [h0, negPLogP_zero]
            change -negPLogP Z ≤ Z * log2 (Fintype.card X : ℝ)
            rw [show Z = 0 from hZ0.symm]; simp [negPLogP_zero]
          · let qX : ProbDist X :=
              { pmf := fun x => Q.pmf (some x, (some y, ot)) / Z
                nonneg := fun x => div_nonneg (Q.nonneg _) hZpos.le
                sum_one := by rw [← sum_div, ← hsnd, div_self hZpos.ne'] }
            have hH : shannonEntropy qX ≤ log2 (Fintype.card X : ℝ) :=
              shannonEntropy_le_log2_card qX
            have hEq : Z * shannonEntropy qX =
                (∑ x : X, negPLogP (Q.pmf (some x, (some y, ot)))) - negPLogP Z := by
              unfold shannonEntropy
              rw [mul_sum]
              have ht : ∀ x, Z * negPLogP (qX.pmf x) =
                  negPLogP (Q.pmf (some x, (some y, ot))) + Q.pmf (some x, (some y, ot)) * log2 Z :=
                fun x => negPLogP_div_pos (Q.nonneg _) hZpos
              simp_rw [ht, sum_add_distrib, ← sum_mul, ← hsnd]
              have hnegZ : negPLogP Z = -Z * log2 Z := by
                unfold negPLogP; rw [if_neg (not_le.mpr hZpos)]
              linarith
            nlinarith
    _ = log2 (Fintype.card X : ℝ) := by rw [← sum_mul, Q.snd.sum_one, one_mul]

/-- Binary entropy monotonicity / bound: for `0 ≤ v ≤ 1` and `v ≤ u`, `h₂(v) ≤ h₂(min u (1/2))`. -/
lemma binaryEntropy_le_min_half {v u : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hvu : v ≤ u) :
    binaryEntropy v ≤ binaryEntropy (min u (1 / 2)) := by
  have hsym : ∀ x, binaryEntropy (1 - x) = binaryEntropy x := fun x => by
    unfold binaryEntropy; ring_nf
  -- `binaryEntropy` is concave on `[0, 1]` and symmetric around `1/2`, hence increasing on `[0, 1/2]`
  -- Let `w = min v (1 - v) ∈ [0, 1/2]`. Then `binaryEntropy v = binaryEntropy w` and `w ≤ min u (1/2)`.
  -- Prove `StrictMonoOn` / `MonotoneOn` on `[0, 1/2]` via derivative or concavity!
  -- Actually `ConcaveOn.monotoneOn` from concavity + symmetry:
  -- For `0 ≤ a ≤ b ≤ 1/2`, write `b = t * a + (1 - t) * (1 - a)` with `t = (1 - a - b) / (1 - 2a) ∈ [0, 1]`!
  -- By concavity of `binaryEntropy` (i.e. `shannonEntropy_concave` on `Bool`!),
  -- `binaryEntropy b ≥ t * binaryEntropy a + (1 - t) * binaryEntropy (1 - a) = binaryEntropy a`!
  have hmono : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ 1 / 2 → binaryEntropy a ≤ binaryEntropy b := by
    intro a b ha hab hb
    by_cases ha_half : a = 1 / 2
    · have : a = b := le_antisymm hab (by linarith)
      rw [this]
    · have hdenom : 0 < 1 - 2 * a := by
        have hle : a ≤ 1 / 2 := hab.trans hb
        have hlt : a < 1 / 2 := lt_of_le_of_ne hle ha_half
        linarith
      set t := (1 - a - b) / (1 - 2 * a)
      have ht0 : 0 ≤ t := div_nonneg (by linarith) hdenom.le
      have ht1 : t ≤ 1 := (div_le_one hdenom).mpr (by linarith)
      have hmix : t * a + (1 - t) * (1 - a) = b := by
        have hne : 1 - 2 * a ≠ 0 := ne_of_gt hdenom
        dsimp [t]
        rw [div_mul_eq_mul_div, one_sub_div hne, div_mul_eq_mul_div, ← add_div, div_eq_iff hne]
        ring
      have h1 : 0 ≤ 1 - a := by linarith
      have h2 : 1 - a ≤ 1 := by linarith
      have hconc := shannonEntropy_concave t ht0 ht1
        (ProbDist.bernoulli a ha (by linarith)) (ProbDist.bernoulli (1 - a) h1 h2)
      have hbe : ∀ p (hp0 : 0 ≤ p) (hp1 : p ≤ 1),
          shannonEntropy (ProbDist.bernoulli p hp0 hp1) = binaryEntropy p := by
        intro p hp0 hp1; unfold shannonEntropy binaryEntropy ProbDist.bernoulli; simp
      have hmix_eq : probMix t ht0 ht1 (ProbDist.bernoulli a ha (by linarith))
          (ProbDist.bernoulli (1 - a) h1 h2) = ProbDist.bernoulli b (by linarith) (by linarith) := by
        cases hP : probMix t ht0 ht1 (ProbDist.bernoulli a ha (by linarith))
            (ProbDist.bernoulli (1 - a) h1 h2)
        congr 1; funext c
        have hpt := congrFun (congrArg ProbDist.pmf hP) c
        cases c <;> simp [probMix, ProbDist.bernoulli] at hpt ⊢ <;> linarith
      rw [hmix_eq, hbe, hbe, hbe, hsym a] at hconc
      linarith
  set w := min v (1 - v)
  have hw0 : 0 ≤ w := le_min hv0 (by linarith)
  have hw_half : w ≤ 1 / 2 := by
    by_cases h : v ≤ 1 / 2
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)
  have hw_le : w ≤ min u (1 / 2) := le_min ((min_le_left _ _).trans hvu) hw_half
  have hbw : binaryEntropy v = binaryEntropy w := by
    dsimp [w]
    by_cases h : v ≤ 1 - v
    · rw [min_eq_left h]
    · rw [min_eq_right (le_of_not_ge h), hsym]
  rw [hbw]
  exact hmono hw0 hw_le (min_le_right _ _)

/-- Core TV-coupling bound for conditional entropy on paired-dummy distributions:
`|H_{P₁}(X | Y, T) - H_{P₂}(X | Y, T)| ≤ TV(P₁, P₂) · log₂ |X| + h₂(TV(P₁, P₂))`. -/
private lemma condEntropy_paired_dummy_diff_le [Nonempty X] {T : Type*} [Fintype T]
    (P₁ P₂ : ProbDist (Option X × (Option Y × Option T)))
    (hs₁ : ∀ ox oy ot, ox.isNone ≠ oy.isNone → P₁.pmf (ox, (oy, ot)) = 0)
    (hs₂ : ∀ ox oy ot, ox.isNone ≠ oy.isNone → P₂.pmf (ox, (oy, ot)) = 0) :
    |condEntropy P₁ - condEntropy P₂| ≤
      tvDistance P₁ P₂ * log2 (Fintype.card X : ℝ) + binaryEntropy (tvDistance P₁ P₂) := by
  set v := tvDistance P₁ P₂
  have hv0 : 0 ≤ v := tvDistance_nonneg P₁ P₂
  have hv1 : v ≤ 1 := tvDistance_le_one P₁ P₂
  by_cases hv_zero : v = 0
  · have hEq : P₁ = P₂ := (tvDistance_eq_zero_iff P₁ P₂).mp hv_zero
    subst hEq
    rw [sub_self, abs_zero]
    change 0 ≤ v * log2 (Fintype.card X : ℝ) + binaryEntropy v
    rw [hv_zero, zero_mul, zero_add]
    have h1 : negPLogP 1 = 0 := by unfold negPLogP log2; simp
    simp [binaryEntropy, negPLogP_zero, h1]
  have hvpos : 0 < v := lt_of_le_of_ne hv0 (Ne.symm hv_zero)
  by_cases hv_one : v = 1
  · have h1 := condEntropy_nonneg P₁
    have h2 := condEntropy_nonneg P₂
    have h3 := condEntropy_paired_dummy_le P₁ hs₁
    have h4 := condEntropy_paired_dummy_le P₂ hs₂
    have hb : 0 ≤ binaryEntropy 1 := by
      unfold binaryEntropy; exact add_nonneg (negPLogP_nonneg le_rfl) (negPLogP_nonneg (by norm_num))
    rw [hv_one, one_mul, abs_le]
    constructor <;> linarith
  have h1mv : 0 < 1 - v := lt_of_le_of_ne (by linarith) (fun h => hv_one (by linarith))
  -- Common component `R = min(P₁, P₂) / (1 - v)`, residual components `Q₁ = max(P₁ - P₂, 0) / v`, `Q₂ = max(P₂ - P₁, 0) / v`
  have hmin_sum : ∑ w, min (P₁.pmf w) (P₂.pmf w) = 1 - v := by
    have htv := tvDistance_eq_one_sub_sum_min P₁ P₂
    linarith
  let R : ProbDist (Option X × (Option Y × Option T)) :=
    { pmf := fun w => min (P₁.pmf w) (P₂.pmf w) / (1 - v)
      nonneg := fun w => div_nonneg (le_min (P₁.nonneg w) (P₂.nonneg w)) h1mv.le
      sum_one := by rw [← sum_div, hmin_sum, div_self h1mv.ne'] }
  let Q₁ : ProbDist (Option X × (Option Y × Option T)) :=
    { pmf := fun w => max (P₁.pmf w - P₂.pmf w) 0 / v
      nonneg := fun w => div_nonneg (le_max_right _ _) hvpos.le
      sum_one := by rw [← sum_div, ← tvDistance_eq_sum_pos P₁ P₂, div_self hvpos.ne'] }
  let Q₂ : ProbDist (Option X × (Option Y × Option T)) :=
    { pmf := fun w => max (P₂.pmf w - P₁.pmf w) 0 / v
      nonneg := fun w => div_nonneg (le_max_right _ _) hvpos.le
      sum_one := by
        rw [← sum_div, ← tvDistance_eq_sum_pos P₂ P₁, tvDistance_comm, div_self hvpos.ne'] }
  have hP₁ : P₁ = probMix v hv0 hv1 Q₁ R := by
    have hpmf : ∀ w, P₁.pmf w = (probMix v hv0 hv1 Q₁ R).pmf w := fun w => by
      dsimp [probMix, Q₁, R]
      field_simp [hvpos.ne', h1mv.ne']
      rcases le_total (P₁.pmf w) (P₂.pmf w) with h | h
      · rw [max_eq_right (by linarith), min_eq_left h]; ring
      · rw [max_eq_left (by linarith), min_eq_right h]; ring
    exact (by cases P₁; cases hM : probMix v hv0 hv1 Q₁ R; congr; funext w; simpa [hM] using hpmf w)
  have hP₂ : P₂ = probMix v hv0 hv1 Q₂ R := by
    have hpmf : ∀ w, P₂.pmf w = (probMix v hv0 hv1 Q₂ R).pmf w := fun w => by
      dsimp [probMix, Q₂, R]
      field_simp [hvpos.ne', h1mv.ne']
      rcases le_total (P₁.pmf w) (P₂.pmf w) with h | h
      · rw [max_eq_left (by linarith), min_eq_left h]; ring
      · rw [max_eq_right (by linarith), min_eq_right h]; ring
    exact (by cases P₂; cases hM : probMix v hv0 hv1 Q₂ R; congr; funext w; simpa [hM] using hpmf w)
  have hQ₁_supp : ∀ ox oy ot, ox.isNone ≠ oy.isNone → Q₁.pmf (ox, (oy, ot)) = 0 := fun ox oy ot h => by
    simp [Q₁, hs₁ ox oy ot h, hs₂ ox oy ot h]
  have hQ₂_supp : ∀ ox oy ot, ox.isNone ≠ oy.isNone → Q₂.pmf (ox, (oy, ot)) = 0 := fun ox oy ot h => by
    simp [Q₂, hs₁ ox oy ot h, hs₂ ox oy ot h]
  have hP₁_lb := condEntropy_concave v hv0 hv1 Q₁ R
  have hP₁_ub := condEntropy_almost_convex v hv0 hv1 Q₁ R
  have hP₂_lb := condEntropy_concave v hv0 hv1 Q₂ R
  have hP₂_ub := condEntropy_almost_convex v hv0 hv1 Q₂ R
  rw [← hP₁] at hP₁_lb hP₁_ub
  rw [← hP₂] at hP₂_lb hP₂_ub
  have hQ₁_0 := condEntropy_nonneg Q₁
  have hQ₂_0 := condEntropy_nonneg Q₂
  have hQ₁_ub := condEntropy_paired_dummy_le Q₁ hQ₁_supp
  have hQ₂_ub := condEntropy_paired_dummy_le Q₂ hQ₂_supp
  rw [abs_le]
  constructor
  · nlinarith
  · nlinarith

/-- Total variation distance between `augDistXYT` at `(a, b)` and `(a', b')` is bounded by the
`L¹` distance between `likelihoodTable P a b` and `likelihoodTable P a' b'`. -/
lemma tvDistance_augDistXYT_le_l1 (P : ProbDist (X × Y)) (a a' : ProbDist X) (b b' : ProbDist Y)
    {q : ℕ} {turn : Bool} (π : AltTree X Y q turn) :
    tvDistance (augDistXYT P a b π) (augDistXYT P a' b' π) ≤
      ∑ z : X × Y, |likelihoodTable P a b z.1 z.2 - likelihoodTable P a' b' z.1 z.2| := by
  have htv : tvDistance (augDistXYT P a b π) (augDistXYT P a' b' π) =
      (1 / 2 : ℝ) * ((∑ z : X × Y, |likelihoodTable P a b z.1 z.2 - likelihoodTable P a' b' z.1 z.2|) +
        |totalMass P a b - totalMass P a' b'|) := by
    unfold tvDistance
    congr 1
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Fintype.sum_option]
    simp only [augDistXYT, sub_self, abs_zero, sum_const_zero, add_zero, zero_add]
    have h1 : |(1 - totalMass P a b) - (1 - totalMass P a' b')| = |totalMass P a b - totalMass P a' b'| := by
      rw [show (1 - totalMass P a b) - (1 - totalMass P a' b') = -(totalMass P a b - totalMass P a' b') by ring,
        abs_neg]
    have h2 : ∑ x : X, ∑ y : Y, ∑ t : LeafType π,
        |likelihoodTable P a b x y * (treeKernel π x y).pmf t -
          likelihoodTable P a' b' x y * (treeKernel π x y).pmf t| =
        ∑ z : X × Y, |likelihoodTable P a b z.1 z.2 - likelihoodTable P a' b' z.1 z.2| := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      have hpt : ∀ t, |likelihoodTable P a b x y * (treeKernel π x y).pmf t -
          likelihoodTable P a' b' x y * (treeKernel π x y).pmf t| =
          |likelihoodTable P a b x y - likelihoodTable P a' b' x y| * (treeKernel π x y).pmf t := fun t => by
        rw [← sub_mul, abs_mul, abs_of_nonneg ((treeKernel π x y).nonneg t)]
      simp_rw [hpt, ← mul_sum, (treeKernel π x y).sum_one, mul_one]
    rw [h1, h2, Fintype.sum_prod_type]; ring
  have hZ : |totalMass P a b - totalMass P a' b'| ≤
      ∑ z : X × Y, |likelihoodTable P a b z.1 z.2 - likelihoodTable P a' b' z.1 z.2| := by
    have hsub : totalMass P a b - totalMass P a' b' =
        ∑ z : X × Y, (likelihoodTable P a b z.1 z.2 - likelihoodTable P a' b' z.1 z.2) := by
      rw [Fintype.sum_prod_type]; unfold totalMass; simp_rw [← sum_sub_distrib]
    rw [hsub]
    exact abs_sum_le_sum_abs _ _
  linarith

/-- Total variation distance between `augDistXYT` at `(a, b)` and `(a', b')` is at most
`‖u_s - u_{s'}‖₁ ≤ min(1, 2v)`. -/
lemma tvDistance_augDistXYT_le (P : ProbDist (X × Y)) (a a' : ProbDist X) (b b' : ProbDist Y)
    {q : ℕ} {turn : Bool} (π : AltTree X Y q turn) {v : ℝ} (hv : 0 ≤ v)
    (ha : ∀ x, |a.pmf x - a'.pmf x| ≤ v) (hb : ∀ y, |b.pmf y - b'.pmf y| ≤ v) :
    tvDistance (augDistXYT P a b π) (augDistXYT P a' b' π) ≤ min 1 (2 * v) := by
  exact (tvDistance_augDistXYT_le_l1 P a a' b b' π).trans (likelihoodTable_l1_modulus P a a' b b' hv ha hb)

private lemma expected_diff_le_tvDistance_mul {α : Type*} [Fintype α]
    (R₁ R₂ : ProbDist α) (f : α → ℝ) {Dmax : ℝ}
    (hf : ∀ z, 0 ≤ f z ∧ f z ≤ Dmax) :
    |(∑ z, R₁.pmf z * f z) - (∑ z, R₂.pmf z * f z)| ≤ tvDistance R₁ R₂ * Dmax := by
  have hsub : (∑ z, R₁.pmf z * f z) - (∑ z, R₂.pmf z * f z) =
      ∑ z, (R₁.pmf z - R₂.pmf z) * f z := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun z _ => by ring
  rw [hsub, abs_le]
  constructor
  · calc -(tvDistance R₁ R₂ * Dmax)
        = -((∑ z, max (R₂.pmf z - R₁.pmf z) 0) * Dmax) := by
          rw [← tvDistance_eq_sum_pos R₂ R₁, tvDistance_comm]
      _ = ∑ z, -(max (R₂.pmf z - R₁.pmf z) 0 * Dmax) := by rw [sum_mul, Finset.sum_neg_distrib]
      _ ≤ ∑ z, (R₁.pmf z - R₂.pmf z) * f z := by
          refine sum_le_sum fun z _ => ?_
          rcases le_total (R₁.pmf z) (R₂.pmf z) with h | h
          · rw [max_eq_left (by linarith)]; nlinarith [(hf z).1, (hf z).2]
          · rw [max_eq_right (by linarith)]; nlinarith [(hf z).1, (hf z).2]
  · calc ∑ z, (R₁.pmf z - R₂.pmf z) * f z
        ≤ ∑ z, max (R₁.pmf z - R₂.pmf z) 0 * Dmax := by
          refine sum_le_sum fun z _ => ?_
          rcases le_total (R₁.pmf z) (R₂.pmf z) with h | h
          · rw [max_eq_right (by linarith)]; nlinarith [(hf z).1, (hf z).2]
          · rw [max_eq_left (by linarith)]; nlinarith [(hf z).1, (hf z).2]
      _ = tvDistance R₁ R₂ * Dmax := by rw [← sum_mul, ← tvDistance_eq_sum_pos R₁ R₂]

/-- Uniform tree payoff continuity bound from an `L¹` bound on `likelihoodTable`:
if `∑ |u_s - u_{s'}| ≤ 2 v` (with `0 ≤ v`), then `|treePayoff(a, b, π) - treePayoff(a', b', π)| ≤ ω_λ(v)`. -/
theorem treePayoff_continuity_of_l1 [Nonempty X] [Nonempty Y]
    (P : ProbDist (X × Y)) (d₁ : X → X → ℝ) (d₂ : Y → Y → ℝ)
    {Dmax₁ Dmax₂ : ℝ} (hd₁ : ∀ x x', 0 ≤ d₁ x x' ∧ d₁ x x' ≤ Dmax₁)
    (hd₂ : ∀ y y', 0 ≤ d₂ y y' ∧ d₂ y y' ≤ Dmax₂)
    {lam : ℝ × ℝ} (hlam : 0 ≤ lam)
    (a a' : ProbDist X) (b b' : ProbDist Y) {v : ℝ} (_hv : 0 ≤ v)
    (hL1 : ∑ z : X × Y, |likelihoodTable P a b z.1 z.2 - likelihoodTable P a' b' z.1 z.2| ≤ min 1 (2 * v))
    {q : ℕ} {turn : Bool} (π : AltTree X Y q turn) :
    |treePayoff P d₁ d₂ lam a b π - treePayoff P d₁ d₂ lam a' b' π| ≤
      omegaModulus (A0Const X Y Dmax₁ Dmax₂ lam) v := by
  set P₁ := augDistXYT P a b π
  set P₂ := augDistXYT P a' b' π
  set Q₁ := augDistYXT P a b π
  set Q₂ := augDistYXT P a' b' π
  set v_tv := tvDistance P₁ P₂
  have hv_le : v_tv ≤ min 1 (2 * v) := (tvDistance_augDistXYT_le_l1 P a a' b b' π).trans hL1
  have hv0 : 0 ≤ v_tv := tvDistance_nonneg P₁ P₂
  have hv1 : v_tv ≤ 1 := tvDistance_le_one P₁ P₂
  -- `tvDistance Q₁ Q₂ = v_tv` since `Q_i` is a bijection pushforward of `P_i`
  have htvQ : tvDistance Q₁ Q₂ = v_tv := by
    let e : (Option X × (Option Y × Option (LeafType π))) ≃
        (Option Y × (Option X × Option (LeafType π))) :=
      { toFun := fun w => (w.2.1, (w.1, w.2.2))
        invFun := fun w => (w.2.1, (w.1, w.2.2))
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    have hpmf : ∀ (R : ProbDist (Option X × (Option Y × Option (LeafType π)))) w,
        (R.map e).pmf w = R.pmf (e.symm w) := by
      intro R w; classical
      unfold ProbDist.map; dsimp only
      rw [Finset.sum_eq_single (e.symm w)]
      · simp
      · intro w' _ hne; have : e w' ≠ w := fun h => hne (e.symm_apply_eq.mpr h.symm).symm; simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    unfold tvDistance Q₁ Q₂ augDistYXT
    congr 1
    simp_rw [show (fun w : Option X × (Option Y × Option (LeafType π)) => (w.2.1, (w.1, w.2.2))) = e from rfl,
      hpmf]
    exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
  -- Entropy differences
  have hsP₁ : ∀ ox oy ot, ox.isNone ≠ oy.isNone → P₁.pmf (ox, (oy, ot)) = 0 := by
    intro ox oy ot h; cases ox <;> cases oy <;> cases ot <;> simp_all [P₁, augDistXYT]
  have hsP₂ : ∀ ox oy ot, ox.isNone ≠ oy.isNone → P₂.pmf (ox, (oy, ot)) = 0 := by
    intro ox oy ot h; cases ox <;> cases oy <;> cases ot <;> simp_all [P₂, augDistXYT]
  have hsQ₁ : ∀ oy ox ot, oy.isNone ≠ ox.isNone → Q₁.pmf (oy, (ox, ot)) = 0 := by
    intro oy ox ot h
    have hpmf : Q₁.pmf (oy, (ox, ot)) = P₁.pmf (ox, (oy, ot)) := by
      classical
      unfold Q₁ augDistYXT ProbDist.map; dsimp only
      rw [Finset.sum_eq_single (ox, (oy, ot))]
      · simp [P₁]
      · intro ⟨ox', oy', ot'⟩ _ hne
        have : ¬ (oy' = oy ∧ ox' = ox ∧ ot' = ot) := by
          rintro ⟨rfl, rfl, rfl⟩; exact hne rfl
        simp [this]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    rw [hpmf]; exact hsP₁ ox oy ot h.symm
  have hsQ₂ : ∀ oy ox ot, oy.isNone ≠ ox.isNone → Q₂.pmf (oy, (ox, ot)) = 0 := by
    intro oy ox ot h
    have hpmf : Q₂.pmf (oy, (ox, ot)) = P₂.pmf (ox, (oy, ot)) := by
      classical
      unfold Q₂ augDistYXT ProbDist.map; dsimp only
      rw [Finset.sum_eq_single (ox, (oy, ot))]
      · simp [P₂]
      · intro ⟨ox', oy', ot'⟩ _ hne
        have : ¬ (oy' = oy ∧ ox' = ox ∧ ot' = ot) := by
          rintro ⟨rfl, rfl, rfl⟩; exact hne rfl
        simp [this]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    rw [hpmf]; exact hsP₂ ox oy ot h.symm
  have hH1 := condEntropy_paired_dummy_diff_le P₁ P₂ hsP₁ hsP₂
  have hH2 := condEntropy_paired_dummy_diff_le Q₁ Q₂ hsQ₁ hsQ₂
  rw [htvQ] at hH2
  -- Distortion differences: `|E_{P₁}[f] - E_{P₂}[f]| ≤ v_tv * Dmax` for any `0 ≤ f ≤ Dmax`
  have hDmax1 : 0 ≤ Dmax₁ := (hd₁ (Classical.arbitrary X) (Classical.arbitrary X)).1.trans
    (hd₁ (Classical.arbitrary X) (Classical.arbitrary X)).2
  have hDmax2 : 0 ≤ Dmax₂ := (hd₂ (Classical.arbitrary Y) (Classical.arbitrary Y)).1.trans
    (hd₂ (Classical.arbitrary Y) (Classical.arbitrary Y)).2
  let f₁ : Option X × (Option Y × Option (LeafType π)) → ℝ := fun
    | (some x, (some y, some t)) => d₁ x (treeDec1 π t y)
    | _ => 0
  let f₂ : Option X × (Option Y × Option (LeafType π)) → ℝ := fun
    | (some x, (some y, some t)) => d₂ y (treeDec2 π t x)
    | _ => 0
  have hf₁ : ∀ w, 0 ≤ f₁ w ∧ f₁ w ≤ Dmax₁ := fun w => by
    rcases w with ⟨ox, oy, ot⟩
    cases ox <;> cases oy <;> cases ot <;> simp [f₁, hDmax1, hd₁]
  have hf₂ : ∀ w, 0 ≤ f₂ w ∧ f₂ w ≤ Dmax₂ := fun w => by
    rcases w with ⟨ox, oy, ot⟩
    cases ox <;> cases oy <;> cases ot <;> simp [f₂, hDmax2, hd₂]
  have hD1_eq : ∀ a₀ b₀, treeDist1Unnorm P d₁ a₀ b₀ π = ∑ w, (augDistXYT P a₀ b₀ π).pmf w * f₁ w := by
    intro a₀ b₀
    rw [treeDist1Unnorm_eq_leafSum, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Fintype.sum_option]
    simp only [augDistXYT, f₁, mul_zero, sum_const_zero, add_zero, zero_add]
    calc ∑ t : LeafType π, ∑ x : X, ∑ y : Y, _
        = ∑ x : X, ∑ t : LeafType π, ∑ y : Y, _ := sum_comm
      _ = ∑ x : X, ∑ y : Y, ∑ t : LeafType π, _ := sum_congr rfl fun x _ => sum_comm
  have hD2_eq : ∀ a₀ b₀, treeDist2Unnorm P d₂ a₀ b₀ π = ∑ w, (augDistXYT P a₀ b₀ π).pmf w * f₂ w := by
    intro a₀ b₀
    rw [treeDist2Unnorm_eq_leafSum, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Fintype.sum_option]
    simp only [augDistXYT, f₂, mul_zero, sum_const_zero, add_zero, zero_add]
    calc ∑ t : LeafType π, ∑ x : X, ∑ y : Y, _
        = ∑ x : X, ∑ t : LeafType π, ∑ y : Y, _ := sum_comm
      _ = ∑ x : X, ∑ y : Y, ∑ t : LeafType π, _ := sum_congr rfl fun x _ => sum_comm
  have hD1_diff : |treeDist1Unnorm P d₁ a b π - treeDist1Unnorm P d₁ a' b' π| ≤ v_tv * Dmax₁ := by
    rw [hD1_eq a b, hD1_eq a' b']
    exact expected_diff_le_tvDistance_mul P₁ P₂ f₁ hf₁
  have hD2_diff : |treeDist2Unnorm P d₂ a b π - treeDist2Unnorm P d₂ a' b' π| ≤ v_tv * Dmax₂ := by
    rw [hD2_eq a b, hD2_eq a' b']
    exact expected_diff_le_tvDistance_mul P₁ P₂ f₂ hf₂
  -- Combine all four terms
  have hXpos : 0 < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hYpos : 0 < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hlogK : log2 (Fintype.card X : ℝ) + log2 (Fintype.card Y : ℝ) =
      log2 (Fintype.card X * Fintype.card Y : ℝ) := (log2_mul_pos hXpos hYpos).symm
  have hA0_nonneg : 0 ≤ A0Const X Y Dmax₁ Dmax₂ lam := by
    unfold A0Const
    have hK : 1 ≤ (Fintype.card X * Fintype.card Y : ℝ) := by
      exact_mod_cast Nat.mul_pos Fintype.card_pos Fintype.card_pos
    have hl : 0 ≤ log2 (Fintype.card X * Fintype.card Y : ℝ) := by
      unfold log2; exact div_nonneg (Real.log_nonneg hK) (Real.log_pos (by norm_num)).le
    linarith [mul_nonneg hlam.1 hDmax1, mul_nonneg hlam.2 hDmax2]
  have hbin : binaryEntropy v_tv ≤ binaryEntropy (min (2 * v) (1 / 2)) :=
    binaryEntropy_le_min_half hv0 hv1 (hv_le.trans (min_le_right _ _))
  unfold treePayoff omegaModulus A0Const
  rw [treeResidualEntropy_eq_augDist P a b π, treeResidualEntropy_eq_augDist P a' b' π]
  have htri : |(condEntropy P₁ + condEntropy Q₁ - lam.1 * treeDist1Unnorm P d₁ a b π -
      lam.2 * treeDist2Unnorm P d₂ a b π) -
      (condEntropy P₂ + condEntropy Q₂ - lam.1 * treeDist1Unnorm P d₁ a' b' π -
      lam.2 * treeDist2Unnorm P d₂ a' b' π)| ≤
      |condEntropy P₁ - condEntropy P₂| + |condEntropy Q₁ - condEntropy Q₂| +
      lam.1 * |treeDist1Unnorm P d₁ a b π - treeDist1Unnorm P d₁ a' b' π| +
      lam.2 * |treeDist2Unnorm P d₂ a b π - treeDist2Unnorm P d₂ a' b' π| := by
    have hEq : (condEntropy P₁ + condEntropy Q₁ - lam.1 * treeDist1Unnorm P d₁ a b π -
        lam.2 * treeDist2Unnorm P d₂ a b π) -
        (condEntropy P₂ + condEntropy Q₂ - lam.1 * treeDist1Unnorm P d₁ a' b' π -
        lam.2 * treeDist2Unnorm P d₂ a' b' π) =
        ((condEntropy P₁ - condEntropy P₂) + (condEntropy Q₁ - condEntropy Q₂)) +
        ((-lam.1 * (treeDist1Unnorm P d₁ a b π - treeDist1Unnorm P d₁ a' b' π)) +
         (-lam.2 * (treeDist2Unnorm P d₂ a b π - treeDist2Unnorm P d₂ a' b' π))) := by ring
    rw [hEq]
    calc _ ≤ |(condEntropy P₁ - condEntropy P₂) + (condEntropy Q₁ - condEntropy Q₂)| +
              |(-lam.1 * (treeDist1Unnorm P d₁ a b π - treeDist1Unnorm P d₁ a' b' π)) +
               (-lam.2 * (treeDist2Unnorm P d₂ a b π - treeDist2Unnorm P d₂ a' b' π))| := abs_add_le _ _
      _ ≤ (|condEntropy P₁ - condEntropy P₂| + |condEntropy Q₁ - condEntropy Q₂|) +
          (|-lam.1 * (treeDist1Unnorm P d₁ a b π - treeDist1Unnorm P d₁ a' b' π)| +
           |-lam.2 * (treeDist2Unnorm P d₂ a b π - treeDist2Unnorm P d₂ a' b' π)|) :=
          add_le_add (abs_add_le _ _) (abs_add_le _ _)
      _ = _ := by
          simp only [abs_mul, abs_neg, abs_of_nonneg hlam.1, abs_of_nonneg hlam.2]
          ring
  have h1 := mul_le_mul_of_nonneg_left hD1_diff hlam.1
  have h2 := mul_le_mul_of_nonneg_left hD2_diff hlam.2
  have h3 := mul_le_mul_of_nonneg_left hv_le hA0_nonneg
  unfold A0Const at h3
  have hHsum : |condEntropy P₁ - condEntropy P₂| + |condEntropy Q₁ - condEntropy Q₂| ≤
      v_tv * log2 (Fintype.card X * Fintype.card Y : ℝ) + 2 * binaryEntropy v_tv := by
    have : v_tv * log2 (Fintype.card X : ℝ) + v_tv * log2 (Fintype.card Y : ℝ) =
        v_tv * log2 (Fintype.card X * Fintype.card Y : ℝ) := by rw [← mul_add, hlogK]
    linarith [hH1, hH2]
  have hA0eq : (log2 (Fintype.card X * Fintype.card Y : ℝ) + lam.1 * Dmax₁ + lam.2 * Dmax₂) * v_tv =
      v_tv * log2 (Fintype.card X * Fintype.card Y : ℝ) + lam.1 * (v_tv * Dmax₁) + lam.2 * (v_tv * Dmax₂) := by
    ring
  linarith [htri, hHsum, h1, h2, h3, hA0eq, hbin]

/-- Uniform tree payoff continuity bound: for any `π : AltTree X Y q turn`,
`|treePayoff(a, b, π) - treePayoff(a', b', π)| ≤ ω_λ(v)`. -/
theorem treePayoff_continuity [Nonempty X] [Nonempty Y]
    (P : ProbDist (X × Y)) (d₁ : X → X → ℝ) (d₂ : Y → Y → ℝ)
    {Dmax₁ Dmax₂ : ℝ} (hd₁ : ∀ x x', 0 ≤ d₁ x x' ∧ d₁ x x' ≤ Dmax₁)
    (hd₂ : ∀ y y', 0 ≤ d₂ y y' ∧ d₂ y y' ≤ Dmax₂)
    {lam : ℝ × ℝ} (hlam : 0 ≤ lam)
    (a a' : ProbDist X) (b b' : ProbDist Y) {v : ℝ} (hv : 0 ≤ v)
    (ha : ∀ x, |a.pmf x - a'.pmf x| ≤ v) (hb : ∀ y, |b.pmf y - b'.pmf y| ≤ v)
    {q : ℕ} {turn : Bool} (π : AltTree X Y q turn) :
    |treePayoff P d₁ d₂ lam a b π - treePayoff P d₁ d₂ lam a' b' π| ≤
      omegaModulus (A0Const X Y Dmax₁ Dmax₂ lam) v :=
  treePayoff_continuity_of_l1 P d₁ d₂ hd₁ hd₂ hlam a a' b b' hv
    (likelihoodTable_l1_modulus P a a' b b' hv ha hb) π

/-- `L¹`-likelihood continuity modulus for `F_λ`, `G_alt`, and `sconc(F_λ)` (used for Eq. (20) `ω_λ^{aff}`). -/
theorem lemma1_l1_continuity_modulus [Nonempty X] [Nonempty Y]
    (P : ProbDist (X × Y)) (d₁ : X → X → ℝ) (d₂ : Y → Y → ℝ)
    {Dmax₁ Dmax₂ : ℝ} (hd₁ : ∀ x x', 0 ≤ d₁ x x' ∧ d₁ x x' ≤ Dmax₁)
    (hd₂ : ∀ y y', 0 ≤ d₂ y y' ∧ d₂ y y' ≤ Dmax₂)
    {lam : ℝ × ℝ} (hlam : 0 ≤ lam)
    (a a' : ProbDist X) (b b' : ProbDist Y) {bv : ℝ} (hbv : 0 ≤ bv)
    (hL1 : ∑ z : X × Y, |likelihoodTable P a b z.1 z.2 - likelihoodTable P a' b' z.1 z.2| ≤ min 1 bv) :
    let F := terminalReward P d₁ d₂ lam
    let ω := omegaModulus (A0Const X Y Dmax₁ Dmax₂ lam) (bv / 2)
    |F a b - F a' b'| ≤ ω ∧ |sconc F a b - sconc F a' b'| ≤ ω := by
  dsimp only
  have hd₁0 : ∀ x x', 0 ≤ d₁ x x' := fun x x' => (hd₁ x x').1
  have hd₂0 : ∀ y y', 0 ≤ d₂ y y' := fun y y' => (hd₂ y y').1
  have h2 : 2 * (bv / 2) = bv := by ring
  have hL1' : ∑ z : X × Y, |likelihoodTable P a b z.1 z.2 - likelihoodTable P a' b' z.1 z.2| ≤ min 1 (2 * (bv / 2)) := by
    rwa [h2]
  have hL1_sym : ∑ z : X × Y, |likelihoodTable P a' b' z.1 z.2 - likelihoodTable P a b z.1 z.2| ≤ min 1 (2 * (bv / 2)) := by
    have heq : ∑ z : X × Y, |likelihoodTable P a' b' z.1 z.2 - likelihoodTable P a b z.1 z.2| =
        ∑ z : X × Y, |likelihoodTable P a b z.1 z.2 - likelihoodTable P a' b' z.1 z.2| :=
      Finset.sum_congr rfl fun z _ => abs_sub_comm _ _
    rwa [heq]
  have hG : ∀ (q : ℕ) (turn : Bool),
      |G_alt (terminalReward P d₁ d₂ lam) q turn a b -
        G_alt (terminalReward P d₁ d₂ lam) q turn a' b'| ≤
      omegaModulus (A0Const X Y Dmax₁ Dmax₂ lam) (bv / 2) := by
    intro q turn
    have hdir : ∀ (a₁ a₂ : ProbDist X) (b₁ b₂ : ProbDist Y),
        (∑ z : X × Y, |likelihoodTable P a₁ b₁ z.1 z.2 - likelihoodTable P a₂ b₂ z.1 z.2| ≤ min 1 (2 * (bv / 2))) →
        G_alt (terminalReward P d₁ d₂ lam) q turn a₁ b₁ ≤
          G_alt (terminalReward P d₁ d₂ lam) q turn a₂ b₂ +
            omegaModulus (A0Const X Y Dmax₁ Dmax₂ lam) (bv / 2) := by
      intro a₁ a₂ b₁ b₂ hL
      rw [G_alt_eq_sSup_treePayoff P d₁ d₂ hd₁0 hd₂0 hlam q turn a₁ b₁,
          G_alt_eq_sSup_treePayoff P d₁ d₂ hd₁0 hd₂0 hlam q turn a₂ b₂]
      apply csSup_le (treePayoff_set_nonempty P d₁ d₂ lam q turn a₁ b₁)
      rintro _ ⟨π, rfl⟩
      have hdiff := treePayoff_continuity_of_l1 P d₁ d₂ hd₁ hd₂ hlam a₁ a₂ b₁ b₂ (by linarith) hL π
      have hle : treePayoff P d₁ d₂ lam a₂ b₂ π ≤
          sSup { r : ℝ | ∃ π' : AltTree X Y q turn, r = treePayoff P d₁ d₂ lam a₂ b₂ π' } :=
        le_csSup (treePayoff_set_bddAbove P d₁ d₂ hd₁0 hd₂0 hlam q turn a₂ b₂) ⟨π, rfl⟩
      linarith [(abs_le.mp hdiff).2]
    rw [abs_le]
    exact ⟨by linarith [hdir a' a b' b hL1_sym], by linarith [hdir a a' b b' hL1']⟩
  refine ⟨hG 0 true, ?_⟩
  set M := log2 (Fintype.card X * Fintype.card Y : ℝ)
  have hM : ∀ a₀ b₀, terminalReward P d₁ d₂ lam a₀ b₀ ≤ M :=
    terminalReward_le_log2_card P d₁ d₂ hd₁0 hd₂0 hlam
  rw [sconc_eq_iSup_H_alt hM a b, sconc_eq_iSup_H_alt hM a' b', abs_le]
  have hbdd1 : BddAbove (Set.range fun r : ℕ => H_alt (terminalReward P d₁ d₂ lam) r a b) :=
    ⟨M, by rintro _ ⟨r, rfl⟩; exact H_alt_le_const hM r a b⟩
  have hbdd2 : BddAbove (Set.range fun r : ℕ => H_alt (terminalReward P d₁ d₂ lam) r a' b') :=
    ⟨M, by rintro _ ⟨r, rfl⟩; exact H_alt_le_const hM r a' b'⟩
  have hH : ∀ r : ℕ, |H_alt (terminalReward P d₁ d₂ lam) r a b -
      H_alt (terminalReward P d₁ d₂ lam) r a' b'| ≤
      omegaModulus (A0Const X Y Dmax₁ Dmax₂ lam) (bv / 2) := fun r => by
    rw [H_alt_eq_G_alt]; exact hG r _
  constructor
  · have : (⨆ r : ℕ, H_alt (terminalReward P d₁ d₂ lam) r a' b') ≤
        (⨆ r : ℕ, H_alt (terminalReward P d₁ d₂ lam) r a b) +
          omegaModulus (A0Const X Y Dmax₁ Dmax₂ lam) (bv / 2) := by
      apply ciSup_le fun r => ?_
      linarith [(abs_le.mp (hH r)).1, le_ciSup hbdd1 r]
    linarith
  · have : (⨆ r : ℕ, H_alt (terminalReward P d₁ d₂ lam) r a b) ≤
        (⨆ r : ℕ, H_alt (terminalReward P d₁ d₂ lam) r a' b') +
          omegaModulus (A0Const X Y Dmax₁ Dmax₂ lam) (bv / 2) := by
      apply ciSup_le fun r => ?_
      linarith [(abs_le.mp (hH r)).2, le_ciSup hbdd2 r]
    linarith

/-- **Lemma 1 (Dimension-Free Continuity Modulus)**:
`F_λ`, every `G_{λ, i}^{(q)}`, every `H_λ^{(r)}` and `H̃_λ^{(r)}`, and `G_λ = sconc(F_λ)`
all share the continuity modulus `ω_λ` with respect to `‖·‖_∞^{full}` on `S = Δ_k × Δ_ℓ`. -/
theorem lemma1_dimension_free_continuity_modulus [Nonempty X] [Nonempty Y]
    (P : ProbDist (X × Y)) (d₁ : X → X → ℝ) (d₂ : Y → Y → ℝ)
    {Dmax₁ Dmax₂ : ℝ} (hd₁ : ∀ x x', 0 ≤ d₁ x x' ∧ d₁ x x' ≤ Dmax₁)
    (hd₂ : ∀ y y', 0 ≤ d₂ y y' ∧ d₂ y y' ≤ Dmax₂)
    {lam : ℝ × ℝ} (hlam : 0 ≤ lam)
    (a a' : ProbDist X) (b b' : ProbDist Y) {v : ℝ} (hv : 0 ≤ v)
    (ha : ∀ x, |a.pmf x - a'.pmf x| ≤ v) (hb : ∀ y, |b.pmf y - b'.pmf y| ≤ v) :
    let F := terminalReward P d₁ d₂ lam
    let ω := omegaModulus (A0Const X Y Dmax₁ Dmax₂ lam) v
    |F a b - F a' b'| ≤ ω ∧
    (∀ (q : ℕ) (turn : Bool), |G_alt F q turn a b - G_alt F q turn a' b'| ≤ ω) ∧
    (∀ r : ℕ, |H_alt F r a b - H_alt F r a' b'| ≤ ω) ∧
    (∀ r : ℕ, |H_alt_tilde F r a b - H_alt_tilde F r a' b'| ≤ ω) ∧
    |sconc F a b - sconc F a' b'| ≤ ω := by
  dsimp only
  have hd₁0 : ∀ x x', 0 ≤ d₁ x x' := fun x x' => (hd₁ x x').1
  have hd₂0 : ∀ y y', 0 ≤ d₂ y y' := fun y y' => (hd₂ y y').1
  have hG : ∀ (q : ℕ) (turn : Bool),
      |G_alt (terminalReward P d₁ d₂ lam) q turn a b -
        G_alt (terminalReward P d₁ d₂ lam) q turn a' b'| ≤
      omegaModulus (A0Const X Y Dmax₁ Dmax₂ lam) v := by
    intro q turn
    have hdir : ∀ (a₁ a₂ : ProbDist X) (b₁ b₂ : ProbDist Y),
        (∀ x, |a₁.pmf x - a₂.pmf x| ≤ v) → (∀ y, |b₁.pmf y - b₂.pmf y| ≤ v) →
        G_alt (terminalReward P d₁ d₂ lam) q turn a₁ b₁ ≤
          G_alt (terminalReward P d₁ d₂ lam) q turn a₂ b₂ +
            omegaModulus (A0Const X Y Dmax₁ Dmax₂ lam) v := by
      intro a₁ a₂ b₁ b₂ ha' hb'
      rw [G_alt_eq_sSup_treePayoff P d₁ d₂ hd₁0 hd₂0 hlam q turn a₁ b₁,
          G_alt_eq_sSup_treePayoff P d₁ d₂ hd₁0 hd₂0 hlam q turn a₂ b₂]
      apply csSup_le (treePayoff_set_nonempty P d₁ d₂ lam q turn a₁ b₁)
      rintro _ ⟨π, rfl⟩
      have hdiff := treePayoff_continuity P d₁ d₂ hd₁ hd₂ hlam a₁ a₂ b₁ b₂ hv ha' hb' π
      have hle : treePayoff P d₁ d₂ lam a₂ b₂ π ≤
          sSup { r : ℝ | ∃ π' : AltTree X Y q turn, r = treePayoff P d₁ d₂ lam a₂ b₂ π' } :=
        le_csSup (treePayoff_set_bddAbove P d₁ d₂ hd₁0 hd₂0 hlam q turn a₂ b₂) ⟨π, rfl⟩
      linarith [(abs_le.mp hdiff).2]
    rw [abs_le]
    have ha_sym : ∀ x, |a'.pmf x - a.pmf x| ≤ v := fun x => by rw [abs_sub_comm]; exact ha x
    have hb_sym : ∀ y, |b'.pmf y - b.pmf y| ≤ v := fun y => by rw [abs_sub_comm]; exact hb y
    constructor
    · linarith [hdir a' a b' b ha_sym hb_sym]
    · linarith [hdir a a' b b' ha hb]
  have hH : ∀ r : ℕ, |H_alt (terminalReward P d₁ d₂ lam) r a b -
      H_alt (terminalReward P d₁ d₂ lam) r a' b'| ≤
      omegaModulus (A0Const X Y Dmax₁ Dmax₂ lam) v := fun r => by
    rw [H_alt_eq_G_alt]; exact hG r _
  have hHt : ∀ r : ℕ, |H_alt_tilde (terminalReward P d₁ d₂ lam) r a b -
      H_alt_tilde (terminalReward P d₁ d₂ lam) r a' b'| ≤
      omegaModulus (A0Const X Y Dmax₁ Dmax₂ lam) v := fun r => by
    rw [H_alt_tilde_eq_G_alt]; exact hG r _
  refine ⟨hG 0 true, hG, hH, hHt, ?_⟩
  set M := log2 (Fintype.card X * Fintype.card Y : ℝ)
  have hM : ∀ a₀ b₀, terminalReward P d₁ d₂ lam a₀ b₀ ≤ M :=
    terminalReward_le_log2_card P d₁ d₂ hd₁0 hd₂0 hlam
  rw [sconc_eq_iSup_H_alt hM a b, sconc_eq_iSup_H_alt hM a' b', abs_le]
  have hbdd1 : BddAbove (Set.range fun r : ℕ => H_alt (terminalReward P d₁ d₂ lam) r a b) :=
    ⟨M, by rintro _ ⟨r, rfl⟩; exact H_alt_le_const hM r a b⟩
  have hbdd2 : BddAbove (Set.range fun r : ℕ => H_alt (terminalReward P d₁ d₂ lam) r a' b') :=
    ⟨M, by rintro _ ⟨r, rfl⟩; exact H_alt_le_const hM r a' b'⟩
  constructor
  · have : (⨆ r : ℕ, H_alt (terminalReward P d₁ d₂ lam) r a' b') ≤
        (⨆ r : ℕ, H_alt (terminalReward P d₁ d₂ lam) r a b) +
          omegaModulus (A0Const X Y Dmax₁ Dmax₂ lam) v := by
      apply ciSup_le fun r => ?_
      have hr := (abs_le.mp (hH r)).1
      have hle := le_ciSup hbdd1 r
      linarith
    linarith
  · have : (⨆ r : ℕ, H_alt (terminalReward P d₁ d₂ lam) r a b) ≤
        (⨆ r : ℕ, H_alt (terminalReward P d₁ d₂ lam) r a' b') +
          omegaModulus (A0Const X Y Dmax₁ Dmax₂ lam) v := by
      apply ciSup_le fun r => ?_
      have hr := (abs_le.mp (hH r)).2
      have hle := le_ciSup hbdd2 r
      linarith
    linarith

end ContinuityModulus

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
