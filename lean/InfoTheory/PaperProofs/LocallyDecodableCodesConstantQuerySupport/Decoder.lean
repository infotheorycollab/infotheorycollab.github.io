import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-! Adaptive oracle model. The bit, tree and decoder definitions and basic identities
are adapted from Ldc3QueryBlocklengthBoundsSupport/Core, with a minimal import set. -/

noncomputable section
open scoped Classical BigOperators
namespace InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
open Finset



/-- Map binary bits `{false, true}` to `{+1, -1}` via `false ↦ 1`, `true ↦ -1`. -/
def bitSign (b : Bool) : ℝ := if b then -1 else 1

@[simp] lemma bitSign_false : bitSign false = 1 := rfl
@[simp] lemma bitSign_true : bitSign true = -1 := rfl

lemma bitSign_mul_self (b : Bool) : bitSign b * bitSign b = 1 := by
  cases b <;> norm_num [bitSign]

lemma bitSign_sq (b : Bool) : (bitSign b) ^ 2 = 1 := by
  cases b <;> norm_num [bitSign]

lemma abs_bitSign (b : Bool) : |bitSign b| = 1 := by
  cases b <;> norm_num [bitSign]

lemma bitSign_xor (a b : Bool) : bitSign (xor a b) = bitSign a * bitSign b := by
  cases a <;> cases b <;> norm_num [bitSign]

lemma indicator_eq_bitSign (a b : Bool) :
    (if a = b then (1 : ℝ) else 0) = (1 + bitSign a * bitSign b) / 2 := by
  cases a <;> cases b <;> norm_num [bitSign]

/-- Hamming distance between two binary words of length `n`. -/
def hammingDist {n : ℕ} (x y : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun j => x j ≠ y j).card

lemma hammingDist_self {n : ℕ} (x : Fin n → Bool) : hammingDist x x = 0 := by
  simp [hammingDist]

lemma hammingDist_comm {n : ℕ} (x y : Fin n → Bool) : hammingDist x y = hammingDist y x := by
  simp only [hammingDist, ne_comm]

/-- Deterministic binary decision tree querying coordinates in `Fin n`. -/
inductive DecisionTree (n : ℕ) : Type
  | leaf (out : Bool) : DecisionTree n
  | query (pos : Fin n) (left right : DecisionTree n) : DecisionTree n

namespace DecisionTree

/-- Depth (maximum number of queries) of a decision tree. -/
def depth {n : ℕ} : DecisionTree n → ℕ
  | leaf _ => 0
  | query _ l r => 1 + max l.depth r.depth

/-- Evaluate a decision tree on an oracle word `y : Fin n → Bool`.
    `false` branches left, `true` branches right. -/
def eval {n : ℕ} : DecisionTree n → (Fin n → Bool) → Bool
  | leaf o, _ => o
  | query j l r, y => if y j then r.eval y else l.eval y

end DecisionTree

/-- A randomized adaptive `q`-query decoder for a `k`-bit message and `n`-bit codeword. -/
structure RandAdaptiveDecoder (k n q : ℕ) where
  Ω : Type
  [finΩ : Fintype Ω]
  weight : Fin k → Ω → ℝ
  weight_nonneg : ∀ i ω, 0 ≤ weight i ω
  weight_sum : ∀ i, ∑ ω : Ω, weight i ω = 1
  tree : Fin k → Ω → DecisionTree n
  depth_le : ∀ i ω, (tree i ω).depth ≤ q

attribute [instance] RandAdaptiveDecoder.finΩ

/-- Probability that `D` outputs `target` on oracle word `y` for target coordinate `i`. -/
def RandAdaptiveDecoder.successProb {k n q : ℕ} (D : RandAdaptiveDecoder k n q)
    (i : Fin k) (y : Fin n → Bool) (target : Bool) : ℝ :=
  ∑ ω : D.Ω, D.weight i ω * if (D.tree i ω).eval y = target then 1 else 0

lemma RandAdaptiveDecoder.successProb_nonneg {k n q : ℕ} (D : RandAdaptiveDecoder k n q)
    (i : Fin k) (y : Fin n → Bool) (target : Bool) :
    0 ≤ D.successProb i y target := by
  apply Finset.sum_nonneg
  intro ω _
  apply mul_nonneg (D.weight_nonneg i ω)
  split_ifs <;> norm_num

lemma RandAdaptiveDecoder.successProb_le_one {k n q : ℕ} (D : RandAdaptiveDecoder k n q)
    (i : Fin k) (y : Fin n → Bool) (target : Bool) :
    D.successProb i y target ≤ 1 := by
  calc D.successProb i y target
      ≤ ∑ ω : D.Ω, D.weight i ω * 1 := by
        apply Finset.sum_le_sum
        intro ω _
        apply mul_le_mul_of_nonneg_left _ (D.weight_nonneg i ω)
        split_ifs <;> norm_num
    _ = 1 := by simp [D.weight_sum i]

lemma RandAdaptiveDecoder.successProb_eq_bitSign {k n q : ℕ} (D : RandAdaptiveDecoder k n q)
    (i : Fin k) (y : Fin n → Bool) (target : Bool) :
    D.successProb i y target =
      (1 + ∑ ω : D.Ω, D.weight i ω * (bitSign target * bitSign ((D.tree i ω).eval y))) / 2 := by
  unfold successProb
  have h1 : ∀ ω : D.Ω, D.weight i ω * (if (D.tree i ω).eval y = target then (1 : ℝ) else 0) =
      D.weight i ω / 2 + D.weight i ω * (bitSign target * bitSign ((D.tree i ω).eval y)) / 2 := by
    intro ω
    rw [indicator_eq_bitSign]
    ring
  simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_div, D.weight_sum i]
  ring

/-- Adaptive binary `(q, δ, s)` locally decodable code (worst-case correctness `≥ s` at radius `δ`). -/
def AdaptiveLDC {k n q : ℕ} (C : (Fin k → Bool) → (Fin n → Bool))
    (D : RandAdaptiveDecoder k n q) (δ s : ℝ) : Prop :=
  ∀ (i : Fin k) (x : Fin k → Bool) (y : Fin n → Bool),
    (hammingDist y (C x) : ℝ) ≤ δ * n → s ≤ D.successProb i y (x i)

open Lean in
run_cmd do
  for nm in #[``bitSign_mul_self, ``bitSign_sq, ``abs_bitSign, ``bitSign_xor, ``indicator_eq_bitSign, ``hammingDist_self, ``hammingDist_comm, ``RandAdaptiveDecoder.successProb_nonneg, ``RandAdaptiveDecoder.successProb_le_one, ``RandAdaptiveDecoder.successProb_eq_bitSign] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
end
