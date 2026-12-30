import Mathlib

open scoped BigOperators

namespace InfoTheory.PaperProofs.Ldc3QueryBlocklengthBounds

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

/-- Set of coordinates queried along the execution path on input `y`. -/
def queriedPath {n : ℕ} : DecisionTree n → (Fin n → Bool) → Finset (Fin n)
  | leaf _, _ => ∅
  | query j l r, y => insert j (if y j then r.queriedPath y else l.queriedPath y)

lemma card_queriedPath_le_depth {n : ℕ} (t : DecisionTree n) (y : Fin n → Bool) :
    (t.queriedPath y).card ≤ t.depth := by
  induction t with
  | leaf o => simp [queriedPath, depth]
  | query j l r ihl ihr =>
    simp only [queriedPath, depth]
    calc (insert j (if y j then r.queriedPath y else l.queriedPath y)).card
        ≤ (if y j then r.queriedPath y else l.queriedPath y).card + 1 := Finset.card_insert_le _ _
      _ ≤ max l.depth r.depth + 1 := by
          split_ifs
          · exact Nat.add_le_add_right (ihr.trans (le_max_right _ _)) 1
          · exact Nat.add_le_add_right (ihl.trans (le_max_left _ _)) 1
      _ = 1 + max l.depth r.depth := Nat.add_comm _ _

lemma eval_eq_of_eq_on_queriedPath {n : ℕ} (t : DecisionTree n) (y y' : Fin n → Bool)
    (h : ∀ j ∈ t.queriedPath y, y' j = y j) :
    t.eval y' = t.eval y := by
  induction t with
  | leaf o => rfl
  | query j l r ihl ihr =>
    have hj : y' j = y j := h j (Finset.mem_insert_self j _)
    simp only [eval, hj]
    split_ifs with hy
    · apply ihr
      intro u hu
      exact h u (Finset.mem_insert_of_mem (by simp [hy, hu]))
    · apply ihl
      intro u hu
      exact h u (Finset.mem_insert_of_mem (by simp [hy, hu]))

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

/-! ### Lemma 1: Injectivity -/

/-- **Lemma 1 (Injectivity)**: If a binary code `C : {0,1}^k → {0,1}^n` admits a randomized
    adaptive decoder with worst-case correctness `s > 1/2` at radius `δ ≥ 0`, then `C` is
    injective and `k ≤ n`. -/
theorem lem_injectivity {k n q : ℕ} {C : (Fin k → Bool) → (Fin n → Bool)}
    {D : RandAdaptiveDecoder k n q} {δ s : ℝ}
    (hδ : 0 ≤ δ) (hs : (1 : ℝ) / 2 < s) (hLDC : AdaptiveLDC C D δ s) :
    Function.Injective C ∧ k ≤ n := by
  have hinj : Function.Injective C := by
    intro x x' hEq
    by_contra hne
    have hne' : ∃ i : Fin k, x i ≠ x' i := by
      by_contra hall
      push_neg at hall
      exact hne (funext hall)
    rcases hne' with ⟨i, hi⟩
    have h0 : (hammingDist (C x) (C x) : ℝ) ≤ δ * n := by
      rw [hammingDist_self]; positivity
    have h0' : (hammingDist (C x) (C x') : ℝ) ≤ δ * n := by
      rw [hEq, hammingDist_self]; positivity
    have h1 : s ≤ D.successProb i (C x) (x i) := hLDC i x (C x) h0
    have h2 : s ≤ D.successProb i (C x) (x' i) := hLDC i x' (C x) h0'
    have hsum : D.successProb i (C x) (x i) + D.successProb i (C x) (x' i) = 1 := by
      unfold RandAdaptiveDecoder.successProb
      rw [← Finset.sum_add_distrib]
      have hterm : ∀ ω : D.Ω,
          D.weight i ω * (if (D.tree i ω).eval (C x) = x i then (1 : ℝ) else 0) +
          D.weight i ω * (if (D.tree i ω).eval (C x) = x' i then (1 : ℝ) else 0) =
          D.weight i ω := by
        intro ω
        cases hxi : x i <;> cases hx'i : x' i
        · exact absurd (hxi.trans hx'i.symm) hi
        · cases (D.tree i ω).eval (C x) <;> simp
        · cases (D.tree i ω).eval (C x) <;> simp
        · exact absurd (hxi.trans hx'i.symm) hi
      simp_rw [hterm, D.weight_sum i]
    linarith
  refine ⟨hinj, ?_⟩
  have hcard : Fintype.card (Fin k → Bool) ≤ Fintype.card (Fin n → Bool) :=
    Fintype.card_le_of_injective C hinj
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hcard

/-! ### Lemma 4: Pruned Adaptive Decision-Tree Expansion -/

namespace DecisionTree

/-- Prune a decision tree given a fixed set `S` (with constant values `cS`) and already-queried
    coordinates `seen`. -/
def prune {n : ℕ} (S : Finset (Fin n)) (cS : Fin n → Bool) (seen : Fin n → Option Bool) :
    DecisionTree n → DecisionTree n
  | leaf o => leaf o
  | query j l r =>
    if j ∈ S then
      if cS j then prune S cS seen r else prune S cS seen l
    else
      match seen j with
      | some true => prune S cS seen r
      | some false => prune S cS seen l
      | none =>
        query j
          (prune S cS (Function.update seen j (some false)) l)
          (prune S cS (Function.update seen j (some true)) r)

lemma depth_prune_le {n : ℕ} (S : Finset (Fin n)) (cS : Fin n → Bool)
    (seen : Fin n → Option Bool) (t : DecisionTree n) :
    (prune S cS seen t).depth ≤ t.depth := by
  induction t generalizing seen with
  | leaf o => simp [prune, depth]
  | query j l r ihl ihr =>
    simp only [prune]
    split_ifs
    · exact (ihr seen).trans (by simp [depth]; omega)
    · exact (ihl seen).trans (by simp [depth]; omega)
    · cases seen j with
      | none =>
        simp only [depth]
        have hl := ihl (Function.update seen j (some false))
        have hr := ihr (Function.update seen j (some true))
        omega
      | some b =>
        cases b
        · exact (ihl seen).trans (by simp [depth]; omega)
        · exact (ihr seen).trans (by simp [depth]; omega)

lemma eval_prune {n : ℕ} (S : Finset (Fin n)) (cS : Fin n → Bool)
    (seen : Fin n → Option Bool) (t : DecisionTree n) (y : Fin n → Bool)
    (hS : ∀ j ∈ S, y j = cS j) (hseen : ∀ j b, seen j = some b → y j = b) :
    (prune S cS seen t).eval y = t.eval y := by
  induction t generalizing seen with
  | leaf o => rfl
  | query j l r ihl ihr =>
    simp only [prune]
    split_ifs with hj hc
    · rw [ihr seen hseen]
      simp [eval, hS j hj, hc]
    · rw [ihl seen hseen]
      simp [eval, hS j hj, hc]
    · cases hsj : seen j with
      | none =>
        simp only [eval]
        split_ifs with hy
        · apply ihr
          intro u b hu
          by_cases huj : u = j
          · subst huj; simp at hu; exact hy.trans hu.symm
          · rw [Function.update_of_ne huj] at hu; exact hseen u b hu
        · apply ihl
          intro u b hu
          by_cases huj : u = j
          · subst huj; simp at hu; simp [hy, hu.symm]
          · rw [Function.update_of_ne huj] at hu; exact hseen u b hu
      | some b =>
        have hyb : y j = b := hseen j b hsj
        cases b
        · rw [ihl seen hseen]; simp [eval, hyb]
        · rw [ihr seen hseen]; simp [eval, hyb]

/-- Predicate asserting that every internal query in `t` is outside `S` and not repeated along
    any root-to-leaf path starting from `seen`. -/
def ValidPruned {n : ℕ} (S : Finset (Fin n)) :
    (Fin n → Option Bool) → DecisionTree n → Prop
  | _, leaf _ => True
  | seen, query j l r =>
      j ∉ S ∧ seen j = none ∧
      ValidPruned S (Function.update seen j (some false)) l ∧
      ValidPruned S (Function.update seen j (some true)) r

lemma validPruned_prune {n : ℕ} (S : Finset (Fin n)) (cS : Fin n → Bool)
    (seen : Fin n → Option Bool) (t : DecisionTree n) :
    ValidPruned S seen (prune S cS seen t) := by
  induction t generalizing seen with
  | leaf o => trivial
  | query j l r ihl ihr =>
    simp only [prune]
    split_ifs with hj
    · exact ihr seen
    · exact ihl seen
    · cases hsj : seen j with
      | none =>
        exact ⟨hj, hsj, ihl _, ihr _⟩
      | some b =>
        cases b
        · exact ihl seen
        · exact ihr seen

end DecisionTree

/-- Expansion of `∏ j ∈ Q, (1 + sgn j * bitSign (y j))` as a sum over `T ⊆ Q`. -/
lemma prod_one_add_mul_bitSign {n : ℕ} (Q : Finset (Fin n)) (sgn : Fin n → ℝ) (y : Fin n → Bool) :
    ∏ j ∈ Q, (1 + sgn j * bitSign (y j)) =
      ∑ T ∈ Q.powerset, (∏ j ∈ T, sgn j) * (∏ j ∈ T, bitSign (y j)) := by
  rw [Finset.prod_one_add]
  apply Finset.sum_congr rfl
  intro T _
  rw [Finset.prod_mul_distrib]

/-- **Lemma 4 (Pruned Adaptive Decision-Tree Expansion, single tree)**:
    For any finite probability distribution `w` on `(Z, Y)` where `Y` is constant on `S`,
    with `|E[Z]| ≤ α0` and `|E[Z Y_T]| ≤ α_{|T|}` for nonempty `T ⊆ Sᶜ` of size `≤ 3`,
    every deterministic depth-`≤ 3` decision tree `t` satisfies
    `|E[Z · t(Y)]| ≤ α0 + 3 α1 + 3 α2 + α3`. -/
theorem lem_tree_bound_single {n : ℕ} {α : Type*} [Fintype α]
    (w : α → ℝ) (Z : α → Bool) (Y : α → Fin n → Bool)
    (S : Finset (Fin n)) (cS : Fin n → Bool)
    (hS : ∀ a, w a ≠ 0 → ∀ j ∈ S, Y a j = cS j)
    (α0 α1 α2 α3 : ℝ) (hα0 : 0 ≤ α0) (hα1 : 0 ≤ α1) (hα2 : 0 ≤ α2) (hα3 : 0 ≤ α3)
    (h0 : |∑ a : α, w a * bitSign (Z a)| ≤ α0)
    (h1 : ∀ j, j ∉ S → |∑ a : α, w a * bitSign (Z a) * bitSign (Y a j)| ≤ α1)
    (h2 : ∀ T : Finset (Fin n), T ⊆ Sᶜ → T.card = 2 →
      |∑ a : α, w a * bitSign (Z a) * ∏ j ∈ T, bitSign (Y a j)| ≤ α2)
    (h3 : ∀ T : Finset (Fin n), T ⊆ Sᶜ → T.card = 3 →
      |∑ a : α, w a * bitSign (Z a) * ∏ j ∈ T, bitSign (Y a j)| ≤ α3)
    (t : DecisionTree n) (ht : t.depth ≤ 3) :
    |∑ a : α, w a * bitSign (Z a) * bitSign (t.eval (Y a))| ≤
      α0 + 3 * α1 + 3 * α2 + α3 := by
  -- Helper: bound on any ValidPruned subtree given path prefix Q
  have hrec : ∀ (pt : DecisionTree n) (seen : Fin n → Option Bool)
      (Q : Finset (Fin n)) (sgn : Fin n → ℝ),
      DecisionTree.ValidPruned S seen pt →
      Q ⊆ Sᶜ →
      (∀ j ∈ Q, (seen j).isSome) →
      (∀ j ∈ Q, |sgn j| = 1) →
      Q.card + pt.depth ≤ 3 →
      |∑ a : α, w a * bitSign (Z a) *
          (∏ j ∈ Q, (1 + sgn j * bitSign (Y a j)) / 2) *
          bitSign (pt.eval (Y a))| ≤
        (1 / (2 : ℝ) ^ Q.card) * (α0 + 3 * α1 + 3 * α2 + α3) := by
    intro pt
    induction pt with
    | leaf o =>
      intro seen Q sgn _ hQSc _ hsgn hcard
      simp only [DecisionTree.eval, DecisionTree.depth, add_zero] at hcard ⊢
      have hfactor : ∀ a : α,
          w a * bitSign (Z a) * (∏ j ∈ Q, (1 + sgn j * bitSign (Y a j)) / 2) * bitSign o =
          (bitSign o / (2 : ℝ) ^ Q.card) *
            ∑ T ∈ Q.powerset, (∏ j ∈ T, sgn j) *
              (w a * bitSign (Z a) * ∏ j ∈ T, bitSign (Y a j)) := by
        intro a
        rw [Finset.prod_div_distrib, Finset.prod_const, prod_one_add_mul_bitSign, Finset.mul_sum]
        rw [mul_div_assoc', mul_div_right_comm, Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro T _
        ring
      simp_rw [hfactor, ← Finset.mul_sum, Finset.sum_comm (s := Finset.univ) (t := Q.powerset)]
      rw [abs_mul, abs_div, abs_bitSign, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ Q.card)]
      gcongr
      calc |∑ T ∈ Q.powerset, ∑ a : α, (∏ j ∈ T, sgn j) *
              (w a * bitSign (Z a) * ∏ j ∈ T, bitSign (Y a j))|
          ≤ ∑ T ∈ Q.powerset, |∑ a : α, (∏ j ∈ T, sgn j) *
              (w a * bitSign (Z a) * ∏ j ∈ T, bitSign (Y a j))| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ T ∈ Q.powerset, |∑ a : α, w a * bitSign (Z a) * ∏ j ∈ T, bitSign (Y a j)| := by
            apply Finset.sum_congr rfl
            intro T hT
            rw [← Finset.mul_sum, abs_mul]
            have hsgnT : |∏ j ∈ T, sgn j| = 1 := by
              rw [Finset.abs_prod]
              exact Finset.prod_eq_one fun j hj => hsgn j (Finset.mem_powerset.mp hT hj)
            rw [hsgnT, one_mul]
        _ ≤ ∑ T ∈ Q.powerset,
              (if T.card = 0 then α0 else if T.card = 1 then α1 else if T.card = 2 then α2 else α3) := by
            apply Finset.sum_le_sum
            intro T hT
            have hTsub : T ⊆ Q := Finset.mem_powerset.mp hT
            have hTSc : T ⊆ Sᶜ := hTsub.trans hQSc
            have hTcard : T.card ≤ 3 := (Finset.card_le_card hTsub).trans hcard
            by_cases hc0 : T.card = 0
            · simp only [hc0, ↓reduceIte]
              have hTe : T = ∅ := Finset.card_eq_zero.mp hc0
              subst hTe
              simpa using h0
            · by_cases hc1 : T.card = 1
              · simp only [hc1, ↓reduceIte]
                rcases Finset.card_eq_one.mp hc1 with ⟨j, rfl⟩
                have hjSc : j ∉ S := Finset.mem_compl.mp (hTSc (Finset.mem_singleton_self j))
                simpa using h1 j hjSc
              · by_cases hc2 : T.card = 2
                · simp only [hc2, ↓reduceIte]
                  exact h2 T hTSc hc2
                · have hc3 : T.card = 3 := by omega
                  simp only [hc0, hc1, hc2, ↓reduceIte]
                  exact h3 T hTSc hc3
        _ ≤ α0 + 3 * α1 + 3 * α2 + α3 := by
            have hpart : ∀ r : ℕ,
                ((Q.powerset.filter fun T => T.card = r).card : ℝ) = (Nat.choose Q.card r : ℝ) := by
              intro r
              rw [Finset.powersetCard_eq_filter.symm, Finset.card_powersetCard]
            have hsum_split :
                ∑ T ∈ Q.powerset,
                  (if T.card = 0 then α0 else if T.card = 1 then α1 else if T.card = 2 then α2 else α3) =
                (Q.powerset.filter fun T => T.card = 0).card * α0 +
                (Q.powerset.filter fun T => T.card = 1).card * α1 +
                (Q.powerset.filter fun T => T.card = 2).card * α2 +
                (Q.powerset.filter fun T => T.card = 3).card * α3 := by
              have hle3 : ∀ T ∈ Q.powerset, T.card = 0 ∨ T.card = 1 ∨ T.card = 2 ∨ T.card = 3 := by
                intro T hT
                have := (Finset.card_le_card (Finset.mem_powerset.mp hT)).trans hcard
                omega
              have h1' : ∑ T ∈ Q.powerset,
                  (if T.card = 0 then α0 else if T.card = 1 then α1 else if T.card = 2 then α2 else α3) =
                  ∑ T ∈ Q.powerset,
                    ((if T.card = 0 then α0 else 0) + (if T.card = 1 then α1 else 0) +
                     (if T.card = 2 then α2 else 0) + (if T.card = 3 then α3 else 0)) := by
                apply Finset.sum_congr rfl
                intro T hT
                rcases hle3 T hT with h | h | h | h <;> simp [h]
              rw [h1', Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
              simp only [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
              ring
            rw [hsum_split, hpart 0, hpart 1, hpart 2, hpart 3]
            have h0c : (Nat.choose Q.card 0 : ℝ) ≤ 1 := by simp
            have h1c : (Nat.choose Q.card 1 : ℝ) ≤ 3 := by
              norm_cast; rw [Nat.choose_one_right]; exact hcard
            have h2c : (Nat.choose Q.card 2 : ℝ) ≤ 3 := by
              norm_cast
              have : Q.card = 0 ∨ Q.card = 1 ∨ Q.card = 2 ∨ Q.card = 3 := by omega
              rcases this with h | h | h | h <;> simp [h]
            have h3c : (Nat.choose Q.card 3 : ℝ) ≤ 1 := by
              norm_cast
              have : Q.card = 0 ∨ Q.card = 1 ∨ Q.card = 2 ∨ Q.card = 3 := by omega
              rcases this with h | h | h | h <;> rw [h] <;> decide
            nlinarith
    | query j l r ihl ihr =>
      intro seen Q sgn hval hQSc hseen hsgn hcard
      rcases hval with ⟨hjS, hjnone, hvall, hvalr⟩
      have hjQ : j ∉ Q := by
        intro hmem
        have := hseen j hmem
        simp [hjnone] at this
      have hsplit : ∀ a : α,
          w a * bitSign (Z a) * (∏ u ∈ Q, (1 + sgn u * bitSign (Y a u)) / 2) *
            bitSign ((DecisionTree.query j l r).eval (Y a)) =
          w a * bitSign (Z a) *
            (∏ u ∈ insert j Q, (1 + Function.update sgn j 1 u * bitSign (Y a u)) / 2) *
            bitSign (l.eval (Y a)) +
          w a * bitSign (Z a) *
            (∏ u ∈ insert j Q, (1 + Function.update sgn j (-1) u * bitSign (Y a u)) / 2) *
            bitSign (r.eval (Y a)) := by
        intro a
        rw [Finset.prod_insert hjQ, Finset.prod_insert hjQ]
        have hprodL : ∏ u ∈ Q, (1 + Function.update sgn j 1 u * bitSign (Y a u)) / 2 =
            ∏ u ∈ Q, (1 + sgn u * bitSign (Y a u)) / 2 := by
          apply Finset.prod_congr rfl
          intro u hu
          rw [Function.update_of_ne (by rintro rfl; exact hjQ hu)]
        have hprodR : ∏ u ∈ Q, (1 + Function.update sgn j (-1) u * bitSign (Y a u)) / 2 =
            ∏ u ∈ Q, (1 + sgn u * bitSign (Y a u)) / 2 := by
          apply Finset.prod_congr rfl
          intro u hu
          rw [Function.update_of_ne (by rintro rfl; exact hjQ hu)]
        rw [hprodL, hprodR, Function.update_self, Function.update_self]
        simp only [DecisionTree.eval]
        cases Y a j <;> simp [bitSign] <;> ring
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib]
      have hcardL : (insert j Q).card + l.depth ≤ 3 := by
        rw [Finset.card_insert_of_notMem hjQ]
        simp only [DecisionTree.depth] at hcard
        omega
      have hcardR : (insert j Q).card + r.depth ≤ 3 := by
        rw [Finset.card_insert_of_notMem hjQ]
        simp only [DecisionTree.depth] at hcard
        omega
      have hQSc' : insert j Q ⊆ Sᶜ := Finset.insert_subset (Finset.mem_compl.mpr hjS) hQSc
      have hseenL : ∀ u ∈ insert j Q, (Function.update seen j (some false) u).isSome := by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · simp
        · rw [Function.update_of_ne (by rintro rfl; exact hjQ hu')]; exact hseen u hu'
      have hseenR : ∀ u ∈ insert j Q, (Function.update seen j (some true) u).isSome := by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · simp
        · rw [Function.update_of_ne (by rintro rfl; exact hjQ hu')]; exact hseen u hu'
      have hsgnL : ∀ u ∈ insert j Q, |Function.update sgn j 1 u| = 1 := by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · simp
        · rw [Function.update_of_ne (by rintro rfl; exact hjQ hu')]; exact hsgn u hu'
      have hsgnR : ∀ u ∈ insert j Q, |Function.update sgn j (-1) u| = 1 := by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · simp
        · rw [Function.update_of_ne (by rintro rfl; exact hjQ hu')]; exact hsgn u hu'
      have hL := ihl _ _ _ hvall hQSc' hseenL hsgnL hcardL
      have hR := ihr _ _ _ hvalr hQSc' hseenR hsgnR hcardR
      calc |∑ a : α, w a * bitSign (Z a) *
              (∏ u ∈ insert j Q, (1 + Function.update sgn j 1 u * bitSign (Y a u)) / 2) *
              bitSign (l.eval (Y a)) +
            ∑ a : α, w a * bitSign (Z a) *
              (∏ u ∈ insert j Q, (1 + Function.update sgn j (-1) u * bitSign (Y a u)) / 2) *
              bitSign (r.eval (Y a))|
          ≤ |∑ a : α, w a * bitSign (Z a) *
              (∏ u ∈ insert j Q, (1 + Function.update sgn j 1 u * bitSign (Y a u)) / 2) *
              bitSign (l.eval (Y a))| +
            |∑ a : α, w a * bitSign (Z a) *
              (∏ u ∈ insert j Q, (1 + Function.update sgn j (-1) u * bitSign (Y a u)) / 2) *
              bitSign (r.eval (Y a))| := abs_add_le _ _
        _ ≤ (1 / (2 : ℝ) ^ (insert j Q).card) * (α0 + 3 * α1 + 3 * α2 + α3) +
            (1 / (2 : ℝ) ^ (insert j Q).card) * (α0 + 3 * α1 + 3 * α2 + α3) := add_le_add hL hR
        _ = (1 / (2 : ℝ) ^ Q.card) * (α0 + 3 * α1 + 3 * α2 + α3) := by
            rw [Finset.card_insert_of_notMem hjQ, pow_succ]
            ring
  -- Now apply hrec to the pruned tree
  set pt := DecisionTree.prune S cS (fun _ => none) t
  have heq : ∑ a : α, w a * bitSign (Z a) * bitSign (t.eval (Y a)) =
      ∑ a : α, w a * bitSign (Z a) *
        (∏ j ∈ (∅ : Finset (Fin n)), (1 + (fun _ => (1 : ℝ)) j * bitSign (Y a j)) / 2) *
        bitSign (pt.eval (Y a)) := by
    apply Finset.sum_congr rfl
    intro a _
    by_cases hwa : w a = 0
    · simp [hwa]
    · simp only [Finset.prod_empty, mul_one]
      have heval := DecisionTree.eval_prune S cS (fun _ => none) t (Y a) (hS a hwa) (by simp)
      rw [heval]
  rw [heq]
  have hbound := hrec pt (fun _ => none) ∅ (fun _ => 1)
    (DecisionTree.validPruned_prune S cS (fun _ => none) t)
    (Finset.empty_subset _) (by simp) (by simp)
    (by simpa [pt] using (DecisionTree.depth_prune_le S cS (fun _ => none) t).trans ht)
  simpa using hbound

/-- **Lemma 4 (Pruned Adaptive Decision-Tree Expansion)**:
    For any randomized adaptive 3-query decoder `D` (with internal randomness independent of `(Z, Y)`),
    `P(D^Y(i) = Z) ≤ 1/2 + (α0 + 3 α1 + 3 α2 + α3) / 2`. -/
theorem lem_tree_bound {k n : ℕ} {α : Type*} [Fintype α]
    (D : RandAdaptiveDecoder k n 3) (i : Fin k)
    (w : α → ℝ) (hw_sum : ∑ a : α, w a = 1)
    (Z : α → Bool) (Y : α → Fin n → Bool)
    (S : Finset (Fin n)) (cS : Fin n → Bool)
    (hS : ∀ a, w a ≠ 0 → ∀ j ∈ S, Y a j = cS j)
    (α0 α1 α2 α3 : ℝ) (hα0 : 0 ≤ α0) (hα1 : 0 ≤ α1) (hα2 : 0 ≤ α2) (hα3 : 0 ≤ α3)
    (h0 : |∑ a : α, w a * bitSign (Z a)| ≤ α0)
    (h1 : ∀ j, j ∉ S → |∑ a : α, w a * bitSign (Z a) * bitSign (Y a j)| ≤ α1)
    (h2 : ∀ T : Finset (Fin n), T ⊆ Sᶜ → T.card = 2 →
      |∑ a : α, w a * bitSign (Z a) * ∏ j ∈ T, bitSign (Y a j)| ≤ α2)
    (h3 : ∀ T : Finset (Fin n), T ⊆ Sᶜ → T.card = 3 →
      |∑ a : α, w a * bitSign (Z a) * ∏ j ∈ T, bitSign (Y a j)| ≤ α3) :
    ∑ a : α, w a * D.successProb i (Y a) (Z a) ≤
      1 / 2 + (α0 + 3 * α1 + 3 * α2 + α3) / 2 := by
  have hrewrite :
      ∑ a : α, w a * D.successProb i (Y a) (Z a) =
        1 / 2 + (∑ ω : D.Ω, D.weight i ω *
          ∑ a : α, w a * bitSign (Z a) * bitSign ((D.tree i ω).eval (Y a))) / 2 := by
    simp_rw [RandAdaptiveDecoder.successProb_eq_bitSign]
    have h1' : ∀ a : α,
        w a * ((1 + ∑ ω : D.Ω, D.weight i ω * (bitSign (Z a) * bitSign ((D.tree i ω).eval (Y a)))) / 2) =
        w a / 2 + (∑ ω : D.Ω, D.weight i ω * (w a * bitSign (Z a) * bitSign ((D.tree i ω).eval (Y a)))) / 2 := by
      intro a
      rw [mul_div_assoc', mul_add, mul_one, add_div, Finset.mul_sum]
      congr 2
      apply Finset.sum_congr rfl
      intro ω _
      ring
    simp_rw [h1', Finset.sum_add_distrib, ← Finset.sum_div, hw_sum]
    congr 1
    rw [Finset.sum_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro ω _
    rw [Finset.mul_sum]
  rw [hrewrite]
  gcongr
  calc ∑ ω : D.Ω, D.weight i ω *
          ∑ a : α, w a * bitSign (Z a) * bitSign ((D.tree i ω).eval (Y a))
      ≤ ∑ ω : D.Ω, D.weight i ω * (α0 + 3 * α1 + 3 * α2 + α3) := by
        apply Finset.sum_le_sum
        intro ω _
        apply mul_le_mul_of_nonneg_left _ (D.weight_nonneg i ω)
        exact (le_abs_self _).trans
          (lem_tree_bound_single w Z Y S cS hS α0 α1 α2 α3 hα0 hα1 hα2 hα3 h0 h1 h2 h3
            (D.tree i ω) (D.depth_le i ω))
    _ = α0 + 3 * α1 + 3 * α2 + α3 := by
        rw [← Finset.sum_mul, D.weight_sum i, one_mul]

end InfoTheory.PaperProofs.Ldc3QueryBlocklengthBounds
