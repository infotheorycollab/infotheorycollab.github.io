import InfoTheory.PaperProofs.SparseRegressionAdaptiveThresholdSupport.SmallSupport

/-! Operation counts. A `Counted α` value carries a result and the number of unit-cost operations used:
real additions, subtractions, multiplications, divisions, square roots, logarithms, exponentials and
comparisons, and one unit per index touched by set bookkeeping. Every program below is assembled from
these primitives, and its value is proved equal to the algorithm it implements. -/

open Real Finset

noncomputable section

namespace InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold

/-- A result together with an operation count. -/
structure Counted (α : Type) where
  val : α
  cost : ℕ

namespace Counted
variable {α β ι : Type}

instance : Monad Counted where
  pure a := ⟨a, 0⟩
  bind m f := ⟨(f m.val).val, m.cost + (f m.val).cost⟩

@[simp] theorem val_pure (a : α) : (pure a : Counted α).val = a := rfl
@[simp] theorem cost_pure (a : α) : (pure a : Counted α).cost = 0 := rfl
@[simp] theorem val_bind (m : Counted α) (f : α → Counted β) : (m >>= f).val = (f m.val).val := rfl
@[simp] theorem cost_bind (m : Counted α) (f : α → Counted β) : (m >>= f).cost = m.cost + (f m.val).cost := rfl

/-! Primitives, each of cost one. -/
def add (a b : ℝ) : Counted ℝ := ⟨a + b, 1⟩
def sub (a b : ℝ) : Counted ℝ := ⟨a - b, 1⟩
def mul (a b : ℝ) : Counted ℝ := ⟨a * b, 1⟩
def div (a b : ℝ) : Counted ℝ := ⟨a / b, 1⟩
def root (a : ℝ) : Counted ℝ := ⟨√a, 1⟩
def ln (a : ℝ) : Counted ℝ := ⟨log a, 1⟩
def expo (a : ℝ) : Counted ℝ := ⟨exp a, 1⟩
open Classical in
def le (a b : ℝ) : Counted Bool := ⟨decide (a ≤ b), 1⟩
open Classical in
def isZero (a : ℝ) : Counted Bool := ⟨decide (a = 0), 1⟩
/-- Set bookkeeping that touches `m` indices. -/
def touch (m : ℕ) (a : α) : Counted α := ⟨a, m⟩

@[simp] theorem add_val (a b) : (add a b).val = a + b := rfl
@[simp] theorem add_cost (a b) : (add a b).cost = 1 := rfl
@[simp] theorem sub_val (a b) : (sub a b).val = a - b := rfl
@[simp] theorem sub_cost (a b) : (sub a b).cost = 1 := rfl
@[simp] theorem mul_val (a b) : (mul a b).val = a * b := rfl
@[simp] theorem mul_cost (a b) : (mul a b).cost = 1 := rfl
@[simp] theorem div_val (a b) : (div a b).val = a / b := rfl
@[simp] theorem div_cost (a b) : (div a b).cost = 1 := rfl
@[simp] theorem root_val (a) : (root a).val = √a := rfl
@[simp] theorem root_cost (a) : (root a).cost = 1 := rfl
@[simp] theorem ln_val (a) : (ln a).val = log a := rfl
@[simp] theorem ln_cost (a) : (ln a).cost = 1 := rfl
@[simp] theorem expo_val (a) : (expo a).val = exp a := rfl
@[simp] theorem expo_cost (a) : (expo a).cost = 1 := rfl
@[simp] theorem le_val (a b) : (le a b).val = true ↔ a ≤ b := by simp [le]
@[simp] theorem le_cost (a b) : (le a b).cost = 1 := rfl
@[simp] theorem isZero_val (a) : (isZero a).val = true ↔ a = 0 := by simp [isZero]
@[simp] theorem isZero_cost (a) : (isZero a).cost = 1 := rfl
@[simp] theorem touch_val (m) (a : α) : (touch m a).val = a := rfl
@[simp] theorem touch_cost (m) (a : α) : (touch m a).cost = m := rfl

/-- Evaluate one program per index and store the results. -/
def tab [Fintype ι] (f : ι → Counted β) : Counted (ι → β) := ⟨fun i => (f i).val, ∑ i, (f i).cost⟩

@[simp] theorem tab_val [Fintype ι] (f : ι → Counted β) : (tab f).val = fun i => (f i).val := rfl

theorem tab_cost_le [Fintype ι] {f : ι → Counted β} {c : ℕ} (h : ∀ i, (f i).cost ≤ c) :
    (tab f).cost ≤ Fintype.card ι * c := by
  change ∑ i, (f i).cost ≤ _
  exact (sum_le_sum fun i _ => h i).trans (by rw [sum_const, card_univ, smul_eq_mul])

/-- Accumulated sum along a list. -/
def total (f : ι → Counted ℝ) : List ι → Counted ℝ
  | [] => pure 0
  | a :: l => do
    let x ← f a
    let s ← total f l
    add x s

theorem total_val (f : ι → Counted ℝ) (l : List ι) : (total f l).val = (l.map fun i => (f i).val).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [total, ih]

theorem total_cost_le {f : ι → Counted ℝ} {c : ℕ} (h : ∀ i, (f i).cost ≤ c) (l : List ι) :
    (total f l).cost ≤ l.length * (c + 1) := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    simp only [total, cost_bind, add_cost, List.length_cons]
    have := h a
    nlinarith

theorem total_finset_val (f : ι → Counted ℝ) (s : Finset ι) : (total f s.toList).val = ∑ i ∈ s, (f i).val := by
  rw [total_val, sum_map_toList]

/-- Repeat a program a fixed number of times; each pass costs one more unit for the loop counter. -/
def loop (f : α → Counted α) : ℕ → α → Counted α
  | 0, a => pure a
  | m+1, a => do
    let b ← f a
    let _ ← touch 1 ()
    loop f m b

theorem loop_val {f : α → Counted α} {g : α → α} (h : ∀ a, (f a).val = g a) (m : ℕ) (a : α) :
    (loop f m a).val = g^[m] a := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih => simp [loop, ih, h]

theorem loop_cost_le {f : α → Counted α} {c : ℕ} (h : ∀ a, (f a).cost ≤ c) (m : ℕ) (a : α) :
    (loop f m a).cost ≤ m * (c + 1) := by
  induction m generalizing a with
  | zero => simp [loop]
  | succ m ih =>
    simp only [loop, cost_bind, touch_cost]
    have h1 := h a
    have h2 := ih (f a).val
    nlinarith

/-- Best candidate along a list: each candidate program returns an object with a real key, or nothing. -/
def argmin (c : ι → Counted (Option (β × ℝ))) : List ι → Counted (Option (β × ℝ))
  | [] => pure none
  | a :: l => do
    let best ← argmin c l
    let x ← c a
    match best, x with
    | none, x => pure x
    | some b, none => pure (some b)
    | some b, some x => do
      let d ← le x.2 b.2
      pure (some (if d then x else b))

theorem argmin_cost_le {c : ι → Counted (Option (β × ℝ))} {m : ℕ} (h : ∀ i, (c i).cost ≤ m) (l : List ι) :
    (argmin c l).cost ≤ l.length * (m + 1) := by
  induction l with
  | nil => simp [argmin]
  | cons a l ih =>
    simp only [argmin, cost_bind, List.length_cons]
    have h1 := h a
    have h2 : (match (argmin c l).val, (c a).val with
      | none, x => (pure x : Counted (Option (β × ℝ)))
      | some b, none => pure (some b)
      | some b, some x => do
        let d ← le x.2 b.2
        pure (some (if d then x else b))).cost ≤ 1 := by
      rcases (argmin c l).val with _ | b <;> rcases (c a).val with _ | x <;> simp
    nlinarith

/-- Specification of `argmin`. -/
theorem argmin_spec (c : ι → Counted (Option (β × ℝ))) (l : List ι) :
    ((argmin c l).val = none ∧ ∀ i ∈ l, (c i).val = none) ∨
    ∃ i ∈ l, ∃ x, (c i).val = some x ∧ (argmin c l).val = some x ∧
      ∀ j ∈ l, ∀ y, (c j).val = some y → x.2 ≤ y.2 := by
  induction l with
  | nil => exact Or.inl ⟨rfl, by simp⟩
  | cons a l ih =>
    simp only [argmin, val_bind]
    rcases ih with ⟨h1, h2⟩ | ⟨i, hi, b, hb1, hb2, hb3⟩
    · rw [h1]
      rcases hx : (c a).val with _ | x
      · refine Or.inl ⟨rfl, fun i hi => ?_⟩
        rcases List.mem_cons.mp hi with rfl | hi
        · exact hx
        · exact h2 i hi
      · refine Or.inr ⟨a, List.mem_cons_self, x, hx, rfl, fun j hj y hy => ?_⟩
        rcases List.mem_cons.mp hj with rfl | hj
        · rw [hx] at hy; rw [Option.some.inj hy]
        · rw [h2 j hj] at hy; cases hy
    · rw [hb2]
      rcases hx : (c a).val with _ | x
      · refine Or.inr ⟨i, List.mem_cons_of_mem _ hi, b, hb1, rfl, fun j hj y hy => ?_⟩
        rcases List.mem_cons.mp hj with rfl | hj
        · rw [hx] at hy; cases hy
        · exact hb3 j hj y hy
      · by_cases hd : x.2 ≤ b.2
        · refine Or.inr ⟨a, List.mem_cons_self, x, hx, ?_, fun j hj y hy => ?_⟩
          · simp [(le_val x.2 b.2).mpr hd]
          · rcases List.mem_cons.mp hj with rfl | hj
            · rw [hx] at hy; rw [Option.some.inj hy]
            · exact hd.trans (hb3 j hj y hy)
        · refine Or.inr ⟨i, List.mem_cons_of_mem _ hi, b, hb1, ?_, fun j hj y hy => ?_⟩
          · have h0 : (le x.2 b.2).val = false := by
              rw [← Bool.not_eq_true, le_val]; exact hd
            simp [h0]
          · rcases List.mem_cons.mp hj with rfl | hj
            · rw [hx] at hy; rw [← Option.some.inj hy]; exact (not_le.mp hd).le
            · exact hb3 j hj y hy

end Counted

open Counted

variable {n p : ℕ}

/-! ### Linear algebra -/

/-- `y - X u`. -/
def residualC (X : Matrix (Fin n) (Fin p) ℝ) (y : Obs n) (u : Fin p → ℝ) : Counted (Obs n) := do
  let r ← tab fun i => do
    let s ← total (fun j => mul (X i j) (u j)) univ.toList
    sub (y i) s
  pure (WithLp.toLp 2 r)

theorem residualC_val (X : Matrix (Fin n) (Fin p) ℝ) (y : Obs n) (u : Fin p → ℝ) :
    (residualC X y u).val = y - designApply X u := by
  ext i
  simp [residualC, total_finset_val, designApply, Matrix.mulVec, dotProduct]

theorem residualC_cost (X : Matrix (Fin n) (Fin p) ℝ) (y : Obs n) (u : Fin p → ℝ) :
    (residualC X y u).cost ≤ n * (2*p + 1) := by
  unfold residualC
  rw [cost_bind, cost_pure, add_zero]
  refine (tab_cost_le (c := 2*p+1) fun i => ?_).trans (by rw [Fintype.card_fin])
  have h := total_cost_le (f := fun j => mul (X i j) (u j)) (c := 1) (fun j => le_rfl) univ.toList
  rw [length_toList, card_univ, Fintype.card_fin] at h
  simp only [cost_bind, sub_cost]; omega

/-- `‖r‖`. -/
def normC (r : Obs n) : Counted ℝ := do
  let s ← total (fun i => mul (r i) (r i)) univ.toList
  root s

theorem normC_val (r : Obs n) : (normC r).val = ‖r‖ := by
  simp [normC, total_finset_val, EuclideanSpace.norm_eq, sq]

theorem normC_cost (r : Obs n) : (normC r).cost ≤ 2*n + 1 := by
  have h := total_cost_le (f := fun i => mul (r i) (r i)) (c := 1) (fun j => le_rfl) univ.toList
  rw [length_toList, card_univ, Fintype.card_fin] at h
  simp only [normC, cost_bind, root_cost]; omega

/-- `(X_jᵀ r)_j`. -/
def scoresC (X : Matrix (Fin n) (Fin p) ℝ) (r : Obs n) : Counted (Fin p → ℝ) :=
  tab fun j => total (fun i => mul (X i j) (r i)) univ.toList

theorem scoresC_val (X : Matrix (Fin n) (Fin p) ℝ) (r : Obs n) : (scoresC X r).val = columnScore X r := by
  funext j; simp [scoresC, total_finset_val, columnScore]

theorem scoresC_cost (X : Matrix (Fin n) (Fin p) ℝ) (r : Obs n) : (scoresC X r).cost ≤ p * (2*n) := by
  refine (tab_cost_le (c := 2*n) fun j => ?_).trans (by rw [Fintype.card_fin])
  have h := total_cost_le (f := fun i => mul (X i j) (r i)) (c := 1) (fun j => le_rfl) univ.toList
  rw [length_toList, card_univ, Fintype.card_fin] at h
  omega

/-- Test whether a vector vanishes. -/
def vanishesC (r : Obs n) : Counted Bool := do
  let b ← tab fun i => isZero (r i)
  touch n (decide (∀ i, b i = true))

theorem vanishesC_val (r : Obs n) : (vanishesC r).val = true ↔ r = 0 := by
  simp only [vanishesC, val_bind, tab_val, touch_val, decide_eq_true_eq, isZero_val]
  constructor
  · intro h; ext i; simpa using h i
  · rintro rfl i; rfl

theorem vanishesC_cost (r : Obs n) : (vanishesC r).cost ≤ 2*n := by
  have h := tab_cost_le (f := fun i => isZero (r i)) (c := 1) fun i => le_rfl
  rw [Fintype.card_fin] at h
  simp only [vanishesC, cost_bind, touch_cost]; omega

/-! ### Screening -/

/-- One screening round. The flag records that the printed algorithm halts: the residual vanished or the
batch of new coordinates is empty. -/
def roundC (t : ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (y : Obs n) (A : Finset (Fin p)) :
    Counted (Finset (Fin p) × Bool) := do
  let r ← residualC X y (regressionIndicator A)
  let z ← vanishesC r
  if z = true then pure (A, true) else do
    let m ← normC r
    let c ← mul t m
    let s ← scoresC X r
    let b ← tab fun j => le c (s j)
    let N := univ.filter fun j => j ∉ A ∧ b j = true
    touch (2*p) (A ∪ N, decide (N = ∅))

theorem roundC_val (t : ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (y : Obs n) (A : Finset (Fin p)) :
    (roundC t X y A).val.1 = screeningStep X y t univ A ∧
      ((roundC t X y A).val.2 = true → screeningStep X y t univ A = A) := by
  have hr : (residualC X y (regressionIndicator A)).val = screeningResidual X y A := by
    rw [residualC_val, screeningResidual_eq]
  unfold roundC
  simp only [val_bind, hr]
  by_cases h0 : screeningResidual X y A = 0
  · have hz := (vanishesC_val (screeningResidual X y A)).mpr h0
    have hs : screeningStep X y t univ A = A := by
      ext j; rw [mem_screeningStep]; simp [h0]
    rw [if_pos hz, hs]; exact ⟨rfl, fun _ => rfl⟩
  · have hz : ¬ (vanishesC (screeningResidual X y A)).val = true := fun h => h0 ((vanishesC_val _).mp h)
    rw [if_neg hz]
    simp only [val_bind, touch_val, tab_val, normC_val, scoresC_val, mul_val]
    have hs : A ∪ (univ.filter fun j => j ∉ A ∧
        (le (t * ‖screeningResidual X y A‖) (columnScore X (screeningResidual X y A) j)).val = true) =
        screeningStep X y t univ A := by
      ext j
      rw [mem_screeningStep, Finset.mem_union, mem_filter]
      simp [h0]
    refine ⟨hs, fun h => ?_⟩
    have h' := of_decide_eq_true h
    rw [← hs]
    exact (congrArg (A ∪ ·) h').trans (union_empty A)

theorem roundC_cost (hn : 1 ≤ n) (hp : 1 ≤ p) (t : ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (y : Obs n)
    (A : Finset (Fin p)) : (roundC t X y A).cost ≤ 14*(n*p) := by
  unfold roundC
  simp only [cost_bind]
  have h1 := residualC_cost X y (regressionIndicator A)
  set r := (residualC X y (regressionIndicator A)).val
  have h2 := vanishesC_cost r
  have hnp1 : n ≤ n*p := Nat.le_mul_of_pos_right n hp
  have hnp2 : p ≤ n*p := Nat.le_mul_of_pos_left p hn
  have e1 : n*(2*p+1) = 2*(n*p) + n := by ring
  split_ifs with hz
  · rw [cost_pure]; omega
  · simp only [cost_bind, mul_cost, touch_cost]
    have h3 := normC_cost r
    have h4 := scoresC_cost X r
    have h5 := tab_cost_le (f := fun j => le (t * (normC r).val) ((scoresC X r).val j)) (c := 1) fun j => le_rfl
    rw [Fintype.card_fin] at h5
    have e2 : p*(2*n) = 2*(n*p) := by ring
    simp only [mul_val]
    omega

/-- The screening stage with the printed halting rule. -/
def screenC (t : ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (y : Obs n) : ℕ → Finset (Fin p) → Counted (Finset (Fin p))
  | 0, A => pure A
  | R+1, A => do
    let q ← roundC t X y A
    let _ ← touch 1 ()
    if q.2 = true then pure q.1 else screenC t X y R q.1

theorem screenC_val (t : ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (y : Obs n) (R : ℕ) (A : Finset (Fin p)) :
    (screenC t X y R A).val = (screeningStep X y t univ)^[R] A := by
  induction R generalizing A with
  | zero => rfl
  | succ R ih =>
    obtain ⟨h1, h2⟩ := roundC_val t X y A
    simp only [screenC, val_bind]
    rw [Function.iterate_succ_apply]
    split_ifs with hh
    · have h3 := h2 hh
      rw [val_pure, h1, h3]
      exact (Function.iterate_fixed h3 R).symm
    · rw [ih, h1]

theorem screenC_cost (hn : 1 ≤ n) (hp : 1 ≤ p) (t : ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (y : Obs n) (R : ℕ)
    (A : Finset (Fin p)) : (screenC t X y R A).cost ≤ R * (14*(n*p) + 1) := by
  induction R generalizing A with
  | zero => simp [screenC]
  | succ R ih =>
    simp only [screenC, cost_bind, touch_cost]
    have h1 := roundC_cost hn hp t X y A
    have h2 := ih (roundC t X y A).val.1
    split_ifs
    · rw [cost_pure]; nlinarith
    · nlinarith

theorem screeningActive_iterate (X : Matrix (Fin n) (Fin p) ℝ) (y : Obs n) (t : ℝ) (R : ℕ) :
    screeningActive X y t univ R = (screeningStep X y t univ)^[R] ∅ := by
  induction R with
  | zero => rfl
  | succ R ih => rw [Function.iterate_succ_apply', ← ih]; rfl

/-! ### Cleanup -/

/-- One rounding step. -/
def cleanupC (X : Matrix (Fin n) (Fin p) ℝ) (y : Obs n) (u : Fin p → ℝ) : Counted (Fin p → ℝ) := do
  let r ← residualC X y u
  let s ← scoresC X r
  tab fun j => do
    let d ← div (s j) n
    let v ← add (u j) d
    let b ← le (1/2) v
    pure (if b = true then 1 else 0)

theorem cleanupC_val (X : Matrix (Fin n) (Fin p) ℝ) (y : Obs n) (u : Fin p → ℝ) :
    (cleanupC X y u).val = cleanupStep X y u := by
  funext j
  simp only [cleanupC, val_bind, tab_val, residualC_val, scoresC_val, div_val, add_val, val_pure, le_val]
  unfold cleanupStep binaryRound
  simp only [one_div_mul_eq_div]

theorem cleanupC_cost (hn : 1 ≤ n) (hp : 1 ≤ p) (X : Matrix (Fin n) (Fin p) ℝ) (y : Obs n) (u : Fin p → ℝ) :
    (cleanupC X y u).cost ≤ 8*(n*p) := by
  simp only [cleanupC, cost_bind]
  have h1 := residualC_cost X y u
  have h2 := scoresC_cost X (residualC X y u).val
  set s := (scoresC X (residualC X y u).val).val
  have h3 : (tab fun j => do
      let d ← div (s j) n
      let v ← add (u j) d
      let b ← le (1/2) v
      pure (if b = true then (1:ℝ) else 0)).cost ≤ Fintype.card (Fin p) * 3 := tab_cost_le fun j => by simp
  rw [Fintype.card_fin] at h3
  have hnp1 : n ≤ n*p := Nat.le_mul_of_pos_right n hp
  have hnp2 : p ≤ n*p := Nat.le_mul_of_pos_left p hn
  have e1 : n*(2*p+1) = 2*(n*p) + n := by ring
  have e2 : p*(2*n) = 2*(n*p) := by ring
  omega

/-- The threshold `t = b + 6ℓ/b` from `(p,k)`. -/
def thresholdC (p k : ℕ) : Counted ℝ := do
  let q ← div p k
  let L ← ln q
  let l ← ln L
  let d ← mul 2 L
  let b ← root d
  let e ← mul 6 l
  let f ← div e b
  add b f

theorem thresholdC_val (p k : ℕ) : (thresholdC p k).val = parT p k := by
  simp [thresholdC, parT, parB, parEll, parL]

theorem thresholdC_cost (p k : ℕ) : (thresholdC p k).cost = 8 := by simp [thresholdC]

/-! ### Algorithm 1 -/

/-- Algorithm 1 as an operation-counted program. -/
def algorithmOneC (k : ℕ) (X : Matrix (Fin n) (Fin p) ℝ) (y : Obs n) : Counted (Fin p → ℝ) := do
  let t ← thresholdC p k
  let A ← screenC t X y (roundsMax p k) ∅
  loop (cleanupC X y) (cleanupSteps p) (regressionIndicator A)

theorem algorithmOneC_val (k : ℕ) (X : Matrix (Fin n) (Fin p) ℝ) (y : Obs n) :
    (algorithmOneC k X y).val = algorithmOne k X y := by
  simp only [algorithmOneC, val_bind, thresholdC_val, screenC_val]
  rw [loop_val (cleanupC_val X y), ← screeningActive_iterate]
  rfl

theorem cleanupSteps_le (hp : 2 ≤ p) : (cleanupSteps p : ℝ) ≤ 8 * log p := by
  have hpR : (2:ℝ) ≤ p := by exact_mod_cast hp
  have h2 : (0.69:ℝ) ≤ log 2 := by linarith [log_two_gt_d9]
  have hl : log 2 ≤ log p := log_le_log two_pos hpR
  have h1 : (cleanupSteps p : ℝ) < 3 * logb 2 p + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg (by norm_num) (logb_nonneg one_lt_two (by linarith)))
  have h3 : logb 2 (p:ℝ) ≤ log p / 0.69 := by
    unfold logb; exact div_le_div_of_nonneg_left (by linarith) (by norm_num) h2
  have h4 : log (p:ℝ)/0.69 ≤ 1.45 * log p := by
    rw [div_le_iff₀ (by norm_num)]; nlinarith
  linarith

/-- Theorem 1, runtime: the program computes Algorithm 1 with at most `128 n p (ℓ + ln p)` operations, for
every input. -/
theorem algorithmOne_runtime {k : ℕ} (hn : 1 ≤ n) (hp : 2 ≤ p) (hl : 1 ≤ parEll p k)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Obs n) :
    (algorithmOneC k X y).val = algorithmOne k X y ∧
      ((algorithmOneC k X y).cost : ℝ) ≤ 128 * (n * p * (parEll p k + log p)) := by
  refine ⟨algorithmOneC_val k X y, ?_⟩
  have hp1 : 1 ≤ p := by omega
  have h1 := screenC_cost hn hp1 (thresholdC p k).val X y (roundsMax p k) ∅
  have h2 := loop_cost_le (cleanupC_cost hn hp1 X y) (cleanupSteps p)
    (regressionIndicator (screenC (thresholdC p k).val X y (roundsMax p k) ∅).val)
  have hnp : 1 ≤ n*p := Nat.mul_pos hn hp1
  have hcost : (algorithmOneC k X y).cost ≤ 8 + (roundsMax p k + cleanupSteps p) * (15*(n*p)) := by
    simp only [algorithmOneC, cost_bind, thresholdC_cost]
    nlinarith
  have hR : (roundsMax p k : ℝ) ≤ 2 * parEll p k := by
    have := Nat.ceil_lt_add_one (show 0 ≤ parEll p k by linarith)
    unfold roundsMax; linarith
  have hS := cleanupSteps_le hp
  have hlp : 0 ≤ log (p:ℝ) := log_nonneg (by exact_mod_cast hp1)
  have hnpR : (1:ℝ) ≤ n*p := by exact_mod_cast hnp
  have hc : ((algorithmOneC k X y).cost : ℝ) ≤ 8 + (roundsMax p k + cleanupSteps p) * (15*(n*p)) := by
    exact_mod_cast hcost
  have h3 : ((roundsMax p k : ℝ) + cleanupSteps p) * (15*(n*p)) ≤ (8 * (parEll p k + log p)) * (15*(n*p)) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h4 : (8:ℝ) ≤ 8 * (n*p*(parEll p k + log p)) := by nlinarith
  calc _ ≤ _ := hc
    _ ≤ 8 * (n*p*(parEll p k + log p)) + (8 * (parEll p k + log p)) * (15*(n*p)) := add_le_add h4 h3
    _ = _ := by ring

end InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold
