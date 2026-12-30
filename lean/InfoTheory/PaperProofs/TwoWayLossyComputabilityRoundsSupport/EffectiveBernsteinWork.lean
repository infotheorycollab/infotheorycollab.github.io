import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.BernsteinLPEncoding
import Mathlib.Data.Nat.Choose.Basic

/-!
# Arithmetic operation counts for Bernstein coefficients

The evaluator uses products for binomial coefficients and powers. In particular its
arithmetic count does not rely on the tree recursion in the specification of `Nat.choose`.
-/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

open Finset
open scoped BigOperators

/-- Result and count of rational or integer arithmetic operations in an evaluation. -/
structure ArithmeticWork (α : Type) where
  result : α
  steps : ℕ

namespace ArithmeticWork

def exact {α : Type} (a : α) : ArithmeticWork α := ⟨a, 0⟩

def unary {α β : Type} (f : α → β) (a : ArithmeticWork α) : ArithmeticWork β :=
  ⟨f a.result, a.steps + 1⟩

def binary {α β σ : Type} (f : α → β → σ) (a : ArithmeticWork α) (b : ArithmeticWork β) :
    ArithmeticWork σ := ⟨f a.result b.result, a.steps + b.steps + 1⟩

def sum {ι : Type} [Fintype ι] (f : ι → ArithmeticWork ℚ) : ArithmeticWork ℚ :=
  ⟨∑ i, (f i).result, ∑ i, ((f i).steps + 1)⟩

def prod {ι : Type} [Fintype ι] (f : ι → ArithmeticWork ℚ) : ArithmeticWork ℚ :=
  ⟨∏ i, (f i).result, ∑ i, ((f i).steps + 1)⟩

theorem sum_bound {ι : Type} [Fintype ι] (f : ι → ArithmeticWork ℚ) {B : ℕ}
    (hf : ∀ i, (f i).steps ≤ B) : (sum f).steps ≤ Fintype.card ι * (B + 1) := by
  unfold sum
  dsimp only
  exact (Finset.sum_le_sum fun i _ => Nat.add_le_add_right (hf i) 1 : _ ≤ ∑ _ : ι, (B + 1)).trans
    (by simp)

theorem prod_bound {ι : Type} [Fintype ι] (f : ι → ArithmeticWork ℚ) {B : ℕ}
    (hf : ∀ i, (f i).steps ≤ B) : (prod f).steps ≤ Fintype.card ι * (B + 1) :=
  sum_bound f hf

/-- Compute a power with one multiplication per iteration. -/
def power (x : ℚ) : ℕ → ArithmeticWork ℚ
  | 0 => exact 1
  | n + 1 => binary (· * ·) (power x n) (exact x)

@[simp] theorem power_result (x : ℚ) (n : ℕ) : (power x n).result = x ^ n := by
  induction n with
  | zero => simp [power, exact]
  | succ n ih => simp [power, binary, exact, ih, pow_succ]

@[simp] theorem power_steps (x : ℚ) (n : ℕ) : (power x n).steps = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [power, binary, exact, ih]

/-- One multiplication per factor in the factorial. -/
def factorial : ℕ → ArithmeticWork ℕ
  | 0 => exact 1
  | n + 1 => binary (· * ·) (exact (n + 1)) (factorial n)

@[simp] theorem factorial_result (n : ℕ) : (factorial n).result = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => simp [factorial, binary, exact, ih, Nat.factorial_succ]

@[simp] theorem factorial_steps (n : ℕ) : (factorial n).steps = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [factorial, binary, exact, ih]

/-- One subtraction and one multiplication per factor in the descending factorial. -/
def descendingFactorial (n : ℕ) : ℕ → ArithmeticWork ℕ
  | 0 => exact 1
  | j + 1 => binary (· * ·) (binary (· - ·) (exact n) (exact j)) (descendingFactorial n j)

@[simp] theorem descendingFactorial_result (n j : ℕ) :
    (descendingFactorial n j).result = n.descFactorial j := by
  induction j with
  | zero => rfl
  | succ j ih => simp [descendingFactorial, binary, exact, ih, Nat.descFactorial_succ]

@[simp] theorem descendingFactorial_steps (n j : ℕ) : (descendingFactorial n j).steps = 2 * j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [descendingFactorial, binary, exact, ih]
    omega

/-- Compute a binomial coefficient by exact factorial division. -/
def binomial (n j : ℕ) : ArithmeticWork ℕ :=
  binary (· / ·) (descendingFactorial n j) (factorial j)

@[simp] theorem binomial_result (n j : ℕ) : (binomial n j).result = n.choose j := by
  simp [binomial, binary, Nat.choose_eq_descFactorial_div_factorial]

@[simp] theorem binomial_steps (n j : ℕ) : (binomial n j).steps = 3 * j + 1 := by
  simp only [binomial, binary, descendingFactorial_steps, factorial_steps]
  omega

/-- Rational Bernstein basis coefficient, including the cast of the integer binomial. -/
def scalarWeight (n j : ℕ) (x : ℚ) : ArithmeticWork ℚ :=
  let base := binary (· - ·) (exact 1) (exact x)
  let complement := power base.result (n - j)
  let complementWork := ⟨complement.result, base.steps + complement.steps + 1⟩
  binary (· * ·) (binary (· * ·) (unary (fun a : ℕ => (a : ℚ)) (binomial n j)) (power x j))
    complementWork

@[simp] theorem scalarWeight_result (n j : ℕ) (x : ℚ) :
    (scalarWeight n j x).result = bernsteinScalarWeight n j x := by
  simp [scalarWeight, binary, unary, exact, bernsteinScalarWeight]

theorem scalarWeight_bound {n j : ℕ} (h : j ≤ n) (x : ℚ) :
    (scalarWeight n j x).steps ≤ 4 * n + 8 := by
  simp only [scalarWeight, binary, unary, exact, binomial_steps, power_steps]
  omega

/-- Evaluate the tensor sum, recording the work in each coefficient evaluation as well. -/
def tensorWeight {d : ℕ} (deg : Fin d → ℕ) (x : Fin d → ℚ)
    (c : ((i : Fin d) → Fin (deg i + 1)) → ArithmeticWork ℚ) : ArithmeticWork ℚ :=
  sum fun j => binary (· * ·) (c j) (prod fun i => scalarWeight (deg i) (j i).val (x i))

@[simp] theorem tensorWeight_result {d : ℕ} (deg : Fin d → ℕ) (x : Fin d → ℚ)
    (c : ((i : Fin d) → Fin (deg i + 1)) → ArithmeticWork ℚ) :
    (tensorWeight deg x c).result = bernsteinTensorMap deg x (fun j => (c j).result) := by
  simp [tensorWeight, sum, prod, binary, bernsteinTensorMap]

theorem tensorWeight_bound {d n B : ℕ} (deg : Fin d → ℕ) (hd : ∀ i, deg i ≤ n)
    (x : Fin d → ℚ) (c : ((i : Fin d) → Fin (deg i + 1)) → ArithmeticWork ℚ)
    (hc : ∀ j, (c j).steps ≤ B) :
    (tensorWeight deg x c).steps ≤ (n + 1) ^ d * (B + d * (4 * n + 9) + 2) := by
  have hcard : Fintype.card (((i : Fin d) → Fin (deg i + 1))) ≤ (n + 1) ^ d := by
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin]
    calc ∏ i : Fin d, (deg i + 1) ≤ ∏ _ : Fin d, (n + 1) :=
      Finset.prod_le_prod fun i _ => Nat.add_le_add_right (hd i) 1
    _ = (n + 1) ^ d := by simp
  unfold tensorWeight
  refine (sum_bound _ (B := B + d * (4 * n + 9) + 1) (fun j => ?_)).trans ?_
  · have hprod := prod_bound (fun i => scalarWeight (deg i) (j i).val (x i))
      (B := 4 * n + 8) (fun i =>
        (scalarWeight_bound (Nat.le_of_lt_succ (j i).isLt) (x i)).trans (by have hdeg := hd i; omega))
    simp only [Fintype.card_fin] at hprod
    change _ ≤ d * (4 * n + 9) at hprod
    simp only [binary]
    have hcj := hc j
    omega
  · exact Nat.mul_le_mul_right (B + d * (4 * n + 9) + 2) hcard


/-- Evaluate the two calls to the underlying coefficient and their scaled difference. -/
def difference {d : ℕ} (deg : Fin d → ℕ) (r : Fin d) {m : ℕ}
    (hr : deg r = m + 1)
    (c : ((i : Fin d) → Fin (deg i + 1)) → ArithmeticWork ℚ)
    (j : (i : Fin d) → Fin (Function.update deg r m i + 1)) : ArithmeticWork ℚ :=
  let kr : Fin (m + 1) := (by simp [Function.update] :
    Function.update deg r m r + 1 = m + 1) ▸ j r
  let k1 : Fin (deg r + 1) := ⟨kr.val + 1, by omega⟩
  let k0 : Fin (deg r + 1) := ⟨kr.val, by omega⟩
  binary (· * ·) (unary (fun u : ℕ => (u : ℚ)) (exact (m + 1))) (binary (· - ·)
    (c (liftIndex deg r m j k1)) (c (liftIndex deg r m j k0)))

@[simp] theorem difference_result {d : ℕ} (deg : Fin d → ℕ) (r : Fin d) {m : ℕ}
    (hr : deg r = m + 1)
    (c : ((i : Fin d) → Fin (deg i + 1)) → ArithmeticWork ℚ)
    (j : (i : Fin d) → Fin (Function.update deg r m i + 1)) :
    (difference deg r hr c j).result = bernsteinDiffMap deg r hr (fun k => (c k).result) j := rfl

theorem difference_bound {d B : ℕ} (deg : Fin d → ℕ) (r : Fin d) {m : ℕ}
    (hr : deg r = m + 1) (c : ((i : Fin d) → Fin (deg i + 1)) → ArithmeticWork ℚ)
    (hc : ∀ j, (c j).steps ≤ B) (j : (i : Fin d) → Fin (Function.update deg r m i + 1)) :
    (difference deg r hr c j).steps ≤ 2 * B + 3 := by
  simp only [difference, binary, unary, exact]
  have add_bound (a b : (i : Fin d) → Fin (deg i + 1)) :
      1 + ((c a).steps + (c b).steps + 1) + 1 ≤ 2 * B + 3 := by
    have ha := hc a
    have hb := hc b
    omega
  exact add_bound _ _

/-- Evaluate a Hessian entry through two forward differences. -/
def hessian {d : ℕ} (n : ℕ) (hn : 2 ≤ n) (r s : Fin d) (x : Fin d → ℚ)
    (c : BernsteinLPColumn d n → ArithmeticWork ℚ) : ArithmeticWork ℚ :=
  let deg1 : Fin d → ℕ := Function.update (fun _ => n) r (n - 1)
  let m2 : ℕ := if s = r then n - 2 else n - 1
  have hs2 : deg1 s = m2 + 1 := by
    dsimp only [deg1, m2]
    by_cases h : s = r <;> simp [h] <;> omega
  tensorWeight (Function.update deg1 s m2) x
    (difference deg1 s hs2 (difference (fun _ => n) r (by omega) c))

@[simp] theorem hessian_result {d n : ℕ} (hn : 2 ≤ n) (r s : Fin d) (x : Fin d → ℚ)
    (c : BernsteinLPColumn d n → ArithmeticWork ℚ) :
    (hessian n hn r s x c).result = bernsteinHessianMap n hn r s x (fun j => (c j).result) := by
  simp [hessian, bernsteinHessianMap]

theorem hessian_bound {d n B : ℕ} (hn : 2 ≤ n) (r s : Fin d) (x : Fin d → ℚ)
    (c : BernsteinLPColumn d n → ArithmeticWork ℚ) (hc : ∀ j, (c j).steps ≤ B) :
    (hessian n hn r s x c).steps ≤ (n + 1) ^ d * (4 * B + d * (4 * n + 9) + 11) := by
  let deg1 : Fin d → ℕ := Function.update (fun _ => n) r (n - 1)
  let m2 : ℕ := if s = r then n - 2 else n - 1
  have hdeg (i : Fin d) : Function.update deg1 s m2 i ≤ n := by
    by_cases hs : i = s
    · subst i
      by_cases hr : s = r <;> simp [m2, hr]
    · rw [Function.update_of_ne hs]
      by_cases hr : i = r <;> simp [deg1, hr]
  have hs2 : deg1 s = m2 + 1 := by
    dsimp only [deg1, m2]
    by_cases h : s = r <;> simp [h] <;> omega
  let cb := difference deg1 s hs2 (difference (fun _ => n) r (m := n - 1) (by omega) c)
  change (tensorWeight (Function.update deg1 s m2) x cb).steps ≤ _
  have h := tensorWeight_bound _ hdeg x cb (B := 4 * B + 9) (fun j => by
    dsimp only [cb]
    have hw := difference_bound deg1 s hs2 _ (fun k =>
      difference_bound (fun _ => n) r (m := n - 1) (by omega) c hc k) j
    exact hw.trans (by omega))
  exact h.trans (Nat.mul_le_mul_left _ (by omega))

/-- Evaluate the two sums and scalar multiplications in one curvature coefficient. -/
def curvature {d b : ℕ} (n : ℕ) (hn : 2 ≤ n) (ι : Fin b → Fin d) (x : Fin d → ℚ)
    (v : Fin b → ℚ) (c : BernsteinLPColumn d n → ArithmeticWork ℚ) : ArithmeticWork ℚ :=
  sum fun r => sum fun s => binary (· * ·) (binary (· * ·) (exact (v r)) (exact (v s)))
    (hessian n hn (ι r) (ι s) x c)

@[simp] theorem curvature_result {d b n : ℕ} (hn : 2 ≤ n) (ι : Fin b → Fin d)
    (x : Fin d → ℚ) (v : Fin b → ℚ) (c : BernsteinLPColumn d n → ArithmeticWork ℚ) :
    (curvature n hn ι x v c).result = bernsteinCurvatureMap n hn ι x v (fun j => (c j).result) := by
  simp [curvature, bernsteinCurvatureMap, LinearMap.sum_apply, sum, binary, exact]

theorem curvature_bound {d b n B : ℕ} (hn : 2 ≤ n) (ι : Fin b → Fin d) (x : Fin d → ℚ)
    (v : Fin b → ℚ) (c : BernsteinLPColumn d n → ArithmeticWork ℚ) (hc : ∀ j, (c j).steps ≤ B) :
    (curvature n hn ι x v c).steps ≤
      b * (b * ((n + 1) ^ d * (4 * B + d * (4 * n + 9) + 11) + 3) + 1) := by
  let H := (n + 1) ^ d * (4 * B + d * (4 * n + 9) + 11)
  have hinner (r : Fin b) : (sum fun s => binary (· * ·)
      (binary (· * ·) (exact (v r)) (exact (v s))) (hessian n hn (ι r) (ι s) x c)).steps ≤
      b * (H + 3) := by
    let entry (s : Fin b) := binary (· * ·) (binary (· * ·) (exact (v r)) (exact (v s)))
      (hessian n hn (ι r) (ι s) x c)
    have h := sum_bound entry (B := H + 2) (fun s => by
      have hh := hessian_bound hn (ι r) (ι s) x c hc
      change (hessian n hn (ι r) (ι s) x c).steps ≤ H at hh
      simp only [entry, binary, exact]
      omega)
    simpa only [Fintype.card_fin, Nat.add_assoc] using h
  simpa only [curvature, Fintype.card_fin, H] using sum_bound _ hinner


/-- Evaluate one exact LP matrix entry from available grid and direction coordinates. -/
def matrixCoefficient {k l n N J : ℕ} (hn : 2 ≤ n)
    (row : BernsteinLPRow k l n N J) (col : BernsteinLPColumn ((k - 1) + (l - 1)) n) :
    ArithmeticWork ℚ :=
  let c j := exact (bernsteinUnitColumn col j : ℚ)
  match row with
  | .inl (side, i) =>
      if side then exact (bernsteinUnitColumn i col) else unary Neg.neg (exact (bernsteinUnitColumn i col))
  | .inr (m, .inl _) =>
      unary Neg.neg (tensorWeight (fun _ => n) (bernsteinSimplexPoint m) c)
  | .inr (m, .inr (.inl v)) =>
      curvature n hn (Fin.castAdd (l - 1)) (bernsteinSimplexPoint m) (bernsteinDirectionPoint v) c
  | .inr (m, .inr (.inr v)) =>
      curvature n hn (Fin.natAdd (k - 1)) (bernsteinSimplexPoint m) (bernsteinDirectionPoint v) c

@[simp] theorem matrixCoefficient_result {k l n N J : ℕ} (hn : 2 ≤ n)
    (row : BernsteinLPRow k l n N J) (col : BernsteinLPColumn ((k - 1) + (l - 1)) n)
    (M ε : ℚ) (F : BernsteinSimplexNumerators k l N → ℚ) :
    (matrixCoefficient hn row col).result = (mkRationalBernsteinLP k l n N J hn M ε F).coef row col := by
  rcases row with ⟨side, r⟩ | ⟨m, u | a | b⟩
  · cases side <;> rfl
  · simp [matrixCoefficient, mkRationalBernsteinLP, unary, exact]
  · simp [matrixCoefficient, mkRationalBernsteinLP, exact]
  · simp [matrixCoefficient, mkRationalBernsteinLP, exact]

/-- Common bound for evaluating any matrix coefficient once its grid coordinates are available. -/
def matrixEntryOperations (d n : ℕ) : ℕ :=
  (n + 1) ^ d * (d * (4 * n + 9) + 2) +
    d * (d * ((n + 1) ^ d * (d * (4 * n + 9) + 11) + 3) + 1) + 1

theorem matrixCoefficient_bound {k l n N J : ℕ} (hn : 2 ≤ n)
    (row : BernsteinLPRow k l n N J) (col : BernsteinLPColumn ((k - 1) + (l - 1)) n) :
    (matrixCoefficient hn row col).steps ≤ matrixEntryOperations ((k - 1) + (l - 1)) n := by
  let d := (k - 1) + (l - 1)
  let E := (n + 1) ^ d * (d * (4 * n + 9) + 2)
  let H := (n + 1) ^ d * (d * (4 * n + 9) + 11)
  change _ ≤ E + d * (d * (H + 3) + 1) + 1
  have hblock {b : ℕ} (hb : b ≤ d) (ι : Fin b → Fin d) (x : Fin d → ℚ) (v : Fin b → ℚ) :
      (curvature n hn ι x v fun j => exact (bernsteinUnitColumn col j : ℚ)).steps ≤
        d * (d * (H + 3) + 1) := by
    have h := curvature_bound hn ι x v (fun j => exact (bernsteinUnitColumn col j : ℚ))
      (B := 0) (fun _ => le_refl 0)
    simp only [Nat.mul_zero, Nat.zero_add] at h
    change _ ≤ b * (b * (H + 3) + 1) at h
    exact h.trans (Nat.mul_le_mul hb (Nat.add_le_add_right (Nat.mul_le_mul_right _ hb) 1))
  rcases row with ⟨side, r⟩ | ⟨m, u | a | b⟩
  · cases side <;> simp [matrixCoefficient, unary, exact]
  · have h := tensorWeight_bound (fun _ : Fin d => n) (fun _ => le_rfl)
      (bernsteinSimplexPoint m) (fun j => exact (bernsteinUnitColumn col j : ℚ))
      (B := 0) (fun _ => le_refl 0)
    simp only [Nat.zero_add] at h
    change _ ≤ E at h
    change (tensorWeight (fun _ : Fin d => n) (bernsteinSimplexPoint m)
      (fun j => exact (bernsteinUnitColumn col j : ℚ))).steps + 1 ≤ _
    omega
  · exact (hblock (Nat.le_add_right _ _) _ _ _).trans (by omega)
  · exact (hblock (Nat.le_add_left _ _) _ _ _).trans (by omega)

end ArithmeticWork

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
