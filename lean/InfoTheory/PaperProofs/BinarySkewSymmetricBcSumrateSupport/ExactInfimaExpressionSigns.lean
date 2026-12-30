import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaIntervalDerivatives

/-! # Finite sign tests on exact parameter boxes -/

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.RootExpression

open RootInterval

@[simp] theorem value_add {n : ℕ} (z : Fin n → ℝ) (a b : RootExpression n) :
    (a + b).value z = a.value z + b.value z := rfl
@[simp] theorem value_sub {n : ℕ} (z : Fin n → ℝ) (a b : RootExpression n) :
    (a - b).value z = a.value z - b.value z := rfl
@[simp] theorem value_mul {n : ℕ} (z : Fin n → ℝ) (a b : RootExpression n) :
    (a * b).value z = a.value z * b.value z := rfl
@[simp] theorem value_div {n : ℕ} (z : Fin n → ℝ) (a b : RootExpression n) :
    (a / b).value z = a.value z / b.value z := rfl
@[simp] theorem value_neg {n : ℕ} (z : Fin n → ℝ) (a : RootExpression n) :
    (-a).value z = -a.value z := rfl
@[simp] theorem value_nat {n : ℕ} (z : Fin n → ℝ) (k : ℕ) :
    (OfNat.ofNat k : RootExpression n).value z = (k : ℝ) := by
  change (((k : ℚ) : ℝ)) = (k : ℝ)
  norm_cast

open scoped BigOperators

def finSum {n : ℕ} : (k : ℕ) → (Fin k → RootExpression n) → RootExpression n
  | 0, _ => 0
  | k + 1, f => f 0 + finSum k (fun i => f i.succ)

@[simp] theorem finSum_value {n : ℕ} (z : Fin n → ℝ) (k : ℕ) (f : Fin k → RootExpression n) :
    (finSum k f).value z = ∑ i, (f i).value z := by
  induction k with
  | zero =>
    change ((0 : ℚ) : ℝ) = ∑ i : Fin 0, (f i).value z
    simp
  | succ k ih => simp [finSum, ih, Fin.sum_univ_succ]

def positiveOnBox {n : ℕ} (box : Fin n → RootInterval) (e : RootExpression n) : Bool :=
  match intervals box (fun _ => point 0) e with
  | some (v, _) => decide (0 < v.lower)
  | none => false

theorem value_pos_of_positiveOnBox {n : ℕ} (box : Fin n → RootInterval) (e : RootExpression n)
    (hCert : positiveOnBox box e = true) {z : Fin n → ℝ} (hz : ∀ i, (box i).Contains (z i)) : 0 < e.value z := by
  cases h : intervals box (fun _ => point 0) e with
  | none => simp [positiveOnBox, h] at hCert
  | some data =>
    obtain ⟨v, d⟩ := data
    have hv : 0 < v.lower := by simpa [positiveOnBox, h] using hCert
    have hV := (intervals_sound box (fun _ => point 0) z (fun _ => 0) hz
      (fun _ => by simpa only [Rat.cast_zero] using point_contains 0) _ h).1
    exact (Rat.cast_pos.mpr hv).trans_le hV.1

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.RootExpression

run_cmd do
  for result in [``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.RootExpression.finSum_value,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.RootExpression.value_pos_of_positiveOnBox] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
