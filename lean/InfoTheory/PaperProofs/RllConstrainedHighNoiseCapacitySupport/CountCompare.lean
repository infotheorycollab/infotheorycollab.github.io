import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.CountEvent

/-! Arbitrary test-set bounds for disjoint pairs of edges. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open MeasureTheory Filter
open scoped Classical
noncomputable section

def trialTest (q : ℝ) : ℕ → (ℕ → Prop) → ℝ
  | 0, R => if R 0 then 1 else 0
  | n+1, R => (1-q)*trialTest q n R + q*trialTest q n (R ∘ Nat.succ)

variable {μ : ProbabilityMeasure Paths} {q e : ℝ}
local notation "M" => (μ : Measure Paths)

lemma PairControl.double_next (h : PairControl μ q e)
    {P : Set Paths} {a : ℤ} (hp : MeasurableSet[historySigma a] P)
    (k : ℕ) (R : ℕ → Prop) :
    |hitNext μ P a k R+hitNext μ P a (k+1) R-hitProb μ P a k R*q| ≤ 2*e := by
  have h1 := abs_le.mp (h.sum _ _ (countHit_meas hp k R))
  have h2 := abs_le.mp (hitNext_close μ h P a k R)
  rw [hitNext,hitProb,abs_le]
  constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2]

lemma PairControl.step (h : PairControl μ q e)
    {P : Set Paths} {a : ℤ} (hp : MeasurableSet[historySigma a] P)
    (k : ℕ) (R : ℕ → Prop) :
    |hitProb μ P a (k+2) R-
      ((1-q)*hitProb μ P a k R+q*hitProb μ P a k (R ∘ Nat.succ))| ≤ 4*e := by
  have h1 := abs_le.mp (h.double_next hp k R)
  have h2 := abs_le.mp (h.double_next hp k (R ∘ Nat.succ))
  rw [hitProb_step μ hp (k+1),hitProb_step μ hp k,abs_le]
  constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2]

lemma PairControl.even (h : PairControl μ q e)
    {P : Set Paths} {a : ℤ} (hp : MeasurableSet[historySigma a] P)
    (n : ℕ) (R : ℕ → Prop) :
    |hitProb μ P a (2*n) R-(M).real P*trialTest q n R| ≤ 4*n*e := by
  induction n generalizing R with
  | zero =>
    by_cases hr : R 0 <;> simp [hitProb,trialTest,countHit,edgeCount,defects,hr]
  | succ n ih =>
    have ha := abs_le.mp (h.step hp (2*n) R)
    have hb := abs_le.mp (ih R)
    have hc := abs_le.mp (ih (R ∘ Nat.succ))
    have hq := sub_nonneg.mpr h.prob.2
    rw [Nat.mul_succ,trialTest,Nat.cast_succ,abs_le]
    constructor <;> linarith only [ha.1,ha.2,mul_le_mul_of_nonneg_left hb.1 hq,
      mul_le_mul_of_nonneg_left hb.2 hq,mul_le_mul_of_nonneg_left hc.1 h.prob.1,
      mul_le_mul_of_nonneg_left hc.2 h.prob.1]

theorem count_compare (hs : ShiftStationary μ) (hl : LegalPaths μ) (h : PairControl μ q e)
    {P : Set Paths} {a : ℤ} (hp : MeasurableSet[historySigma a] P)
    (k : ℕ) (R : ℕ → Prop) :
    |hitProb μ P a k R-(M).real P*trialTest q (k/2) R| ≤
      4*((k/2:ℕ):ℝ)*e+(fromPaths μ hs).bias := by
  have hd := (stationary_lags _ (fromPaths_legal _ hs hl)).1
  have he := abs_le.mp (h.even hp (k/2) R)
  let j := 2*(k/2)
  rw [show 2*(k/2) = j from rfl] at he
  rcases (show k = j ∨ k = j+1 by unfold j; omega) with hj|hj
  · conv => lhs; arg 1; lhs; rw [hj]
    exact (abs_le.mpr he).trans (le_add_of_nonneg_right hd)
  have hb (T : ℕ → Prop) : 0 ≤ hitNext μ P a j T ∧
      hitNext μ P a j T ≤ (fromPaths μ hs).bias :=
    ⟨measureReal_nonneg,(measureReal_mono Set.inter_subset_right).trans_eq
      (defectEvent_mass hs hl _)⟩
  have h1 := hb R
  have h2 := hb (R ∘ Nat.succ)
  conv => lhs; arg 1; lhs; rw [hj,hitProb_step μ hp]
  rw [abs_le]
  constructor <;> linarith only [he.1,he.2,h1.1,h1.2,h2.1,h2.2]

end
run_cmd do
  for result in #[``PairControl.double_next, ``PairControl.step, ``PairControl.even, ``count_compare] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
