import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationStageArithmetic

/-! Finite searches for the stage parameters with rational directional balance. -/

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- Search the bounded natural range using rational comparisons. -/
def rationalStageLength (p : ℚ) (d cap : ℕ) : ℕ :=
  ((Finset.range (cap + 1)).filter (fun j => 1 ≤ (d : ℚ) * p ^ (4 * j))).sup id

theorem rationalStageLength_eq {p : ℚ} {d cap : ℕ} (hp : 0 < p) (hp' : p < 1) (hd : 1 ≤ d)
    (hCap : coverStageLength (p : ℝ) (d : ℝ) ≤ cap) :
    rationalStageLength p d cap = coverStageLength (p : ℝ) (d : ℝ) := by
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  have hpR' : (p : ℝ) < 1 := by exact_mod_cast hp'
  have hdR : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hCheck (j : ℕ) : 1 ≤ (d : ℚ) * p ^ (4 * j) ↔ j ≤ coverStageLength (p : ℝ) (d : ℝ) := by
    rw [le_coverStageLength_iff hpR hpR' hdR]
    constructor <;> intro h <;> exact_mod_cast h
  unfold rationalStageLength
  apply le_antisymm
  · apply Finset.sup_le
    intro j hj
    exact (hCheck j).mp (Finset.mem_filter.mp hj).2
  · apply Finset.le_sup (f := id) (b := coverStageLength (p : ℝ) (d : ℝ))
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hCap),
      (hCheck _).mpr le_rfl⟩

/-- Test the upper threshold with exact rational arithmetic. -/
def rationalStageThreshold (p : ℚ) (d k cap : ℕ) : ℕ :=
  let μ := (d : ℚ) * p ^ k
  let choices := (Finset.range (cap + 1)).filter (fun t : ℕ =>
    μ ≤ (t : ℚ) ∧ (4 * μ) ^ 8 ≤ ((t : ℚ) - μ) ^ 8 * (d : ℚ))
  if h : choices.Nonempty then choices.min' h else cap

theorem rationalStageThreshold_eq {p : ℚ} {d cap : ℕ} (hp : 0 < p) (hd : 0 < d)
    (hCap : coverStageThreshold (p : ℝ) (d : ℝ) ≤ cap) :
    rationalStageThreshold p d (coverStageLength (p : ℝ) (d : ℝ)) cap =
      coverStageThreshold (p : ℝ) (d : ℝ) := by
  let k := coverStageLength (p : ℝ) (d : ℝ)
  let t := coverStageThreshold (p : ℝ) (d : ℝ)
  let μ := (d : ℚ) * p ^ k
  let choices := (Finset.range (cap + 1)).filter (fun a : ℕ =>
    μ ≤ (a : ℚ) ∧ (4 * μ) ^ 8 ≤ ((a : ℚ) - μ) ^ 8 * (d : ℚ))
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hc (a : ℕ) : (μ ≤ (a : ℚ) ∧ (4 * μ) ^ 8 ≤ ((a : ℚ) - μ) ^ 8 * (d : ℚ)) ↔ t ≤ a := by
    have hEquiv := coverStageThreshold_le_iff hpR hdR a
    change coverStageThreshold (p : ℝ) (d : ℝ) ≤ a ↔
      (d : ℝ) * (p : ℝ) ^ k ≤ (a : ℝ) ∧
      (4 * ((d : ℝ) * (p : ℝ) ^ k)) ^ 8 ≤
        ((a : ℝ) - (d : ℝ) * (p : ℝ) ^ k) ^ 8 * (d : ℝ) at hEquiv
    rw [show t = coverStageThreshold (p : ℝ) (d : ℝ) from rfl, hEquiv]
    dsimp only [μ, k]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩
  have ht : t ∈ choices :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hCap), (hc t).mpr le_rfl⟩
  have hFound : choices.Nonempty := ⟨t, ht⟩
  change (if h : choices.Nonempty then choices.min' h else cap) = t
  rw [dite_eq_left hFound]
  have hMin : choices.min' hFound ∈ choices := Finset.min'_mem choices hFound
  change choices.min' hFound ∈ (Finset.range (cap + 1)).filter (fun a : ℕ =>
    μ ≤ (a : ℚ) ∧ (4 * μ) ^ 8 ≤ ((a : ℚ) - μ) ^ 8 * (d : ℚ)) at hMin
  exact le_antisymm (Finset.min'_le choices _ ht) ((hc _).mp (Finset.mem_filter.mp hMin).2)

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
