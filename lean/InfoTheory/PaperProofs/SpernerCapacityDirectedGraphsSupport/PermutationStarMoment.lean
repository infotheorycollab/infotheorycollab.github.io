import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-! A finite factorial-moment bound valid after conditioning the sample space. -/

open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- Each bad outcome contains at least `t.choose j` witnesses consisting of
`j` distinct missed demands. Counting the same incidences by demand subset
bounds the number of bad outcomes. -/
theorem card_missed_threshold_mul_choose_le {Ω I : Type*}
    (samples : Finset Ω) (demands : Finset I) (miss : Ω → I → Prop) (t j : ℕ) :
    (samples.filter (fun ω => t ≤ (demands.filter (miss ω)).card)).card * t.choose j ≤
      ∑ S ∈ demands.powersetCard j,
        (samples.filter fun ω => ∀ i ∈ S, miss ω i).card := by
  let subsets := demands.powersetCard j
  let bad (ω : Ω) := t ≤ (demands.filter (miss ω)).card
  let witnesses (ω : Ω) := subsets.filter (fun S => ∀ i ∈ S, miss ω i)
  have hWitness (ω : Ω) : witnesses ω = (demands.filter (miss ω)).powersetCard j := by
    ext S
    change S ∈ subsets.filter (fun C => ∀ i ∈ C, miss ω i) ↔
      S ∈ (demands.filter (miss ω)).powersetCard j
    rw [Finset.mem_filter]
    constructor
    · intro h
      obtain ⟨hSub, hSize⟩ := Finset.mem_powersetCard.mp h.1
      exact Finset.mem_powersetCard.mpr ⟨fun i hi => Finset.mem_filter.mpr ⟨hSub hi, h.2 i hi⟩, hSize⟩
    · intro h
      obtain ⟨hSub, hSize⟩ := Finset.mem_powersetCard.mp h
      exact ⟨Finset.mem_powersetCard.mpr ⟨fun i hi => (Finset.mem_filter.mp (hSub hi)).1, hSize⟩,
        fun i hi => (Finset.mem_filter.mp (hSub hi)).2⟩
  have hPoint (ω : Ω) : (if bad ω then t.choose j else 0) ≤ (witnesses ω).card := by
    by_cases h : bad ω
    · rw [if_pos h, hWitness, Finset.card_powersetCard]
      exact Nat.choose_le_choose j h
    · simp [h]
  have hCount : (samples.filter bad).card * t.choose j =
      ∑ ω ∈ samples, if bad ω then t.choose j else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const_nat (fun _ _ => rfl)]
  have hDouble : (∑ ω ∈ samples, (witnesses ω).card) =
      ∑ S ∈ subsets, (samples.filter fun ω => ∀ i ∈ S, miss ω i).card := by
    have hRow (ω : Ω) : (witnesses ω).card =
        ∑ S ∈ subsets, if ∀ i ∈ S, miss ω i then (1 : ℕ) else 0 := by
      unfold witnesses
      rw [← Finset.sum_filter, Finset.sum_const_nat (fun _ _ => rfl), Nat.mul_one]
    have hCol (S : Finset I) : (samples.filter fun ω => ∀ i ∈ S, miss ω i).card =
        ∑ ω ∈ samples, if ∀ i ∈ S, miss ω i then (1 : ℕ) else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const_nat (fun _ _ => rfl), Nat.mul_one]
    simp only [hRow, hCol]
    exact Finset.sum_comm
  calc
    _ = ∑ ω ∈ samples, if bad ω then t.choose j else 0 := hCount
    _ ≤ ∑ ω ∈ samples, (witnesses ω).card := Finset.sum_le_sum fun ω _ => hPoint ω
    _ = _ := hDouble

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
