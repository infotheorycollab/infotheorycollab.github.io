import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.Genie
import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.PairPartition
import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.Binary
import Mathlib.Analysis.Complex.ExponentialBounds

namespace InfoTheory.PaperProofs.CodedTraceCapacityDeficit
open InfoTheory.Bridge InfoTheory.Solutions.DnaStorageUnorderedChannel

variable (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1) (T : ℕ)
include hq hq'

theorem trace_pair_deficit {I : Type*} [Fintype I] [Nonempty I] {m : ℕ} (hm : 0 < m)
    (e : I × Bool ↪ (Fin m → Bool)) :
    let W := traceDMC q hq hq' T m
    let D := ∑ i, (2 - 2 ^ (rowChannel W (fun b => e (i,b))).capacity)
    traceCapacity q hq hq' T ≤ W.capacity / m ∧
    W.capacity / m ≤ 1 + log2 (1 - D / 2 ^ m) / m ∧
    1 + log2 (1 - D / 2 ^ m) / m ≤ 1 - D / (2 ^ m * m * Real.log 2) :=
  ⟨traceCapacity_le_block q hq hq' T hm,
    pair_deficit (traceDMC q hq hq' T m) e hm (by simp)⟩

omit hq hq' in
theorem binary_chord {Y : Type*} [Fintype Y] (W : DMC Bool Y) :
    1 - W.capacity ≤ 2 - 2 ^ W.capacity := by
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have h : W.capacity ≤ 1 := (Known.capacity_le_log_card_input W).trans_eq
    (by simp [log2, div_self hl.ne'])
  have hc := (convexOn_rpow_left (by norm_num : (0:ℝ) < 2)).2
    (Set.mem_univ (0:ℝ)) (Set.mem_univ 1) (sub_nonneg.mpr h)
    (Known.capacity_nonneg W) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.rpow_zero, Real.rpow_one] at hc
  linarith

theorem trace_single_pair {m : ℕ} (hm : 0 < m) {u v : Fin m → Bool} (hne : u ≠ v) :
    let W := traceDMC q hq hq' T m
    let B := rowChannel W (fun b : Bool => if b then v else u)
    traceCapacity q hq hq' T ≤ W.capacity / m ∧
    (1 - B.capacity) / (2 ^ m * m * Real.log 2) ≤ 1 - W.capacity / m := by
  intro W B
  let e : Unit × Bool ↪ (Fin m → Bool) :=
    ⟨fun x => if x.2 then v else u, by
      rintro ⟨⟨⟩,a⟩ ⟨⟨⟩,b⟩
      cases a <;> cases b <;> simp [hne, Ne.symm hne]⟩
  obtain ⟨h₁,h₂,h₃⟩ := trace_pair_deficit q hq hq' T hm e
  have h : W.capacity / m ≤ 1 - (2 - 2 ^ B.capacity) / (2 ^ m * m * Real.log 2) := by
    have H := h₂.trans h₃
    rw [Fintype.sum_unique] at H
    exact H
  exact ⟨h₁,(div_le_div_of_nonneg_right (binary_chord B) (by positivity)).trans
    (by linarith)⟩

theorem trace_bhattacharyya_deficit {m : ℕ} (hm : 0 < m)
    {u v : Fin m → Bool} (hne : u ≠ v) :
    let W := traceDMC q hq hq' T m
    let V := deletionDMC q hq hq' m
    let ρ := traceAffinity (dmcRow V u) (dmcRow V v)
    1 - W.capacity / m ≤ 1 - traceCapacity q hq hq' T ∧
    ρ ^ (2*T) / (2 * 2 ^ m * m * Real.log 2) ≤ 1 - W.capacity / m := by
  intro W V ρ
  let B := rowChannel W (fun b : Bool => if b then v else u)
  obtain ⟨h₁,h₂⟩ := trace_single_pair q hq hq' T hm hne
  have h : (ρ ^ T) ^ 2 / 2 ≤ 1 - B.capacity := by
    have ha : traceAffinity (dmcRow B false) (dmcRow B true) = ρ ^ T :=
      traceAffinity_power_rows V T u v
    rw [← ha]
    exact binaryCapacity_deficit_ge_affinity_sq B
  rw [Nat.mul_comm 2 T, pow_mul, mul_assoc 2, mul_assoc 2, ← div_div]
  exact ⟨sub_le_sub_left h₁ _, (div_le_div_of_nonneg_right h (by positivity)).trans h₂⟩

theorem trace_tv_threshold {m : ℕ} (hm : 0 < m)
    {u v : Fin m → Bool} (hne : u ≠ v)
    (htv : tvDistance (dmcRow (traceDMC q hq hq' T m) u)
      (dmcRow (traceDMC q hq hq' T m) v) ≤ 1/4) :
    let W := traceDMC q hq hq' T m
    1 - W.capacity / m ≤ 1 - traceCapacity q hq hq' T ∧
    1 / ((m:ℝ) * 2 ^ m) < 1 - W.capacity / m := by
  intro W
  let B := rowChannel W (fun b : Bool => if b then v else u)
  have ht : B.capacity ≤ 1/4 := (binaryCapacity_le_tv B).trans htv
  obtain ⟨h₁,h₂⟩ := trace_single_pair q hq hq' T hm hne
  refine ⟨sub_le_sub_left h₁ _, lt_of_lt_of_le ?_ h₂⟩
  change _ < (1 - B.capacity) / _
  rw [mul_comm (m:ℝ), ← div_div (1 - B.capacity), div_right_comm]
  apply div_lt_div_of_pos_right _ (by positivity)
  rw [lt_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))]
  linarith [Real.log_two_lt_d9]

end InfoTheory.PaperProofs.CodedTraceCapacityDeficit

open Lean InfoTheory.PaperProofs.CodedTraceCapacityDeficit in
run_cmd do
  for result in [``trace_pair_deficit, ``trace_single_pair, ``trace_bhattacharyya_deficit,
      ``trace_tv_threshold] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
