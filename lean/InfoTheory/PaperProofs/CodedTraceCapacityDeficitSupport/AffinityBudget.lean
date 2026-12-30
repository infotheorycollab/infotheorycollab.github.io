import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.HardPair
import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.Hellinger

namespace InfoTheory.PaperProofs.CodedTraceCapacityDeficit
open InfoTheory.Bridge InfoTheory.Solutions.DnaStorageUnorderedChannel

variable (q : ℝ) (hq : 0 < q) (hq' : q < 1)
include hq hq'

noncomputable def affinity {m : ℕ} (u v : Fin m → Bool) :=
  traceAffinity (dmcRow (deletionDMC q hq.le hq'.le m) u)
    (dmcRow (deletionDMC q hq.le hq'.le m) v)

theorem affinity_bounds {m : ℕ} {u v : Fin m → Bool} (hne : u ≠ v) :
    0 < affinity q hq hq' u v ∧ affinity q hq hq' u v < 1 := by
  let W := deletionDMC q hq.le hq'.le m
  let y : Trace m := ⟨⟨m,by omega⟩,u⟩
  have he (x : Fin m → Bool) : W.trans x y = if x = u then (1-q)^m else 0 := by
    change deletionProb q (List.ofFn x) (List.ofFn u) = _
    rw [deletionProb, Known.subseqCount_of_length_eq _ _ (by simp)]
    simp [List.ofFn_injective.eq_iff, ite_mul]
  have hp : 0 < (dmcRow W u).pmf y := by
    change 0 < W.trans u y
    rw [he, ite_eq_left rfl]
    exact pow_pos (sub_pos.mpr hq') _
  have hz : (dmcRow W v).pmf y = 0 := by
    change W.trans v y = 0
    rw [he, ite_eq_right (Ne.symm hne)]
  constructor
  · let z : Trace m := ⟨0, Fin.elim0⟩
    have h (x : Fin m → Bool) : 0 < (dmcRow W x).pmf z := by
      change 0 < deletionProb q (List.ofFn x) []
      have hc : subseqCount (List.ofFn x) [] = 1 := by cases List.ofFn x <;> rfl
      simpa [deletionProb, hc] using pow_pos hq m
    exact Finset.sum_pos' (fun a _ => Real.sqrt_nonneg _)
      ⟨z,Finset.mem_univ _,Real.sqrt_pos.mpr (mul_pos (h u) (h v))⟩
  · suffices 0 < traceHellingerSq (dmcRow W u) (dmcRow W v) from sub_pos.mp this
    rw [traceHellingerSq_eq_sum]
    refine Finset.sum_pos' (fun a _ => by positivity) ⟨y,Finset.mem_univ _,?_⟩
    rw [hz, Real.sqrt_zero, sub_zero, Real.sq_sqrt hp.le]
    positivity

/-- The maximization over the finite set of distinct words is attained. -/
theorem affinity_max {m : ℕ} (hm : 0 < m) :
    ∃ u v : Fin m → Bool, u ≠ v ∧ ∀ a b : Fin m → Bool, a ≠ b →
      affinity q hq hq' a b ≤ affinity q hq hq' u v := by
  classical
  let s := Finset.univ.filter (fun p : (Fin m → Bool) × (Fin m → Bool) => p.1 ≠ p.2)
  have hs : s.Nonempty := by
    refine ⟨(fun _ => false,fun _ => true),Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    exact fun h => Bool.false_ne_true (congrFun h ⟨0,hm⟩)
  obtain ⟨⟨u,v⟩,h,hmax⟩ := Finset.exists_max_image s
    (fun p => affinity q hq hq' p.1 p.2) hs
  exact ⟨u,v,(Finset.mem_filter.mp h).2,fun a b hab =>
    hmax (a,b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hab⟩)⟩

/-- A trace-count bound for every feasible budget (including its minimum),
at any distinct pair, in particular any maximizing pair. -/
theorem affinity_budget {T m : ℕ} {ε : ℝ} (_he : 0 < ε) (hm : 0 < m)
    (hF : Feasible q hq.le hq'.le ε T) {u v : Fin m → Bool} (hne : u ≠ v) :
    Real.log (1 / (2 * 2 ^ m * (m:ℝ) * Real.log 2 * ε)) /
      (2 * Real.log (1 / affinity q hq hq' u v)) ≤ T := by
  let ρ := affinity q hq hq' u v
  let A := 2 * 2 ^ m * (m:ℝ) * Real.log 2
  have ha : 0 < A := by unfold A; positivity
  obtain ⟨hp,hl⟩ := affinity_bounds q hq hq' hne
  have hl' : 0 < Real.log (1/ρ) := Real.log_pos ((one_lt_div hp).mpr hl)
  obtain ⟨h₁,h₂⟩ := trace_bhattacharyya_deficit q hq.le hq'.le T hm hne
  have h : ρ ^ (2*T) / A ≤ ε := (h₂.trans h₁).trans (by
    linarith [feasible_le_capacity q hq.le hq'.le hF])
  have hx := (div_le_iff₀ ha).mp h
  have hρ : 0 < ρ := hp
  have hlog := Real.log_le_log (pow_pos hρ _) hx
  rw [Real.log_pow, mul_comm ε A] at hlog
  change Real.log (1 / (A * ε)) / (2 * Real.log (1/ρ)) ≤ _
  rw [div_le_iff₀ (by positivity), one_div, Real.log_inv, one_div, Real.log_inv]
  push_cast at hlog
  linarith

end InfoTheory.PaperProofs.CodedTraceCapacityDeficit

open Lean InfoTheory.PaperProofs.CodedTraceCapacityDeficit in
run_cmd do
  for result in [``affinity_bounds, ``affinity_max, ``affinity_budget] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
