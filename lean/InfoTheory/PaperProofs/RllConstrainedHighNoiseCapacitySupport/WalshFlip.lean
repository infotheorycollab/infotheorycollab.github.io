import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.CellSpread
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! A last-coordinate split of a Walsh polynomial. The averaging
measure throughout is the fair iid law on the full input cube. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset InfoTheory.Bridge InfoTheory.Known.Operational
noncomputable section
variable {T : ℕ}

def walshSeries (s : Finset (Fin T)) (w : Finset (Fin T) → ℝ) (x : Words T) :=
  ∑ r ∈ s.powerset, w r * cellCharacter r x

def walshWeight (s : Finset (Fin T)) (w : Finset (Fin T) → ℝ) (c : ℝ) :=
  ∑ r ∈ s.powerset, c^r.card * (w r)^2

variable {s : Finset (Fin T)} {i : Fin T} (hi : i ∉ s) (w : Finset (Fin T) → ℝ)
include hi

lemma walshSeries_insert (x : Words T) :
    walshSeries (insert i s) w x =
      walshSeries s w x + spin (x i) * walshSeries s (w ∘ insert i) x := by
  unfold walshSeries
  rw [sum_powerset_insert hi,mul_sum]
  congr 1
  refine sum_congr rfl fun r hr => ?_
  have h := notMem_mono (mem_powerset.mp hr) hi
  rw [cellCharacter,prod_insert h]
  exact mul_left_comm _ _ _

lemma walshWeight_insert (c : ℝ) :
    walshWeight (insert i s) w c =
      walshWeight s w c + c * walshWeight s (w ∘ insert i) c := by
  unfold walshWeight
  rw [sum_powerset_insert hi,mul_sum]
  congr 1
  refine sum_congr rfl fun r hr => ?_
  have h := notMem_mono (mem_powerset.mp hr) hi
  rw [card_insert_of_notMem h,pow_succ,Function.comp_apply]
  ring

lemma walshSeries_flip (x : Words T) :
    walshSeries s w (flipSeed i x) = walshSeries s w x := by
  refine sum_congr rfl fun r hr => ?_
  apply congrArg (w r * ·)
  refine prod_congr rfl fun j hj => ?_
  have h : j ≠ i := fun h => hi (h ▸ mem_powerset.mp hr hj)
  simp [flipSeed,h]

lemma walshSeries_reflect (x : Words T) :
    walshSeries (insert i s) w (flipSeed i x) =
      walshSeries s w x - spin (x i) * walshSeries s (w ∘ insert i) x := by
  rw [walshSeries_insert hi,walshSeries_flip hi,walshSeries_flip hi]
  have he : spin (flipSeed i x i) = -spin (x i) := by
    cases h : x i <;> simp [spin,flipSeed,h]
  rw [he,neg_mul,sub_eq_add_neg]

lemma walsh_second_step :
    av (iidDist fairSeed T) (fun x => walshSeries (insert i s) w x ^ 2) =
      av (iidDist fairSeed T) (fun x => walshSeries s w x ^ 2) +
      av (iidDist fairSeed T) (fun x => walshSeries s (w ∘ insert i) x ^ 2) := by
  trans av (iidDist fairSeed T) (fun x => walshSeries s w x ^ 2 +
    walshSeries s (w ∘ insert i) x ^ 2)
  · apply fair_flip i
    intro x
    rw [walshSeries_reflect hi,walshSeries_insert hi]
    cases h : x i <;> norm_num [spin] <;> ring
  simp only [av,mul_add,sum_add_distrib]

lemma walsh_fourth_step :
    av (iidDist fairSeed T) (fun x => walshSeries (insert i s) w x ^ 4) =
      av (iidDist fairSeed T) (fun x => walshSeries s w x ^ 4) +
      6 * av (iidDist fairSeed T) (fun x =>
        walshSeries s w x ^ 2 * walshSeries s (w ∘ insert i) x ^ 2) +
      av (iidDist fairSeed T) (fun x => walshSeries s (w ∘ insert i) x ^ 4) := by
  trans av (iidDist fairSeed T) (fun x => walshSeries s w x ^ 4 +
    6 * (walshSeries s w x ^ 2 * walshSeries s (w ∘ insert i) x ^ 2) +
    walshSeries s (w ∘ insert i) x ^ 4)
  · apply fair_flip i
    intro x
    rw [walshSeries_reflect hi,walshSeries_insert hi]
    cases h : x i <;> norm_num [spin] <;> ring
  simp only [av,mul_add,sum_add_distrib,mul_left_comm (6:ℝ),mul_sum]

end
run_cmd do
  for result in #[``walshSeries_insert, ``walshWeight_insert, ``walshSeries_flip,
      ``walshSeries_reflect, ``walsh_second_step, ``walsh_fourth_step] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
