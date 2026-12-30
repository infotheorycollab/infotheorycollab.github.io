import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.WalshBound

/-! Densities of arbitrary coordinate projections on the original
cube. For a retained mask, no relabelling of the output is needed. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset InfoTheory.Bridge InfoTheory.Known.Operational
noncomputable section
variable {T : ℕ}

def walshCoef (P : ProbDist (Words T)) (s : Finset (Fin T)) :=
  av P (cellCharacter s)

def centeredCoef (P : ProbDist (Words T)) (s : Finset (Fin T)) :=
  if s = ∅ then 0 else walshCoef P s

lemma walsh_kernel (s : Finset (Fin T)) (x y : Words T) :
    ∑ r ∈ s.powerset, cellCharacter r x * cellCharacter r y =
      if ∀ i ∈ s, x i = y i then (2:ℝ)^s.card else 0 := by
  unfold cellCharacter
  simp only [← prod_mul_distrib]
  rw [← prod_one_add (f := fun i => spin (x i) * spin (y i))]
  by_cases h : ∀ i ∈ s, x i = y i
  · rw [ite_eq_left h, ← prod_const]
    refine prod_congr rfl fun i hi => ?_
    rw [h i hi]
    cases y i <;> norm_num [spin]
  rw [ite_eq_right h]
  push Not at h
  obtain ⟨i,hi,hne⟩ := h
  apply prod_eq_zero hi
  cases hx : x i <;> cases hy : y i <;> simp [hx,hy,spin] at hne ⊢

lemma walsh_center (P : ProbDist (Words T)) (s : Finset (Fin T)) (y : Words T) :
    1 + walshSeries s (centeredCoef P) y = walshSeries s (walshCoef P) y := by
  unfold walshSeries
  have hz : (∅ : Finset (Fin T)) ∈ s.powerset := mem_powerset.mpr (empty_subset _)
  rw [← add_sum_erase _ _ hz, ← add_sum_erase s.powerset
    (fun r => walshCoef P r * cellCharacter r y) hz]
  have he : walshCoef P ∅ = 1 := by
    unfold walshCoef cellCharacter
    simp [av_const]
  simp only [centeredCoef,ite_true,zero_add,he,cellCharacter,prod_empty,mul_one]
  congr 1
  refine sum_congr rfl fun r hr => ?_
  rw [ite_eq_right (mem_erase.mp hr).1]

variable {B : Type} [Fintype B] [DecidableEq B]
lemma walsh_density (P : ProbDist (Words T)) (s : Finset (Fin T)) (read : Words T → B)
    (hs : ∀ x y, read x = read y ↔ ∀ i ∈ s, x i = y i) (y : Words T) :
    1 + walshSeries s (centeredCoef P) y = (2:ℝ)^s.card * (P.map read).pmf (read y) := by
  rw [walsh_center]
  unfold walshSeries walshCoef av ProbDist.map
  dsimp only
  simp only [sum_mul,mul_assoc]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_sum,walsh_kernel]
  by_cases h : read x = read y
  · rw [ite_eq_left ((hs x y).mp h),ite_eq_left h,mul_comm]
  rw [ite_eq_right (mt (hs x y).mpr h),ite_eq_right h,mul_zero,mul_zero]

end
run_cmd do
  for result in #[``walsh_kernel, ``walsh_center, ``walsh_density] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
