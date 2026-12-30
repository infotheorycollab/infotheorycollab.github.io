import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.CellBias

/-! Integrating out individual fair cell seeds. Averaging over one
coordinate is exact by invariance of the fair product law under a flip. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset InfoTheory.Bridge InfoTheory.Known.Operational
noncomputable section
variable {T : ℕ}

def flipSeed (j : Fin T) (x : Words T) : Words T :=
  fun i => if i = j then !x i else x i

lemma fair_flip (j : Fin T) (f g : Words T → ℝ)
    (he : ∀ x, f x + f (flipSeed j x) = 2*g x) :
    av (iidDist fairSeed T) f = av (iidDist fairSeed T) g := by
  have hi : Function.Involutive (flipSeed j) := by
    intro x
    funext i
    by_cases h : i = j <;> simp [flipSeed,h]
  have hf : av (iidDist fairSeed T) (f ∘ flipSeed j) = av (iidDist fairSeed T) f := by
    unfold av
    conv => rhs; rw [← Equiv.sum_comp hi.toPerm]
    refine sum_congr rfl fun x _ => ?_
    rfl
  have e : av (iidDist fairSeed T) f + av (iidDist fairSeed T) (f ∘ flipSeed j) =
      2 * av (iidDist fairSeed T) g := by
    unfold av
    rw [← sum_add_distrib,mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [Function.comp_apply, ← mul_add, he, mul_left_comm]
  rw [hf] at e
  linarith

lemma fair_two (i j : Fin T) (hij : i ≠ j) (f : Bool → Bool → ℝ) :
    av (iidDist fairSeed T) (fun x => f (x i) (x j)) =
      (f true true + f true false + f false true + f false false) / 4 := by
  let g := fun x : Words T => (f (x i) true + f (x i) false) / 2
  trans av (iidDist fairSeed T) g
  · apply fair_flip j
    intro x
    cases h : x j <;> simp [g,flipSeed,hij,h] <;> ring
  rw [← av_const (iidDist fairSeed T)
    ((f true true + f true false + f false true + f false false) / 4)]
  apply fair_flip i
  intro x
  cases h : x i <;> simp [g,flipSeed,h] <;> ring

def cellZ (n o : ℕ) (u v : Bool) := spin (cellBit n o u v)

lemma cellZ_mean (n o : ℕ) (i j : Fin T) (hij : i ≠ j) :
    av (iidDist fairSeed T) (fun x => cellZ n o (x i) (x j)) =
      if o = 0 then 1/2 else 0 := by
  rw [fair_two i j hij (cellZ n o)]
  by_cases h : o = 0
  · subst o
    simp only [cellZ,cell_start_sign]
    norm_num [spin]
  simp only [cellZ,cell_inside_sign n _ h,ite_eq_right h]
  norm_num [spin]

lemma cellZ_right (n o : ℕ) (u v : Bool) :
    cellZ n o u v + cellZ n o u (!v) =
      if o = 0 then 1 - (-1:ℝ)^n * spin u else 0 := by
  by_cases h : o = 0
  · subst o
    simp only [cellZ,cell_start_sign]
    cases v <;> norm_num [spin] <;> ring
  simp only [cellZ,cell_inside_sign n o h,ite_eq_right h]
  cases v <;> norm_num [spin]

lemma cellZ_disjoint (n o : ℕ) (i j : Fin T) (hij : i ≠ j) (f : Words T → ℝ)
    (hi : ∀ x, f (flipSeed i x) = f x) (hj : ∀ x, f (flipSeed j x) = f x) :
    av (iidDist fairSeed T) (fun x => f x * cellZ n o (x i) (x j)) =
      (if o = 0 then 1/2 else 0) * av (iidDist fairSeed T) f := by
  trans av (iidDist fairSeed T)
    (fun x => f x * (if o = 0 then 1 - (-1:ℝ)^n * spin (x i) else 0) / 2)
  · apply fair_flip j
    intro x
    rw [hj, ← mul_add]
    simp only [flipSeed, ite_eq_right hij,ite_true]
    rw [cellZ_right]
    ring
  rw [← av_scale]
  apply fair_flip i
  intro x
  rw [hi]
  by_cases h : o = 0 <;> cases b : x i <;> simp [flipSeed,h,b,spin] <;> ring

end
run_cmd do
  for result in #[``fair_flip, ``fair_two, ``cellZ_mean, ``cellZ_right, ``cellZ_disjoint] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
