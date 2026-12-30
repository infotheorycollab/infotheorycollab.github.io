import InfoTheory.Core.Entropy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Quadratic
open Real InfoTheory
variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Outcome (ι : Type) := ι → Bool

def sign (b : Bool) : ℝ := if b then 1 else -1

structure Bias (ι : Type) where
  r : ι → ℝ
  bound : ∀ i, |r i| ≤ 1

variable (p : Bias ι)

noncomputable def weight (y : Outcome ι) :=
  ∏ i, (1 + p.r i * sign (y i))/2

theorem weight_nonneg (y : Outcome ι) : 0 ≤ weight p y := by
  apply Finset.prod_nonneg
  intro i _
  obtain ⟨h1,h2⟩ := abs_le.mp (p.bound i)
  unfold sign
  split <;> linarith

theorem weight_sum : ∑ y, weight p y = 1 := by
  unfold weight
  rw [← Fintype.prod_sum (fun i b => (1+p.r i*sign b)/2)]
  apply Finset.prod_eq_one
  intro i _
  simp [sign,Fintype.sum_bool]
  ring

noncomputable def avg (f : Outcome ι → ℝ) := ∑ y, weight p y * f y

theorem avg_const (a : ℝ) : avg p (fun _ => a) = a := by
  rw [avg,← Finset.sum_mul,weight_sum,one_mul]

theorem avg_add (f g : Outcome ι → ℝ) :
    avg p (fun y => f y+g y) = avg p f + avg p g := by
  simp only [avg,mul_add,Finset.sum_add_distrib]

theorem avg_sub (f g : Outcome ι → ℝ) :
    avg p (fun y => f y-g y) = avg p f - avg p g := by
  simp only [avg,mul_sub,Finset.sum_sub_distrib]

theorem avg_mul (a : ℝ) (f : Outcome ι → ℝ) :
    avg p (fun y => a*f y) = a*avg p f := by
  rw [avg,avg,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

theorem avg_sum {J : Type} [Fintype J] (f : J → Outcome ι → ℝ) :
    avg p (fun y => ∑ j, f j y) = ∑ j, avg p (f j) := by
  simp only [avg,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem avg_mono {f g : Outcome ι → ℝ} (h : ∀ y, f y ≤ g y) :
    avg p f ≤ avg p g :=
  Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h y) (weight_nonneg p y)

theorem avg_abs (f : Outcome ι → ℝ) : |avg p f| ≤ avg p (fun y => |f y|) := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simp only [avg,abs_mul,abs_of_nonneg (weight_nonneg _ _),le_refl]

noncomputable def X (y : Outcome ι) (i : ι) := sign (y i) - p.r i

theorem X_bound (y : Outcome ι) (i : ι) : |X p y i| ≤ 2 := by
  have h : |sign (y i)| = 1 := by cases y i <;> norm_num [sign]
  exact (abs_sub _ _).trans (by linarith [p.bound i])

def flip (i : ι) : Equiv.Perm (Outcome ι) where
  toFun y j := if j = i then !(y j) else y j
  invFun y j := if j = i then !(y j) else y j
  left_inv y := by ext j; by_cases h : j = i <;> simp [h]
  right_inv y := by ext j; by_cases h : j = i <;> simp [h]

theorem flip_weight (i : ι) (y : Outcome ι) :
    weight p (flip i y) * X p (flip i y) i = -(weight p y * X p y i) := by
  have he : (∏ j ∈ Finset.univ.erase i, (1 + p.r j * sign (flip i y j))/2) =
      ∏ j ∈ Finset.univ.erase i, (1 + p.r j * sign (y j))/2 := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [flip,(Finset.mem_erase.mp hj).1]
  unfold weight X
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),he,
    ← Finset.mul_prod_erase Finset.univ (fun j => (1+p.r j*sign (y j))/2) (Finset.mem_univ i)]
  simp only [flip,Equiv.coe_fn_mk,↓reduceIte]
  generalize (∏ j ∈ Finset.univ.erase i, (1 + p.r j * sign (y j))/2) = c
  cases y i <;> simp [sign] <;> ring

theorem flip_identity (i : ι) (f : Outcome ι → ℝ) :
    avg p (fun y => X p y i * f y) =
      avg p (fun y => X p y i * (f y - f (flip i y))/2) := by
  let g := fun y => weight p y * X p y i * f y
  have he := Equiv.sum_comp (flip i) g
  unfold g at he
  simp_rw [flip_weight] at he
  unfold avg
  calc
    _ = ((∑ y, weight p y * X p y i * f y) +
        ∑ y, -(weight p y * X p y i) * f (flip i y))/2 := by
      rw [he]
      simp_rw [← mul_assoc]
      ring
    _ = _ := by
      rw [← Finset.sum_add_distrib,Finset.sum_div]
      exact Finset.sum_congr rfl (fun _ _ => by ring)

run_cmd do
  for result in #[``weight_nonneg, ``weight_sum, ``avg_const, ``avg_add, ``avg_sub, ``avg_mul, ``avg_sum, ``avg_mono, ``avg_abs, ``X_bound, ``flip_weight, ``flip_identity] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Quadratic
