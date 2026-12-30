import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Flips
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Walsh
open Real InfoTheory Quadratic
variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def zeroBias (ι : Type) : Bias ι := ⟨fun _ => 0, by simp⟩
abbrev Fn (ι : Type) := Outcome ι → ℝ
noncomputable def mean (f : Fn ι) := avg (zeroBias ι) f

variable (P : ProbDist (Outcome ι)) (ρ : ℝ)

noncomputable def base (g : Fn ι) := ∑ w, P.pmf w * g w
def tilted (g : Fn ι) (i : ι) : Fn ι := fun w => g w * sign (w i)
noncomputable def mix (S : Finset ι) (g : Fn ι) (y : Outcome ι) :=
  ∑ w, P.pmf w * g w * ∏ i ∈ S, (1 + ρ * sign (w i) * sign (y i))

noncomputable def centered (S : Finset ι) (g : Fn ι) (y : Outcome ι) :=
  mix P ρ S g y - base P g

theorem tilt_bound {g : Fn ι} (hg : ∀ w, |g w| ≤ 1) (i : ι) (w : Outcome ι) :
    |tilted g i w| ≤ 1 := by
  rw [tilted,abs_mul]
  cases h : w i <;> simpa [sign] using hg w

theorem base_bound {g : Fn ι} (hg : ∀ w, |g w| ≤ 1) : |base P g| ≤ 1 := by
  unfold base
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans _ P.sum_one.le
  apply Finset.sum_le_sum
  intro w _
  rw [abs_mul,abs_of_nonneg (P.nonneg _)]
  exact mul_le_of_le_one_right (P.nonneg _) (hg _)

variable {S : Finset ι} {i : ι}

theorem mix_insert (g : Fn ι) (hi : i ∉ S) (y : Outcome ι) :
    mix P ρ (insert i S) g y =
      mix P ρ S g y + ρ * sign (y i) * mix P ρ S (tilted g i) y := by
  simp only [mix,Finset.prod_insert hi,tilted,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun w _ => by ring

theorem mix_flip (g : Fn ι) (hi : i ∉ S) (y : Outcome ι) :
    mix P ρ S g (flip i y) = mix P ρ S g y := by
  apply Finset.sum_congr rfl
  intro w _
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  have h : j ≠ i := by rintro rfl; contradiction
  simp [Quadratic.flip,h]

theorem average_flip (f : Fn ι) (i : ι) :
    mean f = mean (fun y => (f y + f (flip i y))/2) := by
  have he : mean f = mean (fun y => f (flip i y)) := by
    unfold mean avg
    rw [← Equiv.sum_comp (flip i) (fun y => weight (zeroBias ι) y * f y)]
    simp [weight,zeroBias]
  have hh : (fun y => (f y + f (flip i y))/2) =
      (fun y => (1/2:ℝ) * (f y + f (flip i y))) := by funext y; ring
  rw [hh,mean,mean,avg_mul,avg_add]
  unfold mean at he
  linarith

theorem mix_mean (g : Fn ι) (S : Finset ι) : mean (mix P ρ S g) = base P g := by
  induction S using Finset.induction_on with
  | empty =>
    unfold mix
    simp only [mix,Finset.prod_empty,mul_one,mean,avg_const,base]
  | @insert i S hi ih =>
    rw [average_flip _ i,← ih]
    congr 1
    funext y
    simp only [mix_insert P ρ g hi,mix_flip P ρ _ hi]
    have he : sign (flip i y i) = -sign (y i) := by
      cases h : y i <;> simp [Quadratic.flip,sign,h]
    rw [he]
    ring

run_cmd do
  for result in #[``tilt_bound, ``base_bound, ``mix_insert, ``mix_flip, ``average_flip, ``mix_mean] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Walsh
