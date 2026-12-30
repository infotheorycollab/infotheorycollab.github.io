import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.FrameLoss
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.MaskInformation
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open InfoTheory Real
noncomputable section

variable {α : Type} [Fintype α]

def fiberMass (P : ProbDist α) (g : α → ℕ) (k : ℕ) :=
  ∑ x, if g x = k then P.pmf x else 0

theorem fiber_nonneg (P : ProbDist α) (g : α → ℕ) (k : ℕ) : 0 ≤ fiberMass P g k := by
  exact Finset.sum_nonneg fun x _ => by split <;> first | exact P.nonneg x | rfl

theorem mass_ge (P : ProbDist α) (g : α → ℕ) (x : α) : P.pmf x ≤ fiberMass P g (g x) := by
  classical
  simpa [fiberMass] using Finset.single_le_sum (s := Finset.univ) (f := fun y =>
    if g y = g x then P.pmf y else 0)
    (fun y _ => by split <;> first | exact P.nonneg y | rfl) (Finset.mem_univ x)

def fiberLaw (P : ProbDist α) (g : α → ℕ) (k : ℕ) : ProbDist α :=
  if hk : 0 < fiberMass P g k then
    { pmf x := (if g x = k then P.pmf x else 0) / fiberMass P g k
      nonneg x := div_nonneg (by split <;> first | exact P.nonneg x | rfl) hk.le
      sum_one := by rw [← Finset.sum_div]; exact div_self hk.ne' }
  else P

theorem fiber_weight (P : ProbDist α) (g : α → ℕ) (k : ℕ) (x : α) :
    fiberMass P g k * (fiberLaw P g k).pmf x = if g x = k then P.pmf x else 0 := by
  unfold fiberLaw
  split
  · rename_i hk
    rw [mul_div_cancel₀ _ hk.ne']
  · rename_i hk
    have hz := (not_lt.mp hk).antisymm (fiber_nonneg P g k)
    rw [hz,zero_mul]
    split
    · rename_i h
      rw [← h] at hz
      exact ((mass_ge P g x).trans_eq hz).antisymm (P.nonneg x) |>.symm
    · rfl

theorem fiber_average (P : ProbDist α) (g : α → ℕ) (f : ℕ → α → ℝ) :
    (∑ x, P.pmf x * ∑ y, (fiberLaw P g (g x)).pmf y * f (g x) y) =
      ∑ y, P.pmf y * f (g y) y := by
  classical
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  have he (x : α) :
      P.pmf x * ((fiberLaw P g (g x)).pmf y * f (g x) y) =
      (if g x = g y then P.pmf x else 0) * ((fiberLaw P g (g y)).pmf y * f (g y) y) := by
    by_cases h : g x = g y
    · simp [h]
    by_cases hx : 0 < fiberMass P g (g x)
    · have hw := fiber_weight P g (g x) y
      rw [if_neg (Ne.symm h)] at hw
      have hy := (mul_eq_zero.mp hw).resolve_left hx.ne'
      simp [h,hy]
    · have hz := (not_lt.mp hx).antisymm (fiber_nonneg P g (g x))
      have hp := ((mass_ge P g x).trans_eq hz).antisymm (P.nonneg x)
      simp [hp, h]
  simp_rw [he, ← Finset.sum_mul]
  rw [← mul_assoc,show (∑ x, if g x = g y then P.pmf x else 0) = fiberMass P g (g y) from rfl,
    fiber_weight,if_pos rfl]

end

run_cmd do
  for result in #[``fiber_nonneg, ``mass_ge, ``fiber_weight, ``fiber_average] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
