import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.FlipBounds

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Quadratic
open Real InfoTheory
variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable (A : Form ι) (p : Bias ι)

noncomputable def S (y : Outcome ι) := field A (X p y)
noncomputable def V (y : Outcome ι) := ∑ i, S A p y i ^ 2

theorem X_sign {ρ : ℝ} (hr : ∀ i, |p.r i| ≤ ρ) (y : Outcome ι) (i : ι) :
    |X p y i*sign (y i) - 1| ≤ ρ := by
  rw [sign_diff,abs_mul,abs_neg,sign_abs,mul_one]
  exact hr _

theorem S_bound {R : ℝ} (hR : ∀ i, ∑ j, |A.c i j| ≤ R)
    (y : Outcome ι) (i : ι) : |S A p y i| ≤ 2*R := by
  rw [mul_comm]
  exact field_bound A hR (by norm_num) _ (X_bound p y) i

theorem weighted_energy {R ρ : ℝ} (hR0 : 0 ≤ R) (hR : ∀ i, ∑ j, |A.c i j| ≤ R)
    (hr : ∀ i, |p.r i| ≤ ρ) (f : Outcome ι → ℝ) (hf : ∀ y, |f y| ≤ 1)
    (hd : ∀ y i, |f y - f (flip i y)| ≤ 2*|S A p y i|) :
    |avg p (fun y => V A p y * f y) - energy A * avg p f| ≤ (ρ+8*R) * energy A := by
  let W := fun y => field A (S A p y)
  let g := fun y i => W y i * f y
  let D := fun y i => X p y i * (g y i - g (flip i y) i)/2
  have he (y : Outcome ι) : |(∑ i, D y i) - energy A * f y| ≤
      2*(R * V A p y) + (ρ+4*R)*energy A := by
    change |(∑ i, D y i) - (∑ i, row A i) * f y| ≤ _
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ i, (2*(|W y i| * |S A p y i|) + (ρ+4*R)*row A i) := by
        apply Finset.sum_le_sum
        intro i _
        exact twice_bound (X_bound p y i) (X_sign p hr y i)
          (Finset.sum_nonneg fun j _ => sq_nonneg (A.c i j))
          (hf _) (S_bound A p hR y i) (hd y i) (field_twice_flip A p i y)
      _ ≤ _ := by
        rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
        exact add_le_add (mul_le_mul_of_nonneg_left
          (field_product_bound A hR (S A p y)) (by norm_num)) le_rfl
  have hh : avg p (fun y => V A p y * f y) = avg p (fun y => ∑ i, D y i) := by
    have h := avg_dot p g
    have he' (y : Outcome ι) : dot (X p y) (g y) = V A p y * f y :=
      field_twice_dot A (X p y) (f y)
    simp_rw [he'] at h
    exact h
  rw [hh,← avg_mul,← avg_sub]
  apply (avg_abs p _).trans
  apply (avg_mono p he).trans
  rw [avg_add,avg_mul,avg_mul,avg_const]
  have hv : avg p (V A p) ≤ 2*energy A := field_energy A p
  linarith [mul_le_mul_of_nonneg_left hv hR0]

run_cmd do
  for result in #[``X_sign, ``S_bound, ``weighted_energy] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Quadratic
