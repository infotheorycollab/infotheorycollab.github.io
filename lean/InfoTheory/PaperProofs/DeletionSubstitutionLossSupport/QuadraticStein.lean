import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.EnergyError
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Oscillator

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Quadratic
open Real InfoTheory
variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable (A : Form ι) (p : Bias ι)

noncomputable def Z (y : Outcome ι) := quad A (X p y)

theorem quadratic_stein {R ρ : ℝ} (hR0 : 0 ≤ R) (hR : ∀ i, ∑ j, |A.c i j| ≤ R)
    (hr0 : 0 ≤ ρ) (hr : ∀ i, |p.r i| ≤ ρ)
    (f g : Outcome ι → ℝ) (hg : ∀ y, |g y| ≤ 1)
    (hl : ∀ y i, |g y - g (flip i y)| ≤ 2*|S A p y i|)
    (hd : ∀ y i, |f (flip i y) - f y - 2*sign (y i)*S A p y i*g y| ≤ 4*S A p y i ^ 2) :
    |avg p (fun y => Z A p y * f y) + energy A/2 * avg p g| ≤
      3/2*(ρ+8*R)*energy A := by
  let H := fun y i => S A p y i * f y
  let D := fun y i => X p y i * (H y i - H (flip i y) i)/2
  have he (y : Outcome ι) : |(∑ i, D y i) + V A p y * g y| ≤
      (8*R+ρ)*V A p y := by
    unfold V
    rw [Finset.sum_mul, ← Finset.sum_add_distrib,Finset.mul_sum]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro i _
    have hS : S A p (flip i y) i = S A p y i := field_flip A p i y
    unfold D H
    rw [hS]
    exact phase_flip_bound (X_bound p y i) (X_sign p hr y i) (S_bound A p hR y i)
      (hg y) (hd y i)
  have hh : 2 * avg p (fun y => Z A p y * f y) = avg p (fun y => ∑ i, D y i) := by
    rw [← avg_mul]
    have ht := avg_dot p H
    have he' (y : Outcome ι) : dot (X p y) (H y) = 2 * (Z A p y * f y) := by
      unfold H Z quad dot S
      simp_rw [← mul_assoc, ← Finset.sum_mul]
      ring
    simp_rw [he'] at ht
    exact ht
  have hv : avg p (V A p) ≤ 2*energy A := field_energy A p
  have h1 := (avg_abs p _).trans (avg_mono p he)
  rw [avg_add,← hh,avg_mul] at h1
  have h2 := weighted_energy A p hR0 hR hr g hg hl
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 8*R+ρ)]

theorem quadratic_phase {R ρ : ℝ} (hR0 : 0 ≤ R) (hR : ∀ i, ∑ j, |A.c i j| ≤ R)
    (hr0 : 0 ≤ ρ) (hr : ∀ i, |p.r i| ≤ ρ)
    {C D : ℝ → ℝ} (hD : ∀ z, HasDerivAt D (-C z) z)
    (hL : ∀ x y, |C x-C y| ≤ |x-y|) (hB : ∀ x, |C x| ≤ 1) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    |avg p (fun y => Z A p y * D (t * Z A p y)) +
      energy A/2*t*avg p (fun y => C (t*Z A p y))| ≤ 3/2*(ρ+8*R)*energy A := by
  have ht' : |t| ≤ 1 := by rw [abs_of_nonneg ht.1]; exact ht.2
  let g := fun y => t * C (t * Z A p y)
  have hg (y : Outcome ι) : |g y| ≤ 1 := by
    unfold g; rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht').trans (hB _)
  have hl (y : Outcome ι) (i : ι) : |g y-g (flip i y)| ≤ 2*|S A p y i| := by
    unfold g
    rw [← mul_sub,abs_mul]
    apply (mul_le_of_le_one_left (abs_nonneg _) ht').trans
    apply (hL _ _).trans
    rw [← mul_sub,abs_mul]
    apply (mul_le_of_le_one_left (abs_nonneg _) ht').trans
    rw [show Z A p y-Z A p (flip i y) = 2 * sign (y i)*S A p y i from quad_flip A p i y]
    simp [abs_mul,sign_abs]
  have hd (y : Outcome ι) (i : ι) :
      |D (t * Z A p (flip i y)) - D (t * Z A p y) - 2*sign (y i)*S A p y i*g y| ≤
        4*S A p y i ^ 2 := by
    have he : Z A p y-Z A p (flip i y) = 2 * sign (y i)*S A p y i := quad_flip A p i y
    have h := Bridge.phase_taylor hD hL ht (Z A p y) (-(2*sign (y i)*S A p y i))
    rw [show Z A p y + -(2*sign (y i)*S A p y i) = Z A p (flip i y) by linarith,
      neg_sq,mul_pow,mul_pow,← sq_abs (sign (y i)),sign_abs] at h
    simpa [g,neg_mul,show (2:ℝ)^2=4 by norm_num] using h
  have h := quadratic_stein A p hR0 hR hr0 hr (fun y => D (t*Z A p y)) g hg hl hd
  unfold g at h
  rw [avg_mul p t,← mul_assoc] at h
  exact h

run_cmd do
  for result in #[``quadratic_stein, ``quadratic_phase] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Quadratic
