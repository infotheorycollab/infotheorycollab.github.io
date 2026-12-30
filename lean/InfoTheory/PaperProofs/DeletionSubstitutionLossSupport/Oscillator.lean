import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.SteinEstimate
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
open Equiv Real Set
variable {n : ℕ}

theorem unit_mvt {f g : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (g t) t)
    {C : ℝ} (hC : ∀ t ∈ Icc (0:ℝ) 1, |g t| ≤ C) : |f 1-f 0| ≤ C := by
  have h := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := g) (C := C) (fun t _ => (hf t).hasDerivWithinAt)
    (fun t ht => by rw [norm_eq_abs]; exact hC t ht)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simpa [norm_eq_abs] using h

theorem phase_taylor {C D : ℝ → ℝ} (hD : ∀ z, HasDerivAt D (-C z) z)
    (hL : ∀ x y, |C x-C y| ≤ |x-y|) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (s z : ℝ) : |D (t*(s+z))-D (t*s) - z*(-t*C (t*s))| ≤ z^2 := by
  let f := fun u : ℝ => D (t*(s+u*z)) - u*(z*(-t*C (t*s)))
  let g := fun u : ℝ => t*z*(C (t*s)-C (t*(s+u*z)))
  have hf (u : ℝ) : HasDerivAt f (g u) u := by
    have h := (((hasDerivAt_id' u).mul_const z).const_add s).const_mul t
    unfold f g
    convert (HasDerivAt.comp u (hD _) h).sub
      ((hasDerivAt_id' u).mul_const (z*(-t*C (t*s)))) using 1
    · rfl
    · ring
  have hg (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : |g u| ≤ z^2 := by
    unfold g
    rw [abs_mul]
    apply le_trans (mul_le_mul_of_nonneg_left (hL _ _) (abs_nonneg _))
    rw [show t*s-t*(s+u*z) = -(t*z)*u by ring, abs_mul (-(t*z)), abs_neg, abs_of_nonneg hu.1]
    have hz : |t*z| ≤ |z| := by
      rw [abs_mul,abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (abs_nonneg z) ht.2
    rw [← sq_abs z, sq]
    exact mul_le_mul hz ((mul_le_of_le_one_right (abs_nonneg _) hu.2).trans hz)
      (by have := hu.1; positivity) (abs_nonneg _)
  have h := unit_mvt hf hg
  simp only [f,one_mul,zero_mul,add_zero, sub_zero] at h
  rwa [sub_right_comm] at h

theorem mean_deriv (f g : Shuffle n → ℝ → ℝ) (t : ℝ)
    (h : ∀ σ, HasDerivAt (f σ) (g σ t) t) :
    HasDerivAt (fun u => mean (fun σ => f σ u)) (mean (fun σ => g σ t)) t := by
  unfold mean
  exact (HasDerivAt.fun_sum (A := f) (A' := fun σ => g σ t)
    (u := Finset.univ) (fun σ _ => h σ)).div_const _

theorem interp_deriv (C D : ℝ → ℝ) (hC : ∀ z, HasDerivAt C (D z) z)
    (S : Shuffle n → ℝ) (v t : ℝ) :
    HasDerivAt (fun u => exp (v*(u^2-1)/2)*mean (fun σ => C (u*S σ)))
      (exp (v*(t^2-1)/2)*(mean (fun σ => S σ * D (t*S σ)) +
        v*t*mean (fun σ => C (t*S σ)))) t := by
  have h := (((((hasDerivAt_id' t).pow 2).sub_const 1).const_mul v).div_const 2).exp
  have hm := mean_deriv (fun σ u => C (u*S σ)) (fun σ u => S σ*D (u*S σ)) t
    (fun σ => by
      convert (hC (t*S σ)).comp t ((hasDerivAt_id' t).mul_const (S σ)) using 1
      · rfl
      · ring)
  convert h.mul hm using 1
  simp only [Pi.pow_apply]
  ring

run_cmd do
  for result in #[``unit_mvt, ``phase_taylor, ``mean_deriv, ``interp_deriv] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
