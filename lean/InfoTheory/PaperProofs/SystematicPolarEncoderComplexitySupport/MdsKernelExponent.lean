import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.KernelWordAverages
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.MdsKernelPathPowers
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.UniformWordDeviation
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Fin.Rev

/-! The exact kernel exponent and finite dispersion of its branch log products. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- The MDS polarization exponent appearing in the manuscript. -/
noncomputable def mdsKernelExponent (l : ℕ) : ℝ := Real.logb (l : ℝ) (l.factorial : ℝ) / l

theorem mdsKernelExponent_eq_digit_mean (l : ℕ) :
    mdsKernelExponent l = (∑ i : Fin l, Real.logb (l : ℝ) ((i.val : ℝ) + 1)) / l := by
  unfold mdsKernelExponent
  rw [Nat.factorial_eq_prod_range_add_one, Nat.cast_prod,
    ← Fin.prod_univ_eq_prod_range (fun i : ℕ => ((i + 1 : ℕ) : ℝ)) l]
  push_cast
  rw [Real.logb_prod]
  intro i _
  positivity

theorem mdsKernelExponent_eq_reflected_mean (l : ℕ) :
    mdsKernelExponent l = (∑ i : Fin l, Real.logb (l : ℝ) ((l - i.val : ℕ) : ℝ)) / l := by
  rw [mdsKernelExponent_eq_digit_mean, ← Equiv.sum_comp (Fin.revPerm (n := l))
    (fun i : Fin l => Real.logb (l : ℝ) ((i.val : ℝ) + 1))]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have he : (Fin.revPerm (n := l) i).val + 1 = l - i.val := by
    change i.rev.val + 1 = l - i.val
    simp only [Fin.val_rev]
    have := i.isLt
    omega
  rw [← he, Nat.cast_add, Nat.cast_one]

theorem mdsKernelExponent_pos {l : ℕ} (hl : 2 ≤ l) : 0 < mdsKernelExponent l := by
  have hl' : (1 : ℝ) < l := by exact_mod_cast (show 1 < l by omega)
  let j : Fin l := ⟨1, hl⟩
  rw [mdsKernelExponent_eq_digit_mean]
  apply div_pos _ (zero_lt_one.trans hl')
  have h := Finset.single_le_sum (fun (i : Fin l) _ =>
    Real.logb_nonneg hl' (by linarith only [Nat.cast_nonneg (α := ℝ) i.val] : 1 ≤ (i.val : ℝ) + 1))
    (Finset.mem_univ j)
  have h₀ : 0 < Real.logb (l : ℝ) ((j.val : ℝ) + 1) := Real.logb_pos hl' (by norm_num [j])
  exact h₀.trans_le h

theorem mdsKernelExponent_le_one {l : ℕ} (hl : 2 ≤ l) : mdsKernelExponent l ≤ 1 := by
  have hL₁ : (1 : ℝ) < l := by exact_mod_cast (show 1 < l by omega)
  have hL₀ := zero_lt_one.trans hL₁
  have hFact : (l.factorial : ℝ) ≤ (l : ℝ) ^ l := by exact_mod_cast Nat.factorial_le_pow l
  have h := Real.logb_le_logb_of_le hL₁ (Nat.cast_pos.mpr (Nat.factorial_pos l)) hFact
  rw [Real.logb_pow, Real.logb_self_eq_one hL₁, mul_one] at h
  exact (div_le_iff₀ hL₀).mpr (by rwa [one_mul])

private theorem kernelLogProduct_deviation {l n : ℕ} (hl : 0 < l) (a : Fin l → ℕ)
    (ha : ∀ i, 1 ≤ a i) (E : ℝ)
    (hE : E = (∑ i, Real.logb (l : ℝ) (a i : ℝ)) / l) {d : ℝ} (hd : 0 < d) :
    kernelWordFraction (fun w : Fin n → Fin l =>
      d ≤ |Real.logb (l : ℝ) ((∏ j, a (w j) : ℕ) : ℝ) - (n : ℝ) * E|) ≤
      (n : ℝ) * ((∑ i, (Real.logb (l : ℝ) (a i : ℝ) - E) ^ 2) / l) / d ^ 2 := by
  classical
  let f (i : Fin l) := Real.logb (l : ℝ) (a i : ℝ) - E
  letI : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
  have hl₀ : (l : ℝ) ≠ 0 := by exact_mod_cast hl.ne'
  have hMean : ∑ i, f i = 0 := by
    rw [show (∑ i, f i) = (∑ i, Real.logb (l : ℝ) (a i : ℝ)) - (l : ℝ) * E by
      simp [f, Finset.sum_sub_distrib, nsmul_eq_mul], hE]
    field_simp [hl₀] <;> ring
  have hSum (w : Fin n → Fin l) : (∑ j, f (w j)) =
      Real.logb (l : ℝ) ((∏ j, a (w j) : ℕ) : ℝ) - (n : ℝ) * E := by
    rw [Nat.cast_prod, Real.logb_prod]
    · simp [f, Finset.sum_sub_distrib, nsmul_eq_mul]
    · intro j _
      exact_mod_cast (Nat.one_le_iff_ne_zero.mp (ha (w j)))
  have h := uniformWord_deviation_bound f hMean n d hd
  simp_rw [hSum, Fintype.card_fin] at h
  exact h

/-- A uniform prefix's good product has mean log increment E, with an exact
    finite Chebyshev estimate at every positive margin. -/
theorem mdsGoodProduct_log_deviation {l n : ℕ} (hl : 2 ≤ l) {d : ℝ} (hd : 0 < d) :
    kernelWordFraction (fun w : Fin n → Fin l =>
      d ≤ |Real.logb (l : ℝ) (mdsGoodProduct w : ℝ) - (n : ℝ) * mdsKernelExponent l|) ≤
      (n : ℝ) * ((∑ i : Fin l, (Real.logb (l : ℝ) ((i.val : ℝ) + 1) - mdsKernelExponent l) ^ 2) / l) / d ^ 2 := by
  simpa only [mdsGoodProduct, List.map_ofFn, List.prod_ofFn, Function.comp_apply, Nat.cast_add, Nat.cast_one] using
    kernelLogProduct_deviation (n := n) (show 0 < l by omega) (fun i => i.val + 1)
      (fun _ => Nat.succ_pos _) (mdsKernelExponent l) (by
        simpa only [Nat.cast_add, Nat.cast_one] using mdsKernelExponent_eq_digit_mean l) hd

/-- The reflected product has the same exponent and its finite variance estimate. -/
theorem mdsBadProduct_log_deviation {l n : ℕ} (hl : 2 ≤ l) {d : ℝ} (hd : 0 < d) :
    kernelWordFraction (fun w : Fin n → Fin l =>
      d ≤ |Real.logb (l : ℝ) (mdsBadProduct w : ℝ) - (n : ℝ) * mdsKernelExponent l|) ≤
      (n : ℝ) * ((∑ i : Fin l, (Real.logb (l : ℝ) ((l - i.val : ℕ) : ℝ) - mdsKernelExponent l) ^ 2) / l) / d ^ 2 := by
  simpa only [mdsBadProduct, List.map_ofFn, List.prod_ofFn, Function.comp_apply] using
    kernelLogProduct_deviation (n := n) (show 0 < l by omega) (fun i => l - i.val)
      (fun i => by have := i.isLt; omega) (mdsKernelExponent l) (mdsKernelExponent_eq_reflected_mean l) hd

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
