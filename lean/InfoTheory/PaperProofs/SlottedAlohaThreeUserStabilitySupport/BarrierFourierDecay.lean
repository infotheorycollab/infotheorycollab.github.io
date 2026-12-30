import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.Shift
import Lean.Util.CollectAxioms

/-! Twice differentiable periodic boundary data has an absolutely
convergent Fourier series. -/

open Complex MeasureTheory Set
open scoped Interval ContDiff

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem unit_fourier_lift (f : C(AddCircle (1 : ℝ), ℂ)) (n : ℤ) :
    fourierCoeffOn (zero_lt_one : (0 : ℝ) < 1)
      (fun x : ℝ => f (x : AddCircle (1 : ℝ))) n = fourierCoeff f n := by
  have he : AddCircle.liftIco (1 : ℝ) 0 (fun x : ℝ => f (x : AddCircle (1 : ℝ))) = f := by
    funext x
    simp [AddCircle.liftIco]
  simpa only [zero_add, he] using
    (fourierCoeff_liftIco_eq (T := (1 : ℝ)) (a := (0 : ℝ))
      (fun x : ℝ => f (x : AddCircle (1 : ℝ))) n).symm

private theorem unit_fourier_derivative (f g : C(AddCircle (1 : ℝ), ℂ))
    (hd : ∀ x : ℝ, HasDerivAt (fun t : ℝ => f (t : AddCircle (1 : ℝ)))
      (g (x : AddCircle (1 : ℝ))) x) {n : ℤ} (hn : n ≠ 0) :
    fourierCoeff f n = fourierCoeff g n / (2 * Real.pi * I * n) := by
  have h := fourierCoeffOn_of_hasDerivAt (zero_lt_one : (0 : ℝ) < 1) hn
    (fun x _ => hd x) ((g.continuous.comp (AddCircle.continuous_mk' 1)).intervalIntegrable 0 1)
  rw [unit_fourier_lift, unit_fourier_lift] at h
  rw [AddCircle.coe_period] at h
  simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h

private theorem unit_fourier_coeff_norm_le (f : C(AddCircle (1 : ℝ), ℂ)) (n : ℤ) :
    ‖fourierCoeff f n‖ ≤ ‖f‖ := by
  unfold fourierCoeff
  have hb : ∀ᵐ x ∂AddCircle.haarAddCircle, ‖fourier (-n) x • f x‖ ≤ ‖f‖ :=
    ae_of_all _ fun x => by
      rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul]
      exact f.norm_coe_le_norm x
  simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const hb

/-- The uniform norm of the second periodic derivative controls the
Fourier coefficients away from frequency zero. -/
theorem barrier_fourier_decay (f g h : C(AddCircle (1 : ℝ), ℂ))
    (hd₁ : ∀ x : ℝ, HasDerivAt (fun t : ℝ => f (t : AddCircle (1 : ℝ)))
      (g (x : AddCircle (1 : ℝ))) x)
    (hd₂ : ∀ x : ℝ, HasDerivAt (fun t : ℝ => g (t : AddCircle (1 : ℝ)))
      (h (x : AddCircle (1 : ℝ))) x) {n : ℤ} (hn : n ≠ 0) :
    ‖fourierCoeff f n‖ ≤ (‖h‖ / (2 * Real.pi)^2) * (|(n : ℝ)|^2)⁻¹ := by
  rw [unit_fourier_derivative f g hd₁ hn, unit_fourier_derivative g h hd₂ hn,
    norm_div, norm_div]
  have hnorm : ‖(2 * Real.pi * I * n : ℂ)‖ = 2 * Real.pi * |(n : ℝ)| := by
    simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_natCast,
      Complex.norm_real, Complex.norm_intCast, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    norm_num
  rw [hnorm, div_div]
  calc
    _ ≤ ‖h‖ / (2 * Real.pi * |(n : ℝ)| * (2 * Real.pi * |(n : ℝ)|)) :=
      div_le_div_of_nonneg_right (unit_fourier_coeff_norm_le h n) (by positivity)
    _ = _ := by ring

/-- A twice continuously differentiable periodic boundary curve has
absolutely summable Fourier coefficients and its Fourier series represents it. -/
theorem barrier_fourier_summable (f g h : C(AddCircle (1 : ℝ), ℂ))
    (hd₁ : ∀ x : ℝ, HasDerivAt (fun t : ℝ => f (t : AddCircle (1 : ℝ)))
      (g (x : AddCircle (1 : ℝ))) x)
    (hd₂ : ∀ x : ℝ, HasDerivAt (fun t : ℝ => g (t : AddCircle (1 : ℝ)))
      (h (x : AddCircle (1 : ℝ))) x) :
    Summable (fun n : ℤ => ‖fourierCoeff f n‖) := by
  let C := ‖h‖ / (2 * Real.pi)^2
  have hN : Summable (fun n : ℕ => C * ((n : ℝ)^2)⁻¹) :=
    (Real.summable_nat_pow_inv.mpr (by decide : 1 < (2 : ℕ))).mul_left C
  have hside (e : ℕ → ℤ) (he₀ : ∀ n : ℕ, e (n+1) ≠ 0)
      (he : ∀ n : ℕ, |((e n : ℤ) : ℝ)| = n) :
      Summable (fun n : ℕ => ‖fourierCoeff f (e n)‖) := by
    apply (summable_nat_add_iff 1).mp
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _
      ((summable_nat_add_iff 1).mpr hN)
    intro n
    simpa only [C, he] using barrier_fourier_decay f g h hd₁ hd₂ (he₀ n)
  apply summable_int_iff_summable_nat_and_neg.mpr
  exact ⟨hside (fun n => n) (fun n => by omega) (fun n => by simp),
    hside (fun n => -(n : ℤ)) (fun n => by omega) (fun n => by simp)⟩

private theorem periodic_iterated_deriv_one {F : ℝ → ℂ} (hp : Function.Periodic F 1) (k : ℕ) :
    Function.Periodic (iteratedDeriv k F) 1 := by
  induction k with
  | zero => simpa using hp
  | succ k ih =>
      rw [iteratedDeriv_succ]
      intro t
      rw [← deriv_comp_add_const]
      exact congrArg (fun q => deriv q t) (funext ih)

/-- Every polynomially weighted absolute Fourier series of a smooth
periodic function is summable. The weight uses the absolute frequency. -/
theorem barrier_fourier_rapid_summable (f : C(AddCircle (1 : ℝ), ℂ))
    (hf : ContDiff ℝ ∞ (fun t : ℝ => f (t : AddCircle (1 : ℝ)))) (k : ℕ) :
    Summable (fun n : ℤ => |(n : ℝ)|^k * ‖fourierCoeff f n‖) := by
  let F : ℝ → ℂ := fun t => f (t : AddCircle (1 : ℝ))
  have hF : Function.Periodic F 1 := by
    intro t
    simp only [F, AddCircle.coe_add_period]
  let g : ℕ → C(AddCircle (1 : ℝ), ℂ) := fun m =>
    ⟨(periodic_iterated_deriv_one hF m).lift,
      isQuotientMap_quotient_mk'.continuous_iff.mpr (hf.continuous_iteratedDeriv m (by simp))⟩
  have hg0 : g 0 = f := by
    ext x
    induction x using QuotientAddGroup.induction_on with
    | _ t => change iteratedDeriv 0 F t = F t; simp
  have hD (m : ℕ) (t : ℝ) : HasDerivAt (fun x : ℝ => g m (x : AddCircle (1 : ℝ)))
      (g (m+1) (t : AddCircle (1 : ℝ))) t := by
    change HasDerivAt (iteratedDeriv m F) (iteratedDeriv (m+1) F t) t
    rw [iteratedDeriv_succ]
    exact (hf.differentiable_iteratedDeriv m (ENat.natCast_lt_of_coe_top_le_withTop le_rfl m) t).hasDerivAt
  have hsum : Summable (fun n : ℤ => ‖fourierCoeff (g k) n‖) :=
    barrier_fourier_summable (g k) (g (k+1)) (g (k+1+1)) (hD k) (hD (k+1))
  let c : ℤ → ℂ := fun n => 2 * Real.pi * I * n
  have hnorm (n : ℤ) : ‖c n‖ = 2 * Real.pi * |(n : ℝ)| := by
    simp only [c, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Complex.norm_intCast, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    norm_num
  have hpow (n : ℤ) (hn : n ≠ 0) (m : ℕ) :
      fourierCoeff (g m) n = fourierCoeff f n * c n^m := by
    induction m with
    | zero => simp [hg0]
    | succ m ih =>
        have hcn : c n ≠ 0 := by
          apply norm_ne_zero_iff.mp
          rw [hnorm]
          exact mul_ne_zero (by positivity) (abs_ne_zero.mpr (by exact_mod_cast hn))
        have h := unit_fourier_derivative (g m) (g (m+1)) (hD m) hn
        change fourierCoeff (g m) n = fourierCoeff (g (m+1)) n / c n at h
        rw [← (eq_div_iff hcn).mp h, ih, pow_succ, mul_assoc]
  let C := ((2 * Real.pi)^k)⁻¹
  have he {n : ℤ} (hn : n ≠ 0) : |(n : ℝ)|^k * ‖fourierCoeff f n‖ =
      C * ‖fourierCoeff (g k) n‖ := by
    rw [hpow n hn k, norm_mul, norm_pow, hnorm, mul_pow]
    dsimp only [C]
    field_simp
  have hside (e : ℕ → ℤ) (hi : Function.Injective e) (he₀ : ∀ n : ℕ, e (n+1) ≠ 0) :
      Summable (fun n : ℕ => |(e n : ℝ)|^k * ‖fourierCoeff f (e n)‖) := by
    apply (summable_nat_add_iff 1).mp
    exact (((summable_nat_add_iff 1).mpr (hsum.comp_injective hi)).mul_left C).congr
      (fun n => (he (he₀ n)).symm)
  apply summable_int_iff_summable_nat_and_neg.mpr
  exact ⟨hside (fun n => n) Int.ofNat_injective (fun n => by omega),
    hside (fun n => -(n : ℤ)) (neg_injective.comp Int.ofNat_injective) (fun n => by omega)⟩

open Lean Elab Command in
run_cmd do
  for n in [``barrier_fourier_decay, ``barrier_fourier_summable, ``barrier_fourier_rapid_summable] do
    let axioms := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless axioms.isEmpty do
      throwError "{n} depends on disallowed axioms {axioms}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
