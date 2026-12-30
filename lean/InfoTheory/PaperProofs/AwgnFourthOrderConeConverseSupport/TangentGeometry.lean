import InfoTheory.PaperProofs.AwgnFourthOrderConeConverseSupport.CitedInputs

/-! Deterministic geometry of the normalized tangent perturbation. -/

noncomputable section

namespace InfoTheory.PaperProofs.AwgnFourthOrderConeConverse

open MeasureTheory

/-- Add a tangent vector, then normalize back onto the sphere. -/
def tangentStep {n : ℕ} (k : ℝ) (u g : Fin n → ℝ) : Fin n → ℝ :=
  normalizeVec (fun i => u i + k * projPerp u g i)

lemma measurable_tangentStep {n : ℕ} (k : ℝ) :
    Measurable (fun z : (Fin n → ℝ) × (Fin n → ℝ) => tangentStep k z.1 z.2) := by
  unfold tangentStep normalizeVec projPerp innerProd sqNorm
  fun_prop

lemma innerProd_projPerp_swap {n : ℕ} (x u g : Fin n → ℝ) :
    innerProd x (projPerp u g) = innerProd (projPerp u x) g := by
  unfold innerProd projPerp
  simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib]
  congr 1
  calc
    (∑ i, x i * ((∑ j, g j * u j) * u i))
        = (∑ j, g j * u j) * ∑ i, x i * u i := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ i, (∑ j, x j * u j) * u i * g i := by
      simp_rw [mul_assoc, ← Finset.mul_sum]
      rw [mul_comm (∑ j, g j * u j)]
      congr 1
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _

lemma sqNorm_tangent_unscaled {n : ℕ} {u : Fin n → ℝ} (hu : OnUnitSphere u)
    (k : ℝ) (g : Fin n → ℝ) :
    sqNorm (fun i => u i + k * projPerp u g i) = 1 + k ^ 2 * sqNorm (projPerp u g) := by
  let w := projPerp u g
  have horth := innerProd_projPerp_self (x := g) hu
  change (∑ i, w i * u i) = 0 at horth
  change (∑ i, (u i + k * w i) ^ 2) = 1 + k ^ 2 * ∑ i, w i ^ 2
  calc
    _ = ∑ i, (u i ^ 2 + (2 * k) * (w i * u i) + k ^ 2 * w i ^ 2) :=
      Finset.sum_congr rfl fun i _ => by ring
    _ = sqNorm u + (2 * k) * (∑ i, w i * u i) + k ^ 2 * (∑ i, w i ^ 2) := by
      simp only [sqNorm, Finset.sum_add_distrib, Finset.mul_sum]
    _ = _ := by rw [show sqNorm u = 1 from hu, horth, mul_zero, add_zero]

lemma sqNorm_nonneg_finite {n : ℕ} (x : Fin n → ℝ) : 0 ≤ sqNorm x :=
  Finset.sum_nonneg fun i _ => sq_nonneg (x i)

lemma tangentStep_unit {n : ℕ} {u : Fin n → ℝ} (hu : OnUnitSphere u)
    (k : ℝ) (g : Fin n → ℝ) : OnUnitSphere (tangentStep k u g) := by
  let v : Fin n → ℝ := fun i => u i + k * projPerp u g i
  have hv : 0 < sqNorm v := by
    rw [show sqNorm v = 1 + k ^ 2 * sqNorm (projPerp u g) from sqNorm_tangent_unscaled hu k g]
    have := sqNorm_nonneg_finite (projPerp u g)
    positivity
  change (∑ i, (v i / Real.sqrt (sqNorm v)) ^ 2) = 1
  simp_rw [div_pow, ← Finset.sum_div]
  exact (div_eq_one_iff_eq (pow_ne_zero _ (Real.sqrt_pos.mpr hv).ne')).mpr
    (Real.sq_sqrt hv.le).symm

/-- A good tangent norm and a slab bound keep the perturbed correlation at most the
original cap threshold. Strictness can be recovered from the spherical boundary null set. -/
theorem innerProd_tangentStep_le {n : ℕ} {u x g : Fin n → ℝ} {k c t : ℝ}
    (hu : OnUnitSphere u) (hk : 0 < k) (hc : 0 ≤ c) (ht : 0 ≤ t)
    (hg : t ≤ sqNorm (projPerp u g))
    (hslab : |innerProd (projPerp u x) g| ≤
      (c * Real.sqrt (1 + k ^ 2 * t) - innerProd x u) / k) :
    innerProd x (tangentStep k u g) ≤ c := by
  let v : Fin n → ℝ := fun i => u i + k * projPerp u g i
  have hsq : sqNorm v = 1 + k ^ 2 * sqNorm (projPerp u g) := sqNorm_tangent_unscaled hu k g
  have hv : 0 < sqNorm v := by
    rw [hsq]
    have := sqNorm_nonneg_finite (projPerp u g)
    positivity
  have hnum : innerProd x v = innerProd x u + k * innerProd (projPerp u x) g := by
    have hadd : innerProd x v = innerProd x u + k * innerProd x (projPerp u g) := by
      unfold innerProd v
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hadd, innerProd_projPerp_swap]
  have hfrac : innerProd x (tangentStep k u g) = innerProd x v / Real.sqrt (sqNorm v) := by
    change (∑ i, x i * (v i / Real.sqrt (sqNorm v))) = _
    simp only [mul_div_assoc, Finset.sum_div, innerProd]
  have hupper := (le_div_iff₀ hk).mp ((le_abs_self _).trans hslab)
  have hroot : Real.sqrt (1 + k ^ 2 * t) ≤ Real.sqrt (sqNorm v) := by
    rw [hsq]
    exact Real.sqrt_le_sqrt (by gcongr)
  rw [hfrac, div_le_iff₀ (Real.sqrt_pos.mpr hv), hnum]
  calc
    _ ≤ c * Real.sqrt (1 + k ^ 2 * t) := by linarith [hupper]
    _ ≤ _ := mul_le_mul_of_nonneg_left hroot hc

run_cmd do
  for result in #[``measurable_tangentStep, ``tangentStep_unit, ``innerProd_tangentStep_le] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.AwgnFourthOrderConeConverse
