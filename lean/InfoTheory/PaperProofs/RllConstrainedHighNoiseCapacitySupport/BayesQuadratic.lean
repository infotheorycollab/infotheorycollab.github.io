import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.FirstOrderMoments

/-! Exact innovation identity and the conditional variance bound,
with the two outcomes represented by nonnegative masses. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
noncomputable section

lemma bayes_weighted {p m u v : ℝ} (h : p*m = p*u + v) (hp : p ≠ 0) :
    p*m^2 = p*u^2+2*u*v+v^2/p := by
  rw [show v = p*m - p*u by linarith only [h]]
  field_simp
  ring

lemma bayes_variance {r m : ℝ} (hr : r^2 < 1) (hm : |m| ≤ 1) :
    r^2*(1-m^2)^2/(1-r^2*m^2) ≤ r^2/(1-r^2) := by
  have hm' : m^2 ≤ 1 := by nlinarith [sq_abs m, abs_nonneg m]
  have h1 : 1-r^2 ≤ 1-r^2*m^2 := by nlinarith [sq_nonneg r]
  have hd := sub_pos.mpr hr
  refine div_le_div₀ (sq_nonneg _) ?_ hd h1
  exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith [sq_nonneg m])

lemma bayes_identity {r m a u A p z M N : ℝ} (hr : r^2 < 1) (hm : |m| ≤ 1)
    (hp : p = A*((1+r*m)/2)) (hz : z = A*((1-r*m)/2))
    (hM : p*M = p*u + A*(a*r*(1-m^2)/2))
    (hN : z*N = z*u - A*(a*r*(1-m^2)/2)) :
    p*M^2 + z*N^2 = A*(u^2+a^2*(r^2*(1-m^2)^2/(1-r^2*m^2))) := by
  subst p z
  by_cases ha : A = 0
  · simp [ha]
  have hm' : m^2 ≤ 1 := by nlinarith [sq_abs m, abs_nonneg m]
  have h : (r*m)^2 < 1 := by rw [mul_pow]; nlinarith [sq_nonneg r]
  have h1 : 0 < 1+r*m := by nlinarith [sq_nonneg (1+r*m)]
  have h2 : 0 < 1-r*m := by nlinarith [sq_nonneg (1-r*m)]
  rw [sub_eq_add_neg (A*((1-r*m)/2)*u)] at hN
  rw [bayes_weighted hM (mul_ne_zero ha (by positivity)),
    bayes_weighted hN (mul_ne_zero ha (by positivity)),
    show 1-r^2*m^2 = (1+r*m)*(1-r*m) by ring]
  field_simp
  ring

end
run_cmd do
  for result in #[``bayes_weighted, ``bayes_variance, ``bayes_identity] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
