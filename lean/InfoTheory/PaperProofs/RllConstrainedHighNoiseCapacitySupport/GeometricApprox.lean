import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.SharpLag

/-! Uniform geometric-to-exponential comparison, valid even for zero rate. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Filter
open scoped Topology
noncomputable section

lemma exp_negative_step {q : ℝ} (hq : 0 ≤ q) :
    1-q ≤ Real.exp (-q) ∧ Real.exp (-q) ≤ 1-q+q^2 := by
  refine ⟨by linarith only [Real.add_one_le_exp (-q)],?_⟩
  rw [Real.exp_neg]
  have hl : 0 < q+1 := by positivity
  rw [← one_div]
  apply (one_div_le_one_div_of_le hl (Real.add_one_le_exp q)).trans
  exact (div_le_iff₀ hl).mpr (by linarith only [pow_nonneg hq 3])

lemma geometric_exp {q : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1) (k : ℕ) :
    |(1-q)^k-Real.exp (-(k:ℝ)*q)| ≤ k*q^2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hs : |1-q-Real.exp (-q)| ≤ q^2 := by
      obtain ⟨ha,hb⟩ := exp_negative_step hq
      rw [abs_le]
      constructor <;> linarith only [ha,hb,sq_nonneg q]
    have h1 : |((1-q)^k-Real.exp (-(k:ℝ)*q))*(1-q)| ≤ k*q^2 := by
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hu)]
      exact (mul_le_of_le_one_right (abs_nonneg _) (by linarith)).trans ih
    have h2 : |Real.exp (-(k:ℝ)*q)*(1-q-Real.exp (-q))| ≤ q^2 := by
      rw [abs_mul,abs_of_pos (Real.exp_pos _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (by simp) hq))).trans hs
    rw [Nat.cast_succ,show -((k:ℝ)+1)*q = -(k:ℝ)*q+(-q) by ring,Real.exp_add,pow_succ]
    have hh := abs_add_le _ _ |>.trans (add_le_add h1 h2)
    convert hh using 1 <;> ring_nf

lemma exp_negative_lipschitz {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a)-Real.exp (-b)| ≤ |a-b| := by
  have aux (x y : ℝ) (hx : 0 ≤ x) (h : x ≤ y) :
      Real.exp (-x)-Real.exp (-y) ≤ y-x := by
    have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x-y)) (Real.exp_pos (-x)).le
    rw [← Real.exp_add,show -x+(x-y) = -y by ring] at he
    linarith only [he,mul_le_of_le_one_left (sub_nonneg.mpr h)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx))]
  rcases le_total a b with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg h))),
      abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [aux _ _ ha h]
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr (neg_le_neg h))),
    abs_of_nonneg (sub_nonneg.mpr h)]
  linarith only [aux _ _ hb h]

end
run_cmd do
  for result in #[``exp_negative_step, ``geometric_exp, ``exp_negative_lipschitz] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
