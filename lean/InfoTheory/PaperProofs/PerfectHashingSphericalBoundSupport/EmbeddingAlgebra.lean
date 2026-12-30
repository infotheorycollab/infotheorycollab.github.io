import InfoTheory.PaperProofs.PerfectHashingSphericalBoundSupport.HessianCurvature
import InfoTheory.PaperProofs.PerfectHashingSphericalBoundSupport.DistanceMatrix
import Lean.Util.CollectAxioms

/-! The distance correction and its exact weighted energy. -/

open Finset

open scoped Nat

namespace InfoTheory.PaperProofs.PerfectHashingSphericalBound

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem weighted_difference_quad (f v : α → ℝ) :
    (∑ a, ∑ b, f a*f b*((v a-v b)^2/2)) =
      (∑ a, f a)*(∑ a, f a*(v a)^2) - (∑ a, f a*v a)^2 := by
  let S := ∑ a, f a
  let Q := ∑ a, f a*(v a)^2
  let A := ∑ a, f a*v a
  have h (a : α) : (∑ b, f a*f b*((v a-v b)^2/2)) =
      (f a*v a^2*S + f a*Q - 2*(f a*v a)*A)/2 := by
    have he (b : α) : f a*f b*((v a-v b)^2/2) =
        ((f a*v a^2)*f b + f a*(f b*v b^2)-2*(f a*v a)*(f b*v b))/2 := by ring
    simp only [he,← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      ← Finset.mul_sum,S,Q,A]
  simp only [h,← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.sum_mul,← Finset.mul_sum]
  change (Q*S+S*Q-2*A*A)/2 = _
  ring

theorem deletion_euler (f : α → ℝ) (hk : 3 ≤ Fintype.card α) (hf : ∀ a, 0 < f a) :
    let k : ℝ := Fintype.card α
    let E := elementary Finset.univ (Fintype.card α-1) f
    (∑ a, f a*deletionGradient f a) = (k-1)*E ∧
      (∑ a, ∑ b, f a*f b*deletionHessian f a b) = (k-1)*(k-2)*E := by
  classical
  intro k E
  let P := ∏ a, f a
  let y (a : α) := (f a)⁻¹
  let p := ∑ a, y a
  obtain ⟨hE,hgrad,hhess⟩ := reciprocal_sums f hk hf
  change E = P*p at hE
  have hfy (a : α) : f a*y a = 1 := mul_inv_cancel₀ (hf a).ne'
  have hgrad' (a : α) : f a*deletionGradient f a = P*(p-y a) := by
    rw [hgrad, show f a*(P*y a*(p-y a)) = P*(f a*y a)*(p-y a) by ring,hfy,mul_one]
  have hhess' (a b : α) : f a*f b*deletionHessian f a b =
      P*(if a = b then 0 else p-y a-y b) := by
    by_cases hab : a = b
    · simp [hab,deletionHessian]
    · rw [hhess a b hab,if_neg hab]
      rw [show f a*f b*(P*y a*y b*(p-y a-y b)) = P*(f a*y a)*(f b*y b)*(p-y a-y b) by ring,
        hfy,hfy,mul_one,mul_one]
  constructor
  · simp_rw [hgrad',← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul,hE]
    change P*(k*p-p) = _
    ring
  · have hi (a : α) :
        (∑ b, if a = b then 0 else p-y a-y b) = (k-2)*(p-y a) := by
      have h (b : α) :
          (if a = b then 0 else p-y a-y b) =
            p-y a-y b-(if a = b then p-2*y a else 0) := by
        by_cases he : a = b
        · subst b; rw [if_pos rfl,if_pos rfl]; ring
        · simp [he]
      simp_rw [h,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
      change k*p-k*y a-p-(p-2*y a) = _
      ring
    simp only [hhess',← Finset.mul_sum,hi,Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul,hE]
    change P*((k-2)*(k*p-p)) = _
    ring

/-- The rank-one correction suppresses the Hessian quadratic form in all
sum-zero directions. Its weighted energy reduces to the gradient term. -/
theorem deletion_distance_correction (f : α → ℝ) (hk : 3 ≤ Fintype.card α)
    (hf : ∀ a, 0 < f a) (hf1 : ∑ a, f a = 1) :
    let k : ℝ := Fintype.card α
    let E := elementary Finset.univ (Fintype.card α-1) f
    let c : ℝ := (((Fintype.card α-3)! : ℕ) : ℝ)
    let cor := c*(k-2)/(k-1)
    let v (a : α) := Real.sqrt (cor/E) * deletionGradient f a
    let D (a b : α) := c*deletionHessian f a b+(v a-v b)^2/2
    (∀ x : α → ℝ, (∑ a, x a)=0 → (∑ a, ∑ b, x a*x b*D a b) ≤ 0) ∧
      (∑ a, ∑ b, f a*f b*D a b) = (cor/E)*(∑ a, f a*(deletionGradient f a)^2) := by
  classical
  intro k E c cor v D
  have hkn : (3:ℝ) ≤ k := by
    change (3:ℝ) ≤ (Fintype.card α : ℝ)
    exact_mod_cast hk
  have hcor : 0 ≤ cor := by
    dsimp only [cor]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith only [hkn])) (by linarith only [hkn])
  have hE : 0 < E := by
    have h := (reciprocal_sums f hk hf).1
    change E = (∏ a, f a)*(∑ a,(f a)⁻¹) at h
    rw [h]
    apply mul_pos (Finset.prod_pos fun a _ => hf a)
    have hne : (Finset.univ : Finset α).Nonempty := Finset.card_pos.mp (by simpa using (show 0 < Fintype.card α by omega))
    exact Finset.sum_pos (fun a _ => inv_pos.mpr (hf a)) hne
  have hquad (x : α → ℝ) :
      (∑ a, ∑ b, x a*x b*D a b) = c*(∑ a, ∑ b, x a*x b*deletionHessian f a b) +
        (∑ a, x a)*(∑ a, x a*(v a)^2)-(∑ a, x a*v a)^2 := by
    have he (a b : α) : x a*x b*D a b =
        c*(x a*x b*deletionHessian f a b)+x a*x b*((v a-v b)^2/2) := by dsimp [D]; ring
    simp only [he,Finset.sum_add_distrib,← Finset.mul_sum,weighted_difference_quad]
    ring
  have hlin (x : α → ℝ) : (∑ a,x a*v a) = Real.sqrt (cor/E)*(∑ a,x a*deletionGradient f a) := by
    have he (a : α) : x a*v a = Real.sqrt (cor/E)*(x a*deletionGradient f a) := by dsimp [v]; ring
    simp_rw [he,← Finset.mul_sum]
  have hq : (∑ a, f a*(v a)^2) = (cor/E)*(∑ a,f a*(deletionGradient f a)^2) := by
    simp only [v,mul_pow,Real.sq_sqrt (div_nonneg hcor hE.le)]
    have he (a : α) : f a*(cor/E*(deletionGradient f a)^2) = (cor/E)*(f a*(deletionGradient f a)^2) := by ring
    simp_rw [he,← Finset.mul_sum]
  constructor
  · intro x hx
    rw [hquad,hx,zero_mul,add_zero,hlin,mul_pow,Real.sq_sqrt (div_nonneg hcor hE.le)]
    have h := elementary_deletion_hessian_le hk f x hf
    change E*(∑ a, ∑ b, x a*x b*deletionHessian f a b) ≤
      (k-2)/(k-1)*(∑ a,x a*deletionGradient f a)^2 at h
    have hh := mul_le_mul_of_nonneg_left h (div_nonneg (Nat.cast_nonneg _) hE.le : 0 ≤ c/E)
    have hcc : (c/E)*E = c := by field_simp
    have hcoef : c/E*((k-2)/(k-1)) = cor/E := by dsimp [cor]; ring
    rw [← mul_assoc,hcc,← mul_assoc,hcoef] at hh
    exact sub_nonpos.mpr hh
  · obtain ⟨heuler₁,heuler₂⟩ := deletion_euler f hk hf
    change (∑ a, f a*deletionGradient f a) = (k-1)*E at heuler₁
    change (∑ a, ∑ b, f a*f b*deletionHessian f a b) = (k-1)*(k-2)*E at heuler₂
    rw [hquad,hf1,one_mul,hq,hlin,mul_pow,Real.sq_sqrt (div_nonneg hcor hE.le),heuler₁,heuler₂]
    have hkp : 0 < k-1 := by linarith
    dsimp [cor]
    field_simp <;> ring

run_cmd do
  for result in #[``weighted_difference_quad, ``deletion_euler, ``deletion_distance_correction] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PerfectHashingSphericalBound
