import InfoTheory.PaperProofs.PerfectHashingSphericalBoundSupport.SymmetricIdentity
import InfoTheory.PaperProofs.PerfectHashingSphericalBoundSupport.DeletionCurvature
import Lean.Util.CollectAxioms

/-! A coefficient-based proof of the Hessian inequality for the elementary
symmetric polynomial of degree one less than the alphabet size. -/

open Finset

namespace InfoTheory.PaperProofs.PerfectHashingSphericalBound

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The gradient of the elementary symmetric polynomial of degree k-1. -/
def deletionGradient (f : α → ℝ) (a : α) : ℝ :=
  elementary (Finset.univ.erase a) (Fintype.card α-2) f

/-- Its Hessian, with the zero diagonal from multilinearity. -/
def deletionHessian (f : α → ℝ) (a b : α) : ℝ :=
  if a = b then 0 else
    elementary ((Finset.univ.erase a).erase b) (Fintype.card α-3) f

theorem reciprocal_sums (f : α → ℝ) (hk : 3 ≤ Fintype.card α) (hf : ∀ a, 0 < f a) :
    let P := ∏ a, f a
    let y (a : α) := (f a)⁻¹
    let p := ∑ a, y a
    elementary Finset.univ (Fintype.card α-1) f = P*p ∧
      (∀ a, deletionGradient f a = P*y a*(p-y a)) ∧
      (∀ a b, a ≠ b → deletionHessian f a b = P*y a*y b*(p-y a-y b)) := by
  intro P y p
  have hel (s : Finset α) (hs : 1 ≤ s.card) :
      elementary s (s.card-1) f = (∏ a ∈ s, f a) * ∑ a ∈ s, y a := by
    rw [elementary_reciprocal s hs f (fun a _ => hf a),elementary_one]
  have h1 (a : α) : (Finset.univ.erase a).card-1 = Fintype.card α-2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a),Finset.card_univ]
    omega
  have h2 (a b : α) (hab : a ≠ b) :
      ((Finset.univ.erase a).erase b).card-1 = Fintype.card α-3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm,Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ a),Finset.card_univ]
    omega
  have hprod (S : Finset α) (a : α) (ha : a ∈ S) :
      (∏ b ∈ S.erase a, f b) = (∏ b ∈ S, f b)*y a := by
    rw [← Finset.prod_erase_mul _ _ ha]
    exact (mul_inv_cancel_right₀ (hf a).ne' _).symm
  have hsum (S : Finset α) (a : α) (ha : a ∈ S) :
      (∑ b ∈ S.erase a, y b) = (∑ b ∈ S, y b)-y a :=
    eq_sub_of_add_eq (Finset.sum_erase_add _ _ ha)
  refine ⟨?_,?_,?_⟩
  · simpa only [Finset.card_univ] using hel Finset.univ (by rw [Finset.card_univ]; omega)
  · intro a
    rw [deletionGradient, ← h1 a, hel _ (by have := h1 a; omega),
      hprod _ _ (Finset.mem_univ a),hsum _ _ (Finset.mem_univ a)]
  · intro a b hab
    have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm,Finset.mem_univ b⟩
    rw [deletionHessian,if_neg hab, ← h2 a b hab,hel _ (by
      rw [Finset.card_erase_of_mem hb,Finset.card_erase_of_mem (Finset.mem_univ a),Finset.card_univ]
      omega),
      hprod _ _ hb,hprod _ _ (Finset.mem_univ a),hsum _ _ hb,hsum _ _ (Finset.mem_univ a)]

private theorem sum_offDiagonal_weight (u w : α → ℝ) :
    let U := ∑ a, u a
    let μ := ∑ a, w a*u a
    (∑ a, ∑ b, if a = b then 0 else u a*u b*(1-w a-w b))
      = U^2 - ∑ a, u a^2 - 2*(U*μ-∑ a, w a*u a^2) := by
  classical
  intro U μ
  have ht (a b : α) : (if a = b then 0 else u a*u b*(1-w a-w b)) =
      u a*u b*(1-w a-w b) - (if a = b then u a^2*(1-2*w a) else 0) := by
    by_cases h : a = b
    · subst b
      simp [pow_two]
      ring
    · simp [h]
  simp only [ht,Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  have hsum (a : α) :
      (∑ b, u a*u b*(1-w a-w b)) = u a*(1-w a)*U-u a*μ := by
    have he (b : α) : u a*u b*(1-w a-w b) = u a*(1-w a)*u b-u a*(w b*u b) := by ring
    simp only [he,Finset.sum_sub_distrib,← Finset.mul_sum]
    rfl
  simp only [hsum,Finset.sum_sub_distrib,← Finset.sum_mul]
  have h1 : (∑ a, u a*(1-w a)) = U-μ := by
    have he (a : α) : u a*(1-w a) = u a-w a*u a := by ring
    simp only [he,Finset.sum_sub_distrib,U,μ]
  have h2 : (∑ a, u a^2*(1-2*w a)) = (∑ a, u a^2)-2*∑ a, w a*u a^2 := by
    have he (a : α) : u a^2*(1-2*w a) = u a^2-2*(w a*u a^2) := by ring
    simp only [he,Finset.sum_sub_distrib,← Finset.mul_sum]
  rw [h1,h2]
  change (U-μ)*U-U*μ-((∑ a,u a^2)-2*∑ a,w a*u a^2) = _
  ring

/-- Hessian inequality for the gradient correction in the Euclidean embedding. -/
theorem elementary_deletion_hessian_le (hk : 3 ≤ Fintype.card α) (f x : α → ℝ)
    (hf : ∀ a, 0 < f a) :
    let k : ℝ := Fintype.card α
    let E := elementary Finset.univ (Fintype.card α-1) f
    E*(∑ a, ∑ b, x a*x b*deletionHessian f a b) ≤
      (k-2)/(k-1)*(∑ a, x a*deletionGradient f a)^2 := by
  classical
  intro k E
  let P := ∏ a, f a
  let y (a : α) := (f a)⁻¹
  let p := ∑ a, y a
  let u (a : α) := x a*y a
  let w (a : α) := y a/p
  let U := ∑ a, u a
  let μ := ∑ a, w a*u a
  have hcard : (3:ℝ) ≤ k := by
    change (3:ℝ) ≤ (Fintype.card α : ℝ)
    exact_mod_cast hk
  have hk₁ : 0 < k-1 := by linarith
  have hp : 0 < p := Finset.sum_pos' (fun a _ => (inv_pos.mpr (hf a)).le) (by
    have h : (Finset.univ : Finset α).Nonempty := Finset.card_pos.mp (by simpa using (show 0 < Fintype.card α by omega))
    obtain ⟨a,ha⟩ := h
    exact ⟨a,ha,inv_pos.mpr (hf a)⟩)
  have hw (a : α) : 0 ≤ w a := div_nonneg (inv_pos.mpr (hf a)).le hp.le
  have hW : ∑ a, w a = 1 := by
    simp only [w,← Finset.sum_div]
    exact div_self hp.ne'
  obtain ⟨hE,hgrad,hhess⟩ := reciprocal_sums f hk hf
  change E = P*p at hE
  change ∀ a, deletionGradient f a = P*y a*(p-y a) at hgrad
  change ∀ a b, a ≠ b → deletionHessian f a b = P*y a*y b*(p-y a-y b) at hhess
  have hlin (a : α) : x a * deletionGradient f a = E*(u a-w a*u a) := by
    rw [hgrad,hE]
    dsimp only [u,w]
    field_simp [hp.ne'] <;> ring
  have hlin' : (∑ a, x a*deletionGradient f a) = E*(U-μ) := by
    simp_rw [hlin,← Finset.mul_sum,Finset.sum_sub_distrib]
    rfl
  have hquad (a b : α) : x a*x b*deletionHessian f a b =
      E*(if a = b then 0 else u a*u b*(1-w a-w b)) := by
    by_cases hab : a = b
    · simp [deletionHessian,hab]
    · rw [hhess a b hab,if_neg hab,hE]
      dsimp only [u,w]
      field_simp [hp.ne'] <;> ring
  have hquad' : (∑ a, ∑ b, x a*x b*deletionHessian f a b) =
      E*(U^2-∑ a, u a^2-2*(U*μ-∑ a,w a*u a^2)) := by
    simp_rw [hquad,← Finset.mul_sum]
    rw [sum_offDiagonal_weight]
  have h := weighted_deletion_curvature hk u w hw hW
  change 0 ≤ (∑ a, u a^2)-2*(∑ a, w a*u a^2)+μ^2-(U-μ)^2/(k-1) at h
  have hq : U^2-∑ a, u a^2-2*(U*μ-∑ a,w a*u a^2) ≤ (k-2)/(k-1)*(U-μ)^2 := by
    calc
      _ ≤ (U-μ)^2-(U-μ)^2/(k-1) := by linarith only [h]
      _ = _ := by field_simp <;> ring
  rw [hlin',hquad']
  convert mul_le_mul_of_nonneg_left hq (sq_nonneg E) using 1 <;> ring

run_cmd do
  for result in #[``elementary_deletion_hessian_le] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PerfectHashingSphericalBound
