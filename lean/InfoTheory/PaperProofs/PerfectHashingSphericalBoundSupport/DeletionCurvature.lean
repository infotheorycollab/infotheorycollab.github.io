import Mathlib.Tactic
import Lean.Util.CollectAxioms

/-! An algebraic form of the curvature bound for the elementary symmetric
polynomial obtained by deleting one factor. -/

open Finset

namespace InfoTheory.PaperProofs.PerfectHashingSphericalBound

variable {α : Type*} [Fintype α] [DecidableEq α]

private theorem centered_deletion_curvature (hk : 3 ≤ Fintype.card α) (u w : α → ℝ)
    (hU : ∑ a, u a = 0) (hw : ∀ a, 0 ≤ w a) (hW : ∑ a, w a = 1) :
    let k : ℝ := Fintype.card α
    let μ := ∑ a, w a*u a
    0 ≤ (∑ a, u a^2) - 2*(∑ a, w a*u a^2) + ((k-2)/(k-1))*μ^2 := by
  classical
  intro k μ
  have hkn : (3:ℝ) ≤ k := by
    change (3:ℝ) ≤ (Fintype.card α : ℝ)
    exact_mod_cast hk
  have hk₂ : 0 < k-2 := by linarith
  have hk₁ : 0 < k-1 := by linarith
  have hA : (Finset.univ : Finset α).Nonempty := Finset.card_pos.mp (by simpa using (show 0 < Fintype.card α by omega))
  obtain ⟨a,ha,hmin⟩ := Finset.exists_min_image Finset.univ u hA
  obtain ⟨b,hb,hmax⟩ := Finset.exists_max_image Finset.univ u hA
  by_cases hab : a = b
  · have hzero (c : α) : u c = 0 := by
      have hconst (c' : α) : u c' = u a :=
        le_antisymm (by simpa [← hab] using hmax c' (Finset.mem_univ c')) (hmin c' (Finset.mem_univ c'))
      simp only [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hU
      rw [hconst]
      have hk0 : (0:ℝ) < k := by linarith only [hkn]
      exact (mul_eq_zero.mp hU).resolve_left hk0.ne'
    simp [μ,hzero]
  let R := (Finset.univ.erase a).erase b
  have hb' : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨fun h => hab h.symm,hb⟩
  have hRc : (R.card : ℝ) = k-2 := by
    have h : R.card = Fintype.card α-2 := by
      dsimp only [R]
      rw [Finset.card_erase_of_mem hb',Finset.card_erase_of_mem ha,Finset.card_univ]
      omega
    rw [h,Nat.cast_sub (by omega)]
    norm_num [k]
  have hsum (f : α → ℝ) : (∑ c ∈ R, f c) + f b + f a = ∑ c, f c := by
    dsimp only [R]
    rw [Finset.sum_erase_add _ _ hb',Finset.sum_erase_add _ _ ha]
  have hRu : (∑ c ∈ R, u c) = -(u a+u b) := by linarith [hsum u]
  have hcauchy := Finset.sum_mul_sq_le_sq_mul_sq R (fun _ => (1:ℝ)) u
  simp only [one_mul,one_pow,Finset.sum_const, nsmul_eq_mul,mul_one,hRc,hRu,neg_sq] at hcauchy
  have hC : (u a+u b)^2/(k-2) ≤ ∑ c ∈ R, u c^2 := (div_le_iff₀ hk₂).2 (by linarith)
  have hW2 : (∑ c, w c*u c^2) ≤ (u a+u b)*μ-u a*u b := by
    calc
      _ ≤ ∑ c, w c*((u a+u b)*u c-u a*u b) := Finset.sum_le_sum fun c hc => by
        apply mul_le_mul_of_nonneg_left _ (hw c)
        nlinarith only [mul_nonneg (sub_nonneg.mpr (hmin c hc)) (sub_nonneg.mpr (hmax c hc))]
      _ = _ := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        have he (c : α) : w c*((u a+u b)*u c) = (u a+u b)*(w c*u c) := by ring
        simp_rw [he,← Finset.mul_sum,← Finset.sum_mul,hW,one_mul,μ]
  have hsq : 0 ≤ ((k-1)*(u a+u b)-(k-2)*μ)^2/((k-1)*(k-2)) :=
    div_nonneg (sq_nonneg _) (mul_pos hk₁ hk₂).le
  calc
    0 ≤ ((k-1)*(u a+u b)-(k-2)*μ)^2/((k-1)*(k-2)) := hsq
    _ = (u a+u b)^2/(k-2)+(u a+u b)^2-2*(u a+u b)*μ+(k-2)/(k-1)*μ^2 := by
      field_simp <;> ring
    _ ≤ _ := by nlinarith only [hC,hW2,hsum (fun c => u c^2)]

/-- A finite weighted deletion curvature inequality. Summing the quadratic
cross-coefficients after deleting one coordinate is bounded by the square
of the averaged linear coefficient with factor `(k-2)/(k-1)`. -/
theorem weighted_deletion_curvature (hk : 3 ≤ Fintype.card α) (u w : α → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hW : ∑ a, w a = 1) :
    let k : ℝ := Fintype.card α
    let U := ∑ a, u a
    let μ := ∑ a, w a*u a
    0 ≤ (∑ a, u a^2) - 2*(∑ a, w a*u a^2) + μ^2 - (U-μ)^2/(k-1) := by
  intro k U μ
  let c := U/k
  let v (a : α) := u a-c
  have hkn : (3:ℝ) ≤ k := by
    change (3:ℝ) ≤ (Fintype.card α : ℝ)
    exact_mod_cast hk
  have hk₀ : 0 < k := by linarith
  have hk₁ : 0 < k-1 := by linarith
  have hc : k*c = U := by dsimp [c]; field_simp
  have hv : ∑ a, v a = 0 := by
    simp only [v, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change U-k*c = 0
    linarith
  have hμ : (∑ a, w a*v a) = μ-c := by
    simp only [v,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hW,one_mul]
    rfl
  have hV2 : (∑ a, v a^2) = (∑ a, u a^2) - 2*c*U + k*c^2 := by
    have he (a : α) : v a^2 = u a^2 - (2*c)*u a + c^2 := by dsimp [v]; ring
    simp only [he,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    rfl
  have hW2 : (∑ a, w a*v a^2) = (∑ a, w a*u a^2) - 2*c*μ + c^2 := by
    have he (a : α) : w a*v a^2 = w a*u a^2 - (2*c)*(w a*u a) + w a*c^2 := by
      dsimp [v]
      ring
    simp only [he,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,hW,one_mul]
    rfl
  have h := centered_deletion_curvature hk v w hv hw hW
  change 0 ≤ (∑ a, v a^2)-2*(∑ a,w a*v a^2)+(k-2)/(k-1)*(∑ a,w a*v a)^2 at h
  rw [hV2,hW2,hμ] at h
  calc
    0 ≤ (∑ a, u a^2)-2*c*U+k*c^2-2*((∑ a,w a*u a^2)-2*c*μ+c^2)+(k-2)/(k-1)*(μ-c)^2 := h
    _ = _ := by
      rw [← hc]
      field_simp <;> ring

run_cmd do
  for result in #[``weighted_deletion_curvature] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PerfectHashingSphericalBound
