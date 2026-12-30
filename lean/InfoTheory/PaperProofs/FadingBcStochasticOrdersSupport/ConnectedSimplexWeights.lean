import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.ConnectedSimplexTie
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Convex.Caratheodory

/-! The exchange step in the connected version of Carathéodory.
All points lie in an affine hyperplane of height one. -/

open Set Module

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype ι] [Nontrivial ι]

theorem connected_simplex_weights {S : Set E} (hs : IsPreconnected S)
    (ℓ : E →ₗ[ℝ] ℝ) (hl : ∀ x ∈ S, ℓ x = 1)
    (b : Basis ι ℝ E) (hb : ∀ i, b i ∈ S) (w : ι → ℝ) (hw : ∀ i, 0 < w i) :
    ∃ (z : ι → E) (v : ι → ℝ), (∀ i, z i ∈ S) ∧ (∀ i, 0 ≤ v i) ∧
      (∃ j, v j = 0) ∧ ∑ i, v i • z i = ∑ i, w i • b i := by
  classical
  let r := fun i x => b.equivFun x i / w i
  have hr (i) : Continuous (r i) :=
    ((continuous_apply i).comp b.equivFun.toLinearMap.continuous_of_finiteDimensional).div_const _
  have hp (i) : 0 < r i (b i) := by
    simp only [r,Basis.equivFun_self,if_true]
    exact one_div_pos.mpr (hw i)
  have hzero (i j) (h : i ≠ j) : r i (b j) = 0 := by simp [r,h.symm]
  obtain ⟨x,hx,i,j,hij,he,hmax⟩ := connected_simplex_tie hs b hb r hr hp hzero
  let t := r i x
  have hbound (k) : b.equivFun x k ≤ t * w k := (div_le_iff₀ (hw k)).mp (hmax k)
  have ht : 0 < t := by
    by_contra! hn
    have hsum := congrArg ℓ (b.sum_equivFun x)
    simp only [map_sum,map_smul,smul_eq_mul,fun k => hl (b k) (hb k),mul_one,hl x hx] at hsum
    have hn' := Finset.sum_nonpos (s := Finset.univ) (fun k _ =>
      (hbound k).trans (mul_nonpos_of_nonpos_of_nonneg hn (hw k).le))
    linarith
  let a := fun k => w k - t⁻¹ * b.equivFun x k
  have ha (k) : 0 ≤ a k :=
    sub_nonneg.mpr ((inv_mul_le_iff₀ ht).mpr (hbound k))
  have hz (k) (hk : t = r k x) : a k = 0 := by
    have hl' : b.equivFun x k = t * w k := (div_eq_iff (hw k).ne').mp hk.symm
    unfold a
    rw [hl',inv_mul_cancel_left₀ ht.ne',sub_self]
  let z := fun k => if k = i then x else b k
  let v := fun k => a k + if k = i then t⁻¹ else 0
  refine ⟨z,v,fun k => ?_,fun k => ?_,⟨j,?_⟩,?_⟩
  · unfold z
    split <;> first | exact hx | exact hb _
  · apply add_nonneg (ha k)
    split <;> positivity
  · simp [v,hij.symm,hz j he]
  · have hv (k) : v k • z k = a k • b k + if k = i then t⁻¹ • x else 0 := by
      by_cases hk : k = i
      · simp [v,z,hk,hz i rfl]
      · simp [v,z,hk]
    simp_rw [hv]
    rw [Finset.sum_add_distrib,Finset.sum_ite_eq',if_pos (Finset.mem_univ i)]
    simp only [a,sub_smul,mul_smul,Finset.sum_sub_distrib,← Finset.smul_sum,
      b.sum_equivFun,sub_add_cancel]

open Lean in
run_cmd do
  let decl := ``connected_simplex_weights
  let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
