import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.CardReduction
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

namespace InfoTheory.PaperProofs.Dmbc
noncomputable section
open Finset
open scoped Classical

variable {Z X U I W : Type} [Fintype Z] [Fintype X] [Fintype U] [Fintype W]
  {Y : I → Type} [∀ i, Fintype (Y i)]

@[fun_prop] theorem continuous_nplp : Continuous negPLogP := by
  have heq : negPLogP = fun p : ℝ => -(max p 0 * Real.log (max p 0)) / Real.log 2 := by
    funext p
    unfold negPLogP log2
    by_cases hp : p ≤ 0
    · simp [hp, max_eq_right hp]
    · simp only [if_neg hp, max_eq_left (lt_of_not_ge hp).le]
      ring
  rw [heq]
  exact ((Real.continuous_mul_log.comp (continuous_id.max continuous_const)).neg).div_const _

@[fun_prop] theorem continuous_rowEnt : Continuous (rowEnt (X := X)) := by
  unfold rowEnt
  fun_prop

@[fun_prop] theorem continuous_pushRow (f : X → W) : Continuous (pushRow f) := by
  apply continuous_pi
  intro y
  apply continuous_finsetSum
  intro x _
  by_cases h : f x = y <;> simp [h] <;> fun_prop

@[fun_prop] theorem continuous_entVec (f : ∀ i, X → Y i) : Continuous (entVec f) :=
  continuous_rowEnt.prodMk (continuous_pi fun i => continuous_rowEnt.comp (continuous_pushRow (f i)))

variable (μ : ProbDist (Z × X)) (f : ∀ i, X → Y i)

theorem continuous_gains : Continuous (gains (U := U) μ f) := by
  unfold gains residual
  fun_prop

theorem isCompact_tuples [Fintype I] : IsCompact (tuples μ f) := by
  let V := Fin (bound X I)
  have hs : IsCompact {K : Z → X → V → ℝ | Valid K} := by
    have e : {K : Z → X → V → ℝ | Valid K} =
        Set.pi Set.univ (fun _ : Z => Set.pi Set.univ (fun _ : X => stdSimplex ℝ V)) := by
      ext K
      simp [Set.mem_pi, Valid]
    rw [e]
    exact isCompact_univ_pi (fun _ => isCompact_univ_pi fun _ => isCompact_stdSimplex ℝ V)
  have he : tuples μ f = gains μ f '' {K : Z → X → V → ℝ | Valid K} := by
    ext a
    exact mem_tuples_iff μ f a
  rw [he]
  exact hs.image (continuous_gains μ f)

theorem tuples_zero : 0 ∈ tuples μ f := by
  refine ⟨Unit,inferInstance,fun _ _ _ => 1,fun _ _ => ⟨fun _ => zero_le_one,by simp⟩,?_⟩
  simp [gains, base, residual]

theorem tuples_base : base μ f ∈ tuples μ f := by
  let K (z : Z) (x u : X) : ℝ := if x = u then 1 else 0
  have hK : Valid K := fun z x => ⟨fun u => by simp [K]; split <;> norm_num, by simp [K]⟩
  refine ⟨X,inferInstance,K,hK,?_⟩
  suffices residual μ f K = 0 by rw [gains,this,sub_zero]
  apply sum_eq_zero
  intro z _
  apply sum_eq_zero
  intro u _
  refine Prod.ext ?_ (funext fun i => ?_)
  · simp [entVec,rowEnt,K,mul_ite,apply_ite negPLogP, show negPLogP 0 = 0 by simp [negPLogP]]
  · have e : pushRow (f i) (fun x => μ.pmf (z,x) * K z x u) =
        fun y => if f i u = y then μ.pmf (z,u) else 0 := by
      funext y
      unfold pushRow
      rw [sum_eq_single u]
      · simp [K]
      · intro x _ hx
        simp [K,hx]
      · simp
    simp only [entVec,e,Pi.zero_apply,Prod.snd_zero]
    simp [rowEnt, apply_ite negPLogP, show negPLogP 0 = 0 by simp [negPLogP]]

theorem convex_tuples : Convex ℝ (tuples μ f) := by
  rintro _ ⟨U,instU,K,hK,rfl⟩ _ ⟨V,instV,L,hL,rfl⟩ a b ha hb hab
  let M (z : Z) (x : X) := Sum.elim (fun u => a * K z x u) (fun v => b * L z x v)
  refine ⟨U ⊕ V,inferInstance,M,fun z x => ⟨?_,?_⟩,?_⟩
  · rintro (u|v)
    · exact mul_nonneg ha ((hK z x).1 u)
    · exact mul_nonneg hb ((hL z x).1 v)
  · simp [M, Fintype.sum_sum_type, ← mul_sum, (hK z x).2, (hL z x).2, hab]
  have hscale {T : Type} [Fintype T] (N : Z → X → T → ℝ) (hN : Valid N)
      (d : ℝ) (hd : 0 ≤ d) (z : Z) (u : T) :
      entVec f (fun x => μ.pmf (z,x) * (d * N z x u)) =
      d • entVec f (fun x => μ.pmf (z,x) * N z x u) := by
    have e : (fun x => μ.pmf (z,x) * (d * N z x u)) =
        d • (fun x => μ.pmf (z,x) * N z x u) := by funext x; exact mul_left_comm _ _ _
    rw [e, entVec_smul f d hd _ (fun x => mul_nonneg (μ.nonneg _) ((hN z x).1 u))]
  have he : residual μ f M = a • residual μ f K + b • residual μ f L := by
    simp only [residual, M, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      hscale K hK a ha, hscale L hL b hb, sum_add_distrib, smul_sum]
  simp only [gains, he, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]

open Lean in
run_cmd do
  for decl in [``isCompact_tuples, ``convex_tuples, ``tuples_zero, ``tuples_base] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end
end InfoTheory.PaperProofs.Dmbc
