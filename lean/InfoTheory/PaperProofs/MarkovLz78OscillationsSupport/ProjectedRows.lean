module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Module.Cardinality
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Positive tangent rows and changes of target in a minimal defect system. -/

public noncomputable section

open Complex Finset

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- Strict positivity gives independence for every choice of the real
tangency points, even when the stochastic rows are all different. -/
theorem independent_proper_tangents {s m : ℕ} (e : Fin m ↪ Fin s) (hm : m < s)
    (A : Fin m → Fin s → ℝ) (hpos : ∀ i j, 0 < A i j) (hone : ∀ i, ∑ j, A i j = 1) :
    LinearIndependent ℂ (fun i j => (if j = e i then (1 : ℂ) else 0) - (A i j : ℂ)) := by
  have hlt : Fintype.card (Fin m) < Fintype.card (Fin s) := by simpa using hm
  have hns : ¬ Function.Surjective e := fun h => hlt.not_ge (Fintype.card_le_of_surjective e h)
  obtain ⟨k,hk⟩ := not_forall.mp hns
  have hrow (i) : ∑ j, A i (e j) < 1 := by
    rw [← hone i]
    calc
      _ = ∑ l ∈ univ.map e, A i l := (sum_map _ _ _).symm
      _ < ∑ j, A i j := by
        refine sum_lt_sum_of_subset (subset_univ _) (mem_univ k) ?_ (hpos _ _) fun l _ _ =>
          (hpos i l).le
        simpa only [mem_map, exists_prop, mem_univ, true_and] using hk
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  by_contra hi
  have he (j) : c j = ∑ l, c l * (A l (e j) : ℂ) := by
    have hh := congrFun hc (e j)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub, sum_sub_distrib,
      Pi.zero_apply, e.injective.eq_iff, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ,
      ite_true, sub_eq_zero] at hh
    exact hh
  have hle (j) : ‖c j‖ ≤ ∑ l, ‖c l‖ * A l (e j) := by
    rw [he j]
    refine (norm_sum_le _ _).trans_eq (sum_congr rfl fun l _ => ?_)
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hpos _ _).le]
  have h := sum_le_sum (s := univ) fun j _ => hle j
  rw [sum_comm (f := fun j l => ‖c l‖ * A l (e j))] at h
  apply h.not_gt
  refine sum_lt_sum (fun l _ => ?_) ⟨i,mem_univ _,?_⟩
  · rw [← mul_sum]
    exact mul_le_of_le_one_right (norm_nonneg _) (hrow l).le
  · rw [← mul_sum]
    exact mul_lt_of_lt_one_right (norm_pos_iff.mpr hi) (hrow i)

section Reduction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {m : ℕ}

/-- Every family of positive tangency points gives independent rows. -/
def IndependentTangents (A : Fin m → ℝ → E) : Prop :=
  ∀ x : Fin m → ℝ, (∀ i, 0 < x i) → LinearIndependent ℂ (fun i => A i (x i))

/-- Remove any chosen rows at fixed positive tangency points. The projection
works simultaneously for *all* positive choices on the retained rows. -/
theorem IndependentTangents.reduce {A : Fin m → ℝ → E} (h : IndependentTangents A)
    (I : Finset (Fin m)) (a : Fin m → ℝ) (ha : ∀ i, 0 < a i) :
    ∃ T : E →L[ℂ] E, (∀ i ∈ I, T (A i (a i)) = 0) ∧
      ∀ {n : ℕ} (e : Fin n ↪ Fin m), (∀ j, e j ∉ I) →
      IndependentTangents (fun j x => T (A (e j) x)) := by
  let N := Submodule.span ℂ ((fun i => A i (a i)) '' (I : Set (Fin m)))
  obtain ⟨P,hP⟩ := N.exists_isCompl
  let T := P.projection N hP.symm
  refine ⟨T.toContinuousLinearMap, ?_, ?_⟩
  · intro i hi
    exact (Submodule.projection_apply_eq_zero_iff hP.symm).mpr
      (Submodule.subset_span ⟨i,hi,rfl⟩)
  intro n e he x hx
  let z := Function.extend e x a
  have hz (j) : z (e j) = x j := e.injective.extend_apply x a j
  have hzo (i) (hi : i ∉ Set.range e) : z i = a i := Function.extend_apply' x a i hi
  have hzp (i) : 0 < z i := by
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j,rfl⟩ := hi
      rw [hz]; exact hx j
    · rw [hzo _ hi]; exact ha i
  let v := fun i => A i (z i)
  have hd : Disjoint (Set.range e) (I : Set (Fin m)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨j,rfl⟩
    exact he j
  have hN : LinearMap.ker T = Submodule.span ℂ (v '' (I : Set (Fin m))) := by
    unfold T
    rw [Submodule.ker_projection]
    apply congrArg (Submodule.span ℂ)
    refine Set.EqOn.image_eq ?_
    intro i hi
    exact congrArg (A i) (hzo i (fun h => Set.disjoint_left.mp hd h hi)).symm
  have hli : LinearIndependent ℂ v := h z hzp
  have hdis : Disjoint (Submodule.span ℂ (Set.range (v ∘ e))) (LinearMap.ker T) := by
    rw [hN,Set.range_comp]
    exact hli.disjoint_span_image hd
  have hind := (hli.comp e e.injective).map (f := T) hdis
  change LinearIndependent ℂ (fun j => T (A (e j) (x j)))
  simpa only [Function.comp_def,v,hz] using hind

end Reduction

open Filter Metric Set
open scoped Topology

/-- In a relatively closed fiber for which compact open pieces are finite,
a single nonisolated point forces uncountability. A countable fiber would
miss a small sphere, making the piece inside compact. -/
theorem uncountable_of_nondiscrete_fiber {A B : Type*}
    [MetricSpace A] [ProperSpace A] [TopologicalSpace B] [T1Space B]
    {U : Set A} (hU : IsOpen U) (F : A → B) (hf : ContinuousOn F U)
    {p : A} (hp : p ∈ U)
    (hk : ∀ W : Set A, IsOpen W → W ⊆ U → IsCompact (W ∩ F ⁻¹' {F p}) →
      (W ∩ F ⁻¹' {F p}).Finite)
    (hn : ¬ ∀ᶠ z in 𝓝 p, F z = F p → z = p) :
    ¬ (U ∩ F ⁻¹' {F p}).Countable := by
  intro hc
  obtain ⟨R,hR,hsub⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hp)
  obtain ⟨r,hr,hr'⟩ := ((hc.image (fun z => dist z p)).dense_compl ℝ).inter_open_nonempty
    (Set.Ioo 0 R) isOpen_Ioo (Set.nonempty_Ioo.mpr hR)
  have hcl : closedBall p r ⊆ U := (closedBall_subset_ball hr.2).trans hsub
  have he : ball p r ∩ F ⁻¹' {F p} = closedBall p r ∩ F ⁻¹' {F p} := by
    refine Set.Subset.antisymm (Set.inter_subset_inter_left _ ball_subset_closedBall) ?_
    intro x hx
    refine ⟨mem_ball.mpr (lt_of_le_of_ne (mem_closedBall.mp hx.1) ?_),hx.2⟩
    exact fun hd => hr' ⟨x,⟨hcl hx.1,hx.2⟩,hd⟩
  have hfin := hk _ isOpen_ball (ball_subset_closedBall.trans hcl) (by
    rw [he]
    exact (isCompact_closedBall _ _).of_isClosed_subset
      ((hf.mono hcl).preimage_isClosed_of_isClosed isClosed_closedBall isClosed_singleton)
      inter_subset_left)
  apply hn
  have hnot := (hfin.sdiff (t := {p})).isClosed.isOpen_compl.eventually_mem
    (show p ∈ ((ball p r ∩ F ⁻¹' {F p}) \ {p})ᶜ from fun h => h.2 rfl)
  filter_upwards [hnot,ball_mem_nhds p hr.1] with z hz hb
  exact fun h => Classical.byContradiction fun hne => hz ⟨⟨hb,h⟩,hne⟩

end InfoTheory.PaperProofs.MarkovLz78Oscillations
