import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Pi

/-!
# Arithmetic and Linear-Algebraic Helpers for the Interval-Partition Converse
-/

namespace InfoTheory.PaperProofs.AffineDeletionRedundancy

theorem partition_count (p : ℕ) (length : ℕ → ℝ) (n s r : ℝ)
    (hfull : ∀ i ∈ Finset.range p, length i ≤ r - p * s + 2 * s)
    (hsuffix : n - ∑ i ∈ Finset.range p, length i ≤ r - p * s + s - 1) :
    n + s + 1 ≤ (p + 1) * (r - p * s + 2 * s) := by
  have hsum : (∑ i ∈ Finset.range p, length i) ≤
      p * (r - p * s + 2 * s) := by
    calc
      _ ≤ ∑ _i ∈ Finset.range p, (r - p * s + 2 * s) :=
        Finset.sum_le_sum hfull
      _ = _ := by simp; ring
  nlinarith

theorem partition_amgm (n s r p : ℝ) (hs : 0 < s)
    (h : n + s + 1 ≤ (p + 1) * (r - p * s + 2 * s)) :
    4 * s * (n + s + 1) ≤ (r + 3 * s) ^ 2 := by
  have hsq : 0 ≤ (s * (p + 1) - (r - p * s + 2 * s)) ^ 2 := sq_nonneg _
  have hm := mul_le_mul_of_nonneg_left h (le_of_lt hs)
  nlinarith only [hsq, hm]

theorem partition_sqrt (n s r p : ℝ) (hs : 0 < s) (hn : 0 ≤ n + s + 1)
    (hr : 0 ≤ r + 3 * s)
    (h : n + s + 1 ≤ (p + 1) * (r - p * s + 2 * s)) :
    2 * Real.sqrt (s * (n + s + 1)) ≤ r + 3 * s := by
  have hh := partition_amgm n s r p hs h
  have hnon : 0 ≤ s * (n + s + 1) := mul_nonneg (le_of_lt hs) hn
  have hsqrt := Real.sq_sqrt hnon
  have hsqrt0 := Real.sqrt_nonneg (s * (n + s + 1))
  nlinarith

theorem coordinate_rank_bound {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Module.Finite K V] (eval : V →ₗ[K] K) :
    Module.finrank K V ≤ Module.finrank K (LinearMap.ker eval) + 1 := by
  have h := eval.finrank_range_add_finrank_ker
  have hr : Module.finrank K (LinearMap.range eval) ≤ 1 := by
    simpa using (LinearMap.range eval).finrank_le
  omega

/-- The checks in `D` whose coordinates outside `S` vanish. -/
def supportedChecks {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (D : Submodule K (ι → K)) (S : Finset ι) : Submodule K (ι → K) where
  carrier := {v | v ∈ D ∧ ∀ j, j ∉ S → v j = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    refine ⟨D.add_mem hx.1 hy.1, ?_⟩
    intro j hj
    simp [hx.2 j hj, hy.2 j hj]
  smul_mem' := by
    intro a x hx
    refine ⟨D.smul_mem a hx.1, ?_⟩
    intro j hj
    simp [hx.2 j hj]

def supportedEvaluation {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (D : Submodule K (ι → K)) (S : Finset ι) (i : ι) :
    supportedChecks D (insert i S) →ₗ[K] K where
  toFun v := v.1 i
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def supportedKernelEquiv {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (D : Submodule K (ι → K)) (S : Finset ι) (i : ι) (hi : i ∉ S) :
    supportedChecks D S ≃ₗ[K] LinearMap.ker (supportedEvaluation D S i) where
  toFun v := ⟨⟨v.1, ⟨v.2.1, by
    intro j hj
    exact v.2.2 j (fun h => hj (Finset.mem_insert_of_mem h))⟩⟩, by
      change v.1 i = 0
      exact v.2.2 i hi⟩
  invFun v := ⟨v.1.1, ⟨v.1.2.1, by
    intro j hj
    by_cases hji : j = i
    · subst j
      exact v.2
    · exact v.1.2.2 j (by simp [hji, hj])⟩⟩
  left_inv := by intro v; rfl
  right_inv := by intro v; rfl
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem supportedChecks_insert_finrank_le {K ι : Type*} [Field K] [Fintype ι]
    [DecidableEq ι] (D : Submodule K (ι → K)) (S : Finset ι) (i : ι)
    (hi : i ∉ S) :
    Module.finrank K (supportedChecks D (insert i S)) ≤
      Module.finrank K (supportedChecks D S) + 1 := by
  have h := coordinate_rank_bound (supportedEvaluation D S i)
  have heq := (supportedKernelEquiv D S i hi).finrank_eq
  omega

theorem local_system_nonzero_difference {K X Y Z : Type*} [Field K]
    [AddCommGroup X] [Module K X] [Module.Finite K X]
    [AddCommGroup Y] [Module K Y] [Module.Finite K Y]
    [AddCommGroup Z] [Module K Z] [Module.Finite K Z]
    (f : X × Y →ₗ[K] Z)
    (h : Module.finrank K Z +
      Module.finrank K (LinearMap.ker (f.comp (LinearMap.inl K X Y))) <
      Module.finrank K X + Module.finrank K Y) :
    ∃ v : X × Y, f v = 0 ∧ v.2 ≠ 0 := by
  by_contra hn
  have hy : ∀ v : LinearMap.ker f, v.1.2 = 0 := by
    intro v
    by_contra hv
    exact hn ⟨v.1, v.2, hv⟩
  let g : LinearMap.ker f →ₗ[K] LinearMap.ker (f.comp (LinearMap.inl K X Y)) :=
    { toFun := fun v => ⟨v.1.1, by
        change f (v.1.1, 0) = 0
        have hv : (v.1.1, (0 : Y)) = v.1 := by
          apply Prod.ext
          · rfl
          · exact (hy v).symm
        rw [hv]
        exact v.2⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hinj : Function.Injective g := by
    intro u v huv
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg Subtype.val huv
    · rw [hy u, hy v]
  have hker := g.finrank_le_finrank_of_injective hinj
  have hrank := f.finrank_range_add_finrank_ker
  have hrange : Module.finrank K (LinearMap.range f) ≤ Module.finrank K Z :=
    (LinearMap.range f).finrank_le
  rw [Module.finrank_prod] at hrank
  omega

theorem partition_ceiling (p : ℕ) (length : ℕ → ℝ) (n : ℝ) (s r : ℤ)
    (hs : 0 < (s : ℝ)) (hn : 0 ≤ n + s + 1)
    (hr : 0 ≤ (r : ℝ) + 3 * s)
    (hfull : ∀ i ∈ Finset.range p,
      length i ≤ (r : ℝ) - p * s + 2 * s)
    (hsuffix : n - ∑ i ∈ Finset.range p, length i ≤
      (r : ℝ) - p * s + s - 1) :
    ⌈2 * Real.sqrt ((s : ℝ) * (n + s + 1))⌉ ≤ r + 3 * s := by
  apply Int.ceil_le.mpr
  have h := partition_count p length n s r hfull hsuffix
  have hh := partition_sqrt n s r p hs hn hr h
  simpa only [Int.cast_add, Int.cast_mul, Int.cast_ofNat] using hh

end InfoTheory.PaperProofs.AffineDeletionRedundancy
