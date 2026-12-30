import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Lattice
import Mathlib.LinearAlgebra.Basis.SMul

namespace InfoTheory.PaperProofs.GershoQuantizationSimplexBounds

open Metric Module
variable {d : ℕ}

theorem lattice_gap (b : PeriodBasis d) :
    ∃ r : ℝ, 0 < r ∧ ∀ z ∈ periodGroup b, z ≠ 0 → r ≤ ‖z‖ := by
  let A := (closedBall (0 : Source d) 1 ∩ (periodGroup b : Set (Source d))) \ {0}
  have h : A.Finite := (ZSpan.setFinite_inter b isBounded_closedBall).subset Set.diff_subset
  by_cases ha : A.Nonempty
  · obtain ⟨x,hx,hmin⟩ := Set.exists_min_image A (fun z => ‖z‖) h ha
    refine ⟨‖x‖, norm_pos_iff.mpr hx.2, ?_⟩
    intro z hz hn
    by_cases le : ‖z‖ ≤ 1
    · exact hmin z ⟨⟨mem_closedBall_zero_iff.mpr le,hz⟩,hn⟩
    · exact (mem_closedBall_zero_iff.mp hx.1.1).trans (le_of_not_ge le)
  · refine ⟨1, one_pos, ?_⟩
    intro z hz hn
    by_contra! hlt
    exact ha ⟨z,⟨mem_closedBall_zero_iff.mpr hlt.le,hz⟩,hn⟩

noncomputable def enlarged (b : PeriodBasis d) (k : ℕ) (hk : 0 < k) : PeriodBasis d :=
  b.unitsSMul (fun _ => Units.mk0 (k:ℝ) (by positivity))

theorem enlarged_group (b : PeriodBasis d) (k : ℕ) (hk : 0 < k) :
    periodGroup (enlarged b k hk) =
      (periodGroup b).map (k • (LinearMap.id : Source d →ₗ[ℤ] Source d)) := by
  unfold periodGroup
  rw [Submodule.map_span, ← Set.range_comp]
  congr 2
  funext i
  simp [enlarged, Basis.unitsSMul_apply, Units.smul_def]
  exact Nat.cast_smul_eq_nsmul ℝ k (b i)

theorem enlarged_separation (b : PeriodBasis d) (L : ℝ) :
    ∃ (k : ℕ) (hk : 0 < k), 2 ≤ k ∧
      (periodGroup (enlarged b k hk) ≤ periodGroup b) ∧
      (∀ z ∈ periodGroup (enlarged b k hk), z ≠ 0 → L < ‖z‖) ∧
      (∀ x y : Source d, dist x y ≤ L → x-y ∈ periodGroup (enlarged b k hk) → x = y) := by
  obtain ⟨r,hr,hgap⟩ := lattice_gap b
  obtain ⟨k,hk⟩ := exists_nat_gt (max (L/r) 1)
  have hk' : 1 < (k:ℝ) := lt_of_le_of_lt (le_max_right _ _) hk
  have h₂ : 1 < k := by exact_mod_cast hk'
  have hp : 0 < k := by omega
  have hlo : L < (k:ℝ)*r := (div_lt_iff₀ hr).mp (lt_of_le_of_lt (le_max_left _ _) hk)
  have hsep : ∀ z ∈ periodGroup (enlarged b k hp), z ≠ 0 → L < ‖z‖ := by
    rw [enlarged_group]
    rintro _ ⟨u,hu,rfl⟩ hn
    change k • u ≠ 0 at hn
    have ne : u ≠ 0 := fun h => hn (by rw [h, smul_zero])
    change L < ‖k • u‖
    rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact hlo.trans_le (mul_le_mul_of_nonneg_left (hgap u hu ne) (by positivity))
  refine ⟨k,hp,h₂,?_,hsep,?_⟩
  · rw [enlarged_group]
    rintro _ ⟨u,hu,rfl⟩
    exact (periodGroup b).nsmul_mem hu k
  · intro x y hxy h
    by_contra hn
    rw [dist_eq_norm] at hxy
    exact hxy.not_gt (hsep _ h (sub_ne_zero.mpr hn))

/-- Change to any full rank sublattice without changing the actual sites.
The enlarged period uses exactly the sites in a half-open parallelotope. -/
theorem period_reps (b c : PeriodBasis d) (h : periodGroup c ≤ periodGroup b)
    (X : Set (Source d)) (hx : X.Finite) (hne : X.Nonempty) :
    ∃ Y : Set (Source d), Y.Finite ∧ Y.Nonempty ∧ sites c Y = sites b X ∧
      ∀ x ∈ Y, ∀ y ∈ Y, x-y ∈ periodGroup c → x = y := by
  let Y := sites b X ∩ ZSpan.fundamentalDomain c
  have fract (p : Source d) (hp : p ∈ sites b X) : ZSpan.fract c p ∈ Y := by
    obtain ⟨a,ha,hp⟩ := hp
    refine ⟨⟨a,ha,?_⟩,ZSpan.fract_mem_fundamentalDomain c p⟩
    rw [ZSpan.fract_apply, sub_right_comm]
    exact (periodGroup b).sub_mem hp (h (ZSpan.floor c p).property)
  obtain ⟨a,ha⟩ := hne
  have ha' : a ∈ sites b X := ⟨a,ha,by simp⟩
  refine ⟨Y,?_,⟨_,fract a ha'⟩,?_,?_⟩
  · exact (finite_sites b hx 0 (∑ i, ‖c i‖)).subset fun y hy =>
      ⟨hy.1,mem_closedBall_zero_iff.mpr (by
        simpa [ZSpan.fract_eq_self.mpr hy.2] using ZSpan.norm_fract_le c y)⟩
  · apply Set.Subset.antisymm
    · rintro p ⟨y,⟨⟨a,ha,hy⟩,_⟩,hp⟩
      refine ⟨a,ha,?_⟩
      simpa using (periodGroup b).add_mem (h hp) hy
    · intro p hp
      refine ⟨_,fract p hp,?_⟩
      rw [ZSpan.fract_apply, sub_sub_cancel]
      exact (ZSpan.floor c p).property
  · intro x hx y hy hxy
    have eq := (ZSpan.fract_eq_fract c y x).mpr (by rw [neg_add_eq_sub]; exact hxy)
    rw [ZSpan.fract_eq_self.mpr hx.2, ZSpan.fract_eq_self.mpr hy.2] at eq
    exact eq.symm

end InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
