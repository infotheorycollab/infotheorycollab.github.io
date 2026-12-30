import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.KernelErasureConservation

/-! The power erasure branch arising at a coordinate-supported kernel tail. -/

open Matrix
open InfoTheory.PaperProofs.ReedMullerWeightPlateaus (erasureMass)
open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- Functions supported on the coordinates in S, in a possibly restricted view. -/
def kernelCoordinateSpace {F J I : Type*} [Field F] (j : J → I) (S : Finset I) : Submodule F (J → F) where
  carrier := {v | ∀ c, j c ∉ S → v c = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro u v hu hv c hc
    change u c + v c = 0
    rw [hu c hc, hv c hc, add_zero]
  smul_mem' := by
    intro a u hu c hc
    change a * u c = 0
    rw [hu c hc, mul_zero]

/-- Evaluating the tail in all coordinates, prior to imposing an erasure mask. -/
noncomputable def kernelFullTailReceive {F : Type*} [Field F] {l : ℕ}
    (G : Matrix (Fin l) (Fin l) F) (i : ℕ) : (KernelTailCoordinates l i → F) →ₗ[F] (Fin l → F) :=
  (G.transpose.submatrix id (fun r : KernelTailCoordinates l i => r.val)).mulVecLin

theorem kernelTailReceive_coordinateRange {F : Type*} [Field F] {l : ℕ}
    (G : Matrix (Fin l) (Fin l) F) (i : ℕ) (R S : Finset (Fin l))
    (hS : (kernelFullTailReceive G i).range = kernelCoordinateSpace id S) :
    (kernelTailReceive G i R).range = kernelCoordinateSpace (fun c : ↥R => c.val) S := by
  classical
  ext v
  constructor
  · rintro ⟨x, rfl⟩
    have hIn : kernelFullTailReceive G i x ∈ kernelCoordinateSpace id S := by
      rw [← hS]
      exact ⟨x, rfl⟩
    intro j hj
    exact hIn j.val hj
  · intro hv
    let v' (j : Fin l) := if hj : j ∈ R then v ⟨j, hj⟩ else 0
    have hv' : v' ∈ kernelCoordinateSpace id S := by
      intro j hj
      by_cases hR : j ∈ R
      · simpa [v', hR] using hv ⟨j, hR⟩ hj
      · simp [v', hR]
    rw [← hS] at hv'
    obtain ⟨x, hx⟩ := hv'
    refine ⟨x, funext fun j => ?_⟩
    have hj := congrFun hx j.val
    change kernelFullTailReceive G i x j.val = v j
    simpa [v', j.property] using hj

/-- The weight of all masks that erase a fixed subset is exactly the
    corresponding power of the erasure probability. -/
theorem erasureMass_all_subset {l : ℕ} (z : ℝ) (S : Finset (Fin l)) :
    (∑ w : Fin l → Bool, if ∀ j ∈ S, w j = true then erasureMass z w else 0) = z ^ S.card := by
  classical
  let a (j : Fin l) (b : Bool) := if j ∈ S then (if b then z else 0) else (if b then z else 1 - z)
  have hPoint (w : Fin l → Bool) : (if ∀ j ∈ S, w j = true then erasureMass z w else 0) =
      ∏ j, a j (w j) := by
    by_cases h : ∀ j ∈ S, w j = true
    · rw [ite_eq_left h, erasureMass]
      apply Finset.prod_congr rfl
      intro j _
      by_cases hj : j ∈ S
      · simp [a, hj, h j hj]
      · simp [a, hj]
    · push Not at h
      obtain ⟨j, hj, hFalse⟩ := h
      rw [ite_eq_right (fun hs => hFalse (hs j hj))]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [a, hj, hFalse])
  simp_rw [hPoint]
  rw [← Fintype.prod_sum a]
  have hAt (j : Fin l) : (∑ b : Bool, a j b) = if j ∈ S then z else 1 := by
    by_cases hj : j ∈ S <;> simp [a, hj]
  simp_rw [hAt]
  rw [← Finset.prod_filter]
  simp

/-- The nonzero positions in the current row outside the later coordinate space. -/
noncomputable def kernelCoordinateRemainder {F : Type*} [Field F] {l : ℕ}
    (G : Matrix (Fin l) (Fin l) F) (i : Fin l) (S : Finset (Fin l)) : Finset (Fin l) := by
  classical
  exact Finset.univ.filter (fun j : Fin l => j ∉ S ∧ G i j ≠ 0)

/-- Once the later rows span a coordinate subspace, a coefficient is lost
    exactly when all nonzero row positions outside that subspace are erased. -/
theorem kernelSyntheticErasure_of_coordinate_tail {F : Type*} [Field F] {l : ℕ}
    (G : Matrix (Fin l) (Fin l) F) (i : Fin l) (S : Finset (Fin l))
    (hS : (kernelFullTailReceive G (i.val + 1)).range = kernelCoordinateSpace id S) (z : ℝ) :
    kernelSyntheticErasure G z i = z ^ (kernelCoordinateRemainder G i S).card := by
  classical
  let D := kernelCoordinateRemainder G i S
  have hEvent (w : Fin l → Bool) :
      ¬kernelTailRecovers G i (kernelReceived w) ↔ ∀ j ∈ D, w j = true := by
    rw [kernelTailRecovers_iff_row_outside_range, not_not,
      kernelTailReceive_coordinateRange G (i.val + 1) (kernelReceived w) S hS]
    constructor
    · intro h j hj
      by_contra hn
      have hFalse : w j = false := Bool.eq_false_iff.mpr hn
      have hjR : j ∈ kernelReceived w := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hFalse⟩
      exact (Finset.mem_filter.mp hj).2.2 (h ⟨j, hjR⟩ (Finset.mem_filter.mp hj).2.1)
    · intro h j hj
      by_contra hn
      have hjD : j.val ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, hn⟩
      exact Bool.false_ne_true ((Finset.mem_filter.mp j.property).2.symm.trans (h j.val hjD))
  rw [← erasureMass_all_subset z D, kernelSyntheticErasure]
  exact Finset.sum_congr rfl fun w _ => if_congr (hEvent w) rfl rfl

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
