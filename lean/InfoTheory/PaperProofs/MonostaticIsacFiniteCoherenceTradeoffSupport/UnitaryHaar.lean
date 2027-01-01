module

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-!
# Compact unitary Haar measure and orbit measures of rectangular matrices
-/

public section

noncomputable section

namespace InfoTheory.PaperProofs.MonostaticIsacFiniteCoherenceTradeoff

open MeasureTheory MeasureTheory.Measure Matrix Set TopologicalSpace
open scoped InnerProductSpace

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

private theorem unitary_entry_norm_le_one {U : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (i j : n) : ‖U i j‖ ≤ 1 := by
  have hprod := Matrix.mem_unitaryGroup_iff.mp hU
  have hrow := congrArg (fun X : Matrix n n ℂ ↦ (X i i).re) hprod
  have hsum : ∑ k, ‖U i k‖^2 = 1 := by
    simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow] using hrow
  have hbound : ‖U i j‖^2 ≤ ∑ k, ‖U i k‖^2 :=
    Finset.single_le_sum (fun k _ ↦ sq_nonneg (‖U i k‖)) (Finset.mem_univ _)
  rw [hsum] at hbound
  nlinarith [norm_nonneg (U i j)]

theorem isCompact_unitary_matrices (n : Type*) [Fintype n] [DecidableEq n] :
    IsCompact (Matrix.unitaryGroup n ℂ : Set (Matrix n n ℂ)) := by
  let box : Set (Matrix n n ℂ) := univ.pi fun _ : n ↦ univ.pi fun _ : n ↦ Metric.closedBall 0 1
  have hb : IsCompact box :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 1
  refine hb.of_isClosed_subset isClosed_unitary ?_
  intro U hU
  change U ∈ univ.pi (fun _ : n ↦ univ.pi (fun _ : n ↦ Metric.closedBall (0 : ℂ) 1))
  exact fun i _ j _ ↦ by
    simpa [Metric.mem_closedBall] using unitary_entry_norm_le_one hU i j

instance (n : Type*) [Fintype n] [DecidableEq n] : CompactSpace (Matrix.unitaryGroup n ℂ) :=
  isCompact_iff_compactSpace.mp (isCompact_unitary_matrices n)

local instance : SecondCountableTopology (Matrix n n ℂ) :=
  inferInstanceAs (SecondCountableTopology (n → n → ℂ))

private theorem secondCountableTopology_unitary :
    SecondCountableTopology (Matrix.unitaryGroup n ℂ) :=
  (Topology.IsEmbedding.subtypeVal
    (p := fun A : Matrix n n ℂ ↦ A ∈ Matrix.unitaryGroup n ℂ)).secondCountableTopology

private def unitaryPositiveCompact (n : Type*) [Fintype n] [DecidableEq n] :
    PositiveCompacts (Matrix.unitaryGroup n ℂ) :=
  ⟨⟨univ, isCompact_univ⟩, by simp⟩

/-- Haar probability on the complex unitary group. -/
def unitaryHaar (n : Type*) [Fintype n] [DecidableEq n] : Measure (Matrix.unitaryGroup n ℂ) :=
  haarMeasure (unitaryPositiveCompact n)

instance (n : Type*) [Fintype n] [DecidableEq n] : IsProbabilityMeasure (unitaryHaar n) :=
  ⟨haarMeasure_self (K₀ := unitaryPositiveCompact n)⟩

instance (n : Type*) [Fintype n] [DecidableEq n] : IsMulLeftInvariant (unitaryHaar n) := by
  unfold unitaryHaar
  infer_instance

/-- Normalized Haar measure is also invariant under right translation. -/
theorem unitaryHaar_map_mul_right (u : Matrix.unitaryGroup n ℂ) :
    (unitaryHaar n).map (· * u) = unitaryHaar n := by
  let ν := (unitaryHaar n).map (· * u)
  letI : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (measurable_mul_const u).aemeasurable).mpr inferInstance
  letI : IsMulLeftInvariant ν := by
    constructor
    intro a
    change ((unitaryHaar n).map (· * u)).map (a * ·) = (unitaryHaar n).map (· * u)
    have hComm : (a * ·) ∘ (· * u) = (· * u) ∘ (a * ·) :=
      funext fun x ↦ (mul_assoc a x u).symm
    rw [Measure.map_map (measurable_const_mul a) (measurable_mul_const u), hComm,
      ← Measure.map_map (measurable_mul_const u) (measurable_const_mul a), map_mul_left_eq_self]
  letI : SecondCountableTopology (Matrix.unitaryGroup n ℂ) := secondCountableTopology_unitary
  exact ((haarMeasure_eq_iff (unitaryPositiveCompact n) ν).mpr (measure_univ (μ := ν))).symm

omit [Fintype m] in
/-- The receive Gram matrix is constant along each right-unitary orbit. -/
theorem gram_mul_unitary (A : Matrix m n ℂ) (u : Matrix.unitaryGroup n ℂ) :
    (A * (u : Matrix n n ℂ)) * (A * (u : Matrix n n ℂ))ᴴ = A * Aᴴ := by
  have hU : (u : Matrix n n ℂ) * (u : Matrix n n ℂ)ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp u.2
  rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc A, hU, Matrix.mul_one]

/-- Uniform orbit law under right unitary rotations, including the Stiefel input law when
the seed matrix has orthonormal rows. -/
def rightUnitaryOrbit (A : Matrix m n ℂ) : Measure (Matrix m n ℂ) :=
  (unitaryHaar n).map fun u : Matrix.unitaryGroup n ℂ ↦ A * (u : Matrix n n ℂ)

private theorem measurable_rightOrbit (A : Matrix m n ℂ) :
    Measurable (fun u : Matrix.unitaryGroup n ℂ ↦ A * (u : Matrix n n ℂ)) :=
  (continuous_const.matrix_mul continuous_subtype_val).measurable

instance (A : Matrix m n ℂ) : IsProbabilityMeasure (rightUnitaryOrbit A) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_rightOrbit A).aemeasurable).mpr inferInstance

theorem rightUnitaryOrbit_gram (A : Matrix m n ℂ) :
    ∀ᵐ X ∂rightUnitaryOrbit A, X * Xᴴ = A * Aᴴ := by
  rw [rightUnitaryOrbit, ae_map_iff (measurable_rightOrbit A).aemeasurable]
  · exact Filter.Eventually.of_forall (gram_mul_unitary A)
  · exact (isClosed_eq (by fun_prop) continuous_const).measurableSet

theorem rightUnitaryOrbit_map_mul (A : Matrix m n ℂ) (u : Matrix.unitaryGroup n ℂ) :
    (rightUnitaryOrbit A).map (fun X ↦ X * (u : Matrix n n ℂ)) = rightUnitaryOrbit A := by
  have hmeas : Measurable (fun X : Matrix m n ℂ ↦ X * (u : Matrix n n ℂ)) :=
    (continuous_id.matrix_mul continuous_const).measurable
  unfold rightUnitaryOrbit
  rw [Measure.map_map hmeas (measurable_rightOrbit A)]
  have heq (v : Matrix.unitaryGroup n ℂ) :
      (A * (v : Matrix n n ℂ)) * (u : Matrix n n ℂ) = A * ((v * u : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) :=
    Matrix.mul_assoc _ _ _
  change (unitaryHaar n).map (fun v : Matrix.unitaryGroup n ℂ ↦ (A * (v : Matrix n n ℂ)) * (u : Matrix n n ℂ)) = _
  simp_rw [heq]
  change (unitaryHaar n).map ((fun v : Matrix.unitaryGroup n ℂ ↦ A * (v : Matrix n n ℂ)) ∘ (· * u)) = _
  rw [← Measure.map_map (measurable_rightOrbit A) (measurable_mul_const u), unitaryHaar_map_mul_right]

/-- An orthonormal set of rows extends to a unitary matrix, with the original rows occupying
the first `M` positions. -/
theorem exists_unitary_completion {M T : ℕ} (hMT : M ≤ T)
    (X : Matrix (Fin M) (Fin T) ℂ) (hX : X * Xᴴ = 1) :
    ∃ U : Matrix.unitaryGroup (Fin T) ℂ, ∀ i j, (U : Matrix (Fin T) (Fin T) ℂ) (Fin.castLE hMT i) j =
      X i j := by
  let s : Set (Fin T) := {i | i.val < M}
  let v (i : Fin T) : EuclideanSpace ℂ (Fin T) :=
    if hi : i.val < M then WithLp.toLp 2 (X ⟨i.val, hi⟩) else 0
  let row (i : s) : Fin M := ⟨i.val.val, i.property⟩
  have hr (i j : s) : row i = row j ↔ i = j :=
    ⟨fun hij ↦ by
      apply Subtype.ext
      apply Fin.ext
      exact congrArg (fun k : Fin M ↦ k.val) hij,
      congrArg row⟩
  have hv : Orthonormal ℂ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hi : i.val.val < M := i.property
    have hj : j.val.val < M := j.property
    have hGram := congrArg (fun A : Matrix (Fin M) (Fin M) ℂ ↦ A (row j) (row i)) hX
    change ⟪v i.val, v j.val⟫_ℂ = _
    rw [show v i.val = WithLp.toLp 2 (X (row i)) by simp [v, hi, row],
      show v j.val = WithLp.toLp 2 (X (row j)) by simp [v, hj, row],
      EuclideanSpace.inner_eq_star_dotProduct]
    simp only [WithLp.ofLp_toLp, dotProduct, Pi.star_apply]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hGram
    simpa only [mul_comm, hr, eq_comm] using hGram
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq
    (by simp : Module.finrank ℂ (EuclideanSpace ℂ (Fin T)) = Fintype.card (Fin T))
  let U : Matrix (Fin T) (Fin T) ℂ := Matrix.of fun i j ↦ b i j
  have hU : U ∈ Matrix.unitaryGroup (Fin T) ℂ := by
    apply Matrix.mem_unitaryGroup_iff.mpr
    rw [Matrix.star_eq_conjTranspose]
    ext i j
    have h := orthonormal_iff_ite.mp b.orthonormal j i
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    simp only [U, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.one_apply, dotProduct, Pi.star_apply] at *
    simpa only [mul_comm, eq_comm] using h
  refine ⟨⟨U,hU⟩, fun i j ↦ ?_⟩
  have hi : Fin.castLE hMT i ∈ s := i.isLt
  have h := congrArg (fun a : EuclideanSpace ℂ (Fin T) ↦ a j) (hb _ hi)
  simpa [U, v, i.isLt, Fin.castLE, Fin.eta] using h

/-- The uniform right orbit law is independent of the representative of the orbit. -/
theorem rightUnitaryOrbit_mul (A : Matrix m n ℂ) (u : Matrix.unitaryGroup n ℂ) :
    rightUnitaryOrbit (A * (u : Matrix n n ℂ)) = rightUnitaryOrbit A := by
  have heq (v : Matrix.unitaryGroup n ℂ) :
      (A * (u : Matrix n n ℂ)) * (v : Matrix n n ℂ) = A * ((u * v : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) :=
    Matrix.mul_assoc _ _ _
  unfold rightUnitaryOrbit
  simp_rw [heq]
  change (unitaryHaar n).map ((fun v : Matrix.unitaryGroup n ℂ ↦ A * (v : Matrix n n ℂ)) ∘ (u * ·)) = _
  rw [← Measure.map_map (measurable_rightOrbit A) (measurable_const_mul u), map_mul_left_eq_self]

end InfoTheory.PaperProofs.MonostaticIsacFiniteCoherenceTradeoff
