import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.LatticeGram
import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.ComplexGaussianMatrix
import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.ComplexJacobian
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Algebra.Module.ZLattice.Basic

open MeasureTheory Matrix Set Module InnerProductSpace
open scoped ENNReal RealInnerProductSpace ComplexOrder

namespace InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse

/-- Coordinate basis consisting of one real and one imaginary direction per coordinate. -/
noncomputable def gaussianCoordinateBasis (m : ℕ) :
    OrthonormalBasis ((_i : Fin m) × Fin 2) ℝ (EuclideanSpace ℂ (Fin m)) :=
  Pi.orthonormalBasis fun _ : Fin m => Complex.orthonormalBasisOneI

theorem gaussianCoordinateBasis_repr (m : ℕ) (x : EuclideanSpace ℂ (Fin m)) (i : Fin m) :
    (gaussianCoordinateBasis m).repr x ⟨i, 0⟩ = (x i).re ∧
      (gaussianCoordinateBasis m).repr x ⟨i, 1⟩ = (x i).im := by
  change (Complex.orthonormalBasisOneI.repr (x i)) 0 = (x i).re ∧
    (Complex.orthonormalBasisOneI.repr (x i)) 1 = (x i).im
  rw [Complex.orthonormalBasisOneI_repr_apply]
  simp

/-- The integer span of the real coordinate basis is exactly the Gaussian-integer grid. -/
theorem gaussianCoordinateBasis_intSpan (m : ℕ) :
    (Submodule.span ℤ (Set.range (gaussianCoordinateBasis m).toBasis) :
      Set (EuclideanSpace ℂ (Fin m))) =
      Set.range (fun u : Fin m → GaussianInt => WithLp.toLp 2 (fun i => (u i : ℂ))) := by
  ext x
  rw [SetLike.mem_coe, Module.Basis.mem_span_iff_repr_mem]
  constructor
  · intro h
    choose r hr using fun i => h ⟨i, 0⟩
    choose s hs using fun i => h ⟨i, 1⟩
    refine ⟨fun i => ⟨r i, s i⟩, ?_⟩
    ext1 i
    apply Complex.ext
    · change (((⟨r i, s i⟩ : GaussianInt) : ℂ)).re = (x i).re
      rw [GaussianInt.re_toComplex]
      exact (hr i).trans (gaussianCoordinateBasis_repr m x i).1
    · change (((⟨r i, s i⟩ : GaussianInt) : ℂ)).im = (x i).im
      rw [GaussianInt.im_toComplex]
      exact (hs i).trans (gaussianCoordinateBasis_repr m x i).2
  · rintro ⟨u, rfl⟩ ⟨i,j⟩
    fin_cases j
    · exact ⟨(u i).re, ((gaussianCoordinateBasis_repr m _ i).1.trans (by
        exact (GaussianInt.intCast_re (u i)).symm)).symm⟩
    · exact ⟨(u i).im, ((gaussianCoordinateBasis_repr m _ i).2.trans (by
        exact (GaussianInt.intCast_im (u i)).symm)).symm⟩

private theorem complexEuclidean_adjoint_restrictScalars {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ κ) :
    (f.restrictScalars ℝ).adjoint = f.adjoint.restrictScalars ℝ :=
  ((LinearMap.eq_adjoint_iff (f.adjoint.restrictScalars ℝ) (f.restrictScalars ℝ)).2 fun y x => by
    rw [complex_euclidean_real_inner, complex_euclidean_real_inner]
    change (inner ℂ (f.adjoint y) x).re = (inner ℂ y (f x)).re
    rw [LinearMap.adjoint_inner_left]).symm

private theorem complexEuclidean_gram_normDet {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (M : Matrix κ ι ℂ) :
    (M.toEuclideanLin.restrictScalars ℝ).normDet = (Mᴴ * M).det.re := by
  let f := M.toEuclideanLin
  let P := Mᴴ * M
  have hf : f.adjoint ∘ₗ f = P.toEuclideanLin := by
    have h := Matrix.toEuclideanLin_conjTranspose_eq_adjoint M
    change f.adjoint ∘ₗ f = _
    rw [← show Mᴴ.toEuclideanLin = f.adjoint from h]
    apply LinearMap.ext
    intro x
    change WithLp.toLp 2 (Mᴴ *ᵥ (M *ᵥ x.ofLp)) = WithLp.toLp 2 ((Mᴴ * M) *ᵥ x.ofLp)
    rw [Matrix.mulVec_mulVec]
  have hPdet : P.toEuclideanLin.det = P.det := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]
  have hgram : (f.restrictScalars ℝ).adjoint ∘ₗ (f.restrictScalars ℝ) =
      P.toEuclideanLin.restrictScalars ℝ := by
    rw [complexEuclidean_adjoint_restrictScalars, ← hf]
    rfl
  have hsq := (f.restrictScalars ℝ).normDet_sq
  rw [hgram, complex_real_linear_det, hPdet] at hsq
  have hsq' : (((f.restrictScalars ℝ).normDet : ℝ) ^ 2) = ‖P.det‖ ^ 2 := by exact_mod_cast hsq
  have H := congrArg Real.sqrt hsq'
  rw [Real.sqrt_sq (LinearMap.normDet_nonneg _), Real.sqrt_sq (norm_nonneg _)] at H
  obtain ⟨hre, him⟩ := Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self M).det_nonneg
  have hreal : (P.det.re : ℂ) = P.det := by apply Complex.ext <;> simp [P, ← him]
  calc
    _ = ‖P.det‖ := H
    _ = ‖(P.det.re : ℂ)‖ := congrArg norm hreal.symm
    _ = P.det.re := by rw [Complex.norm_real, Real.norm_of_nonneg hre]


/-- The graph map is injective over the reals, since its first block is the identity. -/
theorem latticeBasis_realGraph_injective {m : ℕ} (P D : Matrix (Fin m) (Fin m) ℂ) (N : ℝ) :
    Function.Injective ((latticeBasis P D N).toEuclideanLin.restrictScalars ℝ) := by
  intro x y h
  ext1 i
  have H := congrArg (fun w : EuclideanSpace ℂ (Fin m ⊕ Fin m) => w (Sum.inl i)) h
  change (latticeBasis P D N *ᵥ x.ofLp) (Sum.inl i) =
    (latticeBasis P D N *ᵥ y.ofLp) (Sum.inl i) at H
  simpa only [latticeBasis, fromRows_mulVec, Matrix.one_mulVec, Sum.elim_inl] using H

/-- Intrinsic real covolume of the actual complex phase-retrieval lattice. -/
theorem gaussian_phase_retrieval_covolume {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℂ)
    (x : Fin d → ℂ) (N : ℝ) (hA : IsUnit (Aᴴ * A).det) :
    let P := nullProjector A
    let D := magnitudeDiagonal (measuredVector A x)
    let M := latticeBasis P D N
    let f := M.toEuclideanLin.restrictScalars ℝ
    let cell := ZSpan.fundamentalDomain (gaussianCoordinateBasis m).toBasis
    μHE[2 * m] (f '' cell) =
      ENNReal.ofReal ((1 + N^2 • (D * P * D) : Matrix (Fin m) (Fin m) ℂ).det.re) := by
  intro P D M f cell
  have hcell : volume cell = 1 := by
    rw [show cell = ZSpan.fundamentalDomain (gaussianCoordinateBasis m).toBasis by rfl]
    rw [measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped (gaussianCoordinateBasis m).toBasis volume)]
    exact (gaussianCoordinateBasis m).volume_parallelepiped
  have hdim : 2 * m = finrank ℝ (EuclideanSpace ℂ (Fin m)) := by
    rw [finrank_real_of_complex]
    simp
  rw [hdim, f.euclideanHausdorffMeasure_image_eq_normDet_mul_volume, hcell, mul_one,
    complexEuclidean_gram_normDet, complex_lattice_gram A x N hA]

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns : Name := `InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf name && info.isTheorem then
      for dependency in ← collectAxioms name do
        unless allowed.contains dependency do
          throwError "{name} depends on disallowed axiom {dependency}"

end InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse
