import InfoTheory.PaperProofs.BrascampLiebStabilityExponentsSupport.DeficitIdentity
import InfoTheory.PaperProofs.BrascampLiebStabilityExponentsSupport.CommutingConstant
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-! # Geometric data: Gaussian form of the deficit, joint eigenspaces, commutation -/

noncomputable section
namespace InfoTheory.PaperProofs.BrascampLiebStabilityExponents
open MeasureTheory ProbabilityTheory InformationTheory Real Module
open scoped ENNReal RealInnerProductSpace

section Gaussian
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem cov_inner_stdGaussian (x y : V) :
    cov[fun u => ⟪x, u⟫, fun u => ⟪y, u⟫; stdGaussian V] = ⟪x, y⟫ := by
  rw [← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id, covarianceBilin_stdGaussian]
  rfl

/-- Linear images of a standard Gaussian with orthogonal adjoint ranges are independent. -/
theorem gaussian_indep {W₁ W₂ : Type*} [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁]
    [FiniteDimensional ℝ W₁] [MeasurableSpace W₁] [BorelSpace W₁]
    [NormedAddCommGroup W₂] [InnerProductSpace ℝ W₂]
    [FiniteDimensional ℝ W₂] [MeasurableSpace W₂] [BorelSpace W₂]
    (P : V →L[ℝ] W₁) (Q : V →L[ℝ] W₂)
    (h : ∀ x y, ⟪ContinuousLinearMap.adjoint P x, ContinuousLinearMap.adjoint Q y⟫ = 0) :
    IndepFun P Q (stdGaussian V) := by
  have hg : HasGaussianLaw (fun x => (P x, Q x)) (stdGaussian V) :=
    ⟨by fun_prop, isGaussian_map (μ := stdGaussian V) (P.prod Q)⟩
  refine hg.indepFun_of_covariance_inner fun x y => ?_
  simp_rw [← ContinuousLinearMap.adjoint_inner_left]
  rw [cov_inner_stdGaussian, h]

theorem gaussian_iIndep {κ : Type*} [Fintype κ] {W : κ → Type*} [∀ i, NormedAddCommGroup (W i)]
    [∀ i, InnerProductSpace ℝ (W i)] [∀ i, FiniteDimensional ℝ (W i)]
    [∀ i, MeasurableSpace (W i)] [∀ i, BorelSpace (W i)] (P : ∀ i, V →L[ℝ] W i)
    (h : ∀ i j, i ≠ j → ∀ x y,
      ⟪ContinuousLinearMap.adjoint (P i) x, ContinuousLinearMap.adjoint (P j) y⟫ = 0) :
    iIndepFun (fun i => (P i : V → W i)) (stdGaussian V) := by
  have hg : HasGaussianLaw (fun x i => P i x) (stdGaussian V) :=
    ⟨by fun_prop, isGaussian_map (μ := stdGaussian V) (ContinuousLinearMap.pi P)⟩
  refine hg.iIndepFun_of_covariance_inner fun i j hij x y => ?_
  simp_rw [← ContinuousLinearMap.adjoint_inner_left]
  rw [cov_inner_stdGaussian, h i j hij]

end Gaussian

variable {ι : Type*} [Fintype ι]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {H : ι → Type*} [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace ℝ (H j)]
  [∀ j, FiniteDimensional ℝ (H j)]

namespace Datum

/-- The orthogonal projection `P_j = B_j* B_j` attached to a coisometry. -/
def P (D : Datum ι V H) (j : ι) : V →L[ℝ] V := (ContinuousLinearMap.adjoint (D.B j)) ∘L D.B j

/-- The joint eigenspace `V_J`: `P_j` acts as the identity for `j ∈ J` and as zero otherwise. -/
def blockSpace (D : Datum ι V H) (J : Finset ι) : Submodule ℝ V where
  carrier := {v | ∀ j, (j ∈ J → D.P j v = v) ∧ (j ∉ J → D.P j v = 0)}
  add_mem' {x y} hx hy j := ⟨fun h => by rw [map_add, (hx j).1 h, (hy j).1 h],
    fun h => by rw [map_add, (hx j).2 h, (hy j).2 h, add_zero]⟩
  zero_mem' j := ⟨fun _ => map_zero _, fun _ => map_zero _⟩
  smul_mem' a x hx j := ⟨fun h => by rw [map_smul, (hx j).1 h],
    fun h => by rw [map_smul, (hx j).2 h, smul_zero]⟩

/-- The dependent subspace `U = (⨁ V_J)ᗮ`. -/
def dep (D : Datum ι V H) : Submodule ℝ V := (⨆ J, D.blockSpace J)ᗮ

/-- The nonzero joint eigenspaces. -/
abbrev Idx (D : Datum ι V H) := {J : Finset ι // D.blockSpace J ≠ ⊥}

/-- `r`, the number of nonzero joint eigenspaces. -/
def r (D : Datum ι V H) : ℕ := by classical exact Fintype.card D.Idx

/-- An enumeration of the nonzero joint eigenspaces. -/
def enum (D : Datum ι V H) : Fin D.r ≃ D.Idx := by
  classical exact (Fintype.equivFin D.Idx).symm

/-- The eigenvalue pattern `J_i` of the `i`-th block. -/
def pat (D : Datum ι V H) (i : Fin D.r) : Finset ι := (D.enum i).1

/-- The `i`-th block `V_i`. -/
def Vb (D : Datum ι V H) (i : Fin D.r) : Submodule ℝ V := D.blockSpace (D.pat i)

/-- The incidence sets `A_j = {i : j ∈ J_i}`. -/
def blk (D : Datum ι V H) (j : ι) : BlockSet D.r := by
  classical exact Finset.univ.filter fun i => j ∈ D.pat i

variable {D : Datum ι V H}

theorem mem_blk {j : ι} {i : Fin D.r} : i ∈ D.blk j ↔ j ∈ D.pat i := by
  classical simp [blk]

theorem Vb_ne_bot (i : Fin D.r) : D.Vb i ≠ ⊥ := (D.enum i).2

theorem pat_injective : Function.Injective D.pat :=
  Subtype.val_injective.comp D.enum.injective

theorem inner_P (j : ι) (x y : V) : ⟪x, D.P j y⟫ = ⟪D.B j x, D.B j y⟫ := by
  simp [P, ContinuousLinearMap.adjoint_inner_right]

theorem P_symm (j : ι) (x y : V) : ⟪D.P j x, y⟫ = ⟪x, D.P j y⟫ := by
  rw [inner_P, real_inner_comm, inner_P, real_inner_comm]

section Geom
variable (hG₁ : ∀ j, D.B j ∘L (ContinuousLinearMap.adjoint (D.B j)) = ContinuousLinearMap.id ℝ (H j))
  (hG₂ : ∑ j, D.c j • ((ContinuousLinearMap.adjoint (D.B j)) ∘L D.B j) =
    ContinuousLinearMap.id ℝ V)
include hG₁

theorem B_adj (j : ι) (y : H j) : D.B j (ContinuousLinearMap.adjoint (D.B j) y) = y :=
  DFunLike.congr_fun (hG₁ j) y

theorem B_P (j : ι) (x : V) : D.B j (D.P j x) = D.B j x := B_adj hG₁ j _

theorem P_idem (j : ι) (x : V) : D.P j (D.P j x) = D.P j x := by
  change ContinuousLinearMap.adjoint (D.B j) (D.B j (D.P j x)) = _
  rw [B_P hG₁]; rfl

theorem norm_P (j : ι) (x : V) : ‖D.P j x‖ = ‖D.B j x‖ := by
  have h : ‖D.P j x‖ ^ 2 = ‖D.B j x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_P, B_P hG₁, real_inner_self_eq_norm_sq]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

theorem norm_B_le (j : ι) (x : V) : ‖D.B j x‖ ≤ ‖x‖ := by
  have h := real_inner_le_norm x (D.P j x)
  rw [inner_P, real_inner_self_eq_norm_sq, norm_P hG₁] at h
  by_contra hc
  push Not at hc
  have : 0 < ‖D.B j x‖ := (norm_nonneg _).trans_lt hc
  nlinarith

omit hG₁
include hG₂

theorem resolve_apply (x : V) : ∑ j, D.c j • D.P j x = x := by
  have h := DFunLike.congr_fun hG₂ x
  simpa [ContinuousLinearMap.sum_apply, P] using h

theorem norm_sq_eq (x : V) : ‖x‖ ^ 2 = ∑ j, D.c j * ‖D.B j x‖ ^ 2 := by
  calc ‖x‖ ^ 2 = ⟪x, ∑ j, D.c j • D.P j x⟫ := by
        rw [resolve_apply hG₂, real_inner_self_eq_norm_sq]
    _ = _ := by
        rw [inner_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [real_inner_smul_right, inner_P, real_inner_self_eq_norm_sq]

include hG₁

/-- Scaling balance `∑ c_j n_j = n`. -/
theorem sum_finrank : ∑ j, D.c j * (finrank ℝ (H j) : ℝ) = finrank ℝ V := by
  have h := congrArg (fun T : V →L[ℝ] V => LinearMap.trace ℝ V (T : V →ₗ[ℝ] V)) hG₂
  simp only [ContinuousLinearMap.coe_sum, map_sum, ContinuousLinearMap.coe_smul, map_smul,
    ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_id, LinearMap.trace_id,
    smul_eq_mul] at h
  rw [← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : LinearMap.trace ℝ V ((ContinuousLinearMap.adjoint (D.B j) ∘L D.B j : V →L[ℝ] V) :
      V →ₗ[ℝ] V) = finrank ℝ (H j) := by
    have h2 : (D.B j : V →ₗ[ℝ] H j) ∘ₗ (ContinuousLinearMap.adjoint (D.B j) : H j →ₗ[ℝ] V) =
        LinearMap.id := LinearMap.ext fun y => DFunLike.congr_fun (hG₁ j) y
    change LinearMap.trace ℝ V ((ContinuousLinearMap.adjoint (D.B j) : H j →ₗ[ℝ] V) ∘ₗ
      (D.B j : V →ₗ[ℝ] H j)) = _
    rw [LinearMap.trace_comp_comm', h2, LinearMap.trace_id]
  rw [h1]

theorem weight_le_one [∀ j, Nontrivial (H j)] (j : ι) : D.c j ≤ 1 := by
  obtain ⟨y, hy⟩ := exists_ne (0 : H j)
  set x := ContinuousLinearMap.adjoint (D.B j) y with hx
  have h1 : D.B j x = y := B_adj hG₁ j y
  have h2 : ‖x‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hx, ContinuousLinearMap.adjoint_inner_left, ← hx, h1,
      real_inner_self_eq_norm_sq]
  have h3 := norm_sq_eq hG₂ x
  have h4 : D.c j * ‖D.B j x‖ ^ 2 ≤ ∑ k, D.c k * ‖D.B k x‖ ^ 2 :=
    Finset.single_le_sum (f := fun k => D.c k * ‖D.B k x‖ ^ 2)
      (fun k _ => mul_nonneg (D.cpos k).le (sq_nonneg _)) (Finset.mem_univ j)
  rw [← h3, h1, h2] at h4
  have : 0 < ‖y‖ ^ 2 := by positivity
  nlinarith

/-- If some projection is not the identity, the weights sum to more than one. -/
theorem one_lt_sum_c_of_ne {j₀ : ι} {x₀ : V} (h : D.P j₀ x₀ ≠ x₀) : 1 < ∑ j, D.c j := by
  by_contra hle
  push Not at hle
  have hlt : ‖D.B j₀ x₀‖ ^ 2 < ‖x₀‖ ^ 2 := by
    have h1 : 0 < ‖x₀ - D.P j₀ x₀‖ ^ 2 := by
      have := norm_pos_iff.mpr (sub_ne_zero.mpr h.symm); positivity
    rw [norm_sub_sq_real, inner_P, real_inner_self_eq_norm_sq, norm_P hG₁] at h1
    linarith
  have h3 := norm_sq_eq hG₂ x₀
  have h4 : ∑ j, D.c j * ‖D.B j x₀‖ ^ 2 < ∑ j, D.c j * ‖x₀‖ ^ 2 :=
    Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (norm_B_le hG₁ j x₀) 2) (D.cpos j).le)
      ⟨j₀, Finset.mem_univ _, mul_lt_mul_of_pos_left hlt (D.cpos j₀)⟩
  rw [← h3, ← Finset.sum_mul] at h4
  nlinarith [sq_nonneg ‖x₀‖]

omit hG₁ hG₂

theorem blockSpace_ortho {J K : Finset ι} (h : J ≠ K) : D.blockSpace J ⟂ D.blockSpace K := by
  have key : ∀ {J K : Finset ι} {j : ι}, j ∈ J → j ∉ K → D.blockSpace J ⟂ D.blockSpace K := by
    intro J K j hj hk
    rw [Submodule.isOrtho_iff_inner_eq]
    intro u hu v hv
    rw [← (hu j).1 hj, P_symm, (hv j).2 hk, inner_zero_right]
  by_cases hs : J ⊆ K
  · have hns : ¬ K ⊆ J := fun h' => h (Finset.Subset.antisymm hs h')
    obtain ⟨j, hj, hk⟩ := Finset.not_subset.mp hns
    exact (key hj hk).symm
  · obtain ⟨j, hj, hk⟩ := Finset.not_subset.mp hs
    exact key hj hk

theorem Vb_ortho {i k : Fin D.r} (h : i ≠ k) : D.Vb i ⟂ D.Vb k :=
  blockSpace_ortho fun h' => h (pat_injective h')

theorem P_mem_blockSpace (j : ι) {J : Finset ι} {v : V} (hv : v ∈ D.blockSpace J) :
    D.P j v ∈ D.blockSpace J := by
  by_cases h : j ∈ J
  · rw [(hv j).1 h]; exact hv
  · rw [(hv j).2 h]; exact zero_mem _

theorem P_mem_dep (j : ι) {u : V} (hu : u ∈ D.dep) : D.P j u ∈ D.dep := by
  have hle : (⨆ J, D.blockSpace J) ≤ (⨆ J, D.blockSpace J).comap (D.P j : V →ₗ[ℝ] V) :=
    iSup_le fun J v hv => (le_iSup D.blockSpace J) (P_mem_blockSpace j hv)
  rw [dep, Submodule.mem_orthogonal] at hu ⊢
  intro w hw
  rw [← P_symm]
  exact hu _ (hle hw)

include hG₂

/-- `∑_{j ∈ J} c_j = 1` for the pattern of a nonzero joint eigenspace. -/
theorem sum_pat (i : Fin D.r) : ∑ j ∈ D.pat i, D.c j = 1 := by
  classical
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp (Vb_ne_bot i)
  have h := resolve_apply hG₂ v
  have h1 : ∑ j, D.c j • D.P j v = (∑ j ∈ D.pat i, D.c j) • v := by
    rw [Finset.sum_smul, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ D.pat i)]
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [Finset.sum_eq_zero (s := Finset.univ.filter fun j => j ∉ D.pat i), add_zero]
    · exact Finset.sum_congr rfl fun j hj => by rw [(hv j).1 hj]
    · intro j hj
      rw [(hv j).2 (Finset.mem_filter.mp hj).2, smul_zero]
  rw [h1] at h
  have h2 : ((∑ j ∈ D.pat i, D.c j) - 1) • v = 0 := by rw [sub_smul, h, one_smul, sub_self]
  rcases smul_eq_zero.mp h2 with h3 | h3
  · linarith
  · exact absurd h3 hv0

omit hG₂

theorem incident_blk (i : Fin D.r) : incident D.blk i = D.pat i := by
  ext j; simp [incident, mem_blk]

include hG₂
theorem balance (i : Fin D.r) : ∑ j ∈ incident D.blk i, D.c j = 1 := by
  rw [incident_blk]; exact sum_pat hG₂ i
omit hG₂

theorem incident_injective : Function.Injective (incident D.blk) := fun i k h =>
  pat_injective (by rwa [incident_blk, incident_blk] at h)

theorem iSup_Vb : ⨆ i, D.Vb i = ⨆ J, D.blockSpace J := by
  refine le_antisymm (iSup_le fun i => le_iSup D.blockSpace _) (iSup_le fun J => ?_)
  by_cases h : D.blockSpace J = ⊥
  · rw [h]; exact bot_le
  · have : D.Vb (D.enum.symm ⟨J, h⟩) = D.blockSpace J := by simp [Vb, pat]
    rw [← this]
    exact le_iSup D.Vb _

theorem dep_eq_bot_iff : D.dep = ⊥ ↔ ⨆ i, D.Vb i = ⊤ := by
  rw [dep, Submodule.orthogonal_eq_bot_iff, iSup_Vb]

include hG₁

/-- **Proposition 1(3), first part.** `U = 0` exactly when the projections pairwise commute. -/
theorem dep_eq_bot_iff_commute :
    D.dep = ⊥ ↔ ∀ j k, D.P j ∘L D.P k = D.P k ∘L D.P j := by
  classical
  constructor
  · intro h j k
    rw [dep, Submodule.orthogonal_eq_bot_iff] at h
    have hle : (⨆ J, D.blockSpace J) ≤
        LinearMap.ker ((D.P j ∘L D.P k - D.P k ∘L D.P j : V →L[ℝ] V) : V →ₗ[ℝ] V) := by
      refine iSup_le fun J v hv => ?_
      change D.P j (D.P k v) - D.P k (D.P j v) = 0
      by_cases hj : j ∈ J <;> by_cases hk : k ∈ J
      · rw [(hv k).1 hk, (hv j).1 hj, (hv k).1 hk, sub_self]
      · rw [(hv k).2 hk, (hv j).1 hj, (hv k).2 hk, map_zero, sub_self]
      · rw [(hv k).1 hk, (hv j).2 hj, map_zero, sub_self]
      · rw [(hv k).2 hk, (hv j).2 hj, map_zero, map_zero, sub_self]
    ext x
    have hx : x ∈ (⨆ J, D.blockSpace J) := by rw [h]; trivial
    exact sub_eq_zero.mp (hle hx)
  · intro h
    rw [dep, Submodule.orthogonal_eq_bot_iff, eq_top_iff]
    have hs : ∀ j, ((D.P j : V →L[ℝ] V) : V →ₗ[ℝ] V).IsSymmetric := fun j x y => P_symm j x y
    have hc : Pairwise (Function.onFun Commute fun j => ((D.P j : V →L[ℝ] V) : V →ₗ[ℝ] V)) := by
      intro j k _
      refine LinearMap.ext fun x => ?_
      exact DFunLike.congr_fun (h j k) x
    rw [← LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute hs hc]
    refine iSup_le fun χ v hv => ?_
    have hv' : ∀ j, D.P j v = χ j • v := fun j =>
      Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hv j)
    by_cases hv0 : v = 0
    · rw [hv0]; exact zero_mem _
    refine (le_iSup D.blockSpace (Finset.univ.filter fun j => χ j = 1)) fun j => ?_
    have h01 : χ j = 0 ∨ χ j = 1 := by
      have h1 := P_idem hG₁ j v
      rw [hv' j, map_smul, hv' j, smul_smul] at h1
      have h2 : (χ j * χ j - χ j) • v = 0 := by rw [sub_smul, h1, sub_self]
      have h3 := (smul_eq_zero.mp h2).resolve_right hv0
      have h4 : χ j * (χ j - 1) = 0 := by linarith
      rcases mul_eq_zero.mp h4 with h5 | h5
      · exact Or.inl h5
      · exact Or.inr (by linarith)
    refine ⟨fun hj => ?_, fun hj => ?_⟩
    · rw [hv' j, (Finset.mem_filter.mp hj).2, one_smul]
    · have : χ j ≠ 1 := fun h' => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩)
      rw [hv' j, h01.resolve_right this, zero_smul]

include hG₂

/-- **Proposition 1(3), last part.** `C = ∑ c_j > 1` for every nontrivial geometric datum. -/
theorem one_lt_sum_c (h : D.dep ≠ ⊥ ∨ 2 ≤ D.r) : 1 < ∑ j, D.c j := by
  by_contra hle
  have hid : ∀ j x, D.P j x = x := by
    intro j x
    by_contra hne
    exact hle (one_lt_sum_c_of_ne hG₁ hG₂ hne)
  have hall : ∀ J : Finset ι, J ≠ Finset.univ → D.blockSpace J = ⊥ := by
    intro J hJ
    rw [Submodule.eq_bot_iff]
    intro v hv
    obtain ⟨j, hj⟩ : ∃ j, j ∉ J := by
      by_contra hcon
      push Not at hcon
      exact hJ (Finset.eq_univ_iff_forall.mpr hcon)
    rw [← hid j v]; exact (hv j).2 hj
  rcases h with h | h
  · apply h
    rw [dep, Submodule.orthogonal_eq_bot_iff, eq_top_iff]
    intro x _
    exact (le_iSup D.blockSpace Finset.univ) fun j =>
      ⟨fun _ => hid j x, fun hj => absurd (Finset.mem_univ j) hj⟩
  · have hp : ∀ i : Fin D.r, D.pat i = Finset.univ := fun i => by
      by_contra hne
      exact Vb_ne_bot i (hall _ hne)
    have : (⟨0, by omega⟩ : Fin D.r) = ⟨1, by omega⟩ := pat_injective (by rw [hp, hp])
    simp at this

end Geom

/-! ### The deficit through Gaussian relative entropies -/

section Deficit
variable [MeasurableSpace V] [BorelSpace V] [∀ j, MeasurableSpace (H j)] [∀ j, BorelSpace (H j)]

/-- Relative entropy to the standard Gaussian, as a real number. -/
def _root_.InfoTheory.PaperProofs.BrascampLiebStabilityExponents.gkl {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W]
    [BorelSpace W] (μ : Measure W) : ℝ := (klDiv μ (stdGaussian W)).toReal

theorem log_gaussNorm (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] : log (gaussNorm W) = (finrank ℝ W : ℝ) / 2 * log (2 * π) := by
  unfold gaussNorm
  rw [log_rpow (by positivity)]

/-- In geometric form, `δ(X) = D(X ‖ G) - ∑ c_j D(B_j X ‖ G_j)`. -/
theorem IsGeom.deficit_eq (hG : D.IsGeom) {μ : Measure V} (h : IsAdm μ) :
    D.deficit μ = gkl μ - ∑ j, D.c j * gkl (μ.map (D.B j)) := by
  unfold deficit
  rw [hG.bl, h.dEnt_eq]
  simp_rw [fun j => (isAdm_marg (D := D) h j).dEnt_eq]
  have h1 : ∑ j, D.c j * ∫ x, ‖x‖ ^ 2 ∂(μ.map (D.B j)) = ∫ x, ‖x‖ ^ 2 ∂μ := by
    simp_rw [integral_sq_map, ← integral_const_mul]
    rw [← integral_finsetSum]
    · exact integral_congr_ae (ae_of_all _ fun x => (norm_sq_eq hG.resolve x).symm)
    · intro j _
      have := integrable_sq_map h.sq (D.B j)
      rw [integrable_map_measure (by fun_prop) (D.B j).measurable.aemeasurable] at this
      exact this.const_mul _
  have h2 : ∑ j, D.c j * log (gaussNorm (H j)) = log (gaussNorm V) := by
    simp_rw [log_gaussNorm]
    rw [← sum_finrank hG.coisom hG.resolve, Finset.sum_div, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h3 : ∑ j, D.c j * (log (gaussNorm (H j)) + (∫ x, ‖x‖ ^ 2 ∂(μ.map (D.B j))) / 2 -
      (klDiv (μ.map (D.B j)) (stdGaussian (H j))).toReal) =
      log (gaussNorm V) + (∫ x, ‖x‖ ^ 2 ∂μ) / 2 - ∑ j, D.c j * gkl (μ.map (D.B j)) := by
    rw [← h1, ← h2, Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold gkl
    ring
  rw [h3]
  simp [gkl]

theorem IsGeom.BL_ne_top (hG : D.IsGeom) : D.BL ≠ ∞ := by rw [hG.bl]; exact ENNReal.one_ne_top

/-- The deficit of a geometric datum is at most the relative entropy to the Gaussian. -/
theorem IsGeom.deficit_le_gkl (hG : D.IsGeom) {μ : Measure V} (h : IsAdm μ) :
    D.deficit μ ≤ gkl μ := by
  rw [hG.deficit_eq h]
  have : 0 ≤ ∑ j, D.c j * gkl (μ.map (D.B j)) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (D.cpos j).le ENNReal.toReal_nonneg
  linarith

end Deficit
end Datum
end InfoTheory.PaperProofs.BrascampLiebStabilityExponents
