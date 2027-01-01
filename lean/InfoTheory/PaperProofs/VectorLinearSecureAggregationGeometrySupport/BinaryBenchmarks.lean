import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.Model
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.Foundations
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.FoundationsLinear
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.Collapse
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.BinaryBenchmarksCert

/-!
# Theorem 3: All-Field Unbounded Separation `P_bin ⊂neq R_lin` and Sharp Binary Benchmarks

Formalizes all three parts of Theorem 3 (`thm:binary-benchmarks`):
- **Part (a)**: Over every finite field `Fq` and every `m ≥ 1` (`m ≥ 3` if `q = 2`; `m ≥ 2` if `q = 3`),
  the quadratic Reed–Muller instance `RM_q(2, m)` with `S = {0, e_1, …, e_m}` satisfies
  `R_Z^* = R_{Z,lin}^* = 1 / (m + 1)` (achieved at `L = m + 1` by the rank-1 pencil `A(x) = v(x)v(x)ᵀ`,
  with `det(V Vᵀ) = 1` in every characteristic) while `R_{Z,bin}^* ≥ 1/4` (`q = 2`) or `1 - 2/q` (`q ≥ 3`).
- **Part (b)**: Over `𝔽₂`, every deterministic section satisfies `h(s) ∈ P_bin` whenever
  `(L = 1, N ≤ 3)` or `(L = 2, N = 1)` (using Suites 1a and 1b). Conversely, for every `L ≥ 3`,
  the binary bilinear trace code on `Ω = {(v, w) ∈ (𝔽₂^L \ {0})² : v · w = 1}` satisfies
  `R_Z^* = R_{Z,lin}^* = 1/L` while `R_{Z,bin}^* ≥ (2^{L-1} + 1) / (2(2^L - 1)) > 1/4`.
- **Part (c)**: Over `𝔽₂` with `N = 1`, every `L = 3` linear pencil spanning a proper subspace
  of `𝔽₂^{3×3}` (automatic when `K - M - N ≤ 7`) satisfies `h(s) ∈ P_bin` (using Suite 5).
  Moreover, the `PG(3, 2)` quadric code (`K = 15, M = 5, N = 1, d = 9`) achieves
  `R_Z^* = R_{Z,lin}^* = 1/4 < 4/15 = R_{Z,bin}^*` at `L = 4` (using Suite 2).
-/

set_option maxHeartbeats 1200000

open scoped Matrix BigOperators
open InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.BinaryBenchmarksCert

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry
open VLSAInstance

/-! ### Common Symmetric Rate Definitions & Helpers -/

lemma card_filter_add_not {α : Type*} [Fintype α] [DecidableEq α] (p : α → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card + (Finset.univ.filter fun x => ¬ p x).card = Fintype.card α := by
  have hdisj : Disjoint (Finset.univ.filter p) (Finset.univ.filter fun x => ¬ p x) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  have hunion : (Finset.univ.filter p) ∪ (Finset.univ.filter fun x => ¬ p x) = Finset.univ := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; exact (iff_true _).mpr (em (p x))
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]

lemma card_fin_ne {m : ℕ} (i₀ : Fin m) :
    Fintype.card {j : Fin m // j ≠ i₀} = m - 1 := by
  have h1 : Fintype.card {j : Fin m // ¬ j = i₀} = Fintype.card (Fin m) - Fintype.card {j : Fin m // j = i₀} :=
    Fintype.card_subtype_compl (fun j : Fin m => j = i₀)
  have h2 : Fintype.card {j : Fin m // j = i₀} = 1 := Fintype.card_unique
  simpa [Fintype.card_fin, h2] using h1

lemma rho_univ_eq_N {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    {M N K : ℕ} (inst : VLSAInstance Fq M N K) : inst.rho Finset.univ = N := by
  rw [rho_eq_finrank_range_G_kerF]
  obtain ⟨H⟩ := exists_adaptedBasis inst
  have hsurj : LinearMap.range ((inst.G.submatrix id Subtype.val).mulVecLin.domRestrict
      (inst.subF Finset.univ).mulVecLin.ker) = ⊤ := by
    rw [Submodule.eq_top_iff']; intro y
    let x : {k : Fin K // k ∈ (Finset.univ : Finset (Fin K))} → Fq := fun k => (H.H1.mulVec y) k.1
    have hxF : x ∈ (inst.subF Finset.univ).mulVecLin.ker := by
      rw [LinearMap.mem_ker]; ext r
      have h0 : (inst.F.mulVec (H.H1.mulVec y)) r = 0 := by
        rw [Matrix.mulVec_mulVec, H.FH1, Matrix.zero_mulVec]; rfl
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, VLSAInstance.subF,
        Matrix.submatrix_apply, id_eq, Pi.zero_apply] at h0 ⊢
      rw [← h0]; symm
      exact Finset.sum_bij (fun k _ => ⟨k, Finset.mem_univ k⟩) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h) (fun k _ => ⟨k.1, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
    refine ⟨⟨x, hxF⟩, ?_⟩
    ext r
    have h0 : (inst.G.mulVec (H.H1.mulVec y)) r = y r := by
      rw [Matrix.mulVec_mulVec, H.GH1, Matrix.one_mulVec]
    simp only [LinearMap.domRestrict_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      Matrix.submatrix_apply, id_eq] at h0 ⊢
    rw [← h0]; symm
    exact Finset.sum_bij (fun k _ => ⟨k, Finset.mem_univ k⟩) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h) (fun k _ => ⟨k.1, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
  rw [hsurj, finrank_top, Module.finrank_fin_fun]

lemma rho_le_N {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    {M N K : ℕ} (inst : VLSAInstance Fq M N K) (I : Finset (Fin K)) : inst.rho I ≤ N := by
  rw [rho_eq_finrank_range_G_kerF]
  have := Submodule.finrank_le (LinearMap.range ((inst.G.submatrix id Subtype.val).mulVecLin.domRestrict
    (inst.subF I).mulVecLin.ker))
  simpa [Module.finrank_fin_fun] using this

/-- Minimum symmetric unrestricted key rate `R_Z^* = inf {R : (R, …, R) ∈ R_ind^*}`. -/
noncomputable def R_Z_star {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    {M N K : ℕ} (inst : VLSAInstance Fq M N K) : ℝ :=
  sInf {R : ℝ | (fun _ => R) ∈ inst.R_ind}

/-- Minimum symmetric vector-linear key rate `R_{Z,lin}^* = inf {R : (R, …, R) ∈ R_lin^*}`. -/
noncomputable def R_Z_lin_star {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    {M N K : ℕ} (inst : VLSAInstance Fq M N K) : ℝ :=
  sInf {R : ℝ | (fun _ => R) ∈ inst.R_lin}

/-- Helper: `R_lin ⊆ R_ind` (every linear section is a deterministic section). -/
lemma R_lin_subset_R_ind {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    {M N K : ℕ} (inst : VLSAInstance Fq M N K) :
    inst.R_lin ⊆ inst.R_ind := by
  rw [prop_foundations_a_ind inst]
  have hsub : (⋃ ℓ : ℕ, inst.R_lin_single ℓ) ⊆ upwardHull (closure inst.H_set) := by
    intro R hR
    rcases Set.mem_iUnion.mp hR with ⟨ℓ, R', ⟨s, _, rfl⟩, hle⟩
    exact ⟨s.coordEntropyVec, subset_closure ⟨ℓ, s, rfl⟩, hle⟩
  have hclosed : IsClosed (upwardHull (closure inst.H_set)) := by
    rw [← prop_foundations_a_ind inst]
    exact isClosed_closure
  exact closure_minimal hsub hclosed

/-- Helper: if every `I` with `inst.rho I = N` has `I.card ≥ d_min` and `K > 0`,
then `R_Z_bin_star inst ≥ d_min / K`. -/
lemma R_Z_bin_star_ge_of_min_support {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    {M N K : ℕ} (inst : VLSAInstance Fq M N K) (hK : 0 < K) (d_min : ℕ)
    (hmin : ∀ I : Finset (Fin K), inst.rho I = N → d_min ≤ I.card) :
    (d_min : ℝ) / (K : ℝ) ≤ inst.R_Z_bin_star := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hne : ({R : ℝ | (fun _ => R) ∈ inst.P_bin}).Nonempty := by
    refine ⟨1, indicatorVec Finset.univ, subset_convexHull ℝ _ ⟨Finset.univ, rho_univ_eq_N inst, rfl⟩, fun k => ?_⟩
    simp [indicatorVec]
  apply le_csInf hne
  intro R hR
  rcases hR with ⟨v, hv_hull, hv_le⟩
  have hsum_ge : ∀ w ∈ convexHull ℝ {u : Fin K → ℝ | ∃ I : Finset (Fin K), inst.rho I = N ∧ u = indicatorVec I},
      (d_min : ℝ) ≤ ∑ k : Fin K, w k := by
    have hconv : Convex ℝ {w : Fin K → ℝ | (d_min : ℝ) ≤ ∑ k : Fin K, w k} := by
      intro x hx y hy a b ha hb hab
      change (d_min : ℝ) ≤ ∑ k : Fin K, x k at hx
      change (d_min : ℝ) ≤ ∑ k : Fin K, y k at hy
      change (d_min : ℝ) ≤ ∑ k : Fin K, (a * x k + b * y k)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      nlinarith
    have hsub : {u : Fin K → ℝ | ∃ I : Finset (Fin K), inst.rho I = N ∧ u = indicatorVec I} ⊆
        {w : Fin K → ℝ | (d_min : ℝ) ≤ ∑ k : Fin K, w k} := by
      rintro u ⟨I, hI, rfl⟩
      change (d_min : ℝ) ≤ ∑ k : Fin K, indicatorVec I k
      have hsumI : ∑ k : Fin K, indicatorVec I k = (I.card : ℝ) := by
        simp [indicatorVec, Finset.sum_boole]
      rw [hsumI]; exact_mod_cast hmin I hI
    exact convexHull_min hsub hconv
  have hv_sum := hsum_ge v hv_hull
  have hKR : ∑ k : Fin K, v k ≤ R * (K : ℝ) := by
    calc ∑ k : Fin K, v k ≤ ∑ _k : Fin K, R := Finset.sum_le_sum fun k _ => hv_le k
      _ = R * (K : ℝ) := by simp [mul_comm]
  rw [div_le_iff₀ hKpos]
  exact le_trans hv_sum hKR

/-- Helper: if `N = 1` and `I` has `inst.rho I = 1`, then there is a nonzero `c ∈ ker F` with
`G c 0 = 1` and `supp c ⊆ I`. -/
lemma exists_codeword_supp_subset_of_rho_eq_one {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    {M K : ℕ} (inst : VLSAInstance Fq M 1 K) (I : Finset (Fin K)) (hI : inst.rho I = 1) :
    ∃ c : Fin K → Fq, inst.F.mulVec c = 0 ∧ inst.G.mulVec c 0 = 1 ∧ ∀ k, c k ≠ 0 → k ∈ I := by
  have hfin := rho_eq_finrank_range_G_kerF inst I
  rw [hI] at hfin
  dsimp only at hfin
  have hne_bot : LinearMap.range ((inst.G.submatrix id Subtype.val).mulVecLin.domRestrict
      (inst.subF I).mulVecLin.ker) ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hfin; omega
  obtain ⟨y, hy_mem, hy_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  rcases hy_mem with ⟨⟨xI, hxI⟩, hGx⟩
  have hy0_ne : y 0 ≠ 0 := fun h0 => hy_ne (funext fun i => by fin_cases i; exact h0)
  let c : Fin K → Fq := fun k => if hk : k ∈ I then (y 0)⁻¹ * xI ⟨k, hk⟩ else 0
  refine ⟨c, ?_, ?_, ?_⟩
  · ext i
    have h0 := congrFun (LinearMap.mem_ker.mp hxI) i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, VLSAInstance.subF,
      Matrix.submatrix_apply, id_eq, Pi.zero_apply] at h0 ⊢
    calc ∑ k : Fin K, inst.F i k * c k
        = ∑ k ∈ I, inst.F i k * c k :=
          (Finset.sum_subset (Finset.subset_univ I) fun k _ hk => by
            have : c k = 0 := dif_neg hk; rw [this, mul_zero]).symm
      _ = (y 0)⁻¹ * ∑ k : {k : Fin K // k ∈ I}, inst.F i k.1 * xI k := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun k hk => (⟨k, hk⟩ : {k : Fin K // k ∈ I}))
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun k _ => ⟨k.1, k.2, rfl⟩)
            (fun k hk => by have : c k = (y 0)⁻¹ * xI ⟨k, hk⟩ := dif_pos hk; rw [this]; ring)
      _ = 0 := mul_eq_zero_of_right _ h0
  · have h0 := congrFun hGx 0
    simp only [LinearMap.domRestrict_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      Matrix.submatrix_apply, id_eq] at h0 ⊢
    calc ∑ k : Fin K, inst.G 0 k * c k
        = ∑ k ∈ I, inst.G 0 k * c k :=
          (Finset.sum_subset (Finset.subset_univ I) fun k _ hk => by
            have : c k = 0 := dif_neg hk; rw [this, mul_zero]).symm
      _ = (y 0)⁻¹ * ∑ k : {k : Fin K // k ∈ I}, inst.G 0 k.1 * xI k := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun k hk => (⟨k, hk⟩ : {k : Fin K // k ∈ I}))
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun k _ => ⟨k.1, k.2, rfl⟩)
            (fun k hk => by have : c k = (y 0)⁻¹ * xI ⟨k, hk⟩ := dif_pos hk; rw [this]; ring)
      _ = (y 0)⁻¹ * y 0 := by rw [h0]
      _ = 1 := inv_mul_cancel₀ hy0_ne
  · intro k hck
    by_contra hk
    exact hck (dif_neg hk)

/-- Helper: `R_Z_star` lower bound from a cut `S` with `inst.rho Sᶜ = 0` (`N = 1`). -/
lemma R_Z_star_ge_inv_card_of_cut {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    {M K : ℕ} (inst : VLSAInstance Fq M 1 K) (S : Finset (Fin K)) (hS : 0 < S.card)
    (hrho : inst.rho Sᶜ = 0) :
    1 / (S.card : ℝ) ≤ R_Z_star inst := by
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS
  have hne : ({R : ℝ | (fun _ => R) ∈ inst.R_ind}).Nonempty := by
    refine ⟨1, R_lin_subset_R_ind inst ?_⟩
    obtain ⟨H⟩ := exists_adaptedBasis inst
    let s : DetSection inst 1 :=
      { hL := Nat.one_pos
        toFun := fun u => H.H1 * u
        ker_F := fun u => by rw [← Matrix.mul_assoc, H.FH1, Matrix.zero_mul]
        sec_G := fun u => by rw [← Matrix.mul_assoc, H.GH1, Matrix.one_mul] }
    have hslin : s.IsLinear := ⟨fun u v => Matrix.mul_add _ _ _, fun c u => Matrix.mul_smul _ _ _⟩
    exact subset_closure (Set.mem_iUnion.mpr ⟨1, s.coordEntropyVec, ⟨s, hslin, rfl⟩, fun k => by
      simp only [DetSection.coordEntropyVec, Nat.cast_one, div_one]
      unfold Hq
      have hle := H2_le_log2_card (ProbDist.uniform (α := Matrix (Fin 1) (Fin 1) Fq)) (fun u => s.toFun u k)
      have hcard : Fintype.card (Fin 1 → Fq) = Fintype.card Fq := by simp
      rw [hcard] at hle
      exact (div_le_one (log2_pos_of_two_le Fintype.one_lt_card)).mpr hle⟩)
  apply le_csInf hne
  intro R hR
  have hcut := (prop_foundations_b inst hR).2 S
  rw [hrho] at hcut
  simp only [Nat.cast_one, Nat.cast_zero, sub_zero, Finset.sum_const, nsmul_eq_mul] at hcut
  rw [div_le_iff₀ hSpos]
  linarith

/-! ### Part (a): Quadratic Reed–Muller `RM_q(2, m)` Unbounded Separation over Every Finite Field -/

/-- Evaluation subspace `RM_q(1, m)` of degree `≤ 1` (affine) functions on `Fq^m`. -/
def evalRM1 (Fq : Type*) [Field Fq] (m : ℕ) : Submodule Fq ((Fin m → Fq) → Fq) :=
  Submodule.span Fq ({fun _ => (1 : Fq)} ∪ Set.range (fun i : Fin m => fun x : Fin m → Fq => x i))

/-- Evaluation subspace `RM_q(2, m)` of degree `≤ 2` functions on `Fq^m`. -/
def evalRM2 (Fq : Type*) [Field Fq] (m : ℕ) : Submodule Fq ((Fin m → Fq) → Fq) :=
  Submodule.span Fq
    ({fun _ => (1 : Fq)} ∪
     Set.range (fun i : Fin m => fun x : Fin m → Fq => x i) ∪
     Set.range (fun p : Fin m × Fin m => fun x : Fin m → Fq => x p.1 * x p.2))

/-- Every `f ∈ evalRM1 Fq m` is of the form `x ↦ c + ∑ i, a i * x i`. -/
lemma mem_evalRM1_iff {Fq : Type*} [Field Fq] {m : ℕ} {f : (Fin m → Fq) → Fq} :
    f ∈ evalRM1 Fq m ↔ ∃ (c : Fq) (a : Fin m → Fq), ∀ x, f x = c + ∑ i : Fin m, a i * x i := by
  constructor
  · intro hf
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · rintro g (rfl | ⟨i, rfl⟩)
      · exact ⟨1, 0, fun x => by simp⟩
      · exact ⟨0, fun j => if j = i then 1 else 0, fun x => by simp⟩
    · exact ⟨0, 0, fun x => by simp⟩
    · rintro _ _ _ _ ⟨c1, a1, h1⟩ ⟨c2, a2, h2⟩
      refine ⟨c1 + c2, a1 + a2, fun x => ?_⟩
      simp only [Pi.add_apply, h1, h2, add_mul, Finset.sum_add_distrib]
      ring
    · rintro r _ _ ⟨c, a, h⟩
      refine ⟨r * c, fun i => r * a i, fun x => ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, h, mul_add, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ => by ring
  · rintro ⟨c, a, h⟩
    have hf : f = c • (fun _ => (1 : Fq)) + ∑ i : Fin m, a i • (fun x : Fin m → Fq => x i) := by
      ext x; simp [h x]
    rw [hf]
    refine Submodule.add_mem _ (Submodule.smul_mem _ c (Submodule.subset_span (Or.inl rfl))) ?_
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ (a i) (Submodule.subset_span (Or.inr ⟨i, rfl⟩))

/-- Every `f ∈ evalRM2 Fq m` is of the form `x ↦ c + ∑ i, a i * x i + ∑ i, ∑ j, b i j * x i * x j`. -/
lemma mem_evalRM2_iff {Fq : Type*} [Field Fq] {m : ℕ} {f : (Fin m → Fq) → Fq} :
    f ∈ evalRM2 Fq m ↔ ∃ (c : Fq) (a : Fin m → Fq) (b : Fin m → Fin m → Fq),
      ∀ x, f x = c + ∑ i : Fin m, a i * x i + ∑ i : Fin m, ∑ j : Fin m, b i j * (x i * x j) := by
  constructor
  · intro hf
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · rintro g ((rfl | ⟨i, rfl⟩) | ⟨⟨i, j⟩, rfl⟩)
      · exact ⟨1, 0, fun _ _ => 0, fun x => by simp⟩
      · exact ⟨0, fun k => if k = i then 1 else 0, fun _ _ => 0, fun x => by simp⟩
      · refine ⟨0, 0, fun k l => if k = i ∧ l = j then 1 else 0, fun x => ?_⟩
        simp [ite_and]
    · exact ⟨0, 0, fun _ _ => 0, fun x => by simp⟩
    · rintro _ _ _ _ ⟨c1, a1, b1, h1⟩ ⟨c2, a2, b2, h2⟩
      refine ⟨c1 + c2, a1 + a2, fun i j => b1 i j + b2 i j, fun x => ?_⟩
      simp only [Pi.add_apply, h1, h2, add_mul, Finset.sum_add_distrib]
      ring
    · rintro r _ _ ⟨c, a, b, h⟩
      refine ⟨r * c, fun i => r * a i, fun i j => r * b i j, fun x => ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, h, mul_add, Finset.mul_sum]
      congr 1
      · congr 1; refine Finset.sum_congr rfl fun i _ => by ring
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · rintro ⟨c, a, b, h⟩
    have hf : f = c • (fun _ => (1 : Fq)) +
        ∑ i : Fin m, a i • (fun x : Fin m → Fq => x i) +
        ∑ i : Fin m, ∑ j : Fin m, b i j • (fun x : Fin m → Fq => x i * x j) := by
      ext x; simp [h x]
    rw [hf]
    refine Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ c (Submodule.subset_span (Or.inl (Or.inl rfl))))
      (Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ (a i) (Submodule.subset_span (Or.inl (Or.inr ⟨i, rfl⟩))))) ?_
    exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ (b i j) (Submodule.subset_span (Or.inr ⟨(i, j), rfl⟩))

/-- Degree-1 Schwartz–Zippel: every nonzero `f ∈ evalRM1 Fq m` has at least
`(q - 1) * q^(m - 1)` nonzeros (for `m ≥ 1`). -/
lemma evalRM1_min_weight {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    {m : ℕ} (hm : 1 ≤ m) {f : (Fin m → Fq) → Fq} (hf : f ∈ evalRM1 Fq m) (hne : f ≠ 0) :
    (Fintype.card Fq - 1) * (Fintype.card Fq) ^ (m - 1) ≤
      (Finset.univ.filter fun x : Fin m → Fq => f x ≠ 0).card := by
  obtain ⟨c, a, hfa⟩ := mem_evalRM1_iff.mp hf
  by_cases ha : ∀ i, a i = 0
  · -- Constant nonzero function: nonzero everywhere!
    have hc : c ≠ 0 := by
      intro hc0; apply hne; ext x; rw [hfa x, hc0, zero_add]
      exact Finset.sum_eq_zero fun i _ => by rw [ha i, zero_mul]
    have hall : (Finset.univ.filter fun x : Fin m → Fq => f x ≠ 0) = Finset.univ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rw [hfa x, Finset.sum_eq_zero fun i _ => by rw [ha i, zero_mul], add_zero]; exact hc
    rw [hall, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    have hq : 1 ≤ Fintype.card Fq := Fintype.card_pos
    calc (Fintype.card Fq - 1) * (Fintype.card Fq) ^ (m - 1)
        ≤ Fintype.card Fq * (Fintype.card Fq) ^ (m - 1) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      _ = (Fintype.card Fq) ^ m := by rw [← pow_succ', Nat.sub_add_cancel hm]
  · -- Some `a i₀ ≠ 0`: for every choice of the other `m - 1` coordinates, there is a unique root `x i₀`!
    push_neg at ha; obtain ⟨i₀, hi₀⟩ := ha
    let e : (Fin m → Fq) ≃ Fq × ({j : Fin m // j ≠ i₀} → Fq) :=
      { toFun := fun x => (x i₀, fun j => x j.1)
        invFun := fun p j => if h : j = i₀ then p.1 else p.2 ⟨j, h⟩
        left_inv := fun x => by ext j; by_cases h : j = i₀ <;> simp [h]
        right_inv := fun p => Prod.ext (by simp) (by ext j; simp [j.2]) }
    have hcard_other : Fintype.card ({j : Fin m // j ≠ i₀} → Fq) = (Fintype.card Fq) ^ (m - 1) := by
      rw [Fintype.card_fun, card_fin_ne]
    have hfib : ∀ y : {j : Fin m // j ≠ i₀} → Fq,
        (Finset.univ.filter fun t : Fq => f (e.symm (t, y)) ≠ 0).card = Fintype.card Fq - 1 := by
      intro y
      let rest' : Fq := c + ∑ j : Fin m, if h : j = i₀ then 0 else a j * y ⟨j, h⟩
      have hval : ∀ t : Fq, f (e.symm (t, y)) = a i₀ * t + rest' := fun t => by
        rw [hfa (e.symm (t, y))]
        have hsum : ∑ j : Fin m, a j * e.symm (t, y) j =
            a i₀ * t + ∑ j : Fin m, if h : j = i₀ then 0 else a j * y ⟨j, h⟩ := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
          have h0 : e.symm (t, y) i₀ = t := by simp [e]
          rw [h0]
          congr 1
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
          simp only [↓reduceDIte, zero_add]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hne' : j ≠ i₀ := (Finset.mem_erase.mp hj).1
          simp [e, hne']
        rw [hsum]; dsimp only [rest']; ring
      have hflt : (Finset.univ.filter fun t : Fq => f (e.symm (t, y)) ≠ 0) =
          Finset.univ.erase (-(a i₀)⁻¹ * rest') := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true, hval t]
        constructor
        · intro hne0 heq; apply hne0; rw [heq]; field_simp [hi₀]; ring
        · intro hne' h0; apply hne'
          have : a i₀ * t = -rest' := eq_neg_of_add_eq_zero_left h0
          calc t = (a i₀)⁻¹ * (a i₀ * t) := by field_simp [hi₀]
            _ = -(a i₀)⁻¹ * rest' := by rw [this]; ring
      rw [hflt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have hbij : (Finset.univ.filter fun x : Fin m → Fq => f x ≠ 0).card =
        ∑ y : {j : Fin m // j ≠ i₀} → Fq, (Finset.univ.filter fun t : Fq => f (e.symm (t, y)) ≠ 0).card := by
      have h1 : (Finset.univ.filter fun x : Fin m → Fq => f x ≠ 0).card =
          (Finset.univ.filter fun p : Fq × ({j : Fin m // j ≠ i₀} → Fq) => f (e.symm p) ≠ 0).card := by
        refine Finset.card_bij (fun x _ => e x)
          (fun x hx => by simp [(Finset.mem_filter.mp hx).2])
          (fun _ _ _ _ h => e.injective h)
          (fun p hp => ⟨e.symm p, by simp [(Finset.mem_filter.mp hp).2], e.apply_symm_apply p⟩)
      rw [h1, Finset.card_filter, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun y _ => by rw [Finset.card_filter]
    rw [hbij]
    simp_rw [hfib]
    rw [Finset.sum_const, Finset.card_univ, hcard_other, smul_eq_mul, mul_comm]

/-- A nonzero quadratic `c * t^2 + d * t + e` over a field `Fq` has at most 2 roots. -/
lemma quadratic_roots_le_two {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    (c d e : Fq) (hc : c ≠ 0) :
    Fintype.card Fq - 2 ≤ (Finset.univ.filter fun t : Fq => c * t ^ 2 + d * t + e ≠ 0).card := by
  let S := Finset.univ.filter fun t : Fq => c * t ^ 2 + d * t + e = 0
  have hS : S.card ≤ 2 := by
    by_contra hgt; push_neg at hgt
    obtain ⟨t1, ht1, t2, ht2, t3, ht3, h12, h13, h23⟩ :
        ∃ t1 ∈ S, ∃ t2 ∈ S, ∃ t3 ∈ S, t1 ≠ t2 ∧ t1 ≠ t3 ∧ t2 ≠ t3 := by
      obtain ⟨t1, ht1⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      have hS1 : 1 < (S.erase t1).card := by rw [Finset.card_erase_of_mem ht1]; omega
      obtain ⟨t2, ht2⟩ := Finset.card_pos.mp (by omega : 0 < (S.erase t1).card)
      have hS2 : 0 < ((S.erase t1).erase t2).card := by rw [Finset.card_erase_of_mem ht2]; omega
      obtain ⟨t3, ht3⟩ := Finset.card_pos.mp hS2
      exact ⟨t1, ht1, t2, (Finset.mem_erase.mp ht2).2, t3,
        (Finset.mem_erase.mp (Finset.mem_erase.mp ht3).2).2,
        (Finset.mem_erase.mp ht2).1.symm,
        (Finset.mem_erase.mp (Finset.mem_erase.mp ht3).2).1.symm,
        (Finset.mem_erase.mp ht3).1.symm⟩
    have e1 := (Finset.mem_filter.mp ht1).2
    have e2 := (Finset.mem_filter.mp ht2).2
    have e3 := (Finset.mem_filter.mp ht3).2
    have d12 : (t1 - t2) * (c * (t1 + t2) + d) = 0 := by linear_combination e1 - e2
    have d13 : (t1 - t3) * (c * (t1 + t3) + d) = 0 := by linear_combination e1 - e3
    have h12' : c * (t1 + t2) + d = 0 := (mul_eq_zero.mp d12).resolve_left (sub_ne_zero.mpr h12)
    have h13' : c * (t1 + t3) + d = 0 := (mul_eq_zero.mp d13).resolve_left (sub_ne_zero.mpr h13)
    have h23' : c * (t2 - t3) = 0 := by linear_combination h12' - h13'
    exact (mul_eq_zero.mp h23').elim hc (sub_ne_zero.mpr h23)
  have hcomp : (Finset.univ.filter fun t : Fq => c * t ^ 2 + d * t + e ≠ 0).card + S.card = Fintype.card Fq := by
    rw [add_comm]; exact card_filter_add_not (fun t : Fq => c * t ^ 2 + d * t + e = 0)
  omega

/-- Minimum distance of `RM_2(2, m)`: for `q = 2` and `m ≥ 2`, every nonzero `f ∈ evalRM2 Fq m`
has weight at least `2^(m - 2)`. -/
lemma evalRM2_min_weight_binary {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    (hq : Fintype.card Fq = 2) :
    ∀ m ≥ 2, ∀ f ∈ evalRM2 Fq m, f ≠ 0 →
      2 ^ (m - 2) ≤ (Finset.univ.filter fun x : Fin m → Fq => f x ≠ 0).card := by
  intro m hm
  induction m with
  | zero => omega
  | succ n ih =>
    intro f hf hne
    by_cases hn1 : n = 1
    · subst hn1
      -- `m = 2`: `2^(2 - 2) = 1`, trivial since `f ≠ 0`!
      have hex : ∃ x : Fin 2 → Fq, f x ≠ 0 := by
        by_contra hall; push_neg at hall; exact hne (funext hall)
      rcases hex with ⟨x, hx⟩
      have hpos : 0 < (Finset.univ.filter fun x : Fin 2 → Fq => f x ≠ 0).card :=
        Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
      simpa using hpos
    · have hn2 : 2 ≤ n := by omega
      -- Split `f(x', t) = g(x') + t * h(x')` using `t^2 = t` in `𝔽₂`!
      have hsq : ∀ t : Fq, t * t = t := fun t => by
        have hcard : (Finset.univ : Finset Fq) = {0, 1} := by
          have hsub : ({0, 1} : Finset Fq) ⊆ Finset.univ := Finset.subset_univ _
          exact (Finset.eq_of_subset_of_card_le hsub (by
            rw [Finset.card_univ, hq, Finset.card_pair zero_ne_one])).symm
        have ht : t ∈ ({0, 1} : Finset Fq) := hcard ▸ Finset.mem_univ t
        rcases Finset.mem_insert.mp ht with rfl | ht1
        · simp
        · rw [Finset.mem_singleton.mp ht1]; simp
      let g : (Fin n → Fq) → Fq := fun x' => f (Fin.snoc x' 0)
      let h : (Fin n → Fq) → Fq := fun x' => f (Fin.snoc x' 1) - f (Fin.snoc x' 0)
      have hsplit : ∀ (x' : Fin n → Fq) (t : Fq), f (Fin.snoc x' t) = g x' + t * h x' := by
        intro x' t
        have hcard : (Finset.univ : Finset Fq) = {0, 1} := by
          have hsub : ({0, 1} : Finset Fq) ⊆ Finset.univ := Finset.subset_univ _
          exact (Finset.eq_of_subset_of_card_le hsub (by
            rw [Finset.card_univ, hq, Finset.card_pair zero_ne_one])).symm
        have ht : t ∈ ({0, 1} : Finset Fq) := hcard ▸ Finset.mem_univ t
        rcases Finset.mem_insert.mp ht with rfl | ht1
        · simp [g]
        · rw [Finset.mem_singleton.mp ht1]; simp [g, h]
      obtain ⟨c, a, b, hfab⟩ := mem_evalRM2_iff.mp hf
      have hg_mem : g ∈ evalRM2 Fq n := by
        rw [mem_evalRM2_iff]
        refine ⟨c, fun i => a i.castSucc, fun i j => b i.castSucc j.castSucc, fun x' => ?_⟩
        dsimp only [g]; rw [hfab]
        simp [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
      have hh_mem : h ∈ evalRM1 Fq n := by
        rw [mem_evalRM1_iff]
        refine ⟨a (Fin.last n) + b (Fin.last n) (Fin.last n),
          fun i => b i.castSucc (Fin.last n) + b (Fin.last n) i.castSucc, fun x' => ?_⟩
        dsimp only [h]; rw [hfab, hfab]
        simp_rw [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
        simp only [mul_zero, zero_mul, mul_one, one_mul, add_zero, Finset.sum_const_zero, Finset.sum_add_distrib]
        have hsum1 : ∑ i : Fin n, (b i.castSucc (Fin.last n) + b (Fin.last n) i.castSucc) * x' i =
            ∑ i : Fin n, b i.castSucc (Fin.last n) * x' i + ∑ i : Fin n, b (Fin.last n) i.castSucc * x' i := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [hsum1]; ring
      -- Count nonzeros of `f` by fibers over `x' : Fin n → Fq`:
      have hcount : (Finset.univ.filter fun x : Fin (n + 1) → Fq => f x ≠ 0).card =
          ∑ x' : Fin n → Fq, (Finset.univ.filter fun t : Fq => f (Fin.snoc x' t) ≠ 0).card := by
        let e : (Fin (n + 1) → Fq) ≃ (Fin n → Fq) × Fq :=
          { toFun := fun x => (Fin.init x, x (Fin.last n))
            invFun := fun p => Fin.snoc p.1 p.2
            left_inv := fun x => Fin.snoc_init_self x
            right_inv := fun p => Prod.ext (by simp) (by simp) }
        have h1 : (Finset.univ.filter fun x : Fin (n + 1) → Fq => f x ≠ 0).card =
            (Finset.univ.filter fun p : (Fin n → Fq) × Fq => f (Fin.snoc p.1 p.2) ≠ 0).card :=
          Finset.card_bij (fun x _ => e x)
            (fun x hx => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, e, Equiv.coe_fn_mk]
              rw [Fin.snoc_init_self]; exact (Finset.mem_filter.mp hx).2)
            (fun _ _ _ _ h => e.injective h)
            (fun p hp => ⟨e.symm p, by simp [e, (Finset.mem_filter.mp hp).2], e.apply_symm_apply p⟩)
        rw [h1, Finset.card_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x' _ => by rw [Finset.card_filter]
      rw [hcount]
      by_cases hh0 : h = 0
      · have hg_ne : g ≠ 0 := by
          intro hg0; apply hne; ext x
          rw [← Fin.snoc_init_self x, hsplit, hg0, hh0]; simp
        have hg_wt := ih hn2 g hg_mem hg_ne
        have hfib2 : ∀ x' : Fin n → Fq, g x' ≠ 0 →
            (Finset.univ.filter fun t : Fq => f (Fin.snoc x' t) ≠ 0).card = 2 := fun x' hgx => by
          have hall : (Finset.univ.filter fun t : Fq => f (Fin.snoc x' t) ≠ 0) = Finset.univ := by
            ext t; simp [hsplit, hh0, hgx]
          rw [hall, Finset.card_univ, hq]
        calc 2 ^ (n + 1 - 2) = 2 * 2 ^ (n - 2) := by
              have : n + 1 - 2 = (n - 2) + 1 := by omega
              rw [this, pow_succ']
          _ ≤ 2 * (Finset.univ.filter fun x' : Fin n → Fq => g x' ≠ 0).card := Nat.mul_le_mul_left 2 hg_wt
          _ = ∑ x' ∈ Finset.univ.filter fun x' : Fin n → Fq => g x' ≠ 0,
                (Finset.univ.filter fun t : Fq => f (Fin.snoc x' t) ≠ 0).card := by
              rw [Finset.sum_congr rfl fun x' hx' => hfib2 x' (Finset.mem_filter.mp hx').2,
                  Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ x' : Fin n → Fq, (Finset.univ.filter fun t : Fq => f (Fin.snoc x' t) ≠ 0).card :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      · have hh_wt := evalRM1_min_weight (by omega : 1 ≤ n) hh_mem hh0
        rw [hq] at hh_wt
        simp only [Nat.reduceSub, one_mul] at hh_wt
        have hfib1 : ∀ x' : Fin n → Fq, h x' ≠ 0 →
            1 ≤ (Finset.univ.filter fun t : Fq => f (Fin.snoc x' t) ≠ 0).card := fun x' hhx => by
          by_cases h0 : g x' = 0
          · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rw [hsplit, h0, zero_add, one_mul]; exact hhx⟩⟩
          · exact Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rw [hsplit, zero_mul, add_zero]; exact h0⟩⟩
        calc 2 ^ (n + 1 - 2) = 2 ^ (n - 1) := congrArg (2 ^ ·) (by omega)
          _ ≤ (Finset.univ.filter fun x' : Fin n → Fq => h x' ≠ 0).card := hh_wt
          _ = ∑ _x' ∈ Finset.univ.filter fun x' : Fin n → Fq => h x' ≠ 0, 1 := by simp
          _ ≤ ∑ x' ∈ Finset.univ.filter fun x' : Fin n → Fq => h x' ≠ 0,
                (Finset.univ.filter fun t : Fq => f (Fin.snoc x' t) ≠ 0).card :=
              Finset.sum_le_sum fun x' hx' => hfib1 x' (Finset.mem_filter.mp hx').2
          _ ≤ ∑ x' : Fin n → Fq, (Finset.univ.filter fun t : Fq => f (Fin.snoc x' t) ≠ 0).card :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

/-- Minimum distance of `RM_q(2, m)` for `q ≥ 3` and `m ≥ 1`: every nonzero `f ∈ evalRM2 Fq m`
has weight at least `(q - 2) * q^(m - 1)`. -/
lemma evalRM2_min_weight_ge3 {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    (hq : 3 ≤ Fintype.card Fq) :
    ∀ m ≥ 1, ∀ f ∈ evalRM2 Fq m, f ≠ 0 →
      (Fintype.card Fq - 2) * (Fintype.card Fq) ^ (m - 1) ≤
        (Finset.univ.filter fun x : Fin m → Fq => f x ≠ 0).card := by
  intro m hm
  induction m with
  | zero => omega
  | succ n ih =>
    intro f hf hne
    obtain ⟨c, a, b, hfab⟩ := mem_evalRM2_iff.mp hf
    by_cases hn0 : n = 0
    · subst hn0
      -- `m = 1`: univariate degree `≤ 2` polynomial `b 0 0 * t^2 + a 0 * t + c`.
      have hcard_eq : (Finset.univ.filter fun x : Fin 1 → Fq => f x ≠ 0).card =
          (Finset.univ.filter fun t : Fq => b 0 0 * t ^ 2 + a 0 * t + c ≠ 0).card := by
        refine Finset.card_bij (fun x _ => x 0)
          (fun x hx => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            have hfx := hfab x; simp [Fin.sum_univ_one] at hfx
            convert hx using 1; rw [hfx]; ring)
          (fun x y _ _ h => funext fun i => by fin_cases i; exact h)
          (fun t ht => ⟨fun _ => t, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
            have hfx := hfab (fun _ => t); simp [Fin.sum_univ_one] at hfx
            rw [hfx]; convert ht using 1; ring, rfl⟩)
      rw [hcard_eq, Nat.sub_self, pow_zero, mul_one]
      by_cases hb0 : b 0 0 ≠ 0
      · exact quadratic_roots_le_two (b 0 0) (a 0) c hb0
      · push_neg at hb0
        have hf1 : f ∈ evalRM1 Fq 1 := by
          rw [mem_evalRM1_iff]; refine ⟨c, a, fun x => ?_⟩
          rw [hfab x]; simp [Fin.sum_univ_one, hb0]
        have h1 := evalRM1_min_weight (le_refl 1) hf1 hne
        rw [hcard_eq, Nat.sub_self, pow_zero, mul_one] at h1
        omega
    · have hn1 : 1 ≤ n := by omega
      -- Split `f(x', t) = c2 * t^2 + h(x') * t + g(x')`!
      let c2 : Fq := b (Fin.last n) (Fin.last n)
      let h : (Fin n → Fq) → Fq := fun x' =>
        a (Fin.last n) + ∑ i : Fin n, (b i.castSucc (Fin.last n) + b (Fin.last n) i.castSucc) * x' i
      let g : (Fin n → Fq) → Fq := fun x' =>
        c + ∑ i : Fin n, a i.castSucc * x' i + ∑ i : Fin n, ∑ j : Fin n, b i.castSucc j.castSucc * (x' i * x' j)
      have hsplit : ∀ (x' : Fin n → Fq) (t : Fq), f (Fin.snoc x' t) = c2 * t ^ 2 + h x' * t + g x' := by
        intro x' t
        rw [hfab (Fin.snoc x' t)]
        simp_rw [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
        simp only [c2, h, g, Finset.sum_add_distrib]
        have hsum1 : ∑ i : Fin n, (b i.castSucc (Fin.last n) + b (Fin.last n) i.castSucc) * x' i * t =
            ∑ i : Fin n, b i.castSucc (Fin.last n) * (x' i * t) +
            ∑ i : Fin n, b (Fin.last n) i.castSucc * (t * x' i) := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [add_mul, Finset.sum_mul, hsum1]
        ring
      have hh_mem : h ∈ evalRM1 Fq n :=
        mem_evalRM1_iff.mpr ⟨a (Fin.last n), fun i => b i.castSucc (Fin.last n) + b (Fin.last n) i.castSucc, fun _ => rfl⟩
      have hg_mem : g ∈ evalRM2 Fq n :=
        mem_evalRM2_iff.mpr ⟨c, fun i => a i.castSucc, fun i j => b i.castSucc j.castSucc, fun _ => rfl⟩
      have hcount : (Finset.univ.filter fun x : Fin (n + 1) → Fq => f x ≠ 0).card =
          ∑ x' : Fin n → Fq, (Finset.univ.filter fun t : Fq => f (Fin.snoc x' t) ≠ 0).card := by
        let e : (Fin (n + 1) → Fq) ≃ (Fin n → Fq) × Fq :=
          { toFun := fun x => (Fin.init x, x (Fin.last n))
            invFun := fun p => Fin.snoc p.1 p.2
            left_inv := fun x => Fin.snoc_init_self x
            right_inv := fun p => Prod.ext (by simp) (by simp) }
        have h1 : (Finset.univ.filter fun x : Fin (n + 1) → Fq => f x ≠ 0).card =
            (Finset.univ.filter fun p : (Fin n → Fq) × Fq => f (Fin.snoc p.1 p.2) ≠ 0).card :=
          Finset.card_bij (fun x _ => e x)
            (fun x hx => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, e, Equiv.coe_fn_mk]
              rw [Fin.snoc_init_self]; exact (Finset.mem_filter.mp hx).2)
            (fun _ _ _ _ h => e.injective h)
            (fun p hp => ⟨e.symm p, by simp [e, (Finset.mem_filter.mp hp).2], e.apply_symm_apply p⟩)
        rw [h1, Finset.card_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x' _ => by rw [Finset.card_filter]
      rw [hcount]
      simp only [Nat.add_sub_cancel]
      by_cases hc2 : c2 ≠ 0
      · have hfib : ∀ x' : Fin n → Fq,
            Fintype.card Fq - 2 ≤ (Finset.univ.filter fun t : Fq => f (Fin.snoc x' t) ≠ 0).card := fun x' => by
          simp_rw [hsplit x']; exact quadratic_roots_le_two c2 (h x') (g x') hc2
        calc (Fintype.card Fq - 2) * (Fintype.card Fq) ^ n
            = ∑ _x' : Fin n → Fq, (Fintype.card Fq - 2) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul, mul_comm]
          _ ≤ ∑ x' : Fin n → Fq, (Finset.univ.filter fun t : Fq => f (Fin.snoc x' t) ≠ 0).card :=
              Finset.sum_le_sum fun x' _ => hfib x'
      · push_neg at hc2
        by_cases hh0 : h = 0
        · have hg_ne : g ≠ 0 := by
            intro hg0; apply hne; ext x
            rw [← Fin.snoc_init_self x, hsplit, hc2, hh0, hg0]; simp
          have hg_wt := ih hn1 g hg_mem hg_ne
          have hfib : ∀ x' : Fin n → Fq, g x' ≠ 0 →
              (Finset.univ.filter fun t : Fq => f (Fin.snoc x' t) ≠ 0).card = Fintype.card Fq := fun x' hgx => by
            have hall : (Finset.univ.filter fun t : Fq => f (Fin.snoc x' t) ≠ 0) = Finset.univ := by
              ext t; simp [hsplit, hc2, hh0, hgx]
            rw [hall, Finset.card_univ]
          calc (Fintype.card Fq - 2) * (Fintype.card Fq) ^ n
              = Fintype.card Fq * ((Fintype.card Fq - 2) * (Fintype.card Fq) ^ (n - 1)) := by
                have : (Fintype.card Fq) ^ n = Fintype.card Fq * (Fintype.card Fq) ^ (n - 1) := by
                  rw [← pow_succ', Nat.sub_add_cancel hn1]
                rw [this]; ring
            _ ≤ Fintype.card Fq * (Finset.univ.filter fun x' : Fin n → Fq => g x' ≠ 0).card :=
                Nat.mul_le_mul_left _ hg_wt
            _ = ∑ x' ∈ Finset.univ.filter fun x' : Fin n → Fq => g x' ≠ 0,
                  (Finset.univ.filter fun t : Fq => f (Fin.snoc x' t) ≠ 0).card := by
                rw [Finset.sum_congr rfl fun x' hx' => hfib x' (Finset.mem_filter.mp hx').2,
                    Finset.sum_const, smul_eq_mul, mul_comm]
            _ ≤ ∑ x' : Fin n → Fq, (Finset.univ.filter fun t : Fq => f (Fin.snoc x' t) ≠ 0).card :=
                Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        · have hh_wt := evalRM1_min_weight hn1 hh_mem hh0
          have hfib : ∀ x' : Fin n → Fq, h x' ≠ 0 →
              (Finset.univ.filter fun t : Fq => f (Fin.snoc x' t) ≠ 0).card = Fintype.card Fq - 1 := fun x' hhx => by
            have hflt : (Finset.univ.filter fun t : Fq => f (Fin.snoc x' t) ≠ 0) =
                Finset.univ.erase (-(h x')⁻¹ * g x') := by
              ext t
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true,
                hsplit, hc2, zero_mul, zero_add]
              constructor
              · intro hne0 heq; apply hne0; rw [heq]; field_simp [hhx]; ring
              · intro hne' h0; apply hne'
                have : h x' * t = -g x' := eq_neg_of_add_eq_zero_left h0
                calc t = (h x')⁻¹ * (h x' * t) := by field_simp [hhx]
                  _ = -(h x')⁻¹ * g x' := by rw [this]; ring
            rw [hflt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
          have hq_ineq : (Fintype.card Fq - 2) * Fintype.card Fq ≤ (Fintype.card Fq - 1) * (Fintype.card Fq - 1) := by
            zify [show 2 ≤ Fintype.card Fq by omega, show 1 ≤ Fintype.card Fq by omega]; nlinarith
          calc (Fintype.card Fq - 2) * (Fintype.card Fq) ^ n
              = ((Fintype.card Fq - 2) * Fintype.card Fq) * (Fintype.card Fq) ^ (n - 1) := by
                have : (Fintype.card Fq) ^ n = Fintype.card Fq * (Fintype.card Fq) ^ (n - 1) := by
                  rw [← pow_succ', Nat.sub_add_cancel hn1]
                rw [this]; ring
            _ ≤ ((Fintype.card Fq - 1) * (Fintype.card Fq - 1)) * (Fintype.card Fq) ^ (n - 1) :=
                Nat.mul_le_mul_right _ hq_ineq
            _ = (Fintype.card Fq - 1) * ((Fintype.card Fq - 1) * (Fintype.card Fq) ^ (n - 1)) := by ring
            _ ≤ (Fintype.card Fq - 1) * (Finset.univ.filter fun x' : Fin n → Fq => h x' ≠ 0).card :=
                Nat.mul_le_mul_left _ hh_wt
            _ = ∑ x' ∈ Finset.univ.filter fun x' : Fin n → Fq => h x' ≠ 0,
                  (Finset.univ.filter fun t : Fq => f (Fin.snoc x' t) ≠ 0).card := by
                rw [Finset.sum_congr rfl fun x' hx' => hfib x' (Finset.mem_filter.mp hx').2,
                    Finset.sum_const, smul_eq_mul, mul_comm]
            _ ≤ ∑ x' : Fin n → Fq, (Finset.univ.filter fun t : Fq => f (Fin.snoc x' t) ≠ 0).card :=
                Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

/-- **Theorem 3(a)**: All-field unbounded separation `P_bin ⊂neq R_lin` via `RM_q(2, m)`.
For any finite field `Fq` and `m ≥ 1` (`m ≥ 3` if `q = 2`; `m ≥ 2` if `q = 3`), any VLSA instance
whose `ker F` equals `RM_q(2, m)` (via `e : Fin K ≃ (Fin m → Fq)`) and `G c = ∑_{x ∈ S} c(x)` for
`S = {0, e_1, …, e_m}` satisfies `R_Z^* = R_{Z,lin}^* = 1/(m+1)` while
`R_{Z,bin}^* ≥ 1/4` (`q = 2`) or `1 - 2/q` (`q ≥ 3`). -/
theorem thm_binary_benchmarks_a {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    {M K m : ℕ} (inst : VLSAInstance Fq M 1 K)
    (e : Fin K ≃ (Fin m → Fq))
    (hm : 1 ≤ m)
    (hker : ∀ c : Fin K → Fq, inst.F.mulVec c = 0 ↔ (c ∘ e.symm) ∈ evalRM2 Fq m)
    (hG : ∀ c : Fin K → Fq, inst.G.mulVec c 0 =
      c (e.symm 0) + ∑ i : Fin m, c (e.symm (Pi.single i 1))) :
    (fun _ => 1 / ((m : ℝ) + 1)) ∈ inst.R_lin_single (m+1) ∧
    R_Z_star inst = 1 / ((m : ℝ) + 1) ∧
    R_Z_lin_star inst = 1 / ((m : ℝ) + 1) ∧
    ((Fintype.card Fq = 2 ∧ 3 ≤ m) → (1 : ℝ) / 4 ≤ inst.R_Z_bin_star) ∧
    ((3 ≤ Fintype.card Fq ∧ (Fintype.card Fq = 3 → 2 ≤ m)) →
      1 - 2 / (Fintype.card Fq : ℝ) ≤ inst.R_Z_bin_star) := by
  have hK_eq : K = (Fintype.card Fq) ^ m := by
    have := Fintype.card_congr e
    simpa [Fintype.card_fin, Fintype.card_fun] using this
  have hK_pos : 0 < K := by rw [hK_eq]; exact pow_pos Fintype.card_pos m
  -- 1. Construct the `L = m + 1` rank-1 pencil `A(x) = v(x) v(x)ᵀ` with `B = V Vᵀ` (`det B = 1`).
  let v : (Fin m → Fq) → Fin (m + 1) → Fq := fun x => Fin.cons 1 x
  let Spts : Fin (m + 1) → (Fin m → Fq) := Fin.cases 0 (fun i => Pi.single i 1)
  -- `V` has column `j` equal to `v (Spts j)`. It is upper triangular with `1`s on the diagonal!
  let V : Matrix (Fin (m + 1)) (Fin (m + 1)) Fq := Matrix.of fun i j => v (Spts j) i
  have hV_upper : V.BlockTriangular id := by
    intro i j hij
    change j < i at hij
    refine Fin.cases (by intro hij; exact absurd hij (Fin.not_lt_zero j)) (fun i' hij => ?_) i hij
    refine Fin.cases (by intro _; simp [V, v, Spts]) (fun j' hij => ?_) j hij
    simp only [V, Matrix.of_apply, v, Spts, Fin.cases_succ, Fin.cons_succ]
    have hne : i' ≠ j' := fun h => by subst h; exact lt_irrefl _ hij
    exact Pi.single_eq_of_ne hne 1
  have hV_diag : ∀ i : Fin (m + 1), V i i = 1 := fun i => by
    refine Fin.cases (by simp [V, v, Spts]) (fun i' => ?_) i
    simp [V, v, Spts]
  have hdetV : V.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hV_upper]
    exact Finset.prod_eq_one fun i _ => hV_diag i
  let B : Matrix (Fin (m + 1)) (Fin (m + 1)) Fq := V * Vᵀ
  have hdetB : B.det = 1 := by simp [B, Matrix.det_mul, Matrix.det_transpose, hdetV]
  have hB_inv : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B (by rw [hdetB]; exact isUnit_one)
  have hB_eq : B = ∑ j : Fin (m + 1), Matrix.vecMulVec (v (Spts j)) (v (Spts j)) := by
    ext r c
    simp only [B, Matrix.mul_apply, Matrix.transpose_apply, V, Matrix.of_apply,
      Matrix.sum_apply, Matrix.vecMulVec_apply]
  -- Define the linear section `s` at `L = m + 1`: `s_k(u) = (v(e k) v(e k)ᵀ * B⁻¹) *ᵥ (u 0)`.
  let s : DetSection inst (m + 1) :=
    { hL := Nat.succ_pos m
      toFun := fun u k j =>
        ((Matrix.vecMulVec (v (e k)) (v (e k)) * B⁻¹).mulVec (u 0)) j
      ker_F := fun u => by
        ext i j
        -- Each coordinate `(i, j)` of `F * s(u)` is `F.mulVec (fun k => s(u) k j) i`.
        change (inst.F.mulVec (fun k => ((Matrix.vecMulVec (v (e k)) (v (e k)) * B⁻¹).mulVec (u 0)) j)) i = 0
        have hmem : (fun k => ((Matrix.vecMulVec (v (e k)) (v (e k)) * B⁻¹).mulVec (u 0)) j) ∘ e.symm ∈ evalRM2 Fq m := by
          -- Express `((v(x) v(x)ᵀ * B⁻¹) *ᵥ w) j = v(x) j * (∑ r, v(x) r * (B⁻¹ *ᵥ w) r)`, which is degree `≤ 2`!
          let w : Fin (m + 1) → Fq := B⁻¹.mulVec (u 0)
          have hform : ∀ x : Fin m → Fq,
              ((Matrix.vecMulVec (v x) (v x) * B⁻¹).mulVec (u 0)) j =
              v x j * ∑ r : Fin (m + 1), v x r * w r := fun x => by
            simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.vecMulVec_apply, w]
            calc ∑ l : Fin (m + 1), (∑ r : Fin (m + 1), v x j * v x r * B⁻¹ r l) * u 0 l
                = ∑ r : Fin (m + 1), ∑ l : Fin (m + 1), v x j * (v x r * (B⁻¹ r l * u 0 l)) := by
                  simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun l _ => by ring
              _ = v x j * ∑ r : Fin (m + 1), v x r * ∑ l : Fin (m + 1), B⁻¹ r l * u 0 l := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by
                    rw [Finset.mul_sum, Finset.mul_sum]
          have hfun_eq : (fun k => ((Matrix.vecMulVec (v (e k)) (v (e k)) * B⁻¹).mulVec (u 0)) j) ∘ e.symm =
              ∑ r : Fin (m + 1), w r • (fun x : Fin m → Fq => v x j * v x r) := by
            ext x; simp only [Function.comp_apply, e.apply_symm_apply, hform x, Finset.sum_apply,
              Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => by ring
          rw [hfun_eq]
          refine Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ (w r) ?_
          -- `fun x => v x j * v x r ∈ evalRM2 Fq m`!
          refine Fin.cases ?_ (fun j' => ?_) j <;> refine Fin.cases ?_ (fun r' => ?_) r
          · simp only [v, Fin.cons_zero, mul_one]; exact Submodule.subset_span (Or.inl (Or.inl rfl))
          · simp only [v, Fin.cons_zero, Fin.cons_succ, one_mul]; exact Submodule.subset_span (Or.inl (Or.inr ⟨r', rfl⟩))
          · simp only [v, Fin.cons_zero, Fin.cons_succ, mul_one]; exact Submodule.subset_span (Or.inl (Or.inr ⟨j', rfl⟩))
          · simp only [v, Fin.cons_succ]; exact Submodule.subset_span (Or.inr ⟨(j', r'), rfl⟩)
        exact congrFun ((hker _).mpr hmem) i
      sec_G := fun u => by
        ext i j; fin_cases i
        change (inst.G.mulVec (fun k => ((Matrix.vecMulVec (v (e k)) (v (e k)) * B⁻¹).mulVec (u 0)) j)) 0 = u 0 j
        rw [hG]
        simp only [e.apply_symm_apply]
        have hsum : ((Matrix.vecMulVec (v 0) (v 0) * B⁻¹).mulVec (u 0)) j +
            ∑ r : Fin m, ((Matrix.vecMulVec (v (Pi.single r 1)) (v (Pi.single r 1)) * B⁻¹).mulVec (u 0)) j =
            ((∑ idx : Fin (m + 1), Matrix.vecMulVec (v (Spts idx)) (v (Spts idx))) * B⁻¹).mulVec (u 0) j := by
          rw [Finset.sum_mul, Matrix.sum_mulVec, Finset.sum_apply, Fin.sum_univ_succ]
          rfl
        rw [hsum, ← hB_eq, hB_inv, Matrix.one_mulVec] }
  have hslin : s.IsLinear := by
    constructor
    · intro u1 u2; ext k j
      change ((Matrix.vecMulVec (v (e k)) (v (e k)) * B⁻¹).mulVec (u1 0 + u2 0)) j = _
      rw [Matrix.mulVec_add]; rfl
    · intro c u; ext k j
      change ((Matrix.vecMulVec (v (e k)) (v (e k)) * B⁻¹).mulVec (c • u 0)) j = _
      rw [Matrix.mulVec_smul]; rfl
  -- Rank of each coordinate map `u ↦ s(u) k` is `≤ 1` (it factors through `u ↦ v(e k) ⬝ (B⁻¹ *ᵥ u 0)`).
  have hs_rate : ∀ k : Fin K, s.coordEntropyVec k ≤ 1 / ((m : ℝ) + 1) := fun k => by
    -- Image of `u ↦ s.toFun u k` has cardinality `≤ Fintype.card Fq`!
    let φ : Fq → (Fin (m + 1) → Fq) := fun α j => v (e k) j * α
    let ψ : Matrix (Fin 1) (Fin (m + 1)) Fq → Fq := fun u =>
      ∑ r : Fin (m + 1), v (e k) r * (B⁻¹.mulVec (u 0)) r
    have hfac : ∀ u, s.toFun u k = φ (ψ u) := fun u => by
      ext j
      simp only [s, φ, ψ, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.vecMulVec_apply]
      calc ∑ l : Fin (m + 1), (∑ r : Fin (m + 1), v (e k) j * v (e k) r * B⁻¹ r l) * u 0 l
          = ∑ r : Fin (m + 1), ∑ l : Fin (m + 1), v (e k) j * (v (e k) r * (B⁻¹ r l * u 0 l)) := by
            simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun l _ => by ring
        _ = v (e k) j * ∑ r : Fin (m + 1), v (e k) r * ∑ l : Fin (m + 1), B⁻¹ r l * u 0 l := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by
              rw [Finset.mul_sum, Finset.mul_sum]
    have hHq_le : Hq (Fintype.card Fq) (ProbDist.uniform (α := Matrix (Fin 1) (Fin (m + 1)) Fq))
        (fun u => s.toFun u k) ≤ 1 := by
      have h1 : Hq (Fintype.card Fq) (ProbDist.uniform (α := Matrix (Fin 1) (Fin (m + 1)) Fq))
          (fun u => s.toFun u k) =
          Hq (Fintype.card Fq) (ProbDist.uniform (α := Matrix (Fin 1) (Fin (m + 1)) Fq))
          (fun u => φ (ψ u)) := by congr 1; exact funext hfac
      rw [h1]
      calc Hq (Fintype.card Fq) (ProbDist.uniform (α := Matrix (Fin 1) (Fin (m + 1)) Fq)) (φ ∘ ψ)
          ≤ Hq (Fintype.card Fq) (ProbDist.uniform (α := Matrix (Fin 1) (Fin (m + 1)) Fq)) ψ := by
            unfold Hq; exact div_le_div_of_nonneg_right (H2_map_le _ ψ φ)
              (le_of_lt (log2_pos_of_two_le Fintype.one_lt_card))
        _ ≤ 1 := by
            unfold Hq
            have hle := H2_le_log2_card (ProbDist.uniform (α := Matrix (Fin 1) (Fin (m + 1)) Fq)) ψ
            exact (div_le_one (log2_pos_of_two_le Fintype.one_lt_card)).mpr hle
    simp only [DetSection.coordEntropyVec, Nat.cast_add, Nat.cast_one]
    exact div_le_div_of_nonneg_right hHq_le (by positivity)
  -- 2. Cut lower bound on `S_fin = image (e.symm ∘ Spts) univ` (`|S_fin| = m + 1`, `rho S_finᶜ = 0`).
  have hSpts_inj : Function.Injective Spts := by
    intro a b hab
    refine Fin.cases (fun b hab => ?_) (fun a' b hab => ?_) a b hab
    · refine Fin.cases (fun _ => rfl) (fun b' hab => ?_) b hab
      simp only [Spts, Fin.cases_zero, Fin.cases_succ] at hab
      have := congrFun hab b'; simp at this
    · refine Fin.cases (fun hab => ?_) (fun b' hab => ?_) b hab
      · simp only [Spts, Fin.cases_zero, Fin.cases_succ] at hab
        have := congrFun hab a'; simp at this
      · simp only [Spts, Fin.cases_succ] at hab
        congr 1
        by_contra hne
        have := congrFun hab a'; simp [Pi.single_eq_of_ne hne] at this
  let S_fin : Finset (Fin K) := Finset.univ.image (fun j : Fin (m + 1) => e.symm (Spts j))
  have hS_card : S_fin.card = m + 1 := by
    rw [Finset.card_image_of_injective Finset.univ (f := fun j : Fin (m + 1) => e.symm (Spts j))
      (fun a b h => hSpts_inj (e.symm.injective h))]; simp
  have hrho_Sc : inst.rho S_finᶜ = 0 := by
    rw [rho_eq_finrank_range_G_kerF]
    rw [Submodule.finrank_eq_zero]
    rw [Submodule.eq_bot_iff]
    rintro y ⟨⟨x, hx⟩, rfl⟩
    ext i; fin_cases i
    simp only [LinearMap.domRestrict_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      Matrix.submatrix_apply, id_eq, Pi.zero_apply]
    -- Extend `x` by `0` on `S_fin`; `G` only depends on `S_fin`, so `G x = 0`!
    let c : Fin K → Fq := fun k => if hk : k ∈ S_finᶜ then x ⟨k, hk⟩ else 0
    have hc_G : inst.G.mulVec c 0 = 0 := by
      rw [hG]
      have h0 : c (e.symm 0) = 0 := dif_neg (by
        simp only [Finset.mem_compl, not_not]
        exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩)
      have hi : ∀ r : Fin m, c (e.symm (Pi.single r 1)) = 0 := fun r => dif_neg (by
        simp only [Finset.mem_compl, not_not]
        exact Finset.mem_image.mpr ⟨r.succ, Finset.mem_univ _, rfl⟩)
      simp [h0, hi]
    rw [← hc_G]
    simp only [Matrix.mulVec, dotProduct]
    symm
    calc ∑ k : Fin K, inst.G 0 k * c k
        = ∑ k ∈ S_finᶜ, inst.G 0 k * c k :=
          (Finset.sum_subset (Finset.subset_univ _) fun k _ hk => by
            have : c k = 0 := dif_neg hk; rw [this, mul_zero]).symm
      _ = ∑ k : {k : Fin K // k ∈ S_finᶜ}, inst.G 0 k.1 * x k := by
          refine Finset.sum_bij (fun k hk => (⟨k, hk⟩ : {k : Fin K // k ∈ S_finᶜ}))
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun k _ => ⟨k.1, k.2, rfl⟩)
            (fun k hk => by have : c k = x ⟨k, hk⟩ := dif_pos hk; rw [this])
  have hRZ_ge : 1 / ((m : ℝ) + 1) ≤ R_Z_star inst := by
    have := R_Z_star_ge_inv_card_of_cut inst S_fin (by omega) hrho_Sc
    rwa [hS_card, Nat.cast_add, Nat.cast_one] at this
  have hRZ_le_lin : R_Z_star inst ≤ R_Z_lin_star inst := by
    have hbdd : BddBelow {r : ℝ | (fun _ => r) ∈ inst.R_ind} :=
      ⟨0, fun r hr => (prop_foundations_b inst hr).1 ⟨0, hK_pos⟩⟩
    have hne : ({r : ℝ | (fun _ => r) ∈ inst.R_lin}).Nonempty :=
      ⟨1 / ((m : ℝ) + 1), subset_closure (Set.mem_iUnion.mpr ⟨m + 1, s.coordEntropyVec, ⟨s, hslin, rfl⟩, hs_rate⟩)⟩
    exact csInf_le_csInf hbdd hne fun r hr => R_lin_subset_R_ind inst hr
  have hRZlin_le : R_Z_lin_star inst ≤ 1 / ((m : ℝ) + 1) := by
    have hmem : (fun _ => 1 / ((m : ℝ) + 1)) ∈ inst.R_lin :=
      subset_closure (Set.mem_iUnion.mpr ⟨m + 1, s.coordEntropyVec, ⟨s, hslin, rfl⟩, hs_rate⟩)
    have hbdd : BddBelow {r : ℝ | (fun _ => r) ∈ inst.R_lin} :=
      ⟨0, fun r hr => (prop_foundations_b inst (R_lin_subset_R_ind inst hr)).1 ⟨0, hK_pos⟩⟩
    exact csInf_le hbdd hmem
  refine ⟨⟨s.coordEntropyVec, ⟨s, hslin, rfl⟩, hs_rate⟩, le_antisymm (le_trans hRZ_le_lin hRZlin_le) hRZ_ge,
          le_antisymm hRZlin_le (le_trans hRZ_ge hRZ_le_lin), ?_, ?_⟩
  · rintro ⟨hq2, hm3⟩
    have hmin : ∀ I : Finset (Fin K), inst.rho I = 1 → 2 ^ (m - 2) ≤ I.card := fun I hI => by
      obtain ⟨c, hcF, hcG, hcsupp⟩ := exists_codeword_supp_subset_of_rho_eq_one inst I hI
      have hne : (c ∘ e.symm) ≠ 0 := by
        intro h0
        have hc0 : c = 0 := funext fun k => by
          have := congrFun h0 (e k); simpa using this
        rw [hc0, Matrix.mulVec_zero] at hcG; exact zero_ne_one hcG
      have hwt := evalRM2_min_weight_binary hq2 m (by omega) _ ((hker c).mp hcF) hne
      have hle : (Finset.univ.filter fun x : Fin m → Fq => (c ∘ e.symm) x ≠ 0).card ≤ I.card := by
        have hsub : (Finset.univ.filter fun k : Fin K => c k ≠ 0) ⊆ I :=
          fun k hk => hcsupp k (Finset.mem_filter.mp hk).2
        have hbij : (Finset.univ.filter fun x : Fin m → Fq => (c ∘ e.symm) x ≠ 0).card =
            (Finset.univ.filter fun k : Fin K => c k ≠ 0).card :=
          Finset.card_bij (fun x _ => e.symm x)
            (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
            (fun _ _ _ _ h => e.symm.injective h)
            (fun k hk => ⟨e k, by simp [(Finset.mem_filter.mp hk).2], e.symm_apply_apply k⟩)
        rw [hbij]; exact Finset.card_le_card hsub
      exact le_trans hwt hle
    have hbin := R_Z_bin_star_ge_of_min_support inst hK_pos (2 ^ (m - 2)) hmin
    have hrat : (1 : ℝ) / 4 = ((2 ^ (m - 2) : ℕ) : ℝ) / (K : ℝ) := by
      rw [hK_eq, hq2]
      push_cast
      have hpow : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - 2) * 4 := by
        calc (2 : ℝ) ^ m = (2 : ℝ) ^ ((m - 2) + 2) := congrArg ((2 : ℝ) ^ ·) (by omega)
          _ = (2 : ℝ) ^ (m - 2) * (2 : ℝ) ^ 2 := pow_add _ _ _
          _ = (2 : ℝ) ^ (m - 2) * 4 := by norm_num
      rw [hpow]
      have hpos : (2 : ℝ) ^ (m - 2) ≠ 0 := by positivity
      field_simp [hpos]
    rw [hrat]; exact hbin
  · rintro ⟨hq3, _⟩
    have hmin : ∀ I : Finset (Fin K), inst.rho I = 1 →
        (Fintype.card Fq - 2) * (Fintype.card Fq) ^ (m - 1) ≤ I.card := fun I hI => by
      obtain ⟨c, hcF, hcG, hcsupp⟩ := exists_codeword_supp_subset_of_rho_eq_one inst I hI
      have hne : (c ∘ e.symm) ≠ 0 := by
        intro h0
        have hc0 : c = 0 := funext fun k => by
          have := congrFun h0 (e k); simpa using this
        rw [hc0, Matrix.mulVec_zero] at hcG; exact zero_ne_one hcG
      have hwt := evalRM2_min_weight_ge3 hq3 m hm _ ((hker c).mp hcF) hne
      have hle : (Finset.univ.filter fun x : Fin m → Fq => (c ∘ e.symm) x ≠ 0).card ≤ I.card := by
        have hsub : (Finset.univ.filter fun k : Fin K => c k ≠ 0) ⊆ I :=
          fun k hk => hcsupp k (Finset.mem_filter.mp hk).2
        have hbij : (Finset.univ.filter fun x : Fin m → Fq => (c ∘ e.symm) x ≠ 0).card =
            (Finset.univ.filter fun k : Fin K => c k ≠ 0).card :=
          Finset.card_bij (fun x _ => e.symm x)
            (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
            (fun _ _ _ _ h => e.symm.injective h)
            (fun k hk => ⟨e k, by simp [(Finset.mem_filter.mp hk).2], e.symm_apply_apply k⟩)
        rw [hbij]; exact Finset.card_le_card hsub
      exact le_trans hwt hle
    have hbin := R_Z_bin_star_ge_of_min_support inst hK_pos
      ((Fintype.card Fq - 2) * (Fintype.card Fq) ^ (m - 1)) hmin
    have hrat : 1 - 2 / (Fintype.card Fq : ℝ) =
        (((Fintype.card Fq - 2) * (Fintype.card Fq) ^ (m - 1) : ℕ) : ℝ) / (K : ℝ) := by
      rw [hK_eq]
      have hqpos : (0 : ℝ) < (Fintype.card Fq : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsub_cast : ((Fintype.card Fq - 2 : ℕ) : ℝ) = (Fintype.card Fq : ℝ) - 2 :=
        Nat.cast_sub (by omega)
      rw [Nat.cast_mul, hsub_cast, Nat.cast_pow, Nat.cast_pow]
      have hpow : (Fintype.card Fq : ℝ) ^ m = (Fintype.card Fq : ℝ) ^ (m - 1) * (Fintype.card Fq : ℝ) := by
        calc (Fintype.card Fq : ℝ) ^ m = (Fintype.card Fq : ℝ) ^ ((m - 1) + 1) := congrArg ((Fintype.card Fq : ℝ) ^ ·) (by omega)
          _ = (Fintype.card Fq : ℝ) ^ (m - 1) * (Fintype.card Fq : ℝ) := by rw [pow_add, pow_one]
      rw [hpow]
      have hpow_ne : (Fintype.card Fq : ℝ) ^ (m - 1) ≠ 0 := by positivity
      field_simp [hqpos.ne', hpow_ne]
    rw [hrat]; exact hbin


end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry
