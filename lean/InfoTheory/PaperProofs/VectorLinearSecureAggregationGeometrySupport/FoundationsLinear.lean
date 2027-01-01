import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.Model
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Data.Fintype.Card

/-!
# Foundations (Linear Algebra): Proposition 1(d)–(e)

Proves the vector-linear matrix-pencil, primal-dual subspace, block-rank, and
pointwise binary-support covering characterizations of Proposition 1(d)–(e):
- Existence of an adapted basis `H = [H_1 | H_2]` of `ker F` (`exists_adaptedBasis`)
- Entropy of a linear map under uniform input equals `finrank (range) / L` (`linear_section_entropy_eq_rank`)
- Proposition 1(d): matrix-pencil characterization of `R_lin` and primal-dual subspace equivalences
- Proposition 1(e)(i): block-rank inequality
- Proposition 1(e)(ii): pointwise binary-support covering `ρ(I(y)) = N` and `1_{I(y)} ∈ P_bin`
-/

open scoped BigOperators Matrix
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry

section LinearHelpers

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]

/-- Cardinality of a finite-dimensional subspace `V` over `Fq` is `|Fq| ^ finrank V`. -/
lemma card_submodule_eq {V : Type*} [AddCommGroup V] [Module Fq V] [Fintype V]
    (S : Submodule Fq V) [Fintype S] :
    Fintype.card S = (Fintype.card Fq) ^ (Module.finrank Fq S) := by
  exact Module.card_eq_pow_finrank (K := Fq) (V := S)

/-- Under a uniform input `U ~ Unif(α)` on a finite vector space `α`, the `q`-ary entropy
of a linear map `f : α →ₗ[Fq] β` equals `Module.finrank Fq (LinearMap.range f)`. -/
lemma Hq_linearMap_uniform {α β : Type*} [AddCommGroup α] [Module Fq α] [Fintype α]
    [AddCommGroup β] [Module Fq β] [Fintype β]
    (f : α →ₗ[Fq] β) :
    Hq (Fintype.card Fq) (ProbDist.uniform (α := α)) f =
      (Module.finrank Fq (LinearMap.range f) : ℝ) := by
  classical
  have hq2 : 2 ≤ Fintype.card Fq := Fintype.one_lt_card
  have hlog_pos : 0 < log2 (Fintype.card Fq) := log2_pos_of_two_le hq2
  -- Each fiber over `y ∈ range f` has size `|ker f| = |α| / |range f|`
  let R := LinearMap.range f
  have hcard_R : (Fintype.card R : ℝ) = ((Fintype.card Fq : ℝ)) ^ (Module.finrank Fq R) := by
    exact_mod_cast card_submodule_eq (Fq := Fq) R
  have hcard_ker : Fintype.card (LinearMap.ker f) * Fintype.card R = Fintype.card α := by
    have h1 := Module.card_eq_pow_finrank (K := Fq) (V := LinearMap.ker f)
    have h2 := Module.card_eq_pow_finrank (K := Fq) (V := R)
    have h3 := Module.card_eq_pow_finrank (K := Fq) (V := α)
    rw [h1, h2, h3, ← pow_add]
    congr 1
    rw [add_comm]
    exact LinearMap.finrank_range_add_finrank_ker f
  have hfiber : ∀ b : β, ((ProbDist.uniform (α := α)).map f).pmf b =
      if b ∈ R then (1 : ℝ) / (Fintype.card R : ℝ) else 0 := by
    intro b
    simp only [ProbDist.map, ProbDist.uniform]
    by_cases hb : b ∈ R
    · simp only [hb, ↓reduceIte]
      obtain ⟨a0, rfl⟩ := hb
      have hfilt : (Finset.univ.filter fun a : α => f a = f a0).card =
          Fintype.card (LinearMap.ker f) := by
        refine Finset.card_bij (fun a ha => ⟨a - a0, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
          simp [LinearMap.mem_ker, ha]⟩) ?_ ?_ ?_
        · intro a ha
          exact Finset.mem_univ _
        · intro a1 _ a2 _ h
          have hsub : a1 - a0 = a2 - a0 := congrArg Subtype.val h
          exact sub_left_injective hsub
        · intro ⟨k, hk⟩ _
          refine ⟨k + a0, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_add,
              LinearMap.mem_ker.mp hk, zero_add]
          · ext; simp
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hfilt]
      have hcard_a : (Fintype.card α : ℝ) =
          (Fintype.card (LinearMap.ker f) : ℝ) * (Fintype.card R : ℝ) := by
        exact_mod_cast hcard_ker.symm
      have hker_ne : (Fintype.card (LinearMap.ker f) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hR_ne : (Fintype.card R : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      rw [hcard_a]
      field_simp [hker_ne, hR_ne]
    · simp only [hb, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro a _
      have hne : f a ≠ b := fun h => hb ⟨a, h⟩
      simp [hne]
  -- Compute `H2 = log2 |R|`
  have hH2 : H2 (ProbDist.uniform (α := α)) f = log2 (Fintype.card R) := by
    unfold H2 shannonEntropy
    simp_rw [hfiber]
    have hR_pos : (0 : ℝ) < Fintype.card R := Nat.cast_pos.mpr Fintype.card_pos
    have h1_pos : (0 : ℝ) < 1 / (Fintype.card R : ℝ) := div_pos one_pos hR_pos
    have hsum : ∑ b : β, negPLogP (if b ∈ R then 1 / (Fintype.card R : ℝ) else 0) =
        ∑ b : β, if b ∈ R then negPLogP (1 / (Fintype.card R : ℝ)) else 0 := by
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs <;> simp [negPLogP_zero]
    rw [hsum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hfilt_card : (Finset.univ.filter fun b : β => b ∈ R).card = Fintype.card R := by
      rw [Fintype.card_subtype]
    rw [hfilt_card]
    unfold negPLogP
    rw [if_neg (not_le.mpr h1_pos)]
    have hlog : log2 (1 / (Fintype.card R : ℝ)) = -log2 (Fintype.card R) := by
      unfold log2; rw [one_div, Real.log_inv, neg_div]
    rw [hlog]
    have hR_ne : (Fintype.card R : ℝ) ≠ 0 := ne_of_gt hR_pos
    field_simp [hR_ne]
  unfold Hq
  rw [hH2, hcard_R]
  have hlog_pow : log2 (((Fintype.card Fq : ℝ)) ^ (Module.finrank Fq R)) =
      (Module.finrank Fq R : ℝ) * log2 (Fintype.card Fq) := by
    unfold log2
    rw [Real.log_pow, mul_div_assoc]
  rw [hlog_pow, mul_div_cancel_right₀ _ (ne_of_gt hlog_pos)]

/-- Row-major vectorization `Matrix (Fin N) (Fin L) Fq ≃ₗ[Fq] (Fin N × Fin L → Fq)`. -/
def vecLinearEquiv (N L : ℕ) :
    Matrix (Fin N) (Fin L) Fq ≃ₗ[Fq] (Fin N × Fin L → Fq) where
  toFun U p := U p.1 p.2
  invFun v i j := v (i, j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation of a linear section `s` at coordinate `k` via a matrix
`M_k : Matrix (Fin L) (Fin N × Fin L) Fq`. -/
def sectionCoordMatrix {M N K L : ℕ} {inst : VLSAInstance Fq M N K}
    (s : DetSection inst L) (hs : s.IsLinear) (k : Fin K) :
    Matrix (Fin L) (Fin N × Fin L) Fq :=
  LinearMap.toMatrix' (R := Fq)
    ({ toFun := fun v => s.toFun ((vecLinearEquiv (Fq := Fq) N L).symm v) k
       map_add' := fun u v => by
         change s.toFun ((vecLinearEquiv (Fq := Fq) N L).symm u +
           (vecLinearEquiv (Fq := Fq) N L).symm v) k = _
         rw [hs.1]; rfl
       map_smul' := fun c u => by
         change s.toFun (c • (vecLinearEquiv (Fq := Fq) N L).symm u) k = _
         rw [hs.2]; rfl } : (Fin N × Fin L → Fq) →ₗ[Fq] (Fin L → Fq))

/-- For a linear section `s`, `s.coordEntropyVec k = (sectionCoordMatrix s hs k).rank / L`. -/
lemma linear_section_coordEntropy_eq_rank {M N K L : ℕ} {inst : VLSAInstance Fq M N K}
    (s : DetSection inst L) (hs : s.IsLinear) (k : Fin K) :
    s.coordEntropyVec k = ((sectionCoordMatrix s hs k).rank : ℝ) / (L : ℝ) := by
  unfold DetSection.coordEntropyVec
  congr 1
  let f : Matrix (Fin N) (Fin L) Fq →ₗ[Fq] (Fin L → Fq) :=
    { toFun := fun u => s.toFun u k
      map_add' := fun u v => by rw [hs.1]; rfl
      map_smul' := fun c u => by rw [hs.2]; rfl }
  have h1 : Hq (Fintype.card Fq) (ProbDist.uniform (α := Matrix (Fin N) (Fin L) Fq))
      (fun u => s.toFun u k) = (Module.finrank Fq (LinearMap.range f) : ℝ) :=
    Hq_linearMap_uniform f
  rw [h1]
  congr 1
  -- `rank (toMatrix' (f ∘ vecLinearEquiv.symm)) = finrank (range f)`
  unfold sectionCoordMatrix Matrix.rank
  have hlin : (LinearMap.toMatrix' (R := Fq)
      ({ toFun := fun v => s.toFun ((vecLinearEquiv (Fq := Fq) N L).symm v) k
         map_add' := fun u v => by
           change s.toFun ((vecLinearEquiv (Fq := Fq) N L).symm u +
             (vecLinearEquiv (Fq := Fq) N L).symm v) k = _
           rw [hs.1]; rfl
         map_smul' := fun c u => by
           change s.toFun (c • (vecLinearEquiv (Fq := Fq) N L).symm u) k = _
           rw [hs.2]; rfl } : (Fin N × Fin L → Fq) →ₗ[Fq] (Fin L → Fq))).mulVecLin =
      f.comp (vecLinearEquiv (Fq := Fq) N L).symm.toLinearMap := by
    let g : (Fin N × Fin L → Fq) →ₗ[Fq] (Fin L → Fq) :=
      f.comp (vecLinearEquiv (Fq := Fq) N L).symm.toLinearMap
    change (LinearMap.toMatrix' (R := Fq) g).mulVecLin = g
    exact Matrix.toLin'_toMatrix' g
  rw [hlin]
  have hrange : LinearMap.range (f.comp (vecLinearEquiv (Fq := Fq) N L).symm.toLinearMap) =
      LinearMap.range f := by
    ext y
    simp only [LinearMap.mem_range, LinearMap.comp_apply]
    constructor
    · rintro ⟨v, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨u, rfl⟩; exact ⟨vecLinearEquiv (Fq := Fq) N L u, by simp⟩
  rw [hrange]

end LinearHelpers

/-! ### 2. Adapted Basis `H = [H_1 | H_2]` -/

section AdaptedBasisConstruction

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]

/-- Any reduced VLSA instance `(F, G)` with `d = K - M - N` admits an adapted basis
`H = [H_1 | H_2]` of `ker F` with `G H_1 = I_N` and `G H_2 = 0`. -/
theorem exists_adaptedBasis {M N K : ℕ} (inst : VLSAInstance Fq M N K) :
    ∃ (H : AdaptedBasis inst inst.codim), True := by
  classical
  -- Linear maps `fF : (Fin K → Fq) →ₗ (Fin M → Fq)` and `fG : (Fin K → Fq) →ₗ (Fin N → Fq)`
  let fF := Matrix.mulVecLin inst.F
  let fG := Matrix.mulVecLin inst.G
  let fFG := Matrix.mulVecLin (stackMatrix inst.F inst.G)
  have hrank_F : Module.finrank Fq (LinearMap.range fF) = M := inst.rank_F
  have hrank_FG : Module.finrank Fq (LinearMap.range fFG) = M + N := inst.rank_FG
  -- `ker fFG = ker fF ⊓ ker fG`
  have hker_FG : LinearMap.ker fFG = LinearMap.ker fF ⊓ LinearMap.ker fG := by
    ext v
    simp only [LinearMap.mem_ker, Submodule.mem_inf, fFG, fF, fG, Matrix.mulVecLin_apply]
    constructor
    · intro h
      constructor
      · ext i; exact congrFun h (Sum.inl i)
      · ext j; exact congrFun h (Sum.inr j)
    · rintro ⟨h1, h2⟩
      ext (i | j)
      · exact congrFun h1 i
      · exact congrFun h2 j
  -- Dimensions by rank-nullity
  have hdim_kerF : Module.finrank Fq (LinearMap.ker fF) = K - M := by
    have h := LinearMap.finrank_range_add_finrank_ker fF
    rw [hrank_F, Module.finrank_fin_fun] at h
    omega
  have hdim_kerFG : Module.finrank Fq (LinearMap.ker fFG) = K - M - N := by
    have h := LinearMap.finrank_range_add_finrank_ker fFG
    rw [hrank_FG, Module.finrank_fin_fun] at h
    omega
  -- `fG` restricted to `ker fF` has kernel `ker fFG` and hence range dimension `N`, so surjective!
  let gRestr : LinearMap.ker fF →ₗ[Fq] (Fin N → Fq) := fG.domRestrict (LinearMap.ker fF)
  have hker_gRestr_dim : Module.finrank Fq (LinearMap.ker gRestr) = K - M - N := by
    have heq : LinearMap.ker gRestr =
        (LinearMap.ker fFG).comap (LinearMap.ker fF).subtype := by
      ext ⟨v, hv⟩
      simp [gRestr, hker_FG, hv]
    rw [heq]
    have hle : LinearMap.ker fFG ≤ LinearMap.ker fF := by rw [hker_FG]; exact inf_le_left
    have hmap := LinearEquiv.finrank_eq
      (Submodule.comapSubtypeEquivOfLe hle)
    rw [hmap, hdim_kerFG]
  have hMN_le_K : M + N ≤ K := by
    have h := LinearMap.finrank_range_add_finrank_ker fFG
    rw [hrank_FG, Module.finrank_fin_fun] at h
    omega
  have hrank_gRestr : Module.finrank Fq (LinearMap.range gRestr) = N := by
    have h := LinearMap.finrank_range_add_finrank_ker gRestr
    rw [hdim_kerF, hker_gRestr_dim] at h
    omega
  have hgRestr_surj : Function.Surjective gRestr := by
    rw [← LinearMap.range_eq_top]
    exact Submodule.eq_top_of_finrank_eq (by rw [hrank_gRestr, Module.finrank_fin_fun])
  -- Pick right inverse columns for `H1`
  choose h1_col hh1_col using fun j : Fin N => hgRestr_surj (Pi.single j (1 : Fq))
  let H1 : Matrix (Fin K) (Fin N) Fq := Matrix.of (fun k j => (h1_col j).1 k)
  -- Pick basis of `ker fFG` of size `d = K - M - N` for `H2`
  let bKerFG := Module.finBasisOfFinrankEq Fq (LinearMap.ker fFG) hdim_kerFG
  let H2 : Matrix (Fin K) (Fin inst.codim) Fq := Matrix.of (fun k j => (bKerFG j).1 k)
  have hFH1 : inst.F * H1 = 0 := by
    ext i j
    have hv : inst.F.mulVec (h1_col j).1 = 0 := (h1_col j).2
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, H1] using congrFun hv i
  have hFH2 : inst.F * H2 = 0 := by
    ext i j
    have hmem : (bKerFG j).1 ∈ LinearMap.ker fF ⊓ LinearMap.ker fG := by
      rw [← hker_FG]; exact (bKerFG j).2
    have hv' : inst.F.mulVec (bKerFG j).1 = 0 := hmem.1
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, H2] using congrFun hv' i
  have hGH1 : inst.G * H1 = 1 := by
    ext i j
    have hv : inst.G.mulVec (h1_col j).1 = Pi.single j 1 := hh1_col j
    have hval := congrFun hv i
    simp only [Pi.single_apply] at hval
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply, H1, eq_comm] using hval
  have hGH2 : inst.G * H2 = 0 := by
    ext i j
    have hmem : (bKerFG j).1 ∈ LinearMap.ker fF ⊓ LinearMap.ker fG := by
      rw [← hker_FG]; exact (bKerFG j).2
    have hv' : inst.G.mulVec (bKerFG j).1 = 0 := hmem.2
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, H2] using congrFun hv' i
  refine ⟨{
    H1 := H1
    H2 := H2
    FH1 := hFH1
    FH2 := hFH2
    GH1 := hGH1
    GH2 := hGH2
    spans_kerF := fun v hv => by
      let u := inst.G.mulVec v
      let v2 := v - H1.mulVec u
      have hv2_F : inst.F.mulVec v2 = 0 := by
        simp only [v2, Matrix.mulVec_sub, hv, Matrix.mulVec_mulVec, hFH1, Matrix.zero_mulVec,
          sub_zero]
      have hv2_G : inst.G.mulVec v2 = 0 := by
        simp only [v2, Matrix.mulVec_sub]
        rw [Matrix.mulVec_mulVec, hGH1, Matrix.one_mulVec]
        exact sub_self u
      have hv2_mem : v2 ∈ LinearMap.ker fFG := by
        rw [hker_FG]; exact ⟨hv2_F, hv2_G⟩
      let w : Fin inst.codim → Fq := bKerFG.repr ⟨v2, hv2_mem⟩
      refine ⟨u, w, ?_⟩
      have hsum : ∑ j : Fin inst.codim, w j • (bKerFG j).1 = v2 := by
        have h1 : (∑ j : Fin inst.codim, w j • bKerFG j : LinearMap.ker fFG) = ⟨v2, hv2_mem⟩ :=
          bKerFG.sum_repr ⟨v2, hv2_mem⟩
        have h2 := congrArg Subtype.val h1
        simpa only [Submodule.coe_sum, SetLike.val_smul] using h2
      have hH2w : H2.mulVec w = v2 := by
        ext k
        simp only [Matrix.mulVec, dotProduct, H2, Matrix.of_apply]
        have hk := congrFun hsum k
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hk
        rw [← hk]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [hH2w]
      simp [v2]
  }, trivial⟩

end AdaptedBasisConstruction

/-! ### 3. Proposition 1(d): Matrix-Pencil and Primal-Dual Subspace Characterizations -/

section Prop1d

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]

/-- The matrix-pencil characterization preserves each blocklength. -/
theorem single_pencil {M N K d : ℕ} (inst : VLSAInstance Fq M N K)
    (H : AdaptedBasis inst d) (L : ℕ) :
    inst.R_lin_single L = VLSAInstance.upwardHull
      {h | ∃ (_ : 0 < L) (A : Fin d → Matrix (Fin L) (Fin N × Fin L) Fq),
        ∀ k : Fin K, h k = ((pencilMatrix (H.H1 k) (H.H2 k) A).rank : ℝ) / (L : ℝ)} := by
  classical
  ext R
  simp only [VLSAInstance.R_lin_single, VLSAInstance.upwardHull, Set.mem_setOf_eq]
  constructor
  · rintro ⟨R', ⟨s, hs, rfl⟩, hle⟩
    -- Factor `s(U) = H1 * U + H2 * Ψ(U)` using `H.spans_kerF`
    have hPsi_exists : ∀ (u : Matrix (Fin N) (Fin L) Fq) (col : Fin L),
        ∃ w : Fin d → Fq, (fun k => s.toFun u k col) = H.H1.mulVec (fun i => u i col) + H.H2.mulVec w := by
      intro u col
      have hF0 : inst.F.mulVec (fun k => s.toFun u k col) = 0 := by
        ext i
        have := congrFun (congrFun (s.ker_F u) i) col
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
      obtain ⟨u', w, hw⟩ := H.spans_kerF (fun k => s.toFun u k col) hF0
      have hu' : u' = fun i => u i col := by
        have hG := congrArg (inst.G.mulVec) hw
        have hG1 : inst.G.mulVec (fun k => s.toFun u k col) = fun i => u i col := by
          ext i
          have := congrFun (congrFun (s.sec_G u) i) col
          simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
        rw [hG1, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
          H.GH1, H.GH2, Matrix.one_mulVec, Matrix.zero_mulVec, add_zero] at hG
        exact hG.symm
      exact ⟨w, hu' ▸ hw⟩
    -- Since `s` is linear, pick a linear `Ψ` via basis of `Matrix (Fin N) (Fin L) Fq`
    -- Specifically, define `A_j` by evaluating `w` on standard basis matrices `E_{i, col}`!
    let eMat : Fin N × Fin L → Matrix (Fin N) (Fin L) Fq := fun p =>
      Matrix.of (fun i j => if (i, j) = p then 1 else 0)
    choose wBasis hwBasis using fun (p : Fin N × Fin L) (col : Fin L) => hPsi_exists (eMat p) col
    let A : Fin d → Matrix (Fin L) (Fin N × Fin L) Fq :=
      fun j => Matrix.of (fun r p => wBasis p r j)
    refine ⟨s.coordEntropyVec, ⟨s.hL, A, fun k => ?_⟩, hle⟩
    rw [linear_section_coordEntropy_eq_rank s hs k]
    congr 2
    have hmat : sectionCoordMatrix s hs k = pencilMatrix (H.H1 k) (H.H2 k) A := by
      ext r p
      have hspec : (sectionCoordMatrix s hs k) r p = s.toFun (eMat p) k r := by
        unfold sectionCoordMatrix
        rw [LinearMap.toMatrix'_apply]
        have heq : (vecLinearEquiv (Fq := Fq) N L).symm (Pi.single p (1 : Fq)) = eMat p := by
          ext i j
          change (Pi.single p (1 : Fq) : Fin N × Fin L → Fq) (i, j) = _
          simp [eMat, Pi.single_apply]
        change s.toFun ((vecLinearEquiv (Fq := Fq) N L).symm (Pi.single p (1 : Fq))) k r = _
        rw [heq]
      rw [hspec]
      have hrow := congrFun (hwBasis p r) k
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, eMat, Matrix.of_apply] at hrow
      rw [hrow]
      unfold pencilMatrix
      simp only [Matrix.of_apply, A]
      congr 1
      · by_cases hr : r = p.2
        · subst hr
          rw [Finset.sum_eq_single p.1]
          · simp
          · intro i _ hne
            have hne' : (i, p.2) ≠ p := fun h => hne (congrArg Prod.fst h)
            simp [hne']
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [hr, ↓reduceIte]
          apply Finset.sum_eq_zero
          intro i _
          have hne' : (i, r) ≠ p := fun h => hr (congrArg Prod.snd h)
          simp [hne']
    rw [hmat]
  · rintro ⟨R', ⟨hL, A, hR'⟩, hle⟩
    -- Construct the linear section `s(U) = H1 * U + H2 * Ψ(U)` from `A`
    let Ψ : Matrix (Fin N) (Fin L) Fq → Matrix (Fin d) (Fin L) Fq :=
      fun U => Matrix.of (fun j r => ∑ p : Fin N × Fin L, A j r p * U p.1 p.2)
    let s : DetSection inst L :=
      { hL := hL
        toFun := fun U => H.H1 * U + H.H2 * Ψ U
        ker_F := fun U => by
          rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, H.FH1, H.FH2,
            Matrix.zero_mul, Matrix.zero_mul, add_zero]
        sec_G := fun U => by
          rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, H.GH1, H.GH2,
            Matrix.one_mul, Matrix.zero_mul, add_zero] }
    have hs : s.IsLinear := by
      constructor
      · intro U V
        have hΨ : Ψ (U + V) = Ψ U + Ψ V := by
          ext j r
          simp only [Ψ, Matrix.of_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
        simp [s, hΨ, Matrix.mul_add, add_add_add_comm]
      · intro c U
        have hΨ : Ψ (c • U) = c • Ψ U := by
          ext j r
          simp only [Ψ, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => by ring
        simp [s, hΨ, Matrix.mul_smul, smul_add]
    refine ⟨s.coordEntropyVec, ⟨s, hs, rfl⟩, fun k => ?_⟩
    have hmat : sectionCoordMatrix s hs k = pencilMatrix (H.H1 k) (H.H2 k) A := by
      ext r p
      unfold sectionCoordMatrix pencilMatrix
      rw [LinearMap.toMatrix'_apply]
      have hsymm : ∀ (i : Fin N) (j : Fin L),
          (vecLinearEquiv (Fq := Fq) N L).symm (Pi.single p (1 : Fq) : Fin N × Fin L → Fq) i j =
            if (i, j) = p then 1 else 0 := by
        intro i j
        change (Pi.single p (1 : Fq) : Fin N × Fin L → Fq) (i, j) = if (i, j) = p then 1 else 0
        simp [Pi.single_apply]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, s, Ψ, Matrix.add_apply, Matrix.mul_apply,
        Matrix.of_apply, hsymm]
      congr 1
      · by_cases hr : r = p.2
        · subst hr
          rw [Finset.sum_eq_single p.1]
          · simp
          · intro i _ hne
            have hne' : (i, p.2) ≠ p := fun h => hne (congrArg Prod.fst h)
            simp [hne']
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [hr, ↓reduceIte]
          apply Finset.sum_eq_zero
          intro i _
          have hne' : (i, r) ≠ p := fun h => hr (congrArg Prod.snd h)
          simp [hne']
      · refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        rw [Finset.sum_eq_single p]
        · simp
        · intro q _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
    have hRk : R' k = s.coordEntropyVec k := by
      rw [linear_section_coordEntropy_eq_rank s hs k, hmat, hR' k]
    linarith [hle k]

/-- **Proposition 1(d), Part 1 (Matrix-Pencil Characterization of `R_lin`):**
Given any adapted basis `H = [H_1 | H_2]` of `ker F`, `R_lin(F, G)` is the closure of the
upward hull of the rank-rate vectors `(rank(pencilMatrix (H.H1 k) (H.H2 k) A) / L)_{k=1}^K`
over all `L ≥ 1` and `A : Fin d → Matrix (Fin L) (Fin N × Fin L) Fq`. -/
theorem prop_foundations_d_pencil {M N K d : ℕ} (inst : VLSAInstance Fq M N K)
    (H : AdaptedBasis inst d) :
    inst.R_lin = closure (VLSAInstance.upwardHull
      {h | ∃ (L : ℕ) (_ : 0 < L) (A : Fin d → Matrix (Fin L) (Fin N × Fin L) Fq),
        ∀ k : Fin K, h k = ((pencilMatrix (H.H1 k) (H.H2 k) A).rank : ℝ) / (L : ℝ)}) := by
  classical
  unfold VLSAInstance.R_lin
  congr 1
  ext R
  simp only [Set.mem_iUnion, single_pencil inst H, VLSAInstance.upwardHull, Set.mem_setOf_eq]
  constructor
  · rintro ⟨L,x,⟨hL,A,ha⟩,hx⟩
    exact ⟨x,⟨L,hL,A,ha⟩,hx⟩
  · rintro ⟨x,⟨L,hL,A,ha⟩,hx⟩
    exact ⟨L,x,⟨hL,A,ha⟩,hx⟩

/-- Primal subspace condition (Eq. (5) of Proposition 1(d)):
`(G ⊗ I_L)((∏ V_k) ∩ (ker F ⊗ Fq^L)) = Fq^{N × L}`. -/
def PrimalSubspaceCond {M N K L : ℕ} (inst : VLSAInstance Fq M N K)
    (V : Fin K → Submodule Fq (Fin L → Fq)) : Prop :=
  ∀ U : Matrix (Fin N) (Fin L) Fq,
    ∃ X : Matrix (Fin K) (Fin L) Fq,
      (∀ k, X k ∈ V k) ∧ inst.F * X = 0 ∧ inst.G * X = U

/-- Dual subspace condition (Eq. (6) of Proposition 1(d)):
`(rowspan G ⊗ Fq^L) ∩ ((rowspan F ⊗ Fq^L) + (∏ W_k)) = {0}`. -/
def DualSubspaceCond {M N K L : ℕ} (inst : VLSAInstance Fq M N K)
    (W : Fin K → Submodule Fq (Fin L → Fq)) : Prop :=
  ∀ (u : Matrix (Fin N) (Fin L) Fq) (a : Matrix (Fin M) (Fin L) Fq)
    (z : Matrix (Fin K) (Fin L) Fq),
    (∀ k, z k ∈ W k) →
    inst.Gᵀ * u = inst.Fᵀ * a + z →
    u = 0

/-- Orthogonal complement of a subspace `V ⊆ (Fin L → Fq)` under the standard dot product. -/
def orthComp {L : ℕ} (V : Submodule Fq (Fin L → Fq)) : Submodule Fq (Fin L → Fq) where
  carrier := {w | ∀ v ∈ V, dotProduct v w = 0}
  add_mem' ha hb v hv := by rw [dotProduct_add, ha v hv, hb v hv, add_zero]
  zero_mem' v _ := dotProduct_zero v
  smul_mem' c w hw v hv := by rw [dotProduct_smul, hw v hv, smul_zero]

/-- Dimension of `orthComp V` equals `L - finrank V`. -/
lemma finrank_orthComp {L : ℕ} (V : Submodule Fq (Fin L → Fq)) :
    Module.finrank Fq (orthComp V) = L - Module.finrank Fq V := by
  classical
  -- `orthComp V` is the kernel of the restriction of the standard pairing `(Fin L → Fq) →ₗ Dual V`
  let φ : (Fin L → Fq) →ₗ[Fq] Module.Dual Fq V :=
    { toFun := fun w =>
        { toFun := fun v => dotProduct v.1 w
          map_add' := fun v1 v2 => add_dotProduct v1.1 v2.1 w
          map_smul' := fun c v => smul_dotProduct c v.1 w }
      map_add' := fun w1 w2 => by ext v; exact dotProduct_add v.1 w1 w2
      map_smul' := fun c w => by ext v; exact dotProduct_smul c v.1 w }
  have hker : LinearMap.ker φ = orthComp V := by
    ext w
    simp [φ, orthComp, LinearMap.ext_iff]
  -- `φ` is surjective because the standard dot product on `Fin L → Fq` is nondegenerate
  have hsurj : Function.Surjective φ := by
    intro ψ
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl V
    let proj := Submodule.linearProjOfIsCompl V C hC
    let ψ' : (Fin L → Fq) →ₗ[Fq] Fq := ψ.comp proj
    have hψ' : ∀ v : V, ψ' v.1 = ψ v := fun v =>
      congrArg ψ (Submodule.linearProjOfIsCompl_apply_left hC v)
    refine ⟨fun i => ψ' (Pi.single i 1), ?_⟩
    ext ⟨v, hv⟩
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
    have hv_eq : v = ∑ i : Fin L, v i • Pi.single i (1 : Fq) := by
      ext j; simp [Pi.single_apply]
    calc dotProduct v (fun i => ψ' (Pi.single i 1))
        = ∑ i : Fin L, v i * ψ' (Pi.single i 1) := rfl
      _ = ψ' (∑ i : Fin L, v i • Pi.single i 1) := by
          rw [map_sum]; refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
      _ = ψ' v := by rw [← hv_eq]
      _ = ψ ⟨v, hv⟩ := hψ' ⟨v, hv⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun, hker,
    Subspace.dual_finrank_eq] at hrn
  omega

/-- **Proposition 1(d), Part 2 (Primal-Dual Subspace Equivalence):**
For integers `r : Fin K → ℕ` with `r k ≤ L` and `L > 0`, the following are equivalent:
1. `(fun k => (r k : ℝ) / L) ∈ inst.R_lin_single L`
2. There exist primal subspaces `V_k ⊆ (Fin L → Fq)` with `finrank (V k) ≤ r k` satisfying `PrimalSubspaceCond inst V`
3. There exist dual subspaces `W_k ⊆ (Fin L → Fq)` with `finrank (W k) = L - r k` satisfying `DualSubspaceCond inst W`. -/
theorem prop_foundations_d_primal_dual {M N K L : ℕ} (inst : VLSAInstance Fq M N K)
    (hL : 0 < L) (r : Fin K → ℕ) (hr : ∀ k, r k ≤ L) :
    ((fun k => (r k : ℝ) / (L : ℝ)) ∈ inst.R_lin_single L ↔
      ∃ V : Fin K → Submodule Fq (Fin L → Fq),
        (∀ k, Module.finrank Fq (V k) ≤ r k) ∧ PrimalSubspaceCond inst V) ∧
    ((∃ V : Fin K → Submodule Fq (Fin L → Fq),
        (∀ k, Module.finrank Fq (V k) ≤ r k) ∧ PrimalSubspaceCond inst V) ↔
      ∃ W : Fin K → Submodule Fq (Fin L → Fq),
        (∀ k, Module.finrank Fq (W k) = L - r k) ∧ DualSubspaceCond inst W) := by
  classical
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  -- Helper: (1) ↔ (2)
  have h12 : (fun k => (r k : ℝ) / (L : ℝ)) ∈ inst.R_lin_single L ↔
      ∃ V : Fin K → Submodule Fq (Fin L → Fq),
        (∀ k, Module.finrank Fq (V k) ≤ r k) ∧ PrimalSubspaceCond inst V := by
    constructor
    · rintro ⟨h', ⟨s, hs, rfl⟩, hle⟩
      let f_k : Fin K → (Matrix (Fin N) (Fin L) Fq →ₗ[Fq] (Fin L → Fq)) := fun k =>
        { toFun := fun u => s.toFun u k
          map_add' := fun u v => by rw [hs.1]; rfl
          map_smul' := fun c u => by rw [hs.2]; rfl }
      refine ⟨fun k => LinearMap.range (f_k k), fun k => ?_, fun U => ⟨s.toFun U, fun k => ⟨U, rfl⟩, s.ker_F U, s.sec_G U⟩⟩
      have hrate := hle k
      have hq : s.coordEntropyVec k = (Module.finrank Fq (LinearMap.range (f_k k)) : ℝ) / (L : ℝ) := by
        change Hq (Fintype.card Fq) ProbDist.uniform (f_k k) / (L : ℝ) = _
        rw [Hq_linearMap_uniform (f_k k)]
      change s.coordEntropyVec k ≤ (r k : ℝ) / (L : ℝ) at hrate
      rw [hq, div_le_div_iff_of_pos_right hL_pos] at hrate
      exact_mod_cast hrate
    · rintro ⟨V, hVdim, hPrimal⟩
      -- Construct a linear right inverse `s : Fq^{N × L} → (∏ V_k) ∩ ker(F ⊗ I_L)` of `G ⊗ I_L`
      let eMat : Fin N × Fin L → Matrix (Fin N) (Fin L) Fq := fun p =>
        Matrix.of (fun i j => if (i, j) = p then 1 else 0)
      choose Xb hXbV hXbF hXbG using fun p : Fin N × Fin L => hPrimal (eMat p)
      let sFun : Matrix (Fin N) (Fin L) Fq → Matrix (Fin K) (Fin L) Fq :=
        fun U => ∑ p : Fin N × Fin L, U p.1 p.2 • Xb p
      have hU_decomp : ∀ U : Matrix (Fin N) (Fin L) Fq,
          U = ∑ p : Fin N × Fin L, U p.1 p.2 • eMat p := by
        intro U; ext i j
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, eMat, Matrix.of_apply]
        rw [Finset.sum_eq_single (i, j)]
        · simp
        · intro q _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      let s : DetSection inst L :=
        { hL := hL
          toFun := sFun
          ker_F := fun U => by
            simp only [sFun, Matrix.mul_sum, Matrix.mul_smul, hXbF, smul_zero, Finset.sum_const_zero]
          sec_G := fun U => by
            simp only [sFun, Matrix.mul_sum, Matrix.mul_smul, hXbG]
            exact (hU_decomp U).symm }
      have hs : s.IsLinear := by
        constructor
        · intro U U'
          simp only [s, sFun, Matrix.add_apply, add_smul, Finset.sum_add_distrib]
        · intro c U
          simp only [s, sFun, Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
      refine ⟨s.coordEntropyVec, ⟨s, hs, rfl⟩, fun k => ?_⟩
      let f_k : Matrix (Fin N) (Fin L) Fq →ₗ[Fq] (Fin L → Fq) :=
        { toFun := fun u => s.toFun u k
          map_add' := fun u v => by rw [hs.1]; rfl
          map_smul' := fun c u => by rw [hs.2]; rfl }
      have hsub : LinearMap.range f_k ≤ V k := by
        rintro _ ⟨U, rfl⟩
        change (∑ p : Fin N × Fin L, U p.1 p.2 • Xb p) k ∈ V k
        have : (∑ p : Fin N × Fin L, U p.1 p.2 • Xb p) k =
            ∑ p : Fin N × Fin L, U p.1 p.2 • (Xb p k) := by
          ext j; simp [Matrix.sum_apply, Matrix.smul_apply]
        rw [this]
        exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (hXbV p k)
      have hfin : Module.finrank Fq (LinearMap.range f_k) ≤ r k :=
        (Submodule.finrank_mono hsub).trans (hVdim k)
      have hq : s.coordEntropyVec k = (Module.finrank Fq (LinearMap.range f_k) : ℝ) / (L : ℝ) := by
        change Hq (Fintype.card Fq) ProbDist.uniform f_k / (L : ℝ) = _
        rw [Hq_linearMap_uniform f_k]
      change s.coordEntropyVec k ≤ (r k : ℝ) / (L : ℝ)
      rw [hq]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hfin) (le_of_lt hL_pos)
  -- Helper: (2) ↔ (3) via trace pairing `tr(X^T Y) = ∑_k dotProduct (X k) (Y k)`
  have h23 : (∃ V : Fin K → Submodule Fq (Fin L → Fq),
        (∀ k, Module.finrank Fq (V k) ≤ r k) ∧ PrimalSubspaceCond inst V) ↔
      ∃ W : Fin K → Submodule Fq (Fin L → Fq),
        (∀ k, Module.finrank Fq (W k) = L - r k) ∧ DualSubspaceCond inst W := by
    -- Trace pairing helper: `∑_k dot (X k) ((M^T * Y) k) = ∑_i dot ((M * X) i) (Y i)`
    have hpair : ∀ {P : ℕ} (A : Matrix (Fin P) (Fin K) Fq)
        (X : Matrix (Fin K) (Fin L) Fq) (Y : Matrix (Fin P) (Fin L) Fq),
        ∑ k : Fin K, dotProduct (X k) ((Aᵀ * Y) k) =
          ∑ i : Fin P, dotProduct ((A * X) i) (Y i) := by
      intro P A X Y
      simp only [dotProduct, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum,
        Finset.sum_mul]
      trans ∑ k : Fin K, ∑ i : Fin P, ∑ j : Fin L, X k j * (A i k * Y i j)
      · refine Finset.sum_congr rfl fun k _ => ?_; rw [Finset.sum_comm]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        refine Finset.sum_congr rfl fun k _ => by ring
    constructor
    · rintro ⟨V, hVdim, hPrimal⟩
      -- Enlarge each `V k` to `V' k ≥ V k` of exact dimension `r k` (since `finrank V_k ≤ r k ≤ L`),
      -- then take `W k = orthComp (V' k)` of exact dimension `L - r k`.
      have hEnlarge : ∀ k : Fin K, ∃ V' : Submodule Fq (Fin L → Fq),
          V k ≤ V' ∧ Module.finrank Fq V' = r k := by
        intro k
        have hle : Module.finrank Fq (V k) ≤ r k := hVdim k
        have hrk : r k ≤ L := hr k
        obtain ⟨C, hC⟩ := Submodule.exists_isCompl (V k)
        have hdimC : Module.finrank Fq C = L - Module.finrank Fq (V k) := by
          have hadd := Submodule.finrank_add_eq_of_isCompl hC
          rw [Module.finrank_fin_fun] at hadd; omega
        have hsub : r k - Module.finrank Fq (V k) ≤ Module.finrank Fq C := by omega
        let bC := Module.finBasis Fq C
        let S : Submodule Fq (Fin L → Fq) :=
          Submodule.span Fq (Set.range fun i : Fin (r k - Module.finrank Fq (V k)) =>
            (bC ⟨i.1, Nat.lt_of_lt_of_le i.2 hsub⟩).1)
        have hS_le_C : S ≤ C := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (bC _).2)
        have hdisj : Disjoint (V k) S := hC.disjoint.mono_right hS_le_C
        have hlin : LinearIndependent Fq (fun i : Fin (r k - Module.finrank Fq (V k)) =>
            (bC ⟨i.1, Nat.lt_of_lt_of_le i.2 hsub⟩).1) := by
          have h1 := bC.linearIndependent.comp (fun i : Fin (r k - Module.finrank Fq (V k)) =>
            (⟨i.1, Nat.lt_of_lt_of_le i.2 hsub⟩ : Fin (Module.finrank Fq C))) (fun i j hij =>
              Fin.ext (congrArg (Fin.val : Fin (Module.finrank Fq C) → ℕ) hij))
          exact h1.map' C.subtype (Submodule.ker_subtype C)
        have hdimS : Module.finrank Fq S = r k - Module.finrank Fq (V k) := by
          rw [finrank_span_eq_card hlin, Fintype.card_fin]
        refine ⟨V k ⊔ S, le_sup_left, ?_⟩
        have hadd := Submodule.finrank_sup_add_finrank_inf_eq (V k) S
        rw [hdisj.eq_bot, finrank_bot, add_zero, hdimS] at hadd
        omega
      choose V' hVV' hV'dim using hEnlarge
      refine ⟨fun k => orthComp (V' k), fun k => by rw [finrank_orthComp, hV'dim k], ?_⟩
      intro u a z hz heq
      -- For every `U`, pick `X` with `X k ∈ V k ≤ V' k`, `F X = 0`, `G X = U`.
      -- Pairing with `G^T u = F^T a + z` gives `∑_i dot (U i) (u i) = 0`, hence `u = 0`!
      ext i j
      let U : Matrix (Fin N) (Fin L) Fq := Matrix.of (fun i' j' => if (i', j') = (i, j) then 1 else 0)
      obtain ⟨X, hXV, hXF, hXG⟩ := hPrimal U
      have h0 : ∑ i' : Fin N, dotProduct (U i') (u i') = 0 := by
        rw [← hXG, ← hpair inst.G X u, heq]
        have hsplit : ∑ k : Fin K, dotProduct (X k) ((inst.Fᵀ * a + z) k) =
            (∑ k : Fin K, dotProduct (X k) ((inst.Fᵀ * a) k)) +
            (∑ k : Fin K, dotProduct (X k) (z k)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => dotProduct_add (X k) _ _
        rw [hsplit, hpair inst.F X a, hXF]
        have h1 : ∑ i' : Fin M, dotProduct ((0 : Matrix (Fin M) (Fin L) Fq) i') (a i') = 0 := by
          simp [dotProduct]
        have h2 : ∑ k : Fin K, dotProduct (X k) (z k) = 0 :=
          Finset.sum_eq_zero fun k _ => hz k (X k) (hVV' k (hXV k))
        rw [h1, h2, add_zero]
      have hval : ∑ i' : Fin N, dotProduct (U i') (u i') = u i j := by
        simp only [dotProduct, U, Matrix.of_apply]
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single j]
          · simp
          · intro j' _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro i' _ hne
          apply Finset.sum_eq_zero; intro j' _; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hval] at h0
      exact h0
    · rintro ⟨W, hWdim, hDual⟩
      -- Take `V k = orthComp (W k)` of dim `L - (L - r k) = r k`.
      refine ⟨fun k => orthComp (W k), fun k => by rw [finrank_orthComp, hWdim k]; omega, ?_⟩
      -- Let `Dom = {X : Matrix (Fin K) (Fin L) Fq // (∀ k, X k ∈ orthComp (W k)) ∧ F * X = 0}`.
      -- We show `φ : Dom →ₗ Matrix (Fin N) (Fin L) Fq`, `X ↦ G * X`, is surjective by showing
      -- any linear functional vanishing on `range φ` is zero!
      let Dom : Submodule Fq (Matrix (Fin K) (Fin L) Fq) :=
        { carrier := {X | (∀ k, X k ∈ orthComp (W k)) ∧ inst.F * X = 0}
          add_mem' := fun h1 h2 => ⟨fun k => (orthComp (W k)).add_mem (h1.1 k) (h2.1 k), by
            rw [Matrix.mul_add, h1.2, h2.2, add_zero]⟩
          zero_mem' := ⟨fun k => (orthComp (W k)).zero_mem, Matrix.mul_zero _⟩
          smul_mem' := fun c X h => ⟨fun k => (orthComp (W k)).smul_mem c (h.1 k), by
            rw [Matrix.mul_smul, h.2, smul_zero]⟩ }
      let φ : Dom →ₗ[Fq] Matrix (Fin N) (Fin L) Fq :=
        { toFun := fun X => inst.G * X.1
          map_add' := fun X Y => Matrix.mul_add _ _ _
          map_smul' := fun c X => Matrix.mul_smul _ _ _ }
      -- Show `LinearMap.range φ = ⊤`
      have htop : LinearMap.range φ = ⊤ := by
        by_contra hne
        -- Find a nonzero linear functional `ψ : Matrix (Fin N) (Fin L) Fq →ₗ Fq` vanishing on `range φ`
        obtain ⟨u, hu_ne, hu_orth⟩ : ∃ u : Matrix (Fin N) (Fin L) Fq, u ≠ 0 ∧
            ∀ X : Dom, ∑ i : Fin N, dotProduct ((inst.G * X.1) i) (u i) = 0 := by
          obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.range φ)
          have hC_ne : C ≠ ⊥ := by
            intro hbot; apply hne
            have := hC.sup_eq_top; rw [hbot, sup_bot_eq] at this; exact this
          obtain ⟨y0, hy0C, hy0_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC_ne
          -- Functional `ψ` that is `0` on `range φ` and `1` on `y0`
          obtain ⟨ψ0, hψ0⟩ : ∃ ψ0 : C →ₗ[Fq] Fq, ψ0 ⟨y0, hy0C⟩ ≠ 0 := by
            let bC := Module.finBasis Fq C
            have hne0 : (⟨y0, hy0C⟩ : C) ≠ 0 := by simpa [Subtype.ext_iff] using hy0_ne
            have hex : ∃ i, bC.repr ⟨y0, hy0C⟩ i ≠ 0 := by
              by_contra h; push Not at h
              apply hne0; apply bC.repr.injective; ext i; simp [h i]
            obtain ⟨i, hi⟩ := hex
            exact ⟨bC.coord i, hi⟩
          let proj := Submodule.projectionOnto C (LinearMap.range φ) hC.symm
          let ψ : Matrix (Fin N) (Fin L) Fq →ₗ[Fq] Fq := ψ0.comp proj
          let u : Matrix (Fin N) (Fin L) Fq := Matrix.of (fun i j =>
            ψ (Matrix.of fun i' j' => if (i', j') = (i, j) then 1 else 0))
          have hψ_eq : ∀ Y : Matrix (Fin N) (Fin L) Fq,
              ψ Y = ∑ i : Fin N, dotProduct (Y i) (u i) := by
            intro Y
            have hY : Y = ∑ i : Fin N, ∑ j : Fin L,
                Y i j • Matrix.of (fun i' j' => if (i', j') = (i, j) then (1 : Fq) else 0) := by
              ext i' j'
              simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
              rw [Finset.sum_eq_single i']
              · rw [Finset.sum_eq_single j']
                · simp
                · intro j _ hne; simp [hne.symm]
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro i _ hne
                apply Finset.sum_eq_zero; intro j _; simp [hne.symm]
              · intro h; exact absurd (Finset.mem_univ _) h
            conv_lhs => rw [hY]
            simp only [map_sum, map_smul, smul_eq_mul, dotProduct, u, Matrix.of_apply]
          refine ⟨u, ?_, fun X => ?_⟩
          · intro hu0
            have : ψ y0 = 0 := by rw [hψ_eq, hu0]; simp [dotProduct]
            have h1 : ψ y0 = ψ0 ⟨y0, hy0C⟩ := by
              change ψ0 (proj (⟨y0, hy0C⟩ : C).1) = ψ0 ⟨y0, hy0C⟩
              rw [Submodule.projectionOnto_apply_left hC.symm ⟨y0, hy0C⟩]
            exact hψ0 (h1 ▸ this)
          · rw [← hψ_eq]
            have hmem : inst.G * X.1 ∈ LinearMap.range φ := ⟨X, rfl⟩
            have hproj : proj (inst.G * X.1) = 0 :=
              Submodule.projectionOnto_apply_right hC.symm ⟨inst.G * X.1, hmem⟩
            simp [ψ, hproj]
        -- Now `G^T * u` is orthogonal to `Dom = (∏ orthComp W_k) ∩ ker(F ⊗ I_L)`.
        -- Let `SumSub = (rowspan F ⊗ Fq^L) + (∏ W_k)`. Any `X` orthogonal to `SumSub` lies in `Dom`,
        -- so `G^T * u` lies in `orthComp (Dom) = SumSub`!
        let SumSub : Submodule Fq (Matrix (Fin K) (Fin L) Fq) :=
          { carrier := {Y | ∃ (a : Matrix (Fin M) (Fin L) Fq) (z : Matrix (Fin K) (Fin L) Fq),
              (∀ k, z k ∈ W k) ∧ Y = inst.Fᵀ * a + z}
            add_mem' := by
              rintro _ _ ⟨a1, z1, hz1, rfl⟩ ⟨a2, z2, hz2, rfl⟩
              exact ⟨a1 + a2, z1 + z2, fun k => (W k).add_mem (hz1 k) (hz2 k), by
                rw [Matrix.mul_add]; abel⟩
            zero_mem' := ⟨0, 0, fun k => (W k).zero_mem, by simp⟩
            smul_mem' := by
              rintro c _ ⟨a, z, hz, rfl⟩
              exact ⟨c • a, c • z, fun k => (W k).smul_mem c (hz k), by
                rw [Matrix.mul_smul, smul_add]⟩ }
        -- Show `inst.Gᵀ * u ∈ SumSub` by double-orthogonal (dimension count / complement)
        have hmem_Sum : inst.Gᵀ * u ∈ SumSub := by
          by_contra hnot
          obtain ⟨C, hC⟩ := Submodule.exists_isCompl SumSub
          let proj := Submodule.projectionOnto C SumSub hC.symm
          have hproj_ne : proj (inst.Gᵀ * u) ≠ 0 := by
            intro h0
            have hmem : inst.Gᵀ * u ∈ SumSub := by
              have hker : LinearMap.ker proj = SumSub :=
                Submodule.ker_projectionOnto hC.symm
              rw [← hker]; exact h0
            exact hnot hmem
          obtain ⟨ψ0, hψ0⟩ : ∃ ψ0 : C →ₗ[Fq] Fq, ψ0 (proj (inst.Gᵀ * u)) ≠ 0 := by
            let bC := Module.finBasis Fq C
            have hex : ∃ i, bC.repr (proj (inst.Gᵀ * u)) i ≠ 0 := by
              by_contra h; push Not at h
              apply hproj_ne; apply bC.repr.injective; ext i; simp [h i]
            obtain ⟨i, hi⟩ := hex
            exact ⟨bC.coord i, hi⟩
          let ψ : Matrix (Fin K) (Fin L) Fq →ₗ[Fq] Fq := ψ0.comp proj
          let X : Matrix (Fin K) (Fin L) Fq := Matrix.of (fun k j =>
            ψ (Matrix.of fun k' j' => if (k', j') = (k, j) then 1 else 0))
          have hψ_eq : ∀ Y : Matrix (Fin K) (Fin L) Fq,
              ψ Y = ∑ k : Fin K, dotProduct (X k) (Y k) := by
            intro Y
            have hY : Y = ∑ k : Fin K, ∑ j : Fin L,
                Y k j • Matrix.of (fun k' j' => if (k', j') = (k, j) then (1 : Fq) else 0) := by
              ext k' j'
              simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
              rw [Finset.sum_eq_single k']
              · rw [Finset.sum_eq_single j']
                · simp
                · intro j _ hne; simp [hne.symm]
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro k _ hne
                apply Finset.sum_eq_zero; intro j _; simp [hne.symm]
              · intro h; exact absurd (Finset.mem_univ _) h
            conv_lhs => rw [hY]
            simp only [map_sum, map_smul, smul_eq_mul, dotProduct, X, Matrix.of_apply]
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
          have hX_Dom : X ∈ Dom := by
            constructor
            · intro k w hw
              let Z : Matrix (Fin K) (Fin L) Fq := Matrix.of (fun k' j => if k' = k then w j else 0)
              have hZ_mem : Z ∈ SumSub := ⟨0, Z, fun k' => by
                by_cases hk : k' = k
                · subst hk
                  have hZk : Z k' = w := by ext j; simp [Z]
                  rw [hZk]; exact hw
                · have : Z k' = 0 := by ext j; simp [Z, hk]
                  rw [this]; exact (W k').zero_mem, by simp⟩
              have h0 : ψ Z = 0 := by
                have hprojZ : proj Z = 0 := Submodule.projectionOnto_apply_right hC.symm ⟨Z, hZ_mem⟩
                simp [ψ, hprojZ]
              rw [hψ_eq] at h0
              have hval : ∑ k' : Fin K, dotProduct (X k') (Z k') = dotProduct (X k) w := by
                rw [Finset.sum_eq_single k]
                · simp [Z, dotProduct]
                · intro k' _ hne; simp [Z, hne, dotProduct]
                · intro h; exact absurd (Finset.mem_univ _) h
              rw [hval, dotProduct_comm] at h0
              exact h0
            · ext i j
              let a : Matrix (Fin M) (Fin L) Fq := Matrix.of (fun i' j' => if (i', j') = (i, j) then 1 else 0)
              have hFa_mem : inst.Fᵀ * a ∈ SumSub := ⟨a, 0, fun k => (W k).zero_mem, by simp⟩
              have h0 : ψ (inst.Fᵀ * a) = 0 := by
                have hprojFa : proj (inst.Fᵀ * a) = 0 :=
                  Submodule.projectionOnto_apply_right hC.symm ⟨inst.Fᵀ * a, hFa_mem⟩
                simp [ψ, hprojFa]
              rw [hψ_eq, hpair inst.F X a] at h0
              have hval : ∑ i' : Fin M, dotProduct ((inst.F * X) i') (a i') = (inst.F * X) i j := by
                simp only [dotProduct, a, Matrix.of_apply]
                rw [Finset.sum_eq_single i]
                · rw [Finset.sum_eq_single j]
                  · simp
                  · intro j' _ hne; simp [hne]
                  · intro h; exact absurd (Finset.mem_univ _) h
                · intro i' _ hne
                  apply Finset.sum_eq_zero; intro j' _; simp [hne]
                · intro h; exact absurd (Finset.mem_univ _) h
              rw [hval] at h0
              exact h0
          -- Now `ψ (G^T * u) = ∑_k dot (X k) ((G^T * u) k) = ∑_i dot ((G * X) i) (u i) = 0`, contradicting `hψ0`!
          have h0 : ψ (inst.Gᵀ * u) = 0 := by
            rw [hψ_eq, hpair inst.G X u]
            exact hu_orth ⟨X, hX_Dom⟩
          exact hψ0 h0
        obtain ⟨a, z, hz, heq⟩ := hmem_Sum
        exact hu_ne (hDual u a z hz heq)
      intro U
      have hU : U ∈ LinearMap.range φ := by rw [htop]; trivial
      obtain ⟨⟨X, hXV, hXF⟩, hXG⟩ := hU
      exact ⟨X, hXV, hXF, hXG⟩
  exact ⟨h12, h23⟩

end Prop1d

/-! ### 4. Proposition 1(e): Block-Rank Bound and Pointwise Binary-Support Covering -/

section Prop1e

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]

/-- **Proposition 1(e)(ii) (Pointwise Binary-Support Covering):**
For any linear section `s` at blocklength `L` with coordinate matrices `M_k`,
letting `W_k = ker(M_k^T)` and `I(y) = {k | y ∉ W_k}` for any nonzero `y : Fin L → Fq`,
we have `inst.rho (I y) = N`, and consequently `indicatorVec (I y) ∈ inst.P_bin`. -/
theorem prop_foundations_e_ii {M N K L : ℕ} (inst : VLSAInstance Fq M N K)
    (s : DetSection inst L) (hs : s.IsLinear)
    (y : Fin L → Fq) (hy : y ≠ 0) :
    let I : Finset (Fin K) :=
      Finset.univ.filter fun k => (sectionCoordMatrix s hs k)ᵀ.mulVec y ≠ 0
    inst.rho I = N ∧ VLSAInstance.indicatorVec I ∈ inst.P_bin := by
  classical
  intro I
  -- First show `inst.rho I = N`:
  -- We have `rho(I) ≤ N` always; to show `N ≤ rho(I)`, it suffices to show
  -- `∀ u : Fin N → Fq, ∀ a : Fin M → Fq, (∀ k ∈ I, (G^T u - F^T a) k = 0) → u = 0`.
  have hNoNull : ∀ (u : Fin N → Fq) (a : Fin M → Fq),
      (∀ k ∈ I, (inst.Gᵀ.mulVec u - inst.Fᵀ.mulVec a) k = 0) → u = 0 := by
    intro u a hvan
    -- Use `s` on `U = outer(u', y')` or directly pair with `y`!
    -- For any `U : Matrix (Fin N) (Fin L) Fq`:
    -- `∑_i u_i (G * s(U))_{i} · y = ∑_i u_i U_i · y`
    -- On the other hand, `∑_k (G^T u - F^T a)_k (s(U)_k · y) = 0` because:
    -- for `k ∈ I`, `(G^T u - F^T a)_k = 0`;
    -- for `k ∉ I`, `(M_k^T y) = 0`, so `dot (s(U)_k) y = dot (M_k vec(U)) y = dot (vec(U)) (M_k^T y) = 0`!
    have hdot_zero : ∀ U : Matrix (Fin N) (Fin L) Fq,
        ∑ i : Fin N, u i * dotProduct (U i) y = 0 := by
      intro U
      have hG : ∑ i : Fin N, u i * dotProduct (U i) y =
          ∑ k : Fin K, (inst.Gᵀ.mulVec u) k * dotProduct (s.toFun U k) y := by
        have h1 : ∀ i : Fin N, U i = (inst.G * s.toFun U) i := fun i =>
          congrFun (s.sec_G U).symm i
        trans ∑ i : Fin N, u i * dotProduct ((inst.G * s.toFun U) i) y
        · refine Finset.sum_congr rfl fun i _ => by rw [h1 i]
        simp only [dotProduct, Matrix.mul_apply, Matrix.mulVec, Matrix.transpose_apply,
          Finset.mul_sum, Finset.sum_mul]
        trans ∑ i : Fin N, ∑ k : Fin K, ∑ j : Fin L, u i * (inst.G i k * s.toFun U k j * y j)
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
      have hF : ∑ k : Fin K, (inst.Fᵀ.mulVec a) k * dotProduct (s.toFun U k) y = 0 := by
        have h1 : ∑ i : Fin M, a i * dotProduct ((inst.F * s.toFun U) i) y = 0 := by
          rw [s.ker_F U]; simp [dotProduct]
        rw [← h1]
        simp only [dotProduct, Matrix.mul_apply, Matrix.mulVec, Matrix.transpose_apply,
          Finset.mul_sum, Finset.sum_mul]
        trans ∑ k : Fin K, ∑ i : Fin M, ∑ j : Fin L, inst.F i k * a i * (s.toFun U k j * y j)
        · refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_comm]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          refine Finset.sum_congr rfl fun k _ => by ring
      trans ∑ k : Fin K, ((inst.Gᵀ.mulVec u) k * dotProduct (s.toFun U k) y -
          (inst.Fᵀ.mulVec a) k * dotProduct (s.toFun U k) y)
      · rw [Finset.sum_sub_distrib, ← hG, hF, sub_zero]
      apply Finset.sum_eq_zero
      intro k _
      rw [← sub_mul]
      by_cases hk : k ∈ I
      · have h0 := hvan k hk
        simp only [Pi.sub_apply] at h0
        rw [h0, zero_mul]
      · have hMk : (sectionCoordMatrix s hs k)ᵀ.mulVec y = 0 := by
          simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hk
          exact hk
        have hsk : s.toFun U k = (sectionCoordMatrix s hs k).mulVec (vecLinearEquiv (Fq := Fq) N L U) := by
          unfold sectionCoordMatrix
          change s.toFun U k = (Matrix.toLin' (LinearMap.toMatrix' _)) (vecLinearEquiv (Fq := Fq) N L U)
          rw [Matrix.toLin'_toMatrix']
          rfl
        have hdy : dotProduct (s.toFun U k) y = 0 := by
          rw [hsk, dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hMk,
            zero_dotProduct]
        rw [hdy, mul_zero]
    -- Since `y ≠ 0`, pick `j0` with `y j0 ≠ 0`, and test with `U = E_{i0, j0}`
    obtain ⟨j0, hj0⟩ : ∃ j0 : Fin L, y j0 ≠ 0 := by
      by_contra h; push_neg at h; exact hy (funext h)
    ext i0
    let U : Matrix (Fin N) (Fin L) Fq := Matrix.of (fun i j => if (i, j) = (i0, j0) then 1 else 0)
    have h0 := hdot_zero U
    have hval : ∑ i : Fin N, u i * dotProduct (U i) y = u i0 * y j0 := by
      rw [Finset.sum_eq_single i0]
      · congr 1
        unfold dotProduct
        rw [Finset.sum_eq_single j0]
        · simp [U]
        · intro j _ hne; simp [U, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro i _ hne
        have : dotProduct (U i) y = 0 := by
          apply Finset.sum_eq_zero; intro j _; simp [U, hne]
        rw [this, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hval] at h0
    exact (mul_eq_zero.mp h0).resolve_right hj0
  -- Deduce `inst.rho I = N` from `hNoNull`!
  -- Consider the linear map `φ : (Fin N → Fq) →ₗ ((I → Fq) ⧸ range (subF I)^T)` sending `u ↦ (G_I)^T u mod rowspan(F_I)`.
  -- `hNoNull` says `φ` is injective, so `N ≤ finrank (range (subFG I)^T) - finrank (range (subF I)^T) = rho I`.
  have hrho : inst.rho I = N := by
    let fF_I := Matrix.mulVecLin (inst.subF I)ᵀ
    let fG_I := Matrix.mulVecLin (inst.G.submatrix id (Subtype.val : {k // k ∈ I} → Fin K))ᵀ
    let fFG_I := Matrix.mulVecLin (inst.subFG I)ᵀ
    have hsup : LinearMap.range fFG_I = LinearMap.range fF_I ⊔ LinearMap.range fG_I := by
      ext v
      simp only [LinearMap.mem_range, Submodule.mem_sup, fFG_I, fF_I, fG_I, Matrix.mulVecLin_apply]
      constructor
      · rintro ⟨w, rfl⟩
        refine ⟨_, ⟨fun i => w (Sum.inl i), rfl⟩, _, ⟨fun j => w (Sum.inr j), rfl⟩, ?_⟩
        ext ⟨k, hk⟩
        simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          VLSAInstance.subFG, VLSAInstance.subF, stackMatrix, Matrix.submatrix_apply, id_eq,
          Fintype.sum_sum_type]
        exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ => rfl)
          (Finset.sum_congr rfl fun _ _ => rfl)
      · rintro ⟨_, ⟨a, rfl⟩, _, ⟨u, rfl⟩, rfl⟩
        refine ⟨Sum.elim a u, ?_⟩
        ext ⟨k, hk⟩
        simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          VLSAInstance.subFG, VLSAInstance.subF, stackMatrix, Matrix.submatrix_apply, id_eq,
          Fintype.sum_sum_type]
        exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ => rfl)
          (Finset.sum_congr rfl fun _ _ => rfl)
    have hdim_F : Module.finrank Fq (LinearMap.range fF_I) = (inst.subF I).rank := by
      rw [← Matrix.rank_transpose]; rfl
    have hdim_FG : Module.finrank Fq (LinearMap.range fFG_I) = (inst.subFG I).rank := by
      rw [← Matrix.rank_transpose]; rfl
    have hG_inj : LinearMap.ker fG_I = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro u hu
      apply hNoNull u 0
      intro k hk
      have h0 : fG_I u ⟨k, hk⟩ = 0 := congrFun hu ⟨k, hk⟩
      simp only [Pi.sub_apply, Matrix.mulVec_zero, Pi.zero_apply, sub_zero]
      exact h0
    have hdisj : Disjoint (LinearMap.range fF_I) (LinearMap.range fG_I) := by
      rw [Submodule.disjoint_def]
      rintro v ⟨a, rfl⟩ ⟨u, hu⟩
      have hu0 : u = 0 := by
        apply hNoNull u a
        intro k hk
        have hk' : fG_I u ⟨k, hk⟩ = fF_I a ⟨k, hk⟩ := congrFun hu ⟨k, hk⟩
        simp only [Pi.sub_apply, sub_eq_zero]
        exact hk'
      rw [← hu, hu0, map_zero]
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range fF_I) (LinearMap.range fG_I)
    rw [← hsup, hdisj.eq_bot, finrank_bot, add_zero, hdim_F, hdim_FG] at hadd
    have hdim_G : Module.finrank Fq (LinearMap.range fG_I) = N := by
      have hrn := LinearMap.finrank_range_add_finrank_ker fG_I
      rw [hG_inj, finrank_bot, add_zero, Module.finrank_fin_fun] at hrn
      exact hrn
    rw [hdim_G] at hadd
    unfold VLSAInstance.rho
    omega
  refine ⟨hrho, ?_⟩
  refine ⟨VLSAInstance.indicatorVec I, ?_, fun k => le_rfl⟩
  exact subset_convexHull ℝ _ ⟨I, hrho, rfl⟩

/-- **Proposition 1(e)(i) (Block-Rank Bound):**
For any linear section `s` at blocklength `L` with coordinate matrices `M_k = B_k * C_k`
(`B_k : Matrix (Fin L) (Fin (r k)) Fq`, `C_k : Matrix (Fin (r k)) (Fin N × Fin L) Fq`)
and any subset `A : Finset (Fin K)`,
`∑_{k ∈ A} r_k + r(Aᶜ) * L ≥ N * L + rank((F ⊗ I_L) diag(B_1, …, B_K))`. -/
theorem prop_foundations_e_i {M N K L : ℕ} (inst : VLSAInstance Fq M N K)
    (s : DetSection inst L) (hs : s.IsLinear)
    (r : Fin K → ℕ)
    (B : ∀ k : Fin K, Matrix (Fin L) (Fin (r k)) Fq)
    (C : ∀ k : Fin K, Matrix (Fin (r k)) (Fin N × Fin L) Fq)
    (hfac : ∀ k : Fin K, sectionCoordMatrix s hs k = B k * C k)
    (A : Finset (Fin K)) :
    let colIdx := Σ k : Fin K, Fin (r k)
    let M_F : Matrix (Fin M × Fin L) colIdx Fq :=
      Matrix.of (fun ij kc => inst.F ij.1 kc.1 * B kc.1 ij.2 kc.2)
    N * L + M_F.rank ≤ (∑ k ∈ A, r k) + inst.subRank Aᶜ * L := by
  classical
  intro colIdx M_F
  -- Define `M_G` and stacked `M_FG`
  let M_G : Matrix (Fin N × Fin L) colIdx Fq :=
    Matrix.of (fun ij kc => inst.G ij.1 kc.1 * B kc.1 ij.2 kc.2)
  let M_FG : Matrix ((Fin M × Fin L) ⊕ (Fin N × Fin L)) colIdx Fq := Sum.elim M_F M_G
  let C_stack : Matrix colIdx (Fin N × Fin L) Fq := Matrix.of (fun kc p => C kc.1 kc.2 p)
  -- Key identity: `M_F * C_stack = 0` and `M_G * C_stack = 1`
  have hMC_F : M_F * C_stack = 0 := by
    ext ⟨i, j⟩ p
    simp only [Matrix.mul_apply, M_F, C_stack, Matrix.of_apply, Matrix.zero_apply]
    rw [Fintype.sum_sigma]
    have hstep : ∀ k : Fin K,
        ∑ c : Fin (r k), inst.F i k * B k j c * C k c p =
          inst.F i k * (sectionCoordMatrix s hs k) j p := by
      intro k
      rw [hfac k, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => by ring
    simp_rw [hstep]
    let eMat : Matrix (Fin N) (Fin L) Fq := Matrix.of (fun i' j' => if (i', j') = p then 1 else 0)
    have hspec : ∀ k : Fin K, (sectionCoordMatrix s hs k) j p = s.toFun eMat k j := by
      intro k; unfold sectionCoordMatrix; rw [LinearMap.toMatrix'_apply]
      have heq : (vecLinearEquiv (Fq := Fq) N L).symm (Pi.single p (1 : Fq)) = eMat := by
        ext i' j'
        change (Pi.single p (1 : Fq) : Fin N × Fin L → Fq) (i', j') = _
        simp [eMat, Pi.single_apply]
      change s.toFun ((vecLinearEquiv (Fq := Fq) N L).symm (Pi.single p (1 : Fq))) k j = _
      rw [heq]
    simp_rw [hspec]
    have h0 := congrFun (congrFun (s.ker_F eMat) i) j
    simpa [Matrix.mul_apply] using h0
  have hMC_G : M_G * C_stack = 1 := by
    ext ⟨i, j⟩ p
    simp only [Matrix.mul_apply, M_G, C_stack, Matrix.of_apply]
    rw [Fintype.sum_sigma]
    have hstep : ∀ k : Fin K,
        ∑ c : Fin (r k), inst.G i k * B k j c * C k c p =
          inst.G i k * (sectionCoordMatrix s hs k) j p := by
      intro k
      rw [hfac k, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => by ring
    simp_rw [hstep]
    let eMat : Matrix (Fin N) (Fin L) Fq := Matrix.of (fun i' j' => if (i', j') = p then 1 else 0)
    have hspec : ∀ k : Fin K, (sectionCoordMatrix s hs k) j p = s.toFun eMat k j := by
      intro k; unfold sectionCoordMatrix; rw [LinearMap.toMatrix'_apply]
      have heq : (vecLinearEquiv (Fq := Fq) N L).symm (Pi.single p (1 : Fq)) = eMat := by
        ext i' j'
        change (Pi.single p (1 : Fq) : Fin N × Fin L → Fq) (i', j') = _
        simp [eMat, Pi.single_apply]
      change s.toFun ((vecLinearEquiv (Fq := Fq) N L).symm (Pi.single p (1 : Fq))) k j = _
      rw [heq]
    simp_rw [hspec]
    have h1 := congrFun (congrFun (s.sec_G eMat) i) j
    simpa [Matrix.mul_apply, eMat, Matrix.one_apply] using h1
  -- Step 1: `N * L + M_F.rank ≤ M_FG.rank`
  -- Project `range (mulVecLin M_FG)` onto the `Fin M × Fin L` component:
  -- image is `range (mulVecLin M_F)`, kernel contains `{(0, u) | u : Fin N × Fin L → Fq}` (dim `N * L`)!
  let R_FG := LinearMap.range (Matrix.mulVecLin M_FG)
  let projF : R_FG →ₗ[Fq] (Fin M × Fin L → Fq) :=
    { toFun := fun v ij => v.1 (Sum.inl ij)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hproj_range : LinearMap.range projF = LinearMap.range (Matrix.mulVecLin M_F) := by
    ext y
    simp only [LinearMap.mem_range, projF, LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · rintro ⟨⟨_, ⟨x, rfl⟩⟩, rfl⟩
      exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨⟨Matrix.mulVecLin M_FG x, ⟨x, rfl⟩⟩, rfl⟩
  have hker_ge : N * L ≤ Module.finrank Fq (LinearMap.ker projF) := by
    -- Inject `Fin N × Fin L → Fq` into `ker projF` via `u ↦ M_FG * (C_stack * u)`
    let inj : (Fin N × Fin L → Fq) →ₗ[Fq] LinearMap.ker projF :=
      { toFun := fun u =>
          ⟨⟨M_FG.mulVec (C_stack.mulVec u), ⟨C_stack.mulVec u, rfl⟩⟩, by
            ext ij
            change (M_F.mulVec (C_stack.mulVec u)) ij = 0
            rw [Matrix.mulVec_mulVec, hMC_F, Matrix.zero_mulVec]; rfl⟩
        map_add' := fun u v => by ext (ij | ij) <;> simp [Matrix.mulVec_add]
        map_smul' := fun c u => by ext (ij | ij) <;> simp [Matrix.mulVec_smul] }
    have hinj : Function.Injective inj := by
      intro u1 u2 h
      ext p
      have h1 := congrFun (congrArg (fun x => x.1.1) h) (Sum.inr p)
      change (M_G.mulVec (C_stack.mulVec u1)) p = (M_G.mulVec (C_stack.mulVec u2)) p at h1
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hMC_G, Matrix.one_mulVec, Matrix.one_mulVec] at h1
      exact h1
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_pi_fintype] at hle
    simpa [Module.finrank_self, Fintype.card_prod] using hle
  have hstep1 : N * L + M_F.rank ≤ M_FG.rank := by
    have hrn := LinearMap.finrank_range_add_finrank_ker projF
    rw [hproj_range] at hrn
    change N * L + Module.finrank Fq (LinearMap.range (Matrix.mulVecLin M_F)) ≤
      Module.finrank Fq R_FG
    omega
  -- Step 2: Split columns of `M_FG` into `A` and `Aᶜ`:
  -- `R_FG ≤ span(cols in A) ⊔ span(cols in Aᶜ)`
  let S_A : Submodule Fq ((Fin M × Fin L) ⊕ (Fin N × Fin L) → Fq) :=
    Submodule.span Fq (Set.range fun kc : {kc : colIdx // kc.1 ∈ A} =>
      fun row => M_FG row kc.1)
  let S_B : Submodule Fq ((Fin M × Fin L) ⊕ (Fin N × Fin L) → Fq) :=
    Submodule.span Fq (Set.range fun p : {k : Fin K // k ∈ Aᶜ} × Fin L =>
      fun row => match row with
        | Sum.inl (i, j) => if j = p.2 then inst.F i p.1.1 else 0
        | Sum.inr (i, j) => if j = p.2 then inst.G i p.1.1 else 0)
  have hR_le : R_FG ≤ S_A ⊔ S_B := by
    rintro _ ⟨x, rfl⟩
    have hdecomp : Matrix.mulVecLin M_FG x =
        ∑ kc : colIdx, x kc • (fun row => M_FG row kc) := by
      ext row
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun kc _ => mul_comm _ _
    rw [hdecomp]
    refine Submodule.sum_mem _ fun kc _ => Submodule.smul_mem _ _ ?_
    by_cases hk : kc.1 ∈ A
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨⟨kc, hk⟩, rfl⟩)
    · refine Submodule.mem_sup_right ?_
      have hk' : kc.1 ∈ Aᶜ := Finset.mem_compl.mpr hk
      have hcol : (fun row => M_FG row kc) =
          ∑ j0 : Fin L, B kc.1 j0 kc.2 • (fun row => match row with
            | Sum.inl (i, j) => if j = j0 then inst.F i kc.1 else 0
            | Sum.inr (i, j) => if j = j0 then inst.G i kc.1 else 0) := by
        ext x
        rcases x with ⟨i, j⟩ | ⟨i, j⟩
        · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [Finset.sum_eq_single j]
          · simp only [↓reduceIte]
            change inst.F i kc.1 * B kc.1 j kc.2 = B kc.1 j kc.2 * inst.F i kc.1
            ring
          · intro j0 _ hne; simp [hne.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [Finset.sum_eq_single j]
          · simp only [↓reduceIte]
            change inst.G i kc.1 * B kc.1 j kc.2 = B kc.1 j kc.2 * inst.G i kc.1
            ring
          · intro j0 _ hne; simp [hne.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
      rw [hcol]
      exact Submodule.sum_mem _ fun j0 _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨(⟨kc.1, hk'⟩, j0), rfl⟩)
  have hdim_SA : Module.finrank Fq S_A ≤ ∑ k ∈ A, r k := by
    have h1 := finrank_span_le_card (R := Fq)
      (Set.range fun kc : {kc : colIdx // kc.1 ∈ A} => fun row => M_FG row kc.1)
    have h2 : (Set.range fun kc : {kc : colIdx // kc.1 ∈ A} => fun row => M_FG row kc.1).toFinset.card ≤
        Fintype.card {kc : colIdx // kc.1 ∈ A} := by
      simpa [Set.toFinset_range] using Finset.card_image_le (s := Finset.univ)
    have h3 : Fintype.card {kc : colIdx // kc.1 ∈ A} = ∑ k ∈ A, r k := by
      classical
      rw [Fintype.card_subtype]
      have : (Finset.univ.filter fun kc : colIdx => kc.1 ∈ A).card =
          ∑ k ∈ A, (Finset.univ : Finset (Fin (r k))).card := by
        rw [← Finset.card_sigma]
        refine Finset.card_bij (fun kc _ => kc) ?_ ?_ ?_
        · intro kc hkc
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hkc
          exact Finset.mem_sigma.mpr ⟨hkc, Finset.mem_univ _⟩
        · intro _ _ _ _ h; exact h
        · intro kc hkc
          exact ⟨kc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_sigma.mp hkc).1⟩, rfl⟩
      simpa using this
    exact h1.trans (h2.trans h3.le)
  have hdim_SB : Module.finrank Fq S_B ≤ inst.subRank Aᶜ * L := by
    -- `S_B` is contained in the direct sum over `j0 : Fin L` of copies of `range (mulVecLin (subFG Aᶜ))`
    let slice : Fin L → Submodule Fq ((Fin M × Fin L) ⊕ (Fin N × Fin L) → Fq) := fun j0 =>
      Submodule.map
        ({ toFun := fun v row => match row with
            | Sum.inl (i, j) => if j = j0 then v (Sum.inl i) else 0
            | Sum.inr (i, j) => if j = j0 then v (Sum.inr i) else 0
           map_add' := fun v1 v2 => by
             ext x; rcases x with ⟨i, j⟩ | ⟨i, j⟩ <;> dsimp only <;> by_cases h : j = j0 <;> simp [h]
           map_smul' := fun c v => by
             ext x; rcases x with ⟨i, j⟩ | ⟨i, j⟩ <;> dsimp only <;> by_cases h : j = j0 <;> simp [h] } :
          (Fin M ⊕ Fin N → Fq) →ₗ[Fq] ((Fin M × Fin L) ⊕ (Fin N × Fin L) → Fq))
        (LinearMap.range (Matrix.mulVecLin (inst.subFG Aᶜ)))
    have hSB_le : S_B ≤ Finset.univ.sup slice := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨⟨k, j0⟩, rfl⟩
      have hle_sup : slice j0 ≤ Finset.univ.sup slice := Finset.le_sup (f := slice) (Finset.mem_univ j0)
      apply hle_sup
      refine ⟨fun row => inst.subFG Aᶜ row k, ⟨Pi.single k 1, ?_⟩, ?_⟩
      · ext row
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      · ext x; rcases x with ⟨i, j⟩ | ⟨i, j⟩ <;> rfl
    have hle1 := Submodule.finrank_mono hSB_le
    have hfinset_sup_le : ∀ (T : Finset (Fin L)),
        Module.finrank Fq (T.sup slice : Submodule Fq _) ≤ ∑ j0 ∈ T, Module.finrank Fq (slice j0) := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | @insert a T ha ih =>
        rw [Finset.sup_insert, Finset.sum_insert ha]
        have hadd := Submodule.finrank_sup_add_finrank_inf_eq (slice a) (T.sup slice)
        omega
    have hle2 := hfinset_sup_le Finset.univ
    have hle3 : ∀ j0 : Fin L, Module.finrank Fq (slice j0) ≤ inst.subRank Aᶜ := fun j0 =>
      Submodule.finrank_map_le _ _
    have hsum : ∑ j0 : Fin L, Module.finrank Fq (slice j0) ≤ inst.subRank Aᶜ * L := by
      calc ∑ j0 : Fin L, Module.finrank Fq (slice j0)
          ≤ ∑ _j0 : Fin L, inst.subRank Aᶜ := Finset.sum_le_sum fun j0 _ => hle3 j0
        _ = L * inst.subRank Aᶜ := by simp
        _ = inst.subRank Aᶜ * L := mul_comm _ _
    exact hle1.trans (hle2.trans hsum)
  have hstep2 : M_FG.rank ≤ (∑ k ∈ A, r k) + inst.subRank Aᶜ * L := by
    have h1 : M_FG.rank ≤ Module.finrank Fq (S_A ⊔ S_B : Submodule Fq _) := Submodule.finrank_mono hR_le
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq S_A S_B
    omega
  exact hstep1.trans hstep2

end Prop1e

end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry
