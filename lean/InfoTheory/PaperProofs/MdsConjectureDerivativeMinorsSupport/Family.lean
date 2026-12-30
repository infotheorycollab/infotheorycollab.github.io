import InfoTheory.PaperProofs.MdsConjectureDerivativeMinorsSupport.SchurPoly
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic

/-!
# Derivative-Minor Family: Rank, Exact `j = 1` Span, and Large-Field Full Support
(Proposition 1 and Appendix B)

This module proves:
- `derivMinorFunc`: the family `f_H : RowIdx ι r → F` for `H ∈ (ι choose j)`;
- **Proposition 1(1)** (`derivMinorFunc_mem_momentKernel`): every `f_H` lies in `momentKernel x r e`;
- **Proposition 1(2)** (`exists_nonzero_derivSchur`, `derivMinorSpan_finrank_ge`): existence of a
  nonsingular `D`-minor when `p = 2` or `m ≥ D + e`, and span dimension `≥ (m - D).choose r`;
- **Proposition 1(3)** (`derivMinorSpan_j1_finrank_eq`): exact span dimension `m - e - 1` when
  `j = 1` and (`p = 2` or `r ≥ e + 1`);
- **Appendix B & Proposition 1(4)** (`mvPoly_exists_nonroot`, `exists_avoiding_hyperplanes`,
  `exists_fullSupport_momentKernel_large_field`): large-field full-support moment solution.
-/

namespace InfoTheory.PaperProofs.MdsConjectureDerivativeMinors

open scoped BigOperators

section DerivMinorFamily

variable {F : Type*} [Field F] [DecidableEq F]

/-- The derivative-minor function `f_H : RowIdx ι r → F` (Eq. (8) of the paper). -/
noncomputable def derivMinorFunc (p e : ℕ) (hp : 1 ≤ p) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → F) {r : ℕ} (H : Finset ι) : RowIdx ι r → F :=
  fun B =>
    if Disjoint B.1 H then
      derivSchurEval (F := F) p e hp ((Finset.univ \ (B.1 ∪ H)).image x)
    else 0

/-- **Proposition 1(1):** Every `f_H` (`|H| = j = m - r - D`) satisfies the moment equations. -/
theorem derivMinorFunc_mem_momentKernel (p : ℕ) [Fact (Nat.Prime p)] [CharP F p] (e : ℕ)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → F) (hx : Function.Injective x)
    {r j : ℕ} (hm : Fintype.card ι = r + derivDim p e + j)
    (H : Finset ι) (hH : H.card = j) :
    derivMinorFunc (F := F) p e (Nat.Prime.one_le Fact.out) x (r := r) H ∈ momentKernel x r e := by
  have hp1 : 1 ≤ p := Nat.Prime.one_le Fact.out
  intro S hS h hh
  by_cases hSH : Disjoint S H
  · let Aidx : Finset ι := Finset.univ \ (S ∪ H)
    have hAidx_card : Aidx.card = derivDim p e + 1 := by
      have hsub : S ∪ H ⊆ Finset.univ := Finset.subset_univ _
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, Finset.card_union_of_disjoint hSH, hH]
      omega
    let A : Finset F := Aidx.image x
    have hA_card : A.card = derivDim p e + 1 := by
      rw [Finset.card_image_of_injective _ hx, hAidx_card]
    have hsum_eq : (∑ b : ι, if hb : b ∉ S then
        derivMinorFunc (F := F) p e hp1 x H ⟨insert b S, by rw [Finset.card_insert_of_notMem hb, hS]⟩ *
          h.eval (x b) else 0) =
        ∑ y ∈ A, h.eval y * derivSchurEval (F := F) p e hp1 (A.erase y) := by
      rw [Finset.sum_image (fun a _ b _ hab => hx hab)]
      rw [← Finset.sum_subset (Finset.subset_univ Aidx)]
      · refine Finset.sum_congr rfl fun b hb => ?_
        have hbS : b ∉ S := fun h1 => (Finset.mem_sdiff.mp hb).2 (Finset.mem_union_left H h1)
        have hbH : b ∉ H := fun h1 => (Finset.mem_sdiff.mp hb).2 (Finset.mem_union_right S h1)
        have hdisj : Disjoint (insert b S) H := Finset.disjoint_insert_left.mpr ⟨hbH, hSH⟩
        simp only [hbS, not_false_eq_true, ↓reduceDIte, derivMinorFunc, hdisj, ↓reduceIte]
        have hset : (Finset.univ \ (insert b S ∪ H)).image x = A.erase (x b) := by
          ext y
          simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and,
            Finset.mem_union, Finset.mem_insert, Finset.mem_erase, A, Aidx]
          constructor
          · rintro ⟨c, hc, rfl⟩
            refine ⟨fun hEq => hc (Or.inl (Or.inl (hx hEq))), c, ?_, rfl⟩
            tauto
          · rintro ⟨hne, c, hc, rfl⟩
            refine ⟨c, ?_, rfl⟩
            rintro ((rfl | h1) | h2)
            · exact hne rfl
            · exact hc (Or.inl h1)
            · exact hc (Or.inr h2)
        rw [hset, mul_comm]
      · intro b _ hb
        by_cases hbS : b ∈ S
        · simp [hbS]
        · have hbH : b ∈ H := by
            by_contra hbH
            exact hb (Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, by simp [hbS, hbH]⟩)
          have hndisj : ¬ Disjoint (insert b S) H := by
            intro hdisj
            exact Finset.disjoint_left.mp hdisj (Finset.mem_insert_self b S) hbH
          simp [hbS, derivMinorFunc, hndisj]
    rw [hsum_eq]
    exact deriv_minor_moment_identity p e A hA_card h hh
  · refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : b ∉ S
    · simp only [hb, not_false_eq_true, ↓reduceDIte]
      have hndisj : ¬ Disjoint (insert b S) H := fun h => hSH (h.mono_left (Finset.subset_insert b S))
      simp [derivMinorFunc, hndisj]
    · simp [hb]

/-- **Proposition 1(2a):** Whenever `p = 2` or `m ≥ D + e` (and `D ≤ m`), there exists a
`D`-subset `C ⊆ ι` with `c(x(C)) ≠ 0`. -/
lemma exists_nonzero_derivSchur (p : ℕ) [Fact (Nat.Prime p)] [CharP F p] (e : ℕ)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → F) (hx : Function.Injective x)
    (hD_le : derivDim p e ≤ Fintype.card ι)
    (hcond : p = 2 ∨ derivDim p e + e ≤ Fintype.card ι) :
    ∃ C : Finset ι, C.card = derivDim p e ∧
      derivSchurEval (F := F) p e (Nat.Prime.one_le Fact.out) (C.image x) ≠ 0 := by
  have hp2 : 2 ≤ p := Nat.Prime.two_le Fact.out
  have hp1 : 1 ≤ p := by omega
  rcases hcond with rfl | hm_ge
  · rcases Finset.exists_subset_card_eq (by simpa using hD_le : derivDim 2 e ≤ (Finset.univ : Finset ι).card) with
      ⟨C, _, hC⟩
    refine ⟨C, hC, ?_⟩
    exact derivSchurEval_char_two_ne_zero e (C.image x) (by rw [Finset.card_image_of_injective _ hx, hC])
  · -- The `D × m` matrix `A_{a, u} = (x u)^{i_a}` has linearly independent rows (subset of `m × m` Vandermonde)
    let m := Fintype.card ι
    let D := derivDim p e
    let eι : Fin m ≃ ι := (Fintype.equivFin ι).symm
    let V : Matrix (Fin m) (Fin m) F := (Matrix.vandermonde (fun k => x (eι k))).transpose
    have hV_det : V.det ≠ 0 := by
      rw [Matrix.det_transpose, Matrix.det_vandermonde]
      refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
      exact sub_ne_zero.mpr (fun hEq => ne_of_lt (Finset.mem_Ioi.mp hj) (eι.injective (hx hEq.symm)))
    -- Row embedding `Fin D ↪ Fin m` given by `a ↦ ⟨derivExp p e hp1 a, ...⟩`
    have hexp_lt : ∀ a : Fin D, derivExp p e hp1 a < m := by
      intro a
      have hle := derivExp_le p e hp2 a
      have hDpos : 1 ≤ D := Nat.mul_pos (by omega) (Nat.succ_pos e)
      omega
    let rowEmb : Fin D ↪ Fin m :=
      ⟨fun a => ⟨derivExp p e hp1 a, hexp_lt a⟩,
       fun a₁ a₂ h => (derivExp p e hp1).injective (congr_arg Fin.val h)⟩
    let A : Matrix (Fin D) (Fin m) F := fun a k => x (eι k) ^ derivExp p e hp1 a
    -- Rows of `A` are linearly independent because rows of `V` are linearly independent
    have hrows_indep : LinearIndependent F (fun a : Fin D => A a) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc a
      let cFull : Fin m → F := fun r =>
        if hr : ∃ a' : Fin D, rowEmb a' = r then c hr.choose else 0
      have hmv : V.transpose.mulVec cFull = 0 := by
        ext k
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply]
        have hsum : (∑ r : Fin m, V r k * cFull r) = ∑ a' : Fin D, c a' * A a' k := by
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image rowEmb))]
          · rw [Finset.sum_image (fun _ _ _ _ h => rowEmb.injective h)]
            refine Finset.sum_congr rfl fun a' _ => ?_
            have hex : ∃ b : Fin D, rowEmb b = rowEmb a' := ⟨a', rfl⟩
            have hch : hex.choose = a' := rowEmb.injective hex.choose_spec
            have hVA : V (rowEmb a') k = A a' k := rfl
            simp only [cFull, dif_pos hex, hch, hVA]
            ring
          · intro r _ hr
            have hnot : ¬ ∃ a' : Fin D, rowEmb a' = r := by
              rintro ⟨a', rfl⟩; exact hr (Finset.mem_image_of_mem _ (Finset.mem_univ _))
            simp [cFull, hnot]
        rw [hsum]
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congr_fun hc k
      have hVT_det : V.transpose.det ≠ 0 := by rwa [Matrix.det_transpose]
      have hcFull0 := Matrix.eq_zero_of_mulVec_eq_zero hVT_det hmv
      have ha0 := congr_fun hcFull0 (rowEmb a)
      have hex : ∃ a' : Fin D, rowEmb a' = rowEmb a := ⟨a, rfl⟩
      have hch : hex.choose = a := rowEmb.injective hex.choose_spec
      simpa [cFull, dif_pos hex, hch] using ha0
    -- Column rank of `A` equals row rank `= D`, so `∃ D` linearly independent columns
    have hrankA : Module.finrank F (LinearMap.range A.mulVecLin) = D := by
      -- `Aᵀ.mulVecLin` is injective because rows of `A` are linearly independent
      have hker0 : LinearMap.ker A.transpose.mulVecLin = ⊥ := by
        rw [LinearMap.ker_eq_bot']
        intro c hc
        ext a
        apply Fintype.linearIndependent_iff.mp hrows_indep c _ a
        ext k
        have hk := congr_fun hc k
        simpa [Matrix.mulVecLin_apply, Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm] using hk
      have hrankT : A.transpose.rank = D := by
        unfold Matrix.rank
        have hrn := LinearMap.finrank_range_add_finrank_ker A.transpose.mulVecLin
        rw [hker0, finrank_bot, add_zero, Module.finrank_pi] at hrn
        simpa using hrn
      have hrank_eq : A.rank = A.transpose.rank := (Matrix.rank_transpose A).symm
      rw [← hrank_eq] at hrankT
      exact hrankT
    -- Extract `D` linearly independent columns from `Set.range (fun k => A · k)`
    have hspan : Submodule.span F (Set.range fun k : Fin m => fun a : Fin D => A a k) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      have hrange_eq : Submodule.span F (Set.range fun k : Fin m => fun a : Fin D => A a k) =
          LinearMap.range A.mulVecLin := by
        ext v
        simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
        constructor
        · intro hv
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
          · rintro _ ⟨k, rfl⟩
            refine ⟨Pi.single k 1, ?_⟩
            ext a; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
          · exact ⟨0, by simp⟩
          · rintro _ _ _ _ ⟨x₁, rfl⟩ ⟨x₂, rfl⟩; exact ⟨x₁ + x₂, by simp [Matrix.mulVec_add]⟩
          · rintro r _ _ ⟨x₁, rfl⟩; exact ⟨r • x₁, by simp [Matrix.mulVec_smul]⟩
        · rintro ⟨w, rfl⟩
          have hvec : A.mulVec w = ∑ k : Fin m, w k • (fun a : Fin D => A a k) := by
            ext a; simp [Matrix.mulVec, dotProduct, mul_comm]
          rw [hvec]
          exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
      rw [hrange_eq, hrankA, Module.finrank_pi, Fintype.card_fin]
    rcases exists_linearIndependent F (Set.range fun k : Fin m => fun a : Fin D => A a k) with
      ⟨s, hs_sub, hs_span, hs_indep⟩
    have hs_top : Submodule.span F s = ⊤ := by rw [← hspan]; exact le_antisymm (Submodule.span_mono hs_sub) (by rw [hs_span])
    have hs_fin : s.Finite := (Set.finite_range _).subset hs_sub
    letI : Fintype s := hs_fin.fintype
    have hs_card : Fintype.card s = D := by
      have hb : Module.Basis s F (Fin D → F) :=
        Module.Basis.mk hs_indep (by rw [Subtype.range_coe_subtype, Set.setOf_mem_eq, hs_top])
      have h := Module.finrank_eq_card_basis hb
      simpa [Module.finrank_pi] using h.symm
    let eS : Fin D ≃ s := (Fintype.equivFinOfCardEq hs_card).symm
    let colIdx : Fin D → Fin m := fun b => (hs_sub (eS b).2).choose
    have hcolIdx_spec : ∀ b : Fin D, (fun a : Fin D => A a (colIdx b)) = (eS b).1 :=
      fun b => (hs_sub (eS b).2).choose_spec
    have hcol_indep : LinearIndependent F (fun b : Fin D => fun a : Fin D => A a (colIdx b)) := by
      have h1 : LinearIndependent F (fun b : Fin D => (eS b).1) :=
        hs_indep.comp eS eS.injective
      have hfun : (fun b : Fin D => fun a : Fin D => A a (colIdx b)) = fun b : Fin D => (eS b).1 :=
        funext hcolIdx_spec
      rwa [hfun]
    have hcol_inj : Function.Injective colIdx := by
      intro b₁ b₂ hEq
      have h1 : (eS b₁).1 = (eS b₂).1 := by rw [← hcolIdx_spec b₁, ← hcolIdx_spec b₂, hEq]
      exact eS.injective (Subtype.ext h1)
    have hdet_ne : Matrix.det (Matrix.of fun a b : Fin D => A a (colIdx b)) ≠ 0 := by
      let M : Matrix (Fin D) (Fin D) F := Matrix.of fun a b => A a (colIdx b)
      have hkerM : LinearMap.ker M.mulVecLin = ⊥ := by
        rw [LinearMap.ker_eq_bot']
        intro w hw
        ext b
        apply Fintype.linearIndependent_iff.mp hcol_indep w _ b
        ext a
        have ha := congr_fun hw a
        simpa [M, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, mul_comm] using ha
      rcases M.mulVecLin.exists_leftInverse_of_injective hkerM with ⟨L, hLM⟩
      let N : Matrix (Fin D) (Fin D) F := LinearMap.toMatrix' L
      have hNM : N * M = 1 := by
        ext i j
        have h1 := congr_fun (LinearMap.congr_fun hLM (Pi.single j (1 : F))) i
        simp only [LinearMap.comp_apply, LinearMap.id_apply, Matrix.mulVecLin_apply] at h1
        have hL : L (M.mulVec (Pi.single j (1 : F))) i = ∑ k : Fin D, N i k * M.mulVec (Pi.single j (1 : F)) k := by
          have h := congr_fun (LinearMap.toMatrix'_mulVec L (M.mulVec (Pi.single j (1 : F)))) i
          exact h.symm
        rw [hL] at h1
        have hMcol : ∀ k : Fin D, M.mulVec (Pi.single j (1 : F)) k = M k j := by
          intro k; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
        simp_rw [hMcol] at h1
        simpa [Matrix.mul_apply, Matrix.one_apply, Pi.single_apply, eq_comm] using h1
      intro h0
      have hdet := congr_arg Matrix.det hNM
      rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at hdet
      exact zero_ne_one hdet
    let C : Finset ι := Finset.univ.image (fun b : Fin D => eι (colIdx b))
    have hg_inj : Function.Injective (fun b : Fin D => x (eι (colIdx b))) :=
      hx.comp (eι.injective.comp hcol_inj)
    have hC_card : C.card = D := by
      have hinj : Function.Injective (fun b : Fin D => eι (colIdx b)) := eι.injective.comp hcol_inj
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    have himg : Finset.univ.image (fun b : Fin D => x (eι (colIdx b))) = C.image x := by
      ext y; simp [C]
    refine ⟨C, hC_card, ?_⟩
    intro hc0
    have hprod := derivSchurEval_mul_vandermonde (F := F) p e hp1 (C.image x)
      (fun b => x (eι (colIdx b))) hg_inj himg
    rw [hc0, mul_zero] at hprod
    exact hdet_ne hprod.symm

/-- **Proposition 1(2b):** Diagonal linear independence gives
`dim_F span_F {f_H : |H| = j} ≥ (m - D).choose r = (r + j).choose j`. -/
theorem derivMinorSpan_finrank_ge (p : ℕ) [Fact (Nat.Prime p)] [CharP F p] (e : ℕ)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → F) (hx : Function.Injective x)
    {r j : ℕ} (hm : Fintype.card ι = r + derivDim p e + j)
    (hcond : p = 2 ∨ derivDim p e + e ≤ Fintype.card ι) :
    (Fintype.card ι - derivDim p e).choose r ≤
      Module.finrank F (Submodule.span F (Set.range
        fun H : {H : Finset ι // H.card = j} =>
          derivMinorFunc (F := F) p e (Nat.Prime.one_le Fact.out) x (r := r) H.1)) := by
  have hp1 : 1 ≤ p := Nat.Prime.one_le Fact.out
  rcases exists_nonzero_derivSchur (F := F) p e x hx (by omega) hcond with ⟨C, hC, hc_ne⟩
  let Idx := {H : Finset ι // H ⊆ Finset.univ \ C ∧ H.card = j}
  have hcard_idx : Fintype.card Idx = (Fintype.card ι - derivDim p e).choose r := by
    have heq : Fintype.card Idx = ((Finset.univ \ C).powersetCard j).card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun H => ⟨H.1, Finset.mem_powersetCard.mpr H.2⟩
          invFun := fun H => ⟨H.1, Finset.mem_powersetCard.mp H.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [heq, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ C),
        Finset.card_univ, hC]
    have hsub : Fintype.card ι - derivDim p e = r + j := by omega
    rw [hsub, Nat.choose_symm_add]
  -- Prove `{f_H : H ∈ Idx}` is linearly independent by evaluating on `B_H = univ \ (C ∪ H)`
  let v : Idx → (RowIdx ι r → F) := fun H => derivMinorFunc (F := F) p e hp1 x H.1
  have hv_indep : LinearIndependent F v := by
    rw [Fintype.linearIndependent_iff]
    intro w hw H
    have hCH : Disjoint C H.1 := Disjoint.mono_right H.2.1 Finset.disjoint_sdiff
    let BH : RowIdx ι r := ⟨Finset.univ \ (C ∪ H.1), by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Finset.card_union_of_disjoint hCH, hC, H.2.2]
      omega⟩
    have hval := congr_fun hw BH
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hval
    rw [Finset.sum_eq_single H] at hval
    · have hdisjBH : Disjoint BH.1 H.1 := by
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        exact (Finset.mem_sdiff.mp hy1).2 (Finset.mem_union_right C hy2)
      have hcompl : Finset.univ \ (BH.1 ∪ H.1) = C := by
        ext y
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, BH]
        by_cases hyC : y ∈ C <;> by_cases hyH : y ∈ H.1
        · exact absurd hyH (Finset.disjoint_left.mp hCH hyC)
        · simp [hyC, hyH]
        · simp [hyC, hyH]
        · simp [hyC, hyH]
      have hvBH : v H BH = derivSchurEval (F := F) p e hp1 (C.image x) := by
        simp [v, derivMinorFunc, hdisjBH, hcompl]
      rw [hvBH] at hval
      exact (mul_eq_zero.mp hval).resolve_right hc_ne
    · intro H' _ hne
      have hnot_sub : ¬ H'.1 ⊆ H.1 := by
        intro hsub
        apply hne
        exact Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [H.2.2, H'.2.2]))
      rcases Finset.not_subset.mp hnot_sub with ⟨y, hyH', hyH⟩
      have hyC : y ∉ C := (Finset.mem_sdiff.mp (H'.2.1 hyH')).2
      have hyBH : y ∈ BH.1 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, by simp [hyC, hyH]⟩
      have hndisj : ¬ Disjoint BH.1 H'.1 := fun hd => Finset.disjoint_left.mp hd hyBH hyH'
      simp [v, derivMinorFunc, hndisj]
    · intro h; exact absurd (Finset.mem_univ H) h
  -- Embed `v` into the span of all `f_H`
  let S := Submodule.span F (Set.range
    fun H : {H : Finset ι // H.card = j} => derivMinorFunc (F := F) p e hp1 x (r := r) H.1)
  let vS : Idx → S := fun H => ⟨v H, Submodule.subset_span ⟨⟨H.1, H.2.2⟩, rfl⟩⟩
  have hvS_indep : LinearIndependent F vS := hv_indep.of_comp S.subtype
  have hle := hvS_indep.fintype_card_le_finrank
  rwa [hcard_idx] at hle

/-- Univariate polynomial `q_a(T) = c(C \ {a}, T)` obtained by substituting `T` for the `a`-slot
of `derivSchurPoly`. -/
noncomputable def derivSchurSlotPoly (p e : ℕ) (hp : 1 ≤ p) {ι : Type*} [DecidableEq ι]
    (x : ι → F) (C : Finset ι) (hC : C.card = derivDim p e) (a : ι) : Polynomial F :=
  let eC : Fin (derivDim p e) ≃ C := (C.equivFinOfCardEq hC).symm
  MvPolynomial.aeval
    (fun k : Fin (derivDim p e) =>
      if (eC k).1 = a then Polynomial.X else Polynomial.C (x (eC k).1))
    (derivSchurPoly F p e hp)

lemma derivSchurSlotPoly_natDegree_le (p e : ℕ) (hp : 2 ≤ p) {ι : Type*} [DecidableEq ι]
    (x : ι → F) (C : Finset ι) (hC : C.card = derivDim p e) (a : ι) (ha : a ∈ C) :
    (derivSchurSlotPoly (F := F) p e (by omega) x C hC a).natDegree ≤ e := by
  let D := derivDim p e
  let eC : Fin D ≃ C := (C.equivFinOfCardEq hC).symm
  let k₀ : Fin D := eC.symm ⟨a, ha⟩
  have hk₀_iff : ∀ k : Fin D, (eC k).1 = a ↔ k = k₀ := by
    intro k
    constructor
    · intro h
      have hsub : eC k = ⟨a, ha⟩ := Subtype.ext h
      exact eC.injective (by simp [k₀, hsub])
    · rintro rfl; simp [k₀]
  unfold derivSchurSlotPoly
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
  refine Finset.sup_le fun m hm => ?_
  refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
  refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
  have hsum : (∑ k : Fin D, ((if (eC k).1 = a then Polynomial.X else Polynomial.C (x (eC k).1)) ^ m k).natDegree) ≤ m k₀ := by
    rw [Finset.sum_eq_single k₀]
    · simp only [hk₀_iff k₀, ↓reduceIte, Polynomial.natDegree_X_pow, le_refl]
    · intro k _ hne
      have hne' : (eC k).1 ≠ a := fun h => hne ((hk₀_iff k).mp h)
      simp [hne', ← map_pow]
    · intro h; exact absurd (Finset.mem_univ k₀) h
  refine le_trans hsum ?_
  have hdeg := derivSchurPoly_degreeOf_le (F := F) p e hp k₀
  exact le_trans (MvPolynomial.degreeOf_le_iff.mp hdeg m hm) le_rfl

lemma derivSchurSlotPoly_eval (p e : ℕ) (hp : 1 ≤ p) {ι : Type*} [DecidableEq ι]
    (x : ι → F) (hx : Function.Injective x) (C : Finset ι) (hC : C.card = derivDim p e)
    (a : ι) (ha : a ∈ C) (y : ι) (hy : y ∉ C.erase a) :
    (derivSchurSlotPoly (F := F) p e hp x C hC a).eval (x y) =
      derivSchurEval (F := F) p e hp ((insert y (C.erase a)).image x) := by
  let D := derivDim p e
  let eC : Fin D ≃ C := (C.equivFinOfCardEq hC).symm
  let g : Fin D → F := fun k => if (eC k).1 = a then x y else x (eC k).1
  have hev : (derivSchurSlotPoly (F := F) p e hp x C hC a).eval (x y) =
      MvPolynomial.aeval g (derivSchurPoly F p e hp) := by
    unfold derivSchurSlotPoly
    let L : MvPolynomial (Fin D) F →ₐ[F] F :=
      (Polynomial.aeval (x y)).comp (MvPolynomial.aeval fun k : Fin D =>
        if (eC k).1 = a then Polynomial.X else Polynomial.C (x (eC k).1))
    change L (derivSchurPoly F p e hp) = MvPolynomial.aeval g (derivSchurPoly F p e hp)
    congr 1
    apply MvPolynomial.algHom_ext
    intro k
    by_cases hk : (eC k).1 = a <;> simp [L, g, hk]
  rw [hev]
  symm
  refine derivSchurEval_eq_aeval p e hp _ g ?_ ?_
  · intro k₁ k₂ hEq
    by_cases h1 : (eC k₁).1 = a <;> by_cases h2 : (eC k₂).1 = a
    · exact eC.injective (Subtype.ext (h1.trans h2.symm))
    · simp only [g, h1, h2, ↓reduceIte] at hEq
      have hy_mem : y ∈ C.erase a := by rw [hx hEq]; exact Finset.mem_erase.mpr ⟨h2, (eC k₂).2⟩
      exact absurd hy_mem hy
    · simp only [g, h1, h2, ↓reduceIte] at hEq
      have hy_mem : y ∈ C.erase a := by rw [← hx hEq]; exact Finset.mem_erase.mpr ⟨h1, (eC k₁).2⟩
      exact absurd hy_mem hy
    · simp only [g, h1, h2, ↓reduceIte] at hEq
      exact eC.injective (Subtype.ext (hx hEq))
  · ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨k, rfl⟩
      by_cases hk : (eC k).1 = a
      · exact ⟨y, Or.inl rfl, by simp [g, hk]⟩
      · exact ⟨(eC k).1, Or.inr ⟨hk, (eC k).2⟩, by simp [g, hk]⟩
    · rintro ⟨w, (rfl | ⟨hne, hwC⟩), rfl⟩
      · refine ⟨eC.symm ⟨a, ha⟩, ?_⟩
        simp [g]
      · refine ⟨eC.symm ⟨w, hwC⟩, ?_⟩
        simp [g, hne]

/-- **Proposition 1(3) (Exact Span at `j = 1`):**
When `j = 1` (`m = r + D + 1`) and either `p = 2` or `r ≥ e + 1`,
`dim_F span_F {f_{y} : y ∈ ι} = m - e - 1`. -/
theorem derivMinorSpan_j1_finrank_eq (p : ℕ) [Fact (Nat.Prime p)] [CharP F p] (e : ℕ)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → F) (hx : Function.Injective x)
    {r : ℕ} (hr : 1 ≤ r) (hm : Fintype.card ι = r + derivDim p e + 1)
    (hcond : p = 2 ∨ e + 1 ≤ r) :
    Module.finrank F (Submodule.span F (Set.range
      fun y : ι => derivMinorFunc (F := F) p e (Nat.Prime.one_le Fact.out) x (r := r) {y})) =
      Fintype.card ι - e - 1 := by
  have hp2 : 2 ≤ p := Nat.Prime.two_le Fact.out
  have hp1 : 1 ≤ p := by omega
  let D := derivDim p e
  have hDge : e + 1 ≤ D := by
    unfold D derivDim
    exact Nat.le_mul_of_pos_left (e + 1) (by omega)
  let Φ : (ι → F) →ₗ[F] (RowIdx ι r → F) :=
    { toFun := fun w B => ∑ y : ι, w y * derivMinorFunc (F := F) p e hp1 x {y} B
      map_add' := fun w₁ w₂ => by ext B; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c w => by
        ext B; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by ring }
  have hrange_eq : LinearMap.range Φ = Submodule.span F (Set.range
      fun y : ι => derivMinorFunc (F := F) p e hp1 x (r := r) {y}) := by
    ext v
    simp only [LinearMap.mem_range]
    constructor
    · rintro ⟨w, rfl⟩
      have hvec : Φ w = ∑ y : ι, w y • derivMinorFunc (F := F) p e hp1 x (r := r) {y} := by
        ext B; simp [Φ]
      rw [hvec]
      exact Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨y, rfl⟩)
    · intro hv
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨y, rfl⟩
        refine ⟨Pi.single y 1, ?_⟩
        ext B; simp [Φ, Pi.single_apply]
      · exact ⟨0, map_zero Φ⟩
      · rintro _ _ _ _ ⟨w₁, rfl⟩ ⟨w₂, rfl⟩; exact ⟨w₁ + w₂, map_add Φ w₁ w₂⟩
      · rintro c _ _ ⟨w₁, rfl⟩; exact ⟨c • w₁, map_smul Φ c w₁⟩
  -- Polynomial evaluation map `ev : (Fin (e + 1) → F) →ₗ[F] (ι → F)`
  let ev : (Fin (e + 1) → F) →ₗ[F] (ι → F) :=
    { toFun := fun c y => ∑ d : Fin (e + 1), c d * x y ^ d.val
      map_add' := fun c₁ c₂ => by ext y; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun s c => by
        ext y; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => by ring }
  have hev_inj : LinearMap.ker ev = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    let h : Polynomial F := ∑ d : Fin (e + 1), Polynomial.C (c d) * Polynomial.X ^ d.val
    have hh_deg : h.natDegree < (Finset.univ.image x).card := by
      rw [Finset.card_image_of_injective _ hx, Finset.card_univ]
      have hle : h.natDegree ≤ e := by
        refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun d _ => ?_)
        exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp; omega)
      omega
    have hh_zero : h = 0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' h
      (Finset.univ.image x) (fun z hz => by
        rcases Finset.mem_image.mp hz with ⟨y, _, rfl⟩
        have hy := congr_fun hc y
        change (Polynomial.evalRingHom (x y)) h = 0
        simpa [h, ev, map_sum, map_mul] using hy) hh_deg
    ext d
    have hd := congr_arg (Polynomial.lcoeff F d.val) hh_zero
    simp only [h, map_sum, map_zero, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow] at hd
    rw [Finset.sum_eq_single d] at hd
    · simpa using hd
    · intro d' _ hne; simp [Fin.val_ne_of_ne hne.symm]
    · intro hnot; exact absurd (Finset.mem_univ d) hnot
  have hfinrank_ev : Module.finrank F (LinearMap.range ev) = e + 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker ev
    rw [hev_inj, finrank_bot, add_zero, Module.finrank_pi] at hrn
    simpa using hrn
  -- Show `range ev ≤ ker Φ` by Lemma 3
  have hev_le_ker : LinearMap.range ev ≤ LinearMap.ker Φ := by
    rintro _ ⟨c, rfl⟩
    rw [LinearMap.mem_ker]
    ext B
    let h : Polynomial F := ∑ d : Fin (e + 1), Polynomial.C (c d) * Polynomial.X ^ d.val
    have hh : h.natDegree ≤ e := by
      refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun d _ => ?_)
      exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp; omega)
    let Aidx : Finset ι := Finset.univ \ B.1
    have hAidx : Aidx.card = D + 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, B.2]; omega
    let A : Finset F := Aidx.image x
    have hA : A.card = D + 1 := by rw [Finset.card_image_of_injective _ hx, hAidx]
    have hsum : Φ (ev c) B = ∑ z ∈ A, h.eval z * derivSchurEval (F := F) p e hp1 (A.erase z) := by
      rw [Finset.sum_image (fun a _ b _ hab => hx hab)]
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk]
      rw [← Finset.sum_subset (Finset.subset_univ Aidx)]
      · refine Finset.sum_congr rfl fun y hy => ?_
        have hyB : y ∉ B.1 := (Finset.mem_sdiff.mp hy).2
        have hdisj : Disjoint B.1 {y} := Finset.disjoint_singleton_right.mpr hyB
        have hcompl : (Finset.univ \ (B.1 ∪ {y})).image x = A.erase (x y) := by
          ext z
          simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and,
            Finset.mem_union, Finset.mem_singleton, Finset.mem_erase, A, Aidx]
          constructor
          · rintro ⟨w, hw, rfl⟩
            exact ⟨fun hEq => hw (Or.inr (hx hEq)), w, fun h1 => hw (Or.inl h1), rfl⟩
          · rintro ⟨hne, w, hw, rfl⟩
            exact ⟨w, by rintro (h1 | rfl); exacts [hw h1, hne rfl], rfl⟩
        have heval : ev c y = h.eval (x y) := by
          change _ = (Polynomial.evalRingHom (x y)) h
          simp [ev, h, map_sum, map_mul]
        rw [heval]
        simp only [derivMinorFunc, hdisj, ↓reduceIte, hcompl]
      · intro y _ hy
        have hyB : y ∈ B.1 := by
          by_contra hyB; exact hy (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyB⟩)
        have hndisj : ¬ Disjoint B.1 {y} := fun hd => Finset.disjoint_singleton_right.mp hd hyB
        simp [derivMinorFunc, hndisj]
    rw [hsum]
    exact deriv_minor_moment_identity p e A hA h hh
  -- Helper: any `w ∈ ker Φ` satisfies `∑_{b ∈ A} w_b c(A \ {b}) = 0` for every `(D + 1)`-subset `A`
  have hker_rel : ∀ (w : ι → F), w ∈ LinearMap.ker Φ →
      ∀ Aidx : Finset ι, Aidx.card = D + 1 →
        ∑ b ∈ Aidx, w b * derivSchurEval (F := F) p e hp1 ((Aidx.erase b).image x) = 0 := by
    intro w hw Aidx hAidx
    let B : RowIdx ι r := ⟨Finset.univ \ Aidx, by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hAidx]; omega⟩
    have hB := congr_fun (LinearMap.mem_ker.mp hw) B
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hB
    rw [← Finset.sum_subset (Finset.subset_univ Aidx)] at hB
    · convert hB using 2 with b hb
      have hbB : b ∉ B.1 := fun h => (Finset.mem_sdiff.mp h).2 hb
      have hdisj : Disjoint B.1 {b} := Finset.disjoint_singleton_right.mpr hbB
      have hcompl : Finset.univ \ (B.1 ∪ {b}) = Aidx.erase b := by
        ext y
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_singleton, Finset.mem_erase, B]
        tauto
      simp only [derivMinorFunc, hdisj, ↓reduceIte, hcompl]
    · intro y _ hy
      have hyB : y ∈ B.1 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩
      have hndisj : ¬ Disjoint B.1 {y} := fun hd => Finset.disjoint_singleton_right.mp hd hyB
      simp [derivMinorFunc, hndisj]
  -- Pick `C : Finset ι` (`C.card = D`) with `c(C.image x) ≠ 0`
  have hcond2 : p = 2 ∨ D + e ≤ Fintype.card ι := by
    rcases hcond with h2 | hr'
    · exact Or.inl h2
    · exact Or.inr (by omega)
  rcases exists_nonzero_derivSchur (F := F) p e x hx (by omega) hcond2 with ⟨C, hC, hcC⟩
  -- For any `C'` with `c(C') ≠ 0` and any `w ∈ ker Φ`, `w` agrees with `h_{C'}` on `univ \ C'`
  have hw_interp : ∀ (C' : Finset ι) (hC' : C'.card = D),
      derivSchurEval (F := F) p e hp1 (C'.image x) ≠ 0 →
      ∀ (w : ι → F), w ∈ LinearMap.ker Φ →
        ∃ hC'poly : Polynomial F, hC'poly.natDegree ≤ e ∧
          ∀ y : ι, y ∉ C' → w y = hC'poly.eval (x y) := by
    intro C' hC' hcC' w hw
    let hpoly : Polynomial F :=
      Polynomial.C (-(derivSchurEval (F := F) p e hp1 (C'.image x))⁻¹) *
        ∑ a ∈ C', Polynomial.C (w a) * derivSchurSlotPoly (F := F) p e hp1 x C' hC' a
    refine ⟨hpoly, ?_, ?_⟩
    · refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
      refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun a ha => ?_)
      exact le_trans (Polynomial.natDegree_C_mul_le _ _)
        (derivSchurSlotPoly_natDegree_le p e hp2 x C' hC' a ha)
    · intro y hy
      have hrel := hker_rel w hw (insert y C') (by rw [Finset.card_insert_of_notMem hy, hC'])
      rw [Finset.sum_insert hy, Finset.erase_insert hy] at hrel
      have hrest : (∑ a ∈ C', w a * derivSchurEval (F := F) p e hp1 (((insert y C').erase a).image x)) =
          ∑ a ∈ C', w a * (derivSchurSlotPoly (F := F) p e hp1 x C' hC' a).eval (x y) := by
        refine Finset.sum_congr rfl fun a ha => ?_
        congr 1
        have herase : (insert y C').erase a = insert y (C'.erase a) := by
          ext z; simp only [Finset.mem_erase, Finset.mem_insert]
          by_cases hza : z = a
          · subst hza
            have hay : z ≠ y := fun h => hy (h ▸ ha)
            simp [hay]
          · simp [hza]
        rw [herase]
        exact (derivSchurSlotPoly_eval p e hp1 x hx C' hC' a ha y (fun h => hy (Finset.mem_erase.mp h).2)).symm
      rw [hrest] at hrel
      have heval_h : hpoly.eval (x y) = (-(derivSchurEval (F := F) p e hp1 (C'.image x))⁻¹) *
          ∑ a ∈ C', w a * (derivSchurSlotPoly (F := F) p e hp1 x C' hC' a).eval (x y) := by
        simp only [hpoly, Polynomial.eval_mul, Polynomial.eval_C]
        congr 1
        change (Polynomial.evalRingHom (x y)) _ = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun a _ => by simp
      rw [heval_h]
      have hsol : w y * derivSchurEval (F := F) p e hp1 (C'.image x) =
          -(∑ a ∈ C', w a * (derivSchurSlotPoly (F := F) p e hp1 x C' hC' a).eval (x y)) :=
        eq_neg_of_add_eq_zero_left hrel
      calc
        w y = (derivSchurEval (F := F) p e hp1 (C'.image x))⁻¹ *
              (w y * derivSchurEval (F := F) p e hp1 (C'.image x)) := by
              rw [← mul_assoc, mul_comm _ (w y), mul_assoc, inv_mul_cancel₀ hcC', mul_one]
        _ = (-(derivSchurEval (F := F) p e hp1 (C'.image x))⁻¹) *
              ∑ a ∈ C', w a * (derivSchurSlotPoly (F := F) p e hp1 x C' hC' a).eval (x y) := by
              rw [hsol]; ring
  -- Now prove `finrank (ker Φ) = e + 1` in both cases
  have hker_finrank : Module.finrank F (LinearMap.ker Φ) = e + 1 := by
    rcases hcond with rfl | hr_ge
    · -- Case `p = 2`: `D = e + 1`, and restriction to `C` is injective on `ker Φ`
      have hD_eq : derivDim 2 e = e + 1 := by simp [derivDim]
      let res : LinearMap.ker Φ →ₗ[F] (C → F) :=
        { toFun := fun w c => w.1 c.1
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hres_inj : LinearMap.ker res = ⊥ := by
        rw [LinearMap.ker_eq_bot']
        intro w hw
        ext y
        by_cases hyC : y ∈ C
        · exact congr_fun hw ⟨y, hyC⟩
        · have hrel := hker_rel w.1 w.2 (insert y C) (by rw [Finset.card_insert_of_notMem hyC, hC])
          rw [Finset.sum_insert hyC, Finset.erase_insert hyC] at hrel
          have hsum0 : ∑ a ∈ C, w.1 a * derivSchurEval (F := F) 2 e hp1 (((insert y C).erase a).image x) = 0 :=
            Finset.sum_eq_zero fun a ha => by
              have ha0 : w.1 a = 0 := congr_fun hw ⟨a, ha⟩
              rw [ha0, zero_mul]
          rw [hsum0, add_zero] at hrel
          exact (mul_eq_zero.mp hrel).resolve_right hcC
      have hle : Module.finrank F (LinearMap.ker Φ) ≤ e + 1 := by
        have hrn := LinearMap.finrank_range_add_finrank_ker res
        rw [hres_inj, finrank_bot, add_zero] at hrn
        have hle' := Submodule.finrank_le (LinearMap.range res)
        rw [hrn, Module.finrank_pi, Fintype.card_coe, hC, hD_eq] at hle'
        exact hle'
      have hge : e + 1 ≤ Module.finrank F (LinearMap.ker Φ) := by
        rw [← hfinrank_ev]
        exact Submodule.finrank_mono hev_le_ker
      omega
    · -- Case `r ≥ e + 1`: prove `ker Φ ≤ range ev` directly
      have hker_le : LinearMap.ker Φ ≤ LinearMap.range ev := by
        intro w hw
        rcases hw_interp C hC hcC w hw with ⟨hCpoly, hCdeg, hCagree⟩
        have hall : ∀ a : ι, w a = hCpoly.eval (x a) := by
          intro a
          by_cases haC : a ∈ C
          · let qa : Polynomial F := derivSchurSlotPoly (F := F) p e hp1 x C hC a
            have hqa_deg : qa.natDegree ≤ e := derivSchurSlotPoly_natDegree_le p e hp2 x C hC a haC
            have hqa_ne : qa ≠ 0 := by
              intro h0
              have hev_a := derivSchurSlotPoly_eval p e hp1 x hx C hC a haC a (Finset.notMem_erase a C)
              rw [Finset.insert_erase haC] at hev_a
              have hev_qa : qa.eval (x a) = 0 := by rw [h0, Polynomial.eval_zero]
              rw [hev_qa] at hev_a
              exact hcC hev_a.symm
            -- `qa` has at most `e` roots, while `|univ \ C| = r + 1 > e`
            have hex_y0 : ∃ y₀ ∈ Finset.univ \ C, qa.eval (x y₀) ≠ 0 := by
              by_contra hall0
              push Not at hall0
              have hlt : qa.natDegree < ((Finset.univ \ C).image x).card := by
                rw [Finset.card_image_of_injective _ hx, Finset.card_sdiff_of_subset (Finset.subset_univ C),
                    Finset.card_univ, hC]
                omega
              exact hqa_ne (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' qa
                ((Finset.univ \ C).image x) (fun z hz => by
                  rcases Finset.mem_image.mp hz with ⟨y₀, hy₀, rfl⟩
                  exact hall0 y₀ hy₀) hlt)
            rcases hex_y0 with ⟨y₀, hy₀, hqa_y0⟩
            have hy₀C : y₀ ∉ C := (Finset.mem_sdiff.mp hy₀).2
            let C' : Finset ι := insert y₀ (C.erase a)
            have hC'card : C'.card = D := by
              rw [Finset.card_insert_of_notMem (fun h => hy₀C (Finset.mem_erase.mp h).2),
                  Finset.card_erase_of_mem haC, hC]
              omega
            have hcC' : derivSchurEval (F := F) p e hp1 (C'.image x) ≠ 0 := by
              rwa [← derivSchurSlotPoly_eval p e hp1 x hx C hC a haC y₀ (fun h => hy₀C (Finset.mem_erase.mp h).2)]
            rcases hw_interp C' hC'card hcC' w hw with ⟨hC'poly, hC'deg, hC'agree⟩
            -- `hCpoly` and `hC'poly` agree on `univ \ insert y₀ C` of size `r ≥ e + 1`
            have hpoly_eq : hCpoly = hC'poly := by
              apply sub_eq_zero.mp
              refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (hCpoly - hC'poly)
                ((Finset.univ \ insert y₀ C).image x) ?_ ?_
              · intro z hz
                rcases Finset.mem_image.mp hz with ⟨u, hu, rfl⟩
                have hu1 : u ∉ C := fun h => (Finset.mem_sdiff.mp hu).2 (Finset.mem_insert_of_mem h)
                have hu2 : u ∉ C' := fun h => by
                  rcases Finset.mem_insert.mp h with hEq | h'
                  · exact (Finset.mem_sdiff.mp hu).2 (hEq ▸ Finset.mem_insert_self y₀ C)
                  · exact hu1 (Finset.mem_erase.mp h').2
                rw [Polynomial.eval_sub, ← hCagree u hu1, ← hC'agree u hu2, sub_self]
              · rw [Finset.card_image_of_injective _ hx, Finset.card_sdiff_of_subset (Finset.subset_univ _),
                    Finset.card_univ, Finset.card_insert_of_notMem hy₀C, hC]
                have hsub_deg := Polynomial.natDegree_sub_le hCpoly hC'poly
                omega
            have haC' : a ∉ C' := by
              intro h
              rcases Finset.mem_insert.mp h with rfl | h'
              · exact hy₀C haC
              · exact (Finset.mem_erase.mp h').1 rfl
            rw [hC'agree a haC', ← hpoly_eq]
          · exact hCagree a haC
        refine ⟨fun d : Fin (e + 1) => hCpoly.coeff d.val, ?_⟩
        ext y
        rw [hall y]
        simp only [ev, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hCdeg),
            Fin.sum_univ_eq_sum_range (fun d => hCpoly.coeff d * x y ^ d)]
      rw [le_antisymm hker_le hev_le_ker, hfinrank_ev]
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  rw [hrange_eq, hker_finrank, Module.finrank_pi] at hrn
  omega

end DerivMinorFamily

section AppendixB

variable {F : Type*} [Field F] [DecidableEq F]

/-- **Appendix B (Multivariate Nonvanishing / Combinatorial Nullstellensatz):**
If `P ∈ F[T_0, ..., T_{n-1}]` is nonzero and `deg_{T_i}(P) < |F|` for every `i`, then there
exists `x : Fin n → F` with `P(x) ≠ 0`. -/
lemma mvPoly_exists_nonroot [Fintype F] :
    ∀ {n : ℕ} (P : MvPolynomial (Fin n) F), P ≠ 0 →
      (∀ i : Fin n, P.degreeOf i < Fintype.card F) →
      ∃ x : Fin n → F, MvPolynomial.aeval x P ≠ 0
  | 0, P, hPne, _ => by
      refine ⟨Fin.elim0, ?_⟩
      intro h0
      apply hPne
      have hP_eq : P = MvPolynomial.C (P.coeff 0) :=
        ((MvPolynomial.isEmptyAlgEquiv F (Fin 0)).symm_apply_apply P).symm
      rw [hP_eq] at h0 ⊢
      simpa using h0
  | n + 1, P, hPne, hdeg => by
      let Q : Polynomial (MvPolynomial (Fin n) F) := MvPolynomial.finSuccEquiv F n P
      have hQ_ne : Q ≠ 0 :=
        (map_ne_zero_iff (MvPolynomial.finSuccEquiv F n) (MvPolynomial.finSuccEquiv F n).injective).mpr hPne
      have hlc_ne : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ_ne
      have hlc_deg : ∀ i : Fin n, Q.leadingCoeff.degreeOf i < Fintype.card F := by
        intro i
        refine lt_of_le_of_lt ?_ (hdeg i.succ)
        rw [MvPolynomial.degreeOf_le_iff]
        intro m hm
        have hcoeff : Q.leadingCoeff.coeff m =
            P.coeff (Finsupp.cons Q.natDegree m) := by
          rw [Polynomial.leadingCoeff, MvPolynomial.finSuccEquiv_coeff_coeff]
        have hmemP : Finsupp.cons Q.natDegree m ∈ P.support := by
          rw [MvPolynomial.mem_support_iff, ← hcoeff]
          exact MvPolynomial.mem_support_iff.mp hm
        have hle := MvPolynomial.degreeOf_le_iff.mp (le_refl (P.degreeOf i.succ)) _ hmemP
        simpa using hle
      rcases mvPoly_exists_nonroot Q.leadingCoeff hlc_ne hlc_deg with ⟨y, hy⟩
      let q : Polynomial F := Q.map (MvPolynomial.aeval y).toRingHom
      have hq_deg : q.natDegree ≤ Q.natDegree := Polynomial.natDegree_map_le
      have hq_ne : q ≠ 0 := by
        intro h0
        have hlc0 : q.coeff Q.natDegree = 0 := by rw [h0]; simp
        rw [Polynomial.coeff_map] at hlc0
        exact hy hlc0
      have hQ_natDeg : Q.natDegree ≤ P.degreeOf 0 := by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro d hd
        ext m
        rw [MvPolynomial.finSuccEquiv_coeff_coeff, AddMonoidAlgebra.coeff_zero]
        by_contra hne
        have hle := MvPolynomial.degreeOf_le_iff.mp (le_refl (P.degreeOf 0))
          (Finsupp.cons d m) (MvPolynomial.mem_support_iff.mpr hne)
        simp at hle
        omega
      have hex_x0 : ∃ x₀ : F, q.eval x₀ ≠ 0 := by
        by_contra hall0
        push Not at hall0
        have hlt : q.natDegree < (Finset.univ : Finset F).card := by
          rw [Finset.card_univ]
          exact lt_of_le_of_lt (le_trans hq_deg hQ_natDeg) (hdeg 0)
        exact hq_ne (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' q Finset.univ
          (fun z _ => hall0 z) hlt)
      rcases hex_x0 with ⟨x₀, hx₀⟩
      refine ⟨Fin.cons x₀ y, ?_⟩
      have heval : MvPolynomial.aeval (Fin.cons x₀ y) P = q.eval x₀ := by
        rw [← (MvPolynomial.finSuccEquiv F n).symm_apply_apply P]
        have hcomp : ∀ R : Polynomial (MvPolynomial (Fin n) F),
            MvPolynomial.aeval (Fin.cons x₀ y) ((MvPolynomial.finSuccEquiv F n).symm R) =
              (R.map (MvPolynomial.aeval y).toRingHom).eval x₀ := by
          intro R
          induction R using Polynomial.induction_on' with
          | add p₁ p₂ hp₁ hp₂ => simp [map_add, Polynomial.map_add, Polynomial.eval_add, hp₁, hp₂]
          | monomial d c =>
            simp only [Polynomial.map_monomial, Polynomial.eval_monomial, map_mul, map_pow]
            have hsymm : (MvPolynomial.finSuccEquiv F n).symm (Polynomial.monomial d c) =
                MvPolynomial.rename Fin.succ c * MvPolynomial.X 0 ^ d := by
              apply (MvPolynomial.finSuccEquiv F n).injective
              have hren : MvPolynomial.finSuccEquiv F n (MvPolynomial.rename Fin.succ c) = Polynomial.C c := by
                have hEq : (MvPolynomial.finSuccEquiv F n).toAlgHom.comp (MvPolynomial.rename Fin.succ) =
                    Polynomial.CAlgHom := by
                  apply MvPolynomial.algHom_ext
                  intro i
                  simp [MvPolynomial.finSuccEquiv_X_succ]
                exact AlgHom.congr_fun hEq c
              rw [AlgEquiv.apply_symm_apply, map_mul, map_pow,
                  MvPolynomial.finSuccEquiv_X_zero, hren,
                  Polynomial.C_mul_X_pow_eq_monomial]
            rw [hsymm, map_mul, map_pow, MvPolynomial.aeval_X, Fin.cons_zero,
                MvPolynomial.aeval_rename]
            have hcomp' : (Fin.cons x₀ y : Fin (n + 1) → F) ∘ Fin.succ = y := by ext i; simp
            rw [hcomp']; rfl
        exact hcomp Q
      rwa [heval]

/-- **Appendix B (Hyperplane Union Bound):**
Over a finite field `F`, if `β` indexes `< |F|` nonzero linear functionals on `α → F`, then
there exists `w : α → F` outside all of their kernels. -/
lemma exists_avoiding_hyperplanes [Fintype F] {α β : Type*} [Fintype α] [Fintype β]
    (L : β → (α → F) →ₗ[F] F) (hL : ∀ b : β, L b ≠ 0)
    (hcard : Fintype.card β < Fintype.card F) :
    ∃ w : α → F, ∀ b : β, L b w ≠ 0 := by
  classical
  have hker_card : ∀ b : β, Fintype.card (LinearMap.ker (L b)) * Fintype.card F = Fintype.card (α → F) := by
    intro b
    have hsurj : LinearMap.range (L b) = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro y
      have hex : ∃ v : α → F, L b v ≠ 0 := by
        by_contra hall; push_neg at hall
        exact hL b (LinearMap.ext hall)
      rcases hex with ⟨v, hv⟩
      exact ⟨(y / L b v) • v, by simp [map_smul, div_mul_cancel₀ y hv]⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker (L b)
    rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_pi] at hrn
    have hcard_ker : Fintype.card (LinearMap.ker (L b)) =
        Fintype.card F ^ Module.finrank F (LinearMap.ker (L b)) := by
      rw [Fintype.card_congr (Module.finBasis F (LinearMap.ker (L b))).equivFun.toEquiv,
          Fintype.card_fun, Fintype.card_fin]
    rw [hcard_ker, ← pow_succ, Fintype.card_pi, Finset.prod_const, Finset.card_univ]
    congr 1; omega
  let U : Finset (α → F) := Finset.univ.biUnion fun b => Finset.univ.filter (fun w => L b w = 0)
  have hU_lt : U.card < Fintype.card (α → F) := by
    have hle1 : U.card ≤ ∑ b : β, (Finset.univ.filter (fun w : α → F => L b w = 0)).card :=
      Finset.card_biUnion_le
    have hfilt_eq : ∀ b : β, (Finset.univ.filter (fun w : α → F => L b w = 0)).card =
        Fintype.card (LinearMap.ker (L b)) := by
      intro b
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun w => ⟨w.1, (Finset.mem_filter.mp w.2).2⟩
          invFun := fun w => ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have hmul : U.card * Fintype.card F < Fintype.card (α → F) * Fintype.card F := by
      calc
        U.card * Fintype.card F
            ≤ (∑ b : β, Fintype.card (LinearMap.ker (L b))) * Fintype.card F := by
              refine Nat.mul_le_mul_right _ ?_
              simpa only [hfilt_eq] using hle1
        _ = ∑ b : β, Fintype.card (LinearMap.ker (L b)) * Fintype.card F := Finset.sum_mul _ _ _
        _ = ∑ _b : β, Fintype.card (α → F) := Finset.sum_congr rfl fun b _ => hker_card b
        _ = Fintype.card β * Fintype.card (α → F) := by simp
        _ < Fintype.card F * Fintype.card (α → F) := by
              refine Nat.mul_lt_mul_of_pos_right hcard Fintype.card_pos
        _ = Fintype.card (α → F) * Fintype.card F := mul_comm _ _
    exact Nat.lt_of_mul_lt_mul_right hmul
  rcases Finset.exists_mem_notMem_of_card_lt_card (by simpa using hU_lt : U.card < (Finset.univ : Finset (α → F)).card) with
    ⟨w, _, hw⟩
  refine ⟨w, fun b hb => hw ?_⟩
  exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hb⟩⟩

/-- **Proposition 1(4) (Large-Field Full-Support Moment Solution):**
Over any finite field `F` of characteristic `p` with
`|F| > max ((m - 1) + e * (m - 1).choose (D - 1)) (m.choose r)`,
there exists an injective `x : Fin m → F` and a full-support `f ∈ momentKernel x r e`
(in fact a linear combination `∑_H w_H f_H` with every `c(C) ≠ 0`). -/
theorem exists_fullSupport_momentKernel_large_field [Fintype F]
    (p : ℕ) [Fact (Nat.Prime p)] [CharP F p] (e r j : ℕ)
    (hQ1 : (r + derivDim p e + j - 1) + e * (r + derivDim p e + j - 1).choose (derivDim p e - 1) < Fintype.card F)
    (hQ2 : (r + derivDim p e + j).choose r < Fintype.card F) :
    ∃ (x : Fin (r + derivDim p e + j) → F), Function.Injective x ∧
      ∃ w : {H : Finset (Fin (r + derivDim p e + j)) // H.card = j} → F,
        ∀ B : RowIdx (Fin (r + derivDim p e + j)) r,
          (∑ H : {H : Finset (Fin (r + derivDim p e + j)) // H.card = j},
            w H * derivMinorFunc (F := F) p e (Nat.Prime.one_le Fact.out) x H.1 B) ≠ 0 := by
  have hp2 : 2 ≤ p := Nat.Prime.two_le Fact.out
  have hp1 : 1 ≤ p := by omega
  let D := derivDim p e
  let m := r + D + j
  have hDpos : 1 ≤ D := Nat.mul_pos (by omega) (Nat.succ_pos e)
  -- Construct `P(T_0, ..., T_{m-1}) = V(T) * ∏_{|C|=D} c(T_C)`
  let embedC (C : {C : Finset (Fin m) // C.card = D}) : Fin D → Fin m :=
    fun k => ((C.1.equivFinOfCardEq C.2).symm k).1
  have hembedC_inj : ∀ C, Function.Injective (embedC C) := fun C k₁ k₂ h =>
    (C.1.equivFinOfCardEq C.2).symm.injective (Subtype.ext h)
  let P : MvPolynomial (Fin m) F :=
    vandermondeMvPoly F m *
      ∏ C : {C : Finset (Fin m) // C.card = D},
        MvPolynomial.rename (embedC C) (derivSchurPoly F p e hp1)
  have hP_ne : P ≠ 0 := by
    refine mul_ne_zero (vandermondeMvPoly_ne_zero m) ?_
    refine Finset.prod_ne_zero_iff.mpr fun C _ => ?_
    intro h0
    exact derivSchurPoly_ne_zero p e hp1
      (MvPolynomial.rename_injective (embedC C) (hembedC_inj C) (by simpa using h0))
  -- Degree bound `P.degreeOf a ≤ (m - 1) + e * (m - 1).choose (D - 1)`
  have hP_deg : ∀ a : Fin m, P.degreeOf a < Fintype.card F := by
    intro a
    refine lt_of_le_of_lt ?_ hQ1
    refine le_trans (MvPolynomial.degreeOf_mul_le a _ _) ?_
    refine add_le_add ?_ ?_
    · -- `deg_a(V_m) ≤ m - 1`
      rw [vandermondeMvPoly_eq_prod_pairs]
      refine le_trans (MvPolynomial.degreeOf_prod_le a _ _) ?_
      have hpair_le : ∀ x ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun x => x.1 < x.2),
          (MvPolynomial.X x.2 - MvPolynomial.X x.1 : MvPolynomial (Fin m) F).degreeOf a ≤
            if x.1 = a ∨ x.2 = a then 1 else 0 := by
        intro x _
        rw [sub_eq_add_neg]
        refine le_trans (MvPolynomial.degreeOf_add_le a _ _) ?_
        rw [MvPolynomial.degreeOf_neg]
        by_cases h1 : x.1 = a <;> by_cases h2 : x.2 = a <;>
          simp [h1, h2, Ne.symm, MvPolynomial.degreeOf_X]
      refine le_trans (Finset.sum_le_sum hpair_le) ?_
      rw [Finset.sum_boole, Nat.cast_id]
      -- Count pairs `(x.1, x.2)` with `x.1 < x.2` and `a ∈ {x.1, x.2}`: at most `m - 1`
      have hcard_le : (((Finset.univ : Finset (Fin m × Fin m)).filter (fun x => x.1 < x.2)).filter
          (fun x => x.1 = a ∨ x.2 = a)).card ≤ (Finset.univ.erase a).card := by
        refine Finset.card_le_card_of_injOn (fun x => if x.1 = a then x.2 else x.1) ?_ ?_
        · intro x hx
          have hx' := Finset.mem_filter.mp hx
          have hlt : x.1 < x.2 := (Finset.mem_filter.mp hx'.1).2
          rw [Finset.mem_coe, Finset.mem_erase]
          refine ⟨?_, Finset.mem_univ _⟩
          by_cases h1 : x.1 = a
          · simp only [h1, ↓reduceIte]; exact ne_of_gt (h1 ▸ hlt)
          · simp only [h1, ↓reduceIte]; exact h1
        · intro x₁ hx₁ x₂ hx₂ hEq
          have h1 := (Finset.mem_filter.mp hx₁).2
          have h2 := (Finset.mem_filter.mp hx₂).2
          have hlt1 : x₁.1 < x₁.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx₁).1).2
          have hlt2 : x₂.1 < x₂.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx₂).1).2
          by_cases c1 : x₁.1 = a <;> by_cases c2 : x₂.1 = a <;> simp only [c1, c2, ↓reduceIte] at hEq
          · exact Prod.ext (c1.trans c2.symm) hEq
          · have hc2 : x₂.2 = a := h2.resolve_left c2
            exact absurd (lt_trans hlt1 (hEq ▸ hlt2)) (by rw [c1, hc2]; exact lt_irrefl a)
          · have hc1 : x₁.2 = a := h1.resolve_left c1
            exact absurd (lt_trans hlt2 (hEq.symm ▸ hlt1)) (by rw [c2, hc1]; exact lt_irrefl a)
          · exact Prod.ext hEq ((h1.resolve_left c1).trans (h2.resolve_left c2).symm)
      simpa [Finset.card_erase_of_mem (Finset.mem_univ a)] using hcard_le
    · -- `deg_a(∏_C c(T_C)) ≤ e * (m - 1).choose (D - 1)`
      refine le_trans (MvPolynomial.degreeOf_prod_le a _ _) ?_
      have hterm_le : ∀ C : {C : Finset (Fin m) // C.card = D},
          (MvPolynomial.rename (embedC C) (derivSchurPoly F p e hp1)).degreeOf a ≤
            if a ∈ C.1 then e else 0 := by
        intro C
        rw [MvPolynomial.degreeOf_le_iff]
        intro s hs
        rw [MvPolynomial.mem_support_iff] at hs
        -- Since `embedC C` is injective, `s = mapDomain (embedC C) t` for some `t ∈ support c`
        have hex : ∃ t ∈ (derivSchurPoly F p e hp1).support, Finsupp.mapDomain (embedC C) t = s := by
          by_contra hnone
          push Not at hnone
          apply hs
          rw [MvPolynomial.rename_eq_aeval, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
          rw [MvPolynomial.coeff_sum]
          refine Finset.sum_eq_zero fun t ht => ?_
          have hmon : (algebraMap F (MvPolynomial (Fin m) F)) ((derivSchurPoly F p e hp1).coeff t) *
              ∏ i : Fin D, (MvPolynomial.X ∘ embedC C) i ^ t i =
              MvPolynomial.monomial (Finsupp.mapDomain (embedC C) t) ((derivSchurPoly F p e hp1).coeff t) := by
            rw [MvPolynomial.monomial_eq, MvPolynomial.C_eq_algebraMap]
            congr 1
            rw [Finsupp.prod_mapDomain_index (by simp) (by intros; rw [pow_add]),
                Finsupp.prod_fintype _ _ (fun _ => by simp)]
            rfl
          rw [hmon, MvPolynomial.coeff_monomial, if_neg (hnone t ht)]
        rcases hex with ⟨t, ht, rfl⟩
        by_cases haC : a ∈ C.1
        · rw [if_pos haC]
          let k₀ : Fin D := (C.1.equivFinOfCardEq C.2) ⟨a, haC⟩
          have hk₀ : embedC C k₀ = a := by simp [embedC, k₀]
          rw [← hk₀, Finsupp.mapDomain_apply_of_injective (hembedC_inj C) t k₀]
          exact le_trans (MvPolynomial.degreeOf_le_iff.mp (derivSchurPoly_degreeOf_le p e hp2 k₀) t ht) le_rfl
        · rw [if_neg haC]
          have hnot_img : ∀ k : Fin D, embedC C k ≠ a := fun k h =>
            haC (h ▸ ((C.1.equivFinOfCardEq C.2).symm k).2)
          have h0 : Finsupp.mapDomain (embedC C) t a = 0 :=
            Finsupp.mapDomain_notin_range t a (by rintro ⟨k, hk⟩; exact hnot_img k hk)
          omega
      refine le_trans (Finset.sum_le_sum fun C _ => hterm_le C) ?_
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
      refine Nat.mul_le_mul_left e ?_
      have hcard_eq : (Finset.univ.filter (fun C : {C : Finset (Fin m) // C.card = D} => a ∈ C.1)).card =
          ((Finset.univ.erase a).powersetCard (D - 1)).card := by
        refine Finset.card_bij
          (fun C _ => C.1.erase a)
          (fun C hC => by
            have haC : a ∈ C.1 := (Finset.mem_filter.mp hC).2
            rw [Finset.mem_powersetCard]
            exact ⟨Finset.erase_subset_erase a (Finset.subset_univ _), by rw [Finset.card_erase_of_mem haC, C.2]⟩)
          (fun C₁ hC₁ C₂ hC₂ hEq => by
            have h1 : a ∈ C₁.1 := (Finset.mem_filter.mp hC₁).2
            have h2 : a ∈ C₂.1 := (Finset.mem_filter.mp hC₂).2
            exact Subtype.ext (by rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, hEq]))
          (fun S hS => by
            rcases Finset.mem_powersetCard.mp hS with ⟨hSsub, hScard⟩
            have haS : a ∉ S := fun h => (Finset.mem_erase.mp (hSsub h)).1 rfl
            refine ⟨⟨insert a S, by rw [Finset.card_insert_of_notMem haS, hScard]; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self a S⟩,
              Finset.erase_insert haS⟩)
      rw [hcard_eq, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ a),
          Finset.card_univ, Fintype.card_fin]
  -- Pick `x : Fin m → F` with `P(x) ≠ 0`
  rcases mvPoly_exists_nonroot P hP_ne hP_deg with ⟨x, hxP⟩
  rw [map_mul, map_prod] at hxP
  have hxV : MvPolynomial.aeval x (vandermondeMvPoly F m) ≠ 0 := (mul_ne_zero_iff.mp hxP).1
  have hxC : ∀ C : {C : Finset (Fin m) // C.card = D},
      derivSchurEval (F := F) p e hp1 (C.1.image x) ≠ 0 := by
    intro C
    have hprod_ne := (mul_ne_zero_iff.mp hxP).2
    have hCne := Finset.prod_ne_zero_iff.mp hprod_ne C (Finset.mem_univ C)
    rw [MvPolynomial.aeval_rename] at hCne
    have hx_inj : Function.Injective x := by
      intro i j hEq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · apply hxV
        unfold vandermondeMvPoly
        rw [map_prod]
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        rw [map_prod]
        exact Finset.prod_eq_zero (Finset.mem_Ioi.mpr hlt) (by simp [hEq])
      · apply hxV
        unfold vandermondeMvPoly
        rw [map_prod]
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        rw [map_prod]
        exact Finset.prod_eq_zero (Finset.mem_Ioi.mpr hgt) (by simp [hEq])
    have himg : Finset.univ.image (x ∘ embedC C) = C.1.image x := by
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
      constructor
      · rintro ⟨k, rfl⟩; exact ⟨embedC C k, ((C.1.equivFinOfCardEq C.2).symm k).2, rfl⟩
      · rintro ⟨u, hu, rfl⟩; exact ⟨(C.1.equivFinOfCardEq C.2) ⟨u, hu⟩, by simp [embedC]⟩
    rwa [derivSchurEval_eq_aeval p e hp1 (C.1.image x) (x ∘ embedC C)
      (hx_inj.comp (hembedC_inj C)) himg]
  have hx_inj : Function.Injective x := by
    intro i j hEq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · apply hxV; unfold vandermondeMvPoly; rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [map_prod]; exact Finset.prod_eq_zero (Finset.mem_Ioi.mpr hlt) (by simp [hEq]))
    · apply hxV; unfold vandermondeMvPoly; rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [map_prod]; exact Finset.prod_eq_zero (Finset.mem_Ioi.mpr hgt) (by simp [hEq]))
  -- Apply hyperplane union bound to `L_B(w) = ∑ H, w H * f_H(B)`
  let L : RowIdx (Fin m) r → ({H : Finset (Fin m) // H.card = j} → F) →ₗ[F] F := fun B =>
    { toFun := fun w => ∑ H : {H : Finset (Fin m) // H.card = j},
        w H * derivMinorFunc (F := F) p e hp1 x H.1 B
      map_add' := fun w₁ w₂ => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c w => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun H _ => by ring }
  have hL_ne : ∀ B : RowIdx (Fin m) r, L B ≠ 0 := by
    intro B h0
    have hcard_compl : j ≤ (Finset.univ \ B.1).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, B.2]
      omega
    rcases Finset.exists_subset_card_eq hcard_compl with ⟨H₀, hH₀sub, hH₀card⟩
    have hdisj : Disjoint B.1 H₀ := Disjoint.mono_right hH₀sub Finset.disjoint_sdiff
    let H₀' : {H : Finset (Fin m) // H.card = j} := ⟨H₀, hH₀card⟩
    have hval := LinearMap.congr_fun h0 (Pi.single H₀' 1)
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, Pi.single_apply] at hval
    rw [Finset.sum_eq_single H₀'] at hval
    · simp only [↓reduceIte, one_mul, derivMinorFunc] at hval
      rw [if_pos hdisj] at hval
      let C : {C : Finset (Fin m) // C.card = D} := ⟨Finset.univ \ (B.1 ∪ H₀), by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
            Finset.card_union_of_disjoint hdisj, B.2, hH₀card]
        omega⟩
      exact hxC C hval
    · intro H _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ H₀') h
  have hcard_row : Fintype.card (RowIdx (Fin m) r) < Fintype.card F := by
    have heq : Fintype.card (RowIdx (Fin m) r) = m.choose r := by
      have h1 : ((Finset.univ : Finset (Fin m)).powersetCard r).card = m.choose r := by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      rw [← h1, ← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun B => ⟨B.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, B.2⟩⟩
          invFun := fun B => ⟨B.1, (Finset.mem_powersetCard.mp B.2).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    exact heq ▸ hQ2
  rcases exists_avoiding_hyperplanes L hL_ne hcard_row with ⟨w, hw⟩
  exact ⟨x, hx_inj, w, hw⟩

end AppendixB

end InfoTheory.PaperProofs.MdsConjectureDerivativeMinors
