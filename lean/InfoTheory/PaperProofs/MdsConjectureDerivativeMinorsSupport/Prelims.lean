import InfoTheory.PaperProofs.MdsConjectureDerivativeMinorsSupport.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Preliminaries: Moment Reduction (Lemma 1) and PGL(2) / Field-Extension Invariance (Lemma 2)

This module proves:
- Lemma 1 (`momentReductionEquiv`): diagonal bijection between `ker_L(M_G^{\uparrow e})` on an
  affine NRS and the moment-equation subspace `momentKernel`, preserving full support;
- Lemma 2 (`linearEquiv_preserves_leftNullity`, `linearEquiv_preserves_fullSupport`,
  `fieldExtension_preserves_leftNullity`, `pgl2_to_affine_nrs`): invariance of left nullity
  and full support under linear equivalence, invariance of left nullity under field extension,
  and `PGL(2, K)` reduction to an affine NRS whenever `m ≤ |K|` (or `K` is infinite);
- Matching system invariance under linear equivalence, functional rescaling, and field extension.
-/

namespace InfoTheory.PaperProofs.MdsConjectureDerivativeMinors

open scoped BigOperators

section Lemma1

variable {F : Type*} [Field F]

/-- Vandermonde determinant formula for `arcMat` on an affine NRS:
`det(v_u, v_B) = V(B) * ∏_{x ∈ B} (x - u)`. -/
lemma det_arcMat_affine {ι : Type*} [LinearOrder ι] {r : ℕ}
    (x : ι → F) (u : ι) (B : Finset ι) (hB : B.card = r) :
    Matrix.det (arcMat (fun a => affineNrcVec r (x a)) u B hB) =
      vandermondeProd x B * ∏ b ∈ B, (x b - x u) := by
  let w : Fin (r + 1) → F := Fin.cases (x u) (fun j => x (B.orderEmbOfFin hB j))
  have hmat : arcMat (fun a => affineNrcVec r (x a)) u B hB = (Matrix.vandermonde w).transpose := by
    ext i j
    refine Fin.cases ?_ ?_ j
    · simp [arcMat, affineNrcVec, Matrix.vandermonde, w]
    · intro j'
      simp [arcMat, affineNrcVec, Matrix.vandermonde, w]
  rw [hmat, Matrix.det_transpose, Matrix.det_vandermonde]
  rw [Fin.prod_univ_succ]
  have hfirst : (∏ j ∈ Finset.Ioi (0 : Fin (r + 1)), (w j - w 0)) = ∏ b ∈ B, (x b - x u) := by
    have hIoi : Finset.Ioi (0 : Fin (r + 1)) = Finset.univ.map (Fin.succEmb r) := by
      ext j
      simp only [Finset.mem_Ioi, Finset.mem_map, Finset.mem_univ, true_and, Fin.coe_succEmb]
      constructor
      · intro hj
        exact ⟨j.pred (ne_of_gt hj), Fin.succ_pred _ _⟩
      · rintro ⟨j', rfl⟩
        exact Fin.succ_pos j'
    rw [hIoi, Finset.prod_map]
    simp only [Fin.coe_succEmb, w, Fin.cases_succ, Fin.cases_zero]
    let e := B.orderEmbOfFin hB
    have hB_eq : B = Finset.univ.map e.toEmbedding := by
      ext y
      simp only [Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
      constructor
      · intro hy
        exact ⟨(B.orderIsoOfFin hB).symm ⟨y, hy⟩, by
          simpa [e, Finset.orderEmbOfFin] using congr_arg Subtype.val ((B.orderIsoOfFin hB).apply_symm_apply ⟨y, hy⟩)⟩
      · rintro ⟨j, rfl⟩
        exact B.orderEmbOfFin_mem hB j
    conv_rhs => rw [hB_eq, Finset.prod_map]
    rfl
  have hrest : (∏ i : Fin r, ∏ j ∈ Finset.Ioi i.succ, (w j - w i.succ)) = vandermondeProd x B := by
    rw [vandermondeProd_eq_det_vandermonde x B hB, Matrix.det_vandermonde]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hIoi : Finset.Ioi i.succ = (Finset.Ioi i).map (Fin.succEmb r) := by
      ext j
      simp only [Finset.mem_Ioi, Finset.mem_map, Fin.coe_succEmb]
      constructor
      · intro hj
        have hpos : j ≠ 0 := ne_of_gt (lt_trans (Fin.succ_pos i) hj)
        refine ⟨j.pred hpos, ?_, Fin.succ_pred j hpos⟩
        rw [← Fin.succ_lt_succ_iff, Fin.succ_pred]
        exact hj
      · rintro ⟨j', hj', rfl⟩
        exact Fin.succ_lt_succ_iff.mpr hj'
    rw [hIoi, Finset.prod_map]
    rfl
  rw [hfirst, hrest, mul_comm]

/-- Lagrange interpolation expansion on any `(e + 1)`-subset `W`: every polynomial `h` of degree
at most `e` is a linear combination of `∏_{u ∈ W \ {w}} (T - x_u)`. -/
lemma poly_eq_lagrange_sum {ι : Type*} [DecidableEq ι] {e : ℕ}
    (x : ι → F) (hx : Function.Injective x) (W : Finset ι) (hW : W.card = e + 1)
    (h : Polynomial F) (hh : h.natDegree ≤ e) :
    h = ∑ w ∈ W,
      Polynomial.C (h.eval (x w) / ∏ u ∈ W.erase w, (x w - x u)) *
        ∏ u ∈ W.erase w, (Polynomial.X - Polynomial.C (x u)) := by
  classical
  set rhs : Polynomial F := ∑ w ∈ W,
      Polynomial.C (h.eval (x w) / ∏ u ∈ W.erase w, (x w - x u)) *
        ∏ u ∈ W.erase w, (Polynomial.X - Polynomial.C (x u))
  have hdeg_rhs : rhs.natDegree ≤ e := by
    refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
    refine Finset.sup_le fun w hw => ?_
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun u _ => Polynomial.monic_X_sub_C _)]
    simp [Finset.card_erase_of_mem hw, hW]
  have hdeg_sub : (h - rhs).natDegree < (W.image x).card := by
    rw [Finset.card_image_of_injective _ hx, hW]
    exact lt_of_le_of_lt (Polynomial.natDegree_sub_le h rhs) (Nat.lt_succ_of_le (max_le hh hdeg_rhs))
  have heval_zero : ∀ y ∈ W.image x, (h - rhs).eval y = 0 := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨w₀, hw₀, rfl⟩
    rw [Polynomial.eval_sub, sub_eq_zero]
    symm
    change (Polynomial.evalRingHom (x w₀)) rhs = _
    simp only [rhs, map_sum, map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C,
      Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
    rw [Finset.sum_eq_single w₀]
    · have hden : (∏ u ∈ W.erase w₀, (x w₀ - x u)) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun u hu => ?_
        exact sub_ne_zero.mpr (fun hEq => (Finset.mem_erase.mp hu).1 (hx hEq.symm))
      exact div_mul_cancel₀ _ hden
    · intro w hw hne
      have hw₀_mem : w₀ ∈ W.erase w := Finset.mem_erase.mpr ⟨hne.symm, hw₀⟩
      have h0 : (∏ u ∈ W.erase w, (x w₀ - x u)) = 0 := Finset.prod_eq_zero hw₀_mem (sub_self (x w₀))
      rw [h0, mul_zero]
    · intro hnot; exact absurd hw₀ hnot
  exact sub_eq_zero.mp (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (h - rhs) (W.image x) heval_zero hdeg_sub)

/-- Sum over `B : RowIdx ι r` containing `S` (`|S| + 1 = r`) equals sum over `b ∉ S` of `insert b S`. -/
lemma sum_rowIdx_supset {M : Type*} [AddCommMonoid M] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ℕ} (S : Finset ι) (hS : S.card + 1 = r) (g : RowIdx ι r → M) :
    ∑ B ∈ Finset.univ.filter (fun B : RowIdx ι r => S ⊆ B.1), g B =
      ∑ b : ι, if hb : b ∉ S then
        g ⟨insert b S, by rw [Finset.card_insert_of_notMem hb, hS]⟩
      else 0 := by
  symm
  have hfilt : (∑ b : ι, if hb : b ∉ S then
      g ⟨insert b S, by rw [Finset.card_insert_of_notMem hb, hS]⟩ else 0) =
      ∑ b ∈ Finset.univ.filter (fun b : ι => b ∉ S),
        if hb : b ∉ S then g ⟨insert b S, by rw [Finset.card_insert_of_notMem hb, hS]⟩ else 0 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun b _ hb => ?_
    have hbS : b ∈ S := by simpa using hb
    simp [hbS]
  rw [hfilt]
  refine Finset.sum_bij
    (fun b hb => ⟨insert b S, by
      rw [Finset.card_insert_of_notMem (Finset.mem_filter.mp hb).2, hS]⟩)
    (fun b hb => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_insert b S⟩)
    (fun b₁ hb₁ b₂ hb₂ hEq => by
      have h1 : b₁ ∉ S := (Finset.mem_filter.mp hb₁).2
      have h2 : b₂ ∉ S := (Finset.mem_filter.mp hb₂).2
      have hset : insert b₁ S = insert b₂ S := congr_arg Subtype.val hEq
      have hb1_in : b₁ ∈ insert b₂ S := by rw [← hset]; exact Finset.mem_insert_self b₁ S
      rcases Finset.mem_insert.mp hb1_in with rfl | hmem
      · rfl
      · exact absurd hmem h1)
    (fun B hB => by
      have hSB : S ⊆ B.1 := (Finset.mem_filter.mp hB).2
      have hcard : (B.1 \ S).card = 1 := by
        rw [Finset.card_sdiff_of_subset hSB, B.2]; omega
      rcases Finset.card_eq_one.mp hcard with ⟨b, hb⟩
      have hb_mem : b ∈ B.1 \ S := by rw [hb]; exact Finset.mem_singleton_self b
      have hbB : b ∈ B.1 := (Finset.mem_sdiff.mp hb_mem).1
      have hbS : b ∉ S := (Finset.mem_sdiff.mp hb_mem).2
      refine ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbS⟩, ?_⟩
      ext y
      simp only [Finset.mem_insert]
      constructor
      · rintro (rfl | hy)
        · exact hbB
        · exact hSB hy
      · intro hy
        by_cases hyS : y ∈ S
        · exact Or.inr hyS
        · left
          have : y ∈ B.1 \ S := Finset.mem_sdiff.mpr ⟨hy, hyS⟩
          rw [hb] at this
          exact Finset.mem_singleton.mp this)
    (fun b hb => by
      have hbS : b ∉ S := (Finset.mem_filter.mp hb).2
      simp [hbS])

/-- **Lemma 1 (Moment Reduction on Affine NRS):**
For an affine NRS `G` on `x : ι → F` (`|ι| ≥ r + e`, `r ≥ 1`), the diagonal bijection
`λ_B ↦ V(B)^e * λ_B` identifies `ker_L(M_G^{\uparrow e})` with `momentKernel x r e`. -/
noncomputable def momentReductionEquiv {ι : Type*} [Fintype ι] [LinearOrder ι]
    {r e : ℕ} (hr : 1 ≤ r) (hm : r ≤ Fintype.card ι) (he : e ≤ Fintype.card ι - r)
    (x : ι → F) (hx : Function.Injective x) :
    leftKernel (chowdhuryMatrix (fun a => affineNrcVec r (x a)) e) ≃ₗ[F] momentKernel x r e := by
  let G := fun a => affineNrcVec r (x a)
  have hVne : ∀ B : RowIdx ι r, vandermondeProd x B.1 ^ e ≠ 0 :=
    fun B => pow_ne_zero e (vandermondeProd_ne_zero hx B.1)
  have hcol_iff : ∀ (v : RowIdx ι r → F) (U S : Finset ι) (hU : U.card = e)
      (hS : S.card + 1 = r) (hdisj : Disjoint U S),
      (∑ B : RowIdx ι r, v B * chowdhuryMatrix G e B ⟨(U, S), ⟨hU, by dsimp; omega, hdisj⟩⟩ = 0) ↔
      (∑ b : ι, (if hb : b ∉ S then
        (vandermondeProd x (insert b S) ^ e * v ⟨insert b S, by rw [Finset.card_insert_of_notMem hb, hS]⟩) *
          ∏ u ∈ U, (x b - x u)
      else 0) = 0) := by
    intro v U S hU hS hdisj
    have hfactor : (∏ u ∈ U, ∏ s ∈ S, (x s - x u)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun u hu => Finset.prod_ne_zero_iff.mpr fun s hs => ?_
      exact sub_ne_zero.mpr (fun hEq => Finset.disjoint_left.mp hdisj hu (by rwa [← hx hEq]))
    have hsum_eq : (∑ B : RowIdx ι r, v B * chowdhuryMatrix G e B ⟨(U, S), ⟨hU, by dsimp; omega, hdisj⟩⟩) =
        (∏ u ∈ U, ∏ s ∈ S, (x s - x u)) *
          ∑ b : ι, (if hb : b ∉ S then
            (vandermondeProd x (insert b S) ^ e *
              v ⟨insert b S, by rw [Finset.card_insert_of_notMem hb, hS]⟩) *
              ∏ u ∈ U, (x b - x u)
          else 0) := by
      rw [Finset.mul_sum]
      have hfilt : ∑ B : RowIdx ι r, v B * chowdhuryMatrix G e B ⟨(U, S), ⟨hU, by dsimp; omega, hdisj⟩⟩ =
          ∑ B ∈ Finset.univ.filter (fun B : RowIdx ι r => S ⊆ B.1),
            v B * chowdhuryMatrix G e B ⟨(U, S), ⟨hU, by dsimp; omega, hdisj⟩⟩ := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) ?_
        intro B _ hnot
        have hnotS : ¬ S ⊆ B.1 := by simpa using hnot
        simp [chowdhuryMatrix, hnotS]
      rw [hfilt, sum_rowIdx_supset S hS]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : b ∉ S
      · simp only [hb, ↓reduceDIte, not_false_eq_true, chowdhuryMatrix, Finset.subset_insert, true_and]
        by_cases hdisjB : Disjoint (insert b S) U
        · simp only [hdisjB, ↓reduceIte]
          have hprod : (∏ u ∈ U, Matrix.det (arcMat G u (insert b S) (by rw [Finset.card_insert_of_notMem hb, hS]))) =
              vandermondeProd x (insert b S) ^ e * (∏ u ∈ U, ∏ s ∈ S, (x s - x u)) *
                (∏ u ∈ U, (x b - x u)) := by
            calc
              (∏ u ∈ U, Matrix.det (arcMat G u (insert b S) _))
                  = ∏ u ∈ U, (vandermondeProd x (insert b S) * ∏ y ∈ insert b S, (x y - x u)) := by
                    refine Finset.prod_congr rfl fun u _ => det_arcMat_affine x u (insert b S) _
              _ = (∏ _u ∈ U, vandermondeProd x (insert b S)) *
                    ∏ u ∈ U, ((x b - x u) * ∏ s ∈ S, (x s - x u)) := by
                    rw [Finset.prod_mul_distrib]
                    congr 1
                    refine Finset.prod_congr rfl fun u _ => Finset.prod_insert hb
              _ = vandermondeProd x (insert b S) ^ e *
                    (∏ u ∈ U, (x b - x u)) * (∏ u ∈ U, ∏ s ∈ S, (x s - x u)) := by
                    rw [Finset.prod_const, hU, Finset.prod_mul_distrib, mul_assoc]
              _ = _ := by ring
          rw [hprod]
          ring
        · simp only [hdisjB, ↓reduceIte, mul_zero]
          have hbU : b ∈ U := by
            by_contra hbU
            apply hdisjB
            rw [Finset.disjoint_insert_left]
            exact ⟨hbU, hdisj.symm⟩
          have h0 : (∏ u ∈ U, (x b - x u)) = 0 := Finset.prod_eq_zero hbU (sub_self (x b))
          rw [h0, mul_zero, mul_zero]
      · simp [hb]
    rw [hsum_eq, mul_eq_zero, or_iff_right hfactor]
  have hmem_fwd : ∀ v : leftKernel (chowdhuryMatrix G e),
      (fun B : RowIdx ι r => vandermondeProd x B.1 ^ e * v.1 B) ∈ momentKernel x r e := by
    intro v S hS h hh
    have hcard_compl : e + 1 ≤ (Finset.univ \ S).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]
      omega
    rcases Finset.exists_subset_card_eq hcard_compl with ⟨W, hWsub, hWcard⟩
    have hdisjW : Disjoint W S := Disjoint.mono_left hWsub Finset.sdiff_disjoint
    rw [poly_eq_lagrange_sum x hx W hWcard h hh]
    have heval_sum : ∀ b : ι,
        (∑ w ∈ W, Polynomial.C (h.eval (x w) / ∏ u ∈ W.erase w, (x w - x u)) *
          ∏ u ∈ W.erase w, (Polynomial.X - Polynomial.C (x u))).eval (x b) =
        ∑ w ∈ W, (h.eval (x w) / ∏ u ∈ W.erase w, (x w - x u)) *
          ∏ u ∈ W.erase w, (x b - x u) := by
      intro b
      change (Polynomial.evalRingHom (x b)) _ = _
      simp [map_sum, map_mul, Polynomial.eval_prod]
    simp_rw [heval_sum]
    calc
      (∑ b : ι, if hb : b ∉ S then
          (vandermondeProd x (insert b S) ^ e * v.1 ⟨insert b S, by rw [Finset.card_insert_of_notMem hb, hS]⟩) *
            ∑ w ∈ W, (h.eval (x w) / ∏ u ∈ W.erase w, (x w - x u)) * ∏ u ∈ W.erase w, (x b - x u)
        else 0)
        = ∑ w ∈ W, (h.eval (x w) / ∏ u ∈ W.erase w, (x w - x u)) *
            ∑ b : ι, if hb : b ∉ S then
              (vandermondeProd x (insert b S) ^ e * v.1 ⟨insert b S, by rw [Finset.card_insert_of_notMem hb, hS]⟩) *
                ∏ u ∈ W.erase w, (x b - x u)
            else 0 := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          by_cases hb : b ∉ S
          · simp only [hb, not_false_eq_true, ↓reduceDIte, Finset.mul_sum]
            refine Finset.sum_congr rfl fun w _ => by ring
          · simp [hb]
      _ = 0 := by
          refine Finset.sum_eq_zero fun w hw => ?_
          have hUcard : (W.erase w).card = e := by rw [Finset.card_erase_of_mem hw, hWcard]; omega
          have hUdisj : Disjoint (W.erase w) S := hdisjW.mono_left (Finset.erase_subset w W)
          have hcol := mem_leftKernel_iff.mp v.2 ⟨(W.erase w, S), ⟨hUcard, by dsimp; omega, hUdisj⟩⟩
          rw [(hcol_iff v.1 (W.erase w) S hUcard hS hUdisj).mp hcol, mul_zero]
  have hmem_bwd : ∀ f : momentKernel x r e,
      (fun B : RowIdx ι r => (vandermondeProd x B.1 ^ e)⁻¹ * f.1 B) ∈ leftKernel (chowdhuryMatrix G e) := by
    intro f
    rw [mem_leftKernel_iff]
    intro col
    rcases col with ⟨⟨U, S⟩, ⟨hU, hS, hdisj⟩⟩
    dsimp only at hU hS hdisj
    have hS' : S.card + 1 = r := by omega
    rw [hcol_iff _ U S hU hS' hdisj]
    let h : Polynomial F := ∏ u ∈ U, (Polynomial.X - Polynomial.C (x u))
    have hh : h.natDegree ≤ e := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun u _ => Polynomial.monic_X_sub_C _)]
      simp [hU]
    have hmom := f.2 S hS' h hh
    convert hmom using 2 with b
    by_cases hb : b ∉ S
    · simp only [hb, not_false_eq_true, ↓reduceDIte]
      have hinv : vandermondeProd x (insert b S) ^ e * (vandermondeProd x (insert b S) ^ e)⁻¹ = 1 :=
        mul_inv_cancel₀ (hVne ⟨insert b S, by rw [Finset.card_insert_of_notMem hb, hS']⟩)
      have heval : h.eval (x b) = ∏ u ∈ U, (x b - x u) := by
        simp [h, Polynomial.eval_prod]
      rw [heval, ← mul_assoc, hinv, one_mul]
    · simp [hb]
  exact
    { toFun := fun v => ⟨fun B => vandermondeProd x B.1 ^ e * v.1 B, hmem_fwd v⟩
      invFun := fun f => ⟨fun B => (vandermondeProd x B.1 ^ e)⁻¹ * f.1 B, hmem_bwd f⟩
      map_add' := fun v w => by ext B; simp [mul_add]
      map_smul' := fun c v => by ext B; simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
      left_inv := fun v => by ext B; simp [inv_mul_cancel_left₀ (hVne B)]
      right_inv := fun f => by ext B; simp [mul_inv_cancel_left₀ (hVne B)] }

lemma momentReductionEquiv_fullSupport_iff {ι : Type*} [Fintype ι] [LinearOrder ι]
    {r e : ℕ} (hr : 1 ≤ r) (hm : r ≤ Fintype.card ι) (he : e ≤ Fintype.card ι - r)
    (x : ι → F) (hx : Function.Injective x) :
    HasFullSupportLeftKernel (chowdhuryMatrix (fun a => affineNrcVec r (x a)) e) ↔
      ∃ f ∈ momentKernel x r e, ∀ B : RowIdx ι r, f B ≠ 0 := by
  let eEquiv := momentReductionEquiv hr hm he x hx
  constructor
  · rintro ⟨v, hv, hsupp⟩
    refine ⟨(eEquiv ⟨v, hv⟩).1, (eEquiv ⟨v, hv⟩).2, fun B => ?_⟩
    exact mul_ne_zero (pow_ne_zero e (vandermondeProd_ne_zero hx B.1)) (hsupp B)
  · rintro ⟨f, hf, hsupp⟩
    refine ⟨(eEquiv.symm ⟨f, hf⟩).1, (eEquiv.symm ⟨f, hf⟩).2, fun B => ?_⟩
    exact mul_ne_zero (inv_ne_zero (pow_ne_zero e (vandermondeProd_ne_zero hx B.1))) (hsupp B)

end Lemma1

section Lemma2

variable {F : Type*} [Field F]

/-- Reindexing columns `1..r` of `arcMat` under an equivalence `π : ι ≃ ι'` multiplies
the determinant by a `u`-independent sign `±1` times `(det T) * c_u * ∏_{x ∈ B} c_x`. -/
lemma det_arcMat_linearEquiv {ι ι' : Type*} [LinearOrder ι] [LinearOrder ι'] {r : ℕ}
    {G : ι → Fin (r + 1) → F} {G' : ι' → Fin (r + 1) → F}
    (T : (Fin (r + 1) → F) ≃ₗ[F] (Fin (r + 1) → F)) (c : ι → Fˣ) (π : ι ≃ ι')
    (hEq : ∀ x : ι, G' (π x) = (c x : F) • T (G x))
    (B : Finset ι) (hB : B.card = r) :
    ∃ τ : Equiv.Perm (Fin (r + 1)), ∀ u : ι,
      Matrix.det (arcMat G' (π u) (B.map π.toEmbedding) (by rw [Finset.card_map, hB])) =
        (Equiv.Perm.sign τ : F) * (LinearMap.toMatrix' T.toLinearMap).det *
          (c u : F) * (∏ x ∈ B, (c x : F)) * Matrix.det (arcMat G u B hB) := by
  let B' := B.map π.toEmbedding
  have hB' : B'.card = r := by rw [Finset.card_map, hB]
  let eB := B.orderIsoOfFin hB
  let eB' := B'.orderIsoOfFin hB'
  let eMap : B ≃ B' :=
    { toFun := fun x => ⟨π x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y => ⟨π.symm y.1, by
        rcases Finset.mem_map.mp y.2 with ⟨a, ha, hya⟩
        have : π.symm y.1 = a := by rw [← hya]; simp
        rwa [this]⟩
      left_inv := fun x => by ext; simp
      right_inv := fun y => by ext; simp }
  let σ : Equiv.Perm (Fin r) := (eB'.toEquiv.trans eMap.symm).trans eB.toEquiv.symm
  have hσ_eq : ∀ j : Fin r, (B'.orderEmbOfFin hB' j) = π (B.orderEmbOfFin hB (σ j)) := by
    intro j
    have h1 : eMap (eB (σ j)) = eB' j := by simp [σ]
    exact (congr_arg Subtype.val h1).symm
  let τ : Equiv.Perm (Fin (r + 1)) :=
    { toFun := Fin.cases 0 (fun j => (σ j).succ)
      invFun := Fin.cases 0 (fun j => (σ.symm j).succ)
      left_inv := fun i => Fin.cases (by simp) (fun j => by simp) i
      right_inv := fun i => Fin.cases (by simp) (fun j => by simp) i }
  refine ⟨τ, fun u => ?_⟩
  let scale : Fin (r + 1) → F := Fin.cases (c u : F) (fun j => (c (B.orderEmbOfFin hB j) : F))
  let M_T := LinearMap.toMatrix' T.toLinearMap
  have hmat : arcMat G' (π u) B' hB' =
      (M_T * (arcMat G u B hB * Matrix.diagonal scale)).submatrix id τ := by
    ext i j
    simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_apply, Matrix.mul_diagonal]
    refine Fin.cases ?_ ?_ j
    · simp only [arcMat, Fin.cases_zero, τ, Equiv.coe_fn_mk, scale, hEq u, Pi.smul_apply, smul_eq_mul]
      have hTu : T (G u) i = ∑ k : Fin (r + 1), M_T i k * G u k := by
        simpa [M_T, Matrix.mulVec, dotProduct] using (congr_fun (LinearMap.toMatrix'_mulVec T.toLinearMap (G u)) i).symm
      rw [hTu, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single (0 : Fin (r + 1))]
      · simp; ring
      · intro j' _ hne; simp [Matrix.diagonal, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro j'
      simp only [arcMat, Fin.cases_succ, τ, Equiv.coe_fn_mk, hσ_eq j', hEq, Pi.smul_apply, smul_eq_mul, scale]
      have hTv : T (G (B.orderEmbOfFin hB (σ j'))) i =
          ∑ k : Fin (r + 1), M_T i k * G (B.orderEmbOfFin hB (σ j')) k := by
        simpa [M_T, Matrix.mulVec, dotProduct] using
          (congr_fun (LinearMap.toMatrix'_mulVec T.toLinearMap (G (B.orderEmbOfFin hB (σ j')))) i).symm
      rw [hTv, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single (σ j').succ]
      · simp; ring
      · intro l _ hne; simp [Matrix.diagonal, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
  rw [hmat, Matrix.det_permute', Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  have hprod_scale : (∏ j : Fin (r + 1), scale j) = (c u : F) * ∏ x ∈ B, (c x : F) := by
    rw [Fin.prod_univ_succ]
    simp only [scale, Fin.cases_zero, Fin.cases_succ]
    congr 1
    let emb := B.orderEmbOfFin hB
    have hB_eq : B = Finset.univ.map emb.toEmbedding := by
      ext y
      simp only [Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
      constructor
      · intro hy
        exact ⟨(B.orderIsoOfFin hB).symm ⟨y, hy⟩, by simp [emb, Finset.orderEmbOfFin]⟩
      · rintro ⟨j, rfl⟩
        exact B.orderEmbOfFin_mem hB j
    conv_rhs => rw [hB_eq, Finset.prod_map]
    rfl
  rw [hprod_scale]
  ring

/-- **Lemma 2(1) (Linear Equivalence Invariance):**
Linear equivalence of ordered arcs induces a linear equivalence of left kernels preserving
full support. -/
noncomputable def leftKernelEquivOfLinearEquiv {ι ι' : Type*} [Fintype ι] [Fintype ι']
    [LinearOrder ι] [LinearOrder ι'] {r e : ℕ}
    {G : ι → Fin (r + 1) → F} {G' : ι' → Fin (r + 1) → F}
    (hEq : IsLinearEquiv G G') :
    leftKernel (chowdhuryMatrix G e) ≃ₗ[F] leftKernel (chowdhuryMatrix G' e) := by
  classical
  let T := hEq.choose
  let c := hEq.choose_spec.choose
  let π := hEq.choose_spec.choose_spec.choose
  have hG' : ∀ x : ι, G' (π x) = (c x : F) • T (G x) := hEq.choose_spec.choose_spec.choose_spec
  have hdetT : (LinearMap.toMatrix' T.toLinearMap).det ≠ 0 := by
    have hmul : LinearMap.toMatrix' T.toLinearMap * LinearMap.toMatrix' T.symm.toLinearMap = 1 := by
      rw [← LinearMap.toMatrix'_comp]
      simp
    intro h0
    have := congr_arg Matrix.det hmul
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  let σ : RowIdx ι r → Equiv.Perm (Fin (r + 1)) := fun B =>
    (det_arcMat_linearEquiv T c π hG' B.1 B.2).choose
  have hσ : ∀ (B : RowIdx ι r) (u : ι),
      Matrix.det (arcMat G' (π u) (B.1.map π.toEmbedding) (by rw [Finset.card_map, B.2])) =
        (Equiv.Perm.sign (σ B) : F) * (LinearMap.toMatrix' T.toLinearMap).det *
          (c u : F) * (∏ x ∈ B.1, (c x : F)) * Matrix.det (arcMat G u B.1 B.2) :=
    fun B => (det_arcMat_linearEquiv T c π hG' B.1 B.2).choose_spec
  let rowFac : RowIdx ι r → F := fun B =>
    ((Equiv.Perm.sign (σ B) : F) * ∏ x ∈ B.1, (c x : F)) ^ e
  have hrowFac_ne : ∀ B : RowIdx ι r, rowFac B ≠ 0 := by
    intro B
    refine pow_ne_zero e (mul_ne_zero ?_ ?_)
    · rcases Int.units_eq_one_or (Equiv.Perm.sign (σ B)) with h1 | h1 <;> simp [h1]
    · exact Finset.prod_ne_zero_iff.mpr fun x _ => (c x).ne_zero
  let rowEquiv : RowIdx ι r ≃ RowIdx ι' r :=
    { toFun := fun B => ⟨B.1.map π.toEmbedding, by rw [Finset.card_map, B.2]⟩
      invFun := fun B' => ⟨B'.1.map π.symm.toEmbedding, by rw [Finset.card_map, B'.2]⟩
      left_inv := fun B => by ext x; simp
      right_inv := fun B' => by ext y; simp }
  let colEquiv : ColIdx ι r e ≃ ColIdx ι' r e :=
    { toFun := fun col => ⟨(col.1.1.map π.toEmbedding, col.1.2.map π.toEmbedding),
        ⟨by rw [Finset.card_map, col.2.1], by rw [Finset.card_map, col.2.2.1],
         by rw [Finset.disjoint_left]; intro y h1 h2
            rcases Finset.mem_map.mp h1 with ⟨a, ha, rfl⟩
            rcases Finset.mem_map.mp h2 with ⟨b, hb, hEq⟩
            exact Finset.disjoint_left.mp col.2.2.2 ha (π.injective hEq ▸ hb)⟩⟩
      invFun := fun col' => ⟨(col'.1.1.map π.symm.toEmbedding, col'.1.2.map π.symm.toEmbedding),
        ⟨by rw [Finset.card_map, col'.2.1], by rw [Finset.card_map, col'.2.2.1],
         by rw [Finset.disjoint_left]; intro y h1 h2
            rcases Finset.mem_map.mp h1 with ⟨a, ha, rfl⟩
            rcases Finset.mem_map.mp h2 with ⟨b, hb, hEq⟩
            exact Finset.disjoint_left.mp col'.2.2.2 ha (π.symm.injective hEq ▸ hb)⟩⟩
      left_inv := fun col => by ext x <;> simp
      right_inv := fun col' => by ext y <;> simp }
  have hentry : ∀ (B : RowIdx ι r) (col : ColIdx ι r e),
      chowdhuryMatrix G' e (rowEquiv B) (colEquiv col) =
        rowFac B * ((LinearMap.toMatrix' T.toLinearMap).det ^ e * ∏ u ∈ col.1.1, (c u : F)) *
          chowdhuryMatrix G e B col := by
    intro B col
    simp only [chowdhuryMatrix, rowEquiv, colEquiv, Equiv.coe_fn_mk]
    have hsub : col.1.2.map π.toEmbedding ⊆ B.1.map π.toEmbedding ↔ col.1.2 ⊆ B.1 :=
      Finset.map_subset_map
    have hdisj : Disjoint (B.1.map π.toEmbedding) (col.1.1.map π.toEmbedding) ↔ Disjoint B.1 col.1.1 := by
      simp only [Finset.disjoint_left, Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · intro h a ha hU; exact h ⟨a, ha, rfl⟩ ⟨a, hU, rfl⟩
      · rintro h _ ⟨a, ha, rfl⟩ ⟨b, hb, hEq⟩; exact h ha (π.injective hEq ▸ hb)
    simp only [hsub, hdisj]
    split_ifs with hcond
    · rw [Finset.prod_map]
      simp only [Equiv.coe_toEmbedding]
      calc
        (∏ u ∈ col.1.1, Matrix.det (arcMat G' (π u) (B.1.map π.toEmbedding) _))
            = ∏ u ∈ col.1.1, (((Equiv.Perm.sign (σ B) : F) * ∏ x ∈ B.1, (c x : F)) *
                ((LinearMap.toMatrix' T.toLinearMap).det * (c u : F)) *
                Matrix.det (arcMat G u B.1 B.2)) := by
              refine Finset.prod_congr rfl fun u _ => ?_
              rw [hσ B u]; ring
        _ = (∏ _u ∈ col.1.1, ((Equiv.Perm.sign (σ B) : F) * ∏ x ∈ B.1, (c x : F))) *
            (∏ u ∈ col.1.1, ((LinearMap.toMatrix' T.toLinearMap).det * (c u : F))) *
            (∏ u ∈ col.1.1, Matrix.det (arcMat G u B.1 B.2)) := by
              rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
        _ = rowFac B * ((LinearMap.toMatrix' T.toLinearMap).det ^ e * ∏ u ∈ col.1.1, (c u : F)) *
            (∏ u ∈ col.1.1, Matrix.det (arcMat G u B.1 B.2)) := by
              rw [Finset.prod_const, col.2.1, Finset.prod_mul_distrib, Finset.prod_const, col.2.1]
    · simp
  have hfwd : ∀ v : leftKernel (chowdhuryMatrix G e),
      (fun B' : RowIdx ι' r => (rowFac (rowEquiv.symm B'))⁻¹ * v.1 (rowEquiv.symm B')) ∈
        leftKernel (chowdhuryMatrix G' e) := by
    intro v
    rw [mem_leftKernel_iff]
    intro col'
    let col := colEquiv.symm col'
    have hcol' : col' = colEquiv col := (colEquiv.apply_symm_apply col').symm
    rw [hcol']
    rw [← Equiv.sum_comp rowEquiv]
    have hsum : (∑ B : RowIdx ι r,
        (rowFac (rowEquiv.symm (rowEquiv B)))⁻¹ * v.1 (rowEquiv.symm (rowEquiv B)) *
          chowdhuryMatrix G' e (rowEquiv B) (colEquiv col)) =
        ((LinearMap.toMatrix' T.toLinearMap).det ^ e * ∏ u ∈ col.1.1, (c u : F)) *
          ∑ B : RowIdx ι r, v.1 B * chowdhuryMatrix G e B col := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun B _ => ?_
      rw [Equiv.symm_apply_apply, hentry B col]
      have hcancel : (rowFac B)⁻¹ * rowFac B = 1 := inv_mul_cancel₀ (hrowFac_ne B)
      calc
        (rowFac B)⁻¹ * v.1 B * (rowFac B * ((LinearMap.toMatrix' T.toLinearMap).det ^ e * ∏ u ∈ col.1.1, (c u : F)) * chowdhuryMatrix G e B col)
            = ((rowFac B)⁻¹ * rowFac B) * (((LinearMap.toMatrix' T.toLinearMap).det ^ e * ∏ u ∈ col.1.1, (c u : F)) * (v.1 B * chowdhuryMatrix G e B col)) := by ring
        _ = _ := by rw [hcancel, one_mul]
    rw [hsum, mem_leftKernel_iff.mp v.2 col, mul_zero]
  have hbwd : ∀ w : leftKernel (chowdhuryMatrix G' e),
      (fun B : RowIdx ι r => rowFac B * w.1 (rowEquiv B)) ∈ leftKernel (chowdhuryMatrix G e) := by
    intro w
    rw [mem_leftKernel_iff]
    intro col
    have hcolFac : (LinearMap.toMatrix' T.toLinearMap).det ^ e * ∏ u ∈ col.1.1, (c u : F) ≠ 0 :=
      mul_ne_zero (pow_ne_zero e hdetT) (Finset.prod_ne_zero_iff.mpr fun u _ => (c u).ne_zero)
    have hw := mem_leftKernel_iff.mp w.2 (colEquiv col)
    rw [← Equiv.sum_comp rowEquiv] at hw
    have hsum : (∑ B : RowIdx ι r, w.1 (rowEquiv B) * chowdhuryMatrix G' e (rowEquiv B) (colEquiv col)) =
        ((LinearMap.toMatrix' T.toLinearMap).det ^ e * ∏ u ∈ col.1.1, (c u : F)) *
          ∑ B : RowIdx ι r, (rowFac B * w.1 (rowEquiv B)) * chowdhuryMatrix G e B col := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun B _ => ?_
      rw [hentry B col]; ring
    rw [hsum, mul_eq_zero, or_iff_right hcolFac] at hw
    exact hw
  exact
    { toFun := fun v => ⟨fun B' => (rowFac (rowEquiv.symm B'))⁻¹ * v.1 (rowEquiv.symm B'), hfwd v⟩
      invFun := fun w => ⟨fun B => rowFac B * w.1 (rowEquiv B), hbwd w⟩
      map_add' := fun v₁ v₂ => by ext B'; simp [mul_add]
      map_smul' := fun s v => by ext B'; simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
      left_inv := fun v => by ext B; simp [mul_inv_cancel_left₀ (hrowFac_ne B)]
      right_inv := fun w => by ext B'; simp [inv_mul_cancel_left₀ (hrowFac_ne (rowEquiv.symm B'))] }

lemma linearEquiv_preserves_leftNullity {ι ι' : Type*} [Fintype ι] [Fintype ι']
    [LinearOrder ι] [LinearOrder ι'] {r e : ℕ}
    {G : ι → Fin (r + 1) → F} {G' : ι' → Fin (r + 1) → F}
    (hEq : IsLinearEquiv G G') :
    leftNullity (chowdhuryMatrix G e) = leftNullity (chowdhuryMatrix G' e) :=
  (leftKernelEquivOfLinearEquiv (e := e) hEq).finrank_eq

private lemma hasFullSupport_of_linearEquiv {ι ι' : Type*} [Fintype ι] [Fintype ι']
    [LinearOrder ι] [LinearOrder ι'] {r e : ℕ}
    {G₁ : ι → Fin (r + 1) → F} {G₂ : ι' → Fin (r + 1) → F}
    (hE : IsLinearEquiv G₁ G₂)
    (hfs : HasFullSupportLeftKernel (chowdhuryMatrix G₁ e)) :
    HasFullSupportLeftKernel (chowdhuryMatrix G₂ e) := by
  classical
  rcases hE with ⟨T, c, π, hG₂⟩
  rcases hfs with ⟨v, hv, hsupp⟩
  let σ : RowIdx ι r → Equiv.Perm (Fin (r + 1)) := fun B =>
    (det_arcMat_linearEquiv T c π hG₂ B.1 B.2).choose
  let rowFac : RowIdx ι r → F := fun B =>
    ((Equiv.Perm.sign (σ B) : F) * ∏ x ∈ B.1, (c x : F)) ^ e
  have hrowFac_ne : ∀ B : RowIdx ι r, rowFac B ≠ 0 := fun B =>
    pow_ne_zero e (mul_ne_zero (by rcases Int.units_eq_one_or (Equiv.Perm.sign (σ B)) with h1 | h1 <;> simp [h1])
      (Finset.prod_ne_zero_iff.mpr fun x _ => (c x).ne_zero))
  let rowEquiv : RowIdx ι r ≃ RowIdx ι' r :=
    { toFun := fun B => ⟨B.1.map π.toEmbedding, by rw [Finset.card_map, B.2]⟩
      invFun := fun B' => ⟨B'.1.map π.symm.toEmbedding, by rw [Finset.card_map, B'.2]⟩
      left_inv := fun B => by ext x; simp
      right_inv := fun B' => by ext y; simp }
  refine ⟨fun B' => (rowFac (rowEquiv.symm B'))⁻¹ * v (rowEquiv.symm B'), ?_, ?_⟩
  · rw [mem_leftKernel_iff]
    intro col'
    let col : ColIdx ι r e := ⟨(col'.1.1.map π.symm.toEmbedding, col'.1.2.map π.symm.toEmbedding),
      ⟨by rw [Finset.card_map, col'.2.1], by rw [Finset.card_map, col'.2.2.1],
       by rw [Finset.disjoint_left]; intro y h1 h2
          rcases Finset.mem_map.mp h1 with ⟨a, ha, rfl⟩
          rcases Finset.mem_map.mp h2 with ⟨b, hb, hEq⟩
          exact Finset.disjoint_left.mp col'.2.2.2 ha (π.symm.injective hEq ▸ hb)⟩⟩
    have hσ : ∀ (B : RowIdx ι r) (u : ι),
        Matrix.det (arcMat G₂ (π u) (B.1.map π.toEmbedding) (by rw [Finset.card_map, B.2])) =
          (Equiv.Perm.sign (σ B) : F) * (LinearMap.toMatrix' T.toLinearMap).det *
            (c u : F) * (∏ x ∈ B.1, (c x : F)) * Matrix.det (arcMat G₁ u B.1 B.2) :=
      fun B => (det_arcMat_linearEquiv T c π hG₂ B.1 B.2).choose_spec
    rw [← Equiv.sum_comp rowEquiv]
    have hsum : (∑ B : RowIdx ι r, (rowFac B)⁻¹ * v B * chowdhuryMatrix G₂ e (rowEquiv B) col') =
        ((LinearMap.toMatrix' T.toLinearMap).det ^ e * ∏ u ∈ col.1.1, (c u : F)) *
          ∑ B : RowIdx ι r, v B * chowdhuryMatrix G₁ e B col := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun B _ => ?_
      have hcol'_eq : col'.1.1 = col.1.1.map π.toEmbedding ∧ col'.1.2 = col.1.2.map π.toEmbedding := by
        constructor <;> (ext y; simp [col])
      have hdisj : Disjoint (B.1.map π.toEmbedding) (col.1.1.map π.toEmbedding) ↔ Disjoint B.1 col.1.1 := by
        simp only [Finset.disjoint_left, Finset.mem_map, Equiv.coe_toEmbedding]
        constructor
        · intro h a ha hU; exact h ⟨a, ha, rfl⟩ ⟨a, hU, rfl⟩
        · rintro h _ ⟨a, ha, rfl⟩ ⟨b, hb, hEq⟩; exact h ha (π.injective hEq ▸ hb)
      simp only [chowdhuryMatrix, rowEquiv, Equiv.coe_fn_mk, hcol'_eq.1, hcol'_eq.2,
        Finset.map_subset_map, hdisj]
      split_ifs with hcond
      · rw [Finset.prod_map]
        simp only [Equiv.coe_toEmbedding]
        have hprod : (∏ u ∈ col.1.1, Matrix.det (arcMat G₂ (π u) (B.1.map π.toEmbedding) (by rw [Finset.card_map, B.2]))) =
            rowFac B * ((LinearMap.toMatrix' T.toLinearMap).det ^ e * ∏ u ∈ col.1.1, (c u : F)) *
              ∏ u ∈ col.1.1, Matrix.det (arcMat G₁ u B.1 B.2) := by
          calc
            (∏ u ∈ col.1.1, Matrix.det (arcMat G₂ (π u) (B.1.map π.toEmbedding) _))
                = ∏ u ∈ col.1.1, (((Equiv.Perm.sign (σ B) : F) * ∏ x ∈ B.1, (c x : F)) *
                    ((LinearMap.toMatrix' T.toLinearMap).det * (c u : F)) *
                    Matrix.det (arcMat G₁ u B.1 B.2)) := by
                  refine Finset.prod_congr rfl fun u _ => ?_
                  rw [hσ B u]; ring
            _ = rowFac B * ((LinearMap.toMatrix' T.toLinearMap).det ^ e * ∏ u ∈ col.1.1, (c u : F)) *
                  ∏ u ∈ col.1.1, Matrix.det (arcMat G₁ u B.1 B.2) := by
                  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
                      Finset.prod_mul_distrib, Finset.prod_const, col.2.1]
        rw [hprod]
        have hcancel : (rowFac B)⁻¹ * rowFac B = 1 := inv_mul_cancel₀ (hrowFac_ne B)
        calc
          (rowFac B)⁻¹ * v B * (rowFac B * ((LinearMap.toMatrix' T.toLinearMap).det ^ e * ∏ u ∈ col.1.1, (c u : F)) * ∏ u ∈ col.1.1, Matrix.det (arcMat G₁ u B.1 B.2))
              = ((rowFac B)⁻¹ * rowFac B) * (((LinearMap.toMatrix' T.toLinearMap).det ^ e * ∏ u ∈ col.1.1, (c u : F)) * (v B * ∏ u ∈ col.1.1, Matrix.det (arcMat G₁ u B.1 B.2))) := by ring
          _ = _ := by rw [hcancel, one_mul]
      · simp
    simpa only [Equiv.symm_apply_apply] using (by rw [hsum, mem_leftKernel_iff.mp hv col, mul_zero])
  · intro B'
    exact mul_ne_zero (inv_ne_zero (hrowFac_ne (rowEquiv.symm B'))) (hsupp (rowEquiv.symm B'))

lemma linearEquiv_preserves_fullSupport {ι ι' : Type*} [Fintype ι] [Fintype ι']
    [LinearOrder ι] [LinearOrder ι'] {r e : ℕ}
    {G : ι → Fin (r + 1) → F} {G' : ι' → Fin (r + 1) → F}
    (hEq : IsLinearEquiv G G') :
    HasFullSupportLeftKernel (chowdhuryMatrix G e) ↔
      HasFullSupportLeftKernel (chowdhuryMatrix G' e) :=
  ⟨hasFullSupport_of_linearEquiv hEq, hasFullSupport_of_linearEquiv hEq.symm⟩

/-- Linear independence of finite-dimensional vectors is preserved under any ring homomorphism
`φ : F →+* K` between fields. -/
lemma linearIndependent_map_fieldHom {K : Type*} [Field K] (φ : F →+* K)
    {s : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {v : Fin s → (κ → F)} (hv : LinearIndependent F v) :
    LinearIndependent K (fun i j => φ (v i j)) := by
  let L : (Fin s → F) →ₗ[F] (κ → F) :=
    { toFun := fun c => ∑ i : Fin s, c i • v i
      map_add' := fun c₁ c₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  have hLinj : LinearMap.ker L = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    have hdep : ∑ i : Fin s, c i • v i = 0 := hc
    ext i
    exact Fintype.linearIndependent_iff.mp hv c hdep i
  rcases L.exists_leftInverse_of_injective hLinj with ⟨R, hRL⟩
  let A : Matrix (Fin s) κ F := LinearMap.toMatrix' R
  have hAV : ∀ k i : Fin s, ∑ j : κ, A k j * v i j = if k = i then 1 else 0 := by
    intro k i
    have h1 := LinearMap.congr_fun hRL (Pi.single i (1 : F))
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1
    have hLsingle : L (Pi.single i (1 : F)) = v i := by
      simp [L, Pi.single_apply]
    rw [hLsingle] at h1
    have h2 := congr_fun h1 k
    have hR : R (v i) k = ∑ j : κ, A k j * v i j := by
      simpa [A, Matrix.mulVec, dotProduct] using
        (congr_fun (LinearMap.toMatrix'_mulVec R (v i)) k).symm
    rw [hR] at h2
    simpa [Pi.single_apply, eq_comm] using h2
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  have hsum : ∑ j : κ, φ (A k j) * (∑ i : Fin s, c i • (fun j' => φ (v i j'))) j = 0 := by
    rw [hc]; simp
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum] at hsum
  rw [Finset.sum_comm] at hsum
  have hsimp : (∑ i : Fin s, ∑ j : κ, φ (A k j) * (c i * φ (v i j))) = c k := by
    calc
      (∑ i : Fin s, ∑ j : κ, φ (A k j) * (c i * φ (v i j)))
          = ∑ i : Fin s, c i * ∑ j : κ, φ (A k j) * φ (v i j) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i : Fin s, c i * φ (∑ j : κ, A k j * v i j) := by
            refine Finset.sum_congr rfl fun i _ => by simp [map_sum, map_mul]
      _ = ∑ i : Fin s, c i * (if k = i then (1 : K) else 0) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hAV k i]
            split_ifs <;> simp
      _ = c k := by simp
  rw [hsimp] at hsum
  exact hsum

/-- **Lemma 2(2a) (Field-Extension Stability of Left Nullity):**
For any ring homomorphism `φ : F →+* K` between fields and any finite matrix `M`,
`leftNullity (M.map φ) = leftNullity M`. -/
theorem fieldExtension_preserves_leftNullity {K : Type*} [Field K] (φ : F →+* K)
    {ρ κ : Type*} [Fintype ρ] [Fintype κ] [DecidableEq ρ] [DecidableEq κ]
    (M : Matrix ρ κ F) :
    leftNullity (M.map φ) = leftNullity M := by
  -- Step 1: leftNullity M ≤ leftNullity (M.map φ)
  have hker_le : leftNullity M ≤ leftNullity (M.map φ) := by
    let b := Module.finBasis F (leftKernel M)
    let vK : Fin (leftNullity M) → leftKernel (M.map φ) := fun i =>
      ⟨fun r => φ ((b i).1 r), by
        rw [mem_leftKernel_iff]
        intro c
        have hc := mem_leftKernel_iff.mp (b i).2 c
        have hmap : φ (∑ r : ρ, (b i).1 r * M r c) = 0 := by rw [hc, map_zero]
        simpa [map_sum, map_mul, Matrix.map_apply] using hmap⟩
    have hvF : LinearIndependent F (fun i => (b i).1) :=
      b.linearIndependent.map' (leftKernel M).subtype (Submodule.ker_subtype _)
    have hvK_amb : LinearIndependent K (fun i => (vK i).1) :=
      linearIndependent_map_fieldHom φ hvF
    have hvK : LinearIndependent K vK :=
      hvK_amb.of_comp (leftKernel (M.map φ)).subtype
    have hcard := hvK.fintype_card_le_finrank
    rw [Fintype.card_fin] at hcard
    exact hcard
  -- Step 2: finrank (range Mᵀ.mulVecLin) ≤ finrank (range (M.map φ)ᵀ.mulVecLin)
  let rF := Module.finrank F (LinearMap.range (Matrix.mulVecLin M.transpose))
  let rK := Module.finrank K (LinearMap.range (Matrix.mulVecLin (M.map φ).transpose))
  have hrange_le : rF ≤ rK := by
    let b := Module.finBasis F (LinearMap.range (Matrix.mulVecLin M.transpose))
    let wK : Fin rF → LinearMap.range (Matrix.mulVecLin (M.map φ).transpose) := fun i =>
      ⟨fun c => φ ((b i).1 c), by
        rcases (b i).2 with ⟨x, hx⟩
        refine ⟨fun r => φ (x r), ?_⟩
        ext c
        have hx' := congr_fun hx c
        have hmap := congr_arg φ hx'
        simpa [Matrix.mulVecLin_apply, Matrix.mulVec, Matrix.vecMul, dotProduct,
               Matrix.transpose_apply, Matrix.map_apply, map_sum, map_mul] using hmap⟩
    have hwF : LinearIndependent F (fun i => (b i).1) :=
      b.linearIndependent.map' (LinearMap.range (Matrix.mulVecLin M.transpose)).subtype
        (Submodule.ker_subtype _)
    have hwK_amb : LinearIndependent K (fun i => (wK i).1) :=
      linearIndependent_map_fieldHom φ hwF
    have hwK : LinearIndependent K wK :=
      hwK_amb.of_comp (LinearMap.range (Matrix.mulVecLin (M.map φ).transpose)).subtype
    have hcard := hwK.fintype_card_le_finrank
    simpa [rF, rK, Fintype.card_fin] using hcard
  -- Step 3: Rank-nullity over F and over K gives equality
  have hrnF : rF + leftNullity M = Fintype.card ρ := by
    have h := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin M.transpose)
    rw [Module.finrank_pi] at h
    exact h
  have hrnK : rK + leftNullity (M.map φ) = Fintype.card ρ := by
    have h := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (M.map φ).transpose)
    rw [Module.finrank_pi] at h
    exact h
  omega

lemma chowdhuryMatrix_map {K : Type*} [Field K] (φ : F →+* K)
    {ι : Type*} [LinearOrder ι] {r e : ℕ} (G : ι → Fin (r + 1) → F) :
    (chowdhuryMatrix G e).map φ = chowdhuryMatrix (fun a i => φ (G a i)) e := by
  ext B col
  simp only [Matrix.map_apply, chowdhuryMatrix]
  split_ifs
  · rw [map_prod]
    refine Finset.prod_congr rfl fun u _ => ?_
    rw [RingHom.map_det]
    congr 1
    ext i j
    refine Fin.cases ?_ ?_ j <;> simp [arcMat]
  · simp

/-- Symmetric power polynomial `Q_i(A) = (a + b X)^{r - i} (c + d X)^i` in `K[X]`. -/
noncomputable def symPowPoly {R : Type*} [CommRing R] (r : ℕ) (A : Matrix (Fin 2) (Fin 2) R)
    (i : Fin (r + 1)) : Polynomial R :=
  (Polynomial.C (A 0 0) + Polynomial.C (A 0 1) * Polynomial.X) ^ (r - i.val) *
    (Polynomial.C (A 1 0) + Polynomial.C (A 1 1) * Polynomial.X) ^ i.val

/-- Matrix `Sym^r(A)` of the `r`-th symmetric power action on `R^{r+1}`. -/
noncomputable def symPowMatrix {R : Type*} [CommRing R] (r : ℕ) (A : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
  fun i j => (symPowPoly r A i).coeff j.val

lemma symPowPoly_natDegree_le {R : Type*} [CommRing R] (r : ℕ) (A : Matrix (Fin 2) (Fin 2) R)
    (i : Fin (r + 1)) :
    (symPowPoly r A i).natDegree ≤ r := by
  unfold symPowPoly
  have h1 : (Polynomial.C (A 0 0) + Polynomial.C (A 0 1) * Polynomial.X).natDegree ≤ 1 := by
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
    exact le_trans (Polynomial.natDegree_C_mul_le _ _) Polynomial.natDegree_X_le
  have h2 : (Polynomial.C (A 1 0) + Polynomial.C (A 1 1) * Polynomial.X).natDegree ≤ 1 := by
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
    exact le_trans (Polynomial.natDegree_C_mul_le _ _) Polynomial.natDegree_X_le
  have hp1 : ((Polynomial.C (A 0 0) + Polynomial.C (A 0 1) * Polynomial.X) ^ (r - i.val)).natDegree ≤ r - i.val :=
    le_trans Polynomial.natDegree_pow_le (by simpa using Nat.mul_le_mul_left (r - i.val) h1)
  have hp2 : ((Polynomial.C (A 1 0) + Polynomial.C (A 1 1) * Polynomial.X) ^ i.val).natDegree ≤ i.val :=
    le_trans Polynomial.natDegree_pow_le (by simpa using Nat.mul_le_mul_left i.val h2)
  have hmul := Polynomial.natDegree_mul_le (p := (Polynomial.C (A 0 0) + Polynomial.C (A 0 1) * Polynomial.X) ^ (r - i.val))
    (q := (Polynomial.C (A 1 0) + Polynomial.C (A 1 1) * Polynomial.X) ^ i.val)
  omega

/-- Key homogeneous evaluation identity for `symPowMatrix`:
`∑_j (Sym^r(A))_{ij} s^{r-j} t^j = (a s + b t)^{r-i} (c s + d t)^i`. -/
lemma symPowMatrix_mulVec_nrcVec {R : Type*} [CommRing R] (r : ℕ) (A : Matrix (Fin 2) (Fin 2) R)
    (s t : R) :
    (symPowMatrix r A).mulVec (nrcVec r (s, t)) =
      nrcVec r (A 0 0 * s + A 0 1 * t, A 1 0 * s + A 1 1 * t) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, symPowMatrix, nrcVec]
  have hhomog : ∀ (u v : R) (n : ℕ),
      (u * s + v * t) ^ n = ∑ k ∈ Finset.range (n + 1),
        ((Polynomial.C u + Polynomial.C v * Polynomial.X) ^ n).coeff k * (s ^ (n - k) * t ^ k) := by
    intro u v n
    rw [add_comm (u * s) (v * t), add_pow]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hcoeff : ((Polynomial.C u + Polynomial.C v * Polynomial.X) ^ n).coeff k =
        u ^ (n - k) * v ^ k * (n.choose k : R) := by
      rw [add_comm (Polynomial.C u) (Polynomial.C v * Polynomial.X), add_pow]
      change (Polynomial.lcoeff R k) _ = _
      rw [map_sum]
      rw [Finset.sum_eq_single k]
      · simp only [Polynomial.lcoeff_apply]
        rw [mul_pow, ← map_pow, ← map_pow]
        have hterm : Polynomial.C (v ^ k) * Polynomial.X ^ k * Polynomial.C (u ^ (n - k)) * (n.choose k : Polynomial R) =
            Polynomial.C (u ^ (n - k) * v ^ k * (n.choose k : R)) * Polynomial.X ^ k := by
          simp only [map_mul, map_natCast]; ring
        rw [hterm, Polynomial.coeff_C_mul_X_pow, if_pos rfl]
      · intro j hj hne
        simp only [Polynomial.lcoeff_apply]
        rw [mul_pow, ← map_pow, ← map_pow]
        have hterm : Polynomial.C (v ^ j) * Polynomial.X ^ j * Polynomial.C (u ^ (n - j)) * (n.choose j : Polynomial R) =
            Polynomial.C (u ^ (n - j) * v ^ j * (n.choose j : R)) * Polynomial.X ^ j := by
          simp only [map_mul, map_natCast]; ring
        rw [hterm, Polynomial.coeff_C_mul_X_pow, if_neg hne.symm]
      · intro hnot; exact absurd hk hnot
    rw [hcoeff, mul_pow, mul_pow]
    ring
  let P₁ : Polynomial R := (Polynomial.C (A 0 0) + Polynomial.C (A 0 1) * Polynomial.X) ^ (r - i.val)
  let P₂ : Polynomial R := (Polynomial.C (A 1 0) + Polynomial.C (A 1 1) * Polynomial.X) ^ i.val
  have h1 := hhomog (A 0 0) (A 0 1) (r - i.val)
  have h2 := hhomog (A 1 0) (A 1 1) i.val
  rw [h1, h2, Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  calc
    ∑ x ∈ Finset.range (r - i.val + 1) ×ˢ Finset.range (i.val + 1),
        P₁.coeff x.1 * (s ^ (r - i.val - x.1) * t ^ x.1) *
          (P₂.coeff x.2 * (s ^ (i.val - x.2) * t ^ x.2))
        = ∑ x ∈ Finset.range (r - i.val + 1) ×ˢ Finset.range (i.val + 1),
            (P₁.coeff x.1 * P₂.coeff x.2) * (s ^ (r - (x.1 + x.2)) * t ^ (x.1 + x.2)) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rcases Finset.mem_product.mp hx with ⟨hx1, hx2⟩
          have h1' : x.1 ≤ r - i.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx1)
          have h2' : x.2 ≤ i.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx2)
          have hi : i.val ≤ r := Nat.le_of_lt_succ i.isLt
          have hexp : r - i.val - x.1 + (i.val - x.2) = r - (x.1 + x.2) := by omega
          calc
            P₁.coeff x.1 * (s ^ (r - i.val - x.1) * t ^ x.1) *
                (P₂.coeff x.2 * (s ^ (i.val - x.2) * t ^ x.2))
                = (P₁.coeff x.1 * P₂.coeff x.2) *
                    ((s ^ (r - i.val - x.1) * s ^ (i.val - x.2)) * (t ^ x.1 * t ^ x.2)) := by ring
            _ = (P₁.coeff x.1 * P₂.coeff x.2) * (s ^ (r - (x.1 + x.2)) * t ^ (x.1 + x.2)) := by
                    rw [← pow_add, ← pow_add, hexp]
    _ = ∑ j : Fin (r + 1), (∑ x ∈ Finset.antidiagonal j.val, P₁.coeff x.1 * P₂.coeff x.2) *
          (s ^ (r - j.val) * t ^ j.val) := by
          rw [Fin.sum_univ_eq_sum_range (fun j => (∑ x ∈ Finset.antidiagonal j, P₁.coeff x.1 * P₂.coeff x.2) * (s ^ (r - j) * t ^ j))]
          have hanti : (∑ j ∈ Finset.range (r + 1), (∑ x ∈ Finset.antidiagonal j, P₁.coeff x.1 * P₂.coeff x.2) * (s ^ (r - j) * t ^ j)) =
              ∑ j ∈ Finset.range (r + 1), ∑ x ∈ Finset.antidiagonal j,
                (P₁.coeff x.1 * P₂.coeff x.2) * (s ^ (r - (x.1 + x.2)) * t ^ (x.1 + x.2)) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun x hx => ?_
            rw [Finset.mem_antidiagonal.mp hx]
          rw [hanti, ← Finset.sum_biUnion]
          · refine Finset.sum_subset ?_ ?_
            · intro x hx
              rcases Finset.mem_product.mp hx with ⟨hx1, hx2⟩
              have h1' : x.1 ≤ r - i.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx1)
              have h2' : x.2 ≤ i.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx2)
              have hi : i.val ≤ r := Nat.le_of_lt_succ i.isLt
              exact Finset.mem_biUnion.mpr ⟨x.1 + x.2, Finset.mem_range.mpr (by omega),
                Finset.mem_antidiagonal.mpr rfl⟩
            · intro x hx hnot
              rcases Finset.mem_biUnion.mp hx with ⟨j, _, hj⟩
              have hsum_j : x.1 + x.2 = j := Finset.mem_antidiagonal.mp hj
              rw [hsum_j]
              by_cases h1' : x.1 ≤ r - i.val
              · have h2' : ¬ x.2 ≤ i.val := fun h2' => hnot (Finset.mem_product.mpr
                  ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩)
                have hdeg2 : P₂.natDegree ≤ i.val := by
                  have hlin : (Polynomial.C (A 1 0) + Polynomial.C (A 1 1) * Polynomial.X).natDegree ≤ 1 := by
                    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
                    exact le_trans (Polynomial.natDegree_C_mul_le _ _) Polynomial.natDegree_X_le
                  exact le_trans Polynomial.natDegree_pow_le (by simpa using Nat.mul_le_mul_left i.val hlin)
                rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P₂.natDegree < x.2), mul_zero, zero_mul]
              · have hdeg1 : P₁.natDegree ≤ r - i.val := by
                  have hlin : (Polynomial.C (A 0 0) + Polynomial.C (A 0 1) * Polynomial.X).natDegree ≤ 1 := by
                    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
                    exact le_trans (Polynomial.natDegree_C_mul_le _ _) Polynomial.natDegree_X_le
                  exact le_trans Polynomial.natDegree_pow_le (by simpa using Nat.mul_le_mul_left (r - i.val) hlin)
                rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P₁.natDegree < x.1), zero_mul, zero_mul]
          · intro j₁ _ j₂ _ hne
            change Disjoint (Finset.antidiagonal j₁) (Finset.antidiagonal j₂)
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            exact hne ((Finset.mem_antidiagonal.mp hx1).symm.trans (Finset.mem_antidiagonal.mp hx2))
    _ = ∑ j : Fin (r + 1), (symPowPoly r A i).coeff j.val * (s ^ (r - j.val) * t ^ j.val) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [symPowPoly, Polynomial.coeff_mul]

/-- Functoriality `Sym^r(A * B) = Sym^r(A) * Sym^r(B)` over any commutative ring `R`. -/
lemma symPowMatrix_mul {R : Type*} [CommRing R] (r : ℕ) (A B : Matrix (Fin 2) (Fin 2) R) :
    symPowMatrix r (A * B) = symPowMatrix r A * symPowMatrix r B := by
  ext i k
  let s : Polynomial R := Polynomial.C (B 0 0) + Polynomial.C (B 0 1) * Polynomial.X
  let t : Polynomial R := Polynomial.C (B 1 0) + Polynomial.C (B 1 1) * Polynomial.X
  let A' : Matrix (Fin 2) (Fin 2) (Polynomial R) := A.map Polynomial.C
  have h1 := congr_fun (symPowMatrix_mulVec_nrcVec r A' s t) i
  simp only [Matrix.mulVec, dotProduct, nrcVec] at h1
  have hA' : ∀ j : Fin (r + 1), symPowMatrix r A' i j = Polynomial.C (symPowMatrix r A i j) := by
    intro j
    simp only [symPowMatrix, symPowPoly, A', Matrix.map_apply]
    have hmap : ((Polynomial.C (Polynomial.C (A 0 0)) + Polynomial.C (Polynomial.C (A 0 1)) * Polynomial.X) ^ (r - i.val) *
        (Polynomial.C (Polynomial.C (A 1 0)) + Polynomial.C (Polynomial.C (A 1 1)) * Polynomial.X) ^ i.val) =
        ((Polynomial.C (A 0 0) + Polynomial.C (A 0 1) * Polynomial.X) ^ (r - i.val) *
        (Polynomial.C (A 1 0) + Polynomial.C (A 1 1) * Polynomial.X) ^ i.val).map Polynomial.C := by
      simp [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add]
    rw [hmap, Polynomial.coeff_map]
  have hst : A' 0 0 * s + A' 0 1 * t = Polynomial.C ((A * B) 0 0) + Polynomial.C ((A * B) 0 1) * Polynomial.X ∧
      A' 1 0 * s + A' 1 1 * t = Polynomial.C ((A * B) 1 0) + Polynomial.C ((A * B) 1 1) * Polynomial.X := by
    constructor <;> (simp [A', s, t, Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul]; ring)
  rw [hst.1, hst.2] at h1
  have hcoeff := congr_arg (Polynomial.lcoeff R k.val) h1
  simp only [map_sum, Polynomial.lcoeff_apply, hA', Polynomial.coeff_C_mul] at hcoeff
  simpa [symPowMatrix, symPowPoly, Matrix.mul_apply, s, t] using hcoeff.symm

lemma symPowMatrix_one {R : Type*} [CommRing R] (r : ℕ) :
    symPowMatrix r (1 : Matrix (Fin 2) (Fin 2) R) = 1 := by
  ext i j
  have h00 : (1 : Matrix (Fin 2) (Fin 2) R) 0 0 = 1 := rfl
  have h01 : (1 : Matrix (Fin 2) (Fin 2) R) 0 1 = 0 := rfl
  have h10 : (1 : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 := rfl
  have h11 : (1 : Matrix (Fin 2) (Fin 2) R) 1 1 = 1 := rfl
  simp only [symPowMatrix, symPowPoly, h00, h01, h10, h11, map_one, map_zero, zero_mul,
    add_zero, zero_add, one_pow, one_mul, Polynomial.coeff_X_pow, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hval : j.val ≠ i.val := fun h => hij (Fin.ext h.symm)
    simp [hij, hval]

/-- Invertible linear map `Sym^r(A) ∈ GL_{r+1}(K)` for `A, Ainv` with `A * Ainv = 1 = Ainv * A`. -/
noncomputable def symPowLinearEquiv {K : Type*} [Field K] (r : ℕ)
    (A Ainv : Matrix (Fin 2) (Fin 2) K)
    (h1 : A * Ainv = 1) (h2 : Ainv * A = 1) :
    (Fin (r + 1) → K) ≃ₗ[K] (Fin (r + 1) → K) :=
  LinearEquiv.ofLinearMap
    (Matrix.mulVecLin (symPowMatrix r A))
    (Matrix.mulVecLin (symPowMatrix r Ainv))
    (LinearMap.ext fun v => by
      simp [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← symPowMatrix_mul, h1, symPowMatrix_one])
    (LinearMap.ext fun v => by
      simp [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← symPowMatrix_mul, h2, symPowMatrix_one])

/-- **Lemma 2(2b) (`PGL(2, K)` Reduction to an Affine NRS):**
If `G` is an `m`-point NRS in `K^{r+1}` with `m ≥ 2` and `m ≤ Cardinal.mk K` (in particular,
whenever `Infinite K` or `Fintype.card K ≥ m`), then `G` is linearly equivalent over `K` to an
affine NRS `a ↦ affineNrcVec r (x a)` with `x : ι → K` injective. -/
theorem pgl2_to_affine_nrs {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    {r : ℕ} {G : ι → Fin (r + 1) → K}
    (hNRS : IsNRS r G) (hm2 : 2 ≤ Fintype.card ι) (hcard : (Fintype.card ι : Cardinal) ≤ Cardinal.mk K) :
    IsAffineNRS r G := by
  classical
  rcases hNRS with ⟨pt, hdist, hlin⟩
  -- Helper: from `pt'` with all first coordinates nonzero and pairwise nonzero brackets, get affine NRS
  have hfrom_nonzero : ∀ (pt' : ι → K × K),
      (∀ a, (pt' a).1 ≠ 0) →
      (∀ a b, a ≠ b → homogBracket (pt' a) (pt' b) ≠ 0) →
      IsLinearEquiv (fun a => nrcVec r (pt' a)) G →
      IsAffineNRS r G := by
    intro pt' hs hbr hle
    refine ⟨fun a => (pt' a).2 / (pt' a).1, ?_, ?_⟩
    · intro a b hab
      by_contra hne
      have h0 : homogBracket (pt' a) (pt' b) = 0 := by
        unfold homogBracket
        have h1 : (pt' a).2 * (pt' b).1 = (pt' b).2 * (pt' a).1 := (div_eq_div_iff (hs a) (hs b)).mp hab
        have h2 : (pt' a).1 * (pt' b).2 = (pt' a).2 * (pt' b).1 := by
          rw [mul_comm (pt' a).1 (pt' b).2, h1]
        exact sub_eq_zero.mpr h2
      exact hbr a b hne h0
    · refine IsLinearEquiv.trans ?_ hle
      refine ⟨LinearEquiv.refl K _, fun a => Units.mk0 ((pt' a).1 ^ r) (pow_ne_zero r (hs a)), Equiv.refl ι, ?_⟩
      intro a
      ext i
      simp only [Equiv.refl_apply, LinearEquiv.refl_apply, Units.val_mk0, Pi.smul_apply,
        smul_eq_mul, nrcVec, affineNrcVec, div_pow]
      have hi : i.val ≤ r := Nat.le_of_lt_succ i.isLt
      have hpow : (pt' a).1 ^ r = (pt' a).1 ^ (r - i.val) * (pt' a).1 ^ i.val := by
        rw [← pow_add, Nat.sub_add_cancel hi]
      rw [hpow]
      field_simp [hs a]
  by_cases hall : ∀ a : ι, (pt a).1 ≠ 0
  · exact hfrom_nonzero pt hall hdist hlin
  · push_neg at hall
    rcases hall with ⟨a₀, ha₀⟩
    -- All `a ≠ a₀` have `(pt a).1 ≠ 0`
    have hother : ∀ a : ι, a ≠ a₀ → (pt a).1 ≠ 0 := by
      intro a hne h0
      have hbr : homogBracket (pt a) (pt a₀) = 0 := by
        unfold homogBracket; rw [h0, ha₀]; ring
      exact hdist a a₀ hne hbr
    -- Also `(pt a₀).2 ≠ 0` since `|ι| ≥ 2`
    have ha₀_snd : (pt a₀).2 ≠ 0 := by
      have hex : ∃ b : ι, b ≠ a₀ := by
        by_contra h
        push_neg at h
        have hle1 : Fintype.card ι ≤ 1 := by
          rw [Fintype.card_le_one_iff]
          intro x y; rw [h x, h y]
        omega
      rcases hex with ⟨b, hb⟩
      intro h0
      have hbr : homogBracket (pt a₀) (pt b) = 0 := by
        unfold homogBracket; rw [ha₀, h0]; ring
      exact hdist a₀ b hb.symm hbr
    -- The forbidden set `S = {(pt a).2 / (pt a).1 | a ≠ a₀}` has cardinality `< |K|`
    let S : Finset K := (Finset.univ.erase a₀).image (fun a => (pt a).2 / (pt a).1)
    have hScard : S.card < Fintype.card ι := by
      calc
        S.card ≤ (Finset.univ.erase a₀).card := Finset.card_image_le
        _ = Fintype.card ι - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ a₀), Finset.card_univ]
        _ < Fintype.card ι := by omega
    have hex_z : ∃ z : K, z ∉ S := by
      by_contra hallS
      push_neg at hallS
      have hle : Cardinal.mk K ≤ (S.card : Cardinal) := by
        have hsub : (Set.univ : Set K) ⊆ (S : Set K) := fun z _ => hallS z
        simpa [Cardinal.mk_coe_finset] using Cardinal.mk_le_mk_of_subset hsub
      have hlt : (S.card : Cardinal) < (Fintype.card ι : Cardinal) := Nat.cast_lt.mpr hScard
      exact not_lt_of_ge hcard (lt_of_le_of_lt hle hlt)
    rcases hex_z with ⟨z, hz⟩
    let A : Matrix (Fin 2) (Fin 2) K := ![![z, -1], ![1, 0]]
    let Ainv : Matrix (Fin 2) (Fin 2) K := ![![0, 1], ![-1, z]]
    have hAA : A * Ainv = 1 := by
      rw [← Matrix.ext_iff]
      simp only [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
      simp [A, Ainv]
    have hAA' : Ainv * A = 1 := by
      rw [← Matrix.ext_iff]
      simp only [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
      simp [A, Ainv]
    let pt' : ι → K × K := fun a => (z * (pt a).1 - (pt a).2, (pt a).1)
    refine hfrom_nonzero pt' ?_ ?_ ?_
    · intro a
      by_cases ha : a = a₀
      · subst ha
        simp [pt', ha₀, ha₀_snd]
      · intro h0
        apply hz
        refine Finset.mem_image.mpr ⟨a, Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩, ?_⟩
        have h1 : z * (pt a).1 = (pt a).2 := sub_eq_zero.mp h0
        exact ((eq_div_iff (hother a ha)).mpr h1).symm
    · intro a b hab
      have hbr : homogBracket (pt' a) (pt' b) = homogBracket (pt a) (pt b) := by
        simp only [homogBracket, pt']; ring
      rw [hbr]
      exact hdist a b hab
    · refine IsLinearEquiv.trans ?_ hlin
      refine ⟨symPowLinearEquiv r Ainv A hAA' hAA, fun _ => 1, Equiv.refl ι, ?_⟩
      intro a
      simp only [Equiv.refl_apply, Units.val_one, one_smul]
      have hmv := symPowMatrix_mulVec_nrcVec r Ainv (pt' a).1 (pt' a).2
      have hpt_eq : (Ainv 0 0 * (pt' a).1 + Ainv 0 1 * (pt' a).2,
                     Ainv 1 0 * (pt' a).1 + Ainv 1 1 * (pt' a).2) = pt a := by
        ext <;> simp [Ainv, pt'] <;> ring
      rw [hpt_eq] at hmv
      exact hmv.symm

/-- Every `m`-point NRS over `F` maps over `RatFunc F` (an infinite field extension of `F`)
to an affine NRS. -/
lemma isNRS_map {K : Type*} [Field K] (φ : F →+* K) {ι : Type*} {r : ℕ}
    {G : ι → Fin (r + 1) → F} (hNRS : IsNRS r G) :
    IsNRS r (fun a i => φ (G a i)) := by
  rcases hNRS with ⟨pt, hdist, ⟨T, c, π, hEq⟩⟩
  refine ⟨fun a => (φ (pt a).1, φ (pt a).2), ?_, ?_⟩
  · intro a b hab
    have h := hdist a b hab
    have hmap : homogBracket (φ (pt a).1, φ (pt a).2) (φ (pt b).1, φ (pt b).2) =
        φ (homogBracket (pt a) (pt b)) := by
      simp [homogBracket, map_sub, map_mul]
    rw [hmap]
    exact (map_ne_zero φ).mpr h
  · let M := LinearMap.toMatrix' T.toLinearMap
    let Minv := LinearMap.toMatrix' T.symm.toLinearMap
    have hM1 : M.map φ * Minv.map φ = 1 := by
      rw [← Matrix.map_mul, ← LinearMap.toMatrix'_comp]
      simp [M, Minv, Matrix.map_one]
    have hM2 : Minv.map φ * M.map φ = 1 := by
      rw [← Matrix.map_mul, ← LinearMap.toMatrix'_comp]
      simp [M, Minv, Matrix.map_one]
    let TK : (Fin (r + 1) → K) ≃ₗ[K] (Fin (r + 1) → K) :=
      LinearEquiv.ofLinearMap (Matrix.mulVecLin (M.map φ)) (Matrix.mulVecLin (Minv.map φ))
        (LinearMap.ext fun v => by simp [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hM1])
        (LinearMap.ext fun v => by simp [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hM2])
    refine ⟨TK, fun a => Units.mk0 (φ (c a : F)) ((map_ne_zero φ).mpr (c a).ne_zero), π, ?_⟩
    intro a
    ext i
    have hEq_i := congr_fun (hEq a) i
    simp only [Pi.smul_apply, smul_eq_mul] at hEq_i
    have hT : T (nrcVec r (pt a)) i = ∑ j : Fin (r + 1), M i j * nrcVec r (pt a) j := by
      simpa [M, Matrix.mulVec, dotProduct] using
        (congr_fun (LinearMap.toMatrix'_mulVec T.toLinearMap (nrcVec r (pt a))) i).symm
    rw [hT] at hEq_i
    have hmap := congr_arg φ hEq_i
    simp only [map_mul, map_sum, TK, LinearEquiv.ofLinear_apply, Matrix.mulVecLin_apply,
      Matrix.mulVec, dotProduct, Matrix.map_apply, Units.val_mk0, Pi.smul_apply, smul_eq_mul] at hmap ⊢
    rw [hmap]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [nrcVec, map_mul, map_pow]

end Lemma2

section HomogVandermondeAndMatchingInvariance

variable {F : Type*} [Field F]

private lemma det_nrcVec_eq_prod_homogBracket_of_ne_zero {K : Type*} [Field K] {r : ℕ}
    (q : Fin (r + 1) → K × K) (hq : ∀ j, (q j).1 ≠ 0) :
    Matrix.det (Matrix.of fun i j : Fin (r + 1) => nrcVec r (q j) i) =
      ∏ i : Fin (r + 1), ∏ j ∈ Finset.Ioi i, homogBracket (q i) (q j) := by
  let y : Fin (r + 1) → K := fun j => (q j).2 / (q j).1
  have hmat : (Matrix.of fun i j : Fin (r + 1) => nrcVec r (q j) i) =
      (Matrix.vandermonde y).transpose * Matrix.diagonal (fun j => (q j).1 ^ r) := by
    ext i j
    simp only [Matrix.of_apply, nrcVec, Matrix.mul_diagonal, Matrix.transpose_apply,
      Matrix.vandermonde_apply, y]
    have hi : i.val ≤ r := Nat.le_of_lt_succ i.isLt
    have hpow : (q j).1 ^ r = (q j).1 ^ (r - i.val) * (q j).1 ^ i.val := by
      rw [← pow_add, Nat.sub_add_cancel hi]
    rw [div_pow, hpow]
    field_simp [hq j]
  rw [hmat, Matrix.det_mul, Matrix.det_transpose, Matrix.det_vandermonde, Matrix.det_diagonal]
  have hpow_prod : (∏ j : Fin (r + 1), (q j).1 ^ r) =
      ∏ i : Fin (r + 1), ∏ j ∈ Finset.Ioi i, ((q i).1 * (q j).1) := by
    have hsplit : ∀ k : Fin (r + 1),
        (∏ i : Fin (r + 1), ∏ j ∈ Finset.Ioi i, (if i = k then (q k).1 else 1) *
          (if j = k then (q k).1 else 1)) = (q k).1 ^ r := by
      intro k
      simp_rw [Finset.prod_mul_distrib]
      have h1 : (∏ i : Fin (r + 1), ∏ _j ∈ Finset.Ioi i, if i = k then (q k).1 else 1) =
          (q k).1 ^ (Finset.Ioi k).card := by
        rw [Finset.prod_eq_single k]
        · simp
        · intro i _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ k) h
      have h2 : (∏ i : Fin (r + 1), ∏ j ∈ Finset.Ioi i, if j = k then (q k).1 else 1) =
          (q k).1 ^ (Finset.Iio k).card := by
        have hinner : ∀ i : Fin (r + 1),
            (∏ j ∈ Finset.Ioi i, if j = k then (q k).1 else 1) =
              if i < k then (q k).1 else 1 := by
          intro i
          by_cases hik : i < k
          · rw [if_pos hik, Finset.prod_eq_single k]
            · simp
            · intro j _ hne; simp [hne]
            · intro hnot; exact absurd (Finset.mem_Ioi.mpr hik) hnot
          · rw [if_neg hik]
            refine Finset.prod_eq_one fun j hj => ?_
            have hne : j ≠ k := by
              intro hEq; subst hEq; exact hik (Finset.mem_Ioi.mp hj)
            simp [hne]
        simp_rw [hinner]
        rw [← Finset.prod_filter]
        have hfilt : Finset.univ.filter (fun i : Fin (r + 1) => i < k) = Finset.Iio k := by
          ext i; simp
        rw [hfilt, Finset.prod_const]
      rw [h1, h2, ← pow_add]
      congr 1
      have hcard1 : (Finset.Ioi k).card = r - k.val := by
        have := Fin.card_Ioi k; omega
      have hcard2 : (Finset.Iio k).card = k.val := Fin.card_Iio k
      have hk : k.val ≤ r := Nat.le_of_lt_succ k.isLt
      omega
    calc
      (∏ k : Fin (r + 1), (q k).1 ^ r)
          = ∏ k : Fin (r + 1), ∏ i : Fin (r + 1), ∏ j ∈ Finset.Ioi i,
              ((if i = k then (q k).1 else 1) * (if j = k then (q k).1 else 1)) := by
            refine Finset.prod_congr rfl fun k _ => (hsplit k).symm
      _ = ∏ i : Fin (r + 1), ∏ j ∈ Finset.Ioi i, ∏ k : Fin (r + 1),
            ((if i = k then (q k).1 else 1) * (if j = k then (q k).1 else 1)) := by
            rw [Finset.prod_comm]
            refine Finset.prod_congr rfl fun i _ => Finset.prod_comm
      _ = ∏ i : Fin (r + 1), ∏ j ∈ Finset.Ioi i, ((q i).1 * (q j).1) := by
            refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
            rw [Finset.prod_mul_distrib]
            simp [Finset.prod_ite_eq]
  rw [hpow_prod, mul_comm, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [y, homogBracket]
  field_simp [hq i, hq j]

/-- Homogeneous Vandermonde determinant identity (also used in Appendix A):
`det (s_j^{r-i} t_j^i) = ∏_{i < j} (s_i t_j - t_i s_j)` for all `(s_j, t_j) ∈ F × F`. -/
lemma det_nrcVec_eq_prod_homogBracket {r : ℕ} (p : Fin (r + 1) → F × F) :
    Matrix.det (Matrix.of fun i j : Fin (r + 1) => nrcVec r (p j) i) =
      ∏ i : Fin (r + 1), ∏ j ∈ Finset.Ioi i, homogBracket (p i) (p j) := by
  let pPoly : Fin (r + 1) → Polynomial F × Polynomial F :=
    fun j => (Polynomial.C (p j).1 + Polynomial.X, Polynomial.C (p j).2)
  let φ : Polynomial F →+* RatFunc F := algebraMap (Polynomial F) (RatFunc F)
  have hq_ne : ∀ j : Fin (r + 1), φ (pPoly j).1 ≠ 0 := by
    intro j h0
    have hinj : (pPoly j).1 = 0 := IsFractionRing.injective (Polynomial F) (RatFunc F) (by simpa [φ] using h0)
    have hcoeff1 := congr_arg (fun f : Polynomial F => f.coeff 1) hinj
    simp [pPoly] at hcoeff1
  have hrat := det_nrcVec_eq_prod_homogBracket_of_ne_zero (K := RatFunc F)
    (fun j => (φ (pPoly j).1, φ (pPoly j).2)) hq_ne
  have hpoly : Matrix.det (Matrix.of fun i j : Fin (r + 1) => nrcVec r (pPoly j) i) =
      ∏ i : Fin (r + 1), ∏ j ∈ Finset.Ioi i, homogBracket (pPoly i) (pPoly j) := by
    apply IsFractionRing.injective (Polynomial F) (RatFunc F)
    change φ _ = φ _
    rw [RingHom.map_det, map_prod]
    simp_rw [map_prod]
    convert hrat using 1
    · congr 1; ext i j; simp [nrcVec, map_mul, map_pow]
    · refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
      simp [homogBracket, map_sub, map_mul]
  have hev := congr_arg (Polynomial.evalRingHom (0 : F)) hpoly
  rw [RingHom.map_det, map_prod] at hev
  simp_rw [map_prod] at hev
  convert hev using 1
  · congr 1; ext i j; simp [nrcVec, pPoly]
  · refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    simp [homogBracket, pPoly]

/-- Every normal rational subarc is an arc. -/
lemma isArc_of_isNRS {ι : Type*} {r : ℕ} {G : ι → Fin (r + 1) → F} (hNRS : IsNRS r G) :
    IsArc G := by
  rcases hNRS with ⟨pt, hdist, ⟨T, c, π, hEq⟩⟩
  intro f
  let f' : Fin (r + 1) ↪ ι := f.trans π.symm.toEmbedding
  have hdet_nrc : Matrix.det (Matrix.of fun i j : Fin (r + 1) => nrcVec r (pt (f' j)) i) ≠ 0 := by
    rw [det_nrcVec_eq_prod_homogBracket]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    exact hdist _ _ (fun h => ne_of_lt (Finset.mem_Ioi.mp hj) (f'.injective h))
  have hlin_nrc : LinearIndependent F (fun j : Fin (r + 1) => nrcVec r (pt (f' j))) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have hmv : (Matrix.of fun i j' : Fin (r + 1) => nrcVec r (pt (f' j')) i).mulVec g = 0 := by
      ext i
      have hi := congr_fun hg i
      simpa [Matrix.mulVec, dotProduct, mul_comm] using hi
    have h0 := Matrix.eq_zero_of_mulVec_eq_zero hdet_nrc hmv
    exact congr_fun h0 j
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have hg' : ∑ k : Fin (r + 1), (g k * (c (f' k) : F)) • nrcVec r (pt (f' k)) = 0 := by
    apply T.injective
    rw [map_zero, map_sum]
    have hEq' : ∀ k : Fin (r + 1), G (f k) = (c (f' k) : F) • T (nrcVec r (pt (f' k))) := by
      intro k
      have := hEq (f' k)
      simpa [f'] using this
    simpa [hEq', map_smul, smul_smul] using hg
  have hmul0 := Fintype.linearIndependent_iff.mp hlin_nrc (fun k => g k * (c (f' k) : F)) hg' j
  exact (mul_eq_zero.mp hmul0).resolve_right (c (f' j)).ne_zero

/-- Any two nonzero linear functionals vanishing on the same `a`-element subset of an `(a+1)`-dim
arc of size `≥ a + 1` are nonzero scalar multiples of each other. -/
lemma annihilator_proportional_of_isArc {ι : Type*} [Fintype ι] [DecidableEq ι] {a : ℕ}
    (hN : a + 1 ≤ Fintype.card ι) {H : ι → Fin (a + 1) → F} (hArc : IsArc H)
    (α₁ α₂ : AnnihilatingFunctionals H) (C : RowIdx ι a) :
    ∃ s : Fˣ, α₂.α C = (s : F) • α₁.α C := by
  have hlt : C.1.card < Fintype.card ι := by rw [C.2]; omega
  rcases Finset.exists_mem_notMem_of_card_lt_card (by simpa using hlt : C.1.card < (Finset.univ : Finset ι).card) with
    ⟨u, _, huC⟩
  let eC : Fin a ≃ C.1 := (C.1.equivFinOfCardEq C.2).symm
  let f : Fin (a + 1) ↪ ι :=
    ⟨Fin.cases u (fun j => (eC j).1), by
      intro i₁ i₂
      refine Fin.cases ?_ ?_ i₁ <;> refine Fin.cases ?_ ?_ i₂
      · intro _; rfl
      · intro j₂ h; simp only [Fin.cases_zero, Fin.cases_succ] at h
        exact absurd (by rw [h]; exact (eC j₂).2) huC
      · intro j₁ h; simp only [Fin.cases_zero, Fin.cases_succ] at h
        exact absurd (by rw [← h]; exact (eC j₁).2) huC
      · intro j₁ j₂ h; simp only [Fin.cases_succ] at h
        exact congr_arg Fin.succ (eC.injective (Subtype.ext h))⟩
  have hlin : LinearIndependent F (fun j : Fin (a + 1) => H (f j)) := hArc f
  let hbasis : Module.Basis (Fin (a + 1)) F (Fin (a + 1) → F) :=
    basisOfLinearIndependentOfCardEqFinrank hlin (by simp)
  have hbasis_apply : ∀ j : Fin (a + 1), hbasis j = H (f j) := fun j =>
    congr_fun (coe_basisOfLinearIndependentOfCardEqFinrank hlin (by simp)) j
  have hf0 : f 0 = u := rfl
  have hfs : ∀ j' : Fin a, f j'.succ = (eC j').1 := fun _ => rfl
  have hα₁u : α₁.α C (H u) ≠ 0 := by
    intro h0
    apply α₁.nonzero C
    apply hbasis.ext
    intro j
    rw [hbasis_apply j, LinearMap.zero_apply]
    refine Fin.cases ?_ ?_ j
    · rw [hf0]; exact h0
    · intro j'; rw [hfs j']; exact α₁.vanishes C (eC j').1 (eC j').2
  have hα₂u : α₂.α C (H u) ≠ 0 := by
    intro h0
    apply α₂.nonzero C
    apply hbasis.ext
    intro j
    rw [hbasis_apply j, LinearMap.zero_apply]
    refine Fin.cases ?_ ?_ j
    · rw [hf0]; exact h0
    · intro j'; rw [hfs j']; exact α₂.vanishes C (eC j').1 (eC j').2
  let s : Fˣ := Units.mk0 (α₂.α C (H u) / α₁.α C (H u)) (div_ne_zero hα₂u hα₁u)
  refine ⟨s, ?_⟩
  apply hbasis.ext
  intro j
  rw [hbasis_apply j, LinearMap.smul_apply, smul_eq_mul]
  simp only [s, Units.val_mk0]
  refine Fin.cases ?_ ?_ j
  · rw [hf0, div_mul_cancel₀ _ hα₁u]
  · intro j'
    rw [hfs j', α₁.vanishes C (eC j').1 (eC j').2, α₂.vanishes C (eC j').1 (eC j').2, mul_zero]

/-- Replacing `AnnihilatingFunctionals H` on an arc of size `≥ a + 1` gives an isomorphic
matching kernel preserving full support. -/
noncomputable def matchingKernelEquivOfAnnihilators {ι : Type*} [Fintype ι] [DecidableEq ι] {a e : ℕ}
    (hN : a + 1 ≤ Fintype.card ι) {H : ι → Fin (a + 1) → F} (hArc : IsArc H)
    (α₁ α₂ : AnnihilatingFunctionals H) :
    matchingKernel H α₁ e ≃ₗ[F] matchingKernel H α₂ e := by
  let s : RowIdx ι a → Fˣ := fun C => (annihilator_proportional_of_isArc hN hArc α₁ α₂ C).choose
  have hs : ∀ C : RowIdx ι a, α₂.α C = (s C : F) • α₁.α C :=
    fun C => (annihilator_proportional_of_isArc hN hArc α₁ α₂ C).choose_spec
  have hscale : ∀ (C : RowIdx ι a) (U : Finset ι) (hU : U.card = e),
      (∏ u ∈ U, α₂.α C (H u)) = (s C : F) ^ e * ∏ u ∈ U, α₁.α C (H u) := by
    intro C U hU
    simp_rw [hs C, LinearMap.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, hU]
  have hfwd : ∀ x : matchingKernel H α₁ e,
      (fun C : RowIdx ι a => ((s C : F) ^ e)⁻¹ * x.1 C) ∈ matchingKernel H α₂ e := by
    intro x M U hU hdisj
    have hx := x.2 M U hU hdisj
    convert hx using 2 with σ
    rw [hscale ⟨M.transversal σ, M.transversal_card σ⟩ U hU]
    have hne : (s ⟨M.transversal σ, M.transversal_card σ⟩ : F) ^ e ≠ 0 :=
      pow_ne_zero e (s _).ne_zero
    field_simp [hne]
  have hbwd : ∀ y : matchingKernel H α₂ e,
      (fun C : RowIdx ι a => (s C : F) ^ e * y.1 C) ∈ matchingKernel H α₁ e := by
    intro y M U hU hdisj
    have hy := y.2 M U hU hdisj
    convert hy using 2 with σ
    rw [hscale ⟨M.transversal σ, M.transversal_card σ⟩ U hU]
    ring
  exact
    { toFun := fun x => ⟨fun C => ((s C : F) ^ e)⁻¹ * x.1 C, hfwd x⟩
      invFun := fun y => ⟨fun C => (s C : F) ^ e * y.1 C, hbwd y⟩
      map_add' := fun x₁ x₂ => by ext C; simp [mul_add]
      map_smul' := fun r x => by ext C; simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
      left_inv := fun x => by ext C; simp [mul_inv_cancel_left₀ (pow_ne_zero e (s C).ne_zero)]
      right_inv := fun y => by ext C; simp [inv_mul_cancel_left₀ (pow_ne_zero e (s C).ne_zero)] }

/-- Linear equivalence `IsLinearEquiv H H'` preserves `dim_F ker D_a^{(e)}(H)`. -/
lemma matchingKernel_finrank_eq_of_linearEquiv {ι ι' : Type*} [Fintype ι] [Fintype ι']
    [DecidableEq ι] [DecidableEq ι'] {a e : ℕ}
    (hN : a + 1 ≤ Fintype.card ι) {H : ι → Fin (a + 1) → F} {H' : ι' → Fin (a + 1) → F}
    (hArc : IsArc H) (hEq : IsLinearEquiv H H')
    (α : AnnihilatingFunctionals H) (α' : AnnihilatingFunctionals H') :
    Module.finrank F (matchingKernel H α e) = Module.finrank F (matchingKernel H' α' e) := by
  rcases hEq with ⟨T, c, π, hH'⟩
  have hN' : a + 1 ≤ Fintype.card ι' := by rwa [← Fintype.card_congr π]
  have hArc' : IsArc H' := by
    intro f
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    let f' : Fin (a + 1) ↪ ι := f.trans π.symm.toEmbedding
    have hg' : ∑ k : Fin (a + 1), (g k * (c (f' k) : F)) • H (f' k) = 0 := by
      apply T.injective
      rw [map_zero, map_sum]
      have hH'' : ∀ k, H' (f k) = (c (f' k) : F) • T (H (f' k)) := fun k => by
        have := hH' (f' k); simpa [f'] using this
      simpa [hH'', map_smul, smul_smul] using hg
    exact (mul_eq_zero.mp (Fintype.linearIndependent_iff.mp (hArc f') _ hg' j)).resolve_right (c (f' j)).ne_zero
  -- Construct transported annihilators `αT` on `H'` via `α_C ∘ T⁻¹`
  let rowEquiv : RowIdx ι a ≃ RowIdx ι' a :=
    { toFun := fun C => ⟨C.1.map π.toEmbedding, by rw [Finset.card_map, C.2]⟩
      invFun := fun C' => ⟨C'.1.map π.symm.toEmbedding, by rw [Finset.card_map, C'.2]⟩
      left_inv := fun C => by ext x; simp
      right_inv := fun C' => by ext y; simp }
  let αT : AnnihilatingFunctionals H' :=
    { α := fun C' => (α.α (rowEquiv.symm C')).comp T.symm.toLinearMap
      nonzero := fun C' h0 => by
        apply α.nonzero (rowEquiv.symm C')
        apply LinearMap.ext
        intro v
        have hv := LinearMap.congr_fun h0 (T v)
        simpa using hv
      vanishes := fun C' c' hc' => by
        have hmem : π.symm c' ∈ (rowEquiv.symm C').1 :=
          Finset.mem_map.mpr ⟨c', hc', rfl⟩
        have hHc' : H' c' = (c (π.symm c') : F) • T (H (π.symm c')) := by
          simpa using hH' (π.symm c')
        simp [hHc', α.vanishes _ _ hmem] }
  rw [← (matchingKernelEquivOfAnnihilators hN' hArc' αT α').finrank_eq]
  -- Now `x ↦ x ∘ rowEquiv.symm` is a linear equiv `matchingKernel H α e ≃ₗ[F] matchingKernel H' αT e`
  have hmatch_map : ∀ (M' : Matching ι' a),
      ∃ M : Matching ι a, (∀ i, M'.u i = π (M.u i)) ∧ (∀ i, M'.w i = π (M.w i)) := by
    intro M'
    refine ⟨⟨fun i => π.symm (M'.u i), fun i => π.symm (M'.w i), ?_⟩,
      fun i => by simp, fun i => by simp⟩
    intro x y h
    apply M'.disj
    cases x <;> cases y <;> simp only [Sum.elim_inl, Sum.elim_inr] at h ⊢ <;> exact π.symm.injective h
  let eKer : matchingKernel H α e ≃ₗ[F] matchingKernel H' αT e :=
    { toFun := fun x => ⟨fun C' => x.1 (rowEquiv.symm C'), by
        intro M' U' hU' hdisj'
        rcases hmatch_map M' with ⟨M, hu, hw⟩
        let U : Finset ι := U'.map π.symm.toEmbedding
        have hU : U.card = e := by rw [Finset.card_map, hU']
        have hdisj : Disjoint U M.supp := by
          rw [Finset.disjoint_left]
          intro a ha hM
          rcases Finset.mem_map.mp ha with ⟨a', ha', rfl⟩
          apply Finset.disjoint_left.mp hdisj' ha'
          simp only [Matching.supp, Finset.mem_union, Finset.mem_image, Equiv.coe_toEmbedding] at hM ⊢
          rcases hM with ⟨i, _, hi⟩ | ⟨i, _, hi⟩
          · left; exact ⟨i, Finset.mem_univ _, by rw [hu i, hi, Equiv.apply_symm_apply]⟩
          · right; exact ⟨i, Finset.mem_univ _, by rw [hw i, hi, Equiv.apply_symm_apply]⟩
        have hsum : (∑ σ : Fin a → Bool, Matching.sign F σ *
            x.1 (rowEquiv.symm ⟨M'.transversal σ, M'.transversal_card σ⟩) *
              ∏ u' ∈ U', αT.α ⟨M'.transversal σ, M'.transversal_card σ⟩ (H' u')) =
            (∏ u ∈ U, (c u : F)) * ∑ σ : Fin a → Bool, Matching.sign F σ *
              x.1 ⟨M.transversal σ, M.transversal_card σ⟩ *
                ∏ u ∈ U, α.α ⟨M.transversal σ, M.transversal_card σ⟩ (H u) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun σ _ => ?_
          have htr : rowEquiv.symm ⟨M'.transversal σ, M'.transversal_card σ⟩ =
              ⟨M.transversal σ, M.transversal_card σ⟩ := by
            ext z
            simp only [rowEquiv, Equiv.coe_fn_symm_mk, Finset.mem_map, Matching.transversal,
              Finset.mem_image, Finset.mem_univ, true_and, Equiv.coe_toEmbedding]
            constructor
            · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
              exact ⟨i, by cases σ i <;> simp [hu i, hw i]⟩
            · rintro ⟨i, rfl⟩
              exact ⟨if σ i then M'.w i else M'.u i, ⟨i, rfl⟩, by cases σ i <;> simp [hu i, hw i]⟩
          rw [htr]
          have hU'_eq : U' = U.map π.toEmbedding := by ext y; simp [U]
          rw [hU'_eq, Finset.prod_map]
          simp only [Equiv.coe_toEmbedding]
          have hprod : (∏ u ∈ U, αT.α ⟨M'.transversal σ, M'.transversal_card σ⟩ (H' (π u))) =
              (∏ u ∈ U, (c u : F)) * ∏ u ∈ U, α.α ⟨M.transversal σ, M.transversal_card σ⟩ (H u) := by
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun u _ => ?_
            simp only [αT, LinearMap.comp_apply, htr, hH' u, map_smul, LinearEquiv.symm_apply_apply,
              smul_eq_mul, LinearEquiv.coe_coe]
          rw [hprod]
          ring
        rw [hsum, x.2 M U hU hdisj, mul_zero]⟩
      invFun := fun y => ⟨fun C => y.1 (rowEquiv C), by
        intro M U hU hdisj
        let M' : Matching ι' a := ⟨fun i => π (M.u i), fun i => π (M.w i), by
          intro x y h
          apply M.disj
          cases x <;> cases y <;> simp only [Sum.elim_inl, Sum.elim_inr] at h ⊢ <;> exact π.injective h⟩
        let U' : Finset ι' := U.map π.toEmbedding
        have hU' : U'.card = e := by rw [Finset.card_map, hU]
        have hdisj' : Disjoint U' M'.supp := by
          rw [Finset.disjoint_left]
          intro a' ha' hM'
          rcases Finset.mem_map.mp ha' with ⟨a, ha, rfl⟩
          apply Finset.disjoint_left.mp hdisj ha
          simp only [Matching.supp, M', Finset.mem_union, Finset.mem_image, Equiv.coe_toEmbedding] at hM' ⊢
          rcases hM' with ⟨i, _, hi⟩ | ⟨i, _, hi⟩
          · left; exact ⟨i, Finset.mem_univ _, π.injective hi⟩
          · right; exact ⟨i, Finset.mem_univ _, π.injective hi⟩
        have hy := y.2 M' U' hU' hdisj'
        have hcfac : (∏ u ∈ U, (c u : F)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun u _ => (c u).ne_zero
        have hsum : (∑ σ : Fin a → Bool, Matching.sign F σ *
            y.1 ⟨M'.transversal σ, M'.transversal_card σ⟩ *
              ∏ u' ∈ U', αT.α ⟨M'.transversal σ, M'.transversal_card σ⟩ (H' u')) =
            (∏ u ∈ U, (c u : F)) * ∑ σ : Fin a → Bool, Matching.sign F σ *
              y.1 (rowEquiv ⟨M.transversal σ, M.transversal_card σ⟩) *
                ∏ u ∈ U, α.α ⟨M.transversal σ, M.transversal_card σ⟩ (H u) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun σ _ => ?_
          have htr : ⟨M'.transversal σ, M'.transversal_card σ⟩ =
              rowEquiv ⟨M.transversal σ, M.transversal_card σ⟩ := by
            ext z
            simp only [rowEquiv, Equiv.coe_fn_mk, Finset.mem_map, Matching.transversal, M',
              Finset.mem_image, Finset.mem_univ, true_and, Equiv.coe_toEmbedding]
            constructor
            · rintro ⟨i, rfl⟩
              exact ⟨if σ i then M.w i else M.u i, ⟨i, rfl⟩, by cases σ i <;> rfl⟩
            · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
              exact ⟨i, by cases σ i <;> rfl⟩
          rw [htr]
          simp only [U', Finset.prod_map, Equiv.coe_toEmbedding]
          have hprod : (∏ u ∈ U, αT.α (rowEquiv ⟨M.transversal σ, M.transversal_card σ⟩) (H' (π u))) =
              (∏ u ∈ U, (c u : F)) * ∏ u ∈ U, α.α ⟨M.transversal σ, M.transversal_card σ⟩ (H u) := by
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun u _ => ?_
            simp only [αT, LinearMap.comp_apply, Equiv.symm_apply_apply, hH' u, map_smul,
              LinearEquiv.symm_apply_apply, smul_eq_mul, LinearEquiv.coe_coe]
          rw [hprod]
          ring
        rw [hsum, mul_eq_zero, or_iff_right hcfac] at hy
        exact hy⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun x => by ext C; simp
      right_inv := fun y => by ext C'; simp }
  exact eKer.finrank_eq

/-- Base-changed annihilating functionals over a field extension `φ : F →+* K`. -/
noncomputable def AnnihilatingFunctionals.map {K : Type*} [Field K] (φ : F →+* K)
    {ι : Type*} {a : ℕ} {H : ι → Fin (a + 1) → F} (α : AnnihilatingFunctionals H) :
    AnnihilatingFunctionals (fun i j => φ (H i j)) where
  α C :=
    { toFun := fun v => ∑ j : Fin (a + 1), φ (α.α C (Pi.single j 1)) * v j
      map_add' := fun v w => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r v => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring }
  nonzero C := by
    intro h0
    apply α.nonzero C
    apply LinearMap.ext
    intro v
    have hbasis_eq : v = ∑ j : Fin (a + 1), v j • Pi.single j (1 : F) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    rw [hbasis_eq, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj := LinearMap.congr_fun h0 (Pi.single (M := fun _ => K) j (1 : K))
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply] at hj
    have hsum : (∑ k : Fin (a + 1), φ (α.α C (Pi.single k 1)) * Pi.single (M := fun _ => K) j (1 : K) k) =
        φ (α.α C (Pi.single j 1)) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hne; simp [Pi.single_eq_of_ne hne]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hsum] at hj
    have hzero : α.α C (Pi.single j 1) = 0 := (map_eq_zero_iff φ φ.injective).mp hj
    simp [map_smul, hzero]
  vanishes C c hc := by
    have hbasis_eq : H c = ∑ j : Fin (a + 1), H c j • Pi.single j (1 : F) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    have hvan := α.vanishes C c hc
    rw [hbasis_eq, map_sum] at hvan
    simp only [map_smul, smul_eq_mul] at hvan
    have hmap := congr_arg φ hvan
    simpa [map_sum, map_mul, mul_comm] using hmap

/-- Field extension invariance of `dim_F ker D_a^{(e)}(H)`. -/
theorem matchingKernel_finrank_fieldExtension {K : Type*} [Field K] (φ : F →+* K)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {a e : ℕ}
    (H : ι → Fin (a + 1) → F) (α : AnnihilatingFunctionals H) :
    Module.finrank K (matchingKernel (fun i j => φ (H i j)) (α.map φ) e) =
      Module.finrank F (matchingKernel H α e) := by
  classical
  let Col := {p : Matching ι a × Finset ι // p.2.card = e ∧ Disjoint p.2 p.1.supp}
  letI : Fintype (Matching ι a) := Fintype.ofEquiv
    {p : (Fin a → ι) × (Fin a → ι) // Function.Injective (Sum.elim p.1 p.2)}
    { toFun := fun p => ⟨p.1.1, p.1.2, p.2⟩
      invFun := fun M => ⟨(M.u, M.w), M.disj⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let Mmat : Matrix (RowIdx ι a) Col F := Matrix.of fun C col =>
    ∑ σ : Fin a → Bool,
      if ⟨col.1.1.transversal σ, col.1.1.transversal_card σ⟩ = C then
        Matching.sign F σ * ∏ u ∈ col.1.2, α.α C (H u)
      else 0
  have hkerF : matchingKernel H α e = leftKernel Mmat := by
    ext x
    rw [mem_leftKernel_iff]
    constructor
    · intro hx col
      have h1 : (∑ C : RowIdx ι a, x C * Mmat C col) =
          ∑ σ : Fin a → Bool, Matching.sign F σ *
            x ⟨col.1.1.transversal σ, col.1.1.transversal_card σ⟩ *
              ∏ u ∈ col.1.2, α.α ⟨col.1.1.transversal σ, col.1.1.transversal_card σ⟩ (H u) := by
        simp only [Mmat, Matrix.of_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.sum_eq_single ⟨col.1.1.transversal σ, col.1.1.transversal_card σ⟩]
        · simp; ring
        · intro C _ hne; simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h1]
      exact hx col.1.1 col.1.2 col.2.1 col.2.2
    · intro hx M U hU hdisj
      have hcol := hx ⟨(M, U), ⟨hU, hdisj⟩⟩
      have h1 : (∑ C : RowIdx ι a, x C * Mmat C ⟨(M, U), ⟨hU, hdisj⟩⟩) =
          ∑ σ : Fin a → Bool, Matching.sign F σ *
            x ⟨M.transversal σ, M.transversal_card σ⟩ *
              ∏ u ∈ U, α.α ⟨M.transversal σ, M.transversal_card σ⟩ (H u) := by
        simp only [Mmat, Matrix.of_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.sum_eq_single ⟨M.transversal σ, M.transversal_card σ⟩]
        · simp; ring
        · intro C _ hne; simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      rwa [← h1]
  have hkerK : matchingKernel (fun i j => φ (H i j)) (α.map φ) e = leftKernel (Mmat.map φ) := by
    have hα_eval : ∀ (C : RowIdx ι a) (u : ι),
        (α.map φ).α C (fun j => φ (H u j)) = φ (α.α C (H u)) := by
      intro C u
      have hbasis_eq : H u = ∑ j : Fin (a + 1), H u j • Pi.single j (1 : F) := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hbasis_eq, map_sum]
      simp [AnnihilatingFunctionals.map, map_sum, map_mul, mul_comm]
    ext x
    rw [mem_leftKernel_iff]
    constructor
    · intro hx col
      have h1 : (∑ C : RowIdx ι a, x C * (Mmat.map φ) C col) =
          ∑ σ : Fin a → Bool, Matching.sign K σ *
            x ⟨col.1.1.transversal σ, col.1.1.transversal_card σ⟩ *
              ∏ u ∈ col.1.2, (α.map φ).α ⟨col.1.1.transversal σ, col.1.1.transversal_card σ⟩
                (fun j => φ (H u j)) := by
        have hstep : ∀ C : RowIdx ι a, x C * (Mmat.map φ) C col =
            ∑ σ : Fin a → Bool, x C * φ (if ⟨col.1.1.transversal σ, col.1.1.transversal_card σ⟩ = C then
              Matching.sign F σ * ∏ u ∈ col.1.2, α.α C (H u) else 0) := by
          intro C; simp [Mmat, map_sum, Finset.mul_sum]
        simp_rw [hstep]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.sum_eq_single ⟨col.1.1.transversal σ, col.1.1.transversal_card σ⟩]
        · simp [Matching.sign, map_mul, map_pow, map_prod, hα_eval]; ring
        · intro C _ hne; simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h1]
      exact hx col.1.1 col.1.2 col.2.1 col.2.2
    · intro hx M U hU hdisj
      have hcol := hx ⟨(M, U), ⟨hU, hdisj⟩⟩
      have h1 : (∑ C : RowIdx ι a, x C * (Mmat.map φ) C ⟨(M, U), ⟨hU, hdisj⟩⟩) =
          ∑ σ : Fin a → Bool, Matching.sign K σ *
            x ⟨M.transversal σ, M.transversal_card σ⟩ *
              ∏ u ∈ U, (α.map φ).α ⟨M.transversal σ, M.transversal_card σ⟩ (fun j => φ (H u j)) := by
        have hstep : ∀ C : RowIdx ι a, x C * (Mmat.map φ) C ⟨(M, U), ⟨hU, hdisj⟩⟩ =
            ∑ σ : Fin a → Bool, x C * φ (if ⟨M.transversal σ, M.transversal_card σ⟩ = C then
              Matching.sign F σ * ∏ u ∈ U, α.α C (H u) else 0) := by
          intro C; simp [Mmat, map_sum, Finset.mul_sum]
        simp_rw [hstep]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.sum_eq_single ⟨M.transversal σ, M.transversal_card σ⟩]
        · simp [Matching.sign, map_mul, map_pow, map_prod, hα_eval]; ring
        · intro C _ hne; simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      rwa [← h1]
  rw [hkerF, hkerK]
  exact fieldExtension_preserves_leftNullity φ Mmat

end HomogVandermondeAndMatchingInvariance

end InfoTheory.PaperProofs.MdsConjectureDerivativeMinors
