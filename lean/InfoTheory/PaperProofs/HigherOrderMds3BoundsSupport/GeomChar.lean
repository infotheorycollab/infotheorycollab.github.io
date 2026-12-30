import InfoTheory.PaperProofs.HigherOrderMds3BoundsSupport.Defs
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-!
# Lemma 1: Generic Triple Intersections and `k = 3` Equivalence

Formalizes Lemma 1 of the manuscript:
1. `mds3_implies_mds`: `IsMds3 g → IsMds g`.
2. `generic_triple_inter_zero`: `dim(W_{A,B} ∩ W_{S₁} ∩ W_{S₂}) = 0` for `k ≥ 3`, `n ≥ k + 2`.
3. `mds3_ratios_ne_zero`, `mds3_ratios_injective`, `mds3_field_size_ge_binom_add_one`.
4. `mds3_k3_iff_arc_no_concurrent_secants`: exact equivalence for `k = 3`, `n ≥ 3`.
-/

open scoped BigOperators Matrix

namespace InfoTheory.PaperProofs.HigherOrderMds3Bounds

section Lemma1

universe u

variable {F : Type u} [Field F] {k n : ℕ}

/-- Lemma 1(1): Every `[n, k]_q` `MDS(3)` code is MDS (every `k` columns are linearly independent). -/
theorem mds3_implies_mds (g : Fin n → Fin k → F) (hmds3 : IsMds3 g) : IsMds g := by
  intro S hS
  have hdim := hmds3 (fun _ => S) (fun _ => hS.le)
  have hiInf_g : (⨅ _ : Fin 3, colSpan g S) = colSpan g S := by simp
  have hiInf_gen : (⨅ _ : Fin 3, colSpan (genericCol F k n) S) =
      colSpan (genericCol F k n) S := by simp
  rw [hiInf_g, hiInf_gen] at hdim
  have hgen_dim : Module.finrank (GenericField F k n) (colSpan (genericCol F k n) S) = k := by
    rw [finrank_colSpan_eq_card_of_linearIndependent _
      (genericCol_linearIndependent_of_le F hS.le), hS]
  rw [hgen_dim] at hdim
  have hcard : Module.finrank F (Submodule.span F (Set.range (fun s : S => g s.1))) =
      Fintype.card S := by
    have heq : Set.range (fun s : S => g s.1) = g '' (S : Set (Fin n)) := by ext x; simp
    rw [heq, ← colSpan, hdim, Fintype.card_coe, hS]
  exact linearIndependent_iff_card_eq_finrank_span.mpr hcard.symm

/-- Helper: if a `k × n` specialization `g_spec` over `F` satisfies `g_spec|_{A i}` linearly
independent and `⨅ i, colSpan g_spec (A i) = ⊥`, then the generic matrix also satisfies
`⨅ i, colSpan (genericCol F k n) (A i) = ⊥` (provided `generalBlockMatrix` is square or full
column rank). -/
theorem finrank_generic_iInf_eq_zero_of_spec {ℓ : ℕ} (A : Fin ℓ → Finset (Fin n))
    (hA : ∀ i, (A i).card ≤ k)
    (g_spec : Fin n → Fin k → F)
    (hli_spec : ∀ i, LinearIndependent F (fun s : A i => g_spec s.1))
    (hinter_spec : (⨅ i, colSpan g_spec (A i)) = ⊥) :
    Module.finrank (GenericField F k n)
      (⨅ i, colSpan (genericCol F k n) (A i) :
        Submodule (GenericField F k n) (Fin k → GenericField F k n)) = 0 := by
  classical
  -- Construct `spec : MvPolynomial (Fin k × Fin n) F →+* F` sending `X (r, j) ↦ g_spec j r`.
  let spec : MvPolynomial (Fin k × Fin n) F →+* F :=
    MvPolynomial.eval (fun p => g_spec p.2 p.1)
  let M_poly : Matrix (Fin ℓ × Fin k) (Fin k ⊕ Σ i : Fin ℓ, A i)
      (MvPolynomial (Fin k × Fin n) F) :=
    fun ⟨i, r⟩ c =>
      match c with
      | Sum.inl r' => if r' = r then 1 else 0
      | Sum.inr ⟨i', j⟩ => if i' = i then -(MvPolynomial.X (r, j.1)) else 0
  have hM_spec : M_poly.map spec = generalBlockMatrix g_spec A := by
    ext ⟨i, r⟩ c
    rw [Matrix.map_apply]
    rcases c with r' | ⟨i', j⟩
    · dsimp only [M_poly, generalBlockMatrix]
      split_ifs <;> simp
    · dsimp only [M_poly, generalBlockMatrix]
      split_ifs <;> simp [spec]
  have hM_gen : M_poly.map (algebraMap (MvPolynomial (Fin k × Fin n) F) (GenericField F k n)) =
      generalBlockMatrix (genericCol F k n) A := by
    ext ⟨i, r⟩ c
    rw [Matrix.map_apply]
    rcases c with r' | ⟨i', j⟩
    · dsimp only [M_poly, generalBlockMatrix]
      split_ifs <;> simp
    · dsimp only [M_poly, generalBlockMatrix]
      split_ifs <;> simp [genericCol]
  -- At `spec`, the kernel of `generalBlockMatrix g_spec A` is trivial, so its rank = #cols!
  have hker_spec : Module.finrank F (LinearMap.ker (generalBlockMatrix g_spec A).mulVecLin) = 0 := by
    rw [(generalBlockKerEquiv g_spec A hli_spec).finrank_eq, hinter_spec, finrank_bot]
  have hrank_spec : (generalBlockMatrix g_spec A).rank =
      Fintype.card (Fin k ⊕ Σ i : Fin ℓ, A i) := by
    have h := LinearMap.finrank_range_add_finrank_ker (generalBlockMatrix g_spec A).mulVecLin
    rw [hker_spec, add_zero, Module.finrank_pi_fintype] at h
    simpa [Matrix.rank] using h
  -- Extract a square nonsingular submatrix of `spec.mapMatrix M_poly` of size `#cols`!
  set N := Fintype.card (Fin k ⊕ Σ i : Fin ℓ, A i)
  have hcol_li : LinearIndependent F (generalBlockMatrix g_spec A).col := by
    have hspan : Submodule.span F (Set.range (generalBlockMatrix g_spec A).col) =
        LinearMap.range (generalBlockMatrix g_spec A).mulVecLin := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        exact ⟨Pi.single j 1, by ext i; simp [Matrix.mulVec_single, Matrix.col]⟩
      · rintro _ ⟨x, rfl⟩
        have hx : (generalBlockMatrix g_spec A).mulVecLin x =
            ∑ j, x j • (generalBlockMatrix g_spec A).col j := by
          ext i; simp [Matrix.mulVec, dotProduct, Matrix.col, mul_comm]
        rw [hx]
        exact Submodule.sum_mem _ fun j _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    apply linearIndependent_iff_card_eq_finrank_span.mpr
    change Fintype.card (Fin k ⊕ Σ i : Fin ℓ, A i) =
      Module.finrank F (Submodule.span F (Set.range (generalBlockMatrix g_spec A).col))
    rw [hspan]; exact hrank_spec.symm
  -- Find `N` linearly independent rows of `generalBlockMatrix g_spec A`
  have hrow_rank : (generalBlockMatrix g_spec A).transpose.rank = N := by
    rw [Matrix.rank_transpose, hrank_spec]
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ :=
    exists_linearIndependent F (Set.range (generalBlockMatrix g_spec A).transpose.col)
  have hspan_t : Submodule.span F (Set.range (generalBlockMatrix g_spec A).transpose.col) =
      LinearMap.range (generalBlockMatrix g_spec A).transpose.mulVecLin := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact ⟨Pi.single j 1, by ext i; simp [Matrix.col]⟩
    · rintro _ ⟨x, rfl⟩
      have hx : (generalBlockMatrix g_spec A).transpose.mulVecLin x =
          ∑ j, x j • (generalBlockMatrix g_spec A).transpose.col j := by
        ext i; simp [Matrix.vecMul, dotProduct, Matrix.col]
      rw [hx]
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hs_fin : s.Finite := (Set.finite_range _).subset hs_sub
  let : Fintype s := hs_fin.fintype
  have hs_card : hs_fin.toFinset.card = N := by
    rw [← hrow_rank, Matrix.rank, ← hspan_t, ← hs_span]
    have hfr := finrank_span_eq_card (R := F) hs_li
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq] at hfr
    rw [hfr, hs_fin.card_toFinset]
  let er := hs_fin.toFinset.equivFinOfCardEq hs_card
  have hex_r : ∀ r : Fin N, ∃ i : Fin ℓ × Fin k,
      (generalBlockMatrix g_spec A).transpose.col i = (er.symm r).1 := fun r =>
    hs_sub (hs_fin.mem_toFinset.mp (er.symm r).2)
  choose rows hrows using hex_r
  let ec := Fintype.equivFin (Fin k ⊕ Σ i : Fin ℓ, A i)
  let B_poly : Matrix (Fin N) (Fin N) (MvPolynomial (Fin k × Fin n) F) :=
    fun r c => M_poly (rows r) (ec.symm c)
  have hB_spec_li : LinearIndependent F (spec.mapMatrix B_poly).row := by
    have hrow_eq : ∀ r, (spec.mapMatrix B_poly).row r =
        (fun c => (er.symm r).1 (ec.symm c)) := fun r => by
      ext c
      change spec (M_poly (rows r) (ec.symm c)) = (er.symm r).1 (ec.symm c)
      have h1 : spec (M_poly (rows r) (ec.symm c)) =
          generalBlockMatrix g_spec A (rows r) (ec.symm c) := by
        have := congrFun (congrFun hM_spec (rows r)) (ec.symm c)
        simpa [Matrix.map_apply] using this
      rw [h1]
      exact congrFun (hrows r) (ec.symm c)
    rw [Fintype.linearIndependent_iff]
    intro w hw
    have hw' : ∑ r : Fin N, w r • (er.symm r).1 = 0 := by
      ext c
      have hc := congrFun hw (ec c)
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, hrow_eq,
        Equiv.symm_apply_apply] at hc
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hc
    have hli_er : LinearIndependent F (fun r : Fin N => (er.symm r).1) :=
      hs_li.comp (fun r => ⟨(er.symm r).1, hs_fin.mem_toFinset.mp (er.symm r).2⟩)
        (fun a b h => er.symm.injective (Subtype.ext (by simpa using congrArg Subtype.val h)))
    exact Fintype.linearIndependent_iff.mp hli_er w hw'
  have hB_spec_det : (spec.mapMatrix B_poly).det ≠ 0 := by
    intro h0
    rw [← Matrix.det_transpose] at h0
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hsum : ∑ r : Fin N, v r • (spec.mapMatrix B_poly).row r = 0 := by
      ext c
      have hc := congrFun hv0 c
      simpa [Matrix.mulVec, dotProduct, Matrix.row, mul_comm] using hc
    have hv_zero := Fintype.linearIndependent_iff.mp hB_spec_li v hsum
    exact hv_ne (funext hv_zero)
  have hB_poly_det : B_poly.det ≠ 0 := fun h0 =>
    hB_spec_det (by rw [← RingHom.map_det, h0, map_zero])
  have hB_gen_det : ((algebraMap (MvPolynomial (Fin k × Fin n) F) (GenericField F k n)).mapMatrix B_poly).det ≠ 0 := by
    rw [← RingHom.map_det, ← map_zero (algebraMap (MvPolynomial (Fin k × Fin n) F) (GenericField F k n))]
    exact (IsFractionRing.injective (MvPolynomial (Fin k × Fin n) F) (GenericField F k n)).ne hB_poly_det
  have hB_gen_li_cols : LinearIndependent (GenericField F k n)
      ((algebraMap (MvPolynomial (Fin k × Fin n) F) (GenericField F k n)).mapMatrix B_poly).col :=
    Matrix.linearIndependent_cols_of_det_ne_zero hB_gen_det
  have hker_gen : LinearMap.ker (generalBlockMatrix (genericCol F k n) A).mulVecLin = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have hmul : (generalBlockMatrix (genericCol F k n) A).mulVec x = 0 := hx
    have hxc : ∀ c : Fin N, x (ec.symm c) = 0 := by
      apply Fintype.linearIndependent_iff.mp hB_gen_li_cols (fun c => x (ec.symm c))
      ext r
      have hr := congrFun hmul (rows r)
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hr
      rw [← ec.symm.sum_comp] at hr
      have hB_eq : ∀ c : Fin N,
          ((algebraMap (MvPolynomial (Fin k × Fin n) F) (GenericField F k n)).mapMatrix B_poly).col c r =
            generalBlockMatrix (genericCol F k n) A (rows r) (ec.symm c) := fun c => by
        change algebraMap (MvPolynomial (Fin k × Fin n) F) (GenericField F k n) (M_poly (rows r) (ec.symm c)) = _
        have := congrFun (congrFun hM_gen (rows r)) (ec.symm c)
        simpa [Matrix.map_apply] using this
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      convert hr using 2 with c
      rw [hB_eq c, mul_comm]
    ext j
    simpa using hxc (ec j)
  have hli_gen := fun i => genericCol_linearIndependent_of_le F (hA i)
  rw [← (generalBlockKerEquiv (genericCol F k n) A hli_gen).finrank_eq, hker_gen, finrank_bot]

/-- Standard basis vector `e_r` in `Fin k → F`. -/
private def stdBasis (F : Type u) [Field F] {k : ℕ} (r : Fin k) : Fin k → F :=
  Pi.single r 1

private theorem stdBasis_linearIndependent (F : Type u) [Field F] {k : ℕ}
    {α : Type*} (f : α → Fin k) (hf : Function.Injective f) :
    LinearIndependent F (fun a => stdBasis F (f a)) := by
  classical
  rw [linearIndependent_iff']
  intro s c hc a ha
  have := congrFun hc (f a)
  simp [stdBasis, Pi.single_apply, hf.eq_iff, ha] at this
  exact this

/-- Lemma 1(2), generic part: for `k ≥ 3`, `n ≥ k + 2`, distinct `A, B`, and distinct
`(k-1)`-subsets `S₁, S₂ ⊆ [n] \ {A, B}`, `dim(W_{A,B} ∩ W_{S₁} ∩ W_{S₂}) = 0`. -/
theorem generic_triple_inter_zero (F : Type u) [Field F] {k n : ℕ}
    (hk : 3 ≤ k) {A B : Fin n} (hAB : A ≠ B)
    {S₁ S₂ : Finset (Fin n)} (hS₁ : S₁.card = k - 1) (hS₂ : S₂.card = k - 1)
    (hA1 : A ∉ S₁) (hB1 : B ∉ S₁) (hA2 : A ∉ S₂) (hB2 : B ∉ S₂)
    (hS12 : S₁ ≠ S₂) :
    Module.finrank (GenericField F k n)
      ((colSpan (genericCol F k n) {A, B} ⊓
        colSpan (genericCol F k n) S₁ ⊓
        colSpan (genericCol F k n) S₂ :
        Submodule (GenericField F k n) (Fin k → GenericField F k n))) = 0 := by
  classical
  set I := S₁ ∩ S₂
  set D₁ := S₁ \ S₂
  set D₂ := S₂ \ S₁
  have hI_lt : I.card < k - 1 := by
    by_contra hge
    have hcard_le : I.card ≤ S₁.card := Finset.card_le_card Finset.inter_subset_left
    have hI1 : I = S₁ := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have hI2 : I = S₂ := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact hS12 (hI1.symm.trans hI2)
  set r := I.card
  have hD1_card : D₁.card = k - 1 - r := by
    have := Finset.card_sdiff_add_card_inter S₁ S₂
    change D₁.card + r = S₁.card at this
    omega
  have hD2_card : D₂.card = k - 1 - r := by
    have := Finset.card_sdiff_add_card_inter S₂ S₁
    rw [Finset.inter_comm] at this
    change D₂.card + r = S₂.card at this
    omega
  -- Bijections into standard basis indices `Fin k`:
  -- `A ↦ 0`, `B ↦ 1`, `I ↦ {2, ..., r+1}`, `D₁ ↦ {0} ∪ {r+2, ..., k-1}`, `D₂ ↦ {1} ∪ {r+2, ..., k-1}`
  let eI : I ≃ Fin r := I.equivFin
  let eD1 : D₁ ≃ Fin (k - 1 - r) := D₁.equivFinOfCardEq hD1_card
  let eD2 : D₂ ≃ Fin (k - 1 - r) := D₂.equivFinOfCardEq hD2_card
  let idxOf : Fin n → Fin k := fun j =>
    if j = A then ⟨0, by omega⟩
    else if j = B then ⟨1, by omega⟩
    else if hI : j ∈ I then ⟨2 + (eI ⟨j, hI⟩).1, by omega⟩
    else if h1 : j ∈ D₁ then
      let m := (eD1 ⟨j, h1⟩).1
      if m = 0 then ⟨0, by omega⟩ else ⟨r + 1 + m, by omega⟩
    else if h2 : j ∈ D₂ then
      let m := (eD2 ⟨j, h2⟩).1
      if m = 0 then ⟨1, by omega⟩ else ⟨r + 1 + m, by omega⟩
    else ⟨0, by omega⟩
  let g_spec : Fin n → Fin k → F := fun j => stdBasis F (idxOf j)
  have hdisj_AB : ∀ j, j ∈ I ∨ j ∈ D₁ ∨ j ∈ D₂ → j ≠ A ∧ j ≠ B := by
    rintro j (hj | hj | hj)
    · have h := (Finset.mem_inter.mp hj).1
      exact ⟨fun he => hA1 (he ▸ h), fun he => hB1 (he ▸ h)⟩
    · have h := (Finset.mem_sdiff.mp hj).1
      exact ⟨fun he => hA1 (he ▸ h), fun he => hB1 (he ▸ h)⟩
    · have h := (Finset.mem_sdiff.mp hj).1
      exact ⟨fun he => hA2 (he ▸ h), fun he => hB2 (he ▸ h)⟩
  have hli_AB : LinearIndependent F (fun s : ({A, B} : Finset (Fin n)) => g_spec s.1) := by
    refine stdBasis_linearIndependent F (f := fun s : ({A, B} : Finset (Fin n)) => idxOf s.1) ?_
    rintro ⟨a, ha⟩ ⟨b, hb⟩ h
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    apply Subtype.ext
    have hA_idx : idxOf A = ⟨0, by omega⟩ := by simp [idxOf]
    have hB_idx : idxOf B = ⟨1, by omega⟩ := by simp [idxOf, Ne.symm hAB]
    dsimp only at h
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · rfl
    · exfalso; rw [hA_idx, hB_idx] at h; exact absurd (congrArg Fin.val h) (by norm_num)
    · exfalso; rw [hA_idx, hB_idx] at h; exact absurd (congrArg Fin.val h) (by norm_num)
    · rfl
  have hli_S1 : LinearIndependent F (fun s : S₁ => g_spec s.1) := by
    refine stdBasis_linearIndependent F (f := fun s : S₁ => idxOf s.1) ?_
    rintro ⟨a, ha⟩ ⟨b, hb⟩ h
    dsimp only at h
    have haA : a ≠ A := fun he => hA1 (he ▸ ha)
    have haB : a ≠ B := fun he => hB1 (he ▸ ha)
    have hbA : b ≠ A := fun he => hA1 (he ▸ hb)
    have hbB : b ≠ B := fun he => hB1 (he ▸ hb)
    have ha_case : a ∈ I ∨ a ∈ D₁ := by
      by_cases h2 : a ∈ S₂
      · exact Or.inl (Finset.mem_inter.mpr ⟨ha, h2⟩)
      · exact Or.inr (Finset.mem_sdiff.mpr ⟨ha, h2⟩)
    have hb_case : b ∈ I ∨ b ∈ D₁ := by
      by_cases h2 : b ∈ S₂
      · exact Or.inl (Finset.mem_inter.mpr ⟨hb, h2⟩)
      · exact Or.inr (Finset.mem_sdiff.mpr ⟨hb, h2⟩)
    apply Subtype.ext
    dsimp only
    have hidx_I : ∀ j (hj : j ∈ I), j ≠ A → j ≠ B → (idxOf j).1 = 2 + (eI ⟨j, hj⟩).1 := fun j hj hA hB => by
      simp [idxOf, hA, hB, hj]
    rcases ha_case with haI | haD <;> rcases hb_case with hbI | hbD
    · have hval := congrArg Fin.val h
      rw [hidx_I a haI haA haB, hidx_I b hbI hbA hbB] at hval
      have heq := eI.injective (Fin.ext (by omega : (eI ⟨a, haI⟩).1 = (eI ⟨b, hbI⟩).1))
      exact congrArg Subtype.val heq
    · have hbnotI : b ∉ I := fun hI => (Finset.mem_sdiff.mp hbD).2 (Finset.mem_inter.mp hI).2
      exfalso
      simp only [idxOf, ite_eq_right haA, ite_eq_right haB, dite_eq_left haI,
        ite_eq_right hbA, ite_eq_right hbB, dite_eq_right hbnotI, dite_eq_left hbD] at h
      split_ifs at h <;> simp only [Fin.ext_iff] at h <;> omega
    · have hanotI : a ∉ I := fun hI => (Finset.mem_sdiff.mp haD).2 (Finset.mem_inter.mp hI).2
      exfalso
      simp only [idxOf, ite_eq_right haA, ite_eq_right haB, dite_eq_right hanotI, dite_eq_left haD,
        ite_eq_right hbA, ite_eq_right hbB, dite_eq_left hbI] at h
      split_ifs at h <;> simp only [Fin.ext_iff] at h <;> omega
    · have hanotI : a ∉ I := fun hI => (Finset.mem_sdiff.mp haD).2 (Finset.mem_inter.mp hI).2
      have hbnotI : b ∉ I := fun hI => (Finset.mem_sdiff.mp hbD).2 (Finset.mem_inter.mp hI).2
      simp only [idxOf, ite_eq_right haA, ite_eq_right haB, dite_eq_right hanotI, dite_eq_left haD,
        ite_eq_right hbA, ite_eq_right hbB, dite_eq_right hbnotI, dite_eq_left hbD] at h
      have hm : (eD1 ⟨a, haD⟩).1 = (eD1 ⟨b, hbD⟩).1 := by
        split_ifs at h <;> simp only [Fin.ext_iff] at h <;> omega
      exact congrArg Subtype.val (eD1.injective (Fin.ext hm))
  have hli_S2 : LinearIndependent F (fun s : S₂ => g_spec s.1) := by
    refine stdBasis_linearIndependent F (f := fun s : S₂ => idxOf s.1) ?_
    rintro ⟨a, ha⟩ ⟨b, hb⟩ h
    dsimp only at h
    have haA : a ≠ A := fun he => hA2 (he ▸ ha)
    have haB : a ≠ B := fun he => hB2 (he ▸ ha)
    have hbA : b ≠ A := fun he => hA2 (he ▸ hb)
    have hbB : b ≠ B := fun he => hB2 (he ▸ hb)
    have ha_case : a ∈ I ∨ a ∈ D₂ := by
      by_cases h1 : a ∈ S₁
      · exact Or.inl (Finset.mem_inter.mpr ⟨h1, ha⟩)
      · exact Or.inr (Finset.mem_sdiff.mpr ⟨ha, h1⟩)
    have hb_case : b ∈ I ∨ b ∈ D₂ := by
      by_cases h1 : b ∈ S₁
      · exact Or.inl (Finset.mem_inter.mpr ⟨h1, hb⟩)
      · exact Or.inr (Finset.mem_sdiff.mpr ⟨hb, h1⟩)
    apply Subtype.ext
    dsimp only
    have hidx_I : ∀ j (hj : j ∈ I), j ≠ A → j ≠ B → (idxOf j).1 = 2 + (eI ⟨j, hj⟩).1 := fun j hj hA hB => by
      simp [idxOf, hA, hB, hj]
    rcases ha_case with haI | haD <;> rcases hb_case with hbI | hbD
    · have hval := congrArg Fin.val h
      rw [hidx_I a haI haA haB, hidx_I b hbI hbA hbB] at hval
      exact congrArg Subtype.val (eI.injective (Fin.ext (by omega : (eI ⟨a, haI⟩).1 = (eI ⟨b, hbI⟩).1)))
    · have hbnotI : b ∉ I := fun hI => (Finset.mem_sdiff.mp hbD).2 (Finset.mem_inter.mp hI).1
      have hbnotD1 : b ∉ D₁ := fun hD => (Finset.mem_sdiff.mp hbD).2 (Finset.mem_sdiff.mp hD).1
      exfalso
      simp only [idxOf, ite_eq_right haA, ite_eq_right haB, dite_eq_left haI,
        ite_eq_right hbA, ite_eq_right hbB, dite_eq_right hbnotI, dite_eq_right hbnotD1, dite_eq_left hbD] at h
      split_ifs at h <;> simp only [Fin.ext_iff] at h <;> omega
    · have hanotI : a ∉ I := fun hI => (Finset.mem_sdiff.mp haD).2 (Finset.mem_inter.mp hI).1
      have hanotD1 : a ∉ D₁ := fun hD => (Finset.mem_sdiff.mp haD).2 (Finset.mem_sdiff.mp hD).1
      exfalso
      simp only [idxOf, ite_eq_right haA, ite_eq_right haB, dite_eq_right hanotI, dite_eq_right hanotD1, dite_eq_left haD,
        ite_eq_right hbA, ite_eq_right hbB, dite_eq_left hbI] at h
      split_ifs at h <;> simp only [Fin.ext_iff] at h <;> omega
    · have hanotI : a ∉ I := fun hI => (Finset.mem_sdiff.mp haD).2 (Finset.mem_inter.mp hI).1
      have hanotD1 : a ∉ D₁ := fun hD => (Finset.mem_sdiff.mp haD).2 (Finset.mem_sdiff.mp hD).1
      have hbnotI : b ∉ I := fun hI => (Finset.mem_sdiff.mp hbD).2 (Finset.mem_inter.mp hI).1
      have hbnotD1 : b ∉ D₁ := fun hD => (Finset.mem_sdiff.mp hbD).2 (Finset.mem_sdiff.mp hD).1
      simp only [idxOf, ite_eq_right haA, ite_eq_right haB, dite_eq_right hanotI, dite_eq_right hanotD1, dite_eq_left haD,
        ite_eq_right hbA, ite_eq_right hbB, dite_eq_right hbnotI, dite_eq_right hbnotD1, dite_eq_left hbD] at h
      have hm : (eD2 ⟨a, haD⟩).1 = (eD2 ⟨b, hbD⟩).1 := by
        split_ifs at h <;> simp only [Fin.ext_iff] at h <;> omega
      exact congrArg Subtype.val (eD2.injective (Fin.ext hm))
  have hinter_spec : colSpan g_spec {A, B} ⊓ colSpan g_spec S₁ ⊓ colSpan g_spec S₂ = ⊥ := by
    rw [eq_bot_iff]
    rintro v ⟨⟨hvAB, hv1⟩, hv2⟩
    ext t
    have hcoord_zero : ∀ (S : Finset (Fin n)), (∀ j ∈ S, idxOf j ≠ t) →
        v ∈ colSpan g_spec S → v t = 0 := by
      intro S havoid hv
      have hle : colSpan g_spec S ≤ LinearMap.ker (LinearMap.proj t : (Fin k → F) →ₗ[F] F) := by
        rw [colSpan, Submodule.span_le]
        rintro _ ⟨j, hj, rfl⟩
        change stdBasis F (idxOf j) t = 0
        rw [stdBasis, Pi.single_eq_of_ne (Ne.symm (havoid j hj))]
      exact hle hv
    by_cases ht0 : t.1 = 0
    · apply hcoord_zero S₂ _ hv2
      intro j hj hjt
      have hjA : j ≠ A := fun he => hA2 (he ▸ hj)
      have hjB : j ≠ B := fun he => hB2 (he ▸ hj)
      have ht_val : (idxOf j).1 = 0 := by rw [hjt, ht0]
      by_cases hI : j ∈ I
      · simp only [idxOf, ite_eq_right hjA, ite_eq_right hjB, dite_eq_left hI] at ht_val; omega
      · have hD1 : j ∉ D₁ := fun h => hI (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp h).1, hj⟩)
        have hD2 : j ∈ D₂ := Finset.mem_sdiff.mpr ⟨hj, fun h => hI (Finset.mem_inter.mpr ⟨h, hj⟩)⟩
        simp only [idxOf, ite_eq_right hjA, ite_eq_right hjB, dite_eq_right hI, dite_eq_right hD1, dite_eq_left hD2] at ht_val
        split_ifs at ht_val <;> dsimp only at ht_val <;> omega
    · by_cases ht1 : t.1 = 1
      · apply hcoord_zero S₁ _ hv1
        intro j hj hjt
        have hjA : j ≠ A := fun he => hA1 (he ▸ hj)
        have hjB : j ≠ B := fun he => hB1 (he ▸ hj)
        have ht_val : (idxOf j).1 = 1 := by rw [hjt, ht1]
        by_cases hI : j ∈ I
        · simp only [idxOf, ite_eq_right hjA, ite_eq_right hjB, dite_eq_left hI] at ht_val; omega
        · have hD1 : j ∈ D₁ := Finset.mem_sdiff.mpr ⟨hj, fun h => hI (Finset.mem_inter.mpr ⟨hj, h⟩)⟩
          simp only [idxOf, ite_eq_right hjA, ite_eq_right hjB, dite_eq_right hI, dite_eq_left hD1] at ht_val
          split_ifs at ht_val <;> dsimp only at ht_val <;> omega
      · apply hcoord_zero {A, B} _ hvAB
        intro j hj hjt
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        have ht_val := congrArg Fin.val hjt
        rcases hj with rfl | rfl
        · simp [idxOf] at ht_val; omega
        · simp [idxOf, Ne.symm hAB] at ht_val; omega
  let A_arr : Fin 3 → Finset (Fin n) := ![{A, B}, S₁, S₂]
  have hA_card : ∀ i : Fin 3, (A_arr i).card ≤ k := by
    intro i; fin_cases i
    · calc ({A, B} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
        _ ≤ k := by omega
    · change S₁.card ≤ k; omega
    · change S₂.card ≤ k; omega
  have hli_arr : ∀ i : Fin 3, LinearIndependent F (fun s : A_arr i => g_spec s.1) := by
    intro i; fin_cases i
    · exact hli_AB
    · exact hli_S1
    · exact hli_S2
  have hiInf_eq : ∀ {L : Type u} [Field L] (h : Fin n → Fin k → L),
      (⨅ i : Fin 3, colSpan h (A_arr i)) = colSpan h {A, B} ⊓ colSpan h S₁ ⊓ colSpan h S₂ := by
    intro L _ h; ext x
    simp only [Submodule.mem_iInf, Submodule.mem_inf, Fin.forall_fin_succ, Fin.isValue,
      A_arr, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.forall_fin_zero, and_true]
    tauto
  rw [← hiInf_eq]
  exact finrank_generic_iInf_eq_zero_of_spec A_arr hA_card g_spec hli_arr (by rw [hiInf_eq]; exact hinter_spec)

/-- Lemma 1(2): If `G` is `MDS(3)`, `k ≥ 3`, `A ≠ B`, then the ratios
`v_S = [g_B, S] / [g_A, S]` over `(k-1)`-subsets `S ⊆ [n] \ {A, B}` are nonzero and pairwise
distinct. -/
theorem mds3_ratios_ne_zero (g : Fin n → Fin k → F) (hmds3 : IsMds3 g) (hk : 3 ≤ k)
    {A B : Fin n} {S : Finset (Fin n)} (hS : S.card = k - 1) (hA : A ∉ S) (hB : B ∉ S) :
    bracket g (g B) S hS / bracket g (g A) S hS ≠ 0 := by
  have hmds := mds3_implies_mds g hmds3
  exact div_ne_zero
    (bracket_ne_zero_of_isMds g hmds (by omega) hS hB)
    (bracket_ne_zero_of_isMds g hmds (by omega) hS hA)

theorem mds3_ratios_injective (g : Fin n → Fin k → F) (hmds3 : IsMds3 g) (hk : 3 ≤ k)
    {A B : Fin n} (hAB : A ≠ B)
    {S₁ S₂ : Finset (Fin n)} (hS₁ : S₁.card = k - 1) (hS₂ : S₂.card = k - 1)
    (hA1 : A ∉ S₁) (hB1 : B ∉ S₁) (hA2 : A ∉ S₂) (hB2 : B ∉ S₂)
    (heq : bracket g (g B) S₁ hS₁ / bracket g (g A) S₁ hS₁ =
           bracket g (g B) S₂ hS₂ / bracket g (g A) S₂ hS₂) :
    S₁ = S₂ := by
  by_contra hne
  have hmds := mds3_implies_mds g hmds3
  have hn : k ≤ n := by
    have := Finset.card_le_univ (insert A S₁)
    rw [Finset.card_insert_of_notMem hA1, hS₁, Fintype.card_fin] at this
    omega
  set v := bracket g (g B) S₁ hS₁ / bracket g (g A) S₁ hS₁
  set P : Fin k → F := g B - v • g A
  have hP_ne : P ≠ 0 := by
    intro h0
    have hli := isMds_linearIndependent_of_le g hmds hn (show ({A, B} : Finset (Fin n)).card ≤ k by
      calc ({A, B} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
        _ ≤ k := by omega)
    have hdep : (1 : F) • g B + (-v) • g A = 0 := by
      simpa [P, sub_eq_add_neg, neg_smul] using h0
    have hsum : ∑ s : ({A, B} : Finset (Fin n)), (if s.1 = B then (1 : F) else -v) • g s.1 = 0 := by
      rw [Finset.sum_coe_sort ({A, B} : Finset (Fin n)) (fun x => (if x = B then (1 : F) else -v) • g x),
          Finset.sum_pair hAB]
      simpa [hAB, add_comm] using hdep
    have hz := Fintype.linearIndependent_iff.mp hli _ hsum ⟨B, by simp⟩
    simp at hz
  have hP_AB : P ∈ colSpan g {A, B} :=
    Submodule.sub_mem _ (mem_colSpan_of_mem g (by simp))
      (Submodule.smul_mem _ _ (mem_colSpan_of_mem g (by simp)))
  have hP_S1 : P ∈ colSpan g S₁ := by
    have hli1 := isMds_linearIndependent_of_le g hmds hn (by omega : S₁.card ≤ k)
    rw [← bracket_eq_zero_iff_mem_colSpan g hS₁ (by omega) hli1]
    have hlin : bracket g P S₁ hS₁ = bracket g (g B) S₁ hS₁ - v * bracket g (g A) S₁ hS₁ := by
      change bracketLinearMap g S₁ hS₁ (by omega) (g B - v • g A) = _
      simp [map_sub, map_smul, bracketLinearMap]
    rw [hlin]
    have hd := bracket_ne_zero_of_isMds g hmds (by omega) hS₁ hA1
    simp [v, div_mul_cancel₀ _ hd]
  have hP_S2 : P ∈ colSpan g S₂ := by
    have hli2 := isMds_linearIndependent_of_le g hmds hn (by omega : S₂.card ≤ k)
    rw [← bracket_eq_zero_iff_mem_colSpan g hS₂ (by omega) hli2]
    have hlin : bracket g P S₂ hS₂ = bracket g (g B) S₂ hS₂ - v * bracket g (g A) S₂ hS₂ := by
      change bracketLinearMap g S₂ hS₂ (by omega) (g B - v • g A) = _
      simp [map_sub, map_smul, bracketLinearMap]
    rw [hlin, heq]
    have hd := bracket_ne_zero_of_isMds g hmds (by omega) hS₂ hA2
    simp [div_mul_cancel₀ _ hd]
  have hA_arr : ∀ i : Fin 3, (![{A, B}, S₁, S₂] i : Finset (Fin n)).card ≤ k := by
    intro i; fin_cases i
    · calc ({A, B} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
        _ ≤ k := by omega
    · change S₁.card ≤ k; omega
    · change S₂.card ≤ k; omega
  have hdim := hmds3 ![{A, B}, S₁, S₂] hA_arr
  have hiInf : ∀ {L : Type u} [Field L] (h : Fin n → Fin k → L),
      (⨅ i : Fin 3, colSpan h (![{A, B}, S₁, S₂] i)) =
        colSpan h {A, B} ⊓ colSpan h S₁ ⊓ colSpan h S₂ := fun h => by
    ext x
    simp only [Submodule.mem_iInf, Submodule.mem_inf, Fin.forall_fin_succ, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.forall_fin_zero, and_true]
    tauto
  rw [hiInf, hiInf, generic_triple_inter_zero F hk hAB hS₁ hS₂ hA1 hB1 hA2 hB2 hne] at hdim
  have hbot : colSpan g {A, B} ⊓ colSpan g S₁ ⊓ colSpan g S₂ = ⊥ :=
    Submodule.finrank_eq_zero.mp hdim
  have hP_mem : P ∈ colSpan g {A, B} ⊓ colSpan g S₁ ⊓ colSpan g S₂ := ⟨⟨hP_AB, hP_S1⟩, hP_S2⟩
  rw [hbot] at hP_mem
  exact hP_ne hP_mem

/-- Lemma 1(2) field-size bound: `q ≥ 1 + C(n - 2, k - 1)` for every `[n, k]_q` `MDS(3)` code
with `k ≥ 3` and `n ≥ k + 2`. -/
theorem mds3_field_size_ge_binom_add_one [Fintype F] (g : Fin n → Fin k → F)
    (hmds3 : IsMds3 g) (hk : 3 ≤ k) (hn : k + 2 ≤ n) :
    1 + (n - 2).choose (k - 1) ≤ Fintype.card F := by
  classical
  let A : Fin n := ⟨0, by omega⟩
  let B : Fin n := ⟨1, by omega⟩
  have hAB : A ≠ B := by simp [A, B, Fin.ext_iff]
  let U : Finset (Fin n) := (Finset.univ.erase A).erase B
  have hU_card : U.card = n - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hAB.symm, Finset.mem_univ B⟩),
        Finset.card_erase_of_mem (Finset.mem_univ A), Finset.card_fin]
    omega
  let P := U.powersetCard (k - 1)
  have hP_card : P.card = (n - 2).choose (k - 1) := by
    rw [Finset.card_powersetCard, hU_card]
  let ratio : P → F := fun S =>
    bracket g (g B) S.1 (Finset.mem_powersetCard.mp S.2).2 /
    bracket g (g A) S.1 (Finset.mem_powersetCard.mp S.2).2
  have hmem_avoid : ∀ S : P, A ∉ S.1 ∧ B ∉ S.1 := fun S => by
    have hsub := (Finset.mem_powersetCard.mp S.2).1
    exact ⟨fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hsub h)).2).1 rfl,
           fun h => (Finset.mem_erase.mp (hsub h)).1 rfl⟩
  have hnz : ∀ S : P, ratio S ≠ 0 := fun S =>
    mds3_ratios_ne_zero g hmds3 hk (Finset.mem_powersetCard.mp S.2).2
      (hmem_avoid S).1 (hmem_avoid S).2
  have hinj : Function.Injective ratio := fun S₁ S₂ heq =>
    Subtype.ext (mds3_ratios_injective g hmds3 hk hAB
      (Finset.mem_powersetCard.mp S₁.2).2 (Finset.mem_powersetCard.mp S₂.2).2
      (hmem_avoid S₁).1 (hmem_avoid S₁).2 (hmem_avoid S₂).1 (hmem_avoid S₂).2 heq)
  let ratioNZ : P → {x : F // x ≠ 0} := fun S => ⟨ratio S, hnz S⟩
  have hle : Fintype.card P ≤ Fintype.card {x : F // x ≠ 0} :=
    Fintype.card_le_of_injective ratioNZ (fun a b h => hinj (congrArg Subtype.val h))
  have hcard_nz : Fintype.card {x : F // x ≠ 0} = Fintype.card F - 1 := by
    have hz : Fintype.card {x : F // x = 0} = 1 := Fintype.card_unique
    rw [Fintype.card_subtype_compl, hz]
  rw [Fintype.card_coe, hP_card, hcard_nz] at hle
  have hpos : 1 ≤ Fintype.card F := Fintype.card_pos
  omega

/-- Helper for `k = 3`: intersection dimension of two column spans of size `≤ 2` in an MDS code. -/
private theorem mds_k3_inter_two_finrank {L : Type u} [Field L] (g : Fin n → Fin 3 → L)
    (hmds : IsMds g) (hn : 3 ≤ n) {A B : Finset (Fin n)} (hA : A.card ≤ 2) (hB : B.card ≤ 2) :
    Module.finrank L ((colSpan g A ⊓ colSpan g B : Submodule L (Fin 3 → L))) =
      if A.card = 2 ∧ B.card = 2 ∧ (A ∩ B).card = 0 then 1 else (A ∩ B).card := by
  classical
  have hAB_le : (A ∪ B).card ≤ 4 := (Finset.card_union_le A B).trans (by omega)
  have hliA := isMds_linearIndependent_of_le g hmds hn (by omega : A.card ≤ 3)
  have hliB := isMds_linearIndependent_of_le g hmds hn (by omega : B.card ≤ 3)
  have hdimA := finrank_colSpan_eq_card_of_linearIndependent g hliA
  have hdimB := finrank_colSpan_eq_card_of_linearIndependent g hliB
  have hsup : colSpan g A ⊔ colSpan g B = colSpan g (A ∪ B) := by
    rw [colSpan, colSpan, colSpan, ← Submodule.span_union, ← Set.image_union, Finset.coe_union]
  have hgr := Submodule.finrank_sup_add_finrank_inf_eq (colSpan g A) (colSpan g B)
  rw [hsup, hdimA, hdimB] at hgr
  by_cases hU : (A ∪ B).card ≤ 3
  · have hdimU := finrank_colSpan_eq_card_of_linearIndependent g
      (isMds_linearIndependent_of_le g hmds hn hU)
    have hcu := Finset.card_union_add_card_inter A B
    have hcond : ¬ (A.card = 2 ∧ B.card = 2 ∧ (A ∩ B).card = 0) := by omega
    rw [ite_eq_right hcond]; omega
  · have hU4 : (A ∪ B).card = 4 := by omega
    have hcu := Finset.card_union_add_card_inter A B
    have hA2 : A.card = 2 := by omega
    have hB2 : B.card = 2 := by omega
    have hI0 : (A ∩ B).card = 0 := by omega
    obtain ⟨S, hSU, hScard⟩ := Finset.exists_subset_card_eq (s := A ∪ B) (n := 3) (by omega)
    have hdim_top : Module.finrank L (colSpan g (A ∪ B)) = 3 := by
      apply le_antisymm
      · exact (Submodule.finrank_le _).trans (by simp)
      · calc 3 = Module.finrank L (colSpan g S) :=
              ((finrank_colSpan_eq_card_of_linearIndependent g (hmds S hScard)).trans hScard).symm
          _ ≤ Module.finrank L (colSpan g (A ∪ B)) := Submodule.finrank_mono (colSpan_mono g hSU)
    rw [ite_eq_left ⟨hA2, hB2, hI0⟩]; omega

/-- Helper for `k = 3`: in an MDS code, `g_a ∈ colSpan g B ↔ a ∈ B` whenever `|B| ≤ 2`. -/
private theorem mds_k3_mem_colSpan_iff {L : Type u} [Field L] (g : Fin n → Fin 3 → L)
    (hmds : IsMds g) (hn : 3 ≤ n) {a : Fin n} {B : Finset (Fin n)} (hB : B.card ≤ 2) :
    g a ∈ colSpan g B ↔ a ∈ B := by
  constructor
  · intro ha
    by_contra hnot
    have hcard : (insert a B).card ≤ 3 := by rw [Finset.card_insert_of_notMem hnot]; omega
    have hli := isMds_linearIndependent_of_le g hmds hn hcard
    have hsub : colSpan g B = colSpan g (insert a B) := by
      apply le_antisymm (colSpan_mono g (Finset.subset_insert a B))
      rw [colSpan, Submodule.span_le]
      rintro _ ⟨j, hj, rfl⟩
      rcases Finset.mem_insert.mp hj with rfl | hjB
      · exact ha
      · exact mem_colSpan_of_mem g hjB
    have h1 := finrank_colSpan_eq_card_of_linearIndependent g
      (isMds_linearIndependent_of_le g hmds hn (by omega : B.card ≤ 3))
    have h2 := finrank_colSpan_eq_card_of_linearIndependent g hli
    rw [hsub, h2, Finset.card_insert_of_notMem hnot] at h1
    omega
  · exact mem_colSpan_of_mem g

/-- Helper for `k = 3`: for three distinct subsets of size `≤ 2` in an MDS code, if they are
NOT three pairwise-disjoint pairs, then `finrank (V₁ ∩ V₂ ∩ V₃)` is determined combinatorially. -/
private theorem mds_k3_three_distinct_finrank {L : Type u} [Field L] (g : Fin n → Fin 3 → L)
    (hmds : IsMds g) (hn : 3 ≤ n) {A₁ A₂ A₃ : Finset (Fin n)}
    (h1 : A₁.card ≤ 2) (h2 : A₂.card ≤ 2) (h3 : A₃.card ≤ 2)
    (hn1 : A₁.Nonempty) (hn2 : A₂.Nonempty) (hn3 : A₃.Nonempty)
    (h12 : A₁ ≠ A₂) (h13 : A₁ ≠ A₃) (h23 : A₂ ≠ A₃)
    (hnot_disj : ¬ (A₁.card = 2 ∧ A₂.card = 2 ∧ A₃.card = 2 ∧
      Disjoint A₁ A₂ ∧ Disjoint A₁ A₃ ∧ Disjoint A₂ A₃)) :
    Module.finrank L ((colSpan g A₁ ⊓ colSpan g A₂ ⊓ colSpan g A₃ : Submodule L (Fin 3 → L))) =
      if (A₁ ∩ A₂ ∩ A₃).Nonempty then 1 else 0 := by
  classical
  have hsingle : ∀ {a : Fin n} {B C : Finset (Fin n)}, B.card ≤ 2 → C.card ≤ 2 →
      Module.finrank L ((colSpan g {a} ⊓ colSpan g B ⊓ colSpan g C : Submodule L (Fin 3 → L))) =
        if ({a} ∩ B ∩ C).Nonempty then 1 else 0 := by
    intro a B C hB hC
    have ha_ne : g a ≠ 0 := by
      have hli := isMds_linearIndependent_of_le g hmds hn (show ({a} : Finset (Fin n)).card ≤ 3 by simp)
      intro h0
      have hz := Fintype.linearIndependent_iff.mp hli (fun _ => 1) (by simp [h0]) ⟨a, by simp⟩
      exact one_ne_zero hz
    by_cases hmem : a ∈ B ∧ a ∈ C
    · have hne : ({a} ∩ B ∩ C).Nonempty := ⟨a, by simp [hmem]⟩
      rw [ite_eq_left hne]
      have heq : colSpan g {a} ⊓ colSpan g B ⊓ colSpan g C = colSpan g {a} := by
        apply le_antisymm (inf_le_left.trans inf_le_left)
        refine le_inf (le_inf le_rfl ?_) ?_
        · rw [colSpan, Submodule.span_le]; rintro _ ⟨j, hj, rfl⟩
          simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hj; subst hj
          exact mem_colSpan_of_mem g hmem.1
        · rw [colSpan, Submodule.span_le]; rintro _ ⟨j, hj, rfl⟩
          simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hj; subst hj
          exact mem_colSpan_of_mem g hmem.2
      rw [heq, finrank_colSpan_eq_card_of_linearIndependent g
        (isMds_linearIndependent_of_le g hmds hn (by simp)), Finset.card_singleton]
    · have hemp : ¬ ({a} ∩ B ∩ C).Nonempty := by
        rintro ⟨x, hx⟩
        simp only [Finset.mem_inter, Finset.mem_singleton] at hx
        exact hmem ⟨hx.1.1 ▸ hx.1.2, hx.1.1 ▸ hx.2⟩
      rw [ite_eq_right hemp]
      apply Submodule.finrank_eq_zero.mpr
      rw [eq_bot_iff]
      rintro v ⟨⟨hv1, hv2⟩, hv3⟩
      rw [colSpan, Finset.coe_singleton, Set.image_singleton] at hv1
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv1
      by_cases hc : c = 0
      · simp [hc]
      · exfalso
        have hga2 : g a ∈ colSpan g B := by
          have := Submodule.smul_mem _ c⁻¹ hv2; simpa [smul_smul, inv_mul_cancel₀ hc] using this
        have hga3 : g a ∈ colSpan g C := by
          have := Submodule.smul_mem _ c⁻¹ hv3; simpa [smul_smul, inv_mul_cancel₀ hc] using this
        exact hmem ⟨(mds_k3_mem_colSpan_iff g hmds hn hB).mp hga2,
                    (mds_k3_mem_colSpan_iff g hmds hn hC).mp hga3⟩
  -- Handle case where some `A_i` has cardinality `1`
  by_cases hc1 : A₁.card = 1
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc1
    exact hsingle h2 h3
  by_cases hc2 : A₂.card = 1
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc2
    have hcomm : colSpan g A₁ ⊓ colSpan g {a} ⊓ colSpan g A₃ =
        colSpan g {a} ⊓ colSpan g A₁ ⊓ colSpan g A₃ := by ac_rfl
    have hcomm' : A₁ ∩ {a} ∩ A₃ = {a} ∩ A₁ ∩ A₃ := by
      ext x; simp [and_left_comm]
    rw [hcomm, hcomm']; exact hsingle h1 h3
  by_cases hc3 : A₃.card = 1
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc3
    have hcomm : colSpan g A₁ ⊓ colSpan g A₂ ⊓ colSpan g {a} =
        colSpan g {a} ⊓ colSpan g A₁ ⊓ colSpan g A₂ := by ac_rfl
    have hcomm' : A₁ ∩ A₂ ∩ {a} = {a} ∩ A₁ ∩ A₂ := by
      ext x; simp [and_left_comm, and_comm]
    rw [hcomm, hcomm']; exact hsingle h1 h2
  -- All three have cardinality `2`, distinct, and NOT pairwise disjoint!
  have hcard1 : A₁.card = 2 := by have := hn1.card_pos; omega
  have hcard2 : A₂.card = 2 := by have := hn2.card_pos; omega
  have hcard3 : A₃.card = 2 := by have := hn3.card_pos; omega
  have htwo_share : ∀ {X Y Z : Finset (Fin n)}, X.card = 2 → Y.card = 2 → Z.card = 2 →
      X ≠ Y → ¬ Disjoint X Y →
      Module.finrank L ((colSpan g X ⊓ colSpan g Y ⊓ colSpan g Z : Submodule L (Fin 3 → L))) =
        if (X ∩ Y ∩ Z).Nonempty then 1 else 0 := by
    intro X Y Z hX hY hZ hXY hnd
    rw [Finset.not_disjoint_iff] at hnd
    obtain ⟨a, haX, haY⟩ := hnd
    have hXY_inter : X ∩ Y = {a} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      refine ⟨Finset.mem_inter.mpr ⟨haX, haY⟩, fun b hb => ?_⟩
      by_contra hba
      have hsub : ({a, b} : Finset (Fin n)) ⊆ X ∩ Y := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
        · exact Finset.mem_inter.mpr ⟨haX, haY⟩
        · exact (Finset.mem_singleton.mp hx) ▸ hb
      have hpair : ({a, b} : Finset (Fin n)).card = 2 := Finset.card_pair (Ne.symm hba)
      have hcX := Finset.eq_of_subset_of_card_le (hsub.trans Finset.inter_subset_left) (by omega)
      have hcY := Finset.eq_of_subset_of_card_le (hsub.trans Finset.inter_subset_right) (by omega)
      exact hXY (hcX.symm.trans hcY)
    have hVXVY : colSpan g X ⊓ colSpan g Y = colSpan g {a} := by
      have hle : colSpan g {a} ≤ colSpan g X ⊓ colSpan g Y :=
        le_inf (colSpan_mono g (Finset.singleton_subset_iff.mpr haX))
               (colSpan_mono g (Finset.singleton_subset_iff.mpr haY))
      apply (Submodule.eq_of_le_of_finrank_eq hle _).symm
      rw [finrank_colSpan_eq_card_of_linearIndependent g
            (isMds_linearIndependent_of_le g hmds hn (by simp)),
          Finset.card_singleton,
          mds_k3_inter_two_finrank g hmds hn hX.le hY.le, hXY_inter, Finset.card_singleton]
      simp
    rw [hVXVY, hXY_inter]
    by_cases haZ : a ∈ Z
    · rw [ite_eq_left ⟨a, by simp [haZ]⟩]
      have hle : colSpan g {a} ≤ colSpan g {a} ⊓ colSpan g Z :=
        le_inf le_rfl (colSpan_mono g (Finset.singleton_subset_iff.mpr haZ))
      rw [le_antisymm inf_le_left hle, finrank_colSpan_eq_card_of_linearIndependent g
        (isMds_linearIndependent_of_le g hmds hn (by simp)), Finset.card_singleton]
    · rw [ite_eq_right (by rintro ⟨x, hx⟩; simp only [Finset.mem_inter, Finset.mem_singleton] at hx; exact haZ (hx.1 ▸ hx.2))]
      apply Submodule.finrank_eq_zero.mpr
      rw [eq_bot_iff]
      rintro v ⟨hv1, hv2⟩
      rw [colSpan, Finset.coe_singleton, Set.image_singleton] at hv1
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv1
      by_cases hc : c = 0
      · simp [hc]
      · exfalso
        have hga : g a ∈ colSpan g Z := by
          have := Submodule.smul_mem _ c⁻¹ hv2; simpa [smul_smul, inv_mul_cancel₀ hc] using this
        exact haZ ((mds_k3_mem_colSpan_iff g hmds hn hZ.le).mp hga)
  by_cases hd12 : ¬ Disjoint A₁ A₂
  · exact htwo_share hcard1 hcard2 hcard3 h12 hd12
  by_cases hd13 : ¬ Disjoint A₁ A₃
  · have hcomm : colSpan g A₁ ⊓ colSpan g A₂ ⊓ colSpan g A₃ =
        colSpan g A₁ ⊓ colSpan g A₃ ⊓ colSpan g A₂ := by ac_rfl
    have hcomm' : A₁ ∩ A₂ ∩ A₃ = A₁ ∩ A₃ ∩ A₂ := by ext x; simp [and_comm]
    rw [hcomm, hcomm']; exact htwo_share hcard1 hcard3 hcard2 h13 hd13
  by_cases hd23 : ¬ Disjoint A₂ A₃
  · have hcomm : colSpan g A₁ ⊓ colSpan g A₂ ⊓ colSpan g A₃ =
        colSpan g A₂ ⊓ colSpan g A₃ ⊓ colSpan g A₁ := by ac_rfl
    have hcomm' : A₁ ∩ A₂ ∩ A₃ = A₂ ∩ A₃ ∩ A₁ := by ext x; simp [and_left_comm, and_comm]
    rw [hcomm, hcomm']; exact htwo_share hcard2 hcard3 hcard1 h23 hd23
  push Not at hd12 hd13 hd23
  exact absurd ⟨hcard1, hcard2, hcard3, hd12, hd13, hd23⟩ hnot_disj

/-- Lemma 1(3): For `k = 3` and `n ≥ 3`, `G` generates an `[n, 3]_q` `MDS(3)` code iff `G` is MDS
(an `n`-arc in `PG(2, q)`) and no three pairwise-disjoint secants are concurrent. -/
theorem mds3_k3_iff_arc_no_concurrent_secants (g : Fin n → Fin 3 → F) (hn : 3 ≤ n) :
    IsMds3 g ↔
      IsMds g ∧
      ∀ A₁ A₂ A₃ : Finset (Fin n),
        A₁.card = 2 → A₂.card = 2 → A₃.card = 2 →
        Disjoint A₁ A₂ → Disjoint A₁ A₃ → Disjoint A₂ A₃ →
        colSpan g A₁ ⊓ colSpan g A₂ ⊓ colSpan g A₃ = ⊥ := by
  classical
  have hiInf3 : ∀ {L : Type u} [Field L] (h : Fin n → Fin 3 → L) (A : Fin 3 → Finset (Fin n)),
      (⨅ i, colSpan h (A i)) = colSpan h (A 0) ⊓ colSpan h (A 1) ⊓ colSpan h (A 2) := fun h A => by
    ext x
    simp only [Submodule.mem_iInf, Submodule.mem_inf, Fin.forall_fin_succ, Fin.isValue,
      Fin.forall_fin_zero, and_true]
    tauto
  have hgen_mds : IsMds (genericCol F 3 n) := fun S hS =>
    genericCol_linearIndependent_of_le F hS.le
  constructor
  · intro hmds3
    refine ⟨mds3_implies_mds g hmds3, fun A₁ A₂ A₃ h1 h2 h3 d12 d13 d23 => ?_⟩
    have hdim := hmds3 ![A₁, A₂, A₃] (by intro i; fin_cases i <;> simp [h1, h2, h3])
    rw [hiInf3, hiInf3] at hdim
    have hdim' : Module.finrank F ((colSpan g A₁ ⊓ colSpan g A₂ ⊓ colSpan g A₃ : Submodule F (Fin 3 → F))) =
        Module.finrank (GenericField F 3 n)
          ((colSpan (genericCol F 3 n) A₁ ⊓ colSpan (genericCol F 3 n) A₂ ⊓
            colSpan (genericCol F 3 n) A₃ :
            Submodule (GenericField F 3 n) (Fin 3 → GenericField F 3 n))) := by
      exact hdim
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h1
    have hA2_avoid : a ∉ A₂ ∧ b ∉ A₂ :=
      ⟨Finset.disjoint_left.mp d12 (by simp), Finset.disjoint_left.mp d12 (by simp)⟩
    have hA3_avoid : a ∉ A₃ ∧ b ∉ A₃ :=
      ⟨Finset.disjoint_left.mp d13 (by simp), Finset.disjoint_left.mp d13 (by simp)⟩
    have h23_ne : A₂ ≠ A₃ := fun he => by
      subst he; obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < A₂.card)
      exact Finset.disjoint_left.mp d23 hx hx
    rw [generic_triple_inter_zero F (le_refl 3) hab h2 h3 hA2_avoid.1 hA2_avoid.2
      hA3_avoid.1 hA3_avoid.2 h23_ne] at hdim'
    exact Submodule.finrank_eq_zero.mp hdim'
  · rintro ⟨hmds, hsec⟩ A hA
    rw [hiInf3, hiInf3]
    have hcmp : ∀ (S1 S2 S3 : Finset (Fin n)), S1.card ≤ 3 → S2.card ≤ 3 → S3.card ≤ 3 →
        Module.finrank F ((colSpan g S1 ⊓ colSpan g S2 ⊓ colSpan g S3 : Submodule F (Fin 3 → F))) =
        Module.finrank (GenericField F 3 n)
          ((colSpan (genericCol F 3 n) S1 ⊓ colSpan (genericCol F 3 n) S2 ⊓
            colSpan (genericCol F 3 n) S3 :
            Submodule (GenericField F 3 n) (Fin 3 → GenericField F 3 n))) := by
      intro S1 S2 S3 h1 h2 h3
      -- Case 0: some set is empty
      by_cases hemp : S1 = ∅ ∨ S2 = ∅ ∨ S3 = ∅
      · rcases hemp with rfl | rfl | rfl
        · rw [colSpan_empty, colSpan_empty, bot_inf_eq, bot_inf_eq, bot_inf_eq, bot_inf_eq, finrank_bot, finrank_bot]
        · rw [colSpan_empty, colSpan_empty, inf_bot_eq, bot_inf_eq, inf_bot_eq, bot_inf_eq, finrank_bot, finrank_bot]
        · rw [colSpan_empty, colSpan_empty, inf_bot_eq, inf_bot_eq, finrank_bot, finrank_bot]
      push Not at hemp
      -- Replace any size-3 subset by dropping it from the intersection
      let T : Finset (Finset (Fin n)) := ({S1, S2, S3} : Finset _).filter (fun S => S.card ≤ 2)
      have hiInf_eq : ∀ {L : Type u} [Field L] (h : Fin n → Fin 3 → L), IsMds h →
          colSpan h S1 ⊓ colSpan h S2 ⊓ colSpan h S3 = ⨅ S ∈ T, colSpan h S := by
        intro L _ h hh
        ext x
        simp only [Submodule.mem_inf, Submodule.mem_iInf, T, Finset.mem_filter,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨x1, x2⟩, x3⟩ S ⟨hS, _⟩
          rcases hS with rfl | rfl | rfl <;> assumption
        · intro hall
          have hmem : ∀ S, (S = S1 ∨ S = S2 ∨ S = S3) → S.card ≤ 3 → x ∈ colSpan h S := by
            intro S hS hcard
            by_cases hc2 : S.card ≤ 2
            · exact hall S ⟨hS, hc2⟩
            · have h3eq : S.card = 3 := by omega
              rw [isMds_colSpan_eq_top h hh h3eq]; trivial
          exact ⟨⟨hmem S1 (Or.inl rfl) h1, hmem S2 (Or.inr (Or.inl rfl)) h2⟩,
                 hmem S3 (Or.inr (Or.inr rfl)) h3⟩
      rw [hiInf_eq g hmds, hiInf_eq (genericCol F 3 n) hgen_mds]
      have hT_card : T.card ≤ 3 :=
        (Finset.card_filter_le _ _).trans (by
          calc ({S1, S2, S3} : Finset _).card ≤ ({S2, S3} : Finset _).card + 1 :=
                Finset.card_insert_le _ _
            _ ≤ 2 + 1 := by gcongr; exact Finset.card_le_two
            _ = 3 := rfl)
      have hT_info : ∀ S ∈ T, S.Nonempty ∧ S.card ≤ 2 := fun S hS => by
        obtain ⟨hmem, hle⟩ := Finset.mem_filter.mp hS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        refine ⟨?_, hle⟩
        rcases hmem with rfl | rfl | rfl
        · exact hemp.1
        · exact hemp.2.1
        · exact hemp.2.2
      interval_cases hTc : T.card
      · have hTe := Finset.card_eq_zero.mp hTc
        rw [hTe]
        have hs0 : ∀ {L : Type u} [Field L] (h : Fin n → Fin 3 → L),
            (⨅ S ∈ (∅ : Finset (Finset (Fin n))), colSpan h S) = ⊤ := fun h => by
          ext x; simp
        rw [hs0 g, hs0 (genericCol F 3 n), finrank_top, finrank_top]
        simp [Module.finrank_pi_fintype]
      · obtain ⟨B, hTe⟩ := Finset.card_eq_one.mp hTc
        obtain ⟨_, hBle⟩ := hT_info B (hTe ▸ Finset.mem_singleton_self B)
        rw [hTe]
        have hs1 : ∀ {L : Type u} [Field L] (h : Fin n → Fin 3 → L),
            (⨅ S ∈ ({B} : Finset _), colSpan h S) = colSpan h B := fun h => by
          ext x; simp
        rw [hs1 g, hs1 (genericCol F 3 n)]
        rw [finrank_colSpan_eq_card_of_linearIndependent g
              (isMds_linearIndependent_of_le g hmds hn (by omega : B.card ≤ 3)),
            finrank_colSpan_eq_card_of_linearIndependent (genericCol F 3 n)
              (isMds_linearIndependent_of_le _ hgen_mds hn (by omega : B.card ≤ 3))]
      · obtain ⟨B1, B2, h12, hTe⟩ := Finset.card_eq_two.mp hTc
        obtain ⟨_, hB1⟩ := hT_info B1 (by rw [hTe]; simp)
        obtain ⟨_, hB2⟩ := hT_info B2 (by rw [hTe]; simp)
        rw [hTe]
        have hs2 : ∀ {L : Type u} [Field L] (h : Fin n → Fin 3 → L),
            (⨅ S ∈ ({B1, B2} : Finset _), colSpan h S) = colSpan h B1 ⊓ colSpan h B2 := fun h => by
          ext x; simp
        rw [hs2 g, hs2 (genericCol F 3 n)]
        rw [mds_k3_inter_two_finrank g hmds hn hB1 hB2,
            mds_k3_inter_two_finrank (genericCol F 3 n) hgen_mds hn hB1 hB2]
      · obtain ⟨B1, B2, B3, h12, h13, h23, hTe⟩ := Finset.card_eq_three.mp hTc
        obtain ⟨hn1, hB1⟩ := hT_info B1 (by rw [hTe]; simp)
        obtain ⟨hn2, hB2⟩ := hT_info B2 (by rw [hTe]; simp)
        obtain ⟨hn3, hB3⟩ := hT_info B3 (by rw [hTe]; simp)
        have hrew : ∀ {L : Type u} [Field L] (h : Fin n → Fin 3 → L),
            (⨅ S ∈ ({B1, B2, B3} : Finset _), colSpan h S) =
              colSpan h B1 ⊓ colSpan h B2 ⊓ colSpan h B3 := fun h => by
          ext x; simp [and_assoc]
        rw [hTe, hrew g, hrew (genericCol F 3 n)]
        by_cases hdisj : B1.card = 2 ∧ B2.card = 2 ∧ B3.card = 2 ∧
            Disjoint B1 B2 ∧ Disjoint B1 B3 ∧ Disjoint B2 B3
        · obtain ⟨hc1, hc2, hc3, d12, d13, d23⟩ := hdisj
          rw [hsec B1 B2 B3 hc1 hc2 hc3 d12 d13 d23, finrank_bot]
          obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc1
          have h2a := Finset.disjoint_left.mp d12 (Finset.mem_insert_self a {b})
          have h2b := Finset.disjoint_left.mp d12 (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
          have h3a := Finset.disjoint_left.mp d13 (Finset.mem_insert_self a {b})
          have h3b := Finset.disjoint_left.mp d13 (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
          exact (generic_triple_inter_zero F (le_refl 3) hab hc2 hc3 h2a h2b h3a h3b h23).symm
        · rw [mds_k3_three_distinct_finrank g hmds hn hB1 hB2 hB3 hn1 hn2 hn3 h12 h13 h23 hdisj,
              mds_k3_three_distinct_finrank (genericCol F 3 n) hgen_mds hn
                hB1 hB2 hB3 hn1 hn2 hn3 h12 h13 h23 hdisj]
    exact hcmp (A 0) (A 1) (A 2) (hA 0) (hA 1) (hA 2)

end Lemma1

end InfoTheory.PaperProofs.HigherOrderMds3Bounds
