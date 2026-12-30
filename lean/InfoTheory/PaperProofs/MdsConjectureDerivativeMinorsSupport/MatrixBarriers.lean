import InfoTheory.PaperProofs.MdsConjectureDerivativeMinorsSupport.Prelims
import InfoTheory.PaperProofs.MdsConjectureDerivativeMinorsSupport.Family

/-!
# Sharpness and Nullity Barriers for Chowdhury's Matrices `M_G^{\uparrow e}`
(Theorem 1, Corollary 1, Theorem 2, Table 2, and Appendix A)

This module proves:
- **Theorem 1(1)** (`chowdhuryMatrix_fullRowRank_trivial`): full row rank at `m = r + e` for every
  `k`-dimensional arc;
- **Appendix A & Theorem 1(2)** (`chowdhuryMatrix_interpolation_barrier`): nonzero left-kernel
  vectors for `m ≥ 2r + e`, of full support at `m = 2r + e` (including `∞ ∈ G` via homogeneous
  brackets) or whenever `m ≤ |F|` (or `G` is affine);
- **Theorem 1(3)** (`chowdhuryMatrix_derivMinor_barrier`, `chowdhuryMatrix_derivMinor_fullSupport`):
  nullity lower bound `≥ m - e - 1` (`j = 1`) and `≥ (m - D).choose r` (`j ≠ 1`) for `m < 2r + e`
  and `j ≥ 0`, plus large-field full-support left-kernel vectors (precluding weight-one vectors in
  the column space);
- **Corollary 1** (`fullRowRank_iff_char_two`, `fullRowRank_iff_conditional_fan`);
- **Theorem 2** (`odd_gap_nonempty_iff`, `odd_gap_fixed_field_obstruction`) and exact verification
  of all five rows of Table 2.
-/

namespace InfoTheory.PaperProofs.MdsConjectureDerivativeMinors

open scoped BigOperators

section Theorem1Part1

variable {F : Type*} [Field F]

/-- **Theorem 1(1) (Trivial Endpoint `m = r + e`):**
For every `(r + 1)`-dimensional arc `G` of size `m = r + e` (`r ≥ 1`), `M_G^{\uparrow e}` has
full row rank over `F`. -/
theorem chowdhuryMatrix_fullRowRank_trivial {ι : Type*} [Fintype ι] [LinearOrder ι]
    {r e : ℕ} (hr : 1 ≤ r) (hm : Fintype.card ι = r + e)
    {G : ι → Fin (r + 1) → F} (hArc : IsArc G) :
    HasFullRowRank (chowdhuryMatrix G e) := by
  rw [HasFullRowRank, Submodule.eq_bot_iff]
  intro v hv
  ext B
  let UB : Finset ι := Finset.univ \ B.1
  have hUB_card : UB.card = e := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, B.2]; omega
  have hB_nonempty : B.1.Nonempty := Finset.card_pos.mp (by rw [B.2]; omega)
  rcases hB_nonempty with ⟨b₀, hb₀⟩
  let SB : Finset ι := B.1.erase b₀
  have hSB_card : SB.card = r - 1 := by rw [Finset.card_erase_of_mem hb₀, B.2]
  have hdisj : Disjoint UB SB :=
    Disjoint.mono_right (Finset.erase_subset b₀ B.1) Finset.sdiff_disjoint
  have hcol := mem_leftKernel_iff.mp hv ⟨(UB, SB), ⟨hUB_card, hSB_card, hdisj⟩⟩
  rw [Finset.sum_eq_single B] at hcol
  · have hcond : SB ⊆ B.1 ∧ Disjoint B.1 UB :=
      ⟨Finset.erase_subset b₀ B.1, Finset.disjoint_sdiff⟩
    simp only [chowdhuryMatrix, hcond, and_self, ↓reduceIte] at hcol
    have hprod_ne : (∏ u ∈ UB, Matrix.det (arcMat G u B.1 B.2)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun u hu => ?_
      have huB : u ∉ B.1 := (Finset.mem_sdiff.mp hu).2
      let f : Fin (r + 1) ↪ ι :=
        ⟨Fin.cases u (fun j => B.1.orderEmbOfFin B.2 j), by
          intro i₁ i₂
          refine Fin.cases ?_ ?_ i₁ <;> refine Fin.cases ?_ ?_ i₂
          · intro _; rfl
          · intro j₂ h; simp only [Fin.cases_zero, Fin.cases_succ] at h
            exact absurd (by rw [h]; exact B.1.orderEmbOfFin_mem B.2 j₂) huB
          · intro j₁ h; simp only [Fin.cases_zero, Fin.cases_succ] at h
            exact absurd (by rw [← h]; exact B.1.orderEmbOfFin_mem B.2 j₁) huB
          · intro j₁ j₂ h; simp only [Fin.cases_succ] at h
            exact congr_arg Fin.succ ((B.1.orderEmbOfFin B.2).injective h)⟩
      have hlin : LinearIndependent F (fun j => G (f j)) := hArc f
      let M : Matrix (Fin (r + 1)) (Fin (r + 1)) F := arcMat G u B.1 B.2
      have hkerM : LinearMap.ker M.mulVecLin = ⊥ := by
        rw [LinearMap.ker_eq_bot']
        intro w hw
        ext j
        refine Fintype.linearIndependent_iff.mp hlin w ?_ j
        ext i
        have hi := congr_fun hw i
        have hcol_eq : ∀ j' : Fin (r + 1), M i j' = G (f j') i := by
          intro j'; exact Fin.cases rfl (fun _ => rfl) j'
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, hcol_eq, mul_comm] using hi
      rcases M.mulVecLin.exists_leftInverse_of_injective hkerM with ⟨L, hLM⟩
      let N : Matrix (Fin (r + 1)) (Fin (r + 1)) F := LinearMap.toMatrix' L
      have hNM : N * M = 1 := by
        ext i j
        have h1 := congr_fun (LinearMap.congr_fun hLM (Pi.single j (1 : F))) i
        simp only [LinearMap.comp_apply, LinearMap.id_apply, Matrix.mulVecLin_apply] at h1
        have hL : L (M.mulVec (Pi.single j (1 : F))) i = ∑ k : Fin (r + 1), N i k * M.mulVec (Pi.single j (1 : F)) k :=
          (congr_fun (LinearMap.toMatrix'_mulVec L (M.mulVec (Pi.single j (1 : F)))) i).symm
        rw [hL] at h1
        have hMcol : ∀ k : Fin (r + 1), M.mulVec (Pi.single j (1 : F)) k = M k j := by
          intro k; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
        simp_rw [hMcol] at h1
        simpa [Matrix.mul_apply, Matrix.one_apply, Pi.single_apply, eq_comm] using h1
      intro hdet0
      have hdet := congr_arg Matrix.det hNM
      rw [Matrix.det_mul, hdet0, mul_zero, Matrix.det_one] at hdet
      exact zero_ne_one hdet
    exact (mul_eq_zero.mp hcol).resolve_right hprod_ne
  · intro B' _ hne
    have hnot : ¬ (SB ⊆ B'.1 ∧ Disjoint B'.1 UB) := by
      rintro ⟨_, hdisjB'⟩
      apply hne
      apply Subtype.ext
      apply Finset.eq_of_subset_of_card_le _ (by rw [B'.2, B.2])
      intro x hx
      by_contra hxB
      exact Finset.disjoint_left.mp hdisjB' hx (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxB⟩)
    simp [chowdhuryMatrix, hnot]
  · intro h; exact absurd (Finset.mem_univ B) h

end Theorem1Part1

section Theorem1Part2

variable {F : Type*} [Field F]

/-- Lagrange vanishing identity: for injective `x : ι → F` (`|ι| ≥ 2`) and `deg L ≤ |ι| - 2`,
`∑_{b ∈ ι} L(x_b) / ∏_{y ≠ b} (x_b - x_y) = 0`. -/
lemma lagrange_top_coeff_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hm : 2 ≤ Fintype.card ι) (x : ι → F) (hx : Function.Injective x)
    (L : Polynomial F) (hL : L.natDegree ≤ Fintype.card ι - 2) :
    ∑ b : ι, L.eval (x b) / ∏ y ∈ Finset.univ.erase b, (x b - x y) = 0 := by
  have hinterp := poly_eq_lagrange_sum x hx Finset.univ
    (by rw [Finset.card_univ]; omega : (Finset.univ : Finset ι).card = (Fintype.card ι - 1) + 1)
    L (by omega)
  have hcoeff := congr_arg (Polynomial.lcoeff F (Fintype.card ι - 1)) hinterp
  have hLHS : L.coeff (Fintype.card ι - 1) = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  simp only [Polynomial.lcoeff_apply, map_sum, hLHS] at hcoeff
  symm
  convert hcoeff using 2 with b _
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul]
  have hmonic : (∏ u ∈ Finset.univ.erase b, (Polynomial.X - Polynomial.C (x u))).Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)
  have hdeg : (∏ u ∈ Finset.univ.erase b, (Polynomial.X - Polynomial.C (x u))).natDegree =
      Fintype.card ι - 1 := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
    simp [Finset.card_erase_of_mem (Finset.mem_univ b)]
  have hlead : (∏ u ∈ Finset.univ.erase b, (Polynomial.X - Polynomial.C (x u))).coeff (Fintype.card ι - 1) = 1 := by
    rw [← hdeg]; exact hmonic.leadingCoeff
  rw [hlead, mul_one]

/-- Squaring Vandermonde product upon inserting an element `b ∉ S`:
`V(insert b S)^2 = V(S)^2 * (∏_{s ∈ S} (x b - x s))^2`. -/
lemma vandermondeProd_insert_sq {R : Type*} [CommRing R] {ι : Type*} [LinearOrder ι]
    (x : ι → R) (S : Finset ι) (b : ι) (hb : b ∉ S) :
    vandermondeProd x (insert b S) ^ 2 =
      vandermondeProd x S ^ 2 * (∏ s ∈ S, (x b - x s)) ^ 2 := by
  unfold vandermondeProd
  rw [Finset.prod_insert hb]
  have hfilt_b : (insert b S).filter (fun y => b < y) = S.filter (fun y => b < y) := by
    ext y; simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hyb | hy, hlt⟩
      · subst hyb; exact absurd hlt (lt_irrefl _)
      · exact ⟨hy, hlt⟩
    · rintro ⟨hy, hlt⟩; exact ⟨Or.inr hy, hlt⟩
  rw [hfilt_b]
  have hinner : ∀ s ∈ S,
      (∏ y ∈ (insert b S).filter (fun y => s < y), (x y - x s)) =
        (if s < b then x b - x s else 1) * ∏ y ∈ S.filter (fun y => s < y), (x y - x s) := by
    intro s hs
    by_cases hsb : s < b
    · rw [if_pos hsb]
      have hfilt : (insert b S).filter (fun y => s < y) = insert b (S.filter (fun y => s < y)) := by
        ext y; simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hy, hlt⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hy, hlt⟩
        · rintro (rfl | ⟨hy, hlt⟩)
          · exact ⟨Or.inl rfl, hsb⟩
          · exact ⟨Or.inr hy, hlt⟩
      rw [hfilt, Finset.prod_insert (by simp [hb])]
    · rw [if_neg hsb, one_mul]
      have hfilt : (insert b S).filter (fun y => s < y) = S.filter (fun y => s < y) := by
        ext y; simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hy, hlt⟩
          · exact absurd hlt hsb
          · exact ⟨hy, hlt⟩
        · rintro ⟨hy, hlt⟩; exact ⟨Or.inr hy, hlt⟩
      rw [hfilt]
  rw [Finset.prod_congr rfl hinner, Finset.prod_mul_distrib]
  have hlt_prod : (∏ s ∈ S, if s < b then x b - x s else 1) = ∏ s ∈ S.filter (fun s => s < b), (x b - x s) := by
    rw [← Finset.prod_filter]
  rw [hlt_prod]
  -- Now `(∏_{s > b} (x s - x b))^2 * (∏_{s < b} (x b - x s))^2 = (∏_{s ∈ S} (x b - x s))^2`
  have hpart : S = S.filter (fun s => s < b) ∪ S.filter (fun s => b < s) := by
    ext s
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hs
      have hne : s ≠ b := fun h => hb (h ▸ hs)
      rcases lt_or_gt_of_ne hne with h1 | h2
      · exact Or.inl ⟨hs, h1⟩
      · exact Or.inr ⟨hs, h2⟩
    · rintro (⟨hs, _⟩ | ⟨hs, _⟩) <;> exact hs
  have hdisj : Disjoint (S.filter (fun s => s < b)) (S.filter (fun s => b < s)) := by
    rw [Finset.disjoint_left]
    intro s h1 h2
    exact absurd (lt_trans (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2) (lt_irrefl s)
  have hflip : (∏ s ∈ S.filter (fun s => b < s), (x s - x b)) ^ 2 =
      (∏ s ∈ S.filter (fun s => b < s), (x b - x s)) ^ 2 := by
    rw [← Finset.prod_pow, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun s _ => by ring
  calc
    ((∏ s ∈ S.filter (fun s => b < s), (x s - x b)) *
      ((∏ s ∈ S.filter (fun s => s < b), (x b - x s)) *
        ∏ s ∈ S, ∏ y ∈ S.filter (fun y => s < y), (x y - x s))) ^ 2
        = (∏ s ∈ S, ∏ y ∈ S.filter (fun y => s < y), (x y - x s)) ^ 2 *
            ((∏ s ∈ S.filter (fun s => s < b), (x b - x s)) ^ 2 *
              (∏ s ∈ S.filter (fun s => b < s), (x s - x b)) ^ 2) := by ring
    _ = (∏ s ∈ S, ∏ y ∈ S.filter (fun y => s < y), (x y - x s)) ^ 2 *
          ((∏ s ∈ S.filter (fun s => s < b), (x b - x s)) *
            (∏ s ∈ S.filter (fun s => b < s), (x b - x s))) ^ 2 := by rw [hflip]; ring
    _ = (∏ s ∈ S, ∏ y ∈ S.filter (fun y => s < y), (x y - x s)) ^ 2 *
          (∏ s ∈ S, (x b - x s)) ^ 2 := by
          congr 2; rw [← Finset.prod_union hdisj, ← hpart]

/-- Full-support moment solution for an affine NRS when `m ≥ 2r + e` (Theorem 1(2), affine case). -/
lemma exists_fullSupport_momentKernel_interpolation {ι : Type*} [Fintype ι] [LinearOrder ι]
    {r e : ℕ} (hr : 1 ≤ r) (hm : 2 * r + e ≤ Fintype.card ι)
    (x : ι → F) (hx : Function.Injective x) :
    ∃ f ∈ momentKernel x r e, ∀ B : RowIdx ι r, f B ≠ 0 := by
  let P' : ι → F := fun a => ∏ y ∈ Finset.univ.erase a, (x a - x y)
  have hP'_ne : ∀ a : ι, P' a ≠ 0 := fun a =>
    Finset.prod_ne_zero_iff.mpr fun y hy =>
      sub_ne_zero.mpr (fun hEq => (Finset.mem_erase.mp hy).1 (hx hEq.symm))
  let f : RowIdx ι r → F := fun B => vandermondeProd x B.1 ^ 2 / ∏ a ∈ B.1, P' a
  refine ⟨f, ?_, fun B => div_ne_zero (pow_ne_zero 2 (vandermondeProd_ne_zero hx B.1))
    (Finset.prod_ne_zero_iff.mpr fun a _ => hP'_ne a)⟩
  intro S hS h hh
  let L : Polynomial F := h * ∏ s ∈ S, (Polynomial.X - Polynomial.C (x s)) ^ 2
  have hL_deg : L.natDegree ≤ Fintype.card ι - 2 := by
    have hprod_deg : (∏ s ∈ S, (Polynomial.X - Polynomial.C (x s)) ^ 2).natDegree = 2 * S.card := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun s _ => (Polynomial.monic_X_sub_C _).pow 2)]
      simp [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_comm]
    have hmul := Polynomial.natDegree_mul_le (p := h) (q := ∏ s ∈ S, (Polynomial.X - Polynomial.C (x s)) ^ 2)
    change (h * ∏ s ∈ S, (Polynomial.X - Polynomial.C (x s)) ^ 2).natDegree ≤ Fintype.card ι - 2
    omega
  have hL_eval : ∀ b : ι, L.eval (x b) = h.eval (x b) * (∏ s ∈ S, (x b - x s)) ^ 2 := by
    intro b
    simp [L, Polynomial.eval_mul, Polynomial.eval_prod, Finset.prod_pow]
  have hsum_eq : (∑ b : ι, if hb : b ∉ S then
      f ⟨insert b S, by rw [Finset.card_insert_of_notMem hb, hS]⟩ * h.eval (x b) else 0) =
      (vandermondeProd x S ^ 2 / ∏ s ∈ S, P' s) * ∑ b : ι, L.eval (x b) / P' b := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : b ∉ S
    · simp only [hb, not_false_eq_true, ↓reduceDIte, f, vandermondeProd_insert_sq x S b hb,
        Finset.prod_insert hb, hL_eval b]
      ring
    · have hbS : b ∈ S := not_not.mp hb
      simp only [hb, ↓reduceDIte]
      have h0 : L.eval (x b) = 0 := by
        rw [hL_eval b, Finset.prod_eq_zero hbS (sub_self (x b)), zero_pow (by norm_num), mul_zero]
      rw [h0, zero_div, mul_zero]
  rw [hsum_eq, lagrange_top_coeff_zero (by omega) x hx L hL_deg, mul_zero]

/-- Homogeneous Vandermonde product `Vtilde(B) = ∏_{x < y in B} [pt x, pt y]`. -/
def homogVandermondeProd {R : Type*} [CommRing R] {ι : Type*} [LinearOrder ι]
    (pt : ι → R × R) (B : Finset ι) : R :=
  ∏ x ∈ B, ∏ y ∈ B.filter (fun y => x < y), homogBracket (pt x) (pt y)

lemma det_arcMat_homog {ι : Type*} [LinearOrder ι] {r : ℕ}
    (pt : ι → F × F) (u : ι) (B : Finset ι) (hB : B.card = r) :
    Matrix.det (arcMat (fun a => nrcVec r (pt a)) u B hB) =
      homogVandermondeProd pt B * ∏ b ∈ B, homogBracket (pt u) (pt b) := by
  let p : Fin (r + 1) → F × F := Fin.cases (pt u) (fun j => pt (B.orderEmbOfFin hB j))
  have hmat : arcMat (fun a => nrcVec r (pt a)) u B hB =
      Matrix.of fun i j => nrcVec r (p j) i := by
    ext i j
    refine Fin.cases ?_ ?_ j <;> simp [arcMat, p]
  rw [hmat, det_nrcVec_eq_prod_homogBracket, Fin.prod_univ_succ]
  have hfirst : (∏ j ∈ Finset.Ioi (0 : Fin (r + 1)), homogBracket (p 0) (p j)) =
      ∏ b ∈ B, homogBracket (pt u) (pt b) := by
    have hIoi : Finset.Ioi (0 : Fin (r + 1)) = Finset.univ.map (Fin.succEmb r) := by
      ext j
      simp only [Finset.mem_Ioi, Finset.mem_map, Finset.mem_univ, true_and, Fin.coe_succEmb]
      constructor
      · intro hj; exact ⟨j.pred (ne_of_gt hj), Fin.succ_pred _ _⟩
      · rintro ⟨j', rfl⟩; exact Fin.succ_pos j'
    rw [hIoi, Finset.prod_map]
    simp only [Fin.coe_succEmb, p, Fin.cases_zero, Fin.cases_succ]
    let e := B.orderEmbOfFin hB
    have hB_eq : B = Finset.univ.map e.toEmbedding := by
      ext y
      simp only [Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
      constructor
      · intro hy; exact ⟨(B.orderIsoOfFin hB).symm ⟨y, hy⟩, by simp [e, Finset.orderEmbOfFin]⟩
      · rintro ⟨j, rfl⟩; exact B.orderEmbOfFin_mem hB j
    conv_rhs => rw [hB_eq, Finset.prod_map]
    rfl
  have hrest : (∏ i : Fin r, ∏ j ∈ Finset.Ioi i.succ, homogBracket (p i.succ) (p j)) =
      homogVandermondeProd pt B := by
    unfold homogVandermondeProd
    let e := B.orderEmbOfFin hB
    have hB_eq : B = Finset.univ.map e.toEmbedding := by
      ext y
      simp only [Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
      constructor
      · intro hy; exact ⟨(B.orderIsoOfFin hB).symm ⟨y, hy⟩, by simp [e, Finset.orderEmbOfFin]⟩
      · rintro ⟨j, rfl⟩; exact B.orderEmbOfFin_mem hB j
    conv_rhs => rw [hB_eq, Finset.prod_map]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [RelEmbedding.coe_toEmbedding]
    have hIoi : Finset.Ioi i.succ = (Finset.Ioi i).map (Fin.succEmb r) := by
      ext j
      simp only [Finset.mem_Ioi, Finset.mem_map, Fin.coe_succEmb]
      constructor
      · intro hj
        have hpos : j ≠ 0 := ne_of_gt (lt_trans (Fin.succ_pos i) hj)
        refine ⟨j.pred hpos, ?_, Fin.succ_pred j hpos⟩
        rw [← Fin.succ_lt_succ_iff, Fin.succ_pred]; exact hj
      · rintro ⟨j', hj', rfl⟩; exact Fin.succ_lt_succ_iff.mpr hj'
    have hfilt : (Finset.univ.map e.toEmbedding).filter (fun y => e i < y) =
        (Finset.Ioi i).map e.toEmbedding := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
        RelEmbedding.coe_toEmbedding, Finset.mem_Ioi]
      constructor
      · rintro ⟨⟨j, rfl⟩, hij⟩; exact ⟨j, e.lt_iff_lt.mp hij, rfl⟩
      · rintro ⟨j, hij, rfl⟩; exact ⟨⟨j, rfl⟩, e.lt_iff_lt.mpr hij⟩
    rw [hIoi, Finset.prod_map, hfilt, Finset.prod_map]
    rfl
  rw [hfirst, hrest, mul_comm]

lemma homogVandermondeProd_insert_sq {R : Type*} [CommRing R] {ι : Type*} [LinearOrder ι]
    (pt : ι → R × R) (S : Finset ι) (b : ι) (hb : b ∉ S) :
    homogVandermondeProd pt (insert b S) ^ 2 =
      homogVandermondeProd pt S ^ 2 * (∏ s ∈ S, homogBracket (pt s) (pt b)) ^ 2 := by
  unfold homogVandermondeProd
  rw [Finset.prod_insert hb]
  have hfilt_b : (insert b S).filter (fun y => b < y) = S.filter (fun y => b < y) := by
    ext y; simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hyb | hy, hlt⟩
      · subst hyb; exact absurd hlt (lt_irrefl _)
      · exact ⟨hy, hlt⟩
    · rintro ⟨hy, hlt⟩; exact ⟨Or.inr hy, hlt⟩
  rw [hfilt_b]
  have hinner : ∀ s ∈ S,
      (∏ y ∈ (insert b S).filter (fun y => s < y), homogBracket (pt s) (pt y)) =
        (if s < b then homogBracket (pt s) (pt b) else 1) *
          ∏ y ∈ S.filter (fun y => s < y), homogBracket (pt s) (pt y) := by
    intro s hs
    by_cases hsb : s < b
    · rw [if_pos hsb]
      have hfilt : (insert b S).filter (fun y => s < y) = insert b (S.filter (fun y => s < y)) := by
        ext y; simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hy, hlt⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hy, hlt⟩
        · rintro (rfl | ⟨hy, hlt⟩)
          · exact ⟨Or.inl rfl, hsb⟩
          · exact ⟨Or.inr hy, hlt⟩
      rw [hfilt, Finset.prod_insert (by simp [hb])]
    · rw [if_neg hsb, one_mul]
      have hfilt : (insert b S).filter (fun y => s < y) = S.filter (fun y => s < y) := by
        ext y; simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hy, hlt⟩
          · exact absurd hlt hsb
          · exact ⟨hy, hlt⟩
        · rintro ⟨hy, hlt⟩; exact ⟨Or.inr hy, hlt⟩
      rw [hfilt]
  rw [Finset.prod_congr rfl hinner, Finset.prod_mul_distrib]
  have hlt_prod : (∏ s ∈ S, if s < b then homogBracket (pt s) (pt b) else 1) =
      ∏ s ∈ S.filter (fun s => s < b), homogBracket (pt s) (pt b) := by
    rw [← Finset.prod_filter]
  rw [hlt_prod]
  have hpart : S = S.filter (fun s => s < b) ∪ S.filter (fun s => b < s) := by
    ext s; simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hs
      have hne : s ≠ b := by rintro rfl; exact hb hs
      rcases lt_or_gt_of_ne hne with h1 | h2
      · exact Or.inl ⟨hs, h1⟩
      · exact Or.inr ⟨hs, h2⟩
    · rintro (⟨hs, _⟩ | ⟨hs, _⟩) <;> exact hs
  have hdisj : Disjoint (S.filter (fun s => s < b)) (S.filter (fun s => b < s)) := by
    rw [Finset.disjoint_left]; intro s h1 h2
    exact absurd (lt_trans (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2) (lt_irrefl s)
  have hflip : (∏ s ∈ S.filter (fun s => b < s), homogBracket (pt b) (pt s)) ^ 2 =
      (∏ s ∈ S.filter (fun s => b < s), homogBracket (pt s) (pt b)) ^ 2 := by
    rw [← Finset.prod_pow, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun s _ => by rw [homogBracket_antisymm]; ring
  calc
    ((∏ s ∈ S.filter (fun s => b < s), homogBracket (pt b) (pt s)) *
      ((∏ s ∈ S.filter (fun s => s < b), homogBracket (pt s) (pt b)) *
        ∏ s ∈ S, ∏ y ∈ S.filter (fun y => s < y), homogBracket (pt s) (pt y))) ^ 2
        = (∏ s ∈ S, ∏ y ∈ S.filter (fun y => s < y), homogBracket (pt s) (pt y)) ^ 2 *
            ((∏ s ∈ S.filter (fun s => s < b), homogBracket (pt s) (pt b)) ^ 2 *
              (∏ s ∈ S.filter (fun s => b < s), homogBracket (pt b) (pt s)) ^ 2) := by ring
    _ = (∏ s ∈ S, ∏ y ∈ S.filter (fun y => s < y), homogBracket (pt s) (pt y)) ^ 2 *
          ((∏ s ∈ S.filter (fun s => s < b), homogBracket (pt s) (pt b)) *
            (∏ s ∈ S.filter (fun s => b < s), homogBracket (pt s) (pt b))) ^ 2 := by rw [hflip]; ring
    _ = (∏ s ∈ S, ∏ y ∈ S.filter (fun y => s < y), homogBracket (pt s) (pt y)) ^ 2 *
          (∏ s ∈ S, homogBracket (pt s) (pt b)) ^ 2 := by
          congr 2; rw [← Finset.prod_union hdisj, ← hpart]

/-- **Appendix A (Homogeneous Full-Support Kernel at `m = 2r + e`):**
For any `m = 2r + e` distinct projective points `pt : ι → F × F` (including `∞`), the homogeneous
Lagrange weights `λ_B = Vtilde(B)^2 / (Vtilde(B)^e * ∏_{x ∈ B} P'tilde(x))` form a full-support
left-kernel vector of `M_G^{\uparrow e}` over `F`. -/
theorem exists_fullSupport_homog_eq {ι : Type*} [Fintype ι] [LinearOrder ι]
    {r e : ℕ} (hr : 1 ≤ r) (hm : Fintype.card ι = 2 * r + e)
    (pt : ι → F × F) (hdist : ∀ a b : ι, a ≠ b → homogBracket (pt a) (pt b) ≠ 0) :
    HasFullSupportLeftKernel (chowdhuryMatrix (fun a => nrcVec r (pt a)) e) := by
  let P' : ι → F := fun a => ∏ y ∈ Finset.univ.erase a, homogBracket (pt y) (pt a)
  have hP'_ne : ∀ a : ι, P' a ≠ 0 := fun a =>
    Finset.prod_ne_zero_iff.mpr fun y hy => hdist y a (Finset.mem_erase.mp hy).1
  have hV_ne : ∀ B : Finset ι, homogVandermondeProd pt B ≠ 0 := fun B =>
    Finset.prod_ne_zero_iff.mpr fun x _ => Finset.prod_ne_zero_iff.mpr fun y hy =>
      hdist x y (ne_of_lt (Finset.mem_filter.mp hy).2)
  let v : RowIdx ι r → F := fun B =>
    homogVandermondeProd pt B.1 ^ 2 / (homogVandermondeProd pt B.1 ^ e * ∏ a ∈ B.1, P' a)
  refine ⟨v, ?_, fun B => div_ne_zero (pow_ne_zero 2 (hV_ne B.1))
    (mul_ne_zero (pow_ne_zero e (hV_ne B.1)) (Finset.prod_ne_zero_iff.mpr fun a _ => hP'_ne a))⟩
  rw [mem_leftKernel_iff]
  rintro ⟨⟨U, S⟩, ⟨hU, hS, hdisj⟩⟩
  dsimp only at hU hS hdisj
  have hS' : S.card + 1 = r := by omega
  have hfilt : ∑ B : RowIdx ι r, v B * chowdhuryMatrix (fun a => nrcVec r (pt a)) e B ⟨(U, S), ⟨hU, hS, hdisj⟩⟩ =
      ∑ B ∈ Finset.univ.filter (fun B : RowIdx ι r => S ⊆ B.1),
        v B * chowdhuryMatrix (fun a => nrcVec r (pt a)) e B ⟨(U, S), ⟨hU, hS, hdisj⟩⟩ := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun B _ hnot => by
      have hnotS : ¬ S ⊆ B.1 := by simpa using hnot
      simp [chowdhuryMatrix, hnotS]
  rw [hfilt, sum_rowIdx_supset S hS']
  -- Factor out `C_{U, S}` leaving `∑ b : ι, ((∏ u ∈ U, [u, b]) * (∏ s ∈ S, [s, b])^2) / P' b`
  let CUS : F := homogVandermondeProd pt S ^ 2 * (∏ u ∈ U, ∏ s ∈ S, homogBracket (pt u) (pt s)) /
    ∏ s ∈ S, P' s
  have hsum_eq : (∑ b : ι, if hb : b ∉ S then
      v ⟨insert b S, by rw [Finset.card_insert_of_notMem hb, hS']⟩ *
        chowdhuryMatrix (fun a => nrcVec r (pt a)) e ⟨insert b S, by rw [Finset.card_insert_of_notMem hb, hS']⟩
          ⟨(U, S), ⟨hU, hS, hdisj⟩⟩
      else 0) =
      CUS * ∑ b : ι, ((∏ u ∈ U, homogBracket (pt u) (pt b)) *
        (∏ s ∈ S, homogBracket (pt s) (pt b)) ^ 2) / P' b := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : b ∉ S
    · simp only [hb, not_false_eq_true, ↓reduceDIte, chowdhuryMatrix, Finset.subset_insert, true_and]
      by_cases hdisjB : Disjoint (insert b S) U
      · simp only [hdisjB, ↓reduceIte]
        have hprod : (∏ u ∈ U, Matrix.det (arcMat (fun a => nrcVec r (pt a)) u (insert b S)
            (by rw [Finset.card_insert_of_notMem hb, hS']))) =
            homogVandermondeProd pt (insert b S) ^ e *
              (∏ u ∈ U, ∏ s ∈ S, homogBracket (pt u) (pt s)) *
              (∏ u ∈ U, homogBracket (pt u) (pt b)) := by
          calc
            (∏ u ∈ U, Matrix.det (arcMat (fun a => nrcVec r (pt a)) u (insert b S) _))
                = ∏ u ∈ U, (homogVandermondeProd pt (insert b S) *
                    ∏ x ∈ insert b S, homogBracket (pt u) (pt x)) := by
                  refine Finset.prod_congr rfl fun u _ => det_arcMat_homog pt u (insert b S) _
            _ = (∏ _u ∈ U, homogVandermondeProd pt (insert b S)) *
                  ∏ u ∈ U, (homogBracket (pt u) (pt b) * ∏ s ∈ S, homogBracket (pt u) (pt s)) := by
                  rw [Finset.prod_mul_distrib]
                  congr 1; refine Finset.prod_congr rfl fun u _ => Finset.prod_insert hb
            _ = _ := by
                  rw [Finset.prod_const, hU, Finset.prod_mul_distrib]; ring
        rw [hprod]
        simp only [v, CUS, homogVandermondeProd_insert_sq pt S b hb, Finset.prod_insert hb]
        have hVe : homogVandermondeProd pt (insert b S) ^ e ≠ 0 := pow_ne_zero e (hV_ne _)
        have hPS : (∏ s ∈ S, P' s) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s _ => hP'_ne s
        field_simp [hVe, hPS, hP'_ne b]
      · simp only [hdisjB, ↓reduceIte]
        have hbU : b ∈ U := by
          by_contra hbU
          apply hdisjB
          rw [Finset.disjoint_insert_left]
          exact ⟨hbU, hdisj.symm⟩
        rw [mul_zero, Finset.prod_eq_zero hbU (homogBracket_self (pt b)), zero_mul, zero_div, mul_zero]
    · simp only [hb, ↓reduceDIte]
      have hbS : b ∈ S := not_not.mp hb
      symm
      rw [Finset.prod_eq_zero hbS (homogBracket_self (pt b)), zero_pow (by norm_num),
          mul_zero, zero_div, mul_zero]
  rw [hsum_eq]
  -- Prove the homogeneous sum is 0 by lifting to the infinite extension `K = RatFunc F`
  classical
  haveI : Infinite (RatFunc F) :=
    Infinite.of_injective (algebraMap (Polynomial F) (RatFunc F))
      (IsFractionRing.injective (Polynomial F) (RatFunc F))
  let φ : F →+* RatFunc F := algebraMap F (RatFunc F)
  have hsum0 : ∑ b : ι, ((∏ u ∈ U, homogBracket (pt u) (pt b)) *
      (∏ s ∈ S, homogBracket (pt s) (pt b)) ^ 2) / P' b = 0 := by
    apply φ.injective
    rw [map_zero]
    let ptK : ι → RatFunc F × RatFunc F := fun a => (φ (pt a).1, φ (pt a).2)
    have hdistK : ∀ a b : ι, a ≠ b → homogBracket (ptK a) (ptK b) ≠ 0 := by
      intro a b hab
      have : homogBracket (ptK a) (ptK b) = φ (homogBracket (pt a) (pt b)) := by
        simp [ptK, homogBracket, map_sub, map_mul]
      rw [this]
      exact (map_ne_zero φ).mpr (hdist a b hab)
    -- Find `z ∈ RatFunc F` avoiding `{(ptK a).2 / (ptK a).1 | (ptK a).1 ≠ 0}` so `c_a := z s_a - t_a ≠ 0`
    -- (or if all `(ptK a).1 ≠ 0`, just use `c_a = (ptK a).1` and `x'_a = (ptK a).2 / (ptK a).1`)
    have hex_aff : ∃ (c : ι → RatFunc F) (x' : ι → RatFunc F),
        (∀ a, c a ≠ 0) ∧ Function.Injective x' ∧
        ∀ a b : ι, homogBracket (ptK a) (ptK b) = c a * c b * (x' b - x' a) := by
      -- Since `RatFunc F` is infinite, pick `z : RatFunc F` with `∀ a, z * (ptK a).1 - (ptK a).2 ≠ 0`
      -- Wait: if `(ptK a).1 = 0`, then `(ptK a).2 ≠ 0` (since `|ι| ≥ 2`), so `z * 0 - (ptK a).2 ≠ 0` automatically!
      let bad : Finset (RatFunc F) := Finset.univ.image (fun a => (ptK a).2 / (ptK a).1)
      have hex_z : ∃ z : RatFunc F, z ∉ bad := Infinite.exists_notMem_finset bad
      rcases hex_z with ⟨z, hz⟩
      let c : ι → RatFunc F := fun a => z * (ptK a).1 - (ptK a).2
      let x' : ι → RatFunc F := fun a => (ptK a).1 / c a
      have hc_ne : ∀ a : ι, c a ≠ 0 := by
        intro a h0
        by_cases hs : (ptK a).1 = 0
        · have ht : (ptK a).2 ≠ 0 := by
            have hex_b : ∃ b : ι, b ≠ a := by
              by_contra h; push_neg at h
              have : Fintype.card ι ≤ 1 := Fintype.card_le_one_iff.mpr fun x y => by rw [h x, h y]
              omega
            rcases hex_b with ⟨b, hb⟩
            intro ht0
            exact hdistK a b hb.symm (by simp [homogBracket, hs, ht0])
          simp [c, hs, ht] at h0
        · apply hz
          refine Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ?_⟩
          have h1 : z * (ptK a).1 = (ptK a).2 := sub_eq_zero.mp h0
          exact ((eq_div_iff hs).mpr h1).symm
      have hbr : ∀ a b : ι, homogBracket (ptK a) (ptK b) = c a * c b * (x' b - x' a) := by
        intro a b
        have h1 : c a * c b * (x' b - x' a) = c a * (ptK b).1 - c b * (ptK a).1 := by
          simp only [x']; field_simp [hc_ne a, hc_ne b]
        rw [h1]
        simp only [c, homogBracket]; ring
      have hx'_inj : Function.Injective x' := by
        intro a b hEq
        by_contra hne
        have h0 : homogBracket (ptK a) (ptK b) = 0 := by rw [hbr a b, hEq, sub_self, mul_zero]
        exact hdistK a b hne h0
      exact ⟨c, x', hc_ne, hx'_inj, hbr⟩
    rcases hex_aff with ⟨c, x', hc_ne, hx'_inj, hbr⟩
    -- Substitute `homogBracket (ptK a) (ptK b) = c a * c b * (x' b - x' a)` into the mapped sum
    have hmap_sum : φ (∑ b : ι, ((∏ u ∈ U, homogBracket (pt u) (pt b)) *
        (∏ s ∈ S, homogBracket (pt s) (pt b)) ^ 2) / P' b) =
        ((∏ u ∈ U, c u) * (∏ s ∈ S, c s) ^ 2 / ∏ y : ι, c y) *
          ∑ b : ι, ((∏ u ∈ U, (x' b - x' u)) * (∏ s ∈ S, (x' b - x' s)) ^ 2) /
            ∏ y ∈ Finset.univ.erase b, (x' b - x' y) := by
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hnum : φ ((∏ u ∈ U, homogBracket (pt u) (pt b)) *
          (∏ s ∈ S, homogBracket (pt s) (pt b)) ^ 2) =
          (c b ^ (e + 2 * (r - 1)) * (∏ u ∈ U, c u) * (∏ s ∈ S, c s) ^ 2) *
            ((∏ u ∈ U, (x' b - x' u)) * (∏ s ∈ S, (x' b - x' s)) ^ 2) := by
        simp only [map_mul, map_pow, map_prod]
        have h1 : (∏ u ∈ U, φ (homogBracket (pt u) (pt b))) =
            (∏ u ∈ U, c u) * c b ^ e * ∏ u ∈ U, (x' b - x' u) := by
          calc
            (∏ u ∈ U, φ (homogBracket (pt u) (pt b)))
                = ∏ u ∈ U, (c u * c b * (x' b - x' u)) := by
                  refine Finset.prod_congr rfl fun u _ => by
                    simpa [ptK, homogBracket, map_sub, map_mul] using hbr u b
            _ = (∏ u ∈ U, c u) * (∏ _u ∈ U, c b) * ∏ u ∈ U, (x' b - x' u) := by
                  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
            _ = _ := by rw [Finset.prod_const, hU]
        have h2 : (∏ s ∈ S, φ (homogBracket (pt s) (pt b))) =
            (∏ s ∈ S, c s) * c b ^ (r - 1) * ∏ s ∈ S, (x' b - x' s) := by
          calc
            (∏ s ∈ S, φ (homogBracket (pt s) (pt b)))
                = ∏ s ∈ S, (c s * c b * (x' b - x' s)) := by
                  refine Finset.prod_congr rfl fun s _ => by
                    simpa [ptK, homogBracket, map_sub, map_mul] using hbr s b
            _ = (∏ s ∈ S, c s) * (∏ _s ∈ S, c b) * ∏ s ∈ S, (x' b - x' s) := by
                  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
            _ = _ := by rw [Finset.prod_const, hS]
        rw [h1, h2]
        have hexp : c b ^ (e + 2 * (r - 1)) = c b ^ e * (c b ^ (r - 1)) ^ 2 := by
          rw [pow_add, ← pow_mul, mul_comm (r - 1) 2]
        rw [hexp]; ring
      have hden : φ (P' b) =
          (c b ^ (e + 2 * (r - 1)) * ∏ y : ι, c y) * ∏ y ∈ Finset.univ.erase b, (x' b - x' y) := by
        simp only [P', map_prod]
        calc
          (∏ y ∈ Finset.univ.erase b, φ (homogBracket (pt y) (pt b)))
              = ∏ y ∈ Finset.univ.erase b, (c y * c b * (x' b - x' y)) := by
                refine Finset.prod_congr rfl fun y _ => by
                  simpa [ptK, homogBracket, map_sub, map_mul] using hbr y b
          _ = (∏ y ∈ Finset.univ.erase b, c y) * c b ^ (Fintype.card ι - 1) *
                ∏ y ∈ Finset.univ.erase b, (x' b - x' y) := by
                rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
                    Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ]
          _ = (c b ^ (e + 2 * (r - 1)) * (c b * ∏ y ∈ Finset.univ.erase b, c y)) *
                ∏ y ∈ Finset.univ.erase b, (x' b - x' y) := by
                have hexp : Fintype.card ι - 1 = (e + 2 * (r - 1)) + 1 := by omega
                rw [hexp, pow_succ]; ring
          _ = (c b ^ (e + 2 * (r - 1)) * ∏ y : ι, c y) * ∏ y ∈ Finset.univ.erase b, (x' b - x' y) := by
                rw [Finset.mul_prod_erase Finset.univ c (Finset.mem_univ b)]
      rw [map_div₀, hnum, hden]
      have hcb : c b ^ (e + 2 * (r - 1)) ≠ 0 := pow_ne_zero _ (hc_ne b)
      have hcy : (∏ y : ι, c y) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun y _ => hc_ne y
      have hP'x : (∏ y ∈ Finset.univ.erase b, (x' b - x' y)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun y hy =>
          sub_ne_zero.mpr (fun hEq => (Finset.mem_erase.mp hy).1 (hx'_inj hEq.symm))
      field_simp [hcb, hcy, hP'x]
    rw [hmap_sum]
    let L : Polynomial (RatFunc F) :=
      (∏ u ∈ U, (Polynomial.X - Polynomial.C (x' u))) *
        ∏ s ∈ S, (Polynomial.X - Polynomial.C (x' s)) ^ 2
    have hL_deg : L.natDegree ≤ Fintype.card ι - 2 := by
      have h1 : (∏ u ∈ U, (Polynomial.X - Polynomial.C (x' u))).natDegree = e := by
        rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
        simp [hU]
      have h2 : (∏ s ∈ S, (Polynomial.X - Polynomial.C (x' s)) ^ 2).natDegree = 2 * (r - 1) := by
        rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => (Polynomial.monic_X_sub_C _).pow 2)]
        simp [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, hS]; ring
      have hmul := Polynomial.natDegree_mul_le (p := ∏ u ∈ U, (Polynomial.X - Polynomial.C (x' u)))
        (q := ∏ s ∈ S, (Polynomial.X - Polynomial.C (x' s)) ^ 2)
      change ((∏ u ∈ U, (Polynomial.X - Polynomial.C (x' u))) *
        ∏ s ∈ S, (Polynomial.X - Polynomial.C (x' s)) ^ 2).natDegree ≤ Fintype.card ι - 2
      omega
    have hL_eval : ∀ b : ι, L.eval (x' b) =
        (∏ u ∈ U, (x' b - x' u)) * (∏ s ∈ S, (x' b - x' s)) ^ 2 := by
      intro b; simp [L, Polynomial.eval_mul, Polynomial.eval_prod, Finset.prod_pow]
    have hlag := lagrange_top_coeff_zero (by omega) x' hx'_inj L hL_deg
    simp_rw [hL_eval] at hlag
    rw [hlag, mul_zero]
  rw [hsum0, mul_zero]

/-- **Theorem 1(2) (Interpolation Regime `m ≥ 2r + e`):**
For every `m`-point NRS `G` with `m ≥ 2r + e` (`r ≥ 1`):
- (a) `M_G^{\uparrow e}` has a nonzero left-kernel vector over `F` (`1 ≤ leftNullity`);
- (b) If `m = 2r + e` or `m ≤ Cardinal.mk F` (or `G` is affine), `M_G^{\uparrow e}` has a
  full-support left-kernel vector over `F`. -/
theorem chowdhuryMatrix_interpolation_barrier {ι : Type*} [Fintype ι] [LinearOrder ι]
    {r e : ℕ} (hr : 1 ≤ r) (hm : 2 * r + e ≤ Fintype.card ι)
    {G : ι → Fin (r + 1) → F} (hNRS : IsNRS r G) :
    (1 ≤ leftNullity (chowdhuryMatrix G e)) ∧
    ((Fintype.card ι = 2 * r + e ∨ (Fintype.card ι : Cardinal) ≤ Cardinal.mk F ∨ IsAffineNRS r G) →
      HasFullSupportLeftKernel (chowdhuryMatrix G e)) := by
  have hfs_of_affine : IsAffineNRS r G → HasFullSupportLeftKernel (chowdhuryMatrix G e) := by
    rintro ⟨x, hx, hlin⟩
    rw [← linearEquiv_preserves_fullSupport (e := e) hlin]
    rw [momentReductionEquiv_fullSupport_iff hr (by omega) (by omega) x hx]
    exact exists_fullSupport_momentKernel_interpolation hr hm x hx
  have hfs_cond : (Fintype.card ι = 2 * r + e ∨ (Fintype.card ι : Cardinal) ≤ Cardinal.mk F ∨ IsAffineNRS r G) →
      HasFullSupportLeftKernel (chowdhuryMatrix G e) := by
    rintro (heq | hcard | haff)
    · rcases hNRS with ⟨pt, hdist, hlin⟩
      rw [← linearEquiv_preserves_fullSupport (e := e) hlin]
      exact exists_fullSupport_homog_eq hr heq pt hdist
    · exact hfs_of_affine (pgl2_to_affine_nrs hNRS (by omega) hcard)
    · exact hfs_of_affine haff
  refine ⟨?_, hfs_cond⟩
  -- For `1 ≤ leftNullity`, pass to `RatFunc F` (infinite field), where full support holds!
  haveI : Infinite (RatFunc F) :=
    Infinite.of_injective (algebraMap (Polynomial F) (RatFunc F))
      (IsFractionRing.injective (Polynomial F) (RatFunc F))
  let φ : F →+* RatFunc F := algebraMap F (RatFunc F)
  rw [← fieldExtension_preserves_leftNullity φ (chowdhuryMatrix G e), chowdhuryMatrix_map]
  have hNRS_K : IsNRS r (fun a i => φ (G a i)) := isNRS_map φ hNRS
  have hcard_K : (Fintype.card ι : Cardinal) ≤ Cardinal.mk (RatFunc F) :=
    le_of_lt (Cardinal.natCast_lt_aleph0.trans_le (Cardinal.aleph0_le_mk (RatFunc F)))
  have haff_K : IsAffineNRS r (fun a i => φ (G a i)) := pgl2_to_affine_nrs hNRS_K (by omega) hcard_K
  rcases haff_K with ⟨xK, hxK, hlinK⟩
  rw [← linearEquiv_preserves_leftNullity (e := e) hlinK]
  have hfsK : HasFullSupportLeftKernel (chowdhuryMatrix (fun a => affineNrcVec r (xK a)) e) := by
    rw [momentReductionEquiv_fullSupport_iff hr (by omega) (by omega) xK hxK]
    exact exists_fullSupport_momentKernel_interpolation hr hm xK hxK
  rcases hfsK with ⟨v, hv, hsupp⟩
  have hrow_ne : Nonempty (RowIdx ι r) := by
    rcases Finset.exists_subset_card_eq (by rw [Finset.card_univ]; omega : r ≤ (Finset.univ : Finset ι).card) with
      ⟨B, _, hB⟩
    exact ⟨⟨B, hB⟩⟩
  have hv_ne : (⟨v, hv⟩ : leftKernel (chowdhuryMatrix (fun a => affineNrcVec r (xK a)) e)) ≠ 0 := by
    intro h0
    rcases hrow_ne with ⟨B₀⟩
    exact hsupp B₀ (congr_fun (congr_arg Subtype.val h0) B₀)
  by_contra hlt
  have h0 : leftNullity (chowdhuryMatrix (fun a => affineNrcVec r (xK a)) e) = 0 := by omega
  have hbot : leftKernel (chowdhuryMatrix (fun a => affineNrcVec r (xK a)) e) = ⊥ :=
    (hasFullRowRank_iff_leftNullity_eq_zero _).mpr h0
  exact hv_ne (Subtype.ext (by rwa [hbot, Submodule.mem_bot] at hv))

end Theorem1Part2

section Theorem1Part3AndCor1

variable {F : Type*} [Field F]

/-- **Theorem 1(3a) (Derivative-Minor Nullity Barrier):**
For every `m`-point NRS `G` in `F^{r+1}` (`r ≥ 1`, `char F = p > 0`) with
`r + D ≤ m < 2r + e` and `j := m - r - D`,
`leftNullity (M_G^{\uparrow e}) ≥ if j = 1 then m - e - 1 else (m - D).choose r`. -/
theorem chowdhuryMatrix_derivMinor_barrier (p : ℕ) [Fact (Nat.Prime p)] [CharP F p]
    {ι : Type*} [Fintype ι] [LinearOrder ι]
    {r e : ℕ} (hr : 1 ≤ r) (he : e ≤ Fintype.card ι - r)
    (hm_lo : r + derivDim p e ≤ Fintype.card ι) (hm_hi : Fintype.card ι < 2 * r + e)
    {G : ι → Fin (r + 1) → F} (hNRS : IsNRS r G) :
    (if Fintype.card ι - r - derivDim p e = 1 then Fintype.card ι - e - 1
     else (Fintype.card ι - derivDim p e).choose r) ≤
      leftNullity (chowdhuryMatrix G e) := by
  classical
  have hp2 : 2 ≤ p := Nat.Prime.two_le Fact.out
  have hD_pos : 1 ≤ derivDim p e := Nat.mul_pos (by omega) (Nat.succ_pos e)
  haveI : Infinite (RatFunc F) :=
    Infinite.of_injective (algebraMap (Polynomial F) (RatFunc F))
      (IsFractionRing.injective (Polynomial F) (RatFunc F))
  let φ : F →+* RatFunc F := algebraMap F (RatFunc F)
  haveI : CharP (RatFunc F) p := charP_of_injective_ringHom φ.injective p
  rw [← fieldExtension_preserves_leftNullity φ (chowdhuryMatrix G e), chowdhuryMatrix_map]
  have hNRS_K : IsNRS r (fun a i => φ (G a i)) := isNRS_map φ hNRS
  have hcard_K : (Fintype.card ι : Cardinal) ≤ Cardinal.mk (RatFunc F) :=
    le_of_lt (Cardinal.natCast_lt_aleph0.trans_le (Cardinal.aleph0_le_mk (RatFunc F)))
  have haff_K : IsAffineNRS r (fun a i => φ (G a i)) := pgl2_to_affine_nrs hNRS_K (by omega) hcard_K
  rcases haff_K with ⟨x, hx, hlin⟩
  rw [← linearEquiv_preserves_leftNullity (e := e) hlin]
  unfold leftNullity
  rw [(momentReductionEquiv hr (by omega) he x hx).finrank_eq]
  -- Check `p = 2 ∨ r ≥ e + 1` and `p = 2 ∨ m ≥ D + e` from `r + D ≤ m < 2r + e`
  have hcond_r : p = 2 ∨ e + 1 ≤ r := by
    by_cases hp : p = 2
    · exact Or.inl hp
    · right
      have hp3 : 3 ≤ p := by omega
      have hD : 2 * (e + 1) ≤ derivDim p e := Nat.mul_le_mul_right (e + 1) (by omega)
      omega
  have hcond_m : p = 2 ∨ derivDim p e + e ≤ Fintype.card ι := by
    rcases hcond_r with h2 | hr'
    · exact Or.inl h2
    · exact Or.inr (by omega)
  let j := Fintype.card ι - r - derivDim p e
  have hm_eq : Fintype.card ι = r + derivDim p e + j := by omega
  split_ifs with hj1
  · have hm_j1 : Fintype.card ι = r + derivDim p e + 1 := by omega
    have hsub : Submodule.span (RatFunc F) (Set.range
        fun y : ι => derivMinorFunc (F := RatFunc F) p e (Nat.Prime.one_le Fact.out) x (r := r) {y}) ≤
        momentKernel x r e := by
      rw [Submodule.span_le]
      rintro _ ⟨y, rfl⟩
      exact derivMinorFunc_mem_momentKernel p e x hx hm_j1 {y} (Finset.card_singleton y)
    have hfin := Submodule.finrank_mono hsub
    rwa [derivMinorSpan_j1_finrank_eq p e x hx hr hm_j1 hcond_r] at hfin
  · have hsub : Submodule.span (RatFunc F) (Set.range
        fun H : {H : Finset ι // H.card = j} =>
          derivMinorFunc (F := RatFunc F) p e (Nat.Prime.one_le Fact.out) x (r := r) H.1) ≤
        momentKernel x r e := by
      rw [Submodule.span_le]
      rintro _ ⟨H, rfl⟩
      exact derivMinorFunc_mem_momentKernel p e x hx hm_eq H.1 H.2
    exact le_trans (derivMinorSpan_finrank_ge p e x hx hm_eq hcond_m) (Submodule.finrank_mono hsub)

/-- **Theorem 1(3b) (Large-Field Full Support & Weight-One Column-Space Barrier):**
Over any finite field `F` of characteristic `p` satisfying Eq. (10), there exists an affine
`m`-point NRS `G' ⊂ F^{r+1}` whose matrix `M_{G'}^{\uparrow e}` has a full-support left-kernel
vector (and hence no weight-one vector in its column space). -/
theorem chowdhuryMatrix_derivMinor_fullSupport [Fintype F] [DecidableEq F]
    (p : ℕ) [Fact (Nat.Prime p)] [CharP F p] {r e j : ℕ} (hr : 1 ≤ r)
    (he : e ≤ (r + derivDim p e + j) - r)
    (hQ1 : (r + derivDim p e + j - 1) + e * (r + derivDim p e + j - 1).choose (derivDim p e - 1) < Fintype.card F)
    (hQ2 : (r + derivDim p e + j).choose r < Fintype.card F) :
    ∃ (x : Fin (r + derivDim p e + j) → F), Function.Injective x ∧
      HasFullSupportLeftKernel (chowdhuryMatrix (fun a => affineNrcVec r (x a)) e) ∧
      ∀ (b₀ : RowIdx (Fin (r + derivDim p e + j)) r) (y : ColIdx (Fin (r + derivDim p e + j)) r e → F),
        (chowdhuryMatrix (fun a => affineNrcVec r (x a)) e).mulVec y ≠ Pi.single b₀ 1 := by
  rcases exists_fullSupport_momentKernel_large_field (F := F) p e r j hQ1 hQ2 with ⟨x, hx, w, hw⟩
  have hmem : (fun B => ∑ H : {H : Finset (Fin (r + derivDim p e + j)) // H.card = j},
      w H * derivMinorFunc (F := F) p e (Nat.Prime.one_le Fact.out) x (r := r) H.1 B) ∈
      momentKernel x r e := by
    have hvec : (fun B => ∑ H : {H : Finset (Fin (r + derivDim p e + j)) // H.card = j},
        w H * derivMinorFunc (F := F) p e (Nat.Prime.one_le Fact.out) x (r := r) H.1 B) =
        ∑ H : {H : Finset (Fin (r + derivDim p e + j)) // H.card = j},
          w H • derivMinorFunc (F := F) p e (Nat.Prime.one_le Fact.out) x (r := r) H.1 := by
      ext B; simp
    rw [hvec]
    exact Submodule.sum_mem _ fun H _ => Submodule.smul_mem _ _
      (derivMinorFunc_mem_momentKernel p e x hx (by simp) H.1 H.2)
  have hp2 : 2 ≤ p := Nat.Prime.two_le Fact.out
  have hD_pos : 1 ≤ derivDim p e := Nat.mul_pos (by omega) (Nat.succ_pos e)
  have hfs : HasFullSupportLeftKernel (chowdhuryMatrix (fun a => affineNrcVec r (x a)) e) :=
    (momentReductionEquiv_fullSupport_iff hr (by simp; omega) (by simpa using he) x hx).mpr ⟨_, hmem, hw⟩
  exact ⟨x, hx, hfs, fun b₀ y => no_weight_one_in_colSpace_of_fullSupport hfs b₀ y⟩

/-- **Corollary 1(1) (Unconditional Sharpness in Characteristic 2):**
When `char F = 2` and an `m`-point NRS `G₀` exists in `F^{r+1}` (`r ≥ 1`, `e ≤ m - r`),
`M_G^{\uparrow e}` has full row rank on all `m`-point arcs iff on `G₀` iff `m = r + e`. -/
theorem fullRowRank_iff_char_two [CharP F 2] {ι : Type*} [Fintype ι] [LinearOrder ι]
    {r e : ℕ} (hr : 1 ≤ r) (hm_ge : r + e ≤ Fintype.card ι)
    (G₀ : ι → Fin (r + 1) → F) (hNRS : IsNRS r G₀) :
    ((∀ G : ι → Fin (r + 1) → F, IsArc G → HasFullRowRank (chowdhuryMatrix G e)) ↔
      Fintype.card ι = r + e) ∧
    (HasFullRowRank (chowdhuryMatrix G₀ e) ↔ Fintype.card ι = r + e) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have he : e ≤ Fintype.card ι - r := by omega
  have hiff_G₀ : HasFullRowRank (chowdhuryMatrix G₀ e) ↔ Fintype.card ι = r + e := by
    constructor
    · intro hfr
      rw [hasFullRowRank_iff_leftNullity_eq_zero] at hfr
      by_contra hne
      have hgt : r + e < Fintype.card ι := by omega
      by_cases hinterp : 2 * r + e ≤ Fintype.card ι
      · have h1 := (chowdhuryMatrix_interpolation_barrier hr hinterp hNRS).1
        omega
      · push_neg at hinterp
        have hD : derivDim 2 e = e + 1 := by simp [derivDim]
        have hlo : r + derivDim 2 e ≤ Fintype.card ι := by omega
        have hnull := chowdhuryMatrix_derivMinor_barrier (F := F) 2 hr he hlo hinterp hNRS
        split_ifs at hnull with hj1
        · omega
        · have hpos : 1 ≤ (Fintype.card ι - derivDim 2 e).choose r :=
            Nat.choose_pos (by omega)
          omega
    · intro hm
      exact chowdhuryMatrix_fullRowRank_trivial hr hm (isArc_of_isNRS hNRS)
  refine ⟨⟨fun hall => hiff_G₀.mp (hall G₀ (isArc_of_isNRS hNRS)),
           fun hm G hArc => chowdhuryMatrix_fullRowRank_trivial hr hm hArc⟩,
          hiff_G₀⟩

/-- **Corollary 1(2) (Conditional Sharpness in Odd Characteristic, given Fan's Thm. 4.4):**
Assuming Fan's full-row-rank theorem in the range `m ≤ r + e + min (r - 1) ((e + 1) * (p - 2))`,
for any `m`-point NRS `G₀`, full row rank holds on all `m`-point arcs iff on `G₀` iff
`m ≤ r + e + min (r - 1) ((e + 1) * (p - 2))`. -/
theorem fullRowRank_iff_conditional_fan (p : ℕ) [Fact (Nat.Prime p)] [CharP F p]
    {ι : Type*} [Fintype ι] [LinearOrder ι]
    {r e : ℕ} (hr : 1 ≤ r) (he : e ≤ Fintype.card ι - r)
    (G₀ : ι → Fin (r + 1) → F) (hNRS : IsNRS r G₀)
    (hFan : Fintype.card ι ≤ r + e + min (r - 1) ((e + 1) * (p - 2)) →
      ∀ G : ι → Fin (r + 1) → F, IsArc G → HasFullRowRank (chowdhuryMatrix G e)) :
    ((∀ G : ι → Fin (r + 1) → F, IsArc G → HasFullRowRank (chowdhuryMatrix G e)) ↔
      Fintype.card ι ≤ r + e + min (r - 1) ((e + 1) * (p - 2))) ∧
    (HasFullRowRank (chowdhuryMatrix G₀ e) ↔
      Fintype.card ι ≤ r + e + min (r - 1) ((e + 1) * (p - 2))) := by
  have hp2 : 2 ≤ p := Nat.Prime.two_le Fact.out
  have hD_eq : r + e + (e + 1) * (p - 2) = r + derivDim p e - 1 := by
    unfold derivDim
    have : p - 1 = (p - 2) + 1 := by omega
    rw [this]; ring_nf; omega
  have hiff_G₀ : HasFullRowRank (chowdhuryMatrix G₀ e) ↔
      Fintype.card ι ≤ r + e + min (r - 1) ((e + 1) * (p - 2)) := by
    constructor
    · intro hfr
      rw [hasFullRowRank_iff_leftNullity_eq_zero] at hfr
      by_contra hgt
      push_neg at hgt
      by_cases hinterp : 2 * r + e ≤ Fintype.card ι
      · have h1 := (chowdhuryMatrix_interpolation_barrier hr hinterp hNRS).1
        omega
      · push_neg at hinterp
        have hlo : r + derivDim p e ≤ Fintype.card ι := by
          have : r + e + min (r - 1) ((e + 1) * (p - 2)) ≤ r + e + (e + 1) * (p - 2) :=
            Nat.add_le_add_left (min_le_right _ _) _
          omega
        have hnull := chowdhuryMatrix_derivMinor_barrier (F := F) p hr he hlo hinterp hNRS
        split_ifs at hnull with hj1
        · have hDge : e + 1 ≤ derivDim p e := Nat.le_mul_of_pos_left (e + 1) (by omega)
          omega
        · have hpos : 1 ≤ (Fintype.card ι - derivDim p e).choose r := Nat.choose_pos (by omega)
          omega
    · intro hle
      exact hFan hle G₀ (isArc_of_isNRS hNRS)
  exact ⟨⟨fun hall => hiff_G₀.mp (hall G₀ (isArc_of_isNRS hNRS)), hFan⟩, hiff_G₀⟩

end Theorem1Part3AndCor1

section Theorem2AndTable2

/-- Fan's threshold `B(p, q) = floor(((p - 2) q + 6p - 10) / (2p - 3))` (Eq. (2) of the paper). -/
def fanB (p q : ℕ) : ℕ := ((p - 2) * q + 6 * p - 10) / (2 * p - 3)

/-- **Theorem 2(1) (Exact Nonemptiness of the Odd-Characteristic Gap):**
For `p ≥ 3` and odd `q`, the middle band `B(p, q) < k < q + 2 - B(p, q)` is nonempty if and
only if `q > 10p - 17`. -/
theorem odd_gap_nonempty_iff (p q : ℕ) (hp : 3 ≤ p) (hq_odd : q % 2 = 1) :
    (∃ k : ℕ, fanB p q < k ∧ k < q + 2 - fanB p q) ↔ 10 * p - 17 < q := by
  have h2p3 : 0 < 2 * p - 3 := by omega
  -- `∃ k, B < k ∧ k < q + 2 - B` ↔ `2 * B < q + 1` ↔ `B < (q + 1) / 2` (since `q` is odd)
  have hband : (∃ k : ℕ, fanB p q < k ∧ k < q + 2 - fanB p q) ↔ fanB p q < (q + 1) / 2 := by
    constructor
    · rintro ⟨k, hk1, hk2⟩; omega
    · intro hlt; exact ⟨fanB p q + 1, by omega, by omega⟩
  rw [hband]
  unfold fanB
  rw [Nat.div_lt_iff_lt_mul h2p3]
  -- Since `q` is odd, `2 * ((q + 1) / 2) = q + 1`
  have hq2 : 2 * ((q + 1) / 2) = q + 1 := by omega
  have hiff : (p - 2) * q + 6 * p - 10 < (q + 1) / 2 * (2 * p - 3) ↔
      2 * ((p - 2) * q + 6 * p - 10) < (q + 1) * (2 * p - 3) := by
    constructor
    · intro h; nlinarith
    · intro h; nlinarith
  rw [hiff]
  have h10 : 10 ≤ 6 * p := by omega
  have h1 : 2 * ((p - 2) * q + 6 * p - 10) + 20 = 2 * ((p - 2) * q) + 12 * p := by
    have : (p - 2) * q + 6 * p - 10 + 10 = (p - 2) * q + 6 * p := by omega
    linarith
  have h2 : (q + 1) * (2 * p - 3) + 3 = 2 * ((p - 2) * q) + q + 2 * p := by
    have h2p : 2 * p - 3 = 2 * (p - 2) + 1 := by clear * - hp; omega
    rw [h2p]
    have hmul : (q + 1) * (2 * (p - 2) + 1) = 2 * ((p - 2) * q) + q + 2 * (p - 2) + 1 := by ring
    rw [hmul]
    omega
  omega

/-- **Theorem 2(2) (Fixed-Field Obstruction Across the Odd-Characteristic Gap):**
For an odd prime `p ≥ 3`, odd `q = |F|`, `B(p, q) < k ≤ (q + 3) / 2`, every eligible degree
`0 ≤ e ≤ q - 2k + 4`, and every `m`-point NRS `G ⊂ F^k` of size `m = 2k - 3 + e`:
`j := m - (k - 1) - (p - 1)(e + 1) ≥ p - 2 ≥ 1`, and
`leftNullity (M_G^{\uparrow e}) ≥ if j = 1 then 2k - 4 else (k - 1 + j).choose j`. -/
theorem odd_gap_fixed_field_obstruction {F : Type*} [Field F] [Fintype F]
    (p : ℕ) [Fact (Nat.Prime p)] [CharP F p] (hp3 : 3 ≤ p)
    (hq_odd : Fintype.card F % 2 = 1)
    {k e : ℕ} (hk_lo : fanB p (Fintype.card F) < k) (hk_hi : 2 * k ≤ Fintype.card F + 3)
    (he_hi : e ≤ Fintype.card F + 4 - 2 * k)
    {ι : Type*} [Fintype ι] [LinearOrder ι]
    (hm : Fintype.card ι = 2 * k - 3 + e)
    {G : ι → Fin ((k - 1) + 1) → F} (hNRS : IsNRS (k - 1) G) :
    (p - 2 ≤ Fintype.card ι - (k - 1) - derivDim p e ∧ 1 ≤ p - 2) ∧
    (if Fintype.card ι - (k - 1) - derivDim p e = 1 then 2 * k - 4
     else (k - 1 + (Fintype.card ι - (k - 1) - derivDim p e)).choose
            (Fintype.card ι - (k - 1) - derivDim p e)) ≤
      leftNullity (chowdhuryMatrix G e) := by
  let q := Fintype.card F
  have hk_lo' : fanB p q < k := hk_lo
  have hk_hi' : 2 * k ≤ q + 3 := hk_hi
  have he_hi' : e ≤ q + 4 - 2 * k := he_hi
  have h2p3 : 0 < 2 * p - 3 := by omega
  have hB_ge : 2 ≤ fanB p q := by
    unfold fanB
    rw [Nat.le_div_iff_mul_le h2p3]
    have hq1 : 1 ≤ q := Fintype.card_pos
    have hmul1 : p - 2 ≤ (p - 2) * q := Nat.le_mul_of_pos_right _ hq1
    omega
  have hk3 : 3 ≤ k := by omega
  have hr : 1 ≤ k - 1 := by omega
  -- `k > B(p, q)` gives `(2p - 3) * k > (p - 2) * q + 6p - 10`
  have hmul : (p - 2) * q + 6 * p - 10 < k * (2 * p - 3) := by
    have := (Nat.div_lt_iff_lt_mul h2p3).mp hk_lo'
    nlinarith
  let eStar : ℕ := q + 5 - 2 * k
  have heStar_ge : 2 ≤ eStar := by omega
  -- `k > p + eStar * (p - 2)`, hence `k ≥ p + eStar * (p - 2) + 1`
  have hk_bound : p + eStar * (p - 2) + 1 ≤ k := by
    have h1 : k * (2 * p - 3) = k + 2 * k * (p - 2) := by
      have : 2 * p - 3 = 1 + 2 * (p - 2) := by omega
      rw [this]; ring
    have h10 : 10 ≤ 6 * p := by omega
    have hmul' : (p - 2) * q + 6 * p < k * (2 * p - 3) + 10 := by omega
    have h3 : q + 5 = 2 * k + eStar := by omega
    have hstep : (p - 2) * (2 * k + eStar) + 6 * p < k + 2 * k * (p - 2) + 10 + 5 * (p - 2) := by
      rw [← h3, ← h1]
      have : (p - 2) * (q + 5) = (p - 2) * q + 5 * (p - 2) := by ring
      linarith
    have hexp : (p - 2) * (2 * k + eStar) = 2 * k * (p - 2) + eStar * (p - 2) := by ring
    rw [hexp] at hstep
    omega
  have hm_lo_strong : (k - 1) + derivDim p e + (p - 2) ≤ Fintype.card ι := by
    unfold derivDim
    have he_le : e + 1 ≤ eStar := by omega
    have hmul_e : (e + 1) * (p - 2) ≤ eStar * (p - 2) := Nat.mul_le_mul_right (p - 2) he_le
    have hD_expand : (p - 1) * (e + 1) = (e + 1) * (p - 2) + (e + 1) := by
      have : p - 1 = (p - 2) + 1 := by omega
      rw [this]; ring
    omega
  have hj_ge : p - 2 ≤ Fintype.card ι - (k - 1) - derivDim p e := by omega
  refine ⟨⟨hj_ge, by omega⟩, ?_⟩
  have hnull := chowdhuryMatrix_derivMinor_barrier (F := F) p hr (e := e) (by omega) (by omega) (by omega) hNRS
  have hsub_eq : Fintype.card ι - derivDim p e =
      (k - 1) + (Fintype.card ι - (k - 1) - derivDim p e) := by omega
  have hme1 : Fintype.card ι - e - 1 = 2 * k - 4 := by omega
  rw [hme1] at hnull
  split_ifs at hnull ⊢ with hj1
  · exact hnull
  · rwa [hsub_eq, Nat.choose_symm_add] at hnull

/-- Exact integer verification of all 5 rows of Table 2 (`k = B(p, q) + 1`). -/
theorem table_gap_exact_rows :
    -- Row 1: (p, q) = (3, 27), B = 11, k = 12, 8 eligible tests, min j = 1, min bound = 20, e ≤ 6 → ≥ 78
    (fanB 3 27 = 11 ∧ 27 + 4 - 2 * 12 + 1 = 8 ∧
      (2 * 12 - 3 + 7) - 11 - derivDim 3 7 = 1 ∧ 2 * 12 - 4 = 20 ∧
      Nat.choose 13 2 = 78) ∧
    -- Row 2: (p, q) = (3, 81), B = 29, k = 30, 26 eligible tests, min j = 1, min bound = 56, e ≤ 24 → ≥ 465
    (fanB 3 81 = 29 ∧ 81 + 4 - 2 * 30 + 1 = 26 ∧
      (2 * 30 - 3 + 25) - 29 - derivDim 3 25 = 1 ∧ 2 * 30 - 4 = 56 ∧
      Nat.choose 31 2 = 465) ∧
    -- Row 3: (p, q) = (11, 121), B = 60, k = 61, 4 eligible tests, min j = 22, C(82, 22)
    (fanB 11 121 = 60 ∧ 121 + 4 - 2 * 61 + 1 = 4 ∧
      (2 * 61 - 3 + 3) - 60 - derivDim 11 3 = 22 ∧
      Nat.choose 82 22 = 50825908693881519120) ∧
    -- Row 4: (p, q) = (5, 125), B = 56, k = 57, 16 eligible tests, min j = 6, C(62, 6)
    (fanB 5 125 = 56 ∧ 125 + 4 - 2 * 57 + 1 = 16 ∧
      (2 * 57 - 3 + 15) - 56 - derivDim 5 15 = 6 ∧
      Nat.choose 62 6 = 61474519) ∧
    -- Row 5: (p, q) = (13, 169), B = 83, k = 84, 6 eligible tests, min j = 15, C(98, 15)
    (fanB 13 169 = 83 ∧ 169 + 4 - 2 * 84 + 1 = 6 ∧
      (2 * 84 - 3 + 5) - 83 - derivDim 13 5 = 15 ∧
      Nat.choose 98 15 = 182710776306961504) := by
  decide

end Theorem2AndTable2

end InfoTheory.PaperProofs.MdsConjectureDerivativeMinors
