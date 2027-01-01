import InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunicationSupport.B3Scaling
import InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunicationSupport.CZdBounds
import InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunicationSupport.WQEnvelopeAndCZ3
import InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunicationSupport.SepCollapse

/-! Equality case for orthonormal controlled gates in Theorems 2, 6, 7 and 8. -/

open scoped BigOperators Matrix ComplexOrder
namespace InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunication

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {r : ℕ}

lemma controlled_unitary (P : Fin r → Matrix α α ℂ) (V : Fin r → Matrix β β ℂ)
    (hP : IsOrthogonalProjectors P) (hV : ∀ j, IsUnitary (V j)) :
    IsUnitary (controlledUnitary P V) := by
  unfold IsUnitary controlledUnitary
  rw [Matrix.conjTranspose_sum, Matrix.sum_mul]
  have h : ∀ j, (kron (P j) (V j))ᴴ * (∑ k, kron (P k) (V k)) =
      kron (P j) (1 : Matrix β β ℂ) := by
    intro j
    rw [Matrix.mul_sum, Finset.sum_eq_single j]
    · rw [kron_conjTranspose, kron_mul, (hP.1 j).eq, hP.2.1, ite_eq_left rfl, hV j]
    · intro k _ hk
      rw [kron_conjTranspose, kron_mul, (hP.1 j).eq, hP.2.1, ite_eq_right (Ne.symm hk)]
      ext i l; simp [kron]
    · simp
  simp_rw [h]
  rw [show ∑ j, kron (P j) (1 : Matrix β β ℂ) = kron (∑ j, P j) (1 : Matrix β β ℂ) by
        ext i k; simp [kron, Matrix.sum_apply, Finset.sum_mul], hP.2.2, kron_one]

private lemma projection_slack {Z : Matrix α α ℂ} {d : ℝ} (hd : 0 ≤ d)
    (hz : Z.IsHermitian) (h : Z * Z = (d : ℂ) • Z) :
    ((d : ℂ) • (1 : Matrix α α ℂ) - Z).PosSemidef := by
  let A := (d : ℂ) • (1 : Matrix α α ℂ) - Z
  have ha : Aᴴ * A = (d : ℂ) • A := by
    simp only [A, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      hz.eq, Complex.star_def, Complex.conj_ofReal, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, h, smul_sub]
    abel
  rcases hd.eq_or_lt with he|he
  · subst d
    have h0 : Aᴴ * A = 0 := by simpa using ha
    have heq : A = 0 := Matrix.conjTranspose_mul_self_eq_zero.mp h0
    change A.PosSemidef
    rw [heq]; exact Matrix.PosSemidef.zero
  · have hp := (Matrix.posSemidef_conjTranspose_mul_self A).smul
      (Complex.zero_le_real.mpr (inv_nonneg.mpr hd))
    rw [ha, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ he.ne', Complex.ofReal_one,
      one_smul] at hp
    exact hp

omit [DecidableEq α] in
private lemma outer_prod (v w : α → ℂ) :
    ketbra v * ketbra w = (star v ⬝ᵥ w) • vecOuter v w := by
  ext i j
  simp only [Matrix.mul_apply, ketbra, vecOuter, Matrix.of_apply, dotProduct, Pi.star_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  ring

private lemma bessel_slack (v : Fin r → α → ℂ) {d : ℝ} (hd : 0 ≤ d)
    (ho : ∀ i j, star (v i) ⬝ᵥ v j = if i = j then (d : ℂ) else 0) :
    ((d : ℂ) • (1 : Matrix α α ℂ) - ∑ i, ketbra (v i)).PosSemidef := by
  apply projection_slack hd (posSemidef_sum _ _ (fun i _ => ketbra_posSemidef (v i))).isHermitian
  rw [Matrix.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_sum, Finset.sum_eq_single i]
  · rw [outer_prod, ho, ite_eq_left rfl]; rfl
  · intro j _ hj
    rw [outer_prod, ho, ite_eq_right (Ne.symm hj), zero_smul]
  · simp

private lemma ketbra_slack (v : α → ℂ) :
    (((ketbra v).trace.re : ℂ) • (1 : Matrix α α ℂ) - ketbra v).PosSemidef := by
  apply projection_slack (trace_posSemidef_nonneg (ketbra_posSemidef v)) (ketbra_isHermitian v)
  rw [outer_prod, trace_ketbra_re, Complex.ofReal_sum]
  have h : star v ⬝ᵥ v = ∑ i, ((‖v i‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, complex_star_mul_self, Complex.ofReal_pow]
  rw [h]; rfl

omit [DecidableEq α] [DecidableEq β] [Fintype α] in
private lemma outer_image (L : Matrix α β ℂ) (v : β → ℂ) :
    L * ketbra v * Lᴴ = ketbra (L.mulVec v) := by
  ext i j
  simp only [Matrix.mul_apply, ketbra, vecOuter, Matrix.of_apply, Matrix.mulVec, dotProduct,
    star_sum, star_mul, Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

private lemma block_compression {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {X : Matrix ι ι ℂ} {Y : Matrix κ κ ℂ} {M : Matrix ι κ ℂ}
    (h : (Matrix.fromBlocks X M Mᴴ Y).PosSemidef) (v : κ → ℂ) :
    ((((Y * ketbra v).trace.re) : ℂ) • X - ketbra (M.mulVec v)).PosSemidef := by
  obtain ⟨m,L,R,hM,hX,hY⟩ := fromBlocks_gram_factorization h
  have hp := posSemidef_mul_conj (ketbra_slack (R.mulVec v)) L
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      outer_image, Matrix.mulVec_mulVec, ← hX, ← hM] at hp
  have he : (Y * ketbra v).trace = (ketbra (R.mulVec v)).trace := by
    rw [hY, Matrix.mul_assoc, Matrix.trace_mul_comm, ← outer_image]
  rw [he]; exact hp

private lemma projection_estimate {X : Matrix (α × α) (α × α) ℂ}
    {P : Matrix α α ℂ} (hp : P.IsHermitian) (h2 : P * P = P) (hn : P ≠ 0)
    {s d y : ℝ} (hy : 0 ≤ y) (ha : ((s : ℂ) • 1 - partialTraceOut X).PosSemidef)
    (hb : ((y : ℂ) • X - ketbra ((d : ℂ) • krausVec P)).PosSemidef) :
    d ^ 2 ≤ s * y := by
  have hP : P.PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self P
    rwa [hp.eq,h2] at h
  have htr : 0 < P.trace.re := by
    by_contra! h
    apply hn
    ext i j
    exact norm_le_zero_iff.mp ((posSemidef_entry_norm_le_trace hP i j).trans h)
  have hv : ketbra ((d : ℂ) • krausVec P) = ((d ^ 2 : ℝ) : ℂ) • krausChoi P := by
    ext i j
    simp [ketbra,krausChoi,vecOuter]
    ring
  rw [hv] at hb
  have hpt := partialTraceOut_posSemidef hb
  have he : partialTraceOut ((y : ℂ) • X - ((d ^ 2 : ℝ) : ℂ) • krausChoi P) =
      (y : ℂ) • partialTraceOut X - ((d ^ 2 : ℝ) : ℂ) • partialTraceOut (krausChoi P) := by
    ext i j; simp [partialTraceOut, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [he, partialTraceOut_krausChoi, hp.eq, h2] at hpt
  have h := (ha.smul (Complex.zero_le_real.mpr hy)).add hpt
  rw [smul_sub, ← add_sub_assoc, sub_add_cancel, smul_smul] at h
  have h0 := trace_mul_posSemidef_nonneg hP.transpose h
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, ← Matrix.transpose_mul,
    h2, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_transpose] at h0
  simp only [smul_eq_mul, Complex.mul_im, Complex.mul_re, mul_zero, add_zero, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, zero_mul, sub_zero] at h0
  apply le_of_mul_le_mul_right _ htr
  linarith

omit [Fintype α] [DecidableEq α] [DecidableEq β] in
private lemma control_overlap (P : Fin r → Matrix α α ℂ) (V : Fin r → Matrix β β ℂ)
    (ho : ∀ i j, ((V i)ᴴ * V j).trace = if i = j then (Fintype.card β : ℂ) else 0)
    (i : Fin r) : (realign (controlledUnitary P V)).mulVec (star (krausVec (V i))) =
        (Fintype.card β : ℂ) • krausVec (P i) := by
  ext ⟨a,b⟩
  simp only [Matrix.mulVec, dotProduct, realign, Matrix.of_apply, controlledUnitary, Matrix.sum_apply,
    kron, Pi.star_apply, Finset.sum_mul, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  have h : ∀ j, ∑ x : β × β, P j b a * V j x.2 x.1 * star (krausVec (V i) x) =
      ((V i)ᴴ * V j).trace * P j b a := by
    intro j
    simp only [Fintype.sum_prod_type, krausVec, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  simp_rw [h,ho]
  simp [krausVec]

private lemma budget_estimate {Y : Matrix (β × β) (β × β) ℂ} (hy : Y.PosSemidef)
    {s : ℝ} (hb : ((s : ℂ) • 1 - partialTraceOut Y).PosSemidef)
    (V : Fin r → Matrix β β ℂ)
    (ho : ∀ i j, ((V i)ᴴ * V j).trace = if i = j then (Fintype.card β : ℂ) else 0) :
    ∑ i, (Y * ketbra (star (krausVec (V i)))).trace.re ≤ (Fintype.card β : ℝ) ^ 2 * s := by
  let d : ℝ := Fintype.card β
  let v := fun i => star (krausVec (V i))
  have hv : ∀ i j, star (v i) ⬝ᵥ v j = if i = j then (d : ℂ) else 0 := by
    intro i j
    rw [show star (v i) ⬝ᵥ v j = ((V j)ᴴ * V i).trace by
      simp [v, dotProduct, Fintype.sum_prod_type, krausVec, Matrix.trace, Matrix.diag,
        Matrix.mul_apply, mul_comm], ho]
    simp [eq_comm,d]
  have h := trace_mul_posSemidef_nonneg hy (bessel_slack v (by unfold d; positivity) hv)
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_sum, Matrix.trace_sub,
    Matrix.trace_smul, Matrix.trace_sum, Complex.sub_re, Complex.re_sum] at h
  have h1 := trace_posSemidef_nonneg hb
  rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
    show (partialTraceOut Y).trace = Y.trace by
      simp [Matrix.trace, Matrix.diag, partialTraceOut, Fintype.sum_prod_type]] at h1
  simp only [smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.sub_re, Complex.natCast_re] at h h1
  change ∑ i, (Y * ketbra (v i)).trace.re ≤ d ^ 2 * s
  have h2 : 0 ≤ d := by unfold d; positivity
  change 0 ≤ s * d - Y.trace.re at h1
  nlinarith [mul_nonneg h2 h1]

variable [Nonempty α] [Nonempty β]

/-- Testing each nonzero control against its HS-dual target gives the required SDP lower bound. -/
theorem thm_all_r_lower_bound_Le (P : Fin r → Matrix α α ℂ) (V : Fin r → Matrix β β ℂ)
    (hP : IsOrthogonalProjectors P) (hn : ∀ i, P i ≠ 0)
    (ho : ∀ i j, ((V i)ᴴ * V j).trace = if i = j then (Fintype.card β : ℂ) else 0) :
    2 * (r : ℝ) - 1 ≤ L_e (controlledUnitary P V) := by
  let U := controlledUnitary P V
  let d : ℝ := Fintype.card β
  have hd : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨_,X,Y,h,ha,hb⟩ := prop_sdp_strong_duality_and_attainment U
  have hy := fromBlocks_posSemidef_right h
  let f := fun i => (Y * ketbra (star (krausVec (V i)))).trace.re
  have h0 : ∀ i, d ^ 2 ≤ S_param U * f i := by
    intro i
    have h1 := block_compression h (star (krausVec (V i)))
    rw [control_overlap P V ho] at h1
    apply projection_estimate (hP.1 i) (by simpa using hP.2.1 i i) (hn i)
      (trace_mul_posSemidef_nonneg hy (ketbra_posSemidef _)) ha
    simpa [d] using h1
  have h1 : (r : ℝ) * d ^ 2 ≤ S_param U * ∑ i, f i := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h0 i)
  have h2 : ∑ i, f i ≤ d ^ 2 * S_param U := budget_estimate hy hb V ho
  have h3 : (r : ℝ) ≤ S_param U ^ 2 := by
    apply le_of_mul_le_mul_right _ (pow_pos hd 2)
    exact (h1.trans (mul_le_mul_of_nonneg_left h2 (S_param_nonneg U))).trans (by ring_nf; exact le_rfl)
  unfold L_e
  change 2 * (r : ℝ) - 1 ≤ 2 * S_param U ^ 2 - 1
  linarith

/-- Theorem 8, communicating hierarchy for nonzero controls and HS-orthonormal targets. -/
theorem thm_controlled_hierarchy (hr : 2 ≤ r)
    (P : Fin r → Matrix α α ℂ) (V : Fin r → Matrix β β ℂ)
    (hP : IsOrthogonalProjectors P) (hn : ∀ i, P i ≠ 0) (hV : ∀ i, IsUnitary (V i))
    (ho : ∀ i j, ((V i)ᴴ * V j).trace = if i = j then (Fintype.card β : ℂ) else 0) :
    let U := controlledUnitary P V
    let m := 2 * (r : ℝ) - 1
    L_e U = m ∧ gammaPPT U = m ∧ gammaSEP U = m ∧ gammaLOCC U = m ∧
      gammaLOCC_AB U = m ∧ gammaLOCC_BA U = m := by
  let U := controlledUnitary P V
  have hL := thm_all_r_lower_bound_Le P V hP hn ho
  have hU := controlled_unitary P V hP hV
  obtain ⟨_,hPpt,hSep,_,_⟩ := thm_sep_collapse_single hU
  obtain ⟨k,a,M,hM,hJ⟩ := exists_lo_decomp_of_controlled P V hP hV
  have h1 : gammaSEP U ≤ gammaLOCC U :=
    gammaOp_mono (fun _ => isSignedLOCC_imp_isSignedSEP)
      ⟨k,a,M,fun i => isSignedLO_imp_isSignedLOCC (hM i),hJ⟩
  have h2 : gammaLOCC U ≤ gammaLOCC_AB U :=
    gammaOp_mono (fun _ => isSignedLOCC_AB_imp_isSignedLOCC)
      ⟨k,a,M,fun i => isSignedLO_imp_isSignedLOCC_AB (hM i),hJ⟩
  have h3 : gammaLOCC U ≤ gammaLOCC_BA U :=
    gammaOp_mono (fun _ => isSignedLOCC_BA_imp_isSignedLOCC)
      ⟨k,a,M,fun i => isSignedLO_imp_isSignedLOCC_BA (hM i),hJ⟩
  have h4 := thm_all_r_atob hr P V hP hV
  have h5 := thm_all_r_btoa hr P V hP hV
  have h6 := h2.trans h4
  have h7 := hL.trans (hPpt.trans (hSep.trans h1))
  exact ⟨le_antisymm (hPpt.trans (hSep.trans (h1.trans h6))) hL,
    le_antisymm (hSep.trans (h1.trans h6)) (hL.trans hPpt),
    le_antisymm (h1.trans h6) (hL.trans (hPpt.trans hSep)),
    le_antisymm h6 h7, le_antisymm h4 (h7.trans h2), le_antisymm h5 (h7.trans h3)⟩


theorem thm_diag_hierarchy (hr : 2 ≤ r) (u : Fin r → β → ℂ)
    (hu : ∀ i x, star (u i x) * u i x = 1)
    (ho : ∀ i j, (∑ x, star (u i x) * u j x) = if i = j then (Fintype.card β : ℂ) else 0) :
    let U := diagUnitary u
    let m := 2 * (r : ℝ) - 1
    L_e U = m ∧ gammaPPT U = m ∧ gammaSEP U = m ∧ gammaLOCC U = m ∧
      gammaLOCC_AB U = m ∧ gammaLOCC_BA U = m := by
  have : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  let P := fun j : Fin r => Matrix.diagonal (fun i => if i = j then (1 : ℂ) else 0)
  let V := fun i => Matrix.diagonal (u i)
  have hp : IsOrthogonalProjectors P := by
    refine ⟨fun i => ?_, fun i j => ?_, ?_⟩
    · rw [Matrix.IsHermitian]
      ext a b
      by_cases h : a = b
      · subst b; by_cases k : a = i <;> simp [P,k]
      · simp [P, Matrix.conjTranspose_apply,h,Ne.symm h]
    · simp only [P, Matrix.diagonal_mul_diagonal]
      by_cases h : i = j
      · subst j; simp
      · rw [ite_eq_right h]
        ext a b
        simp [Matrix.diagonal_apply]; grind
    · ext a b; simp [P, Matrix.sum_apply, Matrix.diagonal_apply,Matrix.one_apply]
  have hn : ∀ i, P i ≠ 0 := by
    intro i h
    have he := congr_fun (congr_fun h i) i
    simp [P] at he
  have hv : ∀ i, IsUnitary (V i) := by
    intro i
    unfold IsUnitary V
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    ext a b; simp only [Matrix.diagonal_apply,Matrix.one_apply,Pi.star_apply,hu]
  have ht : ∀ i j, ((V i)ᴴ * V j).trace = if i = j then (Fintype.card β : ℂ) else 0 := by
    intro i j
    simp only [V, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
      Matrix.trace_diagonal, Pi.star_apply]
    exact ho i j
  have he : diagUnitary u = controlledUnitary P V := by
    ext ⟨i,x⟩ ⟨j,y⟩
    simp only [diagUnitary, controlledUnitary, P, V, Matrix.sum_apply, kron, Matrix.of_apply,
        Matrix.diagonal_apply, Prod.mk.injEq]
    by_cases h : i = j <;> by_cases k : x = y <;> simp [h,k,ite_mul]
  rw [he]
  exact thm_controlled_hierarchy hr P V hp hn hv ht

theorem thm_b3_hierarchy {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Nonempty G]
    (hr : 2 ≤ r) (χ : G → G → ℂ)
    (hm : ∀ a b x, χ (a + b) x = χ a x * χ b x)
    (hn : ∀ a x, χ (-a) x = star (χ a x))
    (hz : ∀ x, χ 0 x = 1)
    (ho : ∀ a, (∑ x, χ a x) = if a = 0 then (Fintype.card G : ℂ) else 0)
    (h : Fin r → G) (hb : IsB3Set h) :
    let U := diagUnitary fun i x => χ (h i) x
    let m := 2 * (r : ℝ) - 1
    L_e U = m ∧ gammaPPT U = m ∧ gammaSEP U = m ∧ gammaLOCC U = m ∧
      gammaLOCC_AB U = m ∧ gammaLOCC_BA U = m := by
  apply thm_diag_hierarchy hr
  · intro i x; rw [← hn, ← hm, neg_add_cancel, hz]
  · intro i j
    simp_rw [← hn, ← hm, ho]
    simp [neg_add_eq_zero, (isB3Set_injective hb).eq_iff]

theorem thm_czd_hierarchy {d : ℕ} (hd : 2 ≤ d) :
    L_e (czGate d) = 3 ∧ gammaPPT (czGate d) = 3 ∧ gammaSEP (czGate d) = 3 ∧
    gammaLOCC (czGate d) = 3 ∧ gammaLOCC_AB (czGate d) = 3 ∧ gammaLOCC_BA (czGate d) = 3 := by
  have : NeZero d := ⟨by omega⟩
  have : Fact (1 < d) := ⟨by omega⟩
  let z := fun b : Fin d => omegaD d ^ b.val
  have hz : ∀ b, star (z b) * z b = 1 := by
    intro b; simp only [z, star_pow, ← mul_pow, omegaD_star_mul_self, one_pow]
  have hs : ∑ b, z b = 0 := by
    have h := charZMod_orth (d := d) 1
    rw [ite_eq_right one_ne_zero] at h
    rw [← h]
    refine Finset.sum_bij (fun i _ => (i.val : ZMod d)) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro i _ j _ hij
      have hh := congrArg ZMod.val hij
      rw [ZMod.val_natCast_of_lt i.isLt, ZMod.val_natCast_of_lt j.isLt] at hh
      exact Fin.ext hh
    · intro x _
      exact ⟨⟨x.val,x.val_lt⟩,Finset.mem_univ _,ZMod.natCast_zmod_val x⟩
    · intro i _; simp [z, charZMod, ZMod.val_one, ZMod.val_natCast_of_lt i.isLt]
  let u := fun i : Fin 2 => if i = 0 then (fun _ : Fin d => (1 : ℂ)) else z
  have hu : ∀ i x, star (u i x) * u i x = 1 := by
    intro i x; unfold u; split
    · simp
    · exact hz x
  have ho : ∀ i j, (∑ x, star (u i x) * u j x) = if i = j then (Fintype.card (Fin d) : ℂ) else 0 := by
    intro i j; by_cases h : i = j
    · subst j; simp only [hu, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    · rw [ite_eq_right h]
      fin_cases i <;> fin_cases j
      · exact (h rfl).elim
      · change ∑ x, star (1 : ℂ) * z x = 0
        simpa using hs
      · change ∑ x, star (z x) * 1 = 0
        simp only [mul_one, ← star_sum, hs, star_zero]
      · exact (h rfl).elim
  have he : czGate d = diagUnitary u := by
    unfold czGate
    congr 1
    funext i b
    unfold u
    split
    · rfl
    · simp only [z, omegaD, ← Complex.exp_nat_mul]; congr 1; ring
  rw [he]
  simpa [show (2 : ℝ) * 2 - 1 = 3 by norm_num] using thm_diag_hierarchy (by decide : 2 ≤ 2) u hu ho

end InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunication
