import InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunicationSupport.SepCollapse

/-! Constructive PPT bound, Theorem 2(a). -/

open scoped BigOperators Matrix ComplexOrder
namespace InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunication

variable {α β : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    [Fintype β] [DecidableEq β] [Nonempty β]

lemma pad_local {X : Matrix (α × α) (α × α) ℂ} {s : ℝ}
    (h : ((s : ℂ) • 1 - partialTraceOut X).PosSemidef) :
    ∃ Y, (Y - X).PosSemidef ∧ partialTraceOut Y = (s : ℂ) • 1 := by
  let d : ℝ := Fintype.card α
  have hd : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  let Δ := (s : ℂ) • (1 : Matrix α α ℂ) - partialTraceOut X
  let Z := kron Δ (((d⁻¹ : ℝ) : ℂ) • (1 : Matrix α α ℂ))
  have hz : partialTraceOut Z = Δ := by
    ext i j
    simp only [partialTraceOut, Z, kron, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← mul_assoc, mul_comm (Fintype.card α : ℂ), mul_assoc,
      show (Fintype.card α : ℂ) = (d : ℂ) by simp [d],
      ← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt hd), Complex.ofReal_one, mul_one]
  refine ⟨Z + X, ?_, ?_⟩
  · rw [add_sub_cancel_right]
    exact kron_posSemidef h (Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (by positivity)))
  · rw [show partialTraceOut (Z + X) = partialTraceOut Z + partialTraceOut X by
          ext i j; simp [partialTraceOut, Finset.sum_add_distrib], hz]
    exact sub_add_cancel _ _

private lemma optimal_norm {U : Matrix (α × β) (α × β) ℂ} (hU : IsUnitary U)
    {X : Matrix (α × α) (α × α) ℂ} {Y : Matrix (β × β) (β × β) ℂ}
    (hx : X.PosSemidef) (hy : Y.PosSemidef)
    {K : Matrix (α × α) (β × β) ℂ}
    (hf : realign U = posSemidefSqrt hx * K * posSemidefSqrt hy)
    (hk : (1 - Kᴴ * K).PosSemidef)
    (ha : ((S_param U : ℂ) • 1 - partialTraceOut X).PosSemidef)
    (hb : ((S_param U : ℂ) • 1 - partialTraceOut Y).PosSemidef) :
    spectralNorm K = 1 := by
  have hp := Matrix.posSemidef_conjTranspose_mul_self K
  have he : ∀ i, hp.isHermitian.eigenvalues i ≤ 1 :=
    eig_le_of_posSemidef_le_smul_one hp (by simpa using hk)
  have hs := S_param_ge_one hU
  have hs0 : 0 ≤ S_param U := by linarith
  apply le_antisymm
  · apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨i, rfl⟩
    exact (Real.sqrt_le_iff.mpr ⟨by norm_num, by simpa using he i⟩)
  let t := spectralNorm K ^ 2
  have ht : 0 ≤ t := sq_nonneg _
  have htk : ((t : ℂ) • 1 - Kᴴ * K).PosSemidef := by
    apply posSemidef_le_smul_one_of_eig hp
    intro i
    exact (Real.sqrt_le_iff.mp (show Real.sqrt (hp.isHermitian.eigenvalues i) ≤ spectralNorm K from
      le_csSup (Set.finite_range _).bddAbove ⟨i, rfl⟩)).2
  let A := posSemidefSqrt hx
  let B := posSemidefSqrt hy
  have hbb : ((t : ℂ) • Y - (K * B)ᴴ * (K * B)).PosSemidef := by
    have h := posSemidef_conj_mul htk B
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
        (posSemidefSqrt_isHermitian hy).eq, posSemidefSqrt_mul_self hy] at h
    rw [Matrix.conjTranspose_mul, (posSemidefSqrt_isHermitian hy).eq]
    simpa only [Matrix.mul_assoc] using h
  have hblk := fromBlocks_posSemidef_of_factorization A (K * B)
  rw [← Matrix.mul_assoc A K B, ← hf, (posSemidefSqrt_isHermitian hx).eq,
    posSemidefSqrt_mul_self hx] at hblk
  obtain ⟨m,L,R,hLR,hX,hY⟩ := fromBlocks_gram_factorization hblk
  have hbt : (((t * S_param U : ℝ) : ℂ) • 1 - partialTraceOut ((K * B)ᴴ * (K * B))).PosSemidef := by
    have h := (hb.smul (Complex.zero_le_real.mpr ht)).add (partialTraceOut_posSemidef hbb)
    convert h using 1
    ext i j
    simp [partialTraceOut, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  have h1 := (posSemidef_le_smul_one_iff_spectralNorm (partialTraceOut_posSemidef hx) hs0).mp ha
  have h2 := (posSemidef_le_smul_one_iff_spectralNorm
    (partialTraceOut_posSemidef (Matrix.posSemidef_conjTranspose_mul_self (K * B)))
    (mul_nonneg ht hs0)).mp hbt
  have h3 : S_param U ≤ Real.sqrt (spectralNorm (partialTraceOut X) *
      spectralNorm (partialTraceOut ((K * B)ᴴ * (K * B)))) := by
    apply le_trans (prop_sdp_weak_duality U)
    rw [prop_sdp_fact_eq, hX, hY]
    apply csInf_le
    · refine ⟨0, ?_⟩
      rintro _ ⟨_,_,_,_,rfl⟩
      exact Real.sqrt_nonneg _
    · exact ⟨m,L,R,hLR,rfl⟩
  have h4 := h3.trans (Real.sqrt_le_sqrt (mul_le_mul h1 h2 (spectralNorm_nonneg _) hs0))
  have h5 := (Real.le_sqrt hs0 (mul_nonneg hs0 (mul_nonneg ht hs0))).mp h4
  have h6 : 1 ≤ t := by
    apply le_of_mul_le_mul_right _ (show 0 < S_param U ^ 2 by nlinarith)
    nlinarith
  dsimp [t] at h6
  nlinarith [spectralNorm_nonneg K]

omit [DecidableEq α] [Nonempty α] in
private lemma contraction_bounds {K : Matrix (α × α) (β × β) ℂ}
    (hk : (1 - Kᴴ * K).PosSemidef) (hn : spectralNorm K = 1) :
    1 ≤ frobNormSq K ∧ frobNormSq K ≤ K.rank := by
  have hp := Matrix.posSemidef_conjTranspose_mul_self K
  have he : ∀ i, hp.isHermitian.eigenvalues i ≤ 1 :=
    eig_le_of_posSemidef_le_smul_one hp (by simpa using hk)
  have hsum : frobNormSq K = ∑ i, hp.isHermitian.eigenvalues i := by
    rw [frobNormSq_eq_trace_conjTranspose_mul_re]
    simpa [Complex.re_sum] using congr_arg Complex.re hp.isHermitian.trace_eq_sum_eigenvalues
  constructor
  · have h : spectralNorm K ≤ Real.sqrt (frobNormSq K) := by
      apply csSup_le (Set.range_nonempty _)
      rintro _ ⟨i,rfl⟩
      apply Real.sqrt_le_sqrt
      rw [hsum]
      exact Finset.single_le_sum (fun j _ => hp.eigenvalues_nonneg j) (Finset.mem_univ i)
    rw [hn] at h
    simpa using (Real.le_sqrt (by norm_num) (frobNormSq_nonneg K)).mp h
  · have hr : (Kᴴ * K).rank ≤ K.rank := Matrix.rank_mul_le_right _ _
    apply le_trans _ (Nat.cast_le.mpr hr)
    rw [hp.isHermitian.rank_eq_card_non_zero_eigs, Fintype.card_subtype, hsum]
    rw [← Finset.sum_filter_of_ne (p := fun i => hp.isHermitian.eigenvalues i ≠ 0)
      (by intro i _ h; exact h)]
    exact (Finset.sum_le_sum (fun i _ => he i)).trans (by simp)

omit [Nonempty α] [Nonempty β] in
private lemma pad_kron {X X' : Matrix (α × α) (α × α) ℂ}
    {Y Y' : Matrix (β × β) (β × β) ℂ} (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (ha : (X' - X).PosSemidef) (hb : (Y' - Y).PosSemidef) :
    (kron X' Y' - kron X Y).PosSemidef := by
  have hy' : Y'.PosSemidef := by simpa using hb.add hy
  convert (kron_posSemidef ha hy').add (kron_posSemidef hx hb) using 1
  ext i j
  simp [kron]
  ring

omit [Nonempty α] [Nonempty β] in
lemma ppt_pair {U : Matrix (α × β) (α × β) ℂ}
    {P N : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ}
    (hp : P.PosSemidef) (hn : N.PosSemidef)
    (hp' : (partialTransposeB P).PosSemidef) (hn' : (partialTransposeB N).PosSemidef)
    {d e : ℝ} (hd : 0 < d) (he : 0 < e)
    (ht : partialTraceOutBip (P + N) = (d : ℂ) • 1)
    (hj : P - N = (e : ℂ) • choiMat U) :
    gammaPPT U ≤ d / e := by
  let a : ℂ := ((d⁻¹ : ℝ) : ℂ)
  have ha : 0 ≤ a := Complex.zero_le_real.mpr (by positivity)
  let M := a • (P - N)
  have h : IsSignedPPT M := by
    refine ⟨2, ![a • P, a • N], ![1,-1], ?_, ?_, ?_, ?_⟩
    · intro z; fin_cases z
      · exact ⟨hp.smul ha, hp'.smul ha⟩
      · exact ⟨hn.smul ha, hn'.smul ha⟩
    · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ← smul_add]
      rw [show partialTraceOutBip (a • (P + N)) = a • partialTraceOutBip (P + N) by
            ext i j; simp [partialTraceOutBip, Finset.mul_sum], ht, smul_smul]
      simp [a, hd.ne']
    · intro z; fin_cases z <;> norm_num
    · simp [M, Fin.sum_univ_two, smul_sub, sub_eq_add_neg]
  have hg : choiMat U = ∑ i : Fin 1, ((d / e : ℝ) : ℂ) • M := by
    simp only [Fin.sum_univ_one, M, hj, smul_smul, a, ← Complex.ofReal_mul]
    rw [show d / e * (d⁻¹ * e) = 1 by field_simp, Complex.ofReal_one, one_smul]
  simpa [gammaPPT, Fin.sum_univ_one, abs_of_pos (div_pos hd he)] using
    gammaOp_le_of_decomp (F := IsSignedPPT) (fun _ : Fin 1 => d / e) (fun _ => M) (fun _ => h) hg

private lemma ppt_sandwich {U : Matrix (α × β) (α × β) ℂ} (hU : IsUnitary U)
    {b : ℝ} (hb : 1 ≤ b)
    {T : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ}
    (hT : T.PosSemidef) (hpt : (partialTransposeB T).PosSemidef)
    (h1 : (partialTransposeB T + partialTransposeB (choiMat U)).PosSemidef)
    (h2 : (partialTransposeB T - partialTransposeB (choiMat U)).PosSemidef)
    (h3 : ((b : ℂ) • T - choiMat U).PosSemidef)
    (h4 : partialTraceOutBip T = ((S_param U ^ 2 : ℝ) : ℂ) • 1) :
    gammaPPT U ≤ L_e U + 2 * (b - S_param U ^ 2) / (b + 1) := by
  let P := (b : ℂ) • (T + choiMat U)
  let N := (b : ℂ) • T - choiMat U
  have hb0 : 0 ≤ b := by linarith
  have hp : P.PosSemidef := (hT.add (ketbra_posSemidef _)).smul (Complex.zero_le_real.mpr hb0)
  have hp' : (partialTransposeB P).PosSemidef := h1.smul (Complex.zero_le_real.mpr hb0)
  have hn' : (partialTransposeB N).PosSemidef := by
    convert (hpt.smul (Complex.zero_le_real.mpr (sub_nonneg.mpr hb))).add h2 using 1
    ext i j
    simp [N, partialTransposeB]
    ring
  have hs := S_param_ge_one hU
  let d := 2 * b * (S_param U ^ 2) + b - 1
  have hd : 0 < d := by
    dsimp [d]
    nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ S_param U ^ 2 by nlinarith) hb0]
  have ht : partialTraceOutBip (P + N) = (d : ℂ) • 1 := by
    have h : P + N = ((2*b : ℝ) : ℂ) • T + ((b-1 : ℝ) : ℂ) • choiMat U := by
      ext i j; simp [P,N]; ring
    rw [h]
    have eq : ∀ (a c : ℂ), partialTraceOutBip (a • T + c • choiMat U) =
        a • partialTraceOutBip T + c • partialTraceOutBip (choiMat U) := by
      intro a c
      ext i j
      simp [partialTraceOutBip, Finset.sum_add_distrib, Finset.mul_sum]
    rw [eq, h4, partialTraceOutBip_choiMat hU, smul_smul, ← add_smul]
    congr 1
    simp [d]; ring
  have hj : P - N = ((b+1 : ℝ) : ℂ) • choiMat U := by
    ext i j; simp [P,N]; ring
  apply le_trans (ppt_pair hp h3 hp' hn' hd (by linarith : 0 < b + 1) ht hj)
  apply le_of_eq
  unfold d L_e
  field_simp
  ring

/-- Theorem 2(a), using the optimal supported contraction from Proposition 1. -/
theorem thm_ppt_tight {U : Matrix (α × β) (α × β) ℂ} (hU : IsUnitary U) :
    ∃ (X : Matrix (α × α) (α × α) ℂ) (Y : Matrix (β × β) (β × β) ℂ)
      (hx : X.PosSemidef) (hy : Y.PosSemidef) (K : Matrix (α × α) (β × β) ℂ),
      realign U = posSemidefSqrt hx * K * posSemidefSqrt hy ∧
      ((S_param U : ℂ) • 1 - partialTraceOut X).PosSemidef ∧
      ((S_param U : ℂ) • 1 - partialTraceOut Y).PosSemidef ∧
      spectralNorm K = 1 ∧ S_param U ^ 2 ≤ frobNormSq K ∧ frobNormSq K ≤ opSchmidtRank U ∧
      L_e U ≤ gammaPPT U ∧
      gammaPPT U ≤ L_e U + 2 * (frobNormSq K - S_param U ^ 2) / (frobNormSq K + 1) ∧
      L_e U + 2 * (frobNormSq K - S_param U ^ 2) / (frobNormSq K + 1) ≤
        L_e U + 2 * ((opSchmidtRank U : ℝ) - S_param U ^ 2) / ((opSchmidtRank U : ℝ) + 1) ∧
      (S_param U ^ 2 = frobNormSq K → gammaPPT U = L_e U) ∧
      (S_param U ^ 2 = opSchmidtRank U → gammaPPT U = L_e U) := by
  obtain ⟨X,Y,hx,hy,K,hf,hk,_,ha,hb,hm,hp,hj,hr⟩ := exists_optimal_factorization U
  have hn := optimal_norm hU hx hy hf hk ha hb
  obtain ⟨hb1,hbr⟩ := contraction_bounds hk hn
  have hbr' : frobNormSq K ≤ opSchmidtRank U := hbr.trans (Nat.cast_le.mpr hr)
  obtain ⟨X',hX,hx'⟩ := pad_local ha
  obtain ⟨Y',hY,hy'⟩ := pad_local hb
  have hx1 : X'.PosSemidef := by simpa using hX.add hx
  have hy1 : Y'.PosSemidef := by simpa using hY.add hy
  have hd := pad_kron hx hy hX hY
  have hd' := pad_kron hx hy.transpose hX (show (Y'ᵀ - Yᵀ).PosSemidef by
    simpa using hY.transpose)
  have hle := (thm_sep_collapse_single hU).2.1
  have hbound : gammaPPT U ≤ L_e U + 2 * (frobNormSq K - S_param U ^ 2) / (frobNormSq K + 1) := by
    apply ppt_sandwich hU hb1 (kron_posSemidef hx1 hy1.transpose)
    · rw [partialTransposeB_kron, Matrix.transpose_transpose]
      exact kron_posSemidef hx1 hy1
    · rw [partialTransposeB_kron, Matrix.transpose_transpose]
      simpa only [← add_assoc, sub_add_cancel] using hd.add hp
    · rw [partialTransposeB_kron, Matrix.transpose_transpose]
      simpa only [← add_sub_assoc, sub_add_cancel] using hd.add hm
    · have h := (hd'.smul (Complex.zero_le_real.mpr (frobNormSq_nonneg K))).add hj
      simpa only [smul_sub, ← add_sub_assoc, sub_add_cancel] using h
    · have hyt : partialTraceOut Y'ᵀ = (partialTraceOut Y')ᵀ := rfl
      rw [partialTraceOutBip_kron, hx', hyt, hy', Matrix.transpose_smul, Matrix.transpose_one]
      ext ⟨a,b⟩ ⟨i,j⟩
      by_cases h : a = i <;> by_cases k : b = j <;> simp [kron, h,k,Matrix.one_apply, pow_two]
  have hs : S_param U ^ 2 ≤ frobNormSq K := by
    have h0 : 0 ≤ 2 * (frobNormSq K - S_param U ^ 2) / (frobNormSq K + 1) := by linarith
    have h1 := (le_div_iff₀ (show 0 < frobNormSq K + 1 by linarith)).mp h0
    linarith
  have heq : S_param U ^ 2 = frobNormSq K → gammaPPT U = L_e U := by
    intro h
    exact le_antisymm (by simpa [h] using hbound) hle
  refine ⟨X,Y,hx,hy,K,hf,ha,hb,hn,hs,hbr',hle,hbound,?_,heq,fun h => heq (by linarith)⟩
  apply add_le_add_right
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right hbr' (sq_nonneg (S_param U))]

end InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunication
