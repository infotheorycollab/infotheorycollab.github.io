import InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunicationSupport.PPTStructure
import InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunicationSupport.BinaryLower
import InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunicationSupport.ControlledHierarchy

/-! Binary controlled-unitary signed instruments with angle-dependent weights. -/
open scoped Matrix ComplexOrder
namespace InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunication

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

private def localDiff (M : Matrix (α × α) (α × α) ℂ) : Prop :=
  ∃ X Y : Matrix (α × α) (α × α) ℂ, X.PosSemidef ∧ Y.PosSemidef ∧
    partialTraceOut (X + Y) = 1 ∧ M = X - Y

private lemma localDiff.product {M : Matrix (α × α) (α × α) ℂ}
    {N : Matrix (β × β) (β × β) ℂ} (hm : localDiff M) (hn : localDiff N) :
    IsSignedLO (kron M N) := by
  obtain ⟨A,B,ha,hb,ht,rfl⟩ := hm
  obtain ⟨C,D,hc,hd,hu,rfl⟩ := hn
  refine ⟨2,2,![A,B],![C,D],fun i j => if i = j then 1 else -1,
    fun i => by fin_cases i <;> assumption, by simpa [Fin.sum_univ_two] using ht,
    fun i => by fin_cases i <;> assumption, by simpa [Fin.sum_univ_two] using hu,
    fun i j => by fin_cases i <;> fin_cases j <;> norm_num,?_⟩
  ext a b
  simp [Fin.sum_univ_two,kron]; ring

variable [Nonempty α] [Nonempty β]

private lemma local_diff_of_le {X Y : Matrix (α × α) (α × α) ℂ}
    (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (ht : (1 - partialTraceOut (X+Y)).PosSemidef) : localDiff (X-Y) := by
  obtain ⟨Z,hz,htz⟩ := pad_local (X := X+Y) (s := 1) (by simpa)
  let W := (((2 : ℝ)⁻¹ : ℝ) : ℂ) • (Z - (X + Y))
  have hw : W.PosSemidef := hz.smul (Complex.zero_le_real.mpr (by norm_num))
  refine ⟨X+W,Y+W,hx.add hw,hy.add hw,?_,by abel⟩
  have he : (X+W)+(Y+W) = Z := by
    ext i j; simp [W]; ring
  rw [he,htz,Complex.ofReal_one,one_smul]

private lemma local_diff_zero {X : Matrix (α × α) (α × α) ℂ}
    (hx : X.PosSemidef) (ht : (1 - partialTraceOut X).PosSemidef) : localDiff X := by
  simpa using local_diff_of_le hx Matrix.PosSemidef.zero (by simpa)

private def mixedTerm (U V : Matrix α α ℂ) (z : ℂ) :=
  star z • vecOuter (krausVec U) (krausVec V) + z • vecOuter (krausVec V) (krausVec U)

private lemma mixed_local (U V : Matrix α α ℂ) {z : ℂ} (hz : z * star z = 1)
    {p q t : ℝ} (ht : 0 < t)
    (h : (((t/2 : ℝ) : ℂ) • 1 - (((p^2 : ℝ) : ℂ) • (Uᴴ*U) +
      ((q^2 : ℝ) : ℂ) • (Vᴴ*V))).PosSemidef) :
    localDiff (((2*p*q/t : ℝ) : ℂ) • mixedTerm U V z) := by
  let A := (p : ℂ) • U
  let B := (q : ℂ) • V
  let X := ((t⁻¹ : ℝ) : ℂ) • krausChoi (A + z • B)
  let Y := ((t⁻¹ : ℝ) : ℂ) • krausChoi (A + (-z) • B)
  have hx : X.PosSemidef := (krausChoi_posSemidef _).smul
    (Complex.zero_le_real.mpr (by positivity))
  have hy : Y.PosSemidef := (krausChoi_posSemidef _).smul
    (Complex.zero_le_real.mpr (by positivity))
  have hxy : X+Y = ((2/t : ℝ) : ℂ) • (((p^2 : ℝ) : ℂ) • krausChoi U +
      ((q^2 : ℝ) : ℂ) • krausChoi V) := by
    unfold X Y
    rw [krausChoi_add_smul,krausChoi_add_smul,star_neg,neg_mul_neg,hz]
    unfold A B
    rw [krausChoi_smul,krausChoi_smul]
    ext i j; simp; ring
  have hd : ((2*p*q/t : ℝ) : ℂ) • mixedTerm U V z = X-Y := by
    unfold X Y
    rw [krausChoi_add_smul,krausChoi_add_smul,star_neg,neg_mul_neg,hz]
    ext i j; simp [mixedTerm,A,B,vecOuter,krausVec]; ring
  rw [hd]
  apply local_diff_of_le hx hy
  rw [hxy]
  have he : partialTraceOut (((2/t : ℝ) : ℂ) • (((p^2 : ℝ) : ℂ) • krausChoi U +
      ((q^2 : ℝ) : ℂ) • krausChoi V)) =
      ((2/t : ℝ) : ℂ) • (((p^2 : ℝ) : ℂ) • partialTraceOut (krausChoi U) +
      ((q^2 : ℝ) : ℂ) • partialTraceOut (krausChoi V)) := by
    ext i j
    simp [partialTraceOut,Finset.sum_add_distrib,Finset.mul_sum,mul_add]
  rw [he,partialTraceOut_krausChoi,partialTraceOut_krausChoi]
  have h1 := h.transpose.smul (Complex.zero_le_real.mpr (show 0 ≤ 2/t by positivity))
  rw [Matrix.transpose_sub,Matrix.transpose_smul,Matrix.transpose_one,smul_sub,smul_smul,
    ← Complex.ofReal_mul,show 2/t*(t/2) = 1 by field_simp,Complex.ofReal_one,one_smul,
    Matrix.transpose_add,Matrix.transpose_smul,Matrix.transpose_smul] at h1
  exact h1

omit [Nonempty α] [Nonempty β] in
lemma targetE_complete {V : Fin 2 → Matrix β β ℂ} (hv : ∀ i, IsUnitary (V i))
    {w : ℂ} (hw : w * star w = 1) :
    (targetE V w 0)ᴴ * targetE V w 0 + (targetE V w 1)ᴴ * targetE V w 1 = 1 := by
  unfold IsUnitary at hv
  simp only [targetE,binSign,Fin.isValue, Fin.reduceEq,↓reduceIte,
    Matrix.conjTranspose_smul,Matrix.conjTranspose_add,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.add_mul,Matrix.mul_add,hv 0,hv 1,star_mul,star_inv₀,star_ofNat,star_one,star_neg]
  ext i j
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.add_apply]
  linear_combination ((1 : Matrix β β ℂ) i j / 2) * hw

private def mainBranch (A : Fin 2 → Matrix α α ℂ) (E : Fin 2 → Matrix β β ℂ) :=
  ∑ i, kron (krausChoi (A i)) (krausChoi (E i))

private noncomputable def crossBranch (A : Fin 2 → Matrix α α ℂ) (E : Fin 2 → Matrix β β ℂ)
    (s : ℝ) (z : ℂ) :=
  kron ((2 : ℂ)⁻¹ • mixedTerm (A 0) (A 1) z)
    (((s⁻¹ : ℝ) : ℂ) • mixedTerm (E 0) (E 1) (star z))

omit [Nonempty α] [Nonempty β] in
private lemma binary_choi_split (A : Fin 2 → Matrix α α ℂ) (E : Fin 2 → Matrix β β ℂ)
    {s : ℝ} (hs : 0 < s) : choiMat (controlledUnitary A E) =
    mainBranch A E + (s : ℂ) • crossBranch A E s 1 + (s : ℂ) • crossBranch A E s Complex.I := by
  have h : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  rw [choiMat_controlledUnitary]
  ext i j
  simp [mainBranch,crossBranch, Fin.sum_univ_two, mixedTerm, kron,krausChoi,ketbra,vecOuter]
  field_simp
  ring_nf
  simp [Complex.I_sq]
  ring

private lemma cross_signed {A : Fin 2 → Matrix α α ℂ} (ha : ∀ i, IsUnitary (A i))
    {E : Fin 2 → Matrix β β ℂ} {s a b : ℝ} (hs : 0 < s) (he : s = 2*a*b)
    (ht : ((((s^2 / 2 : ℝ) : ℂ)) • 1 -
      (((b^2 : ℝ) : ℂ) • ((E 0)ᴴ * E 0) + ((a^2 : ℝ) : ℂ) • ((E 1)ᴴ * E 1))).PosSemidef)
    {z : ℂ} (hz : z * star z = 1) :
    IsSignedLO (crossBranch A E s z) := by
  apply localDiff.product
  · have h := mixed_local (A 0) (A 1) hz (p := 1) (q := 1) (t := 4)
      (by norm_num) (by
        rw [ha 0,ha 1,← add_smul]; norm_num; exact Matrix.PosSemidef.zero)
    norm_num at h ⊢
    exact h
  · have hz' : star z * star (star z) = 1 := by rw [star_star,mul_comm,hz]
    have h := mixed_local (E 0) (E 1) hz' (p := b) (q := a) (t := s^2)
      (by positivity) ht
    rwa [show 2 * b * a / s^2 = s⁻¹ by
      rw [show 2 * b * a = s by rw [he]; ring]; field_simp] at h

omit [Nonempty α] [Nonempty β] in
private lemma main_reverse {A : Fin 2 → Matrix α α ℂ} (ha : ∀ i, IsUnitary (A i))
    {E : Fin 2 → Matrix β β ℂ} (he : (E 0)ᴴ * E 0 + (E 1)ᴴ * E 1 = 1) :
    IsSignedLOCC_BA (mainBranch A E) := by
  refine ⟨1,2,fun i => krausChoi (E i),fun i _ => krausChoi (A i),fun _ _ => 1,
    fun _ => krausChoi_posSemidef _,?_,fun _ _ => krausChoi_posSemidef _,?_,
    fun _ _ => by norm_num,?_⟩
  · rw [partialTraceOut_sum,Fin.sum_univ_two, partialTraceOut_krausChoi,
      partialTraceOut_krausChoi, ← Matrix.transpose_add,he,Matrix.transpose_one]
  · intro i; rw [Fintype.sum_unique,partialTraceOut_krausChoi,ha i,Matrix.transpose_one]
  · simp [mainBranch]

omit [Nonempty α] [Nonempty β] in
private lemma main_local {A : Fin 2 → Matrix α α ℂ} (ha : ∀ i, IsUnitary (A i))
    {E : Fin 2 → Matrix β β ℂ} (he : (E 0)ᴴ * E 0 + (E 1)ᴴ * E 1 = 1) :
    IsSignedLO (kron (krausChoi (A 0)) (krausChoi (E 0) + krausChoi (E 1))) ∧
    localDiff ((2 : ℂ)⁻¹ • (krausChoi (A 1) - krausChoi (A 0))) := by
  have h1 : localDiff (krausChoi (A 0)) := by
    refine ⟨_,0,krausChoi_posSemidef _,Matrix.PosSemidef.zero,?_,(sub_zero _).symm⟩
    rw [add_zero,partialTraceOut_krausChoi,ha 0,Matrix.transpose_one]
  have h2 : localDiff (krausChoi (E 0) + krausChoi (E 1)) := by
    refine ⟨_,0,(krausChoi_posSemidef _).add (krausChoi_posSemidef _),
      Matrix.PosSemidef.zero,?_,(sub_zero _).symm⟩
    rw [add_zero,show partialTraceOut (krausChoi (E 0) + krausChoi (E 1)) =
        partialTraceOut (krausChoi (E 0)) + partialTraceOut (krausChoi (E 1)) by
          ext i j; simp [partialTraceOut,Finset.sum_add_distrib],partialTraceOut_krausChoi,
        partialTraceOut_krausChoi,← Matrix.transpose_add,he,Matrix.transpose_one]
  refine ⟨h1.product h2,_,_,(krausChoi_posSemidef _).smul (show 0 ≤ (2 : ℂ)⁻¹ by simp),
    (krausChoi_posSemidef _).smul (show 0 ≤ (2 : ℂ)⁻¹ by simp),?_,smul_sub _ _ _⟩
  rw [show partialTraceOut ((2 : ℂ)⁻¹ • krausChoi (A 1) + (2 : ℂ)⁻¹ • krausChoi (A 0)) =
      (2 : ℂ)⁻¹ • (partialTraceOut (krausChoi (A 1)) + partialTraceOut (krausChoi (A 0))) by
        ext i j; simp [partialTraceOut,Finset.sum_add_distrib,Finset.mul_sum,mul_add],
      partialTraceOut_krausChoi,partialTraceOut_krausChoi,ha 1,ha 0,Matrix.transpose_one]
  rw [smul_add, ← add_smul]
  norm_num

private lemma main_binary_bound {A : Fin 2 → Matrix α α ℂ} (ha : ∀ i, IsUnitary (A i))
    {E : Fin 2 → Matrix β β ℂ} (he : (E 0)ᴴ * E 0 + (E 1)ᴴ * E 1 = 1)
    {b : ℝ} (hb : 0 < b)
    (hbound :
      (((b^2 : ℝ) : ℂ) • (1 : Matrix β β ℂ) - (E 1)ᴴ * E 1).PosSemidef ∨ b^2 = 1/2) :
    ∃ X Y, IsSignedLO X ∧ IsSignedLO Y ∧ mainBranch A E = X + ((2*b^2 : ℝ) : ℂ) • Y := by
  obtain ⟨h1,h2⟩ := main_local ha he
  rcases hbound with h|h
  · have h3 : localDiff ((((b^2 : ℝ)⁻¹ : ℝ) : ℂ) • krausChoi (E 1)) := by
      apply local_diff_zero ((krausChoi_posSemidef _).smul
        (Complex.zero_le_real.mpr (by positivity)))
      have h4 := h.transpose.smul (Complex.zero_le_real.mpr (inv_nonneg.mpr (sq_nonneg b)))
      rw [Matrix.transpose_sub,Matrix.transpose_smul,Matrix.transpose_one,smul_sub,smul_smul,
        ← Complex.ofReal_mul,inv_mul_cancel₀ (by positivity),Complex.ofReal_one,one_smul] at h4
      rw [show partialTraceOut ((((b^2 : ℝ)⁻¹ : ℝ) : ℂ) • krausChoi (E 1)) =
          ((((b^2 : ℝ)⁻¹ : ℝ) : ℂ)) • partialTraceOut (krausChoi (E 1)) by
            ext i j; simp [partialTraceOut, Finset.mul_sum],partialTraceOut_krausChoi]
      exact h4
    refine ⟨_,_,h1,h2.product h3,?_⟩
    ext i j
    have hb' : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
    simp [mainBranch,Fin.sum_univ_two,kron]; field_simp; ring
  · have h3 : localDiff (krausChoi (E 1) - krausChoi (E 0)) := by
      refine ⟨_,_,krausChoi_posSemidef _,krausChoi_posSemidef _,?_,rfl⟩
      rw [add_comm,show partialTraceOut (krausChoi (E 0) + krausChoi (E 1)) =
          partialTraceOut (krausChoi (E 0)) + partialTraceOut (krausChoi (E 1)) by
            ext i j; simp [partialTraceOut,Finset.sum_add_distrib],partialTraceOut_krausChoi,
          partialTraceOut_krausChoi,← Matrix.transpose_add,he,Matrix.transpose_one]
    have h4 : localDiff ((2 : ℂ)⁻¹ • krausChoi (A 1) + (2 : ℂ)⁻¹ • krausChoi (A 0)) := by
      apply local_diff_zero (((krausChoi_posSemidef _).smul (by simp)).add
        ((krausChoi_posSemidef _).smul (by simp)))
      rw [show partialTraceOut ((2 : ℂ)⁻¹ • krausChoi (A 1) + (2 : ℂ)⁻¹ • krausChoi (A 0)) =
          (2 : ℂ)⁻¹ • (partialTraceOut (krausChoi (A 1)) + partialTraceOut (krausChoi (A 0))) by
            ext i j; simp [partialTraceOut,Finset.sum_add_distrib,Finset.mul_sum,mul_add],
          partialTraceOut_krausChoi,partialTraceOut_krausChoi,ha 1,ha 0,Matrix.transpose_one,
          smul_add, ← add_smul]
      norm_num <;> exact Matrix.PosSemidef.zero
    have h5 : localDiff (krausChoi (E 0) + krausChoi (E 1)) := by
      apply local_diff_zero ((krausChoi_posSemidef _).add (krausChoi_posSemidef _))
      rw [show partialTraceOut (krausChoi (E 0) + krausChoi (E 1)) =
          partialTraceOut (krausChoi (E 0)) + partialTraceOut (krausChoi (E 1)) by
            ext i j; simp [partialTraceOut,Finset.sum_add_distrib],partialTraceOut_krausChoi,
          partialTraceOut_krausChoi,← Matrix.transpose_add,he,Matrix.transpose_one,sub_self]
      exact Matrix.PosSemidef.zero
    refine ⟨_,_,h4.product h5,h2.product h3,?_⟩
    rw [h]; ext i j
    simp [mainBranch,Fin.sum_univ_two,kron]; ring

private lemma binary_slack {E : Fin 2 → Matrix β β ℂ}
    (he : (E 0)ᴴ * E 0 + (E 1)ᴴ * E 1 = 1)
    {a b c : ℝ} (hc : 0 ≤ c) (ha2 : a^2 = (1+c)/2) (hb2 : b^2 = (1-c)/2)
    (h : (((b^2 : ℝ) : ℂ) • (1 : Matrix β β ℂ) - (E 1)ᴴ * E 1).PosSemidef ∨ c = 0) :
    (((((2*a*b)^2/2 : ℝ) : ℂ)) • (1 : Matrix β β ℂ) -
      (((b^2 : ℝ) : ℂ) • ((E 0)ᴴ * E 0) + ((a^2 : ℝ) : ℂ) • ((E 1)ᴴ * E 1))).PosSemidef := by
  have h0 : ((c : ℂ) • (((b^2 : ℝ) : ℂ) • (1 : Matrix β β ℂ) - (E 1)ᴴ * E 1)).PosSemidef := by
    rcases h with h|rfl
    · exact h.smul (Complex.zero_le_real.mpr hc)
    · rw [Complex.ofReal_zero,zero_smul]; exact Matrix.PosSemidef.zero
  convert h0 using 1
  rw [show (E 0)ᴴ * E 0 = 1 - (E 1)ᴴ * E 1 from eq_sub_of_add_eq he,
    show (2*a*b)^2/2 = 2 * a^2 * b^2 by ring, ha2,hb2]
  ext i j; simp; ring

set_option maxHeartbeats 1800000 in
theorem binary_upper {P : Fin 2 → Matrix α α ℂ} (hp : IsOrthogonalProjectors P)
    {V : Fin 2 → Matrix β β ℂ} (hv : ∀ i, IsUnitary (V i))
    {w : ℂ} (hw : w * star w = 1) {c a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c)
    (ha2 : a ^ 2 = (1 + c)/2) (hb2 : b ^ 2 = (1 - c)/2)
    (h : (((b^2 : ℝ) : ℂ) • (1 : Matrix β β ℂ) - (targetE V w 1)ᴴ * targetE V w 1).PosSemidef ∨ c = 0) :
    gammaLOCC_BA (controlledUnitary P V) ≤ 1 + 2 * (2*a*b) ∧
    gammaLO (controlledUnitary P V) ≤ 2 - c + 2 * (2*a*b) := by
  let A := controlW P w
  let E := targetE V w
  let s := 2*a*b
  have hs : 0 < s := by unfold s; positivity
  have hA : ∀ i, IsUnitary (A i) := controlW_unitary hp hw
  have hE := targetE_complete hv hw
  have ht := binary_slack hE hc ha2 hb2 h
  have h1 := cross_signed hA hs (show s = 2*a*b from rfl) ht (show (1 : ℂ) * star 1 = 1 by simp)
  have h2 := cross_signed hA hs (show s = 2*a*b from rfl) ht
    (show Complex.I * star Complex.I = 1 by simp)
  have h3 := main_reverse hA hE
  rw [binary_expansion P V hw]
  constructor
  · have h4 := isSignedLO_imp_isSignedLOCC_BA h1
    have h5 := isSignedLO_imp_isSignedLOCC_BA h2
    apply le_trans (gammaOp_le_of_decomp (F := IsSignedLOCC_BA)
      ![1,s,s] ![mainBranch A E,crossBranch A E s 1,crossBranch A E s Complex.I]
      (fun i => by fin_cases i <;> assumption) ?_)
    · simp [Fin.sum_univ_three,abs_of_pos hs]; unfold s; linarith
    · simpa [Fin.sum_univ_three,add_assoc] using binary_choi_split A E hs
  · obtain ⟨X,Y,hx,hy,hxy⟩ := main_binary_bound hA hE hb (h.imp_right (by intro h0; rw [hb2,h0]; ring))
    apply le_trans (gammaOp_le_of_decomp (F := IsSignedLO)
      ![1,2*b^2,s,s] ![X,Y,crossBranch A E s 1,crossBranch A E s Complex.I]
      (fun i => by fin_cases i <;> assumption) ?_)
    · simp [Fin.sum_univ_succ,abs_of_pos hs,abs_of_pos (show 0 < 2*b^2 by positivity)]
      unfold s; nlinarith
    · have hchoi := binary_choi_split A E hs
      rw [hxy] at hchoi
      simpa [Fin.sum_univ_succ, add_assoc,-Complex.ofReal_mul,-Complex.ofReal_pow] using hchoi

theorem binary_hierarchy {P : Fin 2 → Matrix α α ℂ} (hp : IsOrthogonalProjectors P)
    (hn : ∀ i, P i ≠ 0) {V : Fin 2 → Matrix β β ℂ} (hv : ∀ i, IsUnitary (V i))
    {w : ℂ} (hw : w * star w = 1) {c a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c)
    (ha2 : a ^ 2 = (1 + c)/2) (hb2 : b ^ 2 = (1 - c)/2)
    {ρ : Matrix β β ℂ} (hρ : IsDensityMatrix ρ)
    (ho : w * (ρ * ((V 0)ᴴ * V 1)).trace = (c : ℂ))
    (h : (((b^2 : ℝ) : ℂ) • (1 : Matrix β β ℂ) - (targetE V w 1)ᴴ * targetE V w 1).PosSemidef ∨ c = 0) :
    let U := controlledUnitary P V
    let m := 1 + 2 * (2*a*b)
    L_e U = m ∧ gammaPPT U = m ∧ gammaSEP U = m ∧ gammaLOCC U = m ∧
      gammaLOCC_BA U = m ∧ gammaLO U ≤ 2 - c + 2 * (2*a*b) := by
  let U := controlledUnitary P V
  have hL := binary_lower hp hn hv hw ha hb ha2 hb2 hρ ho
  obtain ⟨h5,h6⟩ := binary_upper hp hv hw ha hb hc ha2 hb2 h
  obtain ⟨_,hPpt,hSep,_,_⟩ := thm_sep_collapse_single (controlled_unitary P V hp hv)
  obtain ⟨k,d,M,hM,hJ⟩ := exists_lo_decomp_of_controlled P V hp hv
  have h1 : gammaSEP U ≤ gammaLOCC U :=
    gammaOp_mono (fun _ => isSignedLOCC_imp_isSignedSEP)
      ⟨k,d,M,fun i => isSignedLO_imp_isSignedLOCC (hM i),hJ⟩
  have h3 : gammaLOCC U ≤ gammaLOCC_BA U :=
    gammaOp_mono (fun _ => isSignedLOCC_BA_imp_isSignedLOCC)
      ⟨k,d,M,fun i => isSignedLO_imp_isSignedLOCC_BA (hM i),hJ⟩
  have h4 := h3.trans h5
  have h7 := hL.trans (hPpt.trans (hSep.trans h1))
  exact ⟨le_antisymm (hPpt.trans (hSep.trans (h1.trans h4))) hL,
    le_antisymm (hSep.trans (h1.trans h4)) (hL.trans hPpt),
    le_antisymm (h1.trans h4) (hL.trans (hPpt.trans hSep)),
    le_antisymm h4 h7, le_antisymm h5 (h7.trans h3), h6⟩


/-- Real polarization of two product gates has a two-instrument decomposition. -/
lemma signed_polarization {A C : Matrix α α ℂ} {B D : Matrix β β ℂ}
    (ha : IsUnitary A) (hb : IsUnitary B) (hc : IsUnitary C) (hd : IsUnitary D) :
    ∃ X Y, IsSignedLO X ∧ IsSignedLO Y ∧
      vecOuter (choiVec (kron A B)) (choiVec (kron C D)) +
      vecOuter (choiVec (kron C D)) (choiVec (kron A B)) = (2 : ℂ) • (X + Y) := by
  let P := ![A,C]
  let V := ![B,D]
  have hp : ∀ i, IsUnitary (P i) := fun i => by fin_cases i <;> assumption
  have ht : ((((2:ℝ)^2 / 2 : ℝ) : ℂ) • (1 : Matrix β β ℂ) -
      (((1^2 : ℝ) : ℂ) • ((V 0)ᴴ * V 0) + ((1^2 : ℝ) : ℂ) • ((V 1)ᴴ * V 1))).PosSemidef := by
    rw [show (V 0)ᴴ * V 0 = 1 from hb,show (V 1)ᴴ * V 1 = 1 from hd,← add_smul]
    norm_num
    exact Matrix.PosSemidef.zero
  have h {z : ℂ} (hz : z * star z = 1) := cross_signed hp (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ) = 2*1*1) ht hz
  refine ⟨_,_,h (show (1:ℂ) * star 1 = 1 by simp),
    h (show Complex.I * star Complex.I = 1 by simp),?_⟩
  have hsplit := binary_choi_split P V (by norm_num : (0:ℝ)<2)
  rw [Complex.ofReal_ofNat,add_assoc,← smul_add] at hsplit
  rw [eq_sub_of_add_eq' hsplit.symm]
  ext i j
  simp [choiMat,ketbra,vecOuter,choiVec,krausChoi,krausVec,controlledUnitary,
    Fin.sum_univ_two,mainBranch,kron,P,V]
  ring

end InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunication
