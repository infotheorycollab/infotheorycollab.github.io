import InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunicationSupport.BinaryUpper

/-! The clipped shortest arc via supporting lines of the spectral polygon. -/
open scoped Matrix ComplexOrder
namespace InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunication

variable {β : Type*} [Fintype β] [DecidableEq β] [Nonempty β]

/-- A closed circular arc of half-angle θ and centre w̄ on the unit circle
is cut out by Re(wz) ≥ cos θ. Taking the greatest such threshold minimizes
the half-angle. Including zero clips the result at the semicircle. -/
def ClippedArc (z : β → ℂ) (θ : ℝ) : Prop :=
  0 < θ ∧ θ ≤ Real.pi/2 ∧
  IsGreatest {c : ℝ | c = 0 ∨ ∃ w : ℂ, w * star w = 1 ∧ ∀ i, c ≤ (w * z i).re}
    (Real.cos θ)

private lemma supporting_phase (z : β → ℂ) {θ : ℝ} (ha : ClippedArc z θ) :
    ∃ (p : β → ℝ) (w : ℂ), (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
      w * star w = 1 ∧ w * (∑ i, (p i : ℂ) * z i) = (Real.cos θ : ℂ) ∧
      ((∀ i, Real.cos θ ≤ (w * z i).re) ∨ Real.cos θ = 0) := by
  let L : (β → ℝ) →ₗ[ℝ] ℂ := {
    toFun := fun p => ∑ i, (p i : ℂ) * z i
    map_add' := by intros; simp [add_mul,Finset.sum_add_distrib]
    map_smul' := by intros; simp [Complex.real_smul,Finset.mul_sum,mul_assoc] }
  let K := L '' stdSimplex ℝ β
  have hz : ∀ i, z i ∈ K := by
    intro i
    refine ⟨fun j => if j = i then 1 else 0,⟨fun j => by dsimp; split <;> simp, by simp⟩,?_⟩
    simp [L,apply_ite Complex.ofReal,ite_mul]
  have hk : IsCompact K := (isCompact_stdSimplex ℝ β).image L.continuous_of_finiteDimensional
  have hc : Convex ℝ K := (convex_stdSimplex ℝ β).linear_image L
  obtain ⟨x,hx,hm⟩ := exists_norm_eq_iInf_of_complete_convex
    ⟨_,hz (Classical.arbitrary β)⟩ hk.isComplete hc 0
  have hh := (norm_eq_iInf_iff_real_inner_le_zero hc hx).mp hm
  obtain ⟨p,⟨hp,hs⟩,he⟩ := hx
  change ∑ i, (p i : ℂ) * z i = x at he
  have hlo : Real.cos θ ≤ ‖x‖ := by
    rcases ha.2.2.1 with h|⟨w,hw,hwz⟩
    · rw [h]; exact norm_nonneg _
    have hw1 : ‖w‖ = 1 := by
      have h := congrArg norm hw
      rw [norm_mul,norm_star,norm_one] at h
      nlinarith [norm_nonneg w]
    calc
      Real.cos θ = ∑ i, p i * Real.cos θ := by rw [← Finset.sum_mul,hs,one_mul]
      _ ≤ ∑ i, p i * (w * z i).re := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hwz i) (hp i)
      _ = (w * x).re := by
        rw [← he, Finset.mul_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp; ring
      _ ≤ ‖w * x‖ := Complex.re_le_norm _
      _ = ‖x‖ := by rw [norm_mul,hw1,one_mul]
  by_cases hn : x = 0
  · have h0 : Real.cos θ = 0 := le_antisymm (by simpa [hn] using hlo) (ha.2.2.2 (Or.inl rfl))
    exact ⟨p,1,hp,hs,by simp,by simp [he,hn,h0],Or.inr h0⟩
  have hn' : 0 < ‖x‖ := norm_pos_iff.mpr hn
  let w := star x / (‖x‖ : ℂ)
  have hn'' : (‖x‖ : ℂ) ≠ 0 := by positivity
  have hn3 : star x * x = (‖x‖ : ℂ)^2 := by
    rw [Complex.star_def,mul_comm, Complex.mul_conj,Complex.normSq_eq_norm_sq]; norm_cast
  have hw : w * star w = 1 := by
    unfold w
    rw [star_div₀,star_star,show star (‖x‖ : ℂ) = (‖x‖ : ℂ) by simp]
    field_simp
    exact hn3
  have h1 : ∀ i, ‖x‖ ≤ (w * z i).re := by
    intro i
    have h := hh _ (hz i)
    rw [zero_sub,inner_neg_left,inner_sub_right,real_inner_self_eq_norm_sq] at h
    change -((z i * star x).re - ‖x‖^2) ≤ 0 at h
    rw [show w * z i = (z i * star x) / (‖x‖ : ℂ) by unfold w; ring,
      Complex.div_ofReal_re,le_div_iff₀ hn']
    linarith
  have h2 := le_antisymm hlo (ha.2.2.2 (Or.inr ⟨w,hw,h1⟩))
  refine ⟨p,w,hp,hs,hw,?_,Or.inl (by rw [h2]; exact h1)⟩
  rw [he,h2]
  unfold w
  field_simp
  exact hn3


private lemma spectral_slack {V : Fin 2 → Matrix β β ℂ} (hv : ∀ i, IsUnitary (V i))
    {Q : Matrix β β ℂ} (hQ : IsUnitary Q) {z : β → ℂ}
    (hs : (V 0)ᴴ * V 1 = Q * Matrix.diagonal z * Qᴴ)
    {w : ℂ} (hw : w * star w = 1) {c b : ℝ} (hb : b^2 = (1-c)/2)
    (h : ∀ i, c ≤ (w * z i).re) :
    (((b^2 : ℝ) : ℂ) • (1 : Matrix β β ℂ) - (targetE V w 1)ᴴ * targetE V w 1).PosSemidef := by
  let D := Matrix.diagonal fun i => (↑(((w * z i).re - c) / 2) : ℂ)
  have hd : D.PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    exact fun i => Complex.zero_le_real.mpr (div_nonneg (sub_nonneg.mpr (h i)) (by norm_num))
  have hed : D = (4 : ℂ)⁻¹ •
      (w • Matrix.diagonal z + star w • (Matrix.diagonal z)ᴴ - (2 * (c : ℂ)) • 1) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [D,-Complex.mul_re,Complex.re_eq_add_conj]
      <;> ring
    · simp [D,Matrix.diagonal_apply,Matrix.one_apply,hij,Ne.symm hij]
  have hQ' : Q * Qᴴ = 1 := mul_eq_one_comm.mp hQ
  have hx : Q * (Matrix.diagonal z)ᴴ * Qᴴ = (V 1)ᴴ * V 0 := by
    simpa [Matrix.mul_assoc] using congrArg Matrix.conjTranspose hs.symm
  convert hd.mul_mul_conjTranspose_same Q using 1
  rw [hed,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_add,
    Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,hQ',hx,← hs,hb]
  unfold IsUnitary at hv
  simp only [targetE,binSign,one_ne_zero,↓reduceIte,Matrix.conjTranspose_smul,
    Matrix.conjTranspose_add,Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,Matrix.mul_add,
    hv 0,hv 1,star_mul,star_inv₀,star_ofNat,star_neg,star_one]
  ext i j
  simp only [Matrix.smul_apply,Matrix.sub_apply,Matrix.add_apply,smul_eq_mul]
  push_cast
  linear_combination (1 : Matrix β β ℂ) i j / 4 * (congrArg Neg.neg hw)

/-- Theorem 5(a) and the angle-dependent part of (b) in the Cohen–Yu
normal form. Q is the spectral basis of V₀†V₁. -/
theorem thm_binary_arc {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {P : Fin 2 → Matrix α α ℂ} (hp : IsOrthogonalProjectors P)
    (hn : ∀ i, P i ≠ 0) {V : Fin 2 → Matrix β β ℂ} (hv : ∀ i, IsUnitary (V i))
    {Q : Matrix β β ℂ} (hQ : IsUnitary Q) {z : β → ℂ}
    (hs : (V 0)ᴴ * V 1 = Q * Matrix.diagonal z * Qᴴ)
    {θ : ℝ} (ha : ClippedArc z θ) :
    let U := controlledUnitary P V
    let m := 1 + 2 * Real.sin θ
    L_e U = m ∧ gammaPPT U = m ∧ gammaSEP U = m ∧ gammaLOCC U = m ∧
      gammaLOCC_BA U = m ∧ gammaLO U ≤ 2 - Real.cos θ + 2 * Real.sin θ := by
  obtain ⟨p,w,hp0,hp1,hw,he,h⟩ := supporting_phase z ha
  let D := Matrix.diagonal fun i => (p i : ℂ)
  have hd : D.PosSemidef := Matrix.posSemidef_diagonal_iff.mpr fun i =>
    Complex.zero_le_real.mpr (hp0 i)
  have hρ : IsDensityMatrix (Q * D * Qᴴ) := by
    refine ⟨hd.mul_mul_conjTranspose_same Q,?_⟩
    rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,hQ,Matrix.one_mul,Matrix.trace_diagonal,
      ← Complex.ofReal_sum,hp1,Complex.ofReal_one]
  have ho : w * (Q * D * Qᴴ * ((V 0)ᴴ * V 1)).trace = (Real.cos θ : ℂ) := by
    rw [hs,Matrix.mul_assoc (Q * D),← Matrix.mul_assoc Qᴴ,← Matrix.mul_assoc Qᴴ,
      hQ,Matrix.one_mul,← Matrix.mul_assoc,Matrix.trace_mul_comm,← Matrix.mul_assoc,
      ← Matrix.mul_assoc,hQ,Matrix.one_mul,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal]
    exact he
  have ht := ha.1
  have hu := ha.2.1
  let a := Real.cos (θ/2)
  let b := Real.sin (θ/2)
  have ha0 : 0 < a := Real.cos_pos_of_mem_Ioo ⟨by linarith,by linarith⟩
  have hb0 : 0 < b := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc : 0 ≤ Real.cos θ := ha.2.2.2 (Or.inl rfl)
  have hdbl := Real.cos_two_mul (θ/2)
  rw [show 2*(θ/2) = θ by ring] at hdbl
  have ha2 : a ^ 2 = (1 + Real.cos θ)/2 := by unfold a; linarith
  have hb2 : b ^ 2 = (1 - Real.cos θ)/2 := by unfold b; linarith [Real.sin_sq_add_cos_sq (θ/2)]
  have hsin : 2 * a * b = Real.sin θ := by
    unfold a b
    have hsin := Real.sin_two_mul (θ/2)
    rw [show 2*(θ/2) = θ by ring] at hsin
    rw [hsin]; ring
  have hm := binary_hierarchy hp hn hv hw ha0 hb0 hc ha2 hb2 hρ ho
    (h.imp_left (spectral_slack hv hQ hs hw hb2))
  rw [hsin] at hm
  exact hm

end InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunication
