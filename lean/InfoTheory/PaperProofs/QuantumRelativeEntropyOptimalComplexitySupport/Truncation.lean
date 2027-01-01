import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.Joint

/-! Control of the entire truncated superposition and every readout event. -/
noncomputable section
open Matrix Real Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker ComplexConjugate Matrix.Norms.L2Operator
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Jordan
open Recovery (Op)
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K] {δ : ℝ}

def ket (w : I → ℂ) : Matrix I Unit ℂ := Matrix.of fun i _ => w i

lemma ket_norm (w : I → ℂ) : ‖ket w‖^2 = ∑ i, ‖w i‖^2 := by
  have h : (ket w)ᴴ * ket w = (∑ i, ‖w i‖^2) • (1 : Op Unit) := by
    ext i j
    simp [ket,Matrix.mul_apply,Complex.star_def,mul_comm (conj _),Complex.mul_conj,
      Complex.normSq_eq_norm_sq,Matrix.one_apply,Subsingleton.elim i j]
  rw [sq,← l2_opNorm_conjTranspose_mul_self,h,norm_smul,norm_one,mul_one,
    Real.norm_of_nonneg (by positivity)]

lemma truncate (w f g : I → ℂ) (hf : ∀ i, ‖f i‖=1) (hg : ∀ i, ‖g i‖=1)
    (bad : I → Prop) [DecidablePred bad] (h : ∀ i, ¬bad i → f i=g i)
    (hp : 0 ≤ δ) (hb : (∑ i, if bad i then ‖w i‖^2 else 0) ≤ δ^2/2) :
    ‖(diagonal f-diagonal g)*ket w‖ ≤ 2*δ := by
  have he : (diagonal f-diagonal g)*ket w = ket (fun i => (f i-g i)*w i) := by
    ext i j; simp [ket,Matrix.sub_mul,sub_mul]
  rw [he]
  apply le_of_sq_le_sq _ (by positivity)
  rw [ket_norm]
  have ht : ∀ i, ‖(f i-g i)*w i‖^2 ≤ 4*(if bad i then ‖w i‖^2 else 0) := by
    intro i
    split
    · rw [norm_mul,mul_pow]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have hu := norm_sub_le (f i) (g i)
      rw [hf,hg] at hu
      nlinarith [norm_nonneg (f i-g i)]
    · rename_i hi
      simp [h _ hi]
  apply (sum_le_sum (s:=univ) fun i _ => ht i).trans
  rw [← Finset.mul_sum]
  nlinarith

theorem superposition [Nonempty I] {V : Matrix K I ℂ} (hv : Vᴴ*V=1) (F : Op K)
    (w f g : I → ℂ) (hw : ∑ i, ‖w i‖^2=1)
    (hf : ∀ i, ‖f i‖=1) (hg : ∀ i, ‖g i‖=1)
    (bad : I → Prop) [DecidablePred bad] (h : ∀ i, ¬bad i → f i=g i)
    (hp : 0 ≤ δ) (hb : (∑ i, if bad i then ‖w i‖^2 else 0) ≤ δ^2/2)
    (herr : ‖F*V - V*diagonal f‖ ≤ δ) :
    ‖F*V*ket w - V*diagonal g*ket w‖ ≤ 3*δ := by
  have hw' : ‖ket w‖=1 := by nlinarith [ket_norm w,norm_nonneg (ket w)]
  have hq := truncate w f g hf hg bad h hp hb
  rw [show F*V*ket w - V*diagonal g*ket w =
    (F*V-V*diagonal f)*ket w + V*((diagonal f-diagonal g)*ket w) by
    rw [Matrix.sub_mul,Matrix.sub_mul,Matrix.mul_sub,← Matrix.mul_assoc,← Matrix.mul_assoc];abel]
  apply (norm_add_le _ _).trans
  apply (add_le_add (l2_opNorm_mul _ _) (l2_opNorm_mul _ _)).trans
  rw [iso_norm hv,hw',one_mul,mul_one]
  linarith

/-- M may incorporate the independent phase rotations, Fourier readout,
and the projection onto any bad-output event. The bound has slack to
average over the phase shifts before substituting the ideal tail. -/
theorem event_loss {J : Type} [Fintype J] [DecidableEq J] {a b : Matrix K Unit ℂ} (M : Matrix J K ℂ) (hm : ‖M‖ ≤ 1)
    (he : ‖a-b‖ ≤ 3*(δ/12)) (hd : δ ≤ 1) :
    ‖M*a‖^2 ≤ 2*‖M*b‖^2 + δ/8 := by
  have hs : ‖M*a-M*b‖ ≤ 3*(δ/12) := by
    rw [← Matrix.mul_sub]
    exact (l2_opNorm_mul _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hm).trans he)
  have ht := (norm_sub_norm_le (M*a) (M*b)).trans hs
  have hu := (norm_nonneg _).trans he
  nlinarith [sq_nonneg (‖M*b‖-3*(δ/12)),norm_nonneg (M*a),norm_nonneg (M*b),
    mul_nonneg (show 0 ≤ δ by linarith) (sub_nonneg.mpr hd)]

end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Jordan
