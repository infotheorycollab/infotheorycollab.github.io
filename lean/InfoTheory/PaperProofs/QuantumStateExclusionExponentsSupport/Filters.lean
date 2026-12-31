module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Correction

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {J X : Type} [Fintype J] [Fintype X] [DecidableEq J]
variable {a : J → ℂ} {s : X → ℝ} {A : Op J} {δ : ℝ}

def bias (A : Op J) (a : J → ℂ) := (((Q A a)⁻¹ : ℝ) : ℂ) • (A *ᵥ a) - a

def restricted (A : Op J) (a : J → ℂ) := A - trim A a

theorem size_scaled (v : J → ℂ) (t : ℝ) : sizeSq ((t:ℂ) • v) = t^2 * sizeSq v := by
  simp [sizeSq,Q,quad,star_smul,dotProduct_smul,smul_dotProduct]
  ring

omit [DecidableEq J] in
theorem bias_ortho (ha : star a ⬝ᵥ a = 1) (hA : A.PosSemidef) (h : 0 < Q A a) :
    star a ⬝ᵥ bias A a = 0 := by
  change star a ⬝ᵥ ((((Q A a)⁻¹ : ℝ) : ℂ) • (A *ᵥ a) - a) = 0
  rw [dotProduct_sub,ha,dotProduct_smul,smul_eq_mul,← quad,
    quad_real hA,Complex.ofReal_inv,inv_mul_cancel₀ (by exact_mod_cast h.ne'),sub_self]

theorem bias_bound (ha : star a ⬝ᵥ a = 1) (hA : A.PosSemidef) (hle : A ≤ 1)
    (h : (1 + δ^2/4)⁻¹ ≤ Q A a) : sizeSq (bias A a) ≤ δ^2/4 := by
  have hd : 0 < Q A a := lt_of_lt_of_le (by positivity) h
  have he : a + bias A a = (((Q A a)⁻¹ : ℝ) : ℂ) • (A *ᵥ a) := by
    rw [bias,add_sub_cancel]
  have hb : pairing a (bias A a) = 0 := by rw [pairing,bias_ortho ha hA hd,Complex.zero_re]
  have hh : sizeSq (a + bias A a) ≤ (Q A a)⁻¹ := by
    rw [he,size_scaled]
    apply (mul_le_mul_of_nonneg_left (effect_square hA hle a) (sq_nonneg _)).trans_eq
    field_simp
  rw [size_add,size_unit ha,hb] at hh
  linarith [(inv_le_comm₀ (by positivity) hd).mp h]

theorem restricted_props (hA : A.PosSemidef) (a : J → ℂ) :
    (restricted A a).PosSemidef ∧ restricted A a ≤ A ∧ restricted A a *ᵥ a = 0 := by
  have hh := Matrix.le_iff.mp (trim_le hA a)
  refine ⟨hh,sub_le_self _ (trim_pos hA a).nonneg,hh.dotProduct_mulVec_zero_iff.mp ?_⟩
  rw [sub_mulVec,dotProduct_sub,← quad,← quad,trim_quad hA,sub_self]

omit [DecidableEq J] in
theorem projected (hi : A*A = A) (a v : J → ℂ) :
    A *ᵥ (a+(bias A a + restricted A a *ᵥ v)) = a+(bias A a + restricted A a *ᵥ v) := by
  have hk : A *ᵥ (A *ᵥ a) = A *ᵥ a := by rw [mulVec_mulVec,hi]
  rw [← add_assoc,bias,add_sub_cancel,mulVec_add,mulVec_smul,hk,restricted,sub_mulVec,
    mulVec_sub,mulVec_mulVec,hi,trim,smul_mulVec,ket_act,mulVec_smul,mulVec_smul,hk]

theorem trim_perp (hA : A.PosSemidef) (hle : A ≤ 1) (ha : star a ⬝ᵥ a = 1)
    (h : 0 < Q A a) {v : J → ℂ} (hv : star a ⬝ᵥ v = 0) :
    Q (trim A a) v ≤ sizeSq (bias A a) * sizeSq v := by
  have hd : Q A a ≤ 1 := (Q_mono hle a).trans_eq (size_unit ha)
  have he : Q (ket (bias A a)) v = (Q A a)⁻¹ ^ 2 * Q (ket (A *ᵥ a)) v := by
    conv_lhs => rw [Q]
    conv_rhs => rhs; rw [Q]
    rw [ket_quad,ket_quad,Complex.ofReal_re,Complex.ofReal_re,bias,
      star_sub,sub_dotProduct,hv,sub_zero,star_smul,smul_dotProduct,smul_eq_mul,norm_mul,
      mul_pow,norm_star,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [trim,quad_real hA,← Complex.ofReal_inv,Q_scale]
  apply le_trans _ (ket_cauchy (bias A a) v)
  rw [he]
  apply mul_le_mul_of_nonneg_right _ (Q_nonneg (ket_pos _) _)
  nlinarith [one_le_inv₀ h |>.mpr hd, sq_nonneg ((Q A a)⁻¹-1)]

theorem restricted_gap (ha : star a ⬝ᵥ a = 1) (hs : law s)
    {P : X → Op J} (hp : ∀ x, (P x).PosSemidef) (hle : ∀ x, P x ≤ 1)
    (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (h : ∀ x, (1 + δ^2/4)⁻¹ ≤ Q (P x) a)
    (hg : ∀ v, 2*δ * sizeSq v ≤ Q (mixOp s P) v) :
    ∀ v, star a ⬝ᵥ v = 0 → δ * sizeSq v ≤ Q (mixOp s (fun x => restricted (P x) a)) v := by
  intro v hv
  have ht := mean_bound hs (c := δ * sizeSq v) (f := fun x => Q (trim (P x) a) v)
    (fun x => (trim_perp (hp x) (hle x) ha (lt_of_lt_of_le (by positivity) (h x)) hv).trans
      (mul_le_mul_of_nonneg_right ((bias_bound ha (hp x) (hle x) (h x)).trans
        (by nlinarith)) (size_nonneg _)))
  have hh := hg v
  rw [mixQ] at hh ⊢
  simp only [restricted,Q_sub,mul_sub,sum_sub_distrib]
  linarith

theorem exact_filter (ha : star a ⬝ᵥ a = 1) (hs : law s)
    {P : X → Op J} (hp : ∀ x, (P x).PosSemidef) (hle : ∀ x, P x ≤ 1)
    (hi : ∀ x, P x * P x = P x) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (h : ∀ x, (1 + δ^2/4)⁻¹ ≤ Q (P x) a)
    (hg : ∀ v, 2*δ * sizeSq v ≤ Q (mixOp s P) v) :
    ∃ e : X → J → ℂ, mixVec s e = 0 ∧ ∀ x, star a ⬝ᵥ e x = 0 ∧ sizeSq (e x) ≤ 1 ∧
      P x *ᵥ (a+e x) = a+e x := by
  have hr x := restricted_props (hp x) a
  obtain ⟨v,hv,hh⟩ := corrected_error ha hs (fun x => (hr x).1)
    (fun x => (hr x).2.1.trans (hle x)) (fun x => (hr x).2.2) hδ hδ'
    (restricted_gap ha hs hp hle hδ hδ' h hg) (fun x => bias_bound ha (hp x) (hle x) (h x))
    (fun x => bias_ortho ha (hp x) (lt_of_lt_of_le (by positivity) (h x)))
  exact ⟨_,hv,fun x => ⟨(hh x).1,(hh x).2,projected (hi x) a v⟩⟩

theorem filter_achieve (ha : star a ⬝ᵥ a = 1) (hs : law s)
    {P ρ : X → Op J} (hp : ∀ x, (P x).PosSemidef) (hle : ∀ x, P x ≤ 1)
    (hi : ∀ x, P x * P x = P x) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (h : ∀ x, (1 + δ^2/4)⁻¹ ≤ Q (P x) a)
    (hg : ∀ v, 2*δ * sizeSq v ≤ Q (mixOp s P) v)
    {C : ℝ} (hc : 0 ≤ C) (hb : ∀ x, 0 < s x → ∀ v, P x *ᵥ v = v → Q (ρ x) v ≤ C * sizeSq v) :
    ∃ M ∈ feasible X J, risk a ρ 1 (fun _ => 1) M ≤ 2*C := by
  obtain ⟨e,hm,he⟩ := exact_filter ha hs hp hle hi hδ hδ' h hg
  obtain ⟨hf,hh⟩ := error_feasible ha hs hm (fun x => (he x).1) (fun x => (he x).2.1)
  refine ⟨_,hf,?_⟩
  rw [risk,one_mul,← Q,hh,zero_add]
  have ht (x : X) (hx : 0 < s x) : Q (ρ x) (a+e x) ≤ 2*C := by
    have hv : pairing a (e x) = 0 := by rw [pairing,(he x).1,Complex.zero_re]
    apply (hb x hx _ (he x).2.2).trans
    rw [size_add,hv,size_unit ha]
    nlinarith [(he x).2.1]
  have hk : ∑ x, s x * Q (ρ x) (a+e x) ≤ 2*C := by
    calc
      _ ≤ ∑ x, s x * (2*C) := sum_le_sum fun x _ => by
        rcases (hs.1 x).eq_or_lt with h|h
        · simp [← h]
        exact mul_le_mul_of_nonneg_left (ht x h) h.le
      _ = _ := by rw [← sum_mul,hs.2,one_mul]
  simpa only [one_mul,Matrix.smul_mul,trace_smul,smul_eq_mul,trace_mul_comm (ket _),trace_ket,
    Complex.re_ofReal_mul,Q] using hk

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
