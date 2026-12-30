import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.FilterPartial

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels.Filter
open Matrix
open scoped Kronecker Matrix ComplexOrder ComplexConjugate Classical

def swap : ((Qb × Qb) × Qb) ≃ ((Qb × Qb) × Qb) where
  toFun := flip
  invFun := flip
  left_inv _ := rfl
  right_inv _ := rfl

lemma exchange_mul (A B : Triple) :
    exchange (A * B) = exchange A * exchange B :=
  (Matrix.submatrix_mul_equiv A B swap swap swap).symm

lemma exchange_local (A V : Single) (Y : Triple) :
    exchange (sandwich ((A ⊗ₖ V) ⊗ₖ V) Y) =
      sandwich ((A ⊗ₖ V) ⊗ₖ V) (exchange Y) := by
  have he (P W : Single) : exchange ((P ⊗ₖ W) ⊗ₖ W) = ((P ⊗ₖ W) ⊗ₖ W) := by
    ext ⟨⟨a,b⟩,c⟩ ⟨⟨x,y⟩,z⟩
    simp [exchange,flip,mul_right_comm]
  simp only [sandwich,exchange_mul,conjTranspose_kronecker,he]

variable {X Y : Joint}

lemma Ext.localize (h : Ext X) (A : Single) {V : Single} (hv : Vᴴ*V = 1) :
    Ext (loc A V X) := by
  obtain ⟨Z,hz,ha,hb⟩ := h
  refine ⟨sandwich ((A ⊗ₖ V) ⊗ₖ V) Z,hz.mul_mul_conjTranspose_same _,?_,?_⟩
  · rw [trR_local _ hv,ha]; rfl
  · rw [exchange_local,trR_local _ hv,hb]; rfl

lemma trR_scale (Z : Triple) (z : ℂ) : trR (z • Z) = z • trR Z := by
  ext
  simp [trR,mul_add]

lemma Ext.scale (h : Ext X) {z : ℂ} (hz : 0 ≤ z) : Ext (z • X) := by
  obtain ⟨Z,hp,ha,hb⟩ := h
  refine ⟨z • Z,hp.smul hz,by rw [trR_scale,ha],?_⟩
  change trR (z • exchange Z) = _
  rw [trR_scale,hb]

lemma trR_additive (A B : Triple) : trR (A + B) = trR A + trR B := by
  ext
  simp [trR,add_add_add_comm]

lemma Ext.add (hx : Ext X) (hy : Ext Y) : Ext (X+Y) := by
  obtain ⟨A,hp,ha,hb⟩ := hx
  obtain ⟨B,hq,hc,hd⟩ := hy
  refine ⟨A+B,hp.add hq,by rw [trR_additive,ha,hc],?_⟩
  change trR (exchange A + exchange B) = _
  rw [trR_additive,hb,hd]

lemma Ext.psd (h : Ext X) : X.PosSemidef := by
  obtain ⟨Z,hz,rfl,_⟩ := h
  have he : trR Z = ∑ b : Qb, Z.submatrix (fun i => (i,b)) (fun i => (i,b)) := by
    ext
    simp [trR,Matrix.sum_apply]
  rw [he]
  exact posSemidef_sum _ (fun _ _ => hz.submatrix _)

def normalize (J : Joint) := J.trace⁻¹ • J

lemma normalize_state (hp : X.PosSemidef) (hn : X ≠ 0) : IsState (normalize X) := by
  have hn' : X.trace ≠ 0 := mt hp.trace_eq_zero_iff.mp hn
  exact ⟨hp.smul (inv_nonneg.mpr hp.trace_nonneg),by
    rw [normalize,trace_smul,smul_eq_mul,inv_mul_cancel₀ hn']⟩

lemma Ext.normalize_K (h : Ext X) (hn : X ≠ 0) : K (normalize X) :=
  ⟨normalize_state h.psd hn,h.scale (inv_nonneg.mpr h.psd.trace_nonneg)⟩

lemma ev_normalize (A X : Joint) (hp : X.PosSemidef) :
    ev A (normalize X) = X.trace.re⁻¹ * ev A X := by
  have he : X.trace = (X.trace.re : ℂ) :=
    Complex.ext rfl (Complex.nonneg_iff.mp hp.trace_nonneg).2.symm
  rw [normalize,he,← Complex.ofReal_inv,ev_def,Matrix.mul_smul,trace_smul,smul_eq_mul,
    real_mul_re]
  rw [ev_def,Complex.ofReal_re]

lemma ev_cone {A : Joint} (h : ∀ Y, K Y → 0 ≤ ev A Y) (hx : Ext X) : 0 ≤ ev A X := by
  by_cases hz : X = 0
  · simp [hz,ev_def]
  have hp := hx.psd
  have ht := lt_of_le_of_ne hp.trace_nonneg (Ne.symm (mt hp.trace_eq_zero_iff.mp hz))
  have he := h _ (hx.normalize_K hz)
  rw [ev_normalize _ _ hp] at he
  exact nonneg_of_mul_nonneg_right he (inv_pos.mpr (Complex.pos_iff.mp ht).1)

open Lean in
run_cmd do
  for n in #[``exchange_local, ``Ext.localize, ``Ext.scale, ``Ext.add, ``Ext.psd, ``normalize_state, ``Ext.normalize_K, ``ev_normalize, ``ev_cone] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels.Filter
end
