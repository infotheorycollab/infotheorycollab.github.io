module
public import InfoTheory.PaperProofs.QuantumHockeyStickCompositionSupport.Spin

@[expose] public section
/-! Strict rank-one update bounds from a resolvent inequality and the exact PPT certificate. -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem strict_secular {D : Op ι} (hd : D.PosSemidef) {ψ v : ι → ℂ}
    {t c f : ℝ} (hc : 0 < c) (hf : 0 < f) (ht : t*f < 1)
    (hroot : star ψ ⬝ᵥ v = (f : ℂ))
    (hres : D *ᵥ v + (c : ℂ) • v = ψ) {T : Op ι} (htest : Effect T) :
    pairing T (D - (t : ℂ) • ket ψ) < (D - (t : ℂ) • ket ψ).trace.re + c := by
  have hv : v ≠ 0 := by
    intro he
    rw [he,dotProduct_zero] at hroot
    exact hf.ne (by exact_mod_cast hroot)
  have hh := secular_optimum hd hc.le hv (t := 1/f)
    (by rw [hroot,Complex.ofReal_div,Complex.ofReal_one,one_div,inv_mul_cancel₀
      (by exact_mod_cast hf.ne')]) hres
  have hu := hh.1 T htest
  have h1 := psd_bound htest hd
  have h2 := psd_bound htest (ket_psd ψ)
  have h3 : t < 1/f := (lt_div_iff₀ hf).mpr ht
  simp only [pairing,mul_sub,mul_smul_comm,trace_sub,trace_smul,smul_eq_mul,Complex.sub_re,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hu ⊢
  rcases h2.eq_or_lt with he|hl
  · rw [he]
    linarith
  · linarith [mul_pos (sub_pos.mpr h3) (sub_pos.mpr hl)]

def deltaDet (p q c : ℝ) := (p*q)^2+c*(p^2+q^2)

def pptS (p q w z c : ℝ) :=
  (w^2*(q^2+c)+2*w*z*c+z^2*(p^2+c))/deltaDet p q c+2*w*z/(p*q+2*c)

variable {g s p q w z c : ℝ}

theorem ppt_reduce (hp : 0 < p) (hq : 0 < q) (hc : 0 < c)
    (hpq : p+q=1) (hwz : w+z=1) :
    let m := p*q
    let a := p*z+q*w
    pptS p q w z c = (a^2*m+c*(2*a-m)+2*c^2)/((m+2*c)*(m^2+c*(1-2*m))) := by
  intro m a
  have hd : 0 < deltaDet p q c := by unfold deltaDet; positivity
  have he : m^2+c*(1-2*m) = deltaDet p q c := by
    unfold m deltaDet
    rw [show 1-2*(p*q) = p^2+q^2 by nlinarith]
  rw [he]
  have h1 : 0 < m+2*c := by unfold m; positivity
  unfold pptS
  rw [div_add_div _ _ hd.ne' h1.ne',mul_comm (deltaDet p q c) (m+2*c)]
  congr 1
  unfold a m deltaDet
  rw [show q = 1-p by linarith,show z = 1-w by linarith]
  ring

theorem Family.ppt_factor (h : Family g s p q w z) :
    let m := p*q
    let c := excessRoot g s
    pptS p q w z c - 1/s^2 =
      -(2*(g-1)^3*s^3*(1-s)) / ((g+1)^3*(m+2*c)*(m^2+c*(1-2*m))) := by
  intro m c
  have hp := h.hp
  have hq := h.hq
  have hs := h.hs
  have hg : 0 < g := by linarith [h.hg]
  have hc : 0 < c := div_pos (mul_pos (by positivity) (sub_pos.mpr h.hg)) (by positivity)
  have hm : 0 < m := mul_pos hp hq
  have h0 : 0 < 1-2*m := by unfold m; nlinarith [h.hpq, sq_nonneg (p-q)]
  rw [ppt_reduce hp hq hc h.hpq h.hwz, h.ha]
  let a := g*(1-s)/(g+1)
  let N := a^2*m+c*(2*a-m)+2*c^2
  let D := (m+2*c)*(m^2+c*(1-2*m))
  have hD : 0 < D := by unfold D; positivity
  have he : (N*s^2-D)*(g+1)^3 = s^2*(-(2*(g-1)^3*s^3*(1-s))) := by
    unfold N D a m c excessRoot
    rw [h.hm]
    field_simp
    ring
  rw [mul_assoc ((g+1)^3) (m+2*c)]
  change N/D - 1/s^2 = _ / ((g+1)^3*D)
  rw [div_sub_div N 1 hD.ne' (by positivity), mul_one,
    div_eq_div_iff (mul_pos hD (by positivity)).ne' (mul_pos (by positivity) hD).ne']
  rw [← mul_assoc, he]
  ring

theorem ppt_benchmark : pptS (7/8) (1/8) (19/24) (5/24) (1/32) = 6492/1639 := by
  norm_num [pptS,deltaDet]

open Lean in
run_cmd do
  for n in #[``strict_secular, ``Family.ppt_factor, ``ppt_benchmark] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end

/-! Positive shifted diagonal and a blockwise solution of the resolvent equation. -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker

def coords (a b c d : ℝ) (i : TwoBits) : ℂ := ↑(![![a,b],![c,d]] i.1 i.2)
def vector4 (w z : ℝ) := coords w (Real.sqrt (w*z)) (Real.sqrt (w*z)) z
def diagonal4 (p q : ℝ) := diagonal (coords (p*p) (p*q) (p*q) (q*q))
def shift4 (p q c : ℝ) := diagonal4 p q + (c : ℂ) • spin

def resolvent4 (p q w z c : ℝ) :=
  coords (((q^2+c)*w+c*z)/deltaDet p q c)
    (Real.sqrt (w*z)/(p*q+2*c)) (Real.sqrt (w*z)/(p*q+2*c))
    (((p^2+c)*z+c*w)/deltaDet p q c)

variable {p q c w z : ℝ}

theorem bell_split (p q : ℝ) :
    shift4 p q (p*q) =
    ket (coords p 0 0 (-q)) + ((p*q : ℝ) : ℂ) • ket (coords 0 1 1 0) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [shift4,diagonal4,diagonal_apply,coords,spin,ket,vecMulVec_apply,mul_comm]

theorem shift4_psd (hp : 0 < p) (hq : 0 < q) (hc : 0 < c) (hm : c ≤ p*q) :
    (shift4 p q c).PosSemidef := by
  have h₁ : (0 : ℂ) ≤ ((p*q : ℝ) : ℂ) := by exact_mod_cast (mul_pos hp hq).le
  have h₂ : (0 : ℂ) ≤ c := by exact_mod_cast hc.le
  have h₃ : (0 : ℂ) ≤ ((p*q : ℝ) : ℂ) - c := by exact_mod_cast sub_nonneg.mpr hm
  have h₄ : ((p*q : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (mul_pos hp hq).ne'
  have hd : (diagonal4 p q).PosSemidef := by
    apply PosSemidef.diagonal
    rintro ⟨i,j⟩
    fin_cases i <;> fin_cases j <;> simp [coords] <;> positivity
  have hb : (shift4 p q (p*q)).PosSemidef := by
    rw [bell_split]
    exact (ket_psd _).add ((ket_psd _).smul h₁)
  have he : (((p*q : ℝ) : ℂ) - c) • diagonal4 p q + (c : ℂ) • shift4 p q (p*q) =
      ((p*q : ℝ) : ℂ) • shift4 p q c := by unfold shift4; module
  have h := ((hd.smul h₃).add (hb.smul h₂)).smul (inv_nonneg.mpr h₁)
  rwa [he,inv_smul_smul₀ h₄] at h

theorem resolvent4_eq (hp : 0 < p) (hq : 0 < q) (hc : 0 < c) (w z : ℝ) :
    shift4 p q c *ᵥ resolvent4 p q w z c + (c : ℂ) • resolvent4 p q w z c =
      vector4 w z := by
  have hd : 0 < deltaDet p q c := by unfold deltaDet; positivity
  have hm : 0 < p*q+2*c := by positivity
  funext ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    simp only [shift4,diagonal4,Matrix.add_mulVec,Matrix.smul_mulVec,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul,mulVec,dotProduct,Fintype.sum_prod_type,
      Fin.sum_univ_two] <;>
    norm_num [spin,resolvent4,vector4,coords,← Complex.ofReal_mul,← Complex.ofReal_add,
      ← Complex.ofReal_neg,← Complex.ofReal_div,← Complex.ofReal_pow] <;>
    field_simp <;> (try unfold deltaDet) <;> ring

theorem resolvent4_pair (hw : 0 < w) (hz : 0 < z) (p q c : ℝ) :
    star (vector4 w z) ⬝ᵥ resolvent4 p q w z c = (pptS p q w z c : ℂ) := by
  have he : (Real.sqrt (w*z) : ℂ)^2 = (w : ℂ)*z := by
    exact_mod_cast Real.sq_sqrt (mul_pos hw hz).le
  simp [dotProduct,Fintype.sum_prod_type,Fin.sum_univ_two,vector4,resolvent4,coords,pptS]
  linear_combination (2/((p : ℂ)*q+2*c)) * he

theorem ppt_inverse (hp : 0 < p) (hq : 0 < q) (hc : 0 < c) (hm : c ≤ p*q)
    (hw : 0 < w) (hz : 0 < z) :
    let A := shift4 p q c + (c : ℂ) • (1 : Op TwoBits)
    A.PosDef ∧ star (vector4 w z) ⬝ᵥ (A⁻¹ *ᵥ vector4 w z) = (pptS p q w z c : ℂ) := by
  intro A
  have hA : A.PosDef := by
    unfold A
    rw [add_comm]
    exact (PosDef.one.smul (show (0 : ℂ) < c by exact_mod_cast hc)).add_posSemidef
      (shift4_psd hp hq hc hm)
  have he : A *ᵥ resolvent4 p q w z c = vector4 w z := by
    rw [add_mulVec,smul_mulVec,one_mulVec]
    exact resolvent4_eq hp hq hc w z
  have hf : A⁻¹ *ᵥ vector4 w z = resolvent4 p q w z c := by
    rw [← he,mulVec_mulVec,nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp hA.isUnit),one_mulVec]
  exact ⟨hA,by rw [hf,resolvent4_pair hw hz]⟩

open Lean in
run_cmd do
  for n in #[``ppt_inverse, ``shift4_psd, ``resolvent4_eq, ``resolvent4_pair] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end

/-! Exact scalar minimax with primal and dual attainment for every symmetric partial-transpose invariant input. -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker

variable {H T : Op TwoBits} {x : ℝ}

theorem symmetrize_ppt (hh : gamma H = H) (ht : PPT T) :
    ∃ S, Effect S ∧ pairing S spin = 0 ∧ pairing S H = pairing T H := by
  refine ⟨_,blend_effect ht.1 ht.2 (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num),?_,?_⟩
  · rw [pairing_blend,gamma_pair,gamma_spin]
    simp only [pairing,mul_neg,trace_neg,Complex.neg_re]
    ring
  · rw [pairing_blend,gamma_pair,hh]
    ring

theorem symmetrize_real (hh : Hᵀ = H) (ht : Effect T) (hz : pairing T spin = 0) :
    ∃ S, PPT S ∧ pairing S H = pairing T H := by
  have h1 : Effect Tᵀ := ⟨ht.1.transpose,by simpa using ht.2.transpose⟩
  have he (A : Op TwoBits) (ha : Aᵀ = A) : pairing Tᵀ A = pairing T A := by
    unfold pairing
    rw [← trace_transpose,transpose_mul,ha,transpose_transpose,trace_mul_comm]
  let S := blend T Tᵀ (1/2)
  have hs : Effect S := blend_effect ht h1 (by norm_num) (by norm_num)
  have hsym : Sᵀ = S := by
    simp [S,blend,transpose_add,transpose_smul]
    module
  have hzero : pairing S spin = 0 := by
    rw [pairing_blend,he _ spin_sym.1,hz]
    ring
  refine ⟨S,⟨hs,by rw [spin_zero hs hsym hzero]; exact hs⟩,?_⟩
  rw [pairing_blend,he _ hh]
  ring

theorem ppt_dual (hh : gamma H = H) (r : ℝ) (h : Optimum (H+(r : ℂ) • spin) x)
    (ht : PPT T) : pairing T H ≤ x := by
  obtain ⟨P,hp,hz,he⟩ := symmetrize_ppt hh ht
  have hu := h.1 P hp
  rw [← he]
  unfold pairing at hz ⊢
  simpa [mul_add,mul_smul_comm,trace_smul,trace_add,hz] using hu

theorem ppt_minimax (hh : gamma H = H) (ht : Hᵀ = H) :
    ∃ x r : ℝ, PptOpt H x ∧ Optimum (H+(r : ℂ) • spin) x ∧
      ∀ (u y : ℝ), Optimum (H+(u : ℂ) • spin) y → x ≤ y := by
  obtain ⟨x,h⟩ := slice_exists H spin
  obtain ⟨A,B,ha,hb,hn,hp⟩ := spin_signs
  obtain ⟨r,hr⟩ := slice_multiplier h ha hb hn hp
  obtain ⟨M,hm,hz,hx⟩ := h.2
  obtain ⟨P,hP,he⟩ := symmetrize_real ht hm hz
  refine ⟨x,r,⟨fun _ hT => ppt_dual hh r hr hT,P,hP,he.trans hx⟩,hr,?_⟩
  intro u y hu
  exact (he.trans hx).symm.trans_le (ppt_dual hh u hu hP)

open Lean in
run_cmd do
  for n in #[``ppt_minimax, ``ppt_dual] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end

/-! Strict two-sided PPT deficit on the shared two-qubit subspace. -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker

variable {g s p q w z c : ℝ}

def h4 (s p q w z : ℝ) := diagonal4 p q - ((s^2 : ℝ) : ℂ) • ket (vector4 w z)

theorem Family.h4_eq (h : Family g s p q w z) :
    ((corePair p q w z).times (corePair p q w z)).H 1 (s^2) = h4 s p q w z := by
  have hw := h.hw
  have hz := h.hz
  have h1 : lawDiag ![p,q] ⊗ₖ lawDiag ![p,q] = diagonal4 p q := by
    ext ⟨i,j⟩ ⟨k,l⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [lawDiag,diagonal4,coords,mul_comm]
  have h2 (i : TwoBits) :
      amplitude ![w,z] i.1 * amplitude ![w,z] i.2 = vector4 w z i := by
    obtain ⟨i,j⟩ := i
    fin_cases i <;> fin_cases j <;>
      simp [amplitude,vector4,coords,Real.sqrt_mul hw.le,← Complex.ofReal_mul,
        Real.mul_self_sqrt hw.le,Real.mul_self_sqrt hz.le,mul_comm]
  have h3 : ket (amplitude ![w,z]) ⊗ₖ ket (amplitude ![w,z]) = ket (vector4 w z) := by
    ext i j
    simp only [ket,kroneckerMap_apply,vecMulVec_apply,Pi.star_apply,← h2,star_mul]
    ring
  simp only [corePair,H,times,Complex.ofReal_one,one_smul,h1,h3,h4]

theorem Family.h4_sym (h : Family g s p q w z) :
    gamma (h4 s p q w z) = h4 s p q w z ∧ (h4 s p q w z)ᵀ = h4 s p q w z := by
  rw [← h.h4_eq]
  constructor <;> ext ⟨i,j⟩ ⟨k,l⟩ <;>
    simp [gamma,corePair,H,times,lawDiag,diagonal_apply,ket,vecMulVec_apply,amplitude] <;>
      split_ifs <;> subst_vars <;> first | contradiction | ring1

theorem Family.h4_trace (h : Family g s p q w z) :
    (h4 s p q w z).trace.re = 1-s^2 := by
  have hv := h.core_valid.times h.core_valid
  rw [← h.h4_eq,H]
  simp [-Complex.ofReal_pow,trace_sub,trace_smul,hv.1.2,hv.2.2]

theorem Family.ppt_moment (h : Family g s p q w z) :
    0 < pptS p q w z (excessRoot g s) ∧ s^2 * pptS p q w z (excessRoot g s) < 1 := by
  have hp := h.hp
  have hq := h.hq
  have hw := h.hw
  have hz := h.hz
  have hs := h.hs
  have hu := sub_pos.mpr h.hu
  have hg := sub_pos.mpr h.hg
  have hg0 : 0 < g := by linarith
  have hc : 0 < excessRoot g s := by unfold excessRoot; positivity
  have hm : 0 < 1-2*(p*q) := by nlinarith [h.hpq,sq_nonneg (p-q)]
  constructor
  · unfold pptS deltaDet
    positivity
  · rw [mul_comm,← lt_div_iff₀ (by positivity : 0 < s^2),← sub_neg,h.ppt_factor]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity)

theorem Family.ppt_shared (h : Family g s p q w z) (hm : excessRoot g s ≤ p*q) :
    ∃ x, PptOpt (h4 s p q w z) x ∧ x < classicalTwo g (1-s) := by
  let c := excessRoot g s
  have hs := h.hs
  have hg : 0 < g := by linarith [h.hg]
  have hc : 0 < c := div_pos (mul_pos (by positivity) (sub_pos.mpr h.hg)) (by positivity)
  obtain ⟨x,_,ho,_,_⟩ := ppt_minimax h.h4_sym.1 h.h4_sym.2
  obtain ⟨M,hM,he⟩ := ho.2
  obtain ⟨S,hS,hz,hv⟩ := symmetrize_ppt h.h4_sym.1 hM
  have hu := strict_secular (shift4_psd h.hp h.hq hc hm) hc h.ppt_moment.1 h.ppt_moment.2
    (resolvent4_pair h.hw h.hz p q c) (resolvent4_eq h.hp h.hq hc w z) hS
  have heq : shift4 p q c - ((s^2 : ℝ) : ℂ) • ket (vector4 w z) =
      h4 s p q w z + (c : ℂ) • spin := by unfold h4 shift4; abel
  rw [heq,trace_add,trace_smul,spin_tr,smul_zero,add_zero,h.h4_trace] at hu
  have h' : pairing S (h4 s p q w z + (c : ℂ) • spin) = x := by
    unfold pairing at hz hv he ⊢
    simp [mul_add,trace_smul,trace_add,hz,hv,he]
  rw [h'] at hu
  exact ⟨x,ho,by rw [classical_formula h.hg h.hs h.hu];exact hu⟩

open Lean in
run_cmd do
  for n in #[``Family.ppt_moment, ``Family.ppt_shared] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end

/-! Product block compression for two-sided PPT bounds. -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker

variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq ν]
  {X : Experiment ι} {Y : Experiment κ} {Z : Experiment ν} {a b c d x y : ℝ}

def Bound (X : Experiment ι) (Y : Experiment κ) (a b x : ℝ) :=
  ∀ T, PPT T → pairing T ((X.times Y).H a b) ≤ x

theorem Experiment.Score.bound (h : (X.times Y).Score a b x) : Bound X Y a b x :=
  fun T ht => h.1 T ht.1

omit [Fintype ι] [Fintype κ] in
theorem PPT.swap {T : Op (κ × ι)} (ht : PPT T) :
    PPT (T.submatrix (Equiv.prodComm ι κ) (Equiv.prodComm ι κ)) := by
  let e := Equiv.prodComm ι κ
  have he : gamma (T.submatrix e e) = ((gamma T).submatrix e e)ᵀ := by
    ext i j
    rfl
  refine ⟨compress_effect ht.1 e.injective,?_⟩
  rw [he]
  have h := compress_effect ht.2 e.injective
  exact ⟨h.1.transpose,by simpa using h.2.transpose⟩

omit [Fintype ι] [Fintype κ] [Fintype ν] in
theorem PPT.restrict {T : Op (ι × κ)} (ht : PPT T) {f : ν → ι} (hf : Function.Injective f) :
    PPT (T.submatrix (Prod.map f id) (Prod.map f id)) := by
  have he : Function.Injective (Prod.map f (id : κ → κ)) := hf.prodMap Function.injective_id
  exact ⟨compress_effect ht.1 he,compress_effect ht.2 he⟩

omit [DecidableEq ι] [DecidableEq κ] in
theorem trace_reindex (A B : Op ι) (e : κ ≃ ι) :
    (A.submatrix e e * B.submatrix e e).trace = (A*B).trace := by
  rw [submatrix_mul_equiv]
  exact Equiv.sum_comp e (fun i => (A*B) i i)

theorem Bound.comm (h : Bound X Y a b x) : Bound Y X a b x := by
  intro T ht
  let e := Equiv.prodComm ι κ
  have he : ((Y.times X).H a b).submatrix e e = (X.times Y).H a b := by
    ext i j
    simp [H,times,e,mul_comm]
  unfold pairing
  rw [← trace_reindex _ _ e,he]
  exact h _ ht.swap

theorem Bound.plus (h : Bound X Z a b x) (j : Bound Y Z a b y) :
    Bound (X.plus Y) Z a b (x+y) := by
  intro T ht
  let e := (Equiv.sumProdDistrib ι κ ν).symm
  have he : (((X.plus Y).times Z).H a b).submatrix e e =
      joinOp ((X.times Z).H a b) ((Y.times Z).H a b) := by
    ext i j
    cases i <;> cases j <;> simp [H,times,Experiment.plus,joinOp,e]
  unfold pairing
  rw [← trace_reindex _ _ e,he,trace_join,Complex.add_re]
  exact add_le_add (h _ (ht.restrict Sum.inl_injective)) (j _ (ht.restrict Sum.inr_injective))

theorem Bound.branch (h : Bound X Y (a*c) (b*d) x) :
    Bound (X.branch c d) Y a b x := by
  simpa only [Experiment.branch,Bound,H,times,smul_kronecker,smul_smul,
    Complex.ofReal_mul] using h

theorem Bound.scale (h : Bound X Y a b x) (hc : 0 ≤ c) :
    Bound X Y (c*a) (c*b) (c*x) := by
  intro T ht
  have he : (X.times Y).H (c*a) (c*b) = (c : ℂ) • (X.times Y).H a b := by
    simp only [H,Complex.ofReal_mul,smul_sub,smul_smul]
  rw [he]
  simpa [pairing,mul_smul_comm,trace_smul] using
    (mul_le_mul_of_nonneg_left (h _ ht) hc)

theorem Bound.mix (h : Bound X Z a b x) (j : Bound Y Z a b y)
    (hc : 0 ≤ c) (hu : c ≤ 1) : Bound (X.mix Y c) Z a b ((1-c)*x+c*y) := by
  apply Bound.plus
  · apply Bound.branch
    rw [mul_comm a,mul_comm b]
    exact h.scale (sub_nonneg.mpr hu)
  · apply Bound.branch
    rw [mul_comm a,mul_comm b]
    exact j.scale hc

open Lean in
run_cmd do
  for n in #[``Bound.comm, ``Bound.plus, ``Bound.mix] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end

/-! The qutrit and both amplified experiments retain the strict two-sided PPT deficit. -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {X : Experiment ι} {Y : Experiment κ} {a b c d x : ℝ}

theorem Bound.flagged (h : Bound X Y (a*c) (b*d) x) (hy : Y.Valid)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : c ≤ 1) (hd : d ≤ 1) :
    Bound (X.flagged c d) Y a b (x+a*(1-c)) := by
  have hL : Y.Score (a*0) (b*(1-d)) 0 := by
    rw [mul_zero]
    exact hy.right (mul_nonneg hb (sub_nonneg.mpr hd))
  have hR : Y.Score (a*(1-c)) (b*0) (a*(1-c)) := by
    rw [mul_zero]
    exact hy.left (mul_nonneg ha (sub_nonneg.mpr hc))
  simpa only [zero_add,Experiment.flagged] using h.branch.plus
    (hL.times_unit.bound.branch.plus hR.times_unit.bound.branch)

variable {g s p q w z : ℝ}

theorem Bound.add_flag (h : Bound (corePair p q w z) Y a (b*s) x) (hy : Y.Valid)
    (hb : 0 ≤ b) (hs : s ≤ 1) :
    Bound (qpair s p q w z) Y a b x := by
  have he : qpair s p q w z =
      ((corePair p q w z).branch 1 s).plus (unit.branch 0 (1-s)) := by
    simp [qpair,qR,qS,corePair,Experiment.branch,Experiment.plus,unit]
  have hL : Y.Score (a*0) (b*(1-s)) 0 := by
    rw [mul_zero]
    exact hy.right (mul_nonneg hb (sub_nonneg.mpr hs))
  rw [he,← add_zero x]
  apply Bound.plus
  · apply Bound.branch
    simpa using h
  exact hL.times_unit.bound.branch

theorem Family.ppt_high (h : Family g s p q w z) (hm : excessRoot g s ≤ p*q) :
    ∃ x, x < classicalTwo g (1-s) ∧ Bound (corePair p q w z) (corePair p q w z) 1 (s^2) x := by
  obtain ⟨x,ho,hx⟩ := h.ppt_shared hm
  refine ⟨x,hx,fun T ht => ?_⟩
  rw [h.h4_eq]
  exact ho.1 T ht

theorem Family.ppt_low (h : Family g s p q w z) (hm : p*q < excessRoot g s) :
    ∃ x, x < classicalTwo g (1-s) ∧ Bound (corePair p q w z) (corePair p q w z) 1 (s^2) x := by
  have hp := h.hp
  have hq := h.hq
  have hg0 := sub_pos.mpr h.hg
  have hg : 0 < g := by linarith
  have hs := h.hs
  have hc : 0 < excessRoot g s := by unfold excessRoot; positivity
  have ht : 1/g^2 < 1 := (div_lt_iff₀ (by positivity : 0 < g^2)).mpr (by nlinarith [h.hg])
  obtain ⟨c,⟨hC,hr,ho⟩,_⟩ := h.core_copies 2 ht
  rw [one_mul] at hr ho
  have hn : g*(1-s)-g+1 < 0 := by
    rw [h.hm,excessRoot,div_lt_div_iff_of_pos_right (by positivity)] at hm
    apply neg_of_mul_neg_right _ hs.le
    linarith
  have hd : 0 < (p*q+excessRoot g s)^2+excessRoot g s*(1-4*(p*q)) := by
    have h0 : 0 ≤ 1-4*(p*q) := by nlinarith [h.hpq,sq_nonneg (p-q)]
    positivity
  have hx : binomialS 2 p q w z (excessRoot g s) < binomialS 2 p q w z c := by
    rw [hr,← sub_neg,h.factor]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hn) (by positivity)
  rw [← copies_resolvent,← copies_resolvent] at hx
  have he := (resolvent_decreases (copies_pos 2 h.hp h.hq)
    (copies_pos 2 h.hw h.hz)).lt_iff_gt hc.le hC.le |>.mp hx
  have ho' : ((corePair p q w z).times (corePair p q w z)).Score 1 (s^2) (1-s^2+c) := by
    apply Score.square
    change Optimum (((1 : ℝ) : ℂ) • tensor 2 (corePair p q w z).r -
      ((s^2 : ℝ) : ℂ) • tensor 2 (corePair p q w z).s) _ at ho
    simpa using ho
  exact ⟨_,by rw [classical_formula h.hg hs h.hu]; exact add_lt_add_right he _,ho'.bound⟩

theorem Family.ppt_core (h : Family g s p q w z) :
    ∃ x, x < classicalTwo g (1-s) ∧ Bound (corePair p q w z) (corePair p q w z) 1 (s^2) x := by
  rcases le_or_gt (excessRoot g s) (p*q) with he|he
  · exact h.ppt_high he
  exact h.ppt_low he

theorem Family.ppt_qutrit (h : Family g s p q w z) :
    ∃ x, x < classicalTwo g (1-s) ∧ Bound (qpair s p q w z) (qpair s p q w z) 1 1 x := by
  obtain ⟨x,hx,h0⟩ := h.ppt_core
  rw [sq] at h0
  have h1 := h0.add_flag h.core_valid h.hs.le h.hu.le
  refine ⟨x,hx,?_⟩
  apply Bound.add_flag _ h.qvalid zero_le_one h.hu.le
  rw [one_mul]
  exact h1.comm

theorem Family.ppt_five (h : Family g s p q w z)
    (ha : 0 < a) (hau : a ≤ 1) (hb : 0 < b) (hbu : b ≤ 1) :
    ∃ y, y < 1-2*(1-a*(1-s))*(1-b*(1-s))/(g+1) ∧
    Bound (five g s p q w z a) (five g s p q w z b) 1 1 y := by
  obtain ⟨x,hx,hq⟩ := h.ppt_qutrit
  have hg := h.hg
  have hg0 : 0 < g := by linarith
  have hmix := rr_match h.qvalid h.qforward (h.qreverse le_rfl) hg0
  obtain ⟨hL,hR⟩ := rr_tail hg.le (by simp : 1*g ≤ g) zero_le_one
  have hrr := rr_match (s := 1) (rr_valid hg0) (by simpa using hL) (by simpa using hR) hg0
  have hh := (hrr.bound.mix hmix.comm.bound hb.le hbu).comm.mix
    (hmix.bound.mix hq hb.le hbu).comm ha.le hau
  refine ⟨_,?_,hh⟩
  rw [classical_formula hg h.hs h.hu] at hx
  have he := mul_neg_of_pos_of_neg (mul_pos ha hb) (sub_neg.mpr hx)
  field_simp at he ⊢
  linarith

theorem Family.ppt_four (h : Family g s p q w z)
    (ha : 0 < a) (hau : a ≤ 1) (hb : 0 < b) (hbu : b ≤ 1) :
    ∃ y, y < 1-2*(a*s)*(b*s)/(g+1) ∧
    Bound (four s p q w z a) (four s p q w z b) 1 1 y := by
  obtain ⟨x,hx,h0⟩ := h.ppt_core
  have has := (mul_le_of_le_one_right ha.le h.hu.le).trans hau
  have hbs := (mul_le_of_le_one_right hb.le h.hu.le).trans hbu
  have h1 : Bound (corePair p q w z) (corePair p q w z)
      ((1*a)*b) ((1*(a*s))*(b*s)) (a*b*x) := by
    rw [one_mul,show 1*(a*s)*(b*s) = a*b*s^2 by ring]
    simpa using h0.scale (mul_pos ha hb).le
  have h2 := h1.flagged h.core_valid (by positivity) (mul_nonneg zero_le_one (mul_pos ha h.hs).le)
    hbu hbs
  have h3 := h2.comm.flagged (h.four_local hb hbu).1 zero_le_one zero_le_one hau has
  refine ⟨_,?_,h3⟩
  have hg : 0 < g := by linarith [h.hg]
  rw [classical_formula h.hg h.hs h.hu] at hx
  have he := mul_neg_of_pos_of_neg (mul_pos ha hb) (sub_neg.mpr hx)
  field_simp at he ⊢
  linarith

open Lean in
run_cmd do
  for n in #[``Family.ppt_qutrit, ``Family.ppt_five, ``Family.ppt_four] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end
