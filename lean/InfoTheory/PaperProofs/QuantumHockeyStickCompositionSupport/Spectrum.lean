module
public import InfoTheory.PaperProofs.QuantumHockeyStickCompositionSupport.PptAmplification

@[expose] public section
/-! Real Schmidt frames for every two-copy secular eigenvector. -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker

structure Frame (a b d : ℝ) where
  x : ℝ
  y : ℝ
  r : ℝ
  s : ℝ
  norm : x^2+y^2=1
  hpos : 0 < s
  order : s ≤ r
  aa : a = r*x^2-s*y^2
  bb : b = (r+s)*x*y
  dd : d = r*y^2-s*x^2

variable {a b d : ℝ}

theorem frame_exists (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (he : a*d < b^2) :
    Nonempty (Frame a b d) := by
  let r := (a+d+Real.sqrt ((a-d)^2+4*b^2))/2
  let s := r-a-d
  have hr : r^2-(a+d)*r+a*d = b^2 := by
    unfold r
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ (a-d)^2+4*b^2)]
  have hr0 : 0 < r := by unfold r; positivity
  have h1 : 0 < s := by unfold s; nlinarith
  have h2 : (r-a)*(r-d)=b^2 := by linarith
  let n := Real.sqrt (b^2+(r-a)^2)
  have hn : 0 < n := by unfold n; positivity
  have hn' : n^2=b^2+(r-a)^2 := Real.sq_sqrt (by positivity)
  have hu : (r+s)*(r-a)=n^2 := by unfold s; linarith
  refine ⟨⟨b/n,(r-a)/n,r,s,?_,h1,by unfold s;linarith,?_,?_,?_⟩⟩
  · field_simp
    linarith
  · field_simp
    rw [hn']
    unfold s
    linear_combination (r-a)*hr
  · field_simp
    linarith [congrArg (b*·) hu]
  · field_simp
    rw [hn']
    unfold s
    linear_combination -(r-a)*hr

namespace Frame
variable (f : Frame a b d)

theorem r_pos : 0 < f.r := f.hpos.trans_le f.order

theorem size : a^2+2*b^2+d^2 = f.r^2+f.s^2 := by
  calc
    _ = (f.r^2+f.s^2)*(f.x^2+f.y^2)^2 := by
      have ha := f.aa
      have hb := f.bb
      have hd := f.dd
      conv_lhs => simp only [ha,hb,hd]
      ring
    _ = _ := by rw [f.norm];ring

theorem product : b^2-a*d = f.r*f.s := by
  calc
    _ = (f.r*f.s)*(f.x^2+f.y^2)^2 := by
      have ha := f.aa
      have hb := f.bb
      have hd := f.dd
      conv_lhs => simp only [ha,hb,hd]
      ring
    _ = _ := by rw [f.norm];ring

def U : Op Bit := !![(f.x : ℂ), -(f.y : ℂ); (f.y : ℂ), (f.x : ℂ)]
def V : Op Bit := !![(f.x : ℂ), (f.y : ℂ); (f.y : ℂ), -(f.x : ℂ)]
def W : Op TwoBits := f.U ⊗ₖ f.V

theorem unitary : f.W*f.Wᴴ = 1 ∧ f.Wᴴ*f.W = 1 := by
  have hn : (f.x : ℂ)^2+(f.y : ℂ)^2=1 := by exact_mod_cast f.norm
  have hu : f.U*f.Uᴴ = 1 ∧ f.Uᴴ*f.U = 1 := by
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [U,Matrix.mul_apply,Fin.sum_univ_two] <;>
        first | ring1 | linear_combination hn
  have hv : f.V*f.Vᴴ = 1 ∧ f.Vᴴ*f.V = 1 := by
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [V,Matrix.mul_apply,Fin.sum_univ_two] <;>
        first | ring1 | linear_combination hn
  simp [W,conjTranspose_kronecker,← mul_kronecker_mul,hu,hv]

theorem representation : f.W *ᵥ coords f.r 0 0 f.s = coords a b b d := by
  have ha : (a : ℂ) = f.r*(f.x : ℂ)^2-f.s*(f.y : ℂ)^2 := by exact_mod_cast f.aa
  have hb : (b : ℂ) = ((f.r : ℂ)+f.s)*f.x*f.y := by exact_mod_cast f.bb
  have hd : (d : ℂ) = f.r*(f.y : ℂ)^2-f.s*(f.x : ℂ)^2 := by exact_mod_cast f.dd
  funext ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    simp [W,U,V,mulVec,dotProduct,Fintype.sum_prod_type,Fin.sum_univ_two,coords,
      ha,hb,hd] <;> ring
end Frame

open Lean in
run_cmd do
  for n in #[``frame_exists, ``Frame.unitary, ``Frame.representation] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end

/-! Six positive product terms in the Schmidt basis and strictly positive partial transpose. -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker

def basis01 := coords 0 1 0 0
def basis10 := coords 0 0 1 0

def pure (x y : Bit → ℂ) : Op TwoBits := ket x ⊗ₖ ket y

def phase (a b : ℝ) (z : ℂ) :=
  pure ![(a : ℂ),z*b] ![(a : ℂ),-star z*b]

def sixTerms (a b : ℝ) :=
  (1/4 : ℂ) • (phase a b 1 + phase a b (-1) + phase a b Complex.I + phase a b (-Complex.I))
  + (1-(a : ℂ)^2*(b : ℂ)^2) • (ket basis01 + ket basis10)

def schmidtTest (r s : ℝ) := 1-ket (coords r 0 0 s)

set_option maxHeartbeats 1600000 in
theorem six_terms {a b : ℝ} (h : a^4+b^4=1) :
    schmidtTest (b^2) (a^2) = sixTerms a b := by
  have he : (a : ℂ)^4+(b : ℂ)^4=1 := by exact_mod_cast h
  have hi : Complex.I ^ 4 = 1 := by rw [show (4 : ℕ) = 2*2 by decide,pow_mul,Complex.I_sq]; norm_num
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp only [schmidtTest,sixTerms,phase,pure,ket,Matrix.sub_apply,Matrix.add_apply,
      Matrix.smul_apply,smul_eq_mul,kroneckerMap_apply,vecMulVec_apply,Pi.star_apply] <;>
    norm_num [basis01,basis10,coords,Matrix.one_apply] <;>
    ring_nf <;> (try simp only [Complex.I_sq,hi]) <;> first | ring1 | linear_combination -he

theorem six_sqrt {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (h : r^2+s^2=1) :
    schmidtTest r s = sixTerms (Real.sqrt s) (Real.sqrt r) ∧ 0 < 1-r*s := by
  have he : Real.sqrt s ^ 4 + Real.sqrt r ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2*2 by decide,pow_mul,pow_mul,Real.sq_sqrt hs.le,Real.sq_sqrt hr.le]
    linarith
  exact ⟨by simpa [Real.sq_sqrt hr.le,Real.sq_sqrt hs.le] using six_terms he,
    by nlinarith [sq_nonneg (r-s)]⟩

def bellMatrix : Op TwoBits := of fun i j =>
  if i.1 = i.2 ∨ j.1 = j.2 then if i=j then 1 else 0
  else if i=(1,0) ∧ j=(0,1) then -1 else 1

def bellValues (r s : ℝ) := coords (s^2) (1+r*s) (1-r*s) (r^2)

set_option maxHeartbeats 800000 in
theorem bell_diagonal {r s : ℝ} (h : r^2+s^2=1) :
    gamma (schmidtTest r s)*bellMatrix = bellMatrix*diagonal (bellValues r s) := by
  have he : (r : ℂ)^2+(s : ℂ)^2=1 := by exact_mod_cast h
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [vecMulVec_apply,gamma,schmidtTest,ket,bellMatrix,bellValues,coords,Matrix.mul_diagonal,
      Matrix.mul_apply,diagonal_apply,Fintype.sum_prod_type,Fin.sum_univ_two,
      Matrix.one_apply] <;> first | ring1 | linear_combination -he

def unbell : Op TwoBits := of fun i j =>
  if i.1 = i.2 ∨ j.1 = j.2 then if i=j then 1 else 0 else bellMatrix j i / 2

theorem bell_inverse : bellMatrix * unbell = 1 := by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [unbell,bellMatrix,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two,
      Matrix.one_apply]

open Lean in
run_cmd do
  for n in #[``six_sqrt, ``bell_diagonal, ``bell_inverse] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end

/-! The finite separable cone, local changes of basis and one-sided PPT. -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker

variable {ι κ α β : Type} [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]

inductive Separable : Op (ι × κ) → Prop
  | product {A : Op ι} {B : Op κ} : A.PosSemidef → B.PosSemidef → Separable (A ⊗ₖ B)
  | plus {A B : Op (ι × κ)} : Separable A → Separable B → Separable (A+B)
  | scaled {A : Op (ι × κ)} {c : ℂ} : Separable A → 0 ≤ c → Separable (c • A)

omit [Fintype ι] [Fintype κ] in
theorem Separable.ppt {T : Op (ι × κ)} (h : Separable T) : (gamma T).PosSemidef := by
  induction h with
  | @product A B ha hb => exact ha.kronecker hb.transpose
  | plus _ _ h1 h2 => exact h1.add h2
  | scaled _ hc ih => exact ih.smul hc

omit [Fintype α] [Fintype β] in
theorem Separable.local_map {T : Op (ι × κ)} (h : Separable T)
    (E : Matrix α ι ℂ) (F : Matrix β κ ℂ) :
    Separable ((E ⊗ₖ F)*T*(E ⊗ₖ F)ᴴ) := by
  induction h with
  | @product A B ha hb =>
    rw [conjTranspose_kronecker,← mul_kronecker_mul,← mul_kronecker_mul]
    exact .product (ha.mul_mul_conjTranspose_same E) (hb.mul_mul_conjTranspose_same F)
  | plus _ _ h1 h2 =>
    rw [Matrix.mul_add,Matrix.add_mul]
    exact .plus h1 h2
  | scaled _ hc ih =>
    rw [Matrix.mul_smul,Matrix.smul_mul]
    exact .scaled ih hc

theorem pure_sep (u v : Bit → ℂ) : Separable (pure u v) :=
  .product (ket_psd _) (ket_psd _)

theorem schmidt_sep {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (h : r^2+s^2=1) :
    Separable (schmidtTest r s) := by
  obtain ⟨he,hp⟩ := six_sqrt hr hs h
  have hb : ket basis01 = pure ![1,0] ![0,1] ∧ ket basis10 = pure ![0,1] ![1,0] := by
    constructor <;> ext ⟨i,j⟩ ⟨k,l⟩ <;>
      fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
        simp only [pure,ket,kroneckerMap_apply,vecMulVec_apply,Pi.star_apply] <;>
        simp [basis01,basis10,coords]
  rw [he,sixTerms,hb.1,hb.2]
  refine .plus (.scaled (.plus (.plus (.plus (pure_sep _ _) (pure_sep _ _))
    (pure_sep _ _)) (pure_sep _ _)) ?_) (.scaled (.plus (pure_sep _ _) (pure_sep _ _)) ?_)
  · exact div_nonneg zero_le_one (by norm_num : (0 : ℂ) ≤ 4)
  · rw [← Complex.ofReal_pow,← Complex.ofReal_pow,Real.sq_sqrt hs.le,Real.sq_sqrt hr.le,mul_comm]
    exact_mod_cast hp.le

omit [Fintype ι] in
theorem ket_map (E : Matrix ι κ ℂ) (v : κ → ℂ) :
    E*ket v*Eᴴ = ket (E *ᵥ v) := by
  rw [ket,ket,mul_vecMulVec,vecMulVec_mul,star_mulVec]

variable {a b d : ℝ}
namespace Frame
variable (f : Frame a b d)

theorem test_form (n : ℝ) :
    1-((n^2 : ℝ) : ℂ)⁻¹ • ket (coords a b b d) =
      f.W * schmidtTest (f.r/n) (f.s/n) * f.Wᴴ := by
  have h1 : coords (f.r/n) 0 0 (f.s/n) = (n : ℂ)⁻¹ • coords f.r 0 0 f.s := by
    funext ⟨i,j⟩
    fin_cases i <;> fin_cases j <;> simp [coords,div_eq_mul_inv,mul_comm]
  rw [schmidtTest,h1,mul_sub,mul_one,sub_mul,f.unitary.1,ket_map,mulVec_smul,f.representation]
  congr 1
  ext i j
  simp [vecMulVec_apply,ket,pow_two]
  ring

include f in
theorem test_separable (n : ℝ) (hn : 0 < n) (he : n^2 = a^2+2*b^2+d^2) :
    Separable (1-((n^2 : ℝ) : ℂ)⁻¹ • ket (coords a b b d)) := by
  have h1 : (f.r/n)^2+(f.s/n)^2=1 := by
    rw [div_pow,div_pow,← add_div,← f.size,← he,div_self (by positivity)]
  rw [f.test_form n]
  exact (schmidt_sep (div_pos f.r_pos hn) (div_pos f.hpos hn) h1).local_map f.U f.V
end Frame

open Lean in
run_cmd do
  for n in #[``Separable.ppt, ``schmidt_sep, ``Frame.test_separable] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end

/-! Separable optimum and strict separation by both explicit projections. -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker

variable {g s p q w z c : ℝ}

def paired {ι : Type} (A : Op (Fin 2 → ι)) : Op (ι × ι) :=
  A.submatrix (finTwoArrowEquiv ι).symm (finTwoArrowEquiv ι).symm

theorem paired_witness (p q w z c : ℝ) :
    paired (witness p q w z c) =
    (emb ⊗ₖ emb) * paired (testTwo p q w z c) * (emb ⊗ₖ emb)ᴴ := by
  let e := (finTwoArrowEquiv Trit).symm
  let f := (finTwoArrowEquiv Bit).symm
  have he : emb ⊗ₖ emb = (tensor 2 emb).submatrix e f := by
    ext i j
    simp [tensor,e,f,finTwoArrowEquiv,Fin.prod_univ_two]
  rw [he]
  unfold paired witness
  rw [conjTranspose_submatrix,submatrix_mul_equiv,submatrix_mul_equiv]

theorem Family.sep_witness (h : Family g s p q w z) (hc : 0 < c) :
    Separable (paired (witness p q w z c)) := by
  let a := w/(p^2+c)
  let b := Real.sqrt (w*z)/(p*q+c)
  let d := z/(q^2+c)
  have hp := h.hp
  have hq := h.hq
  have hw := h.hw
  have hz := h.hz
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨f⟩ := frame_exists ha hb hd (h.negative_det hc)
  let n := Real.sqrt (a^2+2*b^2+d^2)
  have hn : 0 < n := by unfold n; positivity
  have he : n^2 = a^2+2*b^2+d^2 := Real.sq_sqrt (by positivity)
  have h2 : second (words 2 p q) (words 2 w z) c = n^2 := by
    rw [he,second,← Equiv.sum_comp (finTwoArrowEquiv Bit).symm]
    simp [words,Fin.prod_univ_two,Fintype.sum_prod_type,Fin.sum_univ_two,finTwoArrowEquiv,
      a,b,d,div_pow,Real.sq_sqrt (mul_pos hw hz).le,mul_comm q p,mul_comm z w]
    ring
  let e := (finTwoArrowEquiv Bit).symm
  have hv : secVec (words 2 p q) (words 2 w z) c ∘ e = coords a b b d := by
    funext i
    exact secVec_entries hw hz i.1 i.2
  have h3 : paired (testTwo p q w z c) = 1-((n^2 : ℝ) : ℂ)⁻¹ • ket (coords a b b d) := by
    unfold paired testTwo testOp
    rw [h2,← hv]
    change (1 : Op (Fin 2 → Bit)).submatrix e e - ((n^2 : ℝ) : ℂ)⁻¹ •
      (ket (secVec (words 2 p q) (words 2 w z) c)).submatrix e e = _
    rw [submatrix_one_equiv]
    rfl
  rw [paired_witness,h3]
  exact (f.test_separable n hn he).local_map emb emb

theorem Family.sep_optimal (h : Family g s p q w z) (hd : 1-1/g < 1-s) :
    ∃ c x, 0 < c ∧ binomialS 2 p q w z c = 1/s^2 ∧
      Optimum (difference 2 s p q w z 1) x ∧ classicalTwo g (1-s) < x ∧
      Separable (paired (witness p q w z c)) ∧
      (gamma (paired (witness p q w z c))).PosSemidef ∧
      Effect (witness p q w z c) ∧ pairing (witness p q w z c) (difference 2 s p q w z 1) = x := by
  have hg : 0 < g := by linarith [h.hg]
  have hs := h.hs
  have ht : 1/g^2 < 1 := (div_lt_iff₀ (by positivity : 0 < g^2)).mpr (by nlinarith [h.hg])
  obtain ⟨c,⟨hc,hr,ho⟩,_⟩ := h.above 2 ht
  rw [one_mul] at hr ho
  obtain ⟨x,ho',hx⟩ := h.threshold
  have hw := h.sep_witness hc
  refine ⟨c,_,hc,hr,ho,(hx.mpr hd).trans_eq (ho'.unique ho),hw,hw.ppt,(h.witness_rank hc).1,?_⟩
  unfold pairing
  rw [h.witness_score hc,hr,mul_one_div,div_self (by positivity : s^2 ≠ 0),
    sub_self,mul_zero,zero_div,add_zero]

open Lean in
run_cmd do
  for n in #[``Family.sep_witness, ``Family.sep_optimal] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end

/-! Full eigenbasis of the partially transposed test on the shared sector. -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker

variable {a b d : ℝ}
namespace Frame
variable (f : Frame a b d)

theorem gamma_map (T : Op TwoBits) :
    gamma (f.W*T*f.Wᴴ) = f.W*gamma T*f.Wᴴ := by
  have hv (i j : Bit) : star (f.V i j) = f.V i j := by
    fin_cases i <;> fin_cases j <;> simp [V]
  let e : (TwoBits × TwoBits) ≃ (TwoBits × TwoBits) :=
    ⟨fun v => ((v.1.1,v.2.2),(v.2.1,v.1.2)),
     fun v => ((v.1.1,v.2.2),(v.2.1,v.1.2)),fun _ => rfl,fun _ => rfl⟩
  ext i j
  let F (v : TwoBits × TwoBits) := f.W i v.2 * gamma T v.2 v.1 * f.Wᴴ v.1 j
  have hh := Equiv.sum_comp e F
  conv_lhs at hh => rw [Fintype.sum_prod_type]
  conv_rhs at hh => rw [Fintype.sum_prod_type]
  simp only [gamma,of_apply,Matrix.mul_apply,Finset.sum_mul]
  apply Eq.trans _ hh
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  simp only [F,e,Equiv.coe_fn_mk,W,gamma,of_apply,kroneckerMap_apply,conjTranspose_apply,
    star_mul,hv]
  ring

include f in
theorem spectrum (n : ℝ) (hn : 0 < n) (he : n^2 = a^2+2*b^2+d^2) :
    let M : Op TwoBits := 1-((n^2 : ℝ) : ℂ)⁻¹ • ket (coords a b b d)
    ∃ r s : ℝ, 0 < s ∧ s ≤ r ∧ r^2+s^2 = 1 ∧ r*s = (b^2-a*d)/n^2 ∧
      (∀ i, (0 : ℂ) < bellValues r s i) ∧
      ∃ U V : Op TwoBits, U*V = 1 ∧ gamma M * U = U * diagonal (bellValues r s) := by
  intro M
  have h1 : (f.r/n)^2+(f.s/n)^2=1 := by
    rw [div_pow,div_pow,← add_div,← f.size,← he,div_self (by positivity)]
  have hr := div_pos f.r_pos hn
  have hs := div_pos f.hpos hn
  have hp := (six_sqrt hr hs h1).2
  refine ⟨f.r/n,f.s/n,hs,div_le_div_of_nonneg_right f.order hn.le,h1,?_,?_,
    f.W*bellMatrix,unbell*f.Wᴴ,?_,?_⟩
  · rw [f.product]
    ring
  · rintro ⟨i,j⟩
    have hpos (x : ℝ) (hx : 0 < x) : (0 : ℂ) < x := by exact_mod_cast hx
    apply hpos
    fin_cases i <;> fin_cases j
    · exact (show 0 < (f.s/n)^2 by positivity)
    · exact (show 0 < 1+f.r/n*(f.s/n) by positivity)
    · exact hp
    · exact (show 0 < (f.r/n)^2 by positivity)
  · rw [Matrix.mul_assoc,← Matrix.mul_assoc bellMatrix,bell_inverse,one_mul,f.unitary.1]
  · unfold M
    rw [f.test_form,f.gamma_map,Matrix.mul_assoc _ f.Wᴴ,← Matrix.mul_assoc f.Wᴴ,
      f.unitary.2,one_mul,Matrix.mul_assoc,bell_diagonal h1,Matrix.mul_assoc]
end Frame

open Lean in
run_cmd do
  for n in #[``Frame.spectrum] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment Filter Topology
open scoped Matrix MatrixOrder ComplexOrder Kronecker

/-- Frontier in the real space of Hermitian operators on the two qutrits. -/
def OnSepBoundary (M : Op (Trit × Trit)) : Prop :=
  ∃ h : M.IsHermitian, (⟨M,h⟩ : {A : Op (Trit × Trit) // A.IsHermitian}) ∈
    frontier {A | Separable A.val}

variable {g s p q w z c : ℝ}

theorem Family.witness_boundary (h : Family g s p q w z) (hc : 0 < c) :
    OnSepBoundary (paired (witness p q w z c)) := by
  let M := paired (witness p q w z c)
  have hm : M.IsHermitian :=
    (h.witness_rank hc).1.1.isHermitian.submatrix (finTwoArrowEquiv Trit).symm
  let i : Trit × Trit := (.inr (), .inr ())
  have hz : M i i = 0 := by
    unfold M
    rw [paired_witness]
    simp [i, Matrix.mul_apply, Matrix.kroneckerMap_apply, emb]
  let f : ℝ → {A : Op (Trit × Trit) // A.IsHermitian} := fun t =>
    ⟨M - (t : ℂ) • 1, hm.sub (by simp [Matrix.IsHermitian])⟩
  have hf : Continuous f := by
    apply Continuous.subtype_mk
    fun_prop
  have h0 : f 0 = ⟨M,hm⟩ := by ext1; simp [f]
  refine ⟨hm, ?_⟩
  rw [frontier_eq_closure_inter_closure]
  refine ⟨subset_closure (h.sep_witness hc), ?_⟩
  have ht := (hf.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  rw [h0] at ht
  apply mem_closure_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with t ht'
  change 0 < t at ht'
  change ¬ Separable (M - (t : ℂ) • 1)
  intro hsep
  have hn := hsep.ppt.diag_nonneg (i := i)
  change (0 : ℂ) ≤ (M - (t : ℂ) • 1) i i at hn
  simp [hz, Complex.le_def] at hn
  linarith

theorem Family.explicit_boundary (h : Family g s p q w z) :
    OnSepBoundary (paired (witness p q w z (excessRoot g s))) := by
  have hg : 0 < g := by linarith [h.hg]
  have hs := h.hs
  exact h.witness_boundary (div_pos (mul_pos (by positivity) (sub_pos.mpr h.hg)) (by positivity))

theorem Family.optimal_boundary (h : Family g s p q w z) (hd : 1-1/g < 1-s) :
    ∃ c x, 0 < c ∧ binomialS 2 p q w z c = 1/s^2 ∧
      Optimum (difference 2 s p q w z 1) x ∧ classicalTwo g (1-s) < x ∧
      Effect (witness p q w z c) ∧ pairing (witness p q w z c) (difference 2 s p q w z 1) = x ∧
      OnSepBoundary (paired (witness p q w z c)) := by
  obtain ⟨c,x,hc,hr,ho,hx,_,_,he,hv⟩ := h.sep_optimal hd
  exact ⟨c,x,hc,hr,ho,hx,he,hv,h.witness_boundary hc⟩

open Lean in
run_cmd do
  for n in #[``Family.witness_boundary, ``Family.explicit_boundary, ``Family.optimal_boundary] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end
