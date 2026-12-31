module
public import InfoTheory.PaperProofs.QuantumHockeyStickCompositionSupport.Atoms
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import InfoTheory.PaperProofs.QuantumHockeyStickCompositionSupport.QubitStrict
public import InfoTheory.PaperProofs.QuantumHockeyStickCompositionSupport.SlopeGain

@[expose] public section

/-! Common-part removal and the tensor inequality for general nonnegative Bayes errors. -/
noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker

namespace Helstrom
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B G J P X Y Z : Op ι}

def conjBy (G A : Op ι) := G*A*Gᴴ

omit [DecidableEq ι] in
theorem cb_add (G A B : Op ι) : conjBy G (A+B) = conjBy G A+conjBy G B := by
  rw [conjBy,conjBy,conjBy,mul_add,add_mul]

omit [DecidableEq ι] in
theorem cb_sub (G A B : Op ι) : conjBy G (A-B) = conjBy G A-conjBy G B := by
  rw [conjBy,conjBy,conjBy,mul_sub,sub_mul]

omit [DecidableEq ι] in
theorem cb_mul (G A B : Op ι) : conjBy G (conjBy A B) = conjBy (G*A) B := by
  simp only [conjBy,conjTranspose_mul,Matrix.mul_assoc]

theorem cb_one (A : Op ι) : conjBy 1 A=A := by simp [conjBy]

theorem root_unit (h : A.PosDef) :
    ∃ G H : Op ι, G*H=1 ∧ H*G=1 ∧ Gᴴ=G ∧ G*G=A ∧ ∀ P : Op ι, P*A=A*P → P*G=G*P := by
  let G := CFC.sqrt A
  have hu : IsUnit G := (CFC.isUnit_sqrt_iff A h.posSemidef.nonneg).mpr h.isUnit
  have hd := G.isUnit_iff_isUnit_det.mp hu
  refine ⟨G,G⁻¹,mul_nonsing_inv G hd,nonsing_inv_mul G hd,(CFC.sqrt_nonneg A).isSelfAdjoint,
    CFC.sqrt_mul_sqrt_self A h.posSemidef.nonneg,?_⟩
  intro P hp
  have hc : Commute A P := hp.symm
  exact (hc.cfcₙ_nnreal NNReal.sqrt).eq.symm

theorem white_shared (ha : A.PosSemidef) (hb : B.PosSemidef) (hs : A+B=1)
    (hu : A-B=X-Y) (hp : Effect P) (hi : P*P=P) (hx : P*X=X) (hy : P*Y=0) (hxsa : Xᴴ=X) :
    ∃ W : Op ι, W.PosSemidef ∧ A=X+W ∧ B=Y+W := by
  let Q := 1-P
  have hxp : X*P=X := by
    simpa only [conjTranspose_mul,show Pᴴ=P from hp.1.isHermitian,hxsa] using
      congrArg conjTranspose hx
  let W := P*B*P + Q*A*Q
  have hw : W.PosSemidef := by
    simpa only [show Pᴴ=P from hp.1.isHermitian,show Qᴴ=Q from hp.2.isHermitian] using
      (hb.mul_mul_conjTranspose_same P).add (ha.mul_mul_conjTranspose_same Q)
  have h1 : P*B=P*A-X := by
    have hh : P*(A-B)=X := by rw [hu,mul_sub,hx,hy,sub_zero]
    rw [mul_sub] at hh
    rw [← hh];abel
  have hpa : P*A+A*P=P*A*P+P*A*P := by
    have hl : P*A+P*A=P+X := by
      rw [← mul_add,show A+A=A+B+(A-B) by abel,hs,hu,mul_add,mul_one,mul_sub,hx,hy,sub_zero]
    have hr := congrArg conjTranspose hl
    rw [conjTranspose_add,conjTranspose_mul,conjTranspose_add,
      show Pᴴ=P from hp.1.isHermitian,show Aᴴ=A from ha.isHermitian,hxsa] at hr
    have hq : A*P=P*A := by
      apply smul_right_injective _ (show (2 : ℂ) ≠ 0 by norm_num)
      change (2 : ℂ) • (A*P)=(2 : ℂ) • (P*A)
      rw [two_smul,two_smul,hl,hr]
    rw [Matrix.mul_assoc P A P,hq,← Matrix.mul_assoc,hi]
  have hh : A=X+W := by
    unfold W Q
    rw [h1,sub_mul,hxp,sub_mul,one_mul,mul_sub,mul_one,sub_mul]
    rw [show X+(P*A*P-X+(A-P*A-(A*P-P*A*P)))=A+(P*A*P+P*A*P)-(P*A+A*P) by abel,hpa]
    abel
  exact ⟨W,hw,hh,by rw [hh] at hu;exact (show B=Y+W from by
    rw [show B=X+W-(X+W-B) by abel,hu];abel)⟩

theorem white (ha : A.PosSemidef) (hb : B.PosSemidef) (hu : (A+B).PosDef) :
    ∃ U V X Y W P : Op ι, U*V=1 ∧ V*U=1 ∧ X.PosSemidef ∧ Y.PosSemidef ∧
      W.PosSemidef ∧ A=conjBy U (X+W) ∧ B=conjBy U (Y+W) ∧ P*X=X ∧ P*Y=0 := by
  obtain ⟨U,V,huv,hvu,hu',he,_⟩ := root_unit hu
  have h1 := ha.mul_mul_conjTranspose_same V
  have h2 := hb.mul_mul_conjTranspose_same V
  have h3 : conjBy V A + conjBy V B = 1 := by
    rw [← cb_add,← he,conjBy,← Matrix.mul_assoc,hvu,one_mul,← hu',← conjTranspose_mul,hvu,
      conjTranspose_one]
  obtain ⟨X,Y,P,h,hp,hi,hx,hy,_⟩ := jordan (h1.isHermitian.sub h2.isHermitian)
  obtain ⟨W,hw,hw1,hw2⟩ := white_shared h1 h2 h3 h.sub hp hi hx hy h.hx.isHermitian
  refine ⟨U,V,X,Y,W,P,huv,hvu,h.hx,h.hy,hw,?_,?_,hx,hy⟩
  · change conjBy V A=X+W at hw1
    rw [← hw1,cb_mul,huv,cb_one]
  · change conjBy V B=Y+W at hw2
    rw [← hw2,cb_mul,huv,cb_one]

theorem signed_eq (D F K L J X Y P : Op ι) (hf : F*D=1) (hj : J*J=1)
    (hd : K-L=J) (hk : K=conjBy D X) (hl : L=conjBy D Y)
    (hx : P*X=X) (hy : P*Y=0) : K*J*K=K := by
  have h1 : D*P*F*K=K := by
    rw [hk,conjBy,Matrix.mul_assoc (D*P) F,← Matrix.mul_assoc F,← Matrix.mul_assoc F,hf,
      one_mul,← Matrix.mul_assoc,Matrix.mul_assoc D P,hx]
  have h2 : D*P*F*L=0 := by
    rw [hl,conjBy,Matrix.mul_assoc (D*P) F,← Matrix.mul_assoc F,← Matrix.mul_assoc F,hf,
      one_mul,← Matrix.mul_assoc,Matrix.mul_assoc D P,hy,Matrix.mul_zero,Matrix.zero_mul]
  have h3 : D*P*F*J=K := by rw [← hd,mul_sub,h1,h2,sub_zero]
  conv_lhs => lhs;lhs;rw [← h3]
  rw [Matrix.mul_assoc (D*P*F),hj,mul_one,h1]

theorem whiten_decompose (ha : A.PosSemidef) (hb : B.PosSemidef) (hu : (A+B).PosDef)
    (hp : Effect P) (hi : P*P=P) (hg : P*G=G*P) (huv : G*Z=1) (hvu : Z*G=1)
    (hs : J=P+P-1) (hd : A-B=conjBy G J) :
    Decomposed A B (Cost A B P) := by
  obtain ⟨U,V,X,Y,W,Q,_,hv,hx,hy,hw,ha',hb',hx',hy'⟩ := white ha hb hu
  let D := Z*U
  let F := V*G
  let K := conjBy D X
  let L := conjBy D Y
  have hf : F*D=1 := by unfold F D;rw [← Matrix.mul_assoc,Matrix.mul_assoc V,huv,mul_one,hv]
  have hg' : G*D=U := by unfold D;rw [← Matrix.mul_assoc,huv,one_mul]
  have he : K-L=J := by
    change conjBy D X-conjBy D Y=J
    have h1 : A-B=conjBy U (X-Y) := by
      rw [ha',hb',← cb_sub,add_sub_add_right_eq_sub]
    rw [← cb_sub,← cb_mul,← h1,hd,cb_mul,hvu,cb_one]
  have hj : J*J=1 := by
    simp only [hs,sub_mul,mul_sub,add_mul,mul_add,one_mul,mul_one,hi];abel
  have h : Signed K L J P := ⟨hx.mul_mul_conjTranspose_same _,hy.mul_mul_conjTranspose_same _,
    hp,hi,he,hs,signed_eq D F K L J X Y Q hf hj he rfl rfl hx' hy'⟩
  have h0 := h.split hg
  change Decomposed (conjBy G (conjBy D X)) (conjBy G (conjBy D Y)) _ at h0
  have hh := h0.add (decomposed_shared P (hw.mul_mul_conjTranspose_same U))
  change Decomposed (conjBy G K+conjBy U W) (conjBy G L+conjBy U W)
    (Cost (conjBy G K) (conjBy G L) P+Cost (conjBy U W) (conjBy U W) P) at hh
  rw [← cost_add,show K=conjBy D X from rfl,show L=conjBy D Y from rfl,cb_mul,cb_mul,hg',
    ← cb_add,← cb_add,← ha',← hb'] at hh
  exact hh

def bump (A P : Op ι) (e : ℝ) := A + (e : ℂ) • P

theorem Error.regularize {m : ℝ} (h : Error A B m) :
    ∃ P : Op ι, ∀ e : ℝ, 0 < e →
      Decomposed (bump A P e) (bump B (1-P) e) m := by
  obtain ⟨X,Y,P,hs,hp,hi,hx,hy,ho⟩ := jordan (h.left.isHermitian.sub h.right.isHermitian)
  have hm : Cost A B P=m := by
    have h1 : Error A B (A.trace.re-X.trace.re) := ⟨h.left,h.right,by simpa⟩
    rw [Cost,hs.sub,mul_sub,hx,hy,sub_zero,h1.unique h]
  have hx' : X*P=X := by
    simpa only [conjTranspose_mul,show Pᴴ=P from hp.1.isHermitian,
      show Xᴴ=X from hs.hx.isHermitian] using congrArg conjTranspose hx
  have hy' : Y*P=0 := adj_eq_zero hp.1 hs.hy hy
  refine ⟨P,fun e he => ?_⟩
  have he' : (0 : ℂ) < e := by exact_mod_cast he
  let M := X+Y+(e : ℂ) • (1 : Op ι)
  have hid : ((e : ℂ) • (1 : Op ι)).PosDef := PosDef.one.smul he'
  have hM : M.PosDef := PosDef.posSemidef_add (hs.hx.add hs.hy) hid
  have hc : P*M=M*P := by
    unfold M
    rw [mul_add,mul_add,add_mul,add_mul,hx,hx',hy,hy',mul_smul_comm,smul_mul_assoc,
      mul_one,one_mul]
  obtain ⟨G,Z,hgz,hzg,hg,hg2,hcg⟩ := root_unit hM
  have hgp := hcg P hc
  let J := P+P-1
  have hj : J*G=G*J := by
    unfold J
    rw [sub_mul,add_mul,one_mul,mul_sub,mul_add,mul_one,hgp]
  have h1 : bump A P e + bump B (1-P) e = A+B+(e : ℂ) • (1 : Op ι) := by
    unfold bump
    rw [smul_sub]
    abel
  have h2 : bump A P e - bump B (1-P) e = conjBy G J := by
    rw [conjBy,hg,Matrix.mul_assoc,hj,← Matrix.mul_assoc,hg2]
    unfold M J bump
    rw [show A+(e : ℂ) • P-(B+(e : ℂ) • (1-P)) =
      A-B+(e : ℂ) • (P+P-1) by module,hs.sub,add_mul,smul_mul_assoc,one_mul,
      mul_sub,mul_add,add_mul,hx',hy',mul_one]
    abel
  have hu : (bump A P e + bump B (1-P) e).PosDef := by
    rw [h1]
    exact PosDef.posSemidef_add (h.left.add h.right) hid
  have h3 : Cost (bump A P e) (bump B (1-P) e) P=Cost A B P := by
    rw [bump,bump,cost_add,add_eq_left,Cost,mul_sub P ((e : ℂ) • P),mul_smul_comm,mul_smul_comm,hi,mul_sub,mul_one,hi,
      sub_self,smul_zero,sub_zero,sub_self]
  rw [← hm,← h3]
  exact whiten_decompose (h.left.add (hp.1.smul he'.le)) (h.right.add (hp.2.smul he'.le)) hu
    hp hi hgp hgz hzg rfl h2

open Filter Topology

theorem supermultiplicative {κ : Type} [Fintype κ] [DecidableEq κ]
    {C D : Op κ} {m n : ℝ} (h : Error A B m) (j : Error C D n)
    {T : Op (ι × κ)} (ht : Effect T) :
    m*n ≤ Cost (A ⊗ₖ C) (B ⊗ₖ D) T := by
  obtain ⟨P,hp⟩ := h.regularize
  obtain ⟨Q,hq⟩ := j.regularize
  let f (e : ℝ) := Cost ((bump A P e) ⊗ₖ (bump C Q e))
    ((bump B (1-P) e) ⊗ₖ (bump D (1-Q) e)) T
  have hc : Continuous f := by
    simp only [f,Cost,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.sub_apply,
      Matrix.add_apply,kroneckerMap_apply,bump,Matrix.smul_apply,smul_eq_mul]
    fun_prop
  have he : ∀ᶠ e in 𝓝[>] (0 : ℝ), m*n ≤ f e := by
    filter_upwards [self_mem_nhdsWithin] with e he
    exact (hp e he).product (hq e he) ht
  have h0 := ge_of_tendsto (hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto he
  simpa [f,bump] using h0

end Helstrom

open Lean in
run_cmd do
  for n in #[``Helstrom.white, ``Helstrom.whiten_decompose, ``Helstrom.supermultiplicative] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end

/-! Finite-copy upper bound for arbitrary unequal local dimensions. -/
noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker

namespace Helstrom
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {A B : Op ι} {C D : Op κ} {m n g s δ : ℝ} {X : Experiment ι}

structure Lower (A B : Op ι) (m : ℝ) : Prop where
  left : A.PosSemidef
  right : B.PosSemidef
  nn : 0 ≤ m
  bound : ∀ T : Op ι, Effect T → m ≤ Cost A B T

theorem Lower.product (h : Lower A B m) (j : Lower C D n) :
    Lower (A ⊗ₖ C) (B ⊗ₖ D) (m*n) := by
  obtain ⟨x,hx⟩ := exists_error h.left h.right
  obtain ⟨y,hy⟩ := exists_error j.left j.right
  obtain ⟨T,ht,he⟩ := hx.attained
  obtain ⟨S,hs,hf⟩ := hy.attained
  refine ⟨h.left.kronecker j.left,h.right.kronecker j.right,mul_nonneg h.nn j.nn,?_⟩
  intro W hw
  exact (mul_le_mul ((h.bound _ ht).trans_eq he) ((j.bound _ hs).trans_eq hf) j.nn
    hx.bounds.1).trans (supermultiplicative hx hy hw)

theorem Lower.transfer (e : ι ≃ κ) (hc : C.submatrix e e=A) (hd : D.submatrix e e=B)
    (hp : C.PosSemidef) (hq : D.PosSemidef) (h : Lower A B m) : Lower C D m := by
  refine ⟨hp,hq,h.nn,?_⟩
  intro T ht
  have ht' (M : Op κ) : (M.submatrix e e).trace=M.trace := Equiv.sum_comp e (fun i => M i i)
  have he := h.bound _ (compress_effect ht e.injective)
  rw [← hc,← hd,Cost,ht',show C.submatrix e e-D.submatrix e e=(C-D).submatrix e e from rfl,submatrix_mul_equiv,ht'] at he
  exact he

theorem product_lower {k : ℕ} {κ : Fin k → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (A B : ∀ i, Op (κ i)) (m : Fin k → ℝ) (h : ∀ i, Lower (A i) (B i) (m i)) :
    Lower (many A) (many B) (∏ i, m i) := by
  have ha := many_psd fun i => (h i).left
  have hb := many_psd fun i => (h i).right
  induction k with
  | zero =>
    have he : many A=many B := by ext i j;simp [many]
    refine ⟨ha,hb,prod_nonneg fun i _ => (h i).nn,?_⟩
    intro T ht
    simp [Cost,he,many_trace]
  | succ k ih =>
    let A' := fun i : Fin k => A i.succ
    let B' := fun i : Fin k => B i.succ
    have h' := ih (κ := fun i => κ i.succ) A' B' (fun i => m i.succ) (fun i => h i.succ)
      (many_psd fun i => (h i.succ).left) (many_psd fun i => (h i.succ).right)
    rw [Fin.prod_univ_succ]
    apply Lower.transfer (Fin.consEquiv κ) _ _ ha hb ((h 0).product h') <;>
      ext i j <;> simp [A',B',many,Fin.consEquiv_apply,Fin.prod_univ_succ]

def retained (g s : ℝ) := min s ((1+s)/(1+g))

theorem scalar_retained {u v : ℝ} (hg : 1 < g) (hs : 0 ≤ s) (ht : s ≤ g)
    (hd : δ ≤ 1) (hu : 0 ≤ u) (_hv : 0 ≤ v) (hf : 1-δ ≤ u+g*v) (hr : 1-δ ≤ g*u+v) :
    (1-δ)*retained g s ≤ u+s*v := by
  unfold retained
  rcases le_total (g*s) 1 with he|he
  · apply le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (sub_nonneg.mpr hd))
    nlinarith [mul_le_mul_of_nonneg_left hr hs,mul_le_mul_of_nonneg_right he hu]
  apply le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (sub_nonneg.mpr hd))
  rw [← mul_div_assoc,div_le_iff₀ (by linarith)]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hg)
  nlinarith [mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr he),
    mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr ht)]

theorem single_lower (h : Admissible X g δ) (hg : 1 < g) (hd : δ ≤ 1)
    (hs : 0 ≤ s) (ht : s ≤ g) :
    Lower X.r ((s : ℂ) • X.s) ((1-δ)*retained g s) := by
  have hg' : 0 < g := by linarith
  refine ⟨h.1.1.1,h.1.2.1.smul (by exact_mod_cast hs),mul_nonneg (sub_nonneg.mpr hd)
    (le_min hs (by positivity)),?_⟩
  intro T hT
  have hf : (T*diff X g).trace.re ≤ δ := h.2.1 T hT
  have hr : ((1-T)*diff X.swap g).trace.re ≤ δ := h.2.2 _ (complement hT)
  rw [diff_value] at hf
  rw [reverse_value h.1] at hr
  rw [Cost,h.1.1.2,Complex.one_re,mul_sub,mul_smul_comm,trace_sub,trace_smul,
    smul_eq_mul,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,sub_sub_eq_add_sub,add_sub_right_comm]
  exact scalar_retained hg hs ht hd (sub_nonneg.mpr (test_bounds hT h.1.1).2)
    (test_bounds hT h.1.2).1 (by linarith) (by linarith)

theorem full_lower (h : Admissible X g δ) (hg : 1 < g) (hd : δ ≤ 1) :
    Lower X.r ((g : ℂ) • X.s) (1-δ) := by
  have h0 := single_lower h hg hd (zero_le_one.trans hg.le) le_rfl
  rwa [retained,div_self (by linarith : 1+g ≠ 0),min_eq_right hg.le,mul_one] at h0

theorem k_upper {k : ℕ} {κ : Fin (k+1) → Type} [∀ i, Fintype (κ i)]
    [∀ i, DecidableEq (κ i)] (X : ∀ i, Experiment (κ i)) (D : Fin (k+1) → ℝ)
    (h : ∀ i, Admissible (X i) g (D i)) (hg : 1 < g) (hd : ∀ i, D i ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ g^(k+1))
    {T : Op (∀ i, κ i)} (hT : Effect T) :
    (T * (many (fun i => (X i).r) - (t : ℂ) • many (fun i => (X i).s))).trace.re ≤
      1 - (∏ i, (1-D i)) * retained g (t/g^k) := by
  have hg' : 0 < g := by linarith
  let s := t/g^k
  have hs : 0 ≤ s := by unfold s;positivity
  have hs' : s ≤ g := by
    rw [pow_succ',← div_le_iff₀ (by positivity : 0 < g^k)] at hu
    exact hu
  let a : Fin (k+1) → ℝ := Fin.cons s (fun _ => g)
  let m : Fin (k+1) → ℝ := Fin.cons ((1-D 0)*retained g s) (fun i => 1-D i.succ)
  let R := fun i => (X i).r
  let S := fun i => (X i).s
  let B := fun i => (a i : ℂ) • S i
  have h0 : ∀ i, Lower (R i) (B i) (m i) := by
    intro i
    cases i using Fin.cases with
    | zero => exact single_lower (h 0) hg (hd 0) hs hs'
    | succ i => exact full_lower (h i.succ) hg (hd _)
  have h1 := (product_lower R B m h0).bound T hT
  have h2 : ∏ i, m i = (∏ i, (1-D i))*retained g s := by
    simp [m,Fin.prod_univ_succ,mul_comm,mul_assoc,mul_left_comm]
  have h3 : ∏ i, a i = t := by
    rw [Fin.prod_univ_succ]
    simpa [a,s] using div_mul_cancel₀ t (show g^k ≠ 0 by positivity)
  have h4 : many B=(t : ℂ) • many S := by
    ext i j
    simp [B,many,prod_mul_distrib,← Complex.ofReal_prod,h3]
  have h5 : State (many R) := many_state fun i => (h i).1.1
  rw [Cost,h2,h4,h5.2,Complex.one_re] at h1
  exact le_sub_comm.mp h1
end Helstrom

open Lean in
run_cmd do
  for n in #[``Helstrom.product_lower, ``Helstrom.k_upper] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end

/-! Pointwise and compact-uniform sandwich, formulated with arbitrary slacks and feasible effects. -/
noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker

open Filter Topology
namespace Slope
variable {a b η : ℝ} {f : ℝ → ℝ} {R : ℝ → ℝ → ℝ → Prop}

theorem uniform_below (hf : Continuous f) (hη : 0 < η)
    (h : ∀ t ∈ Set.Icc a b, ∀ c < f t, ∀ᶠ e in Small, R e t c)
    (hm : ∀ e > 0, ∀ t u c d, t ≤ u → c ≤ d → R e u d → R e t c) :
    ∀ᶠ e in Small, ∀ t ∈ Set.Icc a b, R e t (f t-η) := by
  classical
  let I := Set.Icc a b
  have point (t : ℝ) (ht : t ∈ I) :
      ∃ u ∈ I, f t-η/2 < f u ∧ ∀ᶠ v in 𝓝[I] t, v ≤ u ∧ f v-η ≤ f t-η/2 := by
    have hv : ∀ᶠ v in 𝓝[I] t, f v-η ≤ f t-η/2 := by
      filter_upwards [hf.continuousWithinAt (s := I) (x := t) |>.tendsto |>.eventually
        (gt_mem_nhds (show f t < f t+η/2 by linarith))] with v hv
      linarith
    rcases ht.2.eq_or_lt with he|he
    · refine ⟨t,ht,by linarith,?_⟩
      filter_upwards [self_mem_nhdsWithin,hv] with v hv' hv
      exact ⟨hv'.2.trans_eq he.symm,hv⟩
    have h₁ : ∀ᶠ u in 𝓝[>] t, f t-η/2 < f u :=
      hf.continuousWithinAt.tendsto.eventually (lt_mem_nhds (by linarith))
    have h₂ : ∀ᶠ u in 𝓝[>] t, u < b := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds he)
    have h₃ : ∀ᶠ u in 𝓝[>] t, t < u := self_mem_nhdsWithin
    obtain ⟨u,h1,h2,h3⟩ := (h₁.and (h₂.and h₃)).exists
    refine ⟨u,⟨ht.1.trans h3.le,h2.le⟩,h1,?_⟩
    have hu : ∀ᶠ v in 𝓝[I] t, v < u := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h3)
    exact (hu.and hv).mono fun _ hh => ⟨hh.1.le,hh.2⟩
  choose u hu h₁ h₂ using point
  obtain ⟨s,hs⟩ := (show IsCompact I from isCompact_Icc).elim_nhdsWithin_subcover'
    (fun t ht => {v | v ≤ u t ht ∧ f v-η ≤ f t-η/2}) h₂
  have hh : ∀ᶠ e in Small, ∀ t ∈ s, R e (u t t.2) (f t-η/2) :=
    (eventually_all_finset s).2 fun t _ => h _ (hu t t.2) _ (h₁ t t.2)
  filter_upwards [positive,hh] with e he hh
  intro t ht
  obtain ⟨v,hv,hv'⟩ := Set.mem_iUnion₂.mp (hs ht)
  exact hm e he _ _ _ _ hv'.1 hv'.2 (hh _ hv)

theorem uniform_above (hf : Continuous f) (hη : 0 < η)
    (h : ∀ t ∈ Set.Icc a b, ∀ c > f t, ∀ᶠ e in Small, R e t c)
    (hm : ∀ e > 0, ∀ t u c d, t ≤ u → c ≤ d → R e t c → R e u d) :
    ∀ᶠ e in Small, ∀ t ∈ Set.Icc a b, R e t (f t+η) := by
  have h₁ : Continuous (fun t => -f (-t)) := by fun_prop
  have h₂ := uniform_below (a := -b) (b := -a) (R := fun e t c => R e (-t) (-c))
    h₁ hη (fun t ht c hc => h (-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩ (-c)
      (by linarith))
    (fun e he t u c d ht hc => hm e he _ _ _ _ (neg_le_neg ht) (neg_le_neg hc))
  filter_upwards [h₂] with e h'
  intro t ht
  simpa only [neg_neg,neg_sub,sub_neg_eq_add,add_comm] using
    h' (-t) ⟨neg_le_neg ht.2,neg_le_neg ht.1⟩

variable {k : ℕ} {τ c : ℝ}

def Achieved (D : Fin k → ℝ) (e τ c : ℝ) :=
  ∃ A : Fin k → Experiment (Bit ⊕ (Unit ⊕ Unit)), (∀ i, Admissible (A i) (1+e) (D i)) ∧
    ∃ T, Effect T ∧ 1-shared D + shared D*e*c < (T*diff (series A) (1+τ*e)).trace.re

def Bounded (D : Fin k → ℝ) (e τ c : ℝ) :=
  ∀ (κ : Fin k → Type) [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (X : ∀ i, Experiment (κ i)), (∀ i, Admissible (X i) (1+e) (D i)) →
    ∀ T, Effect T →
      (T*(many (fun i => (X i).r)-((1+τ*e : ℝ) : ℂ) • many (fun i => (X i).s))).trace.re
        ≤ 1-shared D + shared D*e*c

theorem achieved_mono {D : Fin k → ℝ} (hd : ∀ i, 0 < D i ∧ D i < 1)
    (e : ℝ) (he : 0 < e) (t u c d : ℝ) (ht : t ≤ u) (hc : c ≤ d) (h : Achieved D e u d) :
    Achieved D e t c := by
  obtain ⟨A,ha,T,hT,h⟩ := h
  refine ⟨A,ha,T,hT,?_⟩
  have hv := series_valid fun i => (ha i).1
  have hs : 0 < shared D := prod_pos fun i _ => sub_pos.mpr (hd i).2
  rw [diff_value] at h ⊢
  linarith [mul_le_mul_of_nonneg_left hc (mul_pos hs he).le,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht he.le) (test_bounds hT hv.2).1]

theorem attained (hτ : 0 ≤ τ) (hk : τ < (k+2 : ℕ))
    (hc : c < ((k : ℝ)+2-τ)/((k : ℝ)+2+1)) {D : Fin (k+2) → ℝ}
    (hd : ∀ i, 0 < D i ∧ D i < 1) : ∀ᶠ e in Small, Achieved D e τ c := by
  obtain ⟨κ,_,hh⟩ := lower_slope hτ hk hc hd
  filter_upwards [hh] with e h
  obtain ⟨hv,x,hx,hy⟩ := h
  let A := fun i => (four (s κ e) (p κ e) (q κ e) (w κ e) (z κ e) (liftWeights κ e D i)).swap
  obtain ⟨T,hT,ht⟩ := hx.2
  simp only [H,Complex.ofReal_one,one_smul] at ht
  exact ⟨A,fun i => ⟨(hv i).1.swap,(hv i).2.2,(hv i).2.1⟩,T,hT,hy.trans_eq ht.symm⟩

theorem uniform_attained {D : Fin (k+2) → ℝ} (hd : ∀ i, 0 < D i ∧ D i < 1)
    (ha : 0 ≤ a) (hb : b < (k+2 : ℕ)) (hη : 0 < η) :
    ∀ᶠ e in Small, ∀ t ∈ Set.Icc a b, Achieved D e t (((k : ℝ)+2-t)/((k : ℝ)+2+1)-η) :=
  uniform_below (f := fun t => ((k : ℝ)+2-t)/((k : ℝ)+2+1)) (by fun_prop) hη
    (fun _ ht _ hc => attained (ha.trans ht.1) (ht.2.trans_lt hb) hc hd) (achieved_mono hd)

theorem bounded_mono {D : Fin k → ℝ} (hd : ∀ i, 0 < D i ∧ D i < 1)
    (e : ℝ) (he : 0 < e) (t u c d : ℝ) (ht : t ≤ u) (hc : c ≤ d) (h : Bounded D e t c) :
    Bounded D e u d := by
  intro κ _ _ X hX T hT
  have h1 := h κ X hX T hT
  let A : Experiment (∀ i, κ i) := ⟨many fun i => (X i).r,many fun i => (X i).s⟩
  have hv : A.Valid := ⟨many_state fun i => (hX i).1.1,many_state fun i => (hX i).1.2⟩
  have hs : 0 < shared D := prod_pos fun i _ => sub_pos.mpr (hd i).2
  change (T*diff A (1+t*e)).trace.re ≤ _ at h1
  change (T*diff A (1+u*e)).trace.re ≤ _
  rw [diff_value] at h1 ⊢
  linarith [mul_le_mul_of_nonneg_left hc (mul_pos hs he).le,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht he.le) (test_bounds hT hv.2).1]

theorem bounded {D : Fin (k+1) → ℝ} (hd : ∀ i, 0 < D i ∧ D i < 1)
    (hτ : 0 ≤ τ) (hl : (k : ℝ)-1 ≤ τ) (hk : τ < (k+1 : ℕ))
    (hc : ((k : ℝ)+1-τ)/2 < c) : ∀ᶠ e in Small, Bounded D e τ c := by
  have hg : First (fun e => 1+e) 1 1 := by simpa using threshold_first 1
  let u := fun e => (1+τ*e)/(1+e)^k
  have hu : First u 1 (τ-k) := by
    simpa [u] using (threshold_first τ).div (hg.pow k) one_ne_zero
  have hv : First (fun e => (1+u e)/(1+(1+e))) 1 ((τ-((k : ℝ)+1))/2) := by
    convert ((First.const 1).add hu).div ((First.const 1).add hg) (by norm_num) using 1 <;> ring
  have hw : First (fun e => 1-e*c) 1 (-c) := by
    simpa using (First.const 1).sub (First.id.mul (First.const c))
  filter_upwards [positive,below_top hτ hk,first_positive hu hw (by linarith),
    first_positive hv hw (by linarith)] with e he h1 h2 h3
  intro κ _ _ X hX T hT
  have hb := Helstrom.k_upper X D hX (by linarith) (fun i => (hd i).2.le) h1.1.le h1.2.le hT
  refine hb.trans ?_
  change 1-shared D*Helstrom.retained (1+e) (u e) ≤ _
  have hs : 0 < shared D := prod_pos fun i _ => sub_pos.mpr (hd i).2
  have hr : 1-e*c ≤ Helstrom.retained (1+e) (u e) := le_min h2.le h3.le
  linarith [mul_le_mul_of_nonneg_left hr hs.le]

theorem uniform_bounded {D : Fin (k+2) → ℝ} (hd : ∀ i, 0 < D i ∧ D i < 1)
    (ha : (k : ℝ) ≤ a) (hb : b < (k+2 : ℕ)) (hη : 0 < η) :
    ∀ᶠ e in Small, ∀ t ∈ Set.Icc a b, Bounded D e t (((k : ℝ)+2-t)/2+η) := by
  apply uniform_above (f := fun t => ((k : ℝ)+2-t)/2) (by fun_prop) hη _ (bounded_mono hd)
  intro t ht c hc
  have h0 := ha.trans ht.1
  exact bounded hd ((Nat.cast_nonneg k).trans h0) (by push_cast;linarith) (ht.2.trans_lt hb)
    (by push_cast;linarith)

theorem classical_mono {e t u : ℝ} (he : 0 < e) (ht : t ≤ u) (k : ℕ) :
    normalClassical k u e ≤ normalClassical k t e := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply max_le_max _ le_rfl
  apply div_le_div_of_nonneg_right _ he.le
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right
    (add_le_add_right (mul_le_mul_of_nonneg_right ht he.le) _) (by positivity)) _

theorem uniform_classical (k : ℕ) (ha : (k : ℝ)-2 ≤ a) (hb : b < k) (hη : 0 < η) :
    ∀ᶠ e in Small, ∀ t ∈ Set.Icc a b,
      (k-t)/2^k-η < normalClassical k t e ∧ normalClassical k t e < (k-t)/2^k+η := by
  have h0 (t : ℝ) (ht : t ∈ Set.Icc a b) : Near (normalClassical k t) ((k-t)/2^k) := by
    rw [← classical_top (ha.trans ht.1) (ht.2.trans_lt hb)]
    exact classical_limit k t
  have h1 : Continuous (fun t : ℝ => (k-t)/2^k) := by fun_prop
  have h2 := uniform_below (a := a) (b := b)
    (R := fun e t c => c < normalClassical k t e) h1 hη
    (fun t ht _ hc => (h0 t ht).eventually (lt_mem_nhds hc))
    (fun _ he _ _ _ _ ht hc hj => hc.trans_lt (hj.trans_le (classical_mono he ht k)))
  have h3 := uniform_above (a := a) (b := b)
    (R := fun e t c => normalClassical k t e < c) h1 hη
    (fun t ht _ hc => (h0 t ht).eventually (gt_mem_nhds hc))
    (fun _ he _ _ _ _ ht hc hj => (classical_mono he ht k).trans_lt (hj.trans_le hc))
  filter_upwards [h2,h3] with e h2 h3
  exact fun t ht => ⟨h2 t ht,h3 t ht⟩
end Slope

open Lean in
run_cmd do
  for n in #[``Slope.uniform_attained, ``Slope.uniform_bounded, ``Slope.uniform_classical] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end
