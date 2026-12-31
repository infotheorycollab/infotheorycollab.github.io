module
public import InfoTheory.PaperProofs.QuantumHockeyStickCompositionSupport.QubitPrivacy

@[expose] public section

/-! Rank-one Bayes errors and their tensor lower bound. -/
noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker

namespace Helstrom
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {X : Experiment ι} {Y : Experiment κ} {A B : Op ι} {C D : Op κ}
  {a b c d m n h t : ℝ}

structure Error (A B : Op ι) (m : ℝ) : Prop where
  left : A.PosSemidef
  right : B.PosSemidef
  opt : Optimum (A-B) (A.trace.re-m)

def Cost (A B T : Op ι) := A.trace.re-(T*(A-B)).trace.re

omit [DecidableEq ι] in
theorem cost_add (A B C D T : Op ι) :
    Cost (A+C) (B+D) T = Cost A B T + Cost C D T := by
  simp only [Cost,mul_sub,mul_add,trace_add,trace_sub,Complex.add_re,Complex.sub_re]
  ring

theorem cost_nonneg (ha : A.PosSemidef) (hb : B.PosSemidef) {T : Op ι} (ht : Effect T) :
    0 ≤ Cost A B T := by
  have h₁ := positivePairing ht.2 ha
  have h₂ := positivePairing ht.1 hb
  rw [sub_mul,one_mul,trace_sub,Complex.sub_re] at h₁
  rw [Cost,mul_sub,trace_sub,Complex.sub_re]
  linarith

theorem Error.le (e : Error A B m) {T : Op ι} (ht : Effect T) : m ≤ Cost A B T := by
  unfold Cost
  linarith [e.opt.1 T ht]

theorem Error.attained (e : Error A B m) : ∃ T : Op ι, Effect T ∧ Cost A B T = m := by
  obtain ⟨T,ht,h⟩ := e.opt.2
  refine ⟨T,ht,?_⟩
  unfold Cost
  linarith

theorem Error.unique (e : Error A B m) (f : Error A B n) : m=n := by
  obtain ⟨T,ht,h⟩ := e.attained
  obtain ⟨U,hu,j⟩ := f.attained
  exact le_antisymm ((e.le hu).trans_eq j) ((f.le ht).trans_eq h)

theorem Error.bounds (e : Error A B m) :
    0 ≤ m ∧ m ≤ A.trace.re ∧ m ≤ B.trace.re := by
  obtain ⟨T,ht,h⟩ := e.attained
  refine ⟨(cost_nonneg e.left e.right ht).trans_eq h,?_,?_⟩
  · simpa [Cost] using e.le (T := 0) ⟨PosSemidef.zero,by simp;exact PosSemidef.one⟩
  · simpa [Cost] using e.le (T := 1) ⟨PosSemidef.one,by simp;exact PosSemidef.zero⟩

theorem exists_error (ha : A.PosSemidef) (hb : B.PosSemidef) : ∃ m, Error A B m := by
  obtain ⟨P,Q,T,_,_,_,_,_,h⟩ := jordan (ha.isHermitian.sub hb.isHermitian)
  exact ⟨A.trace.re-P.trace.re,ha,hb,by simpa only [sub_sub_cancel]⟩

theorem Error.flip (e : Error A B m) : Error B A m := by
  refine ⟨e.right,e.left,?_⟩
  have h := reverse_optimum e.opt
  rw [neg_sub,trace_sub,Complex.sub_re] at h
  convert h using 1
  ring

theorem pure_mass_ordered (r : Rays X h) (ha : 0 < a) (hab : a ≤ b)
    (e : Error ((a : ℂ) • X.r) ((b : ℂ) • X.s) m) :
    a*b*h = m*(a+b-m) := by
  have hg := (one_le_div ha).mpr hab
  have hc : Continuous (overlap (b/a)) := by unfold overlap;fun_prop
  obtain ⟨z,hz,hz'⟩ := intermediate_value_Icc' zero_le_one hc.continuousOn
    (show h ∈ Set.Icc (overlap (b/a) 1) (overlap (b/a) 0) by
      simpa [overlap] using r.bounds)
  have hs := (r.exact_score hg hz.1 hz'.symm).of_one ha.le
  rw [mul_div_cancel₀ _ ha.ne'] at hs
  have he : Error ((a : ℂ) • X.r) ((b : ℂ) • X.s) (a-a*z) := by
    refine ⟨e.left,e.right,?_⟩
    simpa [Score,H,trace_smul,r.valid.1.2] using hs
  rw [e.unique he,← hz',overlap]
  have hb := ha.trans_le hab
  field_simp
  ring

theorem pure_mass (r : Rays X h) (ha : 0 < a) (hb : 0 < b)
    (e : Error ((a : ℂ) • X.r) ((b : ℂ) • X.s) m) :
    a*b*h = m*(a+b-m) := by
  rcases le_total a b with hab|hab
  · exact pure_mass_ordered r ha hab e
  · rw [mul_comm a b,add_comm a b]
    exact pure_mass_ordered r.flip hb hab e.flip

theorem pure_product (r : Rays X h) (s : Rays Y t)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (e : Error ((a : ℂ) • X.r) ((b : ℂ) • X.s) m)
    (f : Error ((c : ℂ) • Y.r) ((d : ℂ) • Y.s) n)
    {T : Op (ι × κ)} (ht : Effect T) :
    m*n ≤ Cost (((a : ℂ) • X.r) ⊗ₖ ((c : ℂ) • Y.r))
      (((b : ℂ) • X.s) ⊗ₖ ((d : ℂ) • Y.s)) T := by
  obtain ⟨z,hz⟩ := exists_error (e.left.kronecker f.left) (e.right.kronecker f.right)
  refine le_trans ?_ (hz.le ht)
  simp only [kronecker_smul,smul_kronecker,smul_smul,mul_comm (c : ℂ),mul_comm (d : ℂ),
    ← Complex.ofReal_mul] at hz
  have he := pure_mass r ha hb e
  have hf := pure_mass s hc hd f
  have h0 := pure_mass (r.times s) (mul_pos ha hc) (mul_pos hb hd) hz
  have h1 := e.bounds
  have h2 := f.bounds
  simp [trace_smul,r.valid.1.2,r.valid.2.2,s.valid.1.2,s.valid.2.2] at h1 h2
  have ha' := mul_le_mul h1.2.1 h2.2.1 h2.1 ha.le
  have hb' := mul_le_mul h1.2.2 h2.2.2 h2.1 hb.le
  have hh : m*n*(a*c+b*d-m*n) ≤ z*(a*c+b*d-z) := by
    rw [← h0,show a*c*(b*d)*(h*t) = (a*b*h)*(c*d*t) by ring,he,hf]
    rw [show m*(a+b-m)*(n*(c+d-n)) = m*n*((a+b-m)*(c+d-n)) by ring]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg h1.1 h2.1)
    nlinarith [mul_nonneg (sub_nonneg.mpr h1.2.1) (sub_nonneg.mpr h2.2.2),
      mul_nonneg (sub_nonneg.mpr h1.2.2) (sub_nonneg.mpr h2.2.1)]
  by_contra! hlt
  have hh' : 0 < a*c+b*d-m*n-z := by linarith
  nlinarith [mul_pos (sub_pos.mpr hlt) hh']

def Atom (A : Op ι) : Prop := ∀ M : Op ι, A*M*A = (A*M).trace • A

omit [DecidableEq ι] in
theorem Atom.smul (ha : Atom A) (r : ℂ) : Atom (r • A) := by
  intro M
  rw [smul_mul_assoc,smul_mul_assoc,mul_smul_comm,ha,trace_smul,smul_eq_mul,smul_smul,
    smul_smul,smul_smul]
  congr 1
  ring

theorem Atom.sandwich (ha : Atom A) (G : Op ι) : Atom (G*A*Gᴴ) := by
  intro M
  calc
    _ = G*(A*(Gᴴ*M*G)*A)*Gᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [ha,mul_smul_comm,smul_mul_assoc]
      congr 1
      rw [show G*A*Gᴴ*M = G*(A*Gᴴ*M) by simp [Matrix.mul_assoc],trace_mul_comm G]
      simp only [Matrix.mul_assoc]

theorem Atom.normalize_pos (ha : Atom A) (h : A.PosSemidef) (hp : 0 < A.trace.re) :
    ∃ P : Op ι, State P ∧ Atom P ∧ P*P=P ∧ (A.trace.re : ℂ) • P = A := by
  have hn : (A.trace.re : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hh : (0 : ℂ) ≤ A.trace.re := by exact_mod_cast hp.le
  let P := (A.trace.re : ℂ)⁻¹ • A
  have ht : P.trace = 1 := by
    unfold P
    rw [trace_smul,smul_eq_mul,← trace_ofReal h,Complex.ofReal_re,inv_mul_cancel₀ hn]
  refine ⟨P,⟨h.smul (inv_nonneg.mpr hh),ht⟩,ha.smul _,?_,smul_inv_smul₀ hn _⟩
  simpa [ht] using (show Atom P from ha.smul _) 1

theorem Error.atom_rays (e : Error A B m) (ha : Atom A) (hb : Atom B) (hm : 0 < m) :
    ∃ (X : Experiment ι) (h a b : ℝ), Rays X h ∧ 0 < a ∧ 0 < b ∧
      A = (a : ℂ) • X.r ∧ B = (b : ℂ) • X.s := by
  have ha' := hm.trans_le e.bounds.2.1
  have hb' := hm.trans_le e.bounds.2.2
  obtain ⟨P,hp,hp',hpp,hap⟩ := ha.normalize_pos e.left ha'
  obtain ⟨Q,hq,hq',hqq,hbq⟩ := hb.normalize_pos e.right hb'
  have htr : ((P*Q).trace.re : ℂ) = (P*Q).trace := by
    have h := trace_ofReal (hq.1.mul_mul_conjTranspose_same P)
    rwa [show Pᴴ=P from hp.1.isHermitian,trace_mul_cycle,hpp] at h
  exact ⟨⟨P,Q⟩,_,_,_,⟨⟨hp,hq⟩,hpp,hqq,htr.symm,by rw [htr];exact hp' Q,
    by rw [htr,trace_mul_comm];exact hq' P⟩,ha',hb',hap.symm,hbq.symm⟩

theorem atom_product (e : Error A B m) (f : Error C D n)
    (hA : Atom A) (hB : Atom B) (hC : Atom C) (hD : Atom D)
    {T : Op (ι × κ)} (ht : Effect T) :
    m*n ≤ Cost (A ⊗ₖ C) (B ⊗ₖ D) T := by
  have hn := cost_nonneg (e.left.kronecker f.left) (e.right.kronecker f.right) ht
  rcases e.bounds.1.eq_or_lt with hm|hm
  · simpa [← hm]
  rcases f.bounds.1.eq_or_lt with hy|hy
  · simpa [← hy]
  obtain ⟨X,h,a,b,r,ha,hb,rfl,rfl⟩ := e.atom_rays hA hB hm
  obtain ⟨Y,t,c,d,s,hc,hd,rfl,rfl⟩ := f.atom_rays hC hD hy
  exact pure_product r s ha hb hc hd e f ht
end Helstrom

open Lean in
run_cmd do
  for n in #[``Helstrom.atom_product] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end

/-! Aligned decompositions, spectral atoms, and passage to tensor-product tests. -/
noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker

namespace Helstrom
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {A B P G : Op ι} {C D : Op κ} {m n : ℝ}

inductive Decomposed : Op ι → Op ι → ℝ → Prop
  | atom : ∀ {A B : Op ι} {m}, Atom A → Atom B → Error A B m → Decomposed A B m
  | zero : ∀ {A B : Op ι}, A.PosSemidef → B.PosSemidef → Decomposed A B 0
  | add : ∀ {A B C D : Op ι} {m n}, Decomposed A B m → Decomposed C D n →
      Decomposed (A+C) (B+D) (m+n)

theorem Decomposed.positive (h : Decomposed A B m) : A.PosSemidef ∧ B.PosSemidef := by
  induction h with
  | atom _ _ e => exact ⟨e.left,e.right⟩
  | zero a b => exact ⟨a,b⟩
  | add _ _ i j => exact ⟨i.1.add j.1,i.2.add j.2⟩

theorem Decomposed.product (h : Decomposed A B m) (j : Decomposed C D n)
    {T : Op (ι × κ)} (ht : Effect T) :
    m*n ≤ Cost (A ⊗ₖ C) (B ⊗ₖ D) T := by
  induction h with
  | atom a b e =>
    induction j with
    | atom c d f => exact atom_product e f a b c d ht
    | zero c d =>
      rw [mul_zero]
      exact cost_nonneg (e.left.kronecker c) (e.right.kronecker d) ht
    | add _ _ i j =>
      rw [mul_add,kronecker_add,kronecker_add,cost_add]
      exact add_le_add i j
  | zero a b =>
    rw [zero_mul]
    exact cost_nonneg (a.kronecker j.positive.1) (b.kronecker j.positive.2) ht
  | add _ _ i j =>
    rw [add_mul,add_kronecker,add_kronecker,cost_add]
    exact add_le_add i j

theorem decomposed_sum {α : Type} (t : Finset α) (A B : α → Op ι) (P : Op ι)
    (h : ∀ i ∈ t, Decomposed (A i) (B i) (Cost (A i) (B i) P)) :
    Decomposed (∑ i ∈ t, A i) (∑ i ∈ t, B i) (Cost (∑ i ∈ t, A i) (∑ i ∈ t, B i) P) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp [Cost]
    exact .zero .zero .zero
  | @insert a s ha ih =>
    rw [sum_insert ha,sum_insert ha,cost_add]
    exact .add (h a (mem_insert_self _ _)) (ih fun i hi => h i (mem_insert_of_mem hi))

structure Aligned (P A B : Op ι) : Prop where
  left : A.PosSemidef
  right : B.PosSemidef
  pos : (P*(A-B)).PosSemidef
  neg : ((1-P)*(B-A)).PosSemidef

theorem Aligned.error (h : Aligned P A B) (hp : Effect P) (hi : P*P=P) :
    Error A B (Cost A B P) := by
  refine ⟨h.left,h.right,?_⟩
  rw [Cost,sub_sub_cancel]
  apply jordan_optimum _ h.pos h.neg hp
  · rw [← Matrix.mul_assoc,hi]
  · rw [← Matrix.mul_assoc,mul_sub P 1 P,mul_one,hi,sub_self,Matrix.zero_mul]
  · rw [sub_mul,one_mul,mul_sub,mul_sub]
    abel

theorem Aligned.sandwich (h : Aligned P A B) (G : Op ι) (hg : P*G=G*P) :
    Aligned P (G*A*Gᴴ) (G*B*Gᴴ) := by
  refine ⟨h.left.mul_mul_conjTranspose_same _,h.right.mul_mul_conjTranspose_same _,?_,?_⟩
  · rw [← sub_mul,← mul_sub,← Matrix.mul_assoc,← Matrix.mul_assoc,hg,Matrix.mul_assoc G P]
    exact h.pos.mul_mul_conjTranspose_same _
  · have he : (1-P)*G=G*(1-P) := by rw [sub_mul,mul_sub,one_mul,mul_one,hg]
    rw [← sub_mul,← mul_sub,← Matrix.mul_assoc,← Matrix.mul_assoc,he,Matrix.mul_assoc G (1-P)]
    exact h.neg.mul_mul_conjTranspose_same _

theorem Aligned.decompose (h : Aligned P A B) (hp : Effect P) (hi : P*P=P)
    (ha : Atom A) (hb : Atom B) (hg : P*G=G*P) :
    Decomposed (G*A*Gᴴ) (G*B*Gᴴ) (Cost (G*A*Gᴴ) (G*B*Gᴴ) P) :=
  .atom (ha.sandwich G) (hb.sandwich G) ((h.sandwich G hg).error hp hi)

theorem Aligned.residue (h : Aligned P A B) (hp : Effect P) (hi : P*P=P)
    (ha : A=0) : Decomposed A B (Cost A B P) := by
  have he := (h.error hp hi).bounds
  have hh : Cost A B P = 0 := le_antisymm (he.2.1.trans (by simp [ha])) he.1
  rw [hh]
  exact .zero h.left h.right

theorem atom_unit (i : ι) : Atom (Matrix.single i i (1 : ℂ)) := by
  intro M
  rw [single_mul_mul_single,trace_single_mul,smul_single,smul_eq_mul,smul_eq_mul,mul_one]

structure Spectral (K : Op ι) (E : ι → Op ι) (r : ι → ℝ) : Prop where
  positive : ∀ i, (E i).PosSemidef
  atom : ∀ i, Atom (E i)
  idem : ∀ i, E i*E i=E i
  nonzero : ∀ i, E i ≠ 0
  eig : ∀ i, K*E i=(r i : ℂ) • E i
  mass : ∑ i, E i=1
  nn : ∀ i, 0 ≤ r i

theorem spectral (h : A.PosSemidef) : ∃ E r, Spectral A E r := by
  let V := h.isHermitian.eigenvectorUnitary
  let U := Unitary.conjStarAlgAut ℂ (Op ι) V
  let s := fun i : ι => Matrix.single i i (1 : ℂ)
  let r := h.isHermitian.eigenvalues
  have ha : A = U (diagonal (fun i => (r i : ℂ))) := h.isHermitian.spectral_theorem
  refine ⟨fun i => U (s i),r,?_,?_,?_,?_,?_,?_,h.eigenvalues_nonneg⟩
  · intro i
    have h' : (s i).PosSemidef := by
      simpa [s,conjTranspose_single,single_mul_single_same] using
        posSemidef_conjTranspose_mul_self (s i)
    exact h'.mul_mul_conjTranspose_same (V : Op ι)
  · exact fun i => (atom_unit i).sandwich (V : Op ι)
  · intro i
    rw [← map_mul]
    simp [s,single_mul_single_same]
  · intro i hi
    have hh := U.injective (hi.trans (map_zero U).symm)
    simpa [s] using congrArg Matrix.trace hh
  · intro i
    rw [ha,← map_mul,← map_smul]
    apply congrArg U
    ext j k
    rw [diagonal_mul]
    by_cases he : j=i
    · simp [he]
    simp [s,single,Ne.symm he]
  · rw [← map_sum]
    simp [s,sum_single_one]

variable {E : ι → Op ι} {r : ι → ℝ}

theorem Spectral.expand (h : Spectral A E r) :
    ∑ i, (r i : ℂ) • E i = A := by
  simp_rw [← h.eig]
  rw [← Matrix.mul_sum,h.mass,mul_one]

theorem decomposed_shared (P : Op ι) (ha : A.PosSemidef) :
    Decomposed A A (Cost A A P) := by
  obtain ⟨E,r,h⟩ := spectral ha
  rw [← h.expand]
  apply decomposed_sum
  intro i _
  have hi := (h.positive i).smul (show (0 : ℂ) ≤ (r i : ℂ) by exact_mod_cast h.nn i)
  refine .atom ((h.atom i).smul _) ((h.atom i).smul _) ⟨hi,hi,?_⟩
  rw [Cost,sub_self,Matrix.mul_zero,trace_zero,Complex.zero_re,sub_zero,sub_self]
  simpa using psd_optimum (show (0 : Op ι).PosSemidef from PosSemidef.zero)

end Helstrom

open Lean in
run_cmd do
  for n in #[``Helstrom.Decomposed.product, ``Helstrom.Aligned.decompose, ``Helstrom.decomposed_shared] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end

/-! Matched rank-one atoms for an indefinite congruence of a complementary pair. -/
noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker

namespace Helstrom
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K L J P E B G : Op ι} {r : ℝ}

structure Signed (K L J P : Op ι) : Prop where
  hk : K.PosSemidef
  hl : L.PosSemidef
  hp : Effect P
  hi : P*P=P
  diff : K-L=J
  sign : J=P+P-1
  eq : K*J*K=K

structure Eigen (K E : Op ι) (r : ℝ) : Prop where
  pos : E.PosSemidef
  proj : E*E=E
  atom : Atom E
  nz : E ≠ 0
  eig : K*E=(r : ℂ) • E
  nn : 0 ≤ r

theorem Signed.jj (h : Signed K L J P) : J*J=1 := by
  simp only [h.sign,sub_mul,mul_sub,add_mul,mul_add,h.hi,one_mul,mul_one]
  abel

theorem Signed.ljk (h : Signed K L J P) : L*J*K=0 := by
  have hl : L=K-J := by rw [← h.diff];abel
  rw [hl,sub_mul,sub_mul,h.eq,h.jj,one_mul,sub_self]

theorem Signed.left (h : Signed K L J P) (e : Eigen K E r) : E*K=(r : ℂ) • E := by
  simpa [conjTranspose_mul,show Eᴴ=E from e.pos.isHermitian,
    show Kᴴ=K from h.hk.isHermitian] using congrArg conjTranspose e.eig

theorem Signed.ejk (h : Signed K L J P) (e : Eigen K E r) (hr : 0 < r) : E*J*K=E := by
  have h0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hi : E*(K*J*K)=E*K := by rw [h.eq]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,h.left e,smul_mul_assoc,smul_mul_assoc] at hi
  exact (smul_right_injective _ h0) hi

theorem Signed.square (h : Signed K L J P) (e : Eigen K E r) (hr : 0 < r) :
    (L*E)ᴴ*(L*E) = (((r : ℂ)^2-1)) • E := by
  have hl : L=K-J := by rw [← h.diff];abel
  have he : (r : ℂ) • (E*J*E)=E := by
    rw [← mul_smul_comm,← e.eig,← Matrix.mul_assoc,h.ejk e hr,e.proj]
  rw [conjTranspose_mul,show Eᴴ=E from e.pos.isHermitian,show Lᴴ=L from h.hl.isHermitian,
    hl,← Matrix.mul_assoc _ (K-J) E,Matrix.mul_assoc E (K-J) (K-J),sub_mul,mul_sub K K J,mul_sub J K J,h.jj]
  simp only [mul_sub,sub_mul,mul_one,← Matrix.mul_assoc,h.left e,
    smul_mul_assoc,e.proj,h.ejk e hr,he]
  module

theorem Signed.one_le (h : Signed K L J P) (e : Eigen K E r) (hr : 0 < r) :
    1 ≤ r ∧ (r=1 → L*E=0) := by
  have he := h.square e hr
  have hv := psd_trace (posSemidef_conjTranspose_mul_self (L*E))
  rw [he,trace_smul,smul_eq_mul,Complex.mul_re] at hv
  have ht : 0 < E.trace.re := lt_of_le_of_ne (psd_trace e.pos)
    (fun ht => e.nz (tr_zero e.pos ht.symm))
  rw [← Complex.ofReal_pow,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hv
  refine ⟨by nlinarith [(nonneg_of_mul_nonneg_left hv ht)],?_⟩
  intro hr'
  exact Matrix.conjTranspose_mul_self_eq_zero.mp (by simpa [hr'] using he)

structure Partner (K L J P A B : Op ι) : Prop where
  align : Aligned P A B
  atom : Atom B
  matchK : B*K=L*A
  matchJ : B*J*K=0
  annihilate : ∀ U : Op ι, U*K=0 → U*J*K=0 → U*B=0

theorem Signed.boundary (h : Signed K L J P) (e : Eigen K E r)
    (he : L*((r : ℂ) • E)=0) : Partner K L J P ((r : ℂ) • E) 0 := by
  have hA := e.pos.smul (show (0 : ℂ) ≤ r by exact_mod_cast e.nn)
  have hp : P*((r : ℂ) • E)=(r : ℂ) • E := by
    rcases e.nn.eq_or_lt with hr|hr
    · simp [← hr]
    have h1 := h.one_le e hr
    have h2 : L*E=0 := by
      rw [mul_smul_comm] at he
      exact (smul_eq_zero.mp he).resolve_left (by exact_mod_cast hr.ne')
    have ht : r=1 := by
      have hx := h.square e hr
      rw [h2,Matrix.mul_zero] at hx
      have hy := (smul_eq_zero.mp hx.symm).resolve_right e.nz
      have hz : r^2-1=0 := by exact_mod_cast hy
      nlinarith
    have hh : J*E=E := by rw [← h.diff,sub_mul,e.eig,ht,h2];simp
    rw [h.sign,sub_mul,add_mul,one_mul] at hh
    rw [mul_smul_comm,show P*E=E by
      apply smul_right_injective _ (show (2 : ℂ) ≠ 0 by norm_num)
      change (2 : ℂ) • (P*E)=(2 : ℂ) • E
      rw [two_smul,two_smul]
      exact sub_eq_iff_eq_add.mp hh]
  refine ⟨⟨hA,.zero,?_,?_⟩,?_,?_,?_,?_⟩
  · rw [sub_zero,hp];exact hA
  · rw [zero_sub,mul_neg,sub_mul,one_mul,hp,sub_self,neg_zero];exact .zero
  · intro M;simp
  · rw [Matrix.zero_mul,he]
  · simp
  · intros;simp

def mate (L E : Op ι) (r : ℝ) := ((r : ℂ)/((r : ℂ)^2-1)) • (L*E*L)

theorem Signed.aligned (h : Signed K L J P) (e : Eigen K E r) (hr : 1 < r) :
    Aligned P ((r : ℂ) • E) (mate L E r) := by
  have h0 : 0 < r := by linarith
  have h1 : 0 < r+1 := by linarith
  have h2 : 0 < r-1 := by linarith
  have h3 : 0 < r^2-1 := by nlinarith
  have hn : (r : ℂ)^2-1 ≠ 0 := by exact_mod_cast h3.ne'
  have hn1 : (r : ℂ)+1 ≠ 0 := by exact_mod_cast h1.ne'
  have hn2 : (r : ℂ)-1 ≠ 0 := by exact_mod_cast h2.ne'
  have hl : L=K-J := by rw [← h.diff];abel
  have hr' : E*L = ((r : ℂ)+1) • E - (2 : ℂ) • (E*P) := by
    rw [hl,mul_sub,h.left e,h.sign,mul_sub,mul_add,mul_one]
    module
  have hp : P*L*E = ((r : ℂ)-1) • (P*E) := by
    rw [hl,mul_sub,sub_mul,Matrix.mul_assoc P K,e.eig,mul_smul_comm,h.sign,mul_sub,
      mul_add,h.hi,mul_one,sub_mul,add_mul]
    module
  have hq : (1-P)*L*E = ((r : ℂ)+1) • ((1-P)*E) := by
    rw [sub_mul,sub_mul,one_mul,hp,hl,sub_mul,e.eig,h.sign,sub_mul,add_mul,one_mul,
      sub_mul,one_mul]
    module
  have hP : P*((r : ℂ) • E-mate L E r) =
      (2*(r : ℂ)/((r : ℂ)+1)) • (P*E*P) := by
    rw [mate,mul_sub,mul_smul_comm,mul_smul_comm,← Matrix.mul_assoc,← Matrix.mul_assoc,hp,
      smul_mul_assoc,smul_smul,show (r : ℂ)/((r : ℂ)^2-1)*(r-1)=r/((r : ℂ)+1) by
        field_simp;ring,Matrix.mul_assoc,hr',mul_sub,mul_smul_comm,mul_smul_comm,smul_sub,
      smul_smul,div_mul_cancel₀ _ hn1]
    rw [← Matrix.mul_assoc]
    module
  have hQ : (1-P)*(mate L E r-(r : ℂ) • E) =
      (2*(r : ℂ)/((r : ℂ)-1)) • ((1-P)*E*(1-P)) := by
    rw [mate,mul_sub,mul_smul_comm,mul_smul_comm,← Matrix.mul_assoc,← Matrix.mul_assoc,hq,
      smul_mul_assoc,smul_smul,show (r : ℂ)/((r : ℂ)^2-1)*(r+1)=r/((r : ℂ)-1) by
        field_simp;ring,Matrix.mul_assoc,hr',mul_sub,mul_smul_comm,mul_smul_comm,
      show (r : ℂ)+1=((r : ℂ)-1)+2 by ring,add_smul,smul_sub,smul_add,smul_smul,
      div_mul_cancel₀ _ hn2,← Matrix.mul_assoc (1-P) E P,mul_sub,mul_one]
    module
  have pos {M : Op ι} (hm : M.PosSemidef) : (M*E*M).PosSemidef := by
    simpa only [show Mᴴ=M from hm.isHermitian] using e.pos.mul_mul_conjTranspose_same M
  refine ⟨e.pos.smul (by exact_mod_cast h0.le),(pos h.hl).smul ?_,?_,?_⟩
  · exact_mod_cast (div_pos h0 h3).le
  · rw [hP]
    exact (pos h.hp.1).smul (by exact_mod_cast (div_pos (mul_pos zero_lt_two h0) h1).le)
  · rw [hQ]
    exact (pos h.hp.2).smul (by exact_mod_cast (div_pos (mul_pos zero_lt_two h0) h2).le)

theorem Signed.partner (h : Signed K L J P) (e : Eigen K E r) :
    ∃ B, Partner K L J P ((r : ℂ) • E) B := by
  by_cases hz : r=0
  · exact ⟨0,h.boundary e (by simp [hz])⟩
  have hr := lt_of_le_of_ne e.nn (Ne.symm hz)
  obtain ⟨h1,h2⟩ := h.one_le e hr
  rcases h1.eq_or_lt with he|he
  · exact ⟨0,h.boundary e (by rw [mul_smul_comm,h2 he.symm,smul_zero])⟩
  have hl : L=K-J := by rw [← h.diff];abel
  have h3 : (r : ℂ)^2-1 ≠ 0 := by exact_mod_cast (show r^2-1 ≠ 0 by nlinarith)
  refine ⟨mate L E r,h.aligned e he,?_,?_,?_,?_⟩
  · have ha := (e.atom.sandwich L).smul ((r : ℂ)/((r : ℂ)^2-1))
    rwa [show Lᴴ=L from h.hl.isHermitian] at ha
  · have h4 : E*L*K=((r : ℂ)^2-1) • E := by
      rw [hl,mul_sub,sub_mul,h.ejk e hr,h.left e,smul_mul_assoc,h.left e]
      module
    rw [mate,smul_mul_assoc,Matrix.mul_assoc L E L,Matrix.mul_assoc L,h4,mul_smul_comm,
      smul_smul,div_mul_cancel₀ _ h3,mul_smul_comm]
  · rw [mate,smul_mul_assoc,smul_mul_assoc,Matrix.mul_assoc (L*E) L J,Matrix.mul_assoc (L*E) (L*J) K,h.ljk,
      Matrix.mul_zero,smul_zero]
  · intro U hu hj
    have hn : (r : ℂ) ≠ 0 := by exact_mod_cast hz
    have heq : U*J*E=0 := by
      have h4 := congrArg (fun M : Op ι => M*E) hj
      rw [Matrix.mul_assoc,e.eig,mul_smul_comm,Matrix.zero_mul] at h4
      exact (smul_eq_zero.mp h4).resolve_left hn
    rw [mate,mul_smul_comm,← Matrix.mul_assoc,← Matrix.mul_assoc,
      show U*L= -(U*J) by rw [hl,mul_sub,hu,zero_sub],neg_mul,heq,neg_zero,Matrix.zero_mul,
      smul_zero]

omit [DecidableEq ι] in
theorem adj_eq_zero {X Y : Op ι} (hX : X.PosSemidef) (hY : Y.PosSemidef)
    (he : X*Y=0) : Y*X=0 := by
  simpa [conjTranspose_mul,show Xᴴ=X from hX.isHermitian,show Yᴴ=Y from hY.isHermitian] using
    congrArg conjTranspose he

theorem Signed.residue (h : Signed K L J P) {R : Op ι} (hs : R.IsHermitian)
    (hk : R*K=0) (hR : R*R=R*L) : Aligned P 0 R := by
  have hr : R*R= -(R*J) := by rw [hR,← h.diff,mul_sub,hk,zero_sub,neg_neg]
  have hr3 : R*R*R=R := by
    rw [Matrix.mul_assoc,hr,mul_neg,← Matrix.mul_assoc,hr,neg_mul,neg_neg,Matrix.mul_assoc,
      h.jj,mul_one]
  have hp := h.hl.mul_mul_conjTranspose_same R
  rw [show Rᴴ=R from hs,← hR,hr3] at hp
  have hj : J*P=P := by rw [h.sign,sub_mul,add_mul,h.hi,one_mul];abel
  have hq : R*P=0 := by
    have h1 := posSemidef_conjTranspose_mul_self (R*P)
    rw [conjTranspose_mul,show Rᴴ=R from hs,show Pᴴ=P from h.hp.1.isHermitian,
      Matrix.mul_assoc P,← Matrix.mul_assoc R,hr,neg_mul,Matrix.mul_assoc R,hj,mul_neg,
      ← Matrix.mul_assoc] at h1
    have h2 := hp.mul_mul_conjTranspose_same P
    rw [show Pᴴ=P from h.hp.1.isHermitian] at h2
    have h3 : P*R*P=0 := le_antisymm (neg_nonneg.mp h1.nonneg) h2.nonneg
    apply Matrix.conjTranspose_mul_self_eq_zero.mp
    rw [conjTranspose_mul,show Rᴴ=R from hs,show Pᴴ=P from h.hp.1.isHermitian,
      Matrix.mul_assoc P,← Matrix.mul_assoc R,hr,neg_mul,Matrix.mul_assoc R,hj,mul_neg,
      ← Matrix.mul_assoc,h3,neg_zero]
  have h4 := adj_eq_zero hp h.hp.1 hq
  refine ⟨.zero,hp,?_,?_⟩
  · rw [zero_sub,mul_neg,h4,neg_zero];exact .zero
  · rw [sub_zero,sub_mul,one_mul,h4,sub_zero];exact hp

theorem Signed.split (h : Signed K L J P) (hg : P*G=G*P) :
    Decomposed (G*K*Gᴴ) (G*L*Gᴴ) (Cost (G*K*Gᴴ) (G*L*Gᴴ) P) := by
  obtain ⟨F,r,hs⟩ := spectral h.hk
  let A (i : ι) := (r i : ℂ) • F i
  have ha : ∑ i, A i=K := hs.expand
  have hek (i : ι) : Eigen K (F i) (r i) :=
    ⟨hs.positive i,hs.idem i,hs.atom i,hs.nonzero i,hs.eig i,hs.nn i⟩
  choose B hb using fun i => h.partner (hek i)
  let R := L-∑ i, B i
  have hR : R.IsHermitian := by
    rw [Matrix.IsHermitian,show R=L-∑ i, B i from rfl,conjTranspose_sub,conjTranspose_sum,
      show Lᴴ=L from h.hl.isHermitian]
    simp_rw [show ∀ i, (B i)ᴴ=B i from fun i => (hb i).align.right.isHermitian]
  have hk : R*K=0 := by
    unfold R
    rw [sub_mul,Matrix.sum_mul]
    simp_rw [fun i => (hb i).matchK]
    rw [← Matrix.mul_sum,hs.expand,sub_self]
  have hj : R*J*K=0 := by
    unfold R
    rw [sub_mul,sub_mul,h.ljk,Matrix.sum_mul,Matrix.sum_mul]
    simp_rw [fun i => (hb i).matchJ]
    simp
  have hr : R*R=R*L := by
    conv_lhs => rhs;unfold R
    rw [mul_sub,Matrix.mul_sum]
    simp_rw [fun i => (hb i).annihilate R hk hj]
    simp
  have h₀ := ((h.residue hR hk hr).sandwich G hg).residue h.hp h.hi (by simp)
  have h₁ := decomposed_sum univ (fun i => G*A i*Gᴴ) (fun i => G*B i*Gᴴ) P
    (fun i _ => (hb i).align.decompose h.hp h.hi ((hs.atom i).smul _) (hb i).atom hg)
  have h₂ := h₁.add h₀
  rw [← cost_add,← Matrix.sum_mul,← Matrix.sum_mul,← Matrix.mul_sum,← Matrix.mul_sum,ha,
    Matrix.mul_zero,Matrix.zero_mul,add_zero,← add_mul,← mul_add,
    show (∑ i, B i)+R=L by unfold R;abel] at h₂
  exact h₂
end Helstrom

open Lean in
run_cmd do
  for n in #[``Helstrom.Signed.partner, ``Helstrom.Signed.residue, ``Helstrom.Signed.split] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end
