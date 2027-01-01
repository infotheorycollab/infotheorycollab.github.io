import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.Transfer
import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.Hinge

/-! Relative entropy on commuting matrices without a known eigenbasis.
All operators are stated in the input coordinates. -/
noncomputable section
open Matrix Finset Real InfoTheory InfoTheory.PaperProofs.QuantumChannelDiscriminationChernoff
open scoped Matrix MatrixOrder ComplexOrder
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Spectral
open Recovery (Op)
open Hinge Lobatto
variable {d : ℕ}
local notation "M" => Op (Fin d)

lemma rotated_log (A : DensityMatrix d) (U : M) (hu : Uᴴ*U=1)
    (x : Fin d → ℝ) (hx : A.mat=U*diagR x*Uᴴ) :
    stateLog A = U*diagR (fun i => log (x i))*Uᴴ := by
  have hu' := mul_eq_one_comm.mp hu
  let V := basis A
  have hv : Vᴴ*V=1 := basis_left A
  have hv' : V*Vᴴ=1 := basis_right A
  have h : V*diagR (eig A)*Vᴴ=U*diagR x*Uᴴ := (basis_diag A).symm.trans hx
  have ht : diagR (eig A)*(Vᴴ*U)=(Vᴴ*U)*diagR x := by
    have hh := congrArg (fun W => Vᴴ*W*U) h
    simp only [← Matrix.mul_assoc,hv,Matrix.one_mul] at hh
    rw [Matrix.mul_assoc _ Uᴴ,hu,Matrix.mul_one] at hh
    simpa only [← Matrix.mul_assoc] using hh
  have he := congrArg (fun W => V*W*Uᴴ) (Transfer.log_diag _ _ _ ht)
  simp only [Matrix.mul_assoc,hu',Matrix.mul_one] at he
  rw [← Matrix.mul_assoc V Vᴴ,hv',Matrix.one_mul] at he
  simpa only [stateLog,V,Matrix.mul_assoc] using he

lemma rotated_pos {x : Fin d → ℝ} (hx : ∀ i, 0 ≤ x i) (U : M) :
    (U*diagR x*Uᴴ).PosSemidef := by
  exact (posSemidef_diagonal_iff.mpr
    (show ∀ i, 0 ≤ (x i:ℂ) from fun i => Complex.zero_le_real.mpr (hx i))).mul_mul_conjTranspose_same U

lemma rotated_pair (U : M) (hu : Uᴴ*U=1) (x y : Fin d → ℝ)
    (hx : ∑ i, x i=1) (hy : ∑ i, y i=1) {κ : ℝ} (hk : 0 < κ)
    (h : ∀ i, 0 < x i ∧ x i ≤ κ*y i) :
    ∃ A B : DensityMatrix d, A.mat=U*diagR x*Uᴴ ∧ B.mat=U*diagR y*Uᴴ ∧
      A.mat ≤ (κ:ℂ) • B.mat ∧ entropyD A B=∑ i, x i*log (x i/y i) := by
  have hh (i) : 0 < y i := pos_of_mul_pos_right (lt_of_lt_of_le (h i).1 (h i).2) hk.le
  let A : DensityMatrix d := ⟨_,rotated_pos (fun i => (h i).1.le) U,by
    rw [unitary_conj_trace hu,diagR,trace_diagonal,← Complex.ofReal_sum,hx,Complex.ofReal_one]⟩
  let B : DensityMatrix d := ⟨_,rotated_pos (fun i => (hh i).le) U,by
    rw [unitary_conj_trace hu,diagR,trace_diagonal,← Complex.ofReal_sum,hy,Complex.ofReal_one]⟩
  refine ⟨A,B,rfl,rfl,?_,?_⟩
  · rw [Matrix.le_iff]
    have ht := rotated_pos (x:=fun i => κ*y i-x i) (fun i => sub_nonneg.mpr (h i).2) U
    have he : diagR (fun i => κ*y i-x i) = (κ:ℂ) • diagR y-diagR x := by
      ext i j
      by_cases he : i=j <;> simp [diagR,diagonal_apply,he]
    rw [he,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul] at ht
    exact ht
  rw [entropyD,rotated_log A U hu x rfl,rotated_log B U hu y rfl,
    show A.mat=U*diagR x*Uᴴ by rfl,← Matrix.sub_mul,← Matrix.mul_sub,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ Uᴴ U,hu,Matrix.mul_one,
    Matrix.mul_assoc U,unitary_conj_trace hu,Matrix.mul_sub,diagR,diagR,diagR,
    diagonal_mul_diagonal,diagonal_mul_diagonal,trace_sub,trace_diagonal,trace_diagonal,
    ← sum_sub_distrib,Complex.re_sum]
  exact sum_congr rfl fun i _ => by
    rw [log_div (h i).1.ne' (hh i).ne']
    simp [mul_sub]

def affix (x : ℂ) (W : M) : Op (Fin (d+1)) :=
  Matrix.of fun i j => Fin.cases (Fin.cases x (fun _ => 0) j)
    (fun a => Fin.cases 0 (fun b => W a b) j) i

lemma affix_mul (x y : ℂ) (U V : M) :
    affix x U * affix y V = affix (x*y) (U*V) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Matrix.mul_apply,Fin.sum_univ_succ,affix]

lemma affix_star (x : ℂ) (U : M) : (affix x U)ᴴ=affix (star x) Uᴴ := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [affix]

lemma affix_one : affix 1 (1:M)=1 := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [eq_comm (a:=(0:Fin (d+1))),affix,Matrix.one_apply]

lemma affix_diag (f : Option (Fin d) → ℝ) :
    diagR (f ∘ finSuccEquiv d)=affix (f none) (diagR (fun i => f (some i))) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [eq_comm (a:=(0:Fin (d+1))),affix,diagR,diagonal_apply]

def scaled (ω : DensityMatrix d) (i : Fin d) := d*eig ω i
def fixed (d : ℕ) (p : ℝ) :=
  affix ((1-p:ℝ):ℂ) (((p/d:ℝ):ℂ) • (1:Op (Fin d)))
def mixed (ω : DensityMatrix d) (q : ℝ) (u : Param) :=
  affix ((1-q:ℝ):ℂ) (((q*(1-u.val)/d:ℝ):ℂ) • (1:M) + ((q*u.val:ℝ):ℂ) • ω.mat)

lemma fixed_eq (ω : DensityMatrix d) (p : ℝ) :
    let V := affix 1 (basis ω)
    V*diagR (a d p ∘ finSuccEquiv d)*Vᴴ=fixed d p := by
  intro V
  have hd : diagR (fun _ : Fin d => p/d)=((p/d:ℝ):ℂ) • (1:M) := by
    ext i j
    by_cases h : i=j <;> simp [diagR,Matrix.one_apply,diagonal_apply,h]
  unfold V
  rw [affix_diag,affix_star,affix_mul,affix_mul]
  simp [a,hd,Matrix.mul_smul,Matrix.smul_mul,basis_right,fixed]

lemma mixed_eq (hd : 0 < d) (ω : DensityMatrix d) (q : ℝ) (u : Param) :
    let V := affix 1 (basis ω)
    V*diagR (b (scaled ω) q u ∘ finSuccEquiv d)*Vᴴ=mixed ω q u := by
  intro V
  have hd' : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have he : diagR (fun i => b (scaled ω) q u (some i)) =
      ((q*(1-u.val)/d:ℝ):ℂ) • (1:M) + ((q*u.val:ℝ):ℂ) • diagR (eig ω) := by
    ext i j
    by_cases h : i=j
    · subst j
      simp [diagR,b,scaled]
      field_simp
      ring
    simp [diagR,diagonal_apply,Matrix.one_apply,h]
  unfold V
  rw [affix_diag,affix_star,affix_mul,affix_mul,he,Matrix.mul_add,Matrix.add_mul,
    Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,Matrix.smul_mul,
    basis_right,← basis_diag]
  simp [mixed,b]

def distance (ω : DensityMatrix d) := average (scaled ω) (fun t => max 0 (1-t))

theorem reduction {η : ℝ} (hη : 0 < η) :
    ∃ (plan : Plan) (e : ℝ), 0 < e ∧ ∀ {d : ℕ}, 0 < d → ∀ (ω : DensityMatrix d),
      ∀ κ ε : ℝ, 2 ≤ κ → 0 < ε → ε ≤ e/2 →
      let p := ε/e
      let q := 2*p/κ
      ∃ (A : DensityMatrix (d+1)) (B : Param → DensityMatrix (d+1)),
        A.mat=fixed d p ∧ (∀ u, (B u).mat=mixed ω q u ∧ A.mat ≤ (κ:ℂ) • (B u).mat) ∧
        ∀ g : Param → ℝ, (∀ u ∈ plan.calls, |g u - entropyD A (B u)| ≤ ε) →
          |plan.run (fun u => (g u - binary p q)/p) - distance ω| ≤ η := by
  obtain ⟨plan,e,he,h⟩ := rare_block hη
  refine ⟨plan,e,he,?_⟩
  intro d hd ω κ ε hk hε hε' p q
  have hx : ∀ i, 0 ≤ scaled ω i := fun i =>
    mul_nonneg (Nat.cast_nonneg _) (ω.posSemidef.eigenvalues_nonneg i)
  have hs : ∑ i, scaled ω i=d := by simp [scaled,← mul_sum,eig_sum]
  obtain ⟨hv,hr⟩ := h hd (scaled ω) hx hs κ ε hk hε hε'
  let V := affix 1 (basis ω)
  have hu : Vᴴ*V=1 := by simp [V,affix_star,affix_mul,basis_left,affix_one]
  have pair (u : Param) :
      ∃ A B : DensityMatrix (d+1), A.mat=fixed d p ∧ B.mat=mixed ω q u ∧
        A.mat ≤ (κ:ℂ) • B.mat ∧ entropyD A B=kl (scaled ω) p q u := by
    obtain ⟨ha,hb,hp⟩ := hv u
    have t := rotated_pair V hu (a d p ∘ finSuccEquiv d)
      (b (scaled ω) q u ∘ finSuccEquiv d)
      ((Equiv.sum_comp (finSuccEquiv d) _).trans ha)
      ((Equiv.sum_comp (finSuccEquiv d) _).trans hb)
      (show 0 < κ by linarith) (fun i => hp _)
    obtain ⟨A,B,hA,hB,hab,hdv⟩ := t
    exact ⟨A,B,hA.trans (fixed_eq ω p),hB.trans (mixed_eq hd ω q u),hab,
      hdv.trans (Equiv.sum_comp (finSuccEquiv d) (fun i =>
        a d p i * log (a d p i / b (scaled ω) q u i)))⟩
  choose A B hA hB hab hdv using pair
  let z : Param := ⟨1/4,by norm_num,by norm_num⟩
  have ha (u : Param) : A z=A u := by
    have := (hA z).trans (hA u).symm
    cases h : A z
    cases h' : A u
    rw [h,h'] at this
    congr
  refine ⟨A z,B,hA z,fun u => ⟨hB u,by rw [ha u]; exact hab u⟩,?_⟩
  intro g hg
  apply hr g
  intro u hu'
  have := hg u hu'
  rwa [ha u,hdv] at this

def uniformState (d : ℕ) := ((1/d:ℝ):ℂ) • (1:Op (Fin d))

lemma trace_formula (hd : 0 < d) (ω : DensityMatrix d) (X : M) :
    ((uniformState d-ω.mat)*X).trace.re =
      (∑ i, (1-scaled ω i)*(((basis ω)ᴴ*X*basis ω) i i).re) / d := by
  let U := basis ω
  let v := fun i => (1-scaled ω i)/d
  have ht : uniformState d-ω.mat=U*diagR v*Uᴴ := by
    have he : diagR v=uniformState d-diagR (eig ω) := by
      ext i j
      by_cases h : i=j
      · subst j
        simp [v,scaled,uniformState,diagR]
        have : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
        field_simp
      simp [uniformState,diagR,diagonal_apply,Matrix.one_apply,h]
    rw [he,Matrix.mul_sub,Matrix.sub_mul,uniformState,Matrix.mul_smul,Matrix.mul_one,
      Matrix.smul_mul,show U*Uᴴ=1 from basis_right ω,← basis_diag]
  rw [ht,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.trace_mul_comm U,Matrix.mul_assoc,
    Matrix.trace,Complex.re_sum,sum_div]
  refine sum_congr rfl (fun i _ => ?_)
  rw [diag_apply,diagR,diagonal_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  unfold v U
  ring

theorem operational (hd : 0 < d) (ω : DensityMatrix d) :
    IsGreatest {t : ℝ | ∃ X : M, 0 ≤ X ∧ X ≤ 1 ∧ ((uniformState d-ω.mat)*X).trace.re=t}
      (distance ω) := by
  let U := basis ω
  have hu : Uᴴ*U=1 := basis_left ω
  have hv : U*Uᴴ=1 := basis_right ω
  constructor
  · let f (i) : ℝ := if 0 < 1-scaled ω i then 1 else 0
    have h (i) : 0 ≤ f i ∧ f i ≤ 1 := by unfold f; split <;> simp
    refine ⟨U*diagR f*Uᴴ,(rotated_pos (fun i => (h i).1) _).nonneg,?_,?_⟩
    · rw [Matrix.le_iff]
      have ht := rotated_pos (x:=fun i => 1-f i) (fun i => sub_nonneg.mpr (h i).2) U
      have he : diagR (fun i => 1-f i) = (1:M)-diagR f := by
        ext i j
        by_cases hij : i=j <;> simp [diagR,diagonal_apply,Matrix.one_apply,hij]
      rwa [he,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,hv] at ht
    rw [trace_formula hd,distance,average]
    have ht : Uᴴ*(U*diagR f*Uᴴ)*U=diagR f := by
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hu,Matrix.one_mul,Matrix.mul_assoc,hu,
        Matrix.mul_one]
    rw [show basis ω=U from rfl,ht]
    congr 1
    refine sum_congr rfl (fun i _ => ?_)
    simp only [diagR,diagonal_apply_eq,Complex.ofReal_re,f]
    split
    · rename_i h'
      rw [mul_one,max_eq_right h'.le]
    rename_i h'
    rw [mul_zero,max_eq_left (le_of_not_gt h')]
  rintro t ⟨X,h0,h1,rfl⟩
  rw [trace_formula hd,distance,average]
  refine div_le_div_of_nonneg_right (sum_le_sum ?_) (Nat.cast_nonneg _)
  intro i _
  have hp : 0 ≤ (Uᴴ*X*U) i i := (h0.posSemidef.conjTranspose_mul_mul_same U).diag_nonneg
  have ht := (Matrix.le_iff.mp h1).conjTranspose_mul_mul_same U
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,hu] at ht
  have hn : 0 ≤ (1-Uᴴ*X*U) i i := ht.diag_nonneg
  have hw : ((Uᴴ*X*U) i i).re ≤ 1 := by simpa using (Complex.nonneg_iff.mp hn).1
  rcases le_total 0 (1-scaled ω i) with a | a
  · exact (mul_le_of_le_one_right a hw).trans (le_max_right _ _)
  exact (mul_nonpos_of_nonpos_of_nonneg a (Complex.nonneg_iff.mp hp).1).trans (le_max_left _ _)
end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Spectral
