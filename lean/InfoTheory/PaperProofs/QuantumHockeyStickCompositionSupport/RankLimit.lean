module
public import InfoTheory.PaperProofs.QuantumHockeyStickCompositionSupport.RankMoment
public import InfoTheory.PaperProofs.QuantumHockeyStickCompositionSupport.Whitening
public import InfoTheory.PaperProofs.QuantumHockeyStickCompositionSupport.ClassicalLaw

@[expose] public section

/-! Arbitrary-dimensional upper slope for complex flagged rank-one pairs in a spectral basis. -/
noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker

open Filter Topology
namespace Slope
variable {ι : Type} [Fintype ι] [DecidableEq ι] {p z w : ι → ℝ} {ψ : ι → ℂ} {κ e τ c : ℝ}

def padFun {α : Type} [Zero α] (p : ι → α) : (ι ⊕ Unit) → α :=
  Sum.elim p (fun _ => 0)

omit [DecidableEq ι] in
theorem Constraints.pad (h : Constraints p z κ e) :
    Constraints (padFun p) (padFun z) κ e := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rintro (i|i)
    exact h.pos i
    exact le_rfl
  · rintro (i|i)
    exact h.nn i
    exact le_rfl
  · simpa [padFun,Fintype.sum_sum_type] using h.law
  · simpa [padFun,Fintype.sum_sum_type] using h.mass
  · simpa [padFun,Fintype.sum_sum_type] using h.unshift
  · simpa [padFun,Fintype.sum_sum_type] using h.shift

omit [DecidableEq ι] in
theorem Weights.pad (h : Weights ψ w) : Weights (padFun ψ) (padFun w) := by
  constructor
  · rintro (i|i)
    exact h.val i
    simp [padFun]
  · rintro (i|i)
    exact h.nn i
    exact le_rfl
  · simpa [padFun,Fintype.sum_sum_type] using h.mass

def psiWord (k : ℕ) (ψ : ι → ℂ) (i : Fin k → ι) := ∏ j, ψ (i j)

omit [DecidableEq ι] in
theorem Weights.words (h : Weights ψ w) (k : ℕ) :
    Weights (psiWord k ψ) (wordsOf (k := k) w) := by
  constructor
  · intro i
    simp [psiWord,wordsOf,← prod_mul_distrib]
    exact prod_congr rfl fun j _ => h.val (i j)
  · exact fun i => prod_nonneg fun _ _ => h.nn _
  · simpa [wordsOf,h.mass] using
      (Fintype.prod_sum (κ := fun _ : Fin k => ι) (fun _ i => w i)).symm

omit [Fintype ι] in
theorem word_diag (p : ι → ℝ) (k : ℕ) :
    tensor k (lawDiag p)=lawDiag (wordsOf (k := k) p) := by
  ext i j
  by_cases h : i=j
  · simp [h,tensor,lawDiag,wordsOf]
  obtain ⟨a,ha⟩ := Function.ne_iff.mp h
  simp only [tensor,of_apply,lawDiag,diagonal_apply_ne _ h]
  exact prod_eq_zero (mem_univ a) (diagonal_apply_ne _ ha)

omit [Fintype ι] [DecidableEq ι] in
theorem word_ket (ψ : ι → ℂ) (k : ℕ) :
    tensor k (ket ψ)=ket (psiWord k ψ) := by
  ext i j
  simp [tensor,ket,vecMulVec,psiWord,prod_mul_distrib]

theorem reverse_cap (h : Constraints p z κ e)
    (hw : Weights ψ w) (hz : ∀ i, z i*p i=w i)
    (he : 0 < e) (hk : 0 < κ) (hs : 0 < s κ e) (hτ : 0 ≤ τ)
    (hc : 0 < c) (hu : c < 1) {k : ℕ} (hm : major κ c k e < target κ τ k e)
    {T : Op (Fin k → ι)} (ht : Effect T) :
    (s κ e)^k*(T*tensor k (ket ψ)).trace.re -
      (1+τ*e)*(T*tensor k (lawDiag p)).trace.re ≤ (1+τ*e)*(c*e) := by
  rw [word_diag,word_ket]
  have hp : ∀ i : Fin k → ι, 0 ≤ wordsOf p i := fun _ => prod_nonneg fun _ _ => h.pos _
  refine ((hw.words k).criterion hp (mul_pos hc he) (by positivity : 0 < 1+τ*e)).mpr ?_ T ht
  rw [mul_comm,← le_div_iff₀ (pow_pos hs k)]
  apply le_trans _ hm.le
  rw [show resolvent (wordsOf (k := k) p) (wordsOf w) (c*e)=moment p z (c*e) k by
    apply sum_congr rfl
    intro i _
    rw [frac,← mul_div_assoc,show wordsOf z i * wordsOf p i=wordsOf w i by
      unfold wordsOf;rw [← prod_mul_distrib];simp_rw [hz]]]
  exact majorizes h he hk hs hc hu k

theorem flag_cap (h : Admissible (flaggedPure p ψ (s κ e)) (1+e) (κ*e))
    (hw : Weights ψ w) (hp : ∀ i, 0 ≤ p i) (ht' : ∑ i, p i=1)
    (he : 0 < e) (hk : 0 < κ) (hs : 0 < s κ e) (hτ : 0 ≤ τ)
    (hc : 0 < c) (hu : c < 1) {k : ℕ} (hm : major κ c k e < target κ τ k e)
    {T : Op (Fin k → ι ⊕ Unit)} (ht : Effect T) :
    let A := flaggedPure p ψ (s κ e)
    (T*(tensor k A.s - ((1+τ*e : ℝ) : ℂ) • tensor k A.r)).trace.re ≤
      1-(s κ e)^k+(1+τ*e)*(c*e) := by
  intro A
  obtain ⟨z,hz,hmass⟩ := constraints h hw hp ht' he hs
  have hm' : ∀ i, padFun z i*padFun p i=padFun w i := by
    rintro (i|i)
    exact hmass i
    simp [padFun]
  have h0 := reverse_cap hz.pad hw.pad hm' he hk hs hτ hc hu hm ht
  have ha : A.r = lawDiag (padFun p) := by
    ext i j
    cases i <;> cases j <;> simp [A,flaggedPure,lawDiag,joinOp,padFun,diagonal_apply]
  let B := (s κ e : ℂ) • ket (padFun ψ)
  have hB : B.PosSemidef := (ket_psd _).smul (by exact_mod_cast hs.le)
  have hb : (A.s-B).PosSemidef := by
    have hid : A.s-B = joinOp (0 : Op ι) (((1-s κ e : ℝ) : ℂ) • (1 : Op Unit)) := by
      ext i j
      cases i <;> cases j <;> simp [A,flaggedPure,B,joinOp,ket,vecMulVec,padFun]
    rw [hid]
    exact join_psd .zero (PosSemidef.one.smul
      (by exact_mod_cast (show 0 ≤ 1-s κ e by unfold s;nlinarith)))
  have hh : (tensor k A.s-tensor k B).PosSemidef :=
    many_mono (κ := fun _ : Fin k => ι ⊕ Unit) (X := fun _ => B) (Y := fun _ => A.s)
      (fun _ => hB) (fun _ => hb)
  have h1 : (tensor k A.s).trace=1 :=
    (many_state (κ := fun _ : Fin k => ι ⊕ Unit) (X := fun _ => A.s) (fun _ => h.1.2)).2
  have h2 : (tensor k B).trace=((s κ e)^k : ℝ) := by
    rw [show tensor k B=(s κ e : ℂ)^k • ket (psiWord k (padFun ψ)) by
      unfold B;rw [tensor_smul,word_ket],trace_smul,(hw.pad.words k).state.2]
    simp
  have h3 := psd_bound ht hh
  rw [trace_sub,h1,h2,mul_sub,trace_sub,show tensor k B=(s κ e : ℂ)^k • tensor k (ket (padFun ψ))
    from tensor_smul _ _ _,mul_smul_comm,trace_smul,← Complex.ofReal_pow] at h3
  simp only [Complex.sub_re,Complex.one_re,Complex.ofReal_re,smul_eq_mul,Complex.mul_re,
    Complex.ofReal_im,zero_mul,sub_zero] at h3
  rw [ha,mul_sub,mul_smul_comm,trace_sub,trace_smul,smul_eq_mul,Complex.sub_re,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  linarith

theorem rank_upper {k : ℕ} (hκ : 0 < κ) (hτ : 0 ≤ τ) (hk : τ < k)
    {d : ℝ} (hd : root κ k τ < d) :
    ∀ᶠ e in Small, ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (p w : ι → ℝ) (ψ : ι → ℂ),
      Weights ψ w → (∀ i, 0 ≤ p i) → (∑ i, p i=1) →
      Admissible (flaggedPure p ψ (s κ e)) (1+e) (κ*e) →
      ∀ T : Op (Fin k → ι ⊕ Unit), Effect T →
        let A := flaggedPure p ψ (s κ e)
        (T*(tensor k A.s - ((1+τ*e : ℝ) : ℂ) • tensor k A.r)).trace.re ≤
        1-(s κ e)^k+(s κ e)^k*e*d := by
  obtain ⟨hr,hu,_⟩ := root_properties hκ hτ hk
  have hu' : root κ k τ < 1 := hu.trans ((div_lt_one (by positivity)).mpr (by linarith))
  obtain ⟨c,hc,hc'⟩ := exists_between (lt_min hd hu')
  obtain ⟨hd',hc''⟩ := lt_min_iff.mp hc'
  have hv : Near (fun e => target κ τ k e*c) c := by
    simpa using (target_first κ τ k).1.mul_const c
  filter_upwards [positive,above_root hκ hτ hk hc,hv.eventually (gt_mem_nhds hd'),
    (first_s κ).1.eventually (lt_mem_nhds zero_lt_one)] with e he hm hv hs
  intro ι _ _ p w ψ hw hp ht' h T ht
  apply le_trans (flag_cap h hw hp ht' he hκ hs hτ (hr.trans hc) hc'' hm ht)
  rw [target,div_mul_eq_mul_div,div_lt_iff₀ (pow_pos hs k)] at hv
  linarith [mul_lt_mul_of_pos_right hv he]
end Slope

open Lean in
run_cmd do
  for n in #[``Slope.reverse_cap, ``Slope.rank_upper] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end

/-! Basis-independent extremal slope over the entire flagged rank-one family. -/
noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker

open Filter Topology
namespace Slope
variable {ι : Type} [Fintype ι] [DecidableEq ι] {R U : Op ι} {ψ : ι → ℂ} {κ e τ c : ℝ}

def flaggedState (R : Op ι) (ψ : ι → ℂ) (s : ℝ) : Experiment (ι ⊕ Unit) :=
  ⟨joinOp R 0,joinOp ((s : ℂ) • ket ψ) (((1-s : ℝ) : ℂ) • 1)⟩

theorem conjugate_effect (hu : Uᴴ*U=1) {T : Op ι} (ht : Effect T) :
    Effect (Uᴴ*T*U) := by
  constructor
  · exact ht.1.conjTranspose_mul_mul_same U
  · have hh := ht.2.conjTranspose_mul_mul_same U
    rwa [mul_sub,mul_one,sub_mul,hu] at hh

theorem conjugate_state (hu : U*Uᴴ=1) (h : State R) : State (Uᴴ*R*U) := by
  refine ⟨h.1.conjTranspose_mul_mul_same _,?_⟩
  rw [trace_mul_cycle,hu,one_mul,h.2]

theorem conjugate_private (hu : U*Uᴴ=1) {S : Op ι} {g δ : ℝ} (h : Private R S g δ) :
    Private (Uᴴ*R*U) (Uᴴ*S*U) g δ := by
  intro T ht
  have h0 := h (U*T*Uᴴ) (by
    simpa only [conjTranspose_conjTranspose] using conjugate_effect
      (U := Uᴴ) (by rw [conjTranspose_conjTranspose,hu]) ht)
  rw [lift_score,mul_sub,mul_smul_comm,sub_mul,smul_mul_assoc] at h0
  exact h0

theorem rotate {X Y : Experiment ι} {g δ : ℝ} (hu : U*Uᴴ=1)
    (hr : Uᴴ*X.r*U=Y.r) (hs : Uᴴ*X.s*U=Y.s) (h : Admissible X g δ) :
    Admissible Y g δ := by
  have h1 := conjugate_state hu h.1.1
  have h2 := conjugate_state hu h.1.2
  have h3 := conjugate_private hu h.2.1
  have h4 := conjugate_private hu h.2.2
  rw [hr] at h1 h3 h4
  rw [hs] at h2 h3 h4
  exact ⟨⟨h1,h2⟩,h3,h4⟩

theorem transfer {X Y : Experiment ι} {k : ℕ} {t : ℝ}
    (hu : U*Uᴴ=1) (hv : Uᴴ*U=1)
    (hr : Uᴴ*X.r*U=Y.r) (hs : Uᴴ*X.s*U=Y.s)
    {T : Op (Fin k → ι)} (ht : Effect T) :
    ∃ T' : Op (Fin k → ι), Effect T' ∧
      (T*(tensor k X.s-(t : ℂ) • tensor k X.r)).trace.re =
      (T'*(tensor k Y.s-(t : ℂ) • tensor k Y.r)).trace.re := by
  let V := tensor k U
  have h1 : V*Vᴴ=1 := by unfold V;rw [← tensor_star,← tensor_mul,hu,tensor_one]
  have h2 : Vᴴ*V=1 := by unfold V;rw [← tensor_star,← tensor_mul,hv,tensor_one]
  have h3 : Vᴴ*tensor k X.s*V=tensor k Y.s := by
    unfold V;rw [← tensor_star,← tensor_mul,← tensor_mul,hs]
  have h4 : Vᴴ*tensor k X.r*V=tensor k Y.r := by
    unfold V;rw [← tensor_star,← tensor_mul,← tensor_mul,hr]
  refine ⟨_,conjugate_effect h2 ht,?_⟩
  have h0 := lift_score V (Vᴴ*T*V) (tensor k X.s - (t : ℂ) • tensor k X.r)
  rw [mul_sub Vᴴ,mul_smul_comm,sub_mul,smul_mul_assoc,h3,h4,
    ← Matrix.mul_assoc V (Vᴴ*T) V,← Matrix.mul_assoc V Vᴴ T,h1,one_mul,
    Matrix.mul_assoc T V Vᴴ,h1,mul_one] at h0
  exact congrArg Complex.re h0

theorem spectral_coordinates (hr : State R) (hw : State (ket ψ)) (s : ℝ) :
    ∃ (p w : ι → ℝ) (φ : ι → ℂ) (V : Op (ι ⊕ Unit)),
    Weights φ w ∧ (∀ i, 0 ≤ p i) ∧ (∑ i, p i=1) ∧ V*Vᴴ=1 ∧ Vᴴ*V=1 ∧
    Vᴴ*(flaggedState R ψ s).r*V = (flaggedPure p φ s).r ∧
    Vᴴ*(flaggedState R ψ s).s*V = (flaggedPure p φ s).s := by
  let U : Op ι := hr.1.isHermitian.eigenvectorUnitary
  have hu : U*Uᴴ=1 := hr.1.isHermitian.eigenvectorUnitary.2.2
  have hv : Uᴴ*U=1 := hr.1.isHermitian.eigenvectorUnitary.2.1
  let p := hr.1.isHermitian.eigenvalues
  have hp : Uᴴ*R*U=lawDiag p := by
    have he : R=U*lawDiag p*Uᴴ := hr.1.isHermitian.spectral_theorem
    rw [he,← Matrix.mul_assoc,← Matrix.mul_assoc,hv,one_mul,Matrix.mul_assoc,hv,mul_one]
  let φ := Uᴴ *ᵥ ψ
  have hφ : Uᴴ*ket ψ*U=ket φ := by
    rw [ket,ket,mul_vecMulVec,vecMulVec_mul]
    unfold φ
    rw [star_mulVec,conjTranspose_conjTranspose]
  have h1 := conjugate_state hu hr
  have h2 := conjugate_state hu hw
  rw [hp] at h1
  rw [hφ] at h2
  let V := joinOp U (1 : Op Unit)
  have hadj : Vᴴ=joinOp Uᴴ 1 := by
    ext i j;cases i <;> cases j <;> simp [V,joinOp]
  have hid : joinOp (1 : Op ι) (1 : Op Unit)=1 := by
    ext i j;cases i <;> cases j <;> simp [joinOp,Matrix.one_apply]
  let w := fun i => Complex.normSq (φ i)
  have hw' : Weights φ w := by
    have hval : ∀ i, star (φ i)*φ i=(w i : ℂ) := by
      intro i
      rw [mul_comm];exact Complex.mul_conj _
    refine ⟨hval,fun _ => Complex.normSq_nonneg _,?_⟩
    have ht := h2.2
    rw [ket,trace_vecMulVec,dotProduct_comm] at ht
    simp only [dotProduct,Pi.star_apply,hval,← Complex.ofReal_sum] at ht
    exact_mod_cast ht
  refine ⟨p,w,φ,V,hw',hr.1.eigenvalues_nonneg,?_,?_,?_,?_,?_⟩
  · have ht := h1.2
    rw [lawDiag,trace_diagonal,← Complex.ofReal_sum] at ht
    exact_mod_cast ht
  · rw [hadj,show V=joinOp U 1 from rfl,join_mul,hu,one_mul,hid]
  · rw [hadj,show V=joinOp U 1 from rfl,join_mul,hv,one_mul,hid]
  · change Vᴴ*joinOp R 0*V=joinOp (lawDiag p) 0
    rw [hadj,show V=joinOp U 1 from rfl,join_mul,join_mul,hp,one_mul,mul_one]
  · change Vᴴ*joinOp _ _*V=joinOp _ _
    rw [hadj,show V=joinOp U 1 from rfl,join_mul,join_mul,mul_smul_comm,smul_mul_assoc,hφ,
      one_mul,mul_one]

def rankValues (κ τ : ℝ) (k : ℕ) (e : ℝ) : Set ℝ :=
  {y | ∃ d : ℕ, 2 ≤ d ∧ ∃ (R : Op (Fin d)) (ψ : Fin d → ℂ),
    State R ∧ State (ket ψ) ∧
      let A := flaggedState R ψ (s κ e)
      Admissible A (1+e) (κ*e) ∧
      Optimum (tensor k A.s-((1+τ*e : ℝ) : ℂ) • tensor k A.r)
        (1-(s κ e)^k+(s κ e)^k*e*y)}

theorem rank_bound {k : ℕ} (hκ : 0 < κ) (hτ : 0 ≤ τ) (hk : τ < k)
    {d : ℝ} (hd : root κ k τ < d) :
    ∀ᶠ e in Small, ∀ y ∈ rankValues κ τ k e, y ≤ d := by
  filter_upwards [positive,rank_upper hκ hτ hk hd,
      (first_s κ).1.eventually (lt_mem_nhds zero_lt_one)] with e he hu hs
  rintro y ⟨n,_,R,ψ,hr,hw,h,ho⟩
  obtain ⟨p,w,φ,V,hφ,hp,hp',hv,hv',h1,h2⟩ := spectral_coordinates hr hw (s κ e)
  have h3 := rotate hv h1 h2 h
  obtain ⟨T,hT,ht⟩ := ho.2
  obtain ⟨T',hT',ht'⟩ := transfer (t := 1+τ*e) hv hv' h1 h2 hT
  rw [ht'] at ht
  have hh := hu _ p w φ hφ hp hp' h3 T' hT'
  apply le_of_mul_le_mul_left _ (show 0 < (s κ e)^k*e by positivity)
  linarith

theorem rank_attained {k : ℕ} (hκ : 0 < κ) (hτ : 0 ≤ τ) (hk : τ < k) :
    ∀ᶠ e in Small, fixedGain κ τ k e ∈ rankValues κ τ k e := by
  filter_upwards [positive,canonical hκ,below_top hτ hk,selected_spec hκ hτ hk]
    with e he h ht hs
  let R := lawDiag ![p κ e,q κ e]
  let ψ := amplitude ![w κ e,z κ e]
  have hR : State R :=
    ⟨law_psd fun i => (h.diag_pos i).le, by simp [R,lawDiag,trace_diagonal,Fin.sum_univ_two,
      ← Complex.ofReal_add,h.hpq]⟩
  have hw : Weights ψ ![w κ e,z κ e] :=
    ⟨amplitude_norm _ h.weight_pos,fun i => (h.weight_pos i).le,by simp [Fin.sum_univ_two,h.hwz]⟩
  refine ⟨2,le_rfl,R,ψ,hR,hw.state,?_,?_⟩
  · have h1 := h.forward_exact
    have h2 := h.reverse_exact le_rfl
    rw [show 1-s κ e=κ*e by unfold s;ring] at h1 h2
    exact ⟨h.states,h1.1,h2.1⟩
  let t := 1+τ*e
  have ht0 : 0 < t := ht.1
  have hs0 := h.hs
  obtain ⟨u,⟨hu,hr,ho⟩,_⟩ := h.above k (one_div_lt_one_div_of_lt ht0 ht.2)
  have heq : selected κ τ k e = u := by
    have hh := hs.2
    rw [show 1/(1/t*s κ e^k)=target κ τ k e by unfold target;change 1/(1/t*s κ e^k)=t/s κ e^k;field_simp] at hr
    rw [← copies_resolvent] at hh hr
    exact (resolvent_decreases (copies_pos k h.hp h.hq) (copies_pos k h.hw h.hz)).injOn
      hs.1.le hu.le (hh.trans hr.symm)
  have hneg := scale_optimum ht0.le (reverse_optimum ho)
  rw [difference,trace_sub,trace_smul,tensor_trace,tensor_trace,h.states.1.2,h.states.2.2,
    one_pow,smul_eq_mul,mul_one,Complex.sub_re,Complex.one_re,Complex.ofReal_re,
    neg_sub,smul_sub,smul_smul,Complex.ofReal_div,Complex.ofReal_one,mul_one_div,
    div_self (by exact_mod_cast ht0.ne'),one_smul] at hneg
  rw [fixedGain,heq,target]
  convert hneg using 1
  · rfl
  change 1-s κ e^k+s κ e^k*e*(t/s κ e^k*(u/e)) = _
  field_simp
  ring

theorem rank_limit {k : ℕ} (hκ : 0 < κ) (hτ : 0 ≤ τ) (hk : τ < (k+2 : ℕ)) :
    Near (fun e => sSup (rankValues κ τ (k+2) e)) (root κ (k+2) τ) := by
  have h0 := rank_attained hκ hτ hk
  have h1 := fixedGain_limit hκ hτ hk
  have h2 (b : ℝ) (hb : root κ (k+2) τ < b) :
      ∀ᶠ e in Small, ∀ y ∈ rankValues κ τ (k+2) e, y ≤ b :=
    rank_bound hκ hτ hk (by push_cast;exact hb)
  apply tendsto_order.2
  constructor
  · intro a ha
    filter_upwards [h0,h1.eventually (lt_mem_nhds ha),h2 _ (lt_add_one _)] with e h h' hb
    exact h'.trans_le (le_csSup ⟨_,hb⟩ h)
  intro b hb
  obtain ⟨c,hc,hc'⟩ := exists_between hb
  filter_upwards [h0,h2 c hc] with e h h'
  exact (csSup_le ⟨_,h⟩ h').trans_lt hc'

end Slope

open Lean in
run_cmd do
  for n in #[``Slope.rank_bound, ``Slope.rank_attained, ``Slope.rank_limit] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end

/-! Commuting classical implementation and exact saturation beyond the top breakpoint. -/
noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker

namespace Slope
open Qubit
variable {ι : Type} [Fintype ι] [DecidableEq ι] {g δ e t : ℝ} {k : ℕ} {D : Fin k → ℝ}

theorem diagonal_score (p q : ι → ℝ) (t : ℝ) :
    Optimum (lawDiag p - (t : ℂ) • lawDiag q) (∑ i, max (p i-t*q i) 0) := by
  let x := fun i => p i-t*q i
  let a := fun i => max (x i) 0
  let b := fun i => max (-x i) 0
  let r := fun i => if 0 < x i then (1 : ℝ) else 0
  have ha := law_psd (p := a) fun i => le_max_right _ _
  have hb := law_psd (p := b) fun i => le_max_right _ _
  have hr := law_psd (p := r) fun i => by unfold r;split <;> simp
  have hh : lawDiag r * lawDiag r = lawDiag r := by
    rw [lawDiag,diagonal_mul_diagonal]
    congr 1
    funext i
    unfold r
    split <;> simp
  have hu : lawDiag p - (t : ℂ) • lawDiag q = lawDiag a-lawDiag b := by
    ext i j
    by_cases he : i=j
    · subst j
      simp only [lawDiag,a,b,x,Matrix.sub_apply,Matrix.smul_apply,diagonal_apply_eq,smul_eq_mul]
      rcases le_total (p i-t*q i) 0 with hh|hh
      · rw [max_eq_right hh,max_eq_left (neg_nonneg.mpr hh)];push_cast;ring
      rw [max_eq_left hh,max_eq_right (neg_nonpos.mpr hh)];push_cast;ring
    simp [lawDiag,diagonal_apply_ne _ he]
  have hp : lawDiag r * lawDiag a=lawDiag a := by
    unfold lawDiag
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases he : 0 < x i
    · simp [r,he]
    simp [r,a,he,max_eq_right (le_of_not_gt he)]
  have hq : lawDiag r * lawDiag b=0 := by
    unfold lawDiag
    rw [diagonal_mul_diagonal,← diagonal_zero]
    congr 1
    funext i
    by_cases he : 0 < x i
    · simp [r,b,he,max_eq_right (neg_nonpos.mpr he.le)]
    simp [r,he]
  have ho := jordan_optimum hu ha hb (projection_effect hr.isHermitian hh) hp hq
  simpa only [lawDiag,trace_diagonal,← Complex.ofReal_sum,Complex.ofReal_re,a,x] using ho

def commuting (g δ : ℝ) : Experiment (Fin 4) :=
  ⟨lawDiag (canon g δ),lawDiag (fun i => canon g δ i.rev)⟩

theorem commuting_local (hg : 1 ≤ g) (hd : 0 ≤ δ) (hu : δ < 1) :
    Admissible (commuting g δ) g δ := by
  have hg' : 0 < g := by linarith
  have hs := sub_pos.mpr hu
  have hp (i : Fin 4) : 0 ≤ canon g δ i := by fin_cases i <;> simp [canon] <;> positivity
  have ht : ∑ i, canon g δ i = 1 := by
    simp [canon,Fin.sum_univ_four]
    field_simp
    ring
  have ht' : ∑ i : Fin 4, canon g δ i.rev = 1 := by
    norm_num [Fin.sum_univ_four,Fin.rev] at ht ⊢
    linarith
  have hs' : 0 ≤ (1-δ)/(1+g) := by positivity
  have hb : (1-δ)/(1+g)-g*(g*((1-δ)/(1+g))) ≤ 0 := by
    nlinarith [mul_nonneg (show 0 ≤ g^2-1 by nlinarith) hs']
  refine ⟨⟨⟨law_psd hp,?_⟩,⟨law_psd fun i => hp i.rev,?_⟩⟩,?_,?_⟩
  · change (lawDiag (canon g δ)).trace=1
    rw [lawDiag,trace_diagonal,← Complex.ofReal_sum,ht,Complex.ofReal_one]
  · change (lawDiag (fun i : Fin 4 => canon g δ i.rev)).trace=1
    rw [lawDiag,trace_diagonal,← Complex.ofReal_sum,ht',Complex.ofReal_one]
  · have h := diagonal_score (canon g δ) (fun i => canon g δ i.rev) g
    norm_num [Fin.sum_univ_four,Fin.rev,canon,max_eq_left hd,max_eq_right hb,
      max_eq_right (neg_nonpos.mpr (mul_nonneg hg'.le hd))] at h
    exact h.1
  · have h := diagonal_score (fun i : Fin 4 => canon g δ i.rev) (canon g δ) g
    norm_num [Fin.sum_univ_four,Fin.rev,canon,max_eq_left hd,max_eq_right hb,
      max_eq_right (neg_nonpos.mpr (mul_nonneg hg'.le hd))] at h
    exact h.1

omit [Fintype ι] in
theorem diag_many (p : Fin k → ι → ℝ) :
    many (fun i => lawDiag (p i))=lawDiag (fun v => ∏ i, p i (v i)) := by
  ext i j
  by_cases h : i=j
  · simp [h,many,lawDiag]
  obtain ⟨a,ha⟩ := Function.ne_iff.mp h
  simp only [many,of_apply,lawDiag,diagonal_apply_ne _ h]
  exact prod_eq_zero (mem_univ a) (diagonal_apply_ne _ ha)

theorem commuting_exact (G D : Fin k → ℝ) (t : ℝ) :
    (series (fun i => commuting (G i) (D i))).Score 1 t (benchmarkK G D t) := by
  simp only [Score,H,series,commuting,Complex.ofReal_one,one_smul,diag_many,
    benchmarkK,prior,revPrior,one_mul]
  exact diagonal_score _ _ t

theorem endpoint_classical (hd : ∀ i, 0 < D i ∧ D i < 1)
    (he : 0 < e) (ht : (1+e)^k ≤ t) :
    benchmarkK (fun _ => 1+e) D t = 1-shared D := by
  have hg : 1 ≤ 1+e := by linarith
  let τ := (t-1)/e
  have hτ : 0 ≤ τ := div_nonneg (sub_nonneg.mpr ((one_le_pow₀ hg).trans ht)) he.le
  have h1 : 1+τ*e=t := by unfold τ;rw [div_mul_cancel₀ _ he.ne'];ring
  have h2 := canonical_classical hd he hτ
  rw [h1] at h2
  rw [h2,normalClassical]
  have hh (j : ℕ) (hj : j ∈ range (k+1)) :
      max (((1+e)^j-(1+τ*e)*(1+e)^(k-j))/e) 0=0 := by
    have h3 := (pow_le_pow_right₀ hg (Nat.le_of_lt_succ (mem_range.mp hj))).trans ht
    rw [h1,max_eq_right]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h3.trans
      (le_mul_of_one_le_right (zero_le_one.trans ((one_le_pow₀ hg).trans ht))
        (one_le_pow₀ hg)))) he.le
  rw [sum_eq_zero (fun j hj => by rw [hh j hj,mul_zero]),zero_div,mul_zero,add_zero]

theorem endpoint_upper {κ : Fin k → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (X : ∀ i, Experiment (κ i)) (h : ∀ i, Admissible (X i) g (D i))
    (hg : 1 < g) (hd : ∀ i, D i ≤ 1) (ht : g^k ≤ t)
    {T : Op (∀ i, κ i)} (hT : Effect T) :
    (T * (many (fun i => (X i).r) - (t : ℂ) • many (fun i => (X i).s))).trace.re ≤
      1-shared D := by
  let R := fun i => (X i).r
  let S := fun i => (X i).s
  let B := fun i => (g : ℂ) • S i
  have h1 := (Helstrom.product_lower R B (fun i => 1-D i)
    (fun i => Helstrom.full_lower (h i) hg (hd i))).bound T hT
  have h2 : many B = ((g^k : ℝ) : ℂ) • many S := by
    ext i j
    simp [B,many,prod_mul_distrib]
  have h3 : State (many R) := many_state fun i => (h i).1.1
  have h4 : State (many S) := many_state fun i => (h i).1.2
  let A : Experiment (∀ i, κ i) := ⟨many R,many S⟩
  rw [Helstrom.Cost,h2,h3.2,Complex.one_re] at h1
  change shared D ≤ 1-(T*diff A (g^k)).trace.re at h1
  change (T*diff A t).trace.re ≤ _
  rw [diff_value] at h1 ⊢
  linarith [mul_le_mul_of_nonneg_right ht (test_bounds hT h4).1]
end Slope

open Lean in
run_cmd do
  for n in #[``Slope.commuting_exact, ``Slope.endpoint_classical, ``Slope.endpoint_upper] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end

/-! Uniform amplification, zero-rate symmetry and the supremum over fixed ratios. -/
noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker

open Filter Topology
namespace Slope
variable {κ τ k : ℝ}

theorem root_lub (hτ : 0 ≤ τ) (hk : τ < k) :
    IsLUB {v : ℝ | ∃ κ > 0, v = root κ k τ} ((k-τ)/(k+1)) := by
  constructor
  · rintro _ ⟨x,hx,rfl⟩
    exact (root_properties hx hτ hk).2.1.le
  intro y hy
  exact le_of_tendsto (root_limit hτ hk) ((eventually_gt_atTop 0).mono fun x hx =>
    hy ⟨x,hx,rfl⟩)

def forwardValues (κ : ℝ) (k : ℕ) (e : ℝ) : Set ℝ :=
  {y | ∃ d : ℕ, 2 ≤ d ∧ ∃ (R : Op (Fin d)) (ψ : Fin d → ℂ),
    State R ∧ State (ket ψ) ∧
      let A := flaggedState R ψ (s κ e)
      Admissible A (1+e) (κ*e) ∧
      Optimum (tensor k A.r - tensor k A.s) (1-(s κ e)^k+(s κ e)^k*e*y)}

theorem rank_both (κ : ℝ) (n : ℕ) (e : ℝ) : forwardValues κ n e = rankValues κ 0 n e := by
  have h {ι : Type} [Fintype ι] [DecidableEq ι] {X : Experiment ι} (hx : X.Valid) {x : ℝ}
      (ho : Optimum (tensor n X.r - tensor n X.s) x) :
      Optimum (tensor n X.s - tensor n X.r) x := by
    simpa only [neg_sub,trace_sub,tensor_trace,hx.1.2,hx.2.2,sub_self,Complex.zero_re,sub_zero]
      using reverse_optimum ho
  simp only [rankValues,forwardValues,zero_mul,add_zero,Complex.ofReal_one,one_smul]
  ext y
  constructor
  · rintro ⟨d,hd,R,ψ,hR,hψ,hA,ho⟩
    exact ⟨d,hd,R,ψ,hR,hψ,hA,h hA.1 ho⟩
  rintro ⟨d,hd,R,ψ,hR,hψ,hA,ho⟩
  exact ⟨d,hd,R,ψ,hR,hψ,hA,h (X := (flaggedState R ψ (s κ e)).swap) ⟨hA.1.2,hA.1.1⟩ ho⟩

theorem forward_limit (n : ℕ) (hκ : 0 < κ) :
    Near (fun e => sSup (forwardValues κ (n+2) e)) (root κ (n+2 : ℕ) 0) := by
  simp only [rank_both]
  push_cast
  exact rank_limit (k := n) hκ le_rfl (by positivity)

theorem uniform_factor {n : ℕ} {D : Fin (n+2) → ℝ} {b c : ℝ}
    (hd : ∀ i, 0 < D i ∧ D i < 1) (hb : b < (n+2 : ℕ)) (hc : 0 ≤ c)
    (hc' : c < (2:ℝ)^(n+2)/((n+2 : ℕ)+1 : ℝ)) :
    ∀ᶠ e in Small, ∀ t ∈ Set.Icc (n : ℝ) b, Achieved D e t (c*normalClassical (n+2) t e) := by
  let k : ℝ := (n+2 : ℕ)
  let p := (2:ℝ)^(n+2)
  let m := 1/(k+1)-c/p
  have hp : 0 < p := by unfold p; positivity
  have hk : 0 < k+1 := by unfold k; positivity
  have hm : 0 < m := by
    apply sub_pos.mpr
    rw [div_lt_div_iff₀ hp hk,one_mul]
    exact (lt_div_iff₀ hk).mp hc'
  let η := (k-b)*m/(1+c)
  have hh : 0 < 1+c := by positivity
  have hη : 0 < η := div_pos (mul_pos (sub_pos.mpr hb) hm) hh
  filter_upwards [positive,uniform_attained hd (Nat.cast_nonneg n) hb hη,
    uniform_classical (a := (n:ℝ)) (n+2) (by push_cast;linarith) hb hη] with e he hu hv
  intro t ht
  apply achieved_mono hd e he _ _ _ _ le_rfl _ (hu t ht)
  apply le_trans (mul_le_mul_of_nonneg_left (hv t ht).2.le hc)
  have h0 : η*(1+c) ≤ (k-t)*m := by
    rw [show η=(k-b)*m/(1+c) from rfl,div_mul_cancel₀ _ hh.ne']
    exact mul_le_mul_of_nonneg_right (sub_le_sub_left ht.2 _) hm.le
  have heq : c*((k-t)/p+η) ≤ (k-t)/(k+1)-η := by
    unfold m at h0
    simp only [div_eq_mul_inv] at h0 ⊢
    linarith
  simpa only [p,k,Nat.cast_add,Nat.cast_ofNat] using heq
end Slope

open Lean in
run_cmd do
  for n in #[``Slope.uniform_factor, ``Slope.forward_limit, ``Slope.root_lub] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end
