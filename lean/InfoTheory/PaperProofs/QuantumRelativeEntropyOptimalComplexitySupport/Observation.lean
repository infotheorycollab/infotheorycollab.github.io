import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.Fresh

/-! Every retained effect obeys the simulator error bound. -/
noncomputable section
open Matrix Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Observation
open Fresh Product
open Recovery (Hist Op power)
variable {D H : Type} [Fintype D] [DecidableEq D] [Fintype H] [DecidableEq H] {m : ℕ}

lemma expectation_nonneg {M X : Op D} (hm : 0 ≤ M) (hx : X.PosSemidef) :
    0 ≤ (M*X).trace.re := by
  let S := CFC.sqrt M
  have hs : S*S=M := CFC.sqrt_mul_sqrt_self M hm
  have he : Sᴴ=S := (CFC.sqrt_nonneg _).posSemidef.isHermitian.eq
  have h := hx.conjTranspose_mul_mul_same S
  rw [he] at h
  have ht := h.trace_nonneg
  rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,hs] at ht
  exact ht.1

lemma upper {M X : Op D} (hm : IsSelfAdjoint M) (hx : X.PosSemidef) (ht : X.trace=1) :
    (M*X).trace.re ≤ ‖M‖ := by
  have h := expectation_nonneg (sub_nonneg.mpr hm.le_algebraMap_norm_self) hx
  rw [sub_mul,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,Matrix.trace_sub,
    trace_smul,ht] at h
  simpa using h

lemma expectation {M X : Op D} (hm : IsSelfAdjoint M) (hx : X.PosSemidef) (ht : X.trace=1) :
    |(M*X).trace.re| ≤ ‖M‖ := by
  rw [abs_le]
  refine ⟨?_,upper hm hx ht⟩
  have h := upper hm.neg hx ht
  simpa [neg_mul] using neg_le_neg h

def pure (v : H → ℂ) := vecMulVec v (star v)

lemma pure_trace (v : H → ℂ) (hv : star v ⬝ᵥ v = 1) : (pure v).trace=1 := by
  simpa [trace,pure,vecMulVec_apply,dotProduct,mul_comm] using hv

lemma support {X M J : Op D} (hs : IsStarProjection J)
    (hx : X.PosSemidef) (ht : X.trace=1) (hj : J*X=X) (hm : IsSelfAdjoint M) :
    |(M*X).trace.re| ≤ ‖J*M*J‖ := by
  have h' := congrArg star hj
  rw [star_mul,show star X=X from hx.isHermitian.eq,hs.isSelfAdjoint.star_eq] at h'
  have ha : IsSelfAdjoint (J*M*J) := by
    rw [IsSelfAdjoint,star_mul,star_mul,hm.star_eq,hs.isSelfAdjoint.star_eq,Matrix.mul_assoc]
  have h := expectation ha hx ht
  rwa [Matrix.mul_assoc,hj,Matrix.mul_assoc,Matrix.trace_mul_comm,Matrix.mul_assoc,h'] at h

lemma copies_trace (v : H → ℂ) (hv : star v ⬝ᵥ v=1) (m : ℕ) :
    (power m (pure v)).trace=1 := by
  change (tensor (H:=fun _ : Fin m => H) (fun _ => pure v)).trace=1
  rw [tensor_trace]
  simp [pure_trace _ hv]

def observe (W : Op (Pool m D H)) (E X : Op (D × H)) (S : Op (Hist m H)) :=
  ((star W*live m E*W)*(X ⊗ₖ S)).trace.re

def direct (Y E X : Op (D × H)) := (star Y*E*Y*X).trace.re

lemma compare (W : Op (Pool m D H)) (Y E X : Op (D × H)) (v : H → ℂ)
    (hv : star v ⬝ᵥ v=1) (hx : X.PosSemidef) (ht : X.trace=1) (he : 0 ≤ E) :
    let J := bank D (fun _ : Fin m => pure v)
    |observe W E X (power m (pure v))-direct Y E X| ≤
      ‖J*(star W*live m E*W-live m (star Y*E*Y))*J‖ := by
  intro J
  let A := star W*live m E*W-live m (star Y*E*Y)
  have hp := Swap.pure_projector v hv
  let T := X ⊗ₖ power m (pure v)
  have hs : T.PosSemidef :=
    hx.kronecker (power_pos hp.nonneg.posSemidef m)
  have ht' : T.trace = 1 := by unfold T; rw [trace_kronecker,ht,copies_trace _ hv,mul_one]
  have hj : J*T=T := by
    change ((1:Op (D × H)) ⊗ₖ power m (pure v)) * (X ⊗ₖ power m (pure v)) = _
    rw [← mul_kronecker_mul,one_mul,← Recovery.power_mul,show pure v*pure v=pure v from hp.isIdempotentElem.eq]
  have hh : IsSelfAdjoint A := by
    unfold A
    rw [IsSelfAdjoint,star_sub,star_mul,star_mul,star_star,live_star,live_star,star_mul,star_mul,
      star_star,he.isSelfAdjoint.star_eq,Matrix.mul_assoc (star W),Matrix.mul_assoc (star Y)]
  have h := support (bank_proj D hp) hs ht' hj hh
  unfold A at h
  rw [sub_mul,Matrix.trace_sub,Complex.sub_re] at h
  simpa only [T,live,← mul_kronecker_mul,one_mul,trace_kronecker,copies_trace _ hv,mul_one,
    observe,direct] using! h


theorem single_oracle [Nonempty D] [Nonempty H] {Q b : ℕ} (hb : 0 < b)
    {Y : Op H → Op (D × H)} (hy : Uses D H Q Y) :
    ∃ W : Op (Pool (Q*b) D H), W ∈ unitary _ ∧
      ∀ v : H → ℂ, star v ⬝ᵥ v=1 →
      ∀ E X : Op (D × H), 0 ≤ E → E ≤ 1 → X.PosSemidef → X.trace=1 →
      |observe W E X (power (Q*b) (pure v))-direct (Y (pure v)) E X| ≤
        4*Real.pi^2*Q/b := by
  obtain ⟨W,hW,hw⟩ := fixed_program hb hy
  exact ⟨W,hW,fun v hv E X he he' hx ht =>
    (compare W _ _ _ v hv hx ht he).trans (hw v hv E he he')⟩

end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Observation
