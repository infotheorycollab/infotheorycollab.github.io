import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.Batch

/-! A copy-only dimension transfer for Theorem 2(b). One entropy trial
on a rank-bounded mixture suffices. A common random purification of its
copies, with the original system discarded, preserves the spectrum. -/
noncomputable section
open Matrix Finset Real MeasureTheory InfoTheory
open scoped Matrix MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Transfer
open Recovery Batch Lobatto
variable {d r m k : ℕ}

lemma log_diag (a : Fin d → ℝ) (b : Fin r → ℝ) (X : Matrix (Fin d) (Fin r) ℂ)
    (h : diagR a*X=X*diagR b) :
    diagR (fun i => log (a i))*X = X*diagR (fun i => log (b i)) := by
  ext i j
  have he := congrFun (congrFun h i) j
  simp only [diagR,diagonal_mul,mul_diagonal] at he ⊢
  by_cases hh : X i j=0
  · simp [hh]
  have ha : a i=b j := Complex.ofReal_injective (mul_left_cancel₀ hh ((mul_comm _ _).trans he))
  rw [ha,mul_comm]

lemma log_exchange (A : DensityMatrix d) (B : DensityMatrix r)
    (X : Matrix (Fin d) (Fin r) ℂ) (ha : X*Xᴴ=A.mat) (hb : (Xᴴ*X)ᵀ=B.mat) :
    stateLog A*X=X*(stateLog B)ᵀ := by
  let U := basis A
  let V := basis B
  have ht : A.mat*X=X*B.matᵀ := by rw [← ha,← hb,transpose_transpose,Matrix.mul_assoc]
  have hu : Uᴴ*U=1 := basis_left A
  have hv : Vᴴ*V=1 := basis_left B
  have hu' : U*Uᴴ=1 := basis_right A
  have hv' : V*Vᴴ=1 := basis_right B
  have hvₜ : Vᵀ*Vᴴᵀ=1 := by rw [← transpose_mul,hv,transpose_one]
  have hvₜ' : Vᴴᵀ*Vᵀ=1 := by rw [← transpose_mul,hv',transpose_one]
  have h := congrArg (fun Z => Uᴴ*Z*Vᴴᵀ) ht
  rw [basis_diag,basis_diag,transpose_mul,transpose_mul,diagR,diagR,diagonal_transpose] at h
  change Uᴴ*(U*_ * Uᴴ*X)*Vᴴᵀ=Uᴴ*(X*(Vᴴᵀ*(_*Vᵀ)))*Vᴴᵀ at h
  simp only [← Matrix.mul_assoc,hu,Matrix.one_mul] at h
  rw [Matrix.mul_assoc _ Vᵀ,hvₜ,Matrix.mul_one] at h
  have hi := log_diag (eig A) (eig B) (Uᴴ*X*Vᴴᵀ) (by simpa only [← Matrix.mul_assoc,diagR] using h)
  have he := congrArg (fun Z => U*Z*Vᵀ) hi
  simp only [Matrix.mul_assoc,hvₜ',Matrix.mul_one] at he
  rw [← Matrix.mul_assoc U Uᴴ,hu',Matrix.one_mul] at he
  unfold stateLog
  rw [transpose_mul,transpose_mul,diagR,diagR,diagonal_transpose]
  simpa only [U,V,Matrix.mul_assoc,diagR] using he

theorem entropy_equal (A : DensityMatrix d) (B : DensityMatrix r)
    (X : Matrix (Fin d) (Fin r) ℂ) (ha : X*Xᴴ=A.mat) (hb : (Xᴴ*X)ᵀ=B.mat) :
    entropy A = entropy B := by
  have h := log_exchange A B X ha hb
  unfold entropy
  rw [Matrix.trace_mul_comm A.mat,← ha,← Matrix.mul_assoc,h,Matrix.trace_mul_comm,
    ← Matrix.mul_assoc,← hb,← Matrix.trace_transpose (_*stateLog B),transpose_mul,transpose_transpose,
    Matrix.trace_mul_comm (stateLog B)ᵀ]

def other (X : Matrix (Fin d) (Fin r) ℂ) (hn : (X*Xᴴ).trace=1) : DensityMatrix r :=
  ⟨(Xᴴ*X)ᵀ,(Matrix.posSemidef_conjTranspose_mul_self X).transpose,by
    rw [trace_transpose,trace_mul_comm,hn]⟩


variable {D E : Type} [Fintype D] [Fintype E] [DecidableEq D] [DecidableEq E]
lemma overlap (M : Op E) (X : Matrix D E ℂ) :
    ((M ⊗ₖ (1 : Op D)) * Recovery.pure X).trace = (M*(Xᴴ*X)ᵀ).trace := by
  simp only [trace,diag_apply,Matrix.mul_apply,Fintype.sum_prod_type,kroneckerMap_apply,
    Recovery.pure,vecMulVec_apply,Pi.star_apply,vec,Matrix.one_apply,mul_ite,mul_zero,mul_one,
    ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true,transpose_apply,conjTranspose_apply,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun p _ => ?_
  ring

lemma other_power (X : Matrix D E ℂ) (m : ℕ) :
    ((power m X)ᴴ*power m X)ᵀ = power m (Xᴴ*X)ᵀ := by
  rw [← power_adj,← power_mul]
  rfl

variable {I : Type} [Fintype I]
def pull (K : I → Matrix (E × D) D ℂ) (M : Op E) :=
  ∑ i, (K i)ᴴ * (M ⊗ₖ (1:Op D)) * K i

lemma pull_povm (K : I → Matrix (E × D) D ℂ) (hk : ∑ i, (K i)ᴴ*K i = 1)
    {M : Fin k → Op E} (hm : POVM M) : POVM (fun j => pull K (M j)) := by
  constructor
  · intro j
    apply Matrix.posSemidef_sum
    exact fun i _ => ((hm.1 j).kronecker Matrix.PosSemidef.one).conjTranspose_mul_mul_same _
  unfold pull
  have hI : ∑ i, M i ⊗ₖ (1:Op D) = 1 := by
    rw [← one_kronecker_one,← hm.2]
    ext
    simp [Matrix.sum_apply,Finset.sum_mul]
  rw [sum_comm]
  simp_rw [← Matrix.sum_mul,← Matrix.mul_sum,hI,
    Matrix.mul_one]
  exact hk

lemma pull_prob (K : I → Matrix (E × D) D ℂ) (M : Op E) (A : Op D) :
    (pull K M*A).trace = ((M ⊗ₖ (1:Op D)) * ∑ i, K i*A*(K i)ᴴ).trace := by
  rw [pull,Matrix.sum_mul,Matrix.mul_sum,trace_sum,trace_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

attribute [local instance] Recovery.compact_unitaries Recovery.group_measurable Recovery.group_borel

def response (D : Type) [DecidableEq D] [Fintype D] (M : Op E) :
    Joint D E →ₗ[ℝ] ℝ where
  toFun A := ((M ⊗ₖ (1:Op D))*A).trace.re
  map_add' A B := by simp [Matrix.mul_add,Matrix.trace_add]
  map_smul' r A := by
    rw [RingHom.id_apply,Matrix.mul_smul,trace_smul]
    simp

lemma response_average (X : Matrix D E ℂ) (M : Op (Hist k E)) [Nonempty E] :
    Integrable (fun g => response (Hist k D) M (sample k X g)) (uniform E) ∧
    (∫ g, response (Hist k D) M (sample k X g) ∂uniform E) =
      response (Hist k D) M (twirl k X) := by
  let f := (response (Hist k D) M).toContinuousLinearMap
  exact ⟨f.integrable_comp (sample_int k X), f.integral_comp_comm (sample_int k X)⟩

lemma average_good {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : Ω → Fin k → ℝ) (hi : ∀ i, Integrable (fun w => p w i) μ)
    (hr : Fin k → Prop) [DecidablePred hr]
    (hp : ∀ w, (∀ i, 0 ≤ p w i) ∧ ∑ i, p w i = 1 ∧
      (∑ i, if hr i then p w i else 0) ≤ 1/3) :
    let q := fun i => ∫ w, p w i ∂μ
    (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 ∧
      (∑ i, if hr i then q i else 0) ≤ 1/3 := by
  intro q
  refine ⟨fun i => integral_nonneg fun w => (hp w).1 i,?_,?_⟩
  · unfold q
    rw [← integral_finsetSum _ (fun i _ => hi i)]
    simp_rw [fun w => (hp w).2.1]
    simp
  rw [← sum_filter]
  unfold q
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  have h (w : Ω) : (∑ i ∈ univ.filter hr, p w i) ≤ 1/3 := by
    rw [sum_filter]
    exact (hp w).2.2
  exact (integral_mono (integrable_finsetSum _ (fun i _ => hi i)) (integrable_const _) h).trans_eq (by simp)
variable {price : ℝ → ℝ}

lemma extend_trial (d : ℕ) (hr : 0 < r)
    (a : Ticket (DensityMatrix r)) (ha : Samples a)
    {q : ℝ} (h : Good id r price q a) :
    ∃ b : Ticket (DensityMatrix d), Samples b ∧ Good id r price q b ∧ b.cost=a.cost := by
  letI : NeZero r := ⟨hr.ne'⟩
  obtain ⟨M,hm,hp⟩ := ha
  obtain ⟨K,hK,hA⟩ := rank_purification a.cost (Fin d) (Fin r)
  let N := fun i => pull K (M i)
  let b : Ticket (DensityMatrix d) :=
    ⟨a.size,a.cost,a.read,fun u i => (N i * power a.cost u.mat).trace.re⟩
  refine ⟨b,⟨N,pull_povm K hK hm,fun _ _ => rfl⟩,⟨h.1,?_⟩,rfl⟩
  intro u hu
  obtain ⟨X,hX,hout⟩ := hA u.mat u.posSemidef (by simpa using hu)
  let p := fun g i => response (Hist a.cost (Fin d)) (M i) (sample a.cost X g)
  have hmean (i) : b.pmf u i = ∫ g, p g i ∂uniform (Fin r) := by
    change (pull K (M i)*power a.cost u.mat).trace.re = _
    rw [pull_prob,hout]
    exact (response_average X (M i)).2.symm
  simp_rw [hmean]
  apply average_good _ p (fun i => (response_average X (M i)).1)
    (fun i => q⁻¹ < |a.read i-entropy u|)
  intro g
  let Y := X*(g⁻¹).val
  have hy : Y*Yᴴ = u.mat := by
    rw [show Y=X*(g⁻¹).val by rfl,conjTranspose_mul,← star_eq_conjTranspose,
      Matrix.mul_assoc,← Matrix.mul_assoc (g⁻¹).val,(g⁻¹).property.2,Matrix.one_mul,hX]
  let v := other Y (by rw [hy,u.trace_one])
  have hsub (i) : p g i = a.pmf v i := by
    rw [hp]
    change ((M i ⊗ₖ (1:Op (Hist a.cost (Fin d)))) * Recovery.pure (power a.cost Y)).trace.re = _
    rw [overlap,other_power]
    rfl
  have he : entropy u = entropy v := entropy_equal u v Y hy rfl
  simp_rw [hsub,he]
  exact h.2 v (Matrix.rank_le_card_width _ |>.trans_eq (Fintype.card_fin _))

theorem transfer (d : ℕ) (hr : 0 < r) (s : Source (.copies : Access r) r price) :
    Nonempty (Source (.copies : Access d) r price) := by
  have h (q : ℝ) : ∃ b : Ticket (DensityMatrix d),
      1 < q → Samples b ∧ Good id r price q b := by
    by_cases hq : 1 < q
    · obtain ⟨b,hb,h',_⟩ := extend_trial d hr (s.call q) (s.physical q hq) (s.works q hq)
      exact ⟨b, fun _ => ⟨hb,h'⟩⟩
    exact ⟨⟨1,0,fun _ => 0,fun _ _ => 1⟩, fun h => (hq h).elim⟩
  choose b hb using h
  exact ⟨⟨b,fun q hq => (hb q hq).1,fun q hq => (hb q hq).2⟩⟩
end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Transfer
