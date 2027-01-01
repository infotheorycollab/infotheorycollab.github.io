import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.Program

/-! The averaged controlled-query simulator. Estimates hold simultaneously
for all effects on the output and for all initial workspace states. -/
noncomputable section
open Matrix Finset MeasureTheory
open scoped Matrix MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Simulate
open Fresh Program Observation
open Recovery (Op power Hist GroupE uniform)
attribute [local instance] Recovery.compact_unitaries Recovery.group_measurable Recovery.group_borel
variable {D E H A : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
  [Fintype H] [DecidableEq H] [Fintype A] [DecidableEq A] {m Q b : ℕ}

abbrev Aux (D E : Type) := D × E × Bool
abbrev Work (A D E : Type) := Op (A × Aux D E)

def read (W : Op (Pool m A H)) (M T : Op (A × H)) : Op (Hist m H) →ₗ[ℝ] ℝ where
  toFun := observe W M T
  map_add' X Y := by
    simp [observe,kronecker_add,Matrix.mul_add,Matrix.trace_add]
  map_smul' r X := by
    rw [RingHom.id_apply,observe,observe,kronecker_smul,Matrix.mul_smul,trace_smul]
    simp

def avg (m : ℕ) (f : ℕ → ℝ) := (m+1:ℝ)⁻¹ * ∑ k ∈ range (m+1), f k
lemma avg_diff {f g : ℕ → ℝ} {δ : ℝ} (m : ℕ) (h : ∀ k, |f k-g k| ≤ δ) :
    |avg m f-avg m g| ≤ δ := by
  rw [avg,avg,← mul_sub,← sum_sub_distrib,abs_mul,abs_of_pos (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum (fun k _ => h k))) (by positivity : 0 ≤ ((m:ℝ)+1)⁻¹)).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ,inv_mul_cancel_left₀ (by positivity)]

lemma avg_observe (W : Op (Pool m A (Aux D E))) (M T : Work A D E)
    (d : D) (e : E) (z : ℂ) (X : Matrix D E ℂ) :
    read W M T (averaged m d e z X) =
      avg m (fun k => observe W M T (power m (Observation.pure (vector d e X (z^k))))) := by
  have h (S : Op (Hist m (Aux D E))) :
      (((m+1:ℕ):ℂ)⁻¹) • S = ((m+1:ℝ)⁻¹) • S := by
    ext
    simp
  rw [averaged,h,map_smul,map_sum]
  rfl

lemma root_unit {z : ℂ} (hz : IsPrimitiveRoot z (m+1)) (k : ℕ) :
    star (z^k) * (z^k) = 1 := by
  rw [Complex.star_def,← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,norm_pow,
    hz.norm'_eq_one (by omega),one_pow,one_pow,Complex.ofReal_one]

lemma continuous_uses {Y : Op H → Op (A × H)} (hy : Uses A H Q Y) : Continuous Y := by
  induction hy with
  | start => exact continuous_const
  | gate G h _ ih => exact continuous_const.mul ih
  | query T h _ ih =>
    have ht : Continuous fun P : Op H => T ⊗ₖ P := by
      apply continuous_matrix
      intro i j
      exact continuous_const.mul (continuous_id.matrix_elem i.2 j.2)
    exact (continuous_const.sub (continuous_const.mul ht)).mul ih

variable [Nonempty E]
def ideal (m : ℕ) (d : D) (e : E) (z : ℂ) (X : Matrix D E ℂ)
    (Y : Op (Aux D E) → Work A D E) (M T : Work A D E) (g : GroupE E) :=
  avg m (fun k => direct (Y (Observation.pure (vector d e (rotate X g) (z^k)))) M T)

lemma ideal_int (m : ℕ) (d : D) (e : E) (z : ℂ) (X : Matrix D E ℂ)
    {Y : Op (Aux D E) → Work A D E} (hy : Uses A (Aux D E) Q Y)
    (M T : Work A D E) :
    Integrable (ideal m d e z X Y M T) (uniform E) := by
  apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
  have hc : Continuous (rotate X) :=
    continuous_const.matrix_mul (continuous_subtype_val.comp continuous_inv)
  have hv (k : ℕ) : Continuous fun g => Observation.pure (vector d e (rotate X g) (z^k)) := by
    have h (i : Aux D E) : Continuous fun g => vector d e (rotate X g) (z^k) i := by
      apply continuous_const.mul
      apply continuous_const.sub
      simp only [Padding.pad,flat]
      split
      · exact continuous_const.mul (hc.matrix_elem _ _)
      exact continuous_const
    apply continuous_matrix
    intro i j
    exact (h i).mul (h j).star
  let r := fun (k : ℕ) g => direct (Y (Observation.pure (vector d e (rotate X g) (z^k)))) M T
  refine continuous_const.mul (continuous_finsetSum (range (m+1)) (f:=r) (fun k _ => ?_))
  have h := (continuous_uses hy).comp (hv k)
  have hm := (((h.star.mul (continuous_const (y:=M))).mul h).mul (continuous_const (y:=T)))
  exact Complex.continuous_re.comp hm.matrix_trace


lemma averaged_error (m : ℕ) (d : D) (e : E) {z : ℂ} (hz : IsPrimitiveRoot z (m+1))
    {X : Matrix D E ℂ} (ht : (X*Xᴴ).trace=1)
    {Y : Op (Aux D E) → Work A D E} (hy : Uses A (Aux D E) Q Y)
    (W : Op (Pool m A (Aux D E))) (M T : Work A D E) (δ : ℝ)
    (h : ∀ v, star v ⬝ᵥ v=1 →
      |observe W M T (power m (Observation.pure v))-direct (Y (Observation.pure v)) M T| ≤ δ) :
    |observe W M T (∫ g, averaged m d e z (rotate X g) ∂uniform E) -
       ∫ g, ideal m d e z X Y M T g ∂uniform E| ≤ δ := by
  let f := fun g => averaged m d e z (rotate X g)
  let l := (read W M T).toContinuousLinearMap
  have hi : Integrable f (uniform E) := (common_phase m d e hz X).1
  have hi' := ideal_int m d e z X hy M T
  have he : (∫ g, l (f g) ∂uniform E) = observe W M T (∫ g, f g ∂uniform E) :=
    l.integral_comp_comm hi
  change |observe W M T (∫ g, f g ∂uniform E) - _| ≤ δ
  rw [← he,← integral_sub (l.integrable_comp hi) hi',← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  have hpoint (g : GroupE E) : ‖l (f g)-ideal m d e z X Y M T g‖ ≤ δ := by
    rw [Real.norm_eq_abs]
    change |read W M T (averaged m d e z (rotate X g))-ideal _ _ _ _ _ _ _ _ _| ≤ δ
    rw [avg_observe,ideal]
    exact avg_diff _ (fun k => h _ (vector_norm _ _ (show (rotate X g*(rotate X g)ᴴ).trace=1 by rw [rotation,ht]) (root_unit hz k)))
  apply (integral_mono ((l.integrable_comp hi).sub hi').norm (integrable_const δ) hpoint).trans_eq
  simp

def validReflection (d : D) (e : E) (ρ : Op D) (P : Op (Aux D E)) :=
  let G := 1-2*P
  G ∈ unitary _ ∧ star G=G ∧ Padding.marginal (G.col (d,e,false))=ρ

variable [Nonempty D] [Nonempty A]

theorem coherent (d : D) (e : E) (hb : 0 < b)
    {Y : Op (Aux D E) → Work A D E} (hy : Uses A (Aux D E) Q Y) :
    let m := Q*b
    ∃ (K : ∀ j, Operators m j D E) (W : Op (Pool m A (Aux D E))) (z : ℂ),
      W ∈ unitary _ ∧ IsPrimitiveRoot z (m+1) ∧
      (∀ j, (∑ i, (K j i)ᴴ*K j i)=(Program.prob m j:ℂ) • 1) ∧
      ∀ ρ : Op D, ρ.PosSemidef → ρ.rank ≤ Fintype.card E → ρ.trace=1 →
      ∃ X : Matrix D E ℂ, X*Xᴴ=ρ ∧
        (∀ (g : GroupE E) (k : ℕ), validReflection d e ρ
          (Observation.pure (vector d e (rotate X g) (z^k)))) ∧
        ∀ M T : Work A D E, 0 ≤ M → M ≤ 1 → T.PosSemidef → T.trace=1 →
          |observe W M T (output K ρ) -
            ∫ g, ideal m d e z X Y M T g ∂uniform E| ≤ 4*Real.pi^2*Q/b := by
  intro m
  obtain ⟨K,hK,hout⟩ := prepare m d e
  obtain ⟨W,hW,h⟩ := single_oracle hb hy
  have hz := Complex.isPrimitiveRoot_exp (m+1) (by omega)
  refine ⟨K,W,_,hW,hz,hK,?_⟩
  intro ρ hp hr ht
  obtain ⟨X,hX⟩ := Recovery.rank_factor E hp hr
  refine ⟨X,hX,?_,?_⟩
  · intro g k
    have hrot := (rotation X g).trans hX
    rw [← hrot]
    exact valid d e (by rw [hrot,ht]) (root_unit hz k)
  intro M T he he' hx ht'
  rw [← hX,hout X hz]
  exact averaged_error m d e hz (by rw [hX,ht]) hy W M T _
    (fun v hv => h v hv M T he he' hx ht')

lemma normalized {j : ℕ} (hj : j ≤ m)
    {K : Operators m j D E} (hk : (∑ i, (K i)ᴴ*K i)=(Program.prob m j:ℂ) • 1) :
    0 < Program.prob m j ∧ ∃ L : Operators m j D E, (∑ i, (L i)ᴴ*L i)=1 ∧
      ∀ ρ : Op D, (Program.prob m j:ℂ) • (∑ i, L i * power j ρ * (L i)ᴴ) =
        ∑ i, K i * power j ρ * (K i)ᴴ := by
  have hp : 0 < Program.prob m j := by
    have := Nat.choose_pos hj
    unfold Program.prob
    positivity
  let c := (Real.sqrt (Program.prob m j):ℂ)⁻¹
  have hs : star c=c := by simp [c]
  have h : c*c=(Program.prob m j:ℂ)⁻¹ := by
    unfold c
    rw [← mul_inv,← Complex.ofReal_mul,Real.mul_self_sqrt hp.le]
  have hn : (Program.prob m j:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  refine ⟨hp,fun i => c • K i,?_,?_⟩
  · simp_rw [conjTranspose_smul,hs,Matrix.smul_mul,Matrix.mul_smul,smul_smul,h,
      ← Finset.smul_sum,hk,smul_smul,inv_mul_cancel₀ hn,one_smul]
  intro ρ
  simp_rw [conjTranspose_smul,hs,Matrix.smul_mul,Matrix.mul_smul,smul_smul,h,
    ← Finset.smul_sum,smul_smul,mul_inv_cancel₀ hn,one_smul]

theorem charge (Q : ℕ) {δ : ℝ} (hd : 0 < δ) (h1 : δ ≤ 1) :
    ∃ b : ℕ, 0 < b ∧ 4*Real.pi^2*Q/b ≤ δ ∧
      (↑(Q*b) : ℝ) ≤ (4*Real.pi^2+1)*Q^2/δ := by
  let x := 4*Real.pi^2*Q/δ
  let b := ⌊x⌋₊+1
  have hx : 0 ≤ x := by unfold x; positivity
  have hb : 0 < b := Nat.succ_pos _
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  refine ⟨b,hb,(div_le_iff₀ hb').2 ?_,?_⟩
  · rw [mul_comm δ,← div_le_iff₀ hd]
    exact (Nat.lt_floor_add_one x).le.trans_eq (by simp [b])
  rw [Nat.cast_mul]
  by_cases hq : Q=0
  · simp [hq]
  have hq' : (1:ℝ) ≤ Q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hq
  have ht : (b:ℝ) ≤ x + Q := by
    simp only [b,Nat.cast_add,Nat.cast_one]
    exact add_le_add (Nat.floor_le hx) hq'
  apply (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg Q)).trans
  unfold x
  rw [le_div_iff₀ hd,mul_assoc (Q:ℝ) _ δ,add_mul _ _ δ,div_mul_cancel₀ _ hd.ne']
  nlinarith [mul_nonneg (sq_nonneg (Q:ℝ)) (sub_nonneg.mpr h1)]
end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Simulate
