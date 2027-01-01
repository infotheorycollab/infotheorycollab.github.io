import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.Transfer

/-! Simultaneous realization of the independent entropy trials. -/
noncomputable section
open Matrix Finset Real InfoTheory
open scoped Matrix MatrixOrder ComplexOrder Kronecker
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Product
open Recovery Batch
variable {I : Type} [Fintype I] [DecidableEq I] {H : I → Type} [∀ i, Fintype (H i)]
  [∀ i, DecidableEq (H i)] {Y : I → Type} [∀ i, Fintype (Y i)]

def tensor (f : ∀ i, Op (H i)) : Op (∀ i, H i) :=
  Matrix.of fun j k => ∏ i, f i (j i) (k i)

lemma tensor_mul (f g : ∀ i, Op (H i)) :
    tensor f*tensor g=tensor (fun i => f i*g i) := by
  ext x y
  simp only [tensor,Matrix.of_apply,Matrix.mul_apply,Fintype.prod_sum,Finset.prod_mul_distrib]

lemma tensor_adjoint (f : ∀ i, Op (H i)) :
    (tensor f)ᴴ=tensor (fun i => (f i)ᴴ) := by
  ext x y
  simp [tensor]

lemma tensor_pos {f : ∀ i, Op (H i)} (hf : ∀ i, (f i).PosSemidef) :
    (tensor f).PosSemidef := by
  let g := fun i => CFC.sqrt (f i)
  have he : (tensor g)ᴴ*tensor g = tensor f := by
    rw [tensor_adjoint,tensor_mul]
    congr 1
    funext i
    rw [← star_eq_conjTranspose,(CFC.sqrt_nonneg _).isSelfAdjoint.star_eq]
    exact CFC.sqrt_mul_sqrt_self _ (hf i).nonneg
  rw [← he]
  exact Matrix.posSemidef_conjTranspose_mul_self _

lemma tensor_trace (f : ∀ i, Op (H i)) : (tensor f).trace = ∏ i, (f i).trace := by
  simp only [tensor,trace,diag_apply,of_apply,Fintype.prod_sum]

lemma tensor_one : tensor (fun i => (1:Op (H i))) = 1 := by
  ext x y
  by_cases he : x=y
  · subst y; simp [tensor]
  rw [Matrix.one_apply,if_neg he]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  exact prod_eq_zero (mem_univ i) (by simp [hi])

def measure (M : ∀ i, Y i → Op (H i)) (y : ∀ i, Y i) := tensor (fun i => M i (y i))

lemma measure_complete (M : ∀ i, Y i → Op (H i)) (h : ∀ i, ∑ y, M i y=1) :
    ∑ y, measure M y = 1 := by
  have he : ∑ y, measure M y = tensor (fun i => ∑ y, M i y) := by
    ext a b
    simp only [measure,tensor,Matrix.sum_apply,Matrix.of_apply,Fintype.prod_sum]
  rw [he]
  simp_rw [h]
  exact tensor_one

lemma trace_prob {V : Type} [Fintype V] [DecidableEq V] {M T : Op V}
    (hm : M.PosSemidef) (ht : T.PosSemidef) :
    ((M*T).trace.re:ℂ)=(M*T).trace := by
  have he : star ((M*T).trace)=(M*T).trace := by
    rw [← Matrix.trace_conjTranspose,conjTranspose_mul,hm.isHermitian.eq,ht.isHermitian.eq,
      Matrix.trace_mul_comm]
  exact Complex.conj_eq_iff_re.mp he

lemma measure_eval (M : ∀ i, Y i → Op (H i)) (T : ∀ i, Op (H i))
    (hm : ∀ i y, (M i y).PosSemidef) (ht : ∀ i, (T i).PosSemidef) (y : ∀ i, Y i) :
    (measure M y*tensor T).trace.re = ∏ i, (M i (y i)*T i).trace.re := by
  rw [measure,tensor_mul,tensor_trace]
  have h (i) := trace_prob (hm i (y i)) (ht i)
  have h' : (∏ i, (M i (y i)*T i).trace.re : ℝ) =
      (∏ i, (M i (y i)*T i).trace).re := by
    rw [← Complex.ofReal_re (∏ i, (M i (y i)*T i).trace.re),Complex.ofReal_prod]
    simp_rw [h]
  exact h'.symm

variable {n k d r : ℕ} {L ε : ℝ} {price : ℝ → ℝ}

abbrev Issued (n d : ℕ) := Index n → Ticket (DensityMatrix d)
abbrev Pair (a : Ticket (DensityMatrix d)) := Hist a.cost (Fin d × Fin d)
abbrev Register (k : ℕ) (a : Issued n d) := ∀ i, Fin (2*k+1) → Pair (a i)

def input (k : ℕ) (a : Issued n d) (u v : DensityMatrix d) : Op (Register k a) :=
  tensor (fun i => tensor (fun _ : Fin (2*k+1) => power (a i).cost (u.mat ⊗ₖ v.mat)))

lemma power_pos {V : Type} [Fintype V] [DecidableEq V] {T : Op V} (ht : T.PosSemidef)
    (m : ℕ) : (power m T).PosSemidef :=
  tensor_pos (H:=fun _ : Fin m => V) (f:=fun _ => T) (fun _ => ht)

lemma product_measurement (a : Issued n d) (x : DensityMatrix d → DensityMatrix d → Index n → DensityMatrix d)
    (M : ∀ i, Fin (a i).size → Op (Pair (a i)))
    (hm : ∀ i, POVM (M i)) (k : ℕ)
    (h : ∀ i (u v : DensityMatrix d) j,
      (a i).pmf (x u v i) j = (M i j * power (a i).cost (u.mat ⊗ₖ v.mat)).trace.re) :
    ∃ N : Data k a → Op (Register k a), (∀ y, (N y).PosSemidef) ∧ ∑ y, N y = 1 ∧
      ∀ u v y, joint a (x u v) y = (N y * input k a u v).trace.re := by
  let B := fun i => measure (Y:=fun _ : Fin (2*k+1) => Fin (a i).size)
    (H:=fun _ => Pair (a i)) (fun _ => M i)
  have hb (i) (y) : (B i y).PosSemidef := tensor_pos (fun j => (hm i).1 (y j))
  refine ⟨measure B,fun y => tensor_pos (fun i => hb i (y i)),?_,?_⟩
  · apply measure_complete
    intro i
    exact measure_complete _ (fun _ => (hm i).2)
  intro u v y
  have hp (i) := power_pos (u.posSemidef.kronecker v.posSemidef) (a i).cost
  rw [input,measure_eval _ _ hb (fun i => tensor_pos (fun _ => hp i))]
  apply prod_congr rfl
  intro i _
  unfold B
  rw [measure_eval _ _ (fun _ => (hm i).1) (fun _ => hp i)]
  exact prod_congr rfl fun j _ => h i u v _

lemma batch_measurement (s : Source (.copies : Access d) r price)
    (hn : 0 < n) (hl : 1 ≤ L) (he : 0 < ε) (he' : ε < 1) (k : ℕ) :
    let a := jobs n L ε s
    ∃ N : Data k a → Op (Register k a), (∀ y, (N y).PosSemidef) ∧ ∑ y, N y = 1 ∧
      ∀ u v y, joint a (fun i => path u v (atTime L i)) y =
        (N y * input k a u v).trace.re := by
  intro a
  have h (i : Index n) := compiled_measurement s
    (admissible hn hl he he' i).2 (admissible hn hl he he' i).1
  choose M hm heq using h
  exact product_measurement a (fun u v i => path u v (atTime L i)) M hm k heq


abbrev Wires (k : ℕ) (a : Issued n d) :=
  Σ i, Fin (2*k+1) × Fin (a i).cost

lemma billed_wires (k : ℕ) (a : Issued n d) :
    Fintype.card (Wires k a) = amount k a := by
  simp only [Wires,amount,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin,Finset.mul_sum]

def number (k : ℕ) (a : Issued n d) : Wires k a ≃ Fin (amount k a) :=
  Fintype.equivFinOfCardEq (billed_wires k a)

def bundle (k : ℕ) (a : Issued n d) :
    (Wires k a → Fin d × Fin d) ≃ Register k a where
  toFun x i j k := x ⟨i,j,k⟩
  invFun x i := x i.1 i.2.1 i.2.2
  left_inv _ := rfl
  right_inv _ := rfl

def relabel (k : ℕ) (a : Issued n d) :
    Hist (amount k a) (Fin d × Fin d) ≃ Register k a :=
  ((number k a).symm.arrowCongr (Equiv.refl _)).trans (bundle k a)

lemma relabel_input (k : ℕ) (a : Issued n d) (u v : DensityMatrix d) :
    (input k a u v).submatrix (relabel k a) (relabel k a) =
      power (amount k a) (u.mat ⊗ₖ v.mat) := by
  ext x y
  have he := Equiv.prod_comp (number k a)
    (fun i => (u.mat ⊗ₖ v.mat) (x i) (y i))
  rw [Fintype.prod_sigma] at he
  simp_rw [Fintype.prod_prod_type] at he
  exact he

def Meets (d r b : ℕ) (κ ε : ℝ) : Prop :=
  ∃ (Y : Type) (fy : Fintype Y) (M : Y → Op (Hist b (Fin d × Fin d))) (read : Y → ℝ),
    (∀ y, (M y).PosSemidef) ∧ ∑ y, M y = 1 ∧
    ∀ u v : DensityMatrix d, u.mat ≤ (κ:ℂ) • v.mat → v.mat.rank ≤ r →
      3/4 ≤ ∑ y, if |read y - entropyD u v| ≤ ε then
        (M y * power b (u.mat ⊗ₖ v.mat)).trace.re else 0

theorem on_copies (d : ℕ) (hr : 0 < r) (s : Source (.copies : Access r) r price)
    {κ : ℝ} (hk : 1 < κ) (he : 0 < ε) (he' : ε < 1) (he'' : ε < log κ/2)
    (hn : n = Lobatto.order (min (κ-1) 1) ε) (hl : L = max 1 (κ-1)) :
    ∃ (b : ℕ), Meets d r b κ ε ∧
      (b:ℝ) ≤ (2*(boost n:ℝ)+1)*Lobatto.bill n L ε price := by
  obtain ⟨z⟩ := Transfer.transfer d hr s
  have hm : ε < min (κ-1) 1 :=
    lt_min (by linarith [log_le_sub_one_of_pos (zero_lt_one.trans hk)]) he'
  have hn' : 0 < n := by rw [hn]; exact (Lobatto.order_bounds he hm).1
  have hl' : 1 ≤ L := hl ▸ le_max_left _ _
  let k := boost n
  let a : Issued n d := jobs n L ε z
  obtain ⟨N,hp,hN,heq⟩ := batch_measurement z hn' hl' he he' k
  let e := relabel k a
  let M := fun y => (N y).submatrix e e
  let read := fun y : Data k a => readout L (fun i => med (a i) (y i))
  refine ⟨amount k a,⟨Data k a,inferInstance,M,read,
    fun y => (hp y).submatrix _,?_,?_⟩,charged z hn' hl' he he' _⟩
  · have h : ∑ y, M y = (∑ y, N y).submatrix e e := by
      ext
      simp [Matrix.sum_apply,M]
    rw [h,hN,Matrix.submatrix_one_equiv]
  intro u v hu hv
  have ht (y : Data k a) : (M y * power (amount k a) (u.mat ⊗ₖ v.mat)).trace.re =
      joint a (fun i => path u v (atTime L i)) y := by
    refine Eq.trans ?_ (heq u v y).symm
    rw [← relabel_input]
    unfold M e
    rw [Matrix.submatrix_mul_equiv]
    exact congrArg Complex.re (Equiv.sum_comp (relabel k a)
      (fun i => (N y * input k a u v) i i))
  simp_rw [ht]
  exact copy_success u v z hk hu hv he he' he'' hn hl

end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Product
