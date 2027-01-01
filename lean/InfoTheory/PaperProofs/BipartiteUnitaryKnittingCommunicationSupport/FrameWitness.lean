import InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunicationSupport.GapAlgebra
import InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunicationSupport.TargetFrame
import InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunicationSupport.CyclicGram

/-! Linear witnesses for strict multicopy separation. -/
open scoped Matrix ComplexOrder
namespace InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunication

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Nonempty α] [Nonempty β]

private noncomputable def compressed (V : α → Matrix β β ℂ) (M : ChoiSpace α β) (i j : α) :=
  (frameB V)ᴴ * M.submatrix (fun a => ((i,i),a)) (fun b => ((j,j),b)) * frameB V

private noncomputable def test (V : α → Matrix β β ℂ) (k : ℝ) (M : ChoiSpace α β) : ℝ :=
  (1+k)*2*(∑ i, ∑ j, compressed V M i j i j).re -
      k*(∑ i, (compressed V M i i).trace).re

private lemma sub_sum {ι γ δ : Type*} [Fintype ι] (M : ι → Matrix γ γ ℂ) (f g : δ → γ) :
    (∑ i, M i).submatrix f g = ∑ i, (M i).submatrix f g := by
  ext i j; simp [Matrix.sum_apply]

private lemma test_sum {ι : Type*} [Fintype ι] (V : α → Matrix β β ℂ) (k : ℝ)
    (M : ι → ChoiSpace α β) :
    test V k (∑ i, M i) = ∑ i, test V k (M i) := by
  have h : ∀ i j, compressed V (∑ a, M a) i j = ∑ a, compressed V (M a) i j := by
    intro i j
    unfold compressed
    rw [sub_sum,Matrix.mul_sum,Matrix.sum_mul]
  unfold test
  simp only [h,Matrix.sum_apply,Matrix.trace_sum]
  conv_lhs => arg 1; arg 2; arg 1; arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm,Finset.sum_comm (f := fun i a => (compressed V (M a) i i).trace)]
  simp only [Complex.re_sum,Finset.mul_sum,Finset.sum_sub_distrib]

private lemma test_smul (V : α → Matrix β β ℂ) (k a : ℝ) (M : ChoiSpace α β) :
    test V k ((a:ℂ) • M) = a * test V k M := by
  simp only [test,compressed,Matrix.submatrix_smul,Pi.smul_apply,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.smul_apply,Matrix.trace_smul,smul_eq_mul,← Finset.mul_sum,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

private def cutA (X : Matrix (α × α) (α × α) ℂ) : Matrix α α ℂ :=
  X.submatrix (fun i => (i,i)) (fun i => (i,i))

private noncomputable def cutB (V : α → Matrix β β ℂ) (Y : Matrix (β × β) (β × β) ℂ) :=
  (frameB V)ᴴ * Y * frameB V

private lemma test_kron (V : α → Matrix β β ℂ) (k : ℝ) (X : Matrix (α × α) (α × α) ℂ)
    (Y : Matrix (β × β) (β × β) ℂ) :
    test V k (kron X Y) = (1+k)*2*((cutA X)ᵀ * cutB V Y).trace.re -
      k*((cutA X).trace * (cutB V Y).trace).re := by
  have h : ∀ i j, compressed V (kron X Y) i j = cutA X i j • cutB V Y := by
    intro i j
    unfold compressed cutB
    rw [← Matrix.smul_mul,← Matrix.mul_smul]
    rfl
  have h1 : (∑ i, ∑ j, compressed V (kron X Y) i j i j) =
      ((cutA X)ᵀ * cutB V Y).trace := by
    simp only [h,Matrix.smul_apply,smul_eq_mul,Matrix.trace,Matrix.diag,
      Matrix.mul_apply,Matrix.transpose_apply]
    rw [Finset.sum_comm]
  rw [test,h1]
  simp only [h,Matrix.trace_smul,smul_eq_mul,← Finset.sum_mul]
  rfl

private lemma test_target {V : α → Matrix β β ℂ} (ho : orthTargets V) (k : ℝ) :
    test V k (choiMat (controlledUnitary ctrlProjector V)) =
      (1+k)*2*(Fintype.card α : ℝ)^2 - k*(Fintype.card α : ℝ) := by
  let J := choiMat (controlledUnitary ctrlProjector V)
  have hv : ∀ i a, choiVec (controlledUnitary ctrlProjector V) ((i,i),a) = colB V a i := by
    intro i a
    simp [controlledUnitary,ctrlProjector,Matrix.sum_apply,choiVec,kron,ite_mul,colB,krausVec]
  have h : ∀ i j, compressed V J i j = Matrix.single i j (1:ℂ) := by
    intro i j
    have h1 : J.submatrix (fun a => ((i,i),a)) (fun b => ((j,j),b)) =
        colB V * Matrix.single i j (1:ℂ) * (colB V)ᴴ := by
      ext a b
      simp [J,choiMat,ketbra,vecOuter,hv,Matrix.mul_apply,Matrix.single_apply,ite_and]
    have h2 : (colB V)ᴴ * frameB V = 1 := by
      simpa using congrArg Matrix.conjTranspose (frameB_dual ho)
    unfold compressed; rw [h1,← Matrix.mul_assoc,← Matrix.mul_assoc,frameB_dual ho,Matrix.one_mul,
      Matrix.mul_assoc,h2,Matrix.mul_one]
  change test V k J = _
  simp [test,h]; ring_nf <;> simp

private lemma trace_real {X : Matrix α α ℂ} (hx : X.PosSemidef) :
    X.trace.im = 0 := by
  have h := congrArg Matrix.trace hx.isHermitian.eq
  rw [Matrix.trace_conjTranspose] at h
  have h1 := congrArg Complex.im h
  simp at h1
  linarith

private lemma test_kron_bound (V : α → Matrix β β ℂ) {k : ℝ} (hk : 0 ≤ k)
    {X : Matrix (α × α) (α × α) ℂ} (hx : X.PosSemidef)
    {Y : Matrix (β × β) (β × β) ℂ} (hy : Y.PosSemidef) :
    |test V k (kron X Y)| ≤ 2*((cutA X)ᵀ * cutB V Y).trace.re +
      k*(cutA X).trace.re * (cutB V Y).trace.re := by
  have ha : (cutA X).PosSemidef := hx.submatrix _
  have hb : (cutB V Y).PosSemidef := hy.conjTranspose_mul_mul_same _
  rw [test_kron,Complex.mul_re,trace_real ha,zero_mul,sub_zero]
  obtain ⟨h0,h1⟩ := gram_range ha hb
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

private lemma unsigned_bound (V : α → Matrix β β ℂ) {k : ℝ} (hk : 0 ≤ k)
    {M : ChoiSpace α β} (hm : IsSignedLO M) :
    ∃ (X : Matrix (α × α) (α × α) ℂ) (Y : Matrix (β × β) (β × β) ℂ),
      X.PosSemidef ∧ partialTraceOut X = 1 ∧ Y.PosSemidef ∧ partialTraceOut Y = 1 ∧
      |test V k M| ≤ 2*((cutA X)ᵀ * cutB V Y).trace.re +
        k*(cutA X).trace.re * (cutB V Y).trace.re := by
  obtain ⟨m,n,X,Y,c,hx,ht,hy,hu,hc,rfl⟩ := hm
  refine ⟨_,_,posSemidef_sum _ _ (fun i _ => hx i),ht,posSemidef_sum _ _ (fun i _ => hy i),hu,?_⟩
  simp only [test_sum,test_smul]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  have ha : cutA (∑ i, X i) = ∑ i, cutA (X i) := sub_sum _ _ _
  have hb : cutB V (∑ i, Y i) = ∑ i, cutB V (Y i) := by
    unfold cutB; rw [Matrix.mul_sum,Matrix.sum_mul]
  rw [ha,hb,Matrix.transpose_sum,Matrix.sum_mul,Matrix.trace_sum,Matrix.trace_sum,
    Complex.re_sum,Complex.re_sum,Finset.mul_sum,Finset.mul_sum,Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Matrix.mul_sum,Matrix.trace_sum,Matrix.trace_sum,Complex.re_sum,Complex.re_sum,
    Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hc i j)).trans (test_kron_bound V hk (hx i) (hy j))


private lemma test_cost {V : α → Matrix β β ℂ} (ho : orthTargets V)
    (σ : Equiv.Perm α) {L q : ℝ} (hL : 0 < L) (hq : 0 < q)
    (hs : ∀ i, Selector V i (σ i) L)
    (k : ℝ) (hk : 0 ≤ k)
    (he : k = (Fintype.card α : ℝ)*L*(1+q)-1-(Fintype.card α : ℝ)*L/q)
    {M : ChoiSpace α β} (hm : IsSignedLO M) :
    |test V k M| ≤ (Fintype.card α : ℝ)*((Fintype.card α : ℝ)*L*(1+q)) := by
  obtain ⟨X,Y,hx,ht,hy,hu,h⟩ := unsigned_bound V hk hm
  have ha : (cutA X).PosSemidef := hx.submatrix _
  have hb : (cutB V Y).PosSemidef := hy.conjTranspose_mul_mul_same _
  have hd : ∀ i, (cutA X i i).re ≤ 1 := by
    intro i
    have ht' := congrArg Complex.re (congr_fun (congr_fun ht i) i)
    simp only [partialTraceOut,Matrix.of_apply,Complex.re_sum,Matrix.one_apply_eq,Complex.one_re] at ht'
    rw [← ht']
    exact Finset.single_le_sum (fun j _ => (Complex.le_def.mp
      (hx.diag_nonneg (i := (i,j)))).1) (Finset.mem_univ i)
  have htr : (cutA X).trace.re ≤ (Fintype.card α : ℝ) := by
    simp only [Matrix.trace,Matrix.diag,Complex.re_sum]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hd i)
  have h0 := cyclic_gram σ ha hb hd (fun i => target_leakage ho hL hq (hs i) hy hu)
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htr hk)
    (trace_posSemidef_nonneg hb)
  apply h.trans
  apply (add_le_add h0 h1).trans
  rw [he]; apply le_of_eq; unfold cutB; ring

lemma test_lower {V : α → Matrix β β ℂ} (ho : orthTargets V)
    (σ : Equiv.Perm α) {L : ℝ} (hL : 1 ≤ L)
    (hs : ∀ i, Selector V i (σ i) L)
    (hr : 2 ≤ Fintype.card α) (hv : ∀ i, IsUnitary (V i)) :
    let r := (Fintype.card α : ℝ)
    2*r-1 + gapSq (2*r-1) (r*L) ≤ gammaLO (controlledUnitary ctrlProjector V) := by
  let r := (Fintype.card α : ℝ)
  let H := r*L
  let m := 2*r-1
  have hr' : 2 ≤ r := by unfold r; exact_mod_cast hr
  have hH : 2 ≤ H := by unfold H; nlinarith
  have hm : 3 ≤ m := by unfold m; linarith
  have hL' : 0 < L := by linarith
  obtain ⟨q,hq,hk,hg⟩ := gap_parameters hm hH
  let k := H*(1+q)-1-H/q
  let t := r*(H*(1+q))
  have ht : 0 < t := by
    unfold t
    have hHp : 0 < H := by linarith
    have hrp : 0 < r := by linarith
    positivity
  have h1 : (1+k)*2*r^2 - k*r = t * (m + gapSq m H) := by
    unfold k t
    have h2 := congrArg (fun x : ℝ => r * x) hg
    unfold m at *
    simp only [div_eq_mul_inv] at h2 ⊢
    linarith
  obtain ⟨l,a,M,hA,hJ⟩ := exists_lo_decomp_of_controlled ctrlProjector V ctrl_system.1 hv
  apply le_csInf
  · exact ⟨_,l,a,M,hA,hJ,rfl⟩
  rintro _ ⟨l',b,N,hN,he,rfl⟩
  have h3 := congrArg (test V k) he
  rw [test_target ho,test_sum] at h3
  apply le_of_mul_le_mul_left _ ht
  rw [← h1, h3,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [test_smul]
  apply (le_abs_self _).trans
  rw [abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (test_cost ho σ hL' hq hs k hk rfl (hN i)) (abs_nonneg _)

end InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunication
