import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.UniformInstance

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.IntegerPair
open VLSAInstance UniformInstance
open scoped BigOperators Matrix
set_option maxHeartbeats 3500000
noncomputable section
variable {F : Type} [Field F] {p : ℕ}

def A : Matrix (Fin 2) (Fin 5) F := !![1,2,1,-1,0;2,1,1,0,-1]
def B : Matrix (Fin 1) (Fin 5) F := !![-1,-1,1,0,0]
def U : Matrix (Fin 5) (Fin 3) F :=
  !![0,1,0;0,0,1;1,1,1;1,2,3;1,3,2]

lemma kernel (x : Fin 5 → F) (h : A.mulVec x = 0) :
    x = U.mulVec ![-x 0 - x 1 + x 2,x 0,x 1] := by
  have h1 := congrFun h 0
  have h2 := congrFun h 1
  norm_num [A,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] at h1 h2
  ext i; fin_cases i <;> norm_num [U,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
  · ring
  · linear_combination -h1
  · linear_combination -h2

variable [CharP F p]

include p in
lemma small_nonzero (hp : 7 ≤ p) (n : ℕ) (hl : 1 ≤ n) (hu : n < p) : (n:F) ≠ 0 :=
  fun hz => hu.not_ge (Nat.le_of_dvd hl ((CharP.cast_eq_zero_iff F p n).mp hz))

include p in
lemma minors (hp : 7 ≤ p) :
    (∀ i j : Fin 5, i ≠ j → (U i 1 * U j 2 - U i 2 * U j 1 : F) ≠ 0) ∧
    ∀ i j k : Fin 5, i ≠ j → i ≠ k → j ≠ k →
      (Matrix.of ![U i,U j,U k] : Matrix (Fin 3) (Fin 3) F).det ≠ 0 := by
  have h2 : (2:F) ≠ 0 := by simpa using small_nonzero (F := F) hp 2 (by decide) (by omega)
  have h3 : (3:F) ≠ 0 := by simpa using small_nonzero (F := F) hp 3 (by decide) (by omega)
  have h4 : (4:F) ≠ 0 := by simpa using small_nonzero (F := F) hp 4 (by decide) (by omega)
  have h5 : (5:F) ≠ 0 := by simpa using small_nonzero (F := F) hp 5 (by decide) (by omega)
  constructor
  · intro i j hij
    fin_cases i <;> fin_cases j <;> try contradiction
    all_goals norm_num [U] <;> ring_nf <;> simp_all
  · intro i j k hij hik hjk
    fin_cases i <;> fin_cases j <;> fin_cases k <;> try contradiction
    all_goals norm_num [U,Matrix.det_fin_three] <;> ring_nf <;> simp_all

include p in
lemma spark (hp : 7 ≤ p) : FullSpark (U (F := F)) ∧ FullSpark ((U (F := F)).submatrix id Fin.succ) := by
  obtain ⟨h2,h3⟩ := minors (F := F) hp
  constructor
  · intro e v hv
    have he : ((U (F := F)).submatrix e id) = Matrix.of ![U (e 0),U (e 1),U (e 2)] := by
      ext i j; fin_cases i <;> rfl
    have ht : ((U (F := F)).submatrix e id).det ≠ 0 := by
      rw [he]
      exact h3 _ _ _ (e.injective.ne (by decide)) (e.injective.ne (by decide)) (e.injective.ne (by decide))
    exact Matrix.eq_zero_of_mulVec_eq_zero ht (funext hv)
  · intro e v hv
    have ht : ((U (F := F)).submatrix e Fin.succ).det ≠ 0 := by
      rw [Matrix.det_fin_two]
      exact h2 _ _ (e.injective.ne (by decide : (0:Fin 2) ≠ 1))
    exact Matrix.eq_zero_of_mulVec_eq_zero ht (funext hv)

variable [Fintype F] [DecidableEq F]
include p in
theorem instance_exists (hp : 7 ≤ p) :
    ∃ inst : VLSAInstance F 2 1 5, ∃ H : AdaptedBasis inst 2,
    inst.F = A ∧ inst.G = B ∧ H.H1 = U.submatrix id (fun _ => 0) ∧
    H.H2 = U.submatrix id Fin.succ ∧
    Uniform inst.F 2 ∧ Uniform (stackMatrix inst.F inst.G) 3 := by
  obtain ⟨h1,h2⟩ := spark (F := F) hp
  have hF : Uniform (A (F := F)) 2 :=
    dual_uniform _ _ h1 (fun x hx => ⟨_,kernel x hx⟩) 2 (by decide)
  have hG : Uniform (stackMatrix (A (F := F)) B) 3 := by
    apply dual_uniform _ _ h2 _ 3 (by decide)
    intro x hx
    have hf : A.mulVec x = 0 := funext fun i => congrFun hx (Sum.inl i)
    have hg : B.mulVec x 0 = 0 := congrFun hx (Sum.inr 0)
    have hz : -x 0 - x 1 + x 2 = 0 := by
      norm_num [B,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] at hg
      linear_combination hg
    have he := kernel x hf
    rw [hz] at he
    refine ⟨![x 0,x 1],he.trans ?_⟩
    ext i; simp [Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
  have hn : ∀ i, ∃ j, (A j i : F) ≠ 0 := by
    intro i
    have h2' : (2:F) ≠ 0 := by simpa using small_nonzero (F := F) hp 2 (by decide) (by omega)
    refine ⟨if i = 4 then 1 else 0,?_⟩
    fin_cases i <;> norm_num [A,h2']
  let inst : VLSAInstance F 2 1 5 :=
    ⟨A,B,hn,hF.rank (by simp) (by decide),hG.rank (by simp) (by decide)⟩
  let H1 := (U (F := F)).submatrix id (fun _ : Fin 1 => (0:Fin 3))
  let H2 := (U (F := F)).submatrix id Fin.succ
  refine ⟨inst,⟨H1,H2,?_,?_,?_,?_,?_⟩,rfl,rfl,rfl,rfl,hF,hG⟩
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [H1,inst,A,U,Matrix.mul_apply,Fin.sum_univ_succ]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [H2,inst,A,U,Matrix.mul_apply,Fin.sum_univ_succ]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [H1,inst,B,U,Matrix.mul_apply,Fin.sum_univ_succ]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [H2,inst,B,U,Matrix.mul_apply,Fin.sum_univ_succ]
  · intro x hx
    refine ⟨fun _ => -x 0 - x 1 + x 2,![x 0,x 1],(kernel x hx).trans ?_⟩
    ext i; simp [H1,H2,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.IntegerPair
