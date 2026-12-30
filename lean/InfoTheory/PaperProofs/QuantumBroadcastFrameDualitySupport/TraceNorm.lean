import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.BasisModel
import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.Strong

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.CQ
open Matrix Spectral Set
open scoped ComplexOrder Matrix Classical Kronecker
variable {D Q T : Type} [Fintype D] [DecidableEq D] [Fintype Q] [DecidableEq Q]
    [Fintype T] [DecidableEq T]

def traceNorm (M : Op D) :=
  ∑ i, Real.sqrt ((Matrix.posSemidef_conjTranspose_mul_self M).isHermitian.eigenvalues i)

lemma projection_norm {M : Op D} (h : (Mᴴ * M)*(Mᴴ * M) = Mᴴ * M) :
    traceNorm M = (Mᴴ * M).trace.re := by
  let hs := (Matrix.posSemidef_conjTranspose_mul_self M).isHermitian
  have ht : ∑ i, hs.eigenvalues i = (Mᴴ * M).trace.re := by
    simpa using (congrArg Complex.re hs.trace_eq_sum_eigenvalues).symm
  rw [traceNorm,← ht]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : (Mᴴ * M)*(Mᴴ * M) = ((1:ℝ):ℂ) • (Mᴴ * M) := by simpa using h
  change Real.sqrt (hs.eigenvalues i) = _
  rcases Spectral.eigenvalue hs he i with hi|hi <;> simp [hi]

structure Atomic (P : Op D) : Prop where
  herm : Pᴴ = P
  proj : P*P = P
  tr : P.trace = 1

lemma Atomic.prod {P : Op D} {R : Op Q} (h : Atomic P) (k : Atomic R) : Atomic (P ⊗ₖ R) where
  herm := by rw [conjTranspose_kronecker,h.herm,k.herm]
  proj := by rw [← mul_kronecker_mul,h.proj,k.proj]
  tr := by rw [trace_kronecker,h.tr,k.tr,one_mul]

lemma Atomic.distance {P R : Op D} (h : Atomic P) (k : Atomic R) (ho : P*R = 0) :
    traceNorm (P-R) = 2 := by
  have hr : R*P = 0 := by
    simpa [h.herm,k.herm] using congrArg Matrix.conjTranspose ho
  have he : (P-R)ᴴ * (P-R) = P + R := by
    rw [conjTranspose_sub,h.herm,k.herm,sub_mul,mul_sub,mul_sub,h.proj,ho,hr,k.proj]
    simp
  rw [projection_norm,he,trace_add,h.tr,k.tr]
  · norm_num
  rw [he,add_mul,mul_add,mul_add,h.proj,k.proj,ho,hr]
  simp

def point (x : D) : Op D := Matrix.diagonal fun i => if i=x then 1 else 0

lemma point_atomic (x : D) : Atomic (point x) where
  herm := by
    ext i j
    by_cases h : i=j
    · subst j; by_cases e : i=x <;> simp [point,e]
    simp [point,diagonal_apply,h,Ne.symm h]
  proj := by
    ext i j
    rw [point,diagonal_mul]
    by_cases hi : i=x <;> simp [diagonal_apply,hi]
  tr := by simp [point]

lemma point_orth {x y : D} (h : x ≠ y) : point x * point y = 0 := by
  ext i j
  rw [point,point,Matrix.diagonal_mul]
  by_cases hi : i=x <;> simp [diagonal_apply,hi,h]

lemma Bases.cross_zero (a : Bases (Fin 2) 2) (i j : Fin 2) :
    (a.state 0 i).mat * (a.state 0 j).mat =
      vecMulVec (a.vec 0 i) ((if i=j then 1 else (0:ℂ)) • star (a.vec 0 j)) := by
  have he : (star (a.vec 0 i)) ⬝ᵥ (a.vec 0 j) = if i=j then 1 else 0 := by
    simpa [Matrix.mul_apply,Matrix.one_apply,vec,dotProduct] using congrFun (congrFun (a.cols 0) i) j
  unfold state
  rw [Matrix.vecMulVec_mul_vecMulVec,he]

lemma Bases.first_atomic (a : Bases (Fin 2) 2) (i : Fin 2) :
    Atomic (a.state 0 i).mat where
  herm := (a.state 0 i).posSemidef.isHermitian.eq
  tr := (a.state 0 i).trace_one
  proj := by rw [a.cross_zero,if_pos rfl,one_smul]; rfl

/-- Two deterministic inputs, with the same pure auxiliary, disprove the proposed
contractive interpolation on every nonzero finite memory space. -/
theorem barrier [Nonempty Q] (a : Bases (Fin 2) 2)
    (K : (Op (Q × (Fin 2 × Fin 2)) × Op Q) →ₗ[ℝ] Op (Q × Fin 2))
    (hk : ∀ x y, traceNorm (K (x,y)) ≤ (traceNorm x + traceNorm y)/2)
    (h : ∀ (q : Q) (i : Fin 2),
      K (point q ⊗ₖ point ((0:Fin 2),i), point q) =
        point q ⊗ₖ (a.state 0 i).mat) : False := by
  obtain ⟨q⟩ := ‹Nonempty Q›
  have ht : traceNorm (0 : Op Q) = 0 := by rw [projection_norm] <;> simp
  have hr : (a.state 0 0).mat * (a.state 0 1).mat = 0 := by
    rw [a.cross_zero,if_neg (by decide),zero_smul]
    ext i j
    simp
  refine interpolation traceNorm traceNorm traceNorm _ _ (point q) _ _ ?_ ht ?_ K hk (h q 0) (h q 1)
  · apply ((point_atomic _).prod (point_atomic _)).distance ((point_atomic _).prod (point_atomic _))
    rw [← Matrix.mul_kronecker_mul,point_orth (x:=((0:Fin 2),(0:Fin 2))) (y:=(0,1)) (by decide)]
    ext i j
    simp
  · apply ((point_atomic _).prod (a.first_atomic _)).distance ((point_atomic _).prod (a.first_atomic _))
    rw [← Matrix.mul_kronecker_mul,hr]
    ext i j
    simp

open Lean in
run_cmd do
  for n in #[``projection_norm,``Atomic.distance,``barrier] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.CQ
end
