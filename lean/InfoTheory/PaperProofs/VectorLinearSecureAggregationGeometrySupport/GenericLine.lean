import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.LineOrder
import Mathlib.Algebra.MvPolynomial.Funext

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.MovingLines
open Polynomial
open scoped BigOperators Matrix IntermediateField
set_option maxHeartbeats 1800000
noncomputable section
variable {F E : Type} [Field F] [Field E] {L : ℕ}

def dir {A : Type} [Zero A] [One A] (e : Equiv.Perm (Fin 3)) (z : A) (i : Fin 3) : A :=
  if i = e 0 then 0 else if i = e 1 then 1 else z

lemma dir_zero (e : Equiv.Perm (Fin 3)) {A : Type} [Zero A] [One A] (z : A) :
    dir e z (e 0) = 0 := by simp [dir]

lemma dir_one (e : Equiv.Perm (Fin 3)) {A : Type} [Zero A] [One A] (z : A) :
    dir e z (e 1) = 1 := by simp [dir]

lemma dir_two (e : Equiv.Perm (Fin 3)) {A : Type} [Zero A] [One A] (z : A) :
    dir e z (e 2) = z := by simp [dir]

lemma chart_dense [Infinite F] {Q : Plane F} (hn : Q ≠ 0) (hh : Q.IsHomogeneous L)
    {p : Fin 3 → F} (e : Equiv.Perm (Fin 3)) (hp : p (e 0) ≠ 0) :
    ∃ x y : F, MvPolynomial.eval (fun i => x * dir e y i + p i) Q ≠ 0 := by
  let P : Plane F := MvPolynomial.C (p (e 0)) * MvPolynomial.X (e 1) -
    MvPolynomial.C (p (e 1)) * MvPolynomial.X (e 0)
  have ne : P ≠ 0 := by
    intro h
    have he := congrArg (MvPolynomial.eval (Pi.single (e 1) (1:F))) h
    simp [P,Pi.single_apply,hp] at he
  have hx : Q * P * MvPolynomial.X (e 0) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hn ne) (MvPolynomial.X_ne_zero _)
  obtain ⟨q,hq⟩ : ∃ q, MvPolynomial.eval q (Q * P * MvPolynomial.X (e 0)) ≠ 0 := by
    by_contra! h
    exact hx (MvPolynomial.funext fun q => (h q).trans (map_zero _).symm)
  rw [map_mul,map_mul,MvPolynomial.eval_X] at hq
  obtain ⟨hqp,hq0⟩ := mul_ne_zero_iff.mp hq
  obtain ⟨hQ,hP⟩ := mul_ne_zero_iff.mp hqp
  let r := p (e 0)/q (e 0)
  let x := r*q (e 1)-p (e 1)
  let y := (r*q (e 2)-p (e 2))/x
  have hx' : x ≠ 0 := by
    intro hz
    apply hP
    simp only [P,map_sub,map_mul,MvPolynomial.eval_C,MvPolynomial.eval_X]
    unfold x r at hz
    field_simp at hz
    linear_combination hz
  have he : (fun i => x * dir e y i + p i) = r • q := by
    ext i
    obtain ⟨j,rfl⟩ := e.surjective i
    fin_cases j
    · simp [dir_zero,r,hq0]
    · simp [dir_one,x]
    · simp [dir_two,y,mul_div_cancel₀ _ hx']
  refine ⟨x,y,?_⟩
  rw [he,hh.eval_smul]
  exact mul_ne_zero (pow_ne_zero _ (div_ne_zero hp hq0)) hQ

lemma generic_ne [Infinite F] {Q : Plane F} (hn : Q ≠ 0) (hh : Q.IsHomogeneous L)
    {p : Fin 3 → F} (e : Equiv.Perm (Fin 3)) (hp : p (e 0) ≠ 0)
    {g : RatFunc F} (hg : Transcendental F g) (z : F⟮g⟯) (hz : z.val = g) :
    line Q p (dir e z) ≠ 0 := by
  obtain ⟨x,y,hxy⟩ := chart_dense hn hh e hp
  let f (i : Fin 3) := C x * dir e (X:F[X]) i + C (p i)
  let R : F[X] := MvPolynomial.aeval f Q
  have hn' : R ≠ 0 := by
    intro h
    have he := congrArg (aeval y) h
    unfold R at he
    rw [MvPolynomial.comp_aeval_apply] at he
    apply hxy
    have hf : (fun i => aeval y (f i)) = (fun i => x * dir e y i + p i) := by
      ext i; by_cases hi : i = e 0 <;> by_cases hj : i = e 1 <;> simp [f,dir,hi,hj]
    rw [hf] at he; simpa [MvPolynomial.aeval_eq_eval] using he
  intro h
  apply hg
  refine ⟨R,hn',?_⟩
  have he := line_eval Q p (dir e z) (algebraMap F (RatFunc F) x)
  rw [h,map_zero] at he
  unfold R
  rw [MvPolynomial.comp_aeval_apply]
  refine Eq.trans ?_ he.symm
  congr 2
  ext i
  by_cases hi : i = e 0 <;> by_cases hj : i = e 1 <;> simp [f,dir,hi,hj,hz]
end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.MovingLines
