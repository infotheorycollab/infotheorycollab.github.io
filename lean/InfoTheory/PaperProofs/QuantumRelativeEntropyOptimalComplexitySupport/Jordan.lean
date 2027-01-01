import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.BasisAlignment
import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.MatrixStability
import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.Batch

/-! The joint phase-oracle input for Theorem 4(a). A block diagonal
reflection and two unconditional gate calls give all signed expectation
values as compressions. No synthesis of the unknown eigenspaces. -/
noncomputable section
open Matrix Finset Real InfoTheory
open scoped Matrix MatrixOrder ComplexOrder Kronecker Classical
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Jordan
open Recovery (Op)
open Batch
variable {d : ℕ} {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]
  {j : Fin d × E}

abbrev flag (d : ℕ) (E I : Type) := (Fin d × E) × (Bool × I)

def leg (A : Effect d) (b : Bool) : Mat d := if b then CFC.sqrt (1-A.val) else CFC.sqrt A.val

lemma leg_complete (A : Effect d) : ∑ b : Bool, (leg A b)ᴴ*leg A b = 1 := by
  have hu (M : Mat d) : (CFC.sqrt M)ᴴ = CFC.sqrt M := (CFC.sqrt_nonneg M).posSemidef.isHermitian.eq
  simp only [Fintype.sum_bool,leg,Bool.false_eq_true,↓reduceIte,hu,
    CFC.sqrt_mul_sqrt_self _ A.property.1.nonneg,CFC.sqrt_mul_sqrt_self _ A.property.2.nonneg]
  abel

def embed (A : I → Effect d) : Matrix (flag d E I) ((Fin d × E) × I) ℂ :=
  Matrix.of fun z y => if z.2.2=y.2 ∧ z.1.2=y.1.2 then
    leg (A y.2) z.2.1 z.1.1 y.1.1 else 0

lemma embed_iso (A : I → Effect d) :
    (embed (E:=E) A)ᴴ * embed (E:=E) A=1 := by
  ext ⟨⟨i,e⟩,x⟩ ⟨⟨k,f⟩,y⟩
  simp only [Matrix.mul_apply,conjTranspose_apply,Fintype.sum_prod_type,embed,of_apply,
    apply_ite star,star_zero,ite_mul,zero_mul]
  simp only [ite_and, sum_ite_eq',mem_univ,↓reduceIte]
  by_cases hx : x=y
  · subst y
    by_cases he : e=f
    · subst f
      have hh := congrFun (congrFun (leg_complete (A x)) i) k
      simp only [Matrix.sum_apply,Matrix.mul_apply,conjTranspose_apply] at hh
      rw [Finset.sum_comm] at hh
      simpa [Matrix.one_apply] using hh
    simp [he]
  simp [hx]

def P (A : I → Effect d) : Op (flag d E I) := embed A*(embed A)ᴴ

def reflect (A : I → Effect d) : Op (flag d E I) := P A + P A - 1

lemma reflect_herm (A : I → Effect d) : (reflect (E:=E) A).IsHermitian := by
  simp [Matrix.IsHermitian,reflect,P]

lemma reflect_unitary (A : I → Effect d) : reflect (E:=E) A ∈ unitary _ := by
  have hp : P (E:=E) A*P A=P A := by
    unfold P
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (embed A)ᴴ,embed_iso,Matrix.one_mul]
  have hh : (P (E:=E) A)ᴴ=P A := by simp [P]
  constructor <;>
    simp only [reflect,star_eq_conjTranspose,conjTranspose_sub,conjTranspose_add,hh,conjTranspose_one,
      Matrix.sub_mul,Matrix.add_mul,Matrix.mul_sub,Matrix.mul_add,hp,Matrix.mul_one,Matrix.one_mul] <;>
    abel

lemma first_block (A : I → Effect d) (i k : Fin d) (e f : E) (x y : I) :
    P A ((i,e),false,x) ((k,f),false,y)=
      if x=y ∧ e=f then (A x).val i k else 0 := by
  have he (M : Mat d) : (CFC.sqrt M)ᴴ = CFC.sqrt M :=
    (CFC.sqrt_nonneg M).posSemidef.isHermitian.eq
  by_cases hx : x=y
  · subst y
    by_cases hh : e=f
    · subst f
      have ht : CFC.sqrt (A x).val * (CFC.sqrt (A x).val)ᴴ = (A x).val := by
        rw [he,CFC.sqrt_mul_sqrt_self _ (A x).property.1.nonneg]
      simpa [P,Matrix.mul_apply,Fintype.sum_prod_type,embed,leg,ite_and,ite_mul,
        apply_ite star] using congrFun (congrFun ht i) k
    simp [P,Matrix.mul_apply,Fintype.sum_prod_type,embed,leg,ite_and,ite_mul,
      apply_ite star,hh]
  simp [P,Matrix.mul_apply,Fintype.sum_prod_type,embed,leg,ite_and,ite_mul,
    apply_ite star,hx]

def conjugate (T : Op (flag d E I)) (U : Op (Fin d × E)) : Op (flag d E I) :=
  star (U ⊗ₖ (1:Op (Bool × I))) * T * (U ⊗ₖ (1:Op (Bool × I)))

lemma query_cost (A : I → Effect d) :
    Circuit Unit (Fin d × E) 2 (fun w => conjugate (reflect A) (w ())) := by
  have h := Circuit.space (Bool × I) (Circuit.ask (I:=Fin d × E) ())
  exact Circuit.seq (Circuit.seq (Circuit.adj h) (Circuit.fixed _ (reflect_unitary A))) h

omit [DecidableEq E] in
lemma conjugate_entry (T : Op (flag d E I)) (U : Op (Fin d × E)) (x y : I) :
    conjugate T U (j,false,x) (j,false,y) =
      ∑ z, ∑ w, star (U w j)*T (w,false,x) (z,false,y)*U z j := by
  simp only [conjugate,Matrix.mul_apply,Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply,kroneckerMap_apply,Matrix.one_apply,
    Fintype.sum_prod_type,mul_ite,mul_zero,mul_one,apply_ite star,star_zero,
    ite_mul,zero_mul,sum_ite_eq',mem_univ,↓reduceIte,Finset.sum_mul]

lemma trace_input (A : Mat d) (u : Oracle d E j) :
    (∑ z : Fin d × E, ∑ w : Fin d × E,
      star (u.gate w j)*(if w.2=z.2 then A w.1 z.1 else 0)*u.gate z j) =
      (A*u.state.mat).trace := by
  have hu := u.correct
  unfold Mixture.represents at hu
  rw [← hu]
  simp only [Fintype.sum_prod_type,Matrix.trace,diag_apply,Matrix.mul_apply,Padding.marginal,
    of_apply,Matrix.col_apply,ite_mul,mul_ite,mul_zero,zero_mul,sum_ite_eq',mem_univ,
    ↓reduceIte,Finset.mul_sum]
  conv_lhs => enter [2,i]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => ?_
  exact sum_congr rfl fun k _ => sum_congr rfl fun e _ => by ring

theorem phase_input (A : I → Effect d) (u : Oracle d E j) (x y : I) :
    conjugate (reflect A) u.gate (j,false,x) (j,false,y) =
      if x=y then 2*((A x).val*u.state.mat).trace-1 else 0 := by
  have hb (w z : Fin d × E) : P A (w,false,x) (z,false,y) =
      if x=y ∧ w.2=z.2 then (A x).val w.1 z.1 else 0 := first_block A _ _ _ _ x y
  rw [conjugate_entry]
  have hu : ∑ z, star (u.gate z j)*u.gate z j = 1 := by
    have he := congrFun (congrFun u.unitary_gate.1 j) j
    simpa [Matrix.mul_apply,star_eq_conjTranspose] using he
  by_cases h : x=y
  · subst y
    rw [← trace_input]
    simp only [reflect,Matrix.sub_apply,Matrix.add_apply,hb,Matrix.one_apply,
      Prod.mk.injEq,true_and,and_true,↓reduceIte,sub_mul,mul_sub,add_mul,mul_add,
      ite_mul,mul_ite,mul_zero,zero_mul,mul_one,sum_sub_distrib,sum_add_distrib,
      sum_ite_eq',mem_univ]
    rw [hu,two_mul]
  simp [reflect,hb,h]

end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Jordan
