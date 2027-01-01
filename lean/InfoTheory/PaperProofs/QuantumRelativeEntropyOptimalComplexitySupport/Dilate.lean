import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.Simulate

/-! A fresh flag turns an arbitrary finite Kraus operation into one unitary
gate. The environment will be retained throughout the computation. -/
noncomputable section
open Matrix Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Dilate
open Fresh
open Recovery (Op)
variable {I D H : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [Fintype H] [DecidableEq H]

abbrev Space (I D H : Type) := (I × D) × H
def up (I : Type) [DecidableEq I] (X : Op (D × H)) : Op (Space I D H) :=
  ((1:Op I) ⊗ₖ X).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)

lemma up_mul (X Y : Op (D × H)) : up I (X*Y)=up I X*up I Y := by
  simp only [up,Matrix.submatrix_mul_equiv,← Matrix.mul_kronecker_mul,one_mul]

lemma up_star (X : Op (D × H)) : up I Xᴴ=(up I X)ᴴ := by
  simp only [up,conjTranspose_submatrix,conjTranspose_kronecker,conjTranspose_one]

lemma up_one : up I (1 : Op (D × H)) = 1 := by
  rw [up,one_kronecker_one]
  ext ⟨⟨a,b⟩,c⟩ ⟨⟨d,e⟩,f⟩
  simp [Matrix.one_apply,and_assoc]

lemma up_sum {J : Type} [Fintype J] (X : J → Op (D × H)) :
    up I (∑ j, X j) = ∑ j, up I (X j) := by
  ext
  simp [up,Matrix.sum_apply,Finset.mul_sum]

lemma up_control (T : Op D) (P : Op H) :
    up I (1-2*(T ⊗ₖ P))=1-2*(((1:Op I) ⊗ₖ T) ⊗ₖ P) := by
  have he : up I (T ⊗ₖ P)=(((1:Op I) ⊗ₖ T) ⊗ₖ P) := by
    ext
    simp [up,mul_assoc]
  rw [← he,two_mul,two_mul]
  have h := up_one (I:=I) (D:=D) (H:=H)
  conv => rhs; lhs; rw [← h]
  ext ⟨⟨a,b⟩,c⟩ ⟨⟨d,e⟩,f⟩
  simp [up,mul_sub,mul_add,Matrix.one_apply,and_assoc,ite_mul,ite_and] <;> split_ifs <;> rfl

lemma up_uses {n : ℕ} {Y : Op H → Op (D × H)} (hy : Uses D H n Y) :
    Uses (I × D) H n (fun P => up I (Y P)) := by
  induction hy with
  | start =>
    simp only [up_one]
    exact .start
  | gate G hg _ ih =>
    simp only [up_mul]
    have hh : up I G ∈ unitary _ := by
      constructor <;> rw [star_eq_conjTranspose,← up_star,← up_mul,← star_eq_conjTranspose] <;>
        simp only [hg.1,hg.2,up_one]
    exact .gate _ hh ih
  | query T ht _ ih =>
    simp only [up_mul,up_control]
    exact .query _ (Swap.project_tensor (by constructor <;> simp [IsIdempotentElem,IsSelfAdjoint]) ht) ih

def put (i : I) : Matrix (Space I D H) (D × H) ℂ :=
  Matrix.of fun x y => if x=((i,y.1),y.2) then 1 else 0

lemma put_mul {B : Type} (i : I) (X : Matrix B (Space I D H) ℂ) (x : B) (y : D × H) :
    (X*put (D:=D) (H:=H) i) x y = X x ((i,y.1),y.2) := by
  simp [Matrix.mul_apply,put]

lemma put_pair (i j : I) :
    (put (D:=D) (H:=H) i)ᴴ*put (D:=D) (H:=H) j = if i=j then 1 else 0 := by
  ext ⟨x,h⟩ ⟨y,k⟩
  rw [put_mul,conjTranspose_apply]
  by_cases hi : i=j <;> simp [hi,Ne.symm,put,Matrix.one_apply,eq_comm,and_comm,
    and_assoc,and_left_comm]

lemma up_put (X : Op (D × H)) (i : I) :
    up I X*put (D:=D) (H:=H) i=put (D:=D) (H:=H) i*X := by
  ext ⟨⟨j,d⟩,h⟩ ⟨a,b⟩
  rw [put_mul]
  simp [up,Matrix.one_apply,Matrix.mul_apply,put,Fintype.sum_prod_type,
    ite_and,ite_mul,Finset.sum_ite_irrel]

lemma extend {J V : Matrix I D ℂ} (hj : Jᴴ*J=1) (hv : Vᴴ*V=1) (hz : Jᴴ*V=0) :
    ∃ G : Op I, G ∈ unitary _ ∧ G*J=V := by
  have hz' : Vᴴ*J=0 := by simpa using congrArg Matrix.conjTranspose hz
  let S := J-V
  let G := 1-S*Sᴴ
  have hs : Sᴴ*S=1+1 := by
    rw [show S=J-V by rfl,conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,
      hj,hv,hz,hz',sub_zero,zero_sub,sub_neg_eq_add]
  have ha : star G=G := by
    rw [star_eq_conjTranspose]
    simp [G]
  have hb : G*G=1 := by
    unfold G
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,Matrix.mul_assoc,
      ← Matrix.mul_assoc Sᴴ,hs,Matrix.add_mul,Matrix.one_mul,Matrix.mul_add]
    abel
  refine ⟨G,⟨by rw [ha,hb],by rw [ha,hb]⟩,?_⟩
  rw [show G=1-S*Sᴴ by rfl,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,
    show S=J-V by rfl,conjTranspose_sub,Matrix.sub_mul Jᴴ Vᴴ,hj,hz',sub_zero,Matrix.mul_one,
    sub_sub_cancel]

lemma enlarge (K : I → Op (D × H)) (hk : (∑ i, (K i)ᴴ*K i)=1) :
    ∃ G : Op (Space (Option I) D H), G ∈ unitary _ ∧
      ∀ X : Op (D × H), (put (I:=Option I) (D:=D) (H:=H) none)ᴴ*(Gᴴ*up (Option I) X*G)*put (I:=Option I) (D:=D) (H:=H) none =
        ∑ i, (K i)ᴴ*X*K i := by
  let J : Matrix (Space (Option I) D H) (D × H) ℂ := put none
  let V : Matrix (Space (Option I) D H) (D × H) ℂ := ∑ i, put (D:=D) (H:=H) (some i)*K i
  have h (X : Op (D × H)) : Vᴴ*up (Option I) X*V = ∑ i, (K i)ᴴ*X*K i := by
    rw [show V=∑ i, put (D:=D) (H:=H) (some i)*K i by rfl,Matrix.mul_sum,conjTranspose_sum]
    refine sum_congr rfl (fun i _ => ?_)
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (up _ _),up_put,Matrix.sum_mul]
    rw [sum_eq_single i]
    · rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (put (D:=D) (H:=H) (some i))ᴴ,
        ← Matrix.mul_assoc (put (D:=D) (H:=H) (some i))ᴴ,put_pair,if_pos rfl,Matrix.one_mul,Matrix.mul_assoc]
    · intro j _ hji
      rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (put (D:=D) (H:=H) (some j))ᴴ,
        ← Matrix.mul_assoc (put (D:=D) (H:=H) (some j))ᴴ,put_pair,if_neg (by simpa using hji)]
      simp
    simp
  have hv : Vᴴ*V=1 := by simpa [up_one,hk] using h 1
  have hj : Jᴴ*J=1 := by simp [J,put_pair]
  have hz : Jᴴ*V=0 := by
    simp [J,V,Matrix.mul_sum,← Matrix.mul_assoc,put_pair]
  obtain ⟨G,hg,he⟩ := extend hj hv hz
  refine ⟨G,hg,fun X => ?_⟩
  change Jᴴ*_ *J=_
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← conjTranspose_mul,he,Matrix.mul_assoc _ G,he,h]
end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Dilate
