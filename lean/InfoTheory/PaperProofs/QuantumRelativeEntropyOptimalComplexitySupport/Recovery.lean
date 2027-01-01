module
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Vec

/-! Recovering a twirled ensemble from its marginal. The frame formula
uses right multiplication on coefficient matrices, without a choice of
Schur bases. The environment index comes first in Matrix.vec. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Recovery
open Matrix Finset
open scoped Kronecker Matrix MatrixOrder ComplexOrder

abbrev Op (D : Type) := Matrix D D ℂ
abbrev Joint (D E : Type) := Op (E × D)

variable {D E : Type} [Fintype D] [Fintype E] [DecidableEq D] [DecidableEq E]
variable {A P : Joint D E}

def marg (A : Joint D E) : Op D :=
  Matrix.of fun i j => ∑ k, A (k,i) (k,j)
def slice (A : Joint D E) (s : E × D) : Matrix D E ℂ :=
  Matrix.of fun i j => A (j,i) s
def L (E : Type) [DecidableEq E] (M : Op D) : Joint D E := (1:Op E) ⊗ₖ M
def R (D : Type) [DecidableEq D] (N : Op E) : Joint D E := Nᵀ ⊗ₖ (1:Op D)

omit [Fintype D] [Fintype E] [DecidableEq D] [DecidableEq E] in
lemma vec_slice (A : Joint D E) (s : E × D) : (slice A s).vec = A.col s := rfl

omit [DecidableEq D] [DecidableEq E] in
lemma partial_frame (A B : Joint D E) :
    marg (A*Bᴴ) = ∑ s, slice A s * (slice B s)ᴴ := by
  ext i j
  simp only [marg,Matrix.of_apply,Matrix.sum_apply,Matrix.mul_apply,conjTranspose_apply,slice]
  rw [sum_comm]

omit [DecidableEq D] [DecidableEq E] in
lemma frame (hp : IsStarProjection P) (ha : A*P=A) :
    marg A = ∑ s, slice A s * (slice P s)ᴴ := by
  rw [← partial_frame,← star_eq_conjTranspose,hp.isSelfAdjoint.star_eq,ha]

omit [DecidableEq E] in
lemma right_vec (X : Matrix D E ℂ) (Y : Op E) :
    R D Y *ᵥ X.vec = (X*Y).vec := by
  rw [R,kronecker_mulVec_vec,Matrix.one_mul,transpose_transpose]

omit [DecidableEq E] in
lemma step (ha : A*P=A) (s : E × D) (T : Op E) (ht : A*R D T=R D T*A) :
    A *ᵥ (slice P s*T).vec = (slice A s*T).vec := by
  rw [← right_vec,← right_vec,vec_slice,vec_slice,mulVec_mulVec,ht,
    ← mulVec_mulVec,← col_mul_eq_mulVec_col,ha]

def RightLinear (A P : Joint D E) :=
  ∀ s t, let T := (slice P s)ᴴ * slice P t
         A*R D T=R D T*A

lemma frame_identity (hp : IsStarProjection P) (ha : A*P=A) (h : RightLinear A P) :
    A * (L E (marg P) * P) = L E (marg A) * P := by
  suffices hcol : ∀ t, (A * (L E (marg P) * P)).col t = (L E (marg A) * P).col t from
    Matrix.ext fun i t => congrFun (hcol t) i
  intro t
  rw [col_mul_eq_mulVec_col,col_mul_eq_mulVec_col,col_mul_eq_mulVec_col,← vec_slice,
    L,L,← vec_mul_eq_mulVec,← vec_mul_eq_mulVec]
  have ha' := frame hp ha
  have hp' := frame hp hp.isIdempotentElem.eq
  rw [hp',ha',Matrix.sum_mul,Matrix.sum_mul,vec_sum,vec_sum,mulVec_sum]
  apply sum_congr rfl
  intro s _
  rw [Matrix.mul_assoc,Matrix.mul_assoc]
  exact step ha s _ (h s t)

omit [Fintype D] [DecidableEq D] [DecidableEq E] in
lemma marg_adj (A : Joint D E) : marg (star A) = star (marg A) := by
  ext i j
  simp [marg]

omit [Fintype D] [Fintype E] [DecidableEq D] in
lemma L_adj (X : Op D) : star (L E X) = L E (star X) := by
  simp only [L,star_eq_conjTranspose,conjTranspose_kronecker,conjTranspose_one]

def mass (P : Joint D E) := L E (marg P) * P

lemma compressed (hp : IsStarProjection P) (ha : A*P=A) (h : RightLinear A P) (hs : star A=A) :
    P*L E (marg A) = L E (marg A)*P := by
  have he := frame_identity hp ha h
  have hl : P*A=A := by
    have t := congrArg star ha
    rwa [star_mul,hs,hp.isSelfAdjoint.star_eq] at t
  have hfix : P*(L E (marg A)*P)=L E (marg A)*P := by
    rw [← he,← Matrix.mul_assoc,hl]
  have hstar : star (L E (marg A))=L E (marg A) := by rw [L_adj,← marg_adj,hs]
  have t := congrArg star hfix
  rw [star_mul,star_mul,hp.isSelfAdjoint.star_eq,hstar,Matrix.mul_assoc,hfix] at t
  exact t.symm

def pin (D : Type) [DecidableEq D] (i j : E) : Joint D E :=
  Matrix.of fun a b => if a.1=j then if b=(i,a.2) then 1 else 0 else 0

lemma pin_row (A : Joint D E) (i j : E) (x y : E × D) :
    (pin D i j * A) x y = if x.1=j then A (i,x.2) y else 0 := by
  by_cases h : x.1 = j <;> simp [Matrix.mul_apply,pin,h]

lemma pin_col (A : Joint D E) (i j : E) (x y : E × D) :
    (A * pin D i j) x y = if y.1=i then A x (j,y.2) else 0 := by
  rcases y with ⟨k,l⟩
  by_cases h : k = i <;> simp [Matrix.mul_apply,pin,Fintype.sum_prod_type,h]

omit [Fintype D] [Fintype E] in
lemma pin_star (i j : E) : star (pin D i j) = pin D j i := by
  ext ⟨x,y⟩ ⟨z,w⟩
  by_cases a : z = j <;> by_cases b : x=i <;> simp [pin,a,b,eq_comm] <;> grind

omit [Fintype D] in
lemma pin_sum : ∑ i : E, pin D i i = 1 := by
  ext ⟨x,y⟩ ⟨z,w⟩
  simp [Matrix.sum_apply,pin,Matrix.one_apply,eq_comm]

lemma twirl_sum (A : Joint D E) :
    L E (marg A) = ∑ i, ∑ j, star (pin D i j) * A * pin D i j := by
  ext ⟨x,y⟩ ⟨z,w⟩
  simp only [Matrix.sum_apply,pin_star,pin_col,pin_row,L,kronecker_apply,
    Matrix.one_apply,marg,Matrix.of_apply]
  by_cases h : x=z <;> simp [h]

def weight (P : Joint D E) := L E (marg P) + (1-P)

lemma weight_pos (hp : IsStarProjection P) : 0 ≤ weight P := by
  unfold weight
  rw [twirl_sum]
  refine add_nonneg (sum_nonneg fun i _ => sum_nonneg fun j _ => ?_) hp.one_sub_nonneg
  exact star_left_conjugate_nonneg hp.nonneg _

lemma pin_kill (hp : IsStarProjection P) (X : Joint D E) (hx : L E (marg P)*X = 0) :
    P*X = 0 := by
  let f := fun i j => P*pin D i j*X
  have ht : ∑ i, ∑ j, star (f i j) * f i j = 0 := by
    have he (i j : E) : star (f i j) * f i j =
        star X * (star (pin D i j)*P*pin D i j) * X := by
      simp only [f,star_mul,hp.isSelfAdjoint.star_eq,← Matrix.mul_assoc]
      rw [Matrix.mul_assoc (star X * _) P P,hp.isIdempotentElem.eq]
    simp_rw [he,← Matrix.sum_mul,← Matrix.mul_sum]
    rw [← twirl_sum,Matrix.mul_assoc,hx,mul_zero]
  have h (i j : E) : f i j = 0 := by
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => sum_nonneg fun j _ => star_mul_self_nonneg (f i j))).mp ht i (mem_univ i)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => star_mul_self_nonneg (f i j))).mp h1 j (mem_univ j)
    rwa [star_eq_conjTranspose,conjTranspose_mul_self_eq_zero] at h2
  calc
    P*X = ∑ i, f i i := by unfold f;rw [← Matrix.sum_mul,← Matrix.mul_sum,pin_sum,mul_one]
    _ = 0 := sum_eq_zero fun i _ => h i i

lemma weight_unit (hp : IsStarProjection P) (h : RightLinear P P) : IsUnit (weight P) := by
  suffices hkill : ∀ X, weight P * X = 0 → X = 0 by
    rw [IsArtinianRing.isUnit_iff_isRightRegular,isRightRegular_iff_left_eq_zero_of_mul]
    intro X hx
    have t := congrArg star hx
    rw [star_mul,(weight_pos hp).isSelfAdjoint.star_eq,star_zero] at t
    exact star_eq_zero.mp (hkill _ t)
  intro X hx
  have hc := compressed hp hp.isIdempotentElem.eq h hp.isSelfAdjoint.star_eq
  have he : P*weight P = L E (marg P)*P := by
    rw [weight,mul_add,mul_sub,mul_one,hp.isIdempotentElem.eq,sub_self,add_zero,hc]
  have hh : L E (marg P)*(P*X) = 0 := by rw [← Matrix.mul_assoc,← he,Matrix.mul_assoc,hx,mul_zero]
  have hz := pin_kill hp _ hh
  rw [← Matrix.mul_assoc,hp.isIdempotentElem.eq] at hz
  rw [weight,add_mul,sub_mul,one_mul,hz,sub_zero] at hx
  have ht := congrArg (fun T => star X*T) hx
  simp only [mul_add,mul_zero,← Matrix.mul_assoc] at ht
  have hn : 0 ≤ L E (marg P) := by
    rw [twirl_sum]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => star_left_conjugate_nonneg hp.nonneg _
  have h2 := (add_eq_zero_iff_of_nonneg (star_left_conjugate_nonneg hn X)
    (star_mul_self_nonneg X)).mp ht
  exact conjTranspose_mul_self_eq_zero.mp h2.2

def factor (P : Joint D E) := CFC.sqrt (weight P)⁻¹ * P

lemma weighted (hp : IsStarProjection P) (h : RightLinear P P)
    (ha : A*P=A) (hr : RightLinear A P) :
    A * weight P = L E (marg A) * P := by
  have hc := compressed hp hp.isIdempotentElem.eq h hp.isSelfAdjoint.star_eq
  rw [weight,mul_add,mul_sub,mul_one,ha,sub_self,add_zero]
  calc
    _ = A*(L E (marg P)*P) := by rw [← hc,← Matrix.mul_assoc,ha]
    _ = _ := frame_identity hp ha hr

lemma inv_commute {X Y : Joint D E} (hu : IsUnit X) (hc : X*Y=Y*X) :
    X⁻¹*Y=Y*X⁻¹ := by
  apply hu.mul_left_inj.mp
  have hd := (isUnit_iff_isUnit_det _).mp hu
  rw [Matrix.mul_assoc,← hc,nonsing_inv_mul_cancel_left _ _ hd,
    Matrix.mul_assoc,nonsing_inv_mul _ hd,mul_one]

theorem recover (hp : IsStarProjection P) (h : RightLinear P P)
    (ha : A*P=A) (hr : RightLinear A P) (hs : star A=A) :
    factor P * L E (marg A) * star (factor P) = A := by
  have hw := weighted hp h ha hr
  have hc := compressed hp ha hr hs
  have hw' := congrArg star hw
  rw [star_mul,star_mul,(weight_pos hp).isSelfAdjoint.star_eq,hs,hp.isSelfAdjoint.star_eq,
    L_adj,← marg_adj,hs,hc,← hw] at hw'
  have hu := (isUnit_iff_isUnit_det _).mp (weight_unit hp h)
  have hi : Commute (weight P)⁻¹ A := by
    exact inv_commute (weight_unit hp h) hw'
  have hc' : Commute (CFC.sqrt (weight P)⁻¹) A := by
    rw [CFC.sqrt_eq_cfc]
    exact hi.cfc_nnreal _
  have hnn : 0 ≤ (weight P)⁻¹ := (weight_pos hp).posSemidef.inv.nonneg
  rw [factor,star_mul,hp.isSelfAdjoint.star_eq,(CFC.sqrt_nonneg _).isSelfAdjoint.star_eq,
    Matrix.mul_assoc _ P,hc,← mul_assoc,← mul_assoc,mul_assoc _ P P,hp.isIdempotentElem.eq,
    mul_assoc _ (L E (marg A)) P,← hw,← mul_assoc,hc'.eq]
  have hcw : Commute (CFC.sqrt (weight P)⁻¹) (weight P) := by
    rw [CFC.sqrt_eq_cfc]
    apply Commute.cfc_nnreal
    exact (nonsing_inv_mul _ hu).trans (mul_nonsing_inv _ hu).symm
  rw [mul_assoc A _ (weight P),hcw.eq,mul_assoc,mul_assoc,CFC.sqrt_mul_sqrt_self _ hnn,
    mul_nonsing_inv _ hu,mul_one]

omit [DecidableEq D] in
lemma adj_marg (A : Joint D E) (X : Op D) :
    marg (L E X * A) = X*marg A := by
  ext i j
  simp [L,marg,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,Finset.mul_sum]
  rw [sum_comm]

lemma factor_norm (hp : IsStarProjection P) (h : RightLinear P P) :
    star (factor P) * factor P = P*(weight P)⁻¹ := by
  have hc : weight P * P = P*weight P := by
    rw [weight,add_mul,mul_add,sub_mul,mul_sub,one_mul,mul_one,
      compressed hp hp.isIdempotentElem.eq h hp.isSelfAdjoint.star_eq]
  have hnn : 0 ≤ (weight P)⁻¹ := (weight_pos hp).posSemidef.inv.nonneg
  rw [factor,star_mul,hp.isSelfAdjoint.star_eq,(CFC.sqrt_nonneg _).isSelfAdjoint.star_eq,
    Matrix.mul_assoc,← Matrix.mul_assoc _ _ P,CFC.sqrt_mul_sqrt_self _ hnn,
    inv_commute (weight_unit hp h) hc,← Matrix.mul_assoc,hp.isIdempotentElem.eq]

theorem success_effect (hp : IsStarProjection P) (h : RightLinear P P) :
    IsStarProjection (marg (star (factor P)*factor P)) ∧ L E (marg (star (factor P)*factor P)) * P=P := by
  let T := star (factor P)*factor P
  have htp : T * P = T := by
    unfold T factor
    rw [Matrix.mul_assoc,Matrix.mul_assoc,hp.isIdempotentElem.eq]
  have hpt : P * T = T := by
    unfold T
    rw [factor_norm hp h,← Matrix.mul_assoc,hp.isIdempotentElem.eq]
  have hr : RightLinear T P := by
    intro i j
    let N := (slice P i)ᴴ * slice P j
    have hpn : P * R D N = R D N * P := h i j
    have hcw : weight P * R D N = R D N * weight P := by
      rw [weight,add_mul,mul_add,sub_mul,mul_sub,one_mul,mul_one,hpn]
      simp only [L,R,← mul_kronecker_mul,one_mul,mul_one]
    change T*R D N=R D N*T
    unfold T
    rw [factor_norm hp h,Matrix.mul_assoc,inv_commute (weight_unit hp h) hcw,
      ← Matrix.mul_assoc,hpn,Matrix.mul_assoc]
  have he : L E (marg T) * P = P := by
    rw [← weighted hp h htp hr,show T = _ from factor_norm hp h,
      nonsing_inv_mul_cancel_right _ _ ((isUnit_iff_isUnit_det _).mp (weight_unit hp h))]
  refine ⟨?_,he⟩
  constructor
  · change marg T*marg T=marg T
    rw [← adj_marg]
    apply congrArg marg
    calc
      _ = L E (marg T) * (P*T) := by rw [hpt]
      _ = _ := by rw [← Matrix.mul_assoc,he,hpt]
  · rw [IsSelfAdjoint,← marg_adj,star_mul,star_star]

def liftEnv (D : Type) [DecidableEq D] (i : E) : Matrix (E × D) D ℂ :=
  Matrix.of fun j k => if j=(i,k) then 1 else 0

lemma unlift (A : Joint D E) (i : E) (j k : D) :
    ((liftEnv D i)ᴴ * A * liftEnv D i) j k = A (i,j) (i,k) := by
  simp [Matrix.mul_apply,liftEnv]

lemma marginal_sum (A : Joint D E) :
    (∑ i, (liftEnv D i)ᴴ * A * liftEnv D i) = marg A := by
  ext i j
  simp [Matrix.sum_apply,unlift,marg]

lemma lift_iso (i : E) : (liftEnv D i)ᴴ * liftEnv D i = 1 := by
  ext j k
  simp [Matrix.mul_apply,liftEnv,Matrix.one_apply,eq_comm]

lemma extend_sum (X : Op D) :
    (∑ i : E, liftEnv D i * X * (liftEnv D i)ᴴ) = L E X := by
  ext ⟨x,y⟩ ⟨z,w⟩
  simp [Matrix.sum_apply,Matrix.mul_apply,L,liftEnv,Matrix.one_apply,ite_and]
  by_cases h : x=z
  · simp [h]
  · simp [h,Ne.symm h]

def effect (P : Joint D E) := marg (star (factor P)*factor P)
def kraus (P : Joint D E) (e : E) : Option E → Matrix (E × D) D ℂ
  | some i => factor P * liftEnv D i
  | none => liftEnv D e * (1-effect P)

theorem trace_preserving (hp : IsStarProjection P) (h : RightLinear P P) (e : E) :
    ∑ i, (kraus P e i)ᴴ * kraus P e i = 1 := by
  have ht : IsStarProjection (effect P) := (success_effect hp h).1
  have hk : ∀ i, (kraus P e (some i))ᴴ * kraus P e (some i) =
      (liftEnv D i)ᴴ * (star (factor P)*factor P) * liftEnv D i := by
    intro i
    simp only [kraus,star_eq_conjTranspose,conjTranspose_mul,Matrix.mul_assoc]
  have hl : (kraus P e none)ᴴ * kraus P e none = 1-effect P := by
    rw [kraus,conjTranspose_mul,← star_eq_conjTranspose,ht.one_sub.isSelfAdjoint.star_eq,
      Matrix.mul_assoc,← Matrix.mul_assoc _ (liftEnv D e),lift_iso,one_mul,
      ht.one_sub.isIdempotentElem.eq]
  rw [Fintype.sum_option,hl]
  simp_rw [hk]
  rw [marginal_sum,effect,sub_add_cancel]

theorem channel (hp : IsStarProjection P) (h : RightLinear P P) (e : E)
    (ha : A*P=A) (hr : RightLinear A P) (hs : star A=A) :
    ∑ i, kraus P e i * marg A * (kraus P e i)ᴴ = A := by
  have hl : P*A=A := by
    have t := congrArg star ha
    rwa [star_mul,hs,hp.isSelfAdjoint.star_eq] at t
  have he : effect P * marg A = marg A := by
    rw [← adj_marg]
    apply congrArg marg
    calc
      _ = L E (effect P) * (P*A) := by rw [hl]
      _ = _ := by rw [← Matrix.mul_assoc,effect,(success_effect hp h).2,hl]
  have hz : kraus P e none * marg A = 0 := by
    rw [kraus,Matrix.mul_assoc,sub_mul,he,one_mul,sub_self,Matrix.mul_zero]
  have hk : ∀ i, kraus P e (some i) * marg A * (kraus P e (some i))ᴴ =
      factor P * (liftEnv D i * marg A * (liftEnv D i)ᴴ) * star (factor P) := by
    intro i
    simp only [kraus,star_eq_conjTranspose,conjTranspose_mul,Matrix.mul_assoc]
  rw [Fintype.sum_option,hz,Matrix.zero_mul,zero_add]
  simp_rw [hk]
  rw [← Matrix.sum_mul,← Matrix.mul_sum,extend_sum,recover hp h ha hr hs]

end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Recovery
end
