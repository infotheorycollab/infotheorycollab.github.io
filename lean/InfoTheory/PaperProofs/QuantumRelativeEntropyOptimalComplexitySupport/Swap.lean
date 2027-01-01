module
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! Lemma 4. Dimension-free error of controlled partial swaps, measured
against arbitrary contractive observables on the retained registers. -/

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Swap
open CStarRing
variable {A : Type*} [CStarAlgebra A]
variable {P U V E : A}

lemma bound_three (a b c : A) (hb : ‖b‖ ≤ 1) :
    ‖star a * b * c‖ ≤ ‖a‖ * ‖c‖ := by
  apply (norm_mul_le _ _).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (norm_mul_le _ _).trans (by rw [norm_star]; simpa using mul_le_mul_of_nonneg_left hb (norm_nonneg a))

lemma compress_left (hp : IsStarProjection P) (he : E * P = P * E) {y : A} (hy : P*y=y)
    (z : A) : star y * E * z = star y * E * (P*z) := by
  have hh := congrArg star hy
  rw [star_mul,hp.isSelfAdjoint.star_eq] at hh
  rw [← mul_assoc, mul_assoc (star y) E P,he,← mul_assoc,hh]

lemma compress_right (hp : IsStarProjection P) (he : E * P = P * E) {y : A} (hy : P*y=y)
    (z : A) : star z * E * y = star (P*z) * E * y := by
  rw [star_mul,hp.isSelfAdjoint.star_eq,mul_assoc (star z) P E,← he,
    ← mul_assoc,mul_assoc (star z * E),hy]

lemma cross (hp : IsStarProjection P) (he : E * P = P * E) (hE : ‖E‖ ≤ 1)
    {y : A} (hy : P*y=y) (hyn : ‖y‖ ≤ 1) (z : A) :
    ‖star y * E * z + star z * E * y‖ ≤ 2 * ‖P*z‖ := by
  rw [compress_left hp he hy z, compress_right hp he hy z]
  apply (norm_add_le _ _).trans
  apply (add_le_add (bound_three _ E _ hE) (bound_three _ E _ hE)).trans
  nlinarith [mul_le_mul_of_nonneg_right hyn (norm_nonneg (P*z))]

variable [Nontrivial A]

lemma compression_error (hp : IsStarProjection P)
    (hu : U ∈ unitary A) (hv : V ∈ unitary A) (hc : P*V=V*P)
    (he : E*P=P*E) (hE : ‖E‖ ≤ 1) :
    ‖P*(star U*E*U-star V*E*V)*P‖ ≤ 4 * ‖P*(U-V)*P‖ := by
  let y := V*P
  let z := (U-V)*P
  have hy : P*y=y := by unfold y; rw [← mul_assoc,hc,mul_assoc,hp.isIdempotentElem.eq]
  have hyn : ‖y‖ ≤ 1 := (norm_mul_le V P).trans (by
    rw [norm_of_mem_unitary hv,one_mul]; exact hp.norm_le)
  have hn : star (y+z)*(y+z) = star y*y := by
    rw [show y+z=U*P by unfold y z; noncomm_ring]
    unfold y
    rw [star_mul, star_mul, ← mul_assoc, ← mul_assoc,
      mul_assoc (star P) (star U) U, mul_assoc (star P) (star V) V, hu.1,hv.1]
  have hz : ‖z‖*‖z‖ ≤ 2*‖P*z‖ := by
    rw [← norm_star_mul_self,show star z*z = -(star y*z+star z*y) by
      rw [star_add,add_mul,mul_add,mul_add] at hn
      exact eq_neg_of_add_eq_zero_left (by
        calc
          _ = star y*z + star z*y + star z*z := by abel
          _ = (star y*y + star y*z + (star z*y + star z*z)) - star y*y := by abel
          _ = 0 := by rw [hn, sub_self]), norm_neg]
    simpa using cross hp (show (1:A)*P=P*1 by simp) (by simp) hy hyn z
  have heq : P*(star U*E*U-star V*E*V)*P =
      (star y*E*z + star z*E*y)+star z*E*z := by
    unfold y z
    simp only [star_mul,star_sub,hp.isSelfAdjoint.star_eq]
    noncomm_ring
  rw [heq,mul_assoc P (U-V)]
  apply (norm_add_le _ _).trans
  exact (add_le_add (cross hp he hE hy hyn z) ((bound_three _ _ _ hE).trans hz)).trans_eq
    (by change 2*‖P*z‖+2*‖P*z‖=4*‖P*z‖;ring)

def kick (θ : ℝ) (C S : A) :=
  (1:A) + ((Real.cos θ - 1:ℝ):ℂ) • C - ((Real.sin θ:ℂ)*Complex.I) • S

omit [Nontrivial A] in
lemma compress_kick {S B C : A} (hc : IsStarProjection C) (hb : IsStarProjection B)
    (hp : IsStarProjection P) (hs : P*S*P=P*B*P) (θ : ℝ) :
    ‖P*(kick θ C S - kick θ B B)*P‖ ≤ θ^2 := by
  have h : P*(kick θ C S - kick θ B B)*P =
      ((Real.cos θ - 1:ℝ):ℂ) • (P*(C-B)*P) := by
    simp only [kick,mul_sub,sub_mul,mul_add,add_mul,mul_smul_comm,
      smul_mul_assoc,hs,smul_sub]
    abel
  have h1 : ‖P*(C-B)*P‖ ≤ 2 := by
    apply (norm_mul_le _ _).trans
    apply (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul hp.norm_le
      ((norm_sub_le _ _).trans (add_le_add hc.norm_le hb.norm_le))
      (norm_nonneg _) zero_le_one)) hp.norm_le (norm_nonneg _) (by positivity)).trans
    norm_num
  rw [h,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos
    (sub_nonpos.mpr (Real.cos_le_one θ))]
  apply (mul_le_mul_of_nonneg_left h1 (by linarith [Real.cos_le_one θ])).trans
  linarith [Real.one_sub_sq_div_two_le_cos (x:=θ)]

theorem swap_error {S B C : A} (hc : IsStarProjection C) (hb : IsStarProjection B)
    (hp : IsStarProjection P) (hs : P*S*P=P*B*P) (θ : ℝ)
    (hu : kick θ C S ∈ unitary A) (hv : kick θ B B ∈ unitary A)
    (hpb : P*B=B*P) (he : E*P=P*E) (hE : ‖E‖ ≤ 1) :
    ‖P*(star (kick θ C S)*E*kick θ C S-star (kick θ B B)*E*kick θ B B)*P‖ ≤ 4 * θ^2 := by
  have hcomm : P*kick θ B B=kick θ B B*P := by
    simp only [kick,mul_sub,sub_mul,mul_add,add_mul,mul_smul_comm,
      smul_mul_assoc,hpb,mul_one,one_mul]
  exact (compression_error hp hu hv hcomm he hE).trans
    (mul_le_mul_of_nonneg_left (compress_kick hc hb hp hs θ) (by norm_num))

structure Generator (C S : A) : Prop where
  proj : IsStarProjection C
  adjoint : star S = S
  square : S*S = C
  left : C*S = S
  right : S*C = S

omit [Nontrivial A] in
lemma diagonal {B : A} (hb : IsStarProjection B) : Generator B B :=
  ⟨hb,hb.isSelfAdjoint.star_eq,hb.isIdempotentElem.eq,hb.isIdempotentElem.eq,hb.isIdempotentElem.eq⟩

omit [Nontrivial A] in
lemma kick_comp {C S : A} (h : Generator C S) (α β : ℝ) :
    kick α C S * kick β C S = kick (α+β) C S := by
  simp only [kick,Real.sin_add,Real.cos_add,Complex.ofReal_sub,Complex.ofReal_add,
    Complex.ofReal_mul,Complex.ofReal_one,mul_sub,sub_mul,mul_add,add_mul,mul_one,one_mul,
    smul_mul_assoc,mul_smul_comm,h.left,h.right,h.square,h.proj.isIdempotentElem.eq]
  match_scalars <;> try ring1
  linear_combination (Complex.sin α) * (Complex.sin β) * Complex.I_sq

omit [Nontrivial A] in
lemma kick_unitary {C S : A} (h : Generator C S) (θ : ℝ) : kick θ C S ∈ unitary A := by
  have hstar : star (kick θ C S) = kick (-θ) C S := by
    simp [kick,h.adjoint,h.proj.isSelfAdjoint.star_eq,star_smul,-Complex.ofReal_cos,-Complex.ofReal_sin]
  constructor <;> rw [hstar,kick_comp h] <;> simp [kick]

omit [Nontrivial A] in
lemma kick_pow {C S : A} (h : Generator C S) (θ : ℝ) (n : ℕ) :
    (kick θ C S)^n = kick (n*θ) C S := by
  induction n with
  | zero => simp [kick]
  | succ n ih => rw [pow_succ,ih,kick_comp h,Nat.cast_succ,add_mul,one_mul]

omit [Nontrivial A] in
lemma exact_reflection {B : A} (hb : IsStarProjection B) {n : ℕ} (hn : 0 < n) :
    (kick (Real.pi/n) B B)^n = 1 - 2*B := by
  rw [kick_pow (diagonal hb),mul_div_cancel₀ _ (by positivity)]
  simp only [kick,Real.cos_pi,Real.sin_pi,Complex.ofReal_zero,zero_mul,zero_smul,
    sub_zero,Complex.ofReal_sub,Complex.ofReal_neg,Complex.ofReal_one]
  rw [two_mul]
  module

def avoids (F : Set A) (U : A) := ∀ P ∈ F, P*U = U*P

omit [Nontrivial A] in
lemma avoids.pull {F : Set A} (hf : ∀ P ∈ F, IsStarProjection P)
    (hu : avoids F U) (he : avoids F E) : avoids F (star U*E*U) := by
  intro P hp
  have hs := congrArg star (hu P hp)
  rw [star_mul,star_mul,(hf P hp).isSelfAdjoint.star_eq] at hs
  rw [← mul_assoc,← mul_assoc,← hs,mul_assoc (star U) P,he P hp,
    ← mul_assoc,mul_assoc (star U * E),hu P hp,mul_assoc]
  simp only [mul_assoc]

/-- J projects onto the complete initial program. Every physical step
consumes a program sector P fresh on the actual prefix W applied to J.
The ideal path and all shared gates act only on the other registers. -/
inductive Coupled (J : A) (F : Set A) (θ : ℝ) : ℕ → A → A → Prop
  | start : Coupled J F θ 0 1 1
  | gate {n W Y G} : Coupled J F θ n W Y → G ∈ unitary A → avoids F G →
      Coupled J F θ n (G*W) (G*Y)
  | swap {n W Y P C S B} : Coupled J F θ n W Y → Generator C S →
      IsStarProjection B → P ∈ F → P*(W*J)=W*J → P*S*P=P*B*P → avoids F B →
      Coupled J F θ (n+1) (kick θ C S * W) (kick θ B B * Y)

variable {J W Y : A} {F : Set A} {θ : ℝ} {n : ℕ}

omit [Nontrivial A] in
lemma Coupled.unit (h : Coupled J F θ n W Y) : W ∈ unitary A := by
  induction h with
  | start => exact (unitary A).one_mem
  | gate _ hg _ ih => exact (unitary A).mul_mem hg ih
  | swap _ hg _ _ _ _ _ ih => exact (unitary A).mul_mem (kick_unitary hg _) ih

lemma pull_norm (hu : U ∈ unitary A) (he : ‖E‖ ≤ 1) : ‖star U*E*U‖ ≤ 1 := by
  exact (bound_three U E U he).trans_eq (by rw [norm_of_mem_unitary hu,one_mul])

lemma fresh {D : A} (hp : IsStarProjection P) (hj : IsStarProjection J)
    (hw : W ∈ unitary A) (hf : P*(W*J)=W*J) :
    ‖J*(star W*D*W)*J‖ ≤ ‖P*D*P‖ := by
  have h := congrArg star hf
  rw [star_mul,hp.isSelfAdjoint.star_eq] at h
  have hwj : ‖W*J‖ ≤ 1 := (norm_mul_le _ _).trans (by
    rw [norm_of_mem_unitary hw,one_mul];exact hj.norm_le)
  rw [show J*(star W*D*W)*J = star (W*J)*(P*D*P)*(W*J) by
    rw [mul_assoc (star (W*J)),mul_assoc (P*D),hf,← mul_assoc (star (W*J)),← mul_assoc (star (W*J)),h,
      star_mul,hj.isSelfAdjoint.star_eq]
    simp only [mul_assoc]]
  apply (norm_mul_le _ _).trans
  apply (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
    (show ‖star (W*J)‖ ≤ 1 by rwa [norm_star]) (norm_nonneg _))) hwj
    (norm_nonneg _) (by positivity)).trans
  simp

theorem hybrid (hf : ∀ P ∈ F, IsStarProjection P) (hj : IsStarProjection J)
    (h : Coupled J F θ n W Y) (he : avoids F E) (hne : ‖E‖ ≤ 1) :
    ‖J*(star W*E*W-star Y*E*Y)*J‖ ≤ n*(4*θ^2) := by
  induction h generalizing E with
  | start => simp
  | @gate n W Y G _ hg ha ih =>
    have hi := ih (ha.pull hf he) (pull_norm hg hne)
    simpa only [star_mul,mul_assoc] using hi
  | @swap n W Y P C S B hw hg hb hp hfr hs ha ih =>
    let U := kick θ C S
    let V := kick θ B B
    have hu : U ∈ unitary A := kick_unitary hg θ
    have hv : V ∈ unitary A := kick_unitary (diagonal hb) θ
    have havoids : avoids F V := by
      intro R hr
      simp only [V,kick,mul_add,mul_sub,add_mul,sub_mul,mul_smul_comm,smul_mul_assoc,
        ha R hr,mul_one,one_mul]
    have hi := ih (havoids.pull hf he) (pull_norm hv hne)
    have hk := (fresh (D:=star U*E*U-star V*E*V) (hf P hp) hj hw.unit hfr).trans
      (swap_error hg.proj hb (hf P hp) hs θ hu hv (ha P hp) (he P hp).symm hne)
    rw [Nat.cast_succ,add_mul,one_mul]
    apply le_trans _ (add_le_add hi hk)
    apply le_trans _ (norm_add_le _ _)
    apply le_of_eq
    congr 1
    simp only [U,V,star_mul]
    noncomm_ring

theorem simulation_bound {Q b : ℕ} (hb : 0 < b)
    (hf : ∀ P ∈ F, IsStarProjection P) (hj : IsStarProjection J)
    (h : Coupled J F (Real.pi/b) (Q*b) W Y) (he : avoids F E) (hne : ‖E‖ ≤ 1) :
    ‖J*(star W*E*W-star Y*E*Y)*J‖ ≤ 4*Real.pi^2*Q/b := by
  apply (hybrid hf hj h he hne).trans_eq
  rw [Nat.cast_mul]
  field_simp

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker

abbrev Op (H : Type) := Matrix H H ℂ
variable {H D : Type} [Fintype H] [Fintype D] [DecidableEq H] [DecidableEq D]

def flipOp (H : Type) [DecidableEq H] : Op (H × H) :=
  Matrix.of fun i j => if i.swap = j then 1 else 0

lemma flip_apply (M : Op (H × H)) (i j : H × H) : (flipOp H * M) i j = M i.swap j := by
  simp [Matrix.mul_apply,flipOp]

lemma flip_square : flipOp H * flipOp H = 1 := by
  ext i j
  rw [flip_apply]
  simp [flipOp,Matrix.one_apply]

omit [Fintype H] in
lemma flip_adj : star (flipOp H) = flipOp H := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [flipOp,and_comm,eq_comm]

omit [DecidableEq H] in
lemma pure_projector (v : H → ℂ) (hv : star v ⬝ᵥ v = 1) :
    IsStarProjection (vecMulVec v (star v)) := by
  constructor
  · rw [IsIdempotentElem,vecMulVec_mul_vecMulVec,hv,one_smul]
  · ext i j
    simp [vecMulVec_apply,mul_comm]

omit [DecidableEq H] [DecidableEq D] in
lemma project_tensor {M : Op D} {N : Op H} (hm : IsStarProjection M)
    (hn : IsStarProjection N) : IsStarProjection (M ⊗ₖ N) := by
  constructor
  · rw [IsIdempotentElem, ← mul_kronecker_mul,hm.isIdempotentElem.eq,hn.isIdempotentElem.eq]
  · rw [IsSelfAdjoint,star_eq_conjTranspose,conjTranspose_kronecker,
      ← star_eq_conjTranspose,← star_eq_conjTranspose,hm.isSelfAdjoint.star_eq,
      hn.isSelfAdjoint.star_eq]

lemma flip_program (v : H → ℂ) :
    let R := vecMulVec v (star v)
    let P := (1:Op H) ⊗ₖ R
    let B := R ⊗ₖ (1:Op H)
    P*flipOp H*P = B*P := by
  intro R P B
  rw [mul_assoc]
  change _ = (R ⊗ₖ (1:Op H))*((1:Op H) ⊗ₖ R)
  rw [← mul_kronecker_mul,mul_one,one_mul]
  ext ⟨i,j⟩ ⟨k,l⟩
  rw [Matrix.mul_apply]
  simp [Fintype.sum_prod_type,flip_apply,P,R,Matrix.one_apply,vecMulVec_apply]
  ring


theorem controlled (T : Op D) (ht : IsStarProjection T) (v : H → ℂ)
    (hv : star v ⬝ᵥ v = 1) :
    let R := vecMulVec v (star v)
    let P := (1:Op D) ⊗ₖ ((1:Op H) ⊗ₖ R)
    let C := T ⊗ₖ (1:Op (H × H))
    let S := T ⊗ₖ flipOp H
    let B := T ⊗ₖ (R ⊗ₖ (1:Op H))
    IsStarProjection P ∧ Generator C S ∧ IsStarProjection B ∧ P*B=B*P ∧ P*S*P=P*B*P := by
  intro R P C S B
  have hr := pure_projector v hv
  have hp : IsStarProjection P := project_tensor (.one _) (project_tensor (.one _) hr)
  have hb : IsStarProjection B := project_tensor ht (project_tensor hr (.one _))
  have hg : Generator C S := by
    refine ⟨project_tensor ht (.one _),?_,?_,?_,?_⟩
    · rw [show S = T ⊗ₖ flipOp H by rfl,star_eq_conjTranspose,conjTranspose_kronecker,
        ← star_eq_conjTranspose,← star_eq_conjTranspose,ht.isSelfAdjoint.star_eq,flip_adj]
    all_goals simp only [C,S,← mul_kronecker_mul,ht.isIdempotentElem.eq,flip_square,mul_one,one_mul]
  have hc : P*B=B*P := by
    simp only [P,B,← mul_kronecker_mul,mul_one,one_mul]
  refine ⟨hp,hg,hb,hc,?_⟩
  rw [hc,mul_assoc B P P,hp.isIdempotentElem.eq]
  simp only [P,S,B,R,← mul_kronecker_mul,one_mul,mul_one,flip_program]

end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Swap
end
