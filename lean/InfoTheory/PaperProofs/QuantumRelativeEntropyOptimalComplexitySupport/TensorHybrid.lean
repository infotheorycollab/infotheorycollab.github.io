module
public import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.Hybrid
public import Mathlib.LinearAlgebra.Matrix.Trace

/-! Conditional Haar hybrid in Theorem 6(b). The two expectations are
taken in the matrix space. Their squared Hilbert–Schmidt distance is
controlled by the scalar signed double expectation. -/
@[expose] public section
noncomputable section
open Matrix Finset Real MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Hybrid
open Lobatto Recovery Orbit
attribute [local instance] Recovery.compact_unitaries Recovery.group_measurable Recovery.group_borel
variable {E : Type} [Fintype E] [DecidableEq E] [Nonempty E]
  {m k : ℕ} {r : ℝ} {μ ν : Law}

def state (v : E → ℂ) (l : ℝ) : Op E :=
  (l:ℂ) • vecMulVec v (star v) + ((1-l:ℂ)/Fintype.card E) • (1:Op E)

lemma state_adj (v : E → ℂ) (l : ℝ) : (state v l)ᴴ = state v l := by
  simp [state,Matrix.conjTranspose_smul,Complex.star_def]

lemma pure_overlap (v w : E → ℂ) :
    (vecMulVec v (star v) * vecMulVec w (star w)).trace =
      (↑(‖star w ⬝ᵥ v‖^2):ℂ) := by
  rw [vecMulVec_mul_vecMulVec,trace_vecMulVec,dotProduct_smul,smul_eq_mul,
    dotProduct_comm v]
  have h : star v ⬝ᵥ w = star (star w ⬝ᵥ v) := by
    simp [dotProduct,star_sum,star_mul]
  rw [h,mul_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]

lemma overlap (v w : E → ℂ) (hv : star v ⬝ᵥ v = 1) (hw : star w ⬝ᵥ w = 1) (l h : ℝ) :
    (Fintype.card E:ℂ)*(state v l * state w h).trace =
      Complex.ofReal (1+l*h*((Fintype.card E:ℝ)*‖star w ⬝ᵥ v‖^2-1)) := by
  have hp : (Fintype.card E:ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [state,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,Matrix.mul_one,trace_add,trace_smul,smul_eq_mul,pure_overlap,
    trace_vecMulVec,dotProduct_comm v (star v),dotProduct_comm w (star w),hv,hw,trace_one]
  push_cast
  field_simp
  ring

def pair {F : Type} [Fintype F] (H : Op F) : Op F →ₗ[ℝ] ℝ where
  toFun A := (Hᴴ*A).trace.re
  map_add' A B := by simp [Matrix.mul_add]
  map_smul' a A := by simp [Matrix.mul_smul,trace_smul]

lemma symmetric_pair {F : Type} [Fintype F] (A B : Op F) : pair A B = pair B A := by
  have h := congrArg Complex.re (trace_conjTranspose (Aᴴ * B))
  simpa [pair,Complex.star_def] using h.symm

lemma power_tr (m : ℕ) (A : Op E) : (power m A).trace = A.trace^m := by
  change (∑ i : Fin m → E, ∏ j, A (i j) (i j)) = _
  have h : (∏ _ : Fin m, A.trace) = ∑ i : Fin m → E, ∏ j, A (i j) (i j) := by
    simp only [Matrix.trace,diag_apply,Fintype.prod_sum]
  rw [← h]; simp

lemma unit_random (X : Matrix Unit E ℂ) (hx : X*Xᴴ=1) (g : GroupE E) :
    star (random X g) ⬝ᵥ random X g = 1 := by
  have h : X*(g⁻¹).val*(X*(g⁻¹).val)ᴴ = 1 := by
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc X,← star_eq_conjTranspose,
      (g⁻¹).property.2,Matrix.mul_one,hx]
  rw [dotProduct_comm]
  simpa only [Matrix.mul_apply,conjTranspose_apply,one_apply_eq,random,dotProduct,Pi.star_apply]
    using congrArg (fun A : Matrix Unit Unit ℂ => A () ()) h

def tensorState (m : ℕ) (X : Matrix Unit E ℂ) (a b : ℝ) (g : GroupE E) (x : ℝ) :=
  power m (state (random X g) (a*x+b))

lemma tensor_identity (m : ℕ) (X : Matrix Unit E ℂ) (hx : X*Xᴴ=1)
    (a b : ℝ) (g f : GroupE E) (x y : ℝ) :
    (Fintype.card E:ℝ)^m * pair (tensorState m X a b g x) (tensorState m X a b f y) =
      (1+(a*x+b)*(a*y+b)*(Z X (random X f) g-1))^m := by
  simp only [tensorState,pair,LinearMap.coe_mk,AddHom.coe_mk,← power_adj,state_adj,
    ← power_mul,power_tr]
  rw [← Complex.re_ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast,← mul_pow,
    overlap _ _ (unit_random X hx g) (unit_random X hx f),← Complex.ofReal_pow,Complex.ofReal_re]
  rfl

lemma tensor_cont (m : ℕ) (X : Matrix Unit E ℂ) (a b x : ℝ) :
    Continuous fun g : GroupE E => tensorState m X a b g x := by
  have hc : Continuous fun u : GroupE E => X*(u⁻¹).val :=
    continuous_const.matrix_mul (continuous_subtype_val.comp continuous_inv)
  apply continuous_matrix
  intro i j
  simp only [tensorState,power,of_apply,state,Matrix.add_apply,Matrix.smul_apply,
    smul_eq_mul,vecMulVec_apply,Pi.star_apply,random]
  exact continuous_finsetProd _ fun l _ =>
    (continuous_const.mul ((hc.matrix_elem _ _).mul (hc.matrix_elem _ _).star)).add continuous_const


variable {X : Matrix Unit E ℂ} {a b : ℝ}
abbrev Family (m : ℕ) (E : Type) [Fintype E] [DecidableEq E] :=
  GroupE E → Op (Hist m E)

def Represents (μ : Law) (m : ℕ) (X : Matrix Unit E ℂ) (a b : ℝ) (T : Family m E) :=
  Continuous T ∧ ∀ (g : GroupE E) (H : Op (Hist m E)) (c : ℝ),
    c * pair H (T g) = μ (fun x => c*pair H (tensorState m X a b g x))

lemma family_exists (h : Atoms μ) (m : ℕ) (X : Matrix Unit E ℂ) (a b : ℝ) :
    ∃ T, Represents μ m X a b T := by
  induction h with
  | point x _ => exact ⟨_,tensor_cont m X a b x,fun _ _ _ => rfl⟩
  | add h₁ h₂ ih₁ ih₂ =>
    obtain ⟨T,ht,ht'⟩ := ih₁
    obtain ⟨U,hu,hu'⟩ := ih₂
    refine ⟨fun g => T g+U g,ht.add hu,?_⟩
    intro g H c
    rw [map_add,mul_add,ht',hu']
  | scale z _ h ih =>
    obtain ⟨T,ht,ht'⟩ := ih
    refine ⟨fun g => z • T g,ht.const_smul z,?_⟩
    intro g H c
    rw [map_smul,smul_eq_mul,mul_left_comm,ht']

variable {T U : Family m E}

lemma paired (hx : X*Xᴴ=1) (h : Represents μ m X a b T)
    (h' : Represents ν m X a b U) (g f : GroupE E) :
    (Fintype.card E:ℝ)^m * pair (T g) (U f) =
      inner μ ν m a b (Z X (random X f) g-1) := by
  rw [symmetric_pair,h.2]
  unfold inner
  apply congrArg μ
  funext x
  rw [symmetric_pair,h'.2]
  exact congrArg ν (funext fun y => tensor_identity m X hx a b g f x y)

lemma signed_pair (hx : X*Xᴴ=1) (h : Represents μ m X a b T)
    (h' : Represents ν m X a b U) (g f : GroupE E) :
    (Fintype.card E:ℝ)^m * pair (T g-U g) (T f-U f) =
      contrast μ ν m a b (Z X (random X f) g-1) := by
  rw [map_sub,symmetric_pair _ (T f),symmetric_pair _ (U f),map_sub,map_sub,
    symmetric_pair (T f) (T g),symmetric_pair (T f) (U g),
    symmetric_pair (U f) (T g),symmetric_pair (U f) (U g)]
  simp only [mul_sub,paired hx h h,paired hx h h',paired hx h' h,paired hx h' h',contrast]
  ring

def average (T : Family m E) := ∫ g, T g ∂uniform E

lemma pair_integral (h : Continuous T) (H : Op (Hist m E)) (c : ℝ) :
    (∫ g, c * pair H (T g) ∂uniform E) = c * pair H (average T) := by
  rw [integral_const_mul]
  congr 1
  exact (pair H).toContinuousLinearMap.integral_comp_comm
    (h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

theorem tensor_contrast (h : Atoms μ) (h' : Atoms ν)
    (hμ : μ (fun _ => 1)=1) (hν : ν (fun _ => 1)=1)
    (hmatch : ∀ i : ℕ, i ≤ k → μ (fun x => x^i)=ν (fun x => x^i))
    (hl : ∀ x ∈ Set.Icc (0:ℝ) 2, |a*x+b| ≤ 8/r)
    (hr : 0 < r) (hm : (m:ℝ) ≤ r^2/128)
    (hx : X*Xᴴ=1) (ht : Represents μ m X a b T) (hu : Represents ν m X a b U) :
    let Δ := average T - average U
    (Fintype.card E:ℝ)^m * (Δᴴ * Δ).trace.re ≤ 8*(1/2:ℝ)^k := by
  intro Δ
  let V : Family m E := fun g => T g - U g
  have hv : Continuous V := ht.1.sub hu.1
  have he : average V = Δ := integral_sub
    (ht.1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hu.1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  let c := (Fintype.card E:ℝ)^m
  have bound (f : GroupE E) : c * pair Δ (V f) ≤ 8*(1/2:ℝ)^k := by
    rw [symmetric_pair,← he,← pair_integral hv]
    simp_rw [V,c,symmetric_pair (T f-U f),signed_pair hx ht hu]
    exact integrated h h' hμ hν hmatch a b hl hr hm X hx _ (unit_random X hx f)
  have hi : Integrable (fun g => c * pair Δ (V g)) (uniform E) :=
    (continuous_const.mul ((pair Δ).toContinuousLinearMap.continuous.comp hv)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hv' := integral_mono hi (integrable_const (8*(1/2:ℝ)^k)) bound
  rw [pair_integral hv,he,integral_const,probReal_univ,one_smul] at hv'
  exact hv'


lemma self_nonneg {F : Type} [Fintype F] (M : Op F) : 0 ≤ pair M M :=
  (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self M).trace_nonneg).1

lemma effect_size {F : Type} [Fintype F] [DecidableEq F]
    {H : Op F} (h : 0 ≤ H) (h' : H ≤ 1) : pair H H ≤ Fintype.card F := by
  have hh := sub_nonneg.mpr h'
  have hroot : (CFC.sqrt H).IsHermitian := (CFC.sqrt_nonneg H).posSemidef.isHermitian
  have hs := hh.posSemidef.mul_mul_conjTranspose_same (CFC.sqrt H)
  have ht := (Complex.nonneg_iff.mp hs.trace_nonneg).1
  rw [hroot.eq,trace_mul_comm,← Matrix.mul_assoc,CFC.sqrt_mul_sqrt_self H h,
    Matrix.mul_sub,Matrix.mul_one,trace_sub,Complex.sub_re] at ht
  have hu := (Complex.nonneg_iff.mp hh.posSemidef.trace_nonneg).1
  rw [trace_sub,Complex.sub_re,trace_one,Complex.natCast_re] at hu
  change (Hᴴ*H).trace.re ≤ _
  rw [h.posSemidef.isHermitian.eq]
  linarith

lemma effect_sq {F : Type} [Fintype F] [DecidableEq F] [Nonempty F]
    {H : Op F} (h : 0 ≤ H) (h' : H ≤ 1) (D : Op F) :
    pair H D ^ 2 ≤ Fintype.card F * pair D D := by
  let n : ℝ := Fintype.card F
  let v := pair H D
  have hn : 0 < n := by unfold n; positivity
  have he := self_nonneg (n • D - v • H)
  rw [map_sub,map_smul,map_smul,symmetric_pair _ D,symmetric_pair _ H,map_sub,map_sub,
    map_smul,map_smul,map_smul,map_smul,symmetric_pair D H] at he
  simp only [smul_eq_mul] at he
  have hh : pair H H ≤ n := effect_size h h'
  unfold v at he
  apply le_of_mul_le_mul_left _ hn
  change n * _ ≤ n * (n * _)
  nlinarith only [he,mul_le_mul_of_nonneg_left hh (sq_nonneg (pair H D))]

theorem conditional_test (h : Atoms μ) (h' : Atoms ν)
    (hμ : μ (fun _ => 1)=1) (hν : ν (fun _ => 1)=1)
    (hmatch : ∀ i : ℕ, i ≤ k → μ (fun x => x^i)=ν (fun x => x^i))
    (hl : ∀ x ∈ Set.Icc (0:ℝ) 2, |a*x+b| ≤ 8/r)
    (hr : 0 < r) (hm : (m:ℝ) ≤ r^2/128)
    (hx : X*Xᴴ=1) (ht : Represents μ m X a b T) (hu : Represents ν m X a b U)
    {H : Op (Hist m E)} (hH : 0 ≤ H) (hH' : H ≤ 1) :
    |(H * (average T - average U)).trace.re| ≤ √(8*(1/2:ℝ)^k) := by
  have hD := tensor_contrast h h' hμ hν hmatch hl hr hm hx ht hu
  have he := effect_sq hH hH' (average T - average U)
  rw [show Fintype.card (Hist m E) = (Fintype.card E)^m by simp [Hist],Nat.cast_pow] at he
  have hy := he.trans hD
  simp only [pair,LinearMap.coe_mk,AddHom.coe_mk,hH.posSemidef.isHermitian.eq] at hy
  exact (abs_le_sqrt hy)
end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Hybrid
end
