module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Partial trace and entropy on parallel quantum systems

Indices are functions rather than flattened natural numbers. Matrix units make
it possible to calculate every retained slot without choosing tensor associators.
-/
@[expose] public section
noncomputable section

open Matrix Finset
open scoped Matrix ComplexOrder MatrixOrder
namespace InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion.Parallel

variable {I D H : Type} [Fintype I] [DecidableEq I]
  [Fintype D] [DecidableEq D] [Fintype H] [DecidableEq H]

def tensor (A : I → Matrix H H ℂ) : Matrix (I → H) (I → H) ℂ :=
  Matrix.of fun x y => ∏ i, A i (x i) (y i)

/-- Linear extension of the images K x y of matrix units. -/
def through (K : D → D → Matrix H H ℂ) : Matrix D D ℂ →ₗ[ℂ] Matrix H H ℂ where
  toFun ρ := ∑ x, ∑ y, ρ x y • K x y
  map_add' A B := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a A := by simp [Finset.smul_sum, mul_smul]

/-- Trace every tensor factor except t. -/
def slot (t : I) : Matrix (I → D) (I → D) ℂ →ₗ[ℂ] Matrix D D ℂ :=
  through fun x y =>
    (∏ i ∈ univ.erase t, if x i = y i then (1 : ℂ) else 0) • Matrix.single (x t) (y t) 1

/-- Parallel application of the matrix-unit actions K i. -/
def parallel (K : I → D → D → Matrix H H ℂ) :
    Matrix (I → D) (I → D) ℂ →ₗ[ℂ] Matrix (I → H) (I → H) ℂ :=
  through fun x y => tensor (fun i => K i (x i) (y i))

omit [DecidableEq I] [DecidableEq H] [Fintype H] in
lemma tensor_apply (A : I → Matrix H H ℂ) (x y : I → H) :
    tensor A x y = ∏ i, A i (x i) (y i) := rfl

omit [Fintype H] [DecidableEq H] [DecidableEq D] in
lemma through_apply (K : D → D → Matrix H H ℂ) (ρ : Matrix D D ℂ) :
    through K ρ = ∑ x, ∑ y, ρ x y • K x y := rfl

omit [Fintype H] [DecidableEq H] in
lemma through_single (K : D → D → Matrix H H ℂ) (x y : D) :
    through K (Matrix.single x y 1) = K x y := by
  simp [through_apply, Matrix.single_apply, ite_and, ite_smul]

omit [DecidableEq H] in
lemma trace_tensor (A : I → Matrix H H ℂ) :
    (tensor A).trace = ∏ i, (A i).trace := by
  simp [Matrix.trace, tensor_apply, Fintype.prod_sum]

omit [DecidableEq H] in
lemma tensor_gram (A : I → Matrix H H ℂ) :
    tensor (fun i => (A i)ᴴ * A i) = (tensor A)ᴴ * tensor A := by
  ext x y
  simp only [tensor_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    star_prod, ← Finset.prod_mul_distrib]
  exact Fintype.prod_sum (fun i j => star (A i j (x i)) * A i j (y i))

lemma tensor_psd (A : I → Matrix H H ℂ) (h : ∀ i, (A i).PosSemidef) :
    (tensor A).PosSemidef := by
  choose L hL using fun i => CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (h i).nonneg
  have heq : A = (fun i => (L i)ᴴ * L i) := funext hL
  rw [heq, tensor_gram]
  exact posSemidef_conjTranspose_mul_self _

omit [DecidableEq H] in
private lemma sum_pairs (g : I → H → H → ℂ) :
    (∑ x : I → H, ∑ y : I → H, ∏ i, g i (x i) (y i)) =
      ∏ i, ∑ a, ∑ b, g i a b := by
  rw [Fintype.prod_sum (fun i a => ∑ b, g i a b)]
  exact Finset.sum_congr rfl fun x _ =>
    (Fintype.prod_sum (fun i b => g i (x i) b)).symm

theorem slot_tensor (t : I) (A : I → Matrix H H ℂ) :
    slot t (tensor A) = (∏ i ∈ univ.erase t, (A i).trace) • A t := by
  ext a b
  let g : I → H → H → ℂ := fun i x y => A i x y *
    (if i = t then (Matrix.single x y (1 : ℂ)) a b else if x = y then 1 else 0)
  have hp : ∀ x y : I → H, (∏ i, g i (x i) (y i)) =
      (∏ i, A i (x i) (y i)) * ((∏ i ∈ univ.erase t, if x i = y i then (1 : ℂ) else 0) *
        (Matrix.single (x t) (y t) (1 : ℂ)) a b) := by
    intro x y
    unfold g
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [← Finset.prod_erase_mul _ _ (mem_univ t)]
    simp only [ite_true]
    congr 1
    exact Finset.prod_congr rfl fun i hi => ite_eq_right (mem_erase.mp hi).1
  simp only [slot, through_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    tensor_apply, ← hp, sum_pairs]
  rw [← Finset.prod_erase_mul _ _ (mem_univ t)]
  congr 1
  · refine Finset.prod_congr rfl fun i hi => ?_
    simp [g, (mem_erase.mp hi).1, Matrix.trace]
  · simp [g, Matrix.single_apply, ite_and]

theorem slot_parallel (t : I) (K : I → D → D → Matrix H H ℂ)
    (h : ∀ i x y, (K i x y).trace = if x = y then 1 else 0)
    (ρ : Matrix (I → D) (I → D) ℂ) :
    slot t (parallel K ρ) = through (K t) (slot t ρ) := by
  conv_lhs => simp only [parallel, through_apply, map_sum, map_smul, slot_tensor, h]
  conv_rhs =>
    arg 2
    unfold slot
    rw [through_apply]
  simp only [map_sum, map_smul, through_single]

variable {R E : Type} [Fintype R] [Fintype E] [DecidableEq R] [DecidableEq E]

/-- Base-two entropy on Hermitian matrices. Off-domain values are irrelevant. -/
def entropy (A : Matrix H H ℂ) : ℝ := by
  classical
  exact if h : A.IsHermitian then
    ∑ i, let p := h.eigenvalues i; if p ≤ 0 then 0 else -p * (Real.log p / Real.log 2)
  else 0

def forgetR (A : Matrix (R × E) (R × E) ℂ) : Matrix E E ℂ :=
  Matrix.of fun i j => ∑ r, A (r,i) (r,j)

def forgetAllR (A : Matrix (I → R × E) (I → R × E) ℂ) : Matrix (I → E) (I → E) ℂ :=
  Matrix.of fun i j => ∑ r : I → R, A (fun t => (r t,i t)) (fun t => (r t,j t))

def cond (A : Matrix (R × E) (R × E) ℂ) : ℝ := entropy A - entropy (forgetR A)

def blockCond (A : Matrix (I → R × E) (I → R × E) ℂ) : ℝ :=
  entropy A - entropy (forgetAllR A)

/-- Explicit external input from Lieb–Ruskai strong subadditivity.
For an arbitrary state on paired systems, take h S T to be H(R_S E_T).
Only differences at the full block and singleton pairs are needed in the
application. No channel or product-state hypotheses enter this input. -/
def StrongSubadditivity : Prop :=
  ∀ (I R E : Type) [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
    [Fintype E] [DecidableEq E] (A : Matrix (I → R × E) (I → R × E) ℂ),
    A.PosSemidef → A.trace = 1 →
    ∃ h : Finset I → Finset I → ℝ,
      blockCond A = h univ univ - h ∅ univ ∧
      (∀ t, cond (slot t A) = h {t} {t} - h ∅ {t}) ∧
      ∀ S T S' T', h (S ∪ S') (T ∪ T') + h (S ∩ S') (T ∩ T') ≤ h S T + h S' T'

theorem blockCond_le_sum (ssa : StrongSubadditivity)
    (A : Matrix (I → R × E) (I → R × E) ℂ)
    (hp : A.PosSemidef) (ht : A.trace = 1) :
    blockCond A ≤ ∑ t, cond (slot t A) := by
  obtain ⟨h,hfull,hone,hssa⟩ := ssa I R E A hp ht
  rw [hfull]
  suffices ∀ S : Finset I, h S univ - h ∅ univ ≤ ∑ t ∈ S, cond (slot t A) from this _
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert t S ht ih =>
    have hstep := hssa {t} {t} S univ
    have he : ({t} : Finset I) ∩ S = ∅ := by ext i; simp; grind
    simp [he] at hstep
    rw [Finset.sum_insert ht, hone]
    linarith

variable {Z : Type} [Fintype Z]

/-- Stinespring isometry in reshaped columns. -/
def Isometry (V : D → Matrix H Z ℂ) : Prop :=
  ∀ x y, (V x * (V y)ᴴ).trace = if x = y then 1 else 0

def imageUnits (V : D → Matrix H Z ℂ) (x y : D) := V x * (V y)ᴴ

omit [DecidableEq D] [DecidableEq H] [Fintype H] in
lemma through_kraus (V : D → Matrix H Z ℂ) (ρ : Matrix D D ℂ) :
    through (imageUnits V) ρ =
      ∑ z, let K := Matrix.of fun i x => V x i z; K * ρ * Kᴴ := by
  ext i j
  simp only [through_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, imageUnits,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

omit [DecidableEq H] [Fintype H] [DecidableEq D] in
lemma through_psd (V : D → Matrix H Z ℂ) (ρ : Matrix D D ℂ) (hp : ρ.PosSemidef) :
    (through (imageUnits V) ρ).PosSemidef := by
  rw [through_kraus]
  exact posSemidef_sum _ fun z _ => hp.mul_mul_conjTranspose_same _

omit [DecidableEq H] [Fintype H] [DecidableEq D] [Fintype D] in
lemma tensor_imageUnits (V : I → D → Matrix H Z ℂ) (x y : I → D) :
    tensor (fun i => imageUnits (V i) (x i) (y i)) =
      imageUnits (fun d : I → D => Matrix.of fun (a : I → H) (b : I → Z) =>
        ∏ i, V i (d i) (a i) (b i)) x y := by
  ext a b
  simp only [tensor_apply, imageUnits, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, star_prod, ← Finset.prod_mul_distrib]
  exact Fintype.prod_sum (fun i z => V i (x i) (a i) z * star (V i (y i) (b i) z))

omit [DecidableEq H] [Fintype H] [DecidableEq D] in
lemma parallel_psd (V : I → D → Matrix H Z ℂ) (ρ : Matrix (I → D) (I → D) ℂ)
    (hp : ρ.PosSemidef) : (parallel (fun i => imageUnits (V i)) ρ).PosSemidef := by
  simp only [parallel, tensor_imageUnits]
  exact through_psd _ ρ hp

omit [DecidableEq H] in
lemma parallel_trace (K : I → D → D → Matrix H H ℂ)
    (h : ∀ i x y, (K i x y).trace = if x = y then 1 else 0)
    (ρ : Matrix (I → D) (I → D) ℂ) :
    (parallel K ρ).trace = ρ.trace := by
  simp only [parallel, through_apply, Matrix.trace_sum, Matrix.trace_smul, trace_tensor,
    h, Fintype.prod_boole, ← funext_iff, smul_eq_mul, mul_ite, mul_one, mul_zero]
  simp [Matrix.trace]

/-- A parallel channel acting on an arbitrary, possibly entangled input.
Only ordinary strong subadditivity is required for the entropy comparison. -/
theorem parallel_cond_le (ssa : StrongSubadditivity)
    (V : I → D → Matrix (R × E) Z ℂ) (h : ∀ i, Isometry (V i))
    (ρ : Matrix (I → D) (I → D) ℂ) (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    blockCond (parallel (fun i => imageUnits (V i)) ρ) ≤
      ∑ t, cond (through (imageUnits (V t)) (slot t ρ)) := by
  let K := fun i => imageUnits (V i)
  have hh : ∀ i x y, (K i x y).trace = if x = y then 1 else 0 := h
  have htr := (parallel_trace K hh ρ).trans ht
  have hb := blockCond_le_sum ssa (parallel K ρ) (parallel_psd V ρ hp) htr
  simp_rw [fun t => slot_parallel t K hh ρ] at hb
  exact hb

variable {A : Type} [Fintype A] [DecidableEq A]

/-- Fix a purification of one sender's input. The free input D belongs to
the other sender. E can be either leg of a Stinespring isometry, with Z
the discarded leg. -/
def fixSender (V : A × D → Matrix E Z ℂ) (ψ : Matrix R A ℂ) :
    D → Matrix (R × E) Z ℂ :=
  fun x => Matrix.of fun p z => (∑ a, ψ p.1 a • V (a,x)) p.2 z

omit [DecidableEq R] [DecidableEq E] [Fintype D] [DecidableEq D] [DecidableEq A] in
lemma fixSender_trace (V : A × D → Matrix E Z ℂ) (ψ : Matrix R A ℂ) (x y : D) :
    (fixSender V ψ x * (fixSender V ψ y)ᴴ).trace =
      ∑ r, ((∑ a, ψ r a • V (a,x)) * (∑ a, ψ r a • V (a,y))ᴴ).trace := by
  simp only [Matrix.trace, Fintype.sum_prod_type, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, fixSender, Matrix.of_apply]

omit [DecidableEq R] [DecidableEq E] [Fintype D] in
lemma fixSender_isometry (V : A × D → Matrix E Z ℂ) (hV : Isometry V)
    (ψ : Matrix R A ℂ) (hψ : (ψ * ψᴴ).trace = 1) :
    Isometry (fixSender V ψ) := by
  intro x y
  unfold Isometry at hV
  rw [fixSender_trace]
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul]
  simp only [Matrix.sum_mul, Matrix.smul_mul]
  simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, hV,
    Prod.mk.injEq, ite_and, smul_eq_mul]
  by_cases he : x = y
  · simpa [he, Matrix.trace, Matrix.mul_apply, Finset.mul_sum] using hψ
  · simp [he]

omit [DecidableEq R] [DecidableEq A] [Fintype A] in
/-- A product of local purifications is a purification of the tensor of
their reduced input states (transpose convention for reference rows). -/
lemma product_purification (ψ : I → Matrix R A ℂ) :
    let Ψ : Matrix (I → R) (I → A) ℂ :=
      Matrix.of fun r x => ∏ i, ψ i (r i) (x i)
    Ψᴴ * Ψ = tensor (fun i => (ψ i)ᴴ * ψ i) := by
  dsimp only
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    tensor_apply, star_prod, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i r => star (ψ i r (x i)) * ψ i r (y i))).symm

/-- Product-input entropy comparison for either leg of the dilation.
For the environment leg this is the own cut in Theorem 1(1). For the
receiver leg this is the conditional entropy in Theorem 1(2). -/
theorem product_cond_le (ssa : StrongSubadditivity)
    (V : A × D → Matrix E Z ℂ) (hV : Isometry V)
    (ψ : I → Matrix R A ℂ) (hψ : ∀ i, (ψ i * (ψ i)ᴴ).trace = 1)
    (ρ : Matrix (I → D) (I → D) ℂ) (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    blockCond (parallel (fun i => imageUnits (fixSender V (ψ i))) ρ) ≤
      ∑ t, cond (through (imageUnits (fixSender V (ψ t))) (slot t ρ)) :=
  parallel_cond_le ssa (fun i => fixSender V (ψ i))
    (fun i => fixSender_isometry V hV _ (hψ i)) ρ hp ht

/-- A scalar block cut and its one-use values arise by fixing one sender's
local purifications in the same Stinespring isometry, with the other sender
in state ρ. This is a representation hypothesis only, with no inequality. -/
def RealizesCut (c : ℝ) (f : I → ℝ) : Prop :=
  ∃ (A D R E Z : Type) (_inst0 : Fintype A) (_inst1 : DecidableEq A) (_inst2 : Fintype D)
    (_inst3 : DecidableEq D) (_inst4 : Fintype R) (_inst5 : DecidableEq R) (_inst6 : Fintype E)
    (_inst7 : DecidableEq E) (_inst8 : Fintype Z)
    (V : A × D → Matrix E Z ℂ) (ψ : I → Matrix R A ℂ) (ρ : Matrix (I → D) (I → D) ℂ),
    Isometry V ∧ (∀ i, (ψ i * (ψ i)ᴴ).trace = 1) ∧ ρ.PosSemidef ∧ ρ.trace = 1 ∧
    c = blockCond (parallel (fun i => imageUnits (fixSender V (ψ i))) ρ) ∧
    ∀ t, f t = cond (through (imageUnits (fixSender V (ψ t))) (slot t ρ))

theorem RealizesCut.le_sum (ssa : StrongSubadditivity)
    {c : ℝ} {f : I → ℝ} (w : RealizesCut c f) : c ≤ ∑ t, f t := by
  obtain ⟨A,D,R,E,Z,fa,da,fd,dd,fr,dr,fe,de,fz,V,ψ,ρ,hV,hψ,hp,ht,rfl,hf⟩ := w
  rw [funext hf]
  exact product_cond_le ssa V hV ψ hψ ρ hp ht

end InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion.Parallel
