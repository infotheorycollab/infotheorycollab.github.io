module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents
open Finset
open scoped ComplexConjugate

variable {J X : Type} [Fintype J] [Fintype X]

def energy (p : J → ℝ) (v : J → ℂ) : ℝ :=
  ∑ j, p j * ‖v j‖^2

def overlap (p : J → ℝ) (a v : J → ℂ) : ℂ :=
  ∑ j, (p j : ℂ) * (conj (a j) * v j)

/-- Quadratic form of the effect. Division at zero implements the zero effect. -/
def effect (p : J → ℝ) (a v : J → ℂ) : ℝ :=
  ‖overlap p a v‖^2 / energy p a

theorem energy_nonneg {p : J → ℝ} (hp : ∀ j, 0 ≤ p j) (a : J → ℂ) :
    0 ≤ energy p a := sum_nonneg fun j _ => mul_nonneg (hp j) (sq_nonneg _)

theorem overlap_bound {p : J → ℝ} (hp : ∀ j, 0 ≤ p j) (a v : J → ℂ) :
    ‖overlap p a v‖^2 ≤ energy p a * energy p v := by
  let f : J → ℂ := fun j => (p j : ℂ) * (conj (a j) * v j)
  calc
    _ ≤ (∑ j, ‖f j‖)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ _ := by
      unfold energy
      refine sum_sq_le_sum_mul_sum_of_sq_le_mul univ
        (fun j _ => mul_nonneg (hp j) (sq_nonneg _))
        (fun j _ => mul_nonneg (hp j) (sq_nonneg _)) ?_
      intro j _
      simp only [f,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hp j),
        Complex.norm_conj]
      exact le_of_eq (by ring)

theorem effect_bounds {p : J → ℝ} (hp : ∀ j, 0 ≤ p j) (a v : J → ℂ) :
    effect p a v ∈ Set.Icc 0 (energy p v) := by
  constructor
  · exact div_nonneg (sq_nonneg _) (energy_nonneg hp a)
  rcases (energy_nonneg hp a).eq_or_lt with h|h
  · simpa [effect, ← h] using energy_nonneg hp v
  exact (div_le_iff₀ h).mpr ((overlap_bound hp a v).trans_eq (mul_comm _ _))

theorem effect_pure {p : J → ℝ} (hp : ∀ j, 0 ≤ p j) (a : J → ℂ) :
    effect p a a = energy p a := by
  have he : overlap p a a = (energy p a : ℂ) := by
    simp only [overlap,energy,Complex.ofReal_sum,Complex.ofReal_mul,
      Complex.ofReal_pow,Complex.conj_mul']
  rw [effect,he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (energy_nonneg hp a)]
  rcases (energy_nonneg hp a).eq_or_lt with h|h
  · simp [← h]
  rw [sq,mul_div_cancel_right₀ _ h.ne']

structure Partition (X J : Type) [Fintype X] where
  w : X → J → ℝ
  pos : ∀ x j, 0 ≤ w x j
  budget : ∀ j, ∑ x, w x j ≤ 1

variable (P : Partition X J)

def residual (a v : J → ℂ) : ℝ :=
  (∑ j, ‖v j‖^2) - ∑ x, effect (P.w x) a v

theorem sum_energy (v : J → ℂ) :
    ∑ x, energy (P.w x) v = ∑ j, (∑ x, P.w x j)*‖v j‖^2 := by
  unfold energy
  rw [sum_comm]
  simp_rw [sum_mul]

theorem residual_nonneg (a v : J → ℂ) : 0 ≤ residual P a v := by
  apply sub_nonneg.mpr
  calc
    _ ≤ ∑ x, energy (P.w x) v :=
      sum_le_sum fun x _ => (effect_bounds (P.pos x) a v).2
    _ ≤ _ := by
      rw [sum_energy]
      exact sum_le_sum fun j _ => mul_le_of_le_one_left (sq_nonneg _) (P.budget j)

theorem residual_pure (a : J → ℂ) :
    residual P a a = ∑ j, (1-∑ x, P.w x j)*‖a j‖^2 := by
  unfold residual
  have h (x : X) := effect_pure (P.pos x) a
  simp_rw [h]
  rw [sum_energy, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by ring

theorem povm_form (a v : J → ℂ) :
    (∀ x, 0 ≤ effect (P.w x) a v) ∧ 0 ≤ residual P a v ∧
    residual P a v + (∑ x, effect (P.w x) a v) = ∑ j, ‖v j‖^2 :=
  ⟨fun x => (effect_bounds (P.pos x) a v).1, residual_nonneg P a v,
    sub_add_cancel _ _⟩

open Matrix
open scoped ComplexOrder

abbrev Op (J : Type) := Matrix J J ℂ

def quad (A : Op J) (v : J → ℂ) := star v ⬝ᵥ A *ᵥ v

def ket (v : J → ℂ) := vecMulVec v (star v)

theorem ket_act (u v : J → ℂ) : ket u *ᵥ v = (star u ⬝ᵥ v) • u := by
  ext i
  simp [ket, vecMulVec_mulVec, mul_comm]

theorem ket_quad (u v : J → ℂ) : quad (ket u) v = (‖star u ⬝ᵥ v‖ ^ 2 : ℝ) := by
  rw [quad, ket_act, dotProduct_smul, smul_eq_mul, star_dotProduct v u,
    Complex.ofReal_pow, ← Complex.conj_mul', mul_comm]
  rfl

omit [Fintype J] in
theorem ket_pos (u : J → ℂ) : (ket u).PosSemidef :=
  posSemidef_vecMulVec_self_star _

theorem ket_scaled_rank (c : ℂ) (u : J → ℂ) : (c • ket u).rank ≤ 1 := by
  have h : c • ket u = vecMulVec (c • u) (star u) := by
    ext i j
    simp [ket]
  rw [h]
  exact rank_vecMulVec_le _ _

theorem quad_sum (A : X → Op J) (v : J → ℂ) :
    quad (∑ x, A x) v = ∑ x, quad (A x) v := by
  have h : (∑ x, A x) *ᵥ v = ∑ x, A x *ᵥ v := by
    ext i
    simp only [mulVec, dotProduct, Matrix.sum_apply, sum_mul, Finset.sum_apply]
    rw [sum_comm]
  simp only [quad, h, dotProduct_sum]

def weighted (p : J → ℝ) (a : J → ℂ) := fun j => (p j : ℂ) * a j

theorem weighted_overlap (p : J → ℝ) (a v : J → ℂ) :
    star (weighted p a) ⬝ᵥ v = overlap p a v := by
  simp [weighted, dotProduct, overlap, mul_comm, mul_left_comm]

theorem weighted_pair (p : J → ℝ) (a : J → ℂ) :
    star a ⬝ᵥ weighted p a = (energy p a : ℂ) := by
  simp only [weighted, dotProduct, energy, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_pow, Pi.star_apply, Complex.star_def]
  exact sum_congr rfl fun j _ => by rw [mul_left_comm, Complex.conj_mul']

def member (p : J → ℝ) (a : J → ℂ) : Op J :=
  ((energy p a : ℂ)⁻¹) • ket (weighted p a)

theorem member_quad (p : J → ℝ) (a v : J → ℂ) :
    quad (member p a) v = (effect p a v : ℂ) := by
  rw [member, quad, smul_mulVec, dotProduct_smul, smul_eq_mul, ← quad, ket_quad,
    weighted_overlap, effect, Complex.ofReal_div, div_eq_mul_inv, mul_comm]

theorem member_pos {p : J → ℝ} (hp : ∀ j, 0 ≤ p j) (a : J → ℂ) :
    (member p a).PosSemidef :=
  (ket_pos _).smul (by rw [← Complex.ofReal_inv]; apply Complex.zero_le_real.mpr; exact inv_nonneg.mpr (energy_nonneg hp a))

variable [DecidableEq J]

def remainder (M : X → Op J) := 1 - ∑ x, M x

theorem remainder_quad (M : X → Op J) (v : J → ℂ) :
    quad (remainder M) v = star v ⬝ᵥ v - ∑ x, quad (M x) v := by
  rw [← quad_sum, remainder, quad, sub_mulVec, one_mulVec, dotProduct_sub, quad]

omit [Fintype J] in
theorem remainder_hermitian (M : X → Op J) (h : ∀ x, (M x).PosSemidef) :
    (remainder M).IsHermitian := by
  simp only [remainder, IsHermitian, conjTranspose_sub, conjTranspose_one,
    conjTranspose_sum, fun x => (h x).isHermitian.eq]

def pou (a : J → ℂ) (x : X) := member (P.w x) a

theorem pou_quad (a v : J → ℂ) :
    quad (remainder (pou P a)) v = (residual P a v : ℂ) := by
  simp only [remainder_quad, pou, member_quad, residual, Complex.ofReal_sub,
    Complex.ofReal_sum, Complex.ofReal_pow, dotProduct, Pi.star_apply, Complex.star_def,
    Complex.conj_mul']

/-- The distinguished pure-state label carries the unused part of the identity. -/
def IsMeasurement (A : Op J) (M : X → Op J) :=
  A.PosSemidef ∧ (∀ x, (M x).PosSemidef) ∧ A + ∑ x, M x = 1

/-- Lemma 1(c), in the prescribed coordinates, including zero-weight outcomes. -/
theorem universal_partition (a : J → ℂ) :
    IsMeasurement (remainder (pou P a)) (pou P a) ∧
    (∀ x, (pou P a x).rank ≤ 1) ∧
    (∀ x, energy (P.w x) a = 0 → pou P a x = 0) ∧
    quad (remainder (pou P a)) a =
      ((∑ j, (1 - ∑ x, P.w x j) * ‖a j‖ ^ 2 : ℝ) : ℂ) := by
  have h x : (pou P a x).PosSemidef := member_pos (P.pos x) _
  refine ⟨⟨?_, h, sub_add_cancel _ _⟩, fun x => ket_scaled_rank _ _, ?_, ?_⟩
  · refine posSemidef_iff_dotProduct_mulVec.mpr ⟨remainder_hermitian _ h, fun v => ?_⟩
    rw [← quad, pou_quad]
    exact Complex.zero_le_real.mpr (residual_nonneg _ _ _)
  · intro x hx
    simp [pou, member, hx]
  · rw [pou_quad, residual_pure]

open scoped MatrixOrder

def trim (A : Op J) (a : J → ℂ) := (quad A a)⁻¹ • ket (A *ᵥ a)

omit [DecidableEq J] in
theorem trim_pos {A : Op J} (hA : A.PosSemidef) (a : J → ℂ) :
    (trim A a).PosSemidef := by
  have h : 0 ≤ quad A a := hA.dotProduct_mulVec_nonneg a
  exact (ket_pos _).smul (inv_nonneg.mpr h)

omit [DecidableEq J] in
theorem trim_quad {A : Op J} (hA : A.PosSemidef) (a : J → ℂ) :
    quad (trim A a) a = quad A a := by
  have h : star (A *ᵥ a) ⬝ᵥ a = quad A a := by
    rw [star_mulVec, hA.isHermitian.eq, ← dotProduct_mulVec, quad]
  rw [trim, quad, smul_mulVec, ket_act, h, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, ← quad]
  by_cases hz : quad A a = 0
  · simp [hz]
  · exact inv_mul_cancel_left₀ hz _

/-- Compress an effect to its response to the pure state. The residual
is the pullback of the original form by a rank-one perturbation of identity. -/
theorem trim_le {A : Op J} (hA : A.PosSemidef) (a : J → ℂ) : trim A a ≤ A := by
  let c := (quad A a)⁻¹
  let T := c • vecMulVec a (star (A *ᵥ a))
  have he : A * T = trim A a := by
    rw [show T = c • vecMulVec a (star (A *ᵥ a)) from rfl, Matrix.mul_smul, mul_vecMulVec]
    rfl
  have hd : Tᴴ * A = trim A a := by
    rw [← hA.isHermitian.eq, ← conjTranspose_mul, he, (trim_pos hA a).isHermitian.eq, hA.isHermitian.eq]
  have hk : trim A a * T = trim A a := by
    have h : star (A *ᵥ a) ⬝ᵥ a = quad A a := by
      rw [star_mulVec, hA.isHermitian.eq, ← dotProduct_mulVec, quad]
    unfold trim ket T c
    rw [Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec, h, vecMulVec_smul,
      smul_smul, smul_smul]
    by_cases hz : quad A a = 0
    · simp [hz]
    · rw [mul_assoc, inv_mul_cancel₀ hz, mul_one]
  have h := hA.conjTranspose_mul_mul_same (1 - T)
  rw [conjTranspose_sub, conjTranspose_one, sub_mul, one_mul, hd, Matrix.mul_sub,
    mul_one, sub_mul, he, hk, sub_self, sub_zero] at h
  exact Matrix.le_iff.mpr h

open scoped Matrix.Norms.L2Operator

theorem tr_mono {A Y Z : Op J} (hA : A.PosSemidef) (h : Y ≤ Z) :
    (Y * A).trace.re ≤ (Z * A).trace.re := by
  let S := CFC.sqrt A
  have hs : Sᴴ = S := (CFC.sqrt_nonneg A).isSelfAdjoint
  have hS : S * S = A := CFC.sqrt_mul_sqrt_self _ hA.nonneg
  have k := ((Matrix.le_iff.mp h).conjTranspose_mul_mul_same S).trace_nonneg
  rw [hs, trace_mul_cycle, hS, trace_mul_comm, sub_mul,
    trace_sub] at k
  exact sub_nonneg.mp (Complex.le_def.mp k).1

def feasible (X J : Type) [Fintype X] [DecidableEq J] : Set (X → Op J) :=
  { M | (∀ x, 0 ≤ M x) ∧ ∑ x, M x ≤ 1 }

omit [Fintype J] in
theorem feasible_iff (M : X → Op J) :
    M ∈ feasible X J ↔ IsMeasurement (remainder M) M := by
  simp only [feasible, Set.mem_ofPred_eq, IsMeasurement, remainder,
    ← Matrix.nonneg_iff_posSemidef, sub_nonneg, sub_add_cancel, true_and, and_comm]

theorem feasible_compact : IsCompact (feasible X J) := by
  have hc : IsClosed (feasible X J) := by
    change IsClosed ({M : X → Op J | 0 ≤ M} ∩ {M | ∑ x, M x ≤ 1})
    exact (isClosed_le continuous_const continuous_id).inter (isClosed_le
      (continuous_finsetSum _ fun x _ => continuous_apply x) continuous_const)
  apply (isCompact_closedBall (0 : X → Op J) 1).of_isClosed_subset hc
  intro M hM
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro x
  rw [CStarAlgebra.norm_le_one_iff_of_nonneg _ (hM.1 x)]
  exact (single_le_sum (f := M) (fun y _ => hM.1 y) (mem_univ x)).trans hM.2

def risk (a : J → ℂ) (ρ : X → Op J) (w : ℝ) (p : X → ℝ) (M : X → Op J) :=
  w * (quad (remainder M) a).re + ∑ x, p x * ((M x * ρ x).trace).re

theorem risk_min (a : J → ℂ) (ρ : X → Op J) (w : ℝ) (p : X → ℝ) :
    ∃ M ∈ feasible X J, ∀ N ∈ feasible X J, risk a ρ w p M ≤ risk a ρ w p N := by
  have h0 : (0 : X → Op J) ∈ feasible X J := by simp [feasible]
  suffices h : Continuous (risk a ρ w p) by
    obtain ⟨M, hm, hl⟩ := feasible_compact.exists_isMinOn ⟨_, h0⟩ h.continuousOn
    exact ⟨M, hm, fun _ hN => hl hN⟩
  unfold risk remainder quad trace dotProduct mulVec
  simp only [diag_apply, Matrix.mul_apply]
  fun_prop

omit [DecidableEq J] in
theorem trace_ket (A : Op J) (a : J → ℂ) : (A * ket a).trace = quad A a := by
  simp only [ket, mul_vecMulVec, trace, diag_apply, vecMulVec_apply, quad, dotProduct]
  exact sum_congr rfl fun i _ => mul_comm _ _

theorem trim_feasible {M : X → Op J} (hM : M ∈ feasible X J) (a : J → ℂ) :
    (fun x => trim (M x) a) ∈ feasible X J :=
  ⟨fun x => (trim_pos (hM.1 x).posSemidef _).nonneg,
    (sum_le_sum fun x _ => trim_le (hM.1 x).posSemidef a).trans hM.2⟩

theorem trim_risk {M : X → Op J} (hM : M ∈ feasible X J) (a : J → ℂ)
    {ρ : X → Op J} (hρ : ∀ x, (ρ x).PosSemidef) (w : ℝ) {p : X → ℝ}
    (hp : ∀ x, 0 ≤ p x) :
    risk a ρ w p (fun x => trim (M x) a) ≤ risk a ρ w p M := by
  have h x := trim_quad (hM.1 x).posSemidef a
  simp only [risk, remainder_quad, h]
  exact add_le_add le_rfl (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    (tr_mono (hρ x) (trim_le (hM.1 x).posSemidef _)) (hp x))

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
