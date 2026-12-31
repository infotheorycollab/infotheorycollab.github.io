module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Symmetry

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {J X : Type} [Fintype J] [Fintype X]
variable {A B M : Op J}

def Q (A : Op J) (u : J → ℂ) := (quad A u).re
def pairing (v u : J → ℂ) := (star v ⬝ᵥ u).re

theorem quad_real (hA : A.PosSemidef) (u : J → ℂ) : quad A u = (Q A u : ℂ) := by
  have h : 0 ≤ quad A u := hA.dotProduct_mulVec_nonneg _
  exact Complex.ext rfl (Complex.nonneg_iff.mp h).2.symm

theorem Q_nonneg (hA : A.PosSemidef) (u : J → ℂ) : 0 ≤ Q A u :=
  (Complex.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg u)).1

theorem Q_mono (h : A ≤ B) (u : J → ℂ) : Q A u ≤ Q B u := by
  have h' := Q_nonneg (Matrix.le_iff.mp h) u
  rwa [Q, quad, sub_mulVec, dotProduct_sub, Complex.sub_re, sub_nonneg] at h'

theorem Q_sum (ρ : X → Op J) (a : J → ℂ) : Q (∑ x, ρ x) a = ∑ x, Q (ρ x) a := by
  simp only [Q, quad_sum, Complex.re_sum]

theorem Q_add (A B : Op J) (a : J → ℂ) : Q (A + B) a = Q A a + Q B a := by
  simp only [Q, quad, add_mulVec, dotProduct_add, Complex.add_re]

theorem Q_scale (t : ℝ) (A : Op J) (a : J → ℂ) : Q ((t : ℂ) • A) a = t * Q A a := by
  simp [Q, quad, smul_mulVec, dotProduct_smul]

theorem pairing_comm (u v : J → ℂ) : pairing u v = pairing v u := by
  rw [pairing, star_dotProduct, Complex.star_def, Complex.conj_re, pairing]

theorem square_expand (hA : A.IsHermitian) (u v : J → ℂ) (t : ℝ) :
    Q A (u - (t : ℂ) • v) = Q A u - 2 * t * pairing u (A *ᵥ v) + t^2 * Q A v := by
  have h := hA.star_dotProduct_mulVec_comm u v
  simp only [Q, quad, pairing, star_sub, star_smul, mulVec_sub, mulVec_smul,
    sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, ← h, Complex.star_def, Complex.conj_ofReal, Complex.sub_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re]
  ring

variable [DecidableEq J]

theorem inverse_apply (hA : A.PosDef) (v : J → ℂ) : A *ᵥ (A⁻¹ *ᵥ v) = v := by
  rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hA.isUnit), one_mulVec]

theorem inverse_value (hA : A.PosDef) (v : J → ℂ) : Q A (A⁻¹ *ᵥ v) = Q A⁻¹ v := by
  change pairing _ _ = pairing _ _
  rw [inverse_apply hA, pairing_comm]

theorem square_bound (hA : A.PosDef) (u v : J → ℂ) (t : ℝ) :
    2 * t * pairing v u ≤ Q A u + t^2 * Q A⁻¹ v := by
  have h := Q_nonneg hA.posSemidef (u - (t : ℂ) • (A⁻¹ *ᵥ v))
  rw [square_expand hA.isHermitian, inverse_apply hA, inverse_value hA, pairing_comm] at h
  linarith

theorem split_bound (hA : A.PosDef) (u v : J → ℂ) {t b : ℝ}
    (ht : 0 < t) (hu : Q A u ≤ t * b) :
    2 * pairing v u ≤ b + t * Q A⁻¹ v := by
  apply le_of_mul_le_mul_left _ ht
  nlinarith only [hu, square_bound hA u v t]

theorem inverse_antitone (hA : A.PosDef) (hB : B.PosDef) (hle : A ≤ B) :
    B⁻¹ ≤ A⁻¹ := by
  apply Matrix.le_iff.mpr
  apply PosSemidef.of_dotProduct_mulVec_nonneg (hA.inv.isHermitian.sub hB.inv.isHermitian)
  intro v
  have h := square_bound hA (B⁻¹ *ᵥ v) v 1
  have k := Q_mono hle (B⁻¹ *ᵥ v)
  rw [inverse_value hB] at k
  rw [sub_mulVec, dotProduct_sub, ← quad, ← quad, quad_real hA.inv.posSemidef,
    quad_real hB.inv.posSemidef, ← Complex.ofReal_sub, Complex.zero_le_real]
  change 2 * 1 * Q B⁻¹ v ≤ _ at h
  linarith

theorem effect_cost (hM : M.PosSemidef) (hA : A.PosSemidef) (a : J → ℂ) :
    Q A (M *ᵥ a) ≤ Q M a * (M * A).trace.re := by
  rcases (Q_nonneg hM a).eq_or_lt with h|h
  · have hz := hM.dotProduct_mulVec_zero_iff.mp ((quad_real hM a).trans (by simp [← h]))
    simp [hz, Q, quad] at *
  have k := tr_mono hA (trim_le hM a)
  rw [trim, Matrix.smul_mul, trace_smul, trace_mul_comm, trace_ket, quad_real hM,
    ← Complex.ofReal_inv, smul_eq_mul, Complex.re_ofReal_mul] at k
  exact (inv_mul_le_iff₀ h).mp k

theorem effect_square (hM : M.PosSemidef) (h : M ≤ 1) (a : J → ℂ) :
    Q 1 (M *ᵥ a) ≤ Q M a := by
  have k : M * M ≤ M := CStarAlgebra.mul_self_le_of_nonneg_of_norm_le_one hM.nonneg
    ((CStarAlgebra.norm_le_one_iff_of_nonneg _ hM.nonneg).mpr h)
  rw [Q, quad, one_mulVec, star_mulVec, hM.isHermitian.eq, ← dotProduct_mulVec,
    mulVec_mulVec]
  exact Q_mono k _

omit [Fintype J] in
theorem member_le {M : X → Op J} (hM : M ∈ feasible X J) (x : X) : M x ≤ 1 :=
  (single_le_sum (f := M) (fun y _ => hM.1 y) (mem_univ x)).trans hM.2

omit [Fintype J] in
theorem remainder_le {M : X → Op J} (hM : M ∈ feasible X J) : remainder M ≤ 1 :=
  sub_le_self _ (sum_nonneg fun y _ => hM.1 y)

theorem pairing_split (M : X → Op J) (a v : J → ℂ) :
    pairing v a = pairing v (remainder M *ᵥ a) + ∑ x, pairing v (M x *ᵥ a) := by
  simp only [pairing, remainder, sub_mulVec, one_mulVec, sum_mulVec, dotProduct_sub,
    dotProduct_sum, Complex.sub_re, Complex.re_sum, sub_add_cancel]

/-- Common quadratic converse. Each effect supplies its response to a single
input vector. Completing the square separately gives a single inverse sum. -/
theorem quadratic_bound (a : J → ℂ) (M : X → Op J) (B : X → Op J)
    (hB : ∀ x, (B x).PosDef) (t₀ b₀ : ℝ) (t b : X → ℝ)
    (ht₀ : 0 < t₀) (ht : ∀ x, 0 < t x)
    (h₀ : Q 1 (remainder M *ᵥ a) ≤ t₀ * b₀)
    (hx : ∀ x, Q (B x) (M x *ᵥ a) ≤ t x * b x) :
    Q (((t₀ : ℂ) • (1 : Op J) + ∑ x, (t x : ℂ) • (B x)⁻¹)⁻¹) a ≤ b₀ + ∑ x, b x := by
  let T := (t₀ : ℂ) • (1 : Op J) + ∑ x, (t x : ℂ) • (B x)⁻¹
  have hS : 0 ≤ ∑ x, (t x : ℂ) • (B x)⁻¹ :=
    sum_nonneg fun x _ => ((hB x).inv.posSemidef.smul (Complex.zero_le_real.mpr (ht x).le)).nonneg
  have hT : T.PosDef := (PosDef.one.smul (Complex.zero_lt_real.mpr ht₀)).add_posSemidef hS.posSemidef
  let v := T⁻¹ *ᵥ a
  have hp := split_bound PosDef.one _ v ht₀ h₀
  rw [inv_one] at hp
  have hk := sum_le_sum (s := univ) fun x _ => split_bound (hB x) _ v (ht x) (hx x)
  rw [← mul_sum, sum_add_distrib] at hk
  have hq : t₀ * Q 1 v + ∑ x, t x * Q (B x)⁻¹ v = Q T⁻¹ a := by
    rw [← inverse_value hT a]
    change _ = Q T v
    simp only [T, Q_add, Q_scale, Q_sum]
  have hv : pairing v a = Q T⁻¹ a := pairing_comm _ _
  rw [pairing_split M] at hv
  change Q T⁻¹ a ≤ _
  linarith only [hp, hk, hq, hv]

theorem trace_pos (hM : M.PosSemidef) (hA : A.PosSemidef) :
    0 ≤ (M * A).trace.re := by
  simpa using tr_mono hA hM.nonneg

theorem quadratic_cost {M : X → Op J} (hM : M ∈ feasible X J)
    (a : J → ℂ) (ha : star a ⬝ᵥ a = 1) (ρ : X → Op J) (hρ : ∀ x, (ρ x).PosDef) :
    Q ((1 + ∑ x, (ρ x)⁻¹)⁻¹) a ≤ risk a ρ 1 (fun _ => 1) M := by
  have h₀ := ((feasible_iff M).mp hM).1
  have h₁ : Q 1 a = 1 := by simp [Q, quad, ha]
  have h x : Q (ρ x) (M x *ᵥ a) ≤ 1 * (M x * ρ x).trace.re :=
    (effect_cost (hM.1 x).posSemidef (hρ x).posSemidef a).trans
      (mul_le_mul_of_nonneg_right ((Q_mono (member_le hM x) a).trans_eq h₁)
        (trace_pos (hM.1 x).posSemidef (hρ x).posSemidef))
  simpa [risk, Q] using quadratic_bound a M ρ hρ 1 (Q (remainder M) a)
    (fun _ => 1) (fun x => (M x * ρ x).trace.re) one_pos (fun _ => one_pos)
    (by rw [one_mul]; exact effect_square h₀ (remainder_le hM) a) h

/-- The unconditional harmonic lower bound for every measurement.
No commutativity or normalization of the mixed operators is needed. -/
theorem harmonic_cost [Nonempty X] {M : X → Op J} (hM : M ∈ feasible X J)
    (a : J → ℂ) (ha : star a ⬝ᵥ a = 1) (ρ : X → Op J)
    (hρ : ∀ x, (ρ x).PosDef) (hle : ∀ x, ρ x ≤ 1) :
    (Fintype.card X : ℝ) / (Fintype.card X + 1 : ℝ) * Q ((∑ x, (ρ x)⁻¹)⁻¹) a ≤
    risk a ρ 1 (fun _ => 1) M := by
  let S := ∑ x, (ρ x)⁻¹
  let k : ℝ := Fintype.card X
  have hk : 0 < k := by unfold k; positivity
  have hS : S.PosDef := posDef_sum univ_nonempty fun x _ => (hρ x).inv
  have hI : (1 + S).PosDef := PosDef.one.add hS
  let u := S⁻¹ *ᵥ a
  have hl : k * Q 1 u ≤ Q S u := by
    have h (x : X) := Q_mono (inverse_antitone (hρ x) PosDef.one (hle x)) u
    simpa [S, k, Q_sum] using (sum_le_sum (s := univ) fun x _ => h x)
  have hv : Q S u = Q S⁻¹ a := inverse_value hS a
  have hw : pairing a u = Q S⁻¹ a := rfl
  have hd := square_bound hI u a ((k + 1) / k)
  rw [Q_add, hw] at hd
  field_simp at hd
  apply le_trans _ (quadratic_cost hM a ha ρ hρ)
  change k / (k + 1) * Q S⁻¹ a ≤ Q (1 + S)⁻¹ a
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < k + 1 by positivity)
  nlinarith only [hd, mul_le_mul_of_nonneg_left hl hk.le,
    congrArg (fun z : ℝ => k * (k + 1) * z) hv]

def resolvent (z : ℝ) (A : Op J) := 1 + (z : ℂ) • A

omit [Fintype J] in
theorem resolvent_pos {z : ℝ} (hz : 0 ≤ z) (hA : A.PosSemidef) :
    (resolvent z A).PosDef :=
  PosDef.one.add_posSemidef (hA.smul (Complex.zero_le_real.mpr hz))

theorem individual_cost (hM : M.PosSemidef) (hm : M ≤ 1) (hA : A.PosSemidef)
    (a : J → ℂ) {z C : ℝ} (hz : 0 < z) (hC : 0 < C)
    (he : (M * A).trace.re ≤ z⁻¹ * C) :
    Q (resolvent z A) (M *ᵥ a) ≤ (1 + C) * Q M a ∧
    Q M a ≤ (1 + C) * Q (resolvent z A)⁻¹ a := by
  have hb : Q (resolvent z A) (M *ᵥ a) ≤ (1 + C) * Q M a := by
    rw [resolvent, Q_add, Q_scale]
    have k : z * (M * A).trace.re ≤ C := (le_inv_mul_iff₀ hz).mp he
    have hl := mul_le_mul_of_nonneg_left (effect_cost hM hA a) hz.le
    nlinarith only [effect_square hM hm a, hl, mul_le_mul_of_nonneg_left k (Q_nonneg hM a)]
  refine ⟨hb, ?_⟩
  have hk := split_bound (resolvent_pos hz.le hA) _ a (by positivity) hb
  change 2 * Q M a ≤ _ at hk
  linarith

theorem risk_parts {M : X → Op J} (hM : M ∈ feasible X J) (a : J → ℂ)
    {ρ : X → Op J} (hρ : ∀ x, (ρ x).PosSemidef) :
    Q (remainder M) a ≤ risk a ρ 1 (fun _ => 1) M ∧
    ∀ x, (M x * ρ x).trace.re ≤ risk a ρ 1 (fun _ => 1) M := by
  have h x := trace_pos (hM.1 x).posSemidef (hρ x)
  simp only [risk, one_mul]
  exact ⟨le_add_of_nonneg_right (sum_nonneg fun x _ => h x), fun x =>
    (single_le_sum (f := fun y => (M y * ρ y).trace.re) (fun y _ => h y)
      (mem_univ x)).trans (le_add_of_nonneg_left (Q_nonneg ((feasible_iff M).mp hM).1 a))⟩

/-- Finite quadratic converse for arbitrary upper bounds on the individual
resolvent expectations. This includes singular mixed operators. -/
theorem resolvent_converse {M : X → Op J} (hM : M ∈ feasible X J) (a : J → ℂ)
    {ρ : X → Op J} (hρ : ∀ x, (ρ x).PosSemidef) {z C : ℝ}
    (hz : 0 < z) (hC : 0 < C) (he : risk a ρ 1 (fun _ => 1) M ≤ z⁻¹ * C)
    (d : X → ℝ) (hd : ∀ x, 0 < d x) (hu : ∀ x, Q (resolvent z (ρ x))⁻¹ a ≤ d x) :
    Q ((((z⁻¹ : ℝ) : ℂ) • (1 : Op J) +
        ∑ x, (((1 + C) * d x : ℝ) : ℂ) • (resolvent z (ρ x))⁻¹)⁻¹) a ≤
      (Fintype.card X + 1 : ℝ) * (1 + C) := by
  obtain ⟨h₀, hx⟩ := risk_parts hM a hρ
  have h₁ := effect_square ((feasible_iff M).mp hM).1 (remainder_le hM) a
  have ht : 0 < 1 + C := by positivity
  have h x : Q (resolvent z (ρ x)) (M x *ᵥ a) ≤ (1 + C) * d x * (1 + C) := by
    obtain ⟨hs, hk⟩ := individual_cost (hM.1 x).posSemidef (member_le hM x) (hρ x)
      a hz hC ((hx x).trans he)
    rw [mul_comm _ (1 + C)]
    exact hs.trans (mul_le_mul_of_nonneg_left
      (hk.trans (mul_le_mul_of_nonneg_left (hu x) ht.le)) ht.le)
  apply (quadratic_bound a M _ (fun x => resolvent_pos hz.le (hρ x)) z⁻¹ C
    (fun x => (1 + C) * d x) (fun _ => 1 + C) (by positivity)
    (fun x => mul_pos ht (hd x)) (h₁.trans (h₀.trans he)) h).trans
  rw [sum_const, card_univ, nsmul_eq_mul]
  linarith

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
