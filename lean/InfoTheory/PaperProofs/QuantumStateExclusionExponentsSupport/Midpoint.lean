module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Reflection

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {J : Type} [Fintype J] [DecidableEq J]
variable {A B : Op J} {a : J → ℂ}

omit [DecidableEq J] in
theorem Q_positive (hA : A.PosDef) (ha : star a ⬝ᵥ a = 1) : 0 < Q A a :=
  (Complex.pos_iff.mp (hA.dotProduct_mulVec_pos (x := a)
    (by intro h; simp [h] at ha))).1

theorem reflection_inverse (ha : star a ⬝ᵥ a = 1) (A : Op J) :
    (sandwich (reflection a) A)⁻¹ = sandwich (reflection a) A⁻¹ := by
  rw [inverse_sandwich, show (reflection a)⁻¹ = reflection a from inv_eq_left_inv (reflection_invol ha)]

/-- The inverse relative operator on the cyclic vector. -/
theorem relative_inverse_action (ha : star a ⬝ᵥ a = 1) (hA : A.PosDef) :
    let S := CFC.sqrt A
    let K := relative A (sandwich (reflection a) A)
    K⁻¹ *ᵥ (S *ᵥ a) = (quad A a + quad A a) • (S⁻¹ *ᵥ a) - S *ᵥ a := by
  let S := CFC.sqrt A
  have hs : S.PosDef := sqrt_pd hA
  have hsq : S * S = A := CFC.sqrt_mul_sqrt_self _ hA.posSemidef.nonneg
  have hi : S⁻¹ * A = S := by
    exact (congrArg (fun C => S⁻¹ * C) hsq.symm).trans
      (by rw [← Matrix.mul_assoc, inv_mul_id hs, one_mul])
  have hb := reflection_pd ha hA
  change (S * (sandwich (reflection a) A)⁻¹ * S)⁻¹ *ᵥ (S *ᵥ a) = _
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_invol hb, mulVec_mulVec, Matrix.mul_assoc,
    Matrix.mul_assoc, inv_mul_id hs, mul_one, ← mulVec_mulVec, sandwich, ← mulVec_mulVec,
    reflection_fixes ha, ← mulVec_mulVec, reflection, sub_mulVec, add_mulVec, ket_act,
    one_mulVec, mulVec_sub, mulVec_add, mulVec_smul, mulVec_mulVec, hi, add_smul, quad]

theorem relative_action (ha : star a ⬝ᵥ a = 1) (hA : A.PosDef) :
    let S := CFC.sqrt A
    let K := relative A (sandwich (reflection a) A)
    (K + K⁻¹) *ᵥ (S *ᵥ a) =
      ((4 * Q A a * Q A⁻¹ a - 2 : ℝ) : ℂ) • (S *ᵥ a) := by
  let S := CFC.sqrt A
  let Z := reflection a
  let K := relative A (sandwich Z A)
  have hs : S.PosDef := sqrt_pd hA
  have hsq : S * S = A := CFC.sqrt_mul_sqrt_self _ hA.posSemidef.nonneg
  have hi : S * A⁻¹ = S⁻¹ := by
    exact (congrArg (fun C : Op J => S * C⁻¹) hsq.symm).trans
      (by rw [Matrix.mul_inv_rev, ← Matrix.mul_assoc,
        mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hs.isUnit), one_mul])
  have h₁ : A⁻¹ *ᵥ (Z *ᵥ (A *ᵥ a)) =
      (quad A a + quad A a) • (A⁻¹ *ᵥ a) - a := by
    rw [show Z = ket a + ket a - 1 from rfl, sub_mulVec, add_mulVec, one_mulVec, ket_act,
      mulVec_sub, mulVec_add, mulVec_smul, mulVec_mulVec _ A⁻¹, inv_mul_id hA, one_mulVec,
      add_smul, quad]
  have h₂ : S *ᵥ (Z *ᵥ (A⁻¹ *ᵥ a)) =
      (quad A⁻¹ a + quad A⁻¹ a) • (S *ᵥ a) - S⁻¹ *ᵥ a := by
    rw [show Z = ket a + ket a - 1 from rfl, sub_mulVec, add_mulVec, one_mulVec, ket_act,
      mulVec_sub, mulVec_add, mulVec_smul, mulVec_mulVec, hi, add_smul, quad]
  have h₃ : K *ᵥ (S *ᵥ a) =
      (quad A a + quad A a) • ((quad A⁻¹ a + quad A⁻¹ a) • (S *ᵥ a) - S⁻¹ *ᵥ a) - S *ᵥ a := by
    show (S * (sandwich (reflection a) A)⁻¹ * S) *ᵥ _ = _
    rw [reflection_inverse ha, ← mulVec_mulVec, mulVec_mulVec _ S S, hsq, ← mulVec_mulVec,
      sandwich, ← mulVec_mulVec, ← mulVec_mulVec, h₁, mulVec_sub, mulVec_smul,
      reflection_fixes ha, mulVec_sub, mulVec_smul, h₂]
  change (K + K⁻¹) *ᵥ (S *ᵥ a) = _
  rw [add_mulVec, h₃, relative_inverse_action ha hA, quad_real hA.posSemidef,
    quad_real hA.inv.posSemidef]
  funext j
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  push_cast
  ring

theorem Spectral.coordinate (D : Spectral A) (v : J → ℂ) (j : J) :
    (D.Uᴴ *ᵥ (A *ᵥ v)) j = (D.s j : ℂ) * (D.Uᴴ *ᵥ v) j := by
  have he := congrArg (fun C => D.Uᴴ * C) D.eq
  simp only [← Matrix.mul_assoc, D.left, one_mul] at he
  rw [mulVec_mulVec, he, ← mulVec_mulVec, diagR, mulVec_diagonal]

theorem Spectral.coordinate_inverse (D : Spectral A) (hA : A.PosDef)
    (hs : ∀ j, 0 < D.s j) (v : J → ℂ) (j : J) :
    (D.Uᴴ *ᵥ (A⁻¹ *ᵥ v)) j = (D.s j : ℂ)⁻¹ * (D.Uᴴ *ᵥ v) j := by
  have h := D.coordinate (A⁻¹ *ᵥ v) j
  rw [inverse_apply hA] at h
  rw [h, inv_mul_cancel_left₀ (by exact_mod_cast (hs j).ne')]

theorem Spectral.reciprocal (D : Spectral A) (hA : A.PosDef)
    (hs : ∀ j, 0 < D.s j) (v : J → ℂ) {c : ℝ}
    (hv : (A + A⁻¹) *ᵥ v = (c : ℂ) • v)
    (j : J) (hj : weights (D.Uᴴ *ᵥ v) j ≠ 0) : D.s j + (D.s j)⁻¹ = c := by
  have hk := congrArg (fun u => (D.Uᴴ *ᵥ u) j) hv
  simp only [add_mulVec, mulVec_add, Pi.add_apply, mulVec_smul, Pi.smul_apply, smul_eq_mul,
    D.coordinate, D.coordinate_inverse hA hs, ← add_mul] at hk
  have hn : (D.Uᴴ *ᵥ v) j ≠ 0 := by intro h; simp [weights, h] at hj
  exact_mod_cast mul_right_cancel₀ hn hk

theorem Spectral.sum_inverse (D : Spectral A) (hA : A.PosDef)
    (hs : ∀ j, 0 < D.s j) (v : J → ℂ) :
    ∑ j, weights (D.Uᴴ *ᵥ v) j * (D.s j)⁻¹ = Q A⁻¹ v := by
  have he : diagR (fun j => (D.s j)⁻¹) *ᵥ (D.Uᴴ *ᵥ v) = D.Uᴴ *ᵥ (A⁻¹ *ᵥ v) := by
    funext j
    rw [D.coordinate_inverse hA hs, diagR, mulVec_diagonal, Complex.ofReal_inv]
  rw [← Q_diagR, Q, quad, he, star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec,
    mulVec_mulVec _ D.U, D.right, one_mulVec]
  rfl

theorem Spectral.sum_weights (D : Spectral A) (v : J → ℂ) :
    (↑(∑ j, weights (D.Uᴴ *ᵥ v) j) : ℂ) = star v ⬝ᵥ v := by
  rw [← weights_sum, star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec,
    mulVec_mulVec, D.right, one_mulVec]

theorem relative_weight_sums (ha : star a ⬝ᵥ a = 1) (hA : A.PosDef)
    (D : Spectral (relative A (sandwich (reflection a) A))) (hs : ∀ j, 0 < D.s j) :
    let W := weights (D.Uᴴ *ᵥ (CFC.sqrt A *ᵥ a))
    ∑ j, W j = Q A a ∧ ∑ j, W j * (D.s j)⁻¹ = Q A a := by
  have hk := D.sum_weights (CFC.sqrt A *ᵥ a)
  rw [star_mulVec, sqrt_adj, ← dotProduct_mulVec, mulVec_mulVec _ (CFC.sqrt A) (CFC.sqrt A),
    CFC.sqrt_mul_sqrt_self _ hA.posSemidef.nonneg, ← quad, quad_real hA.posSemidef] at hk
  refine ⟨Complex.ofReal_injective hk, ?_⟩
  rw [D.sum_inverse (relative_pd hA (reflection_pd ha hA)) hs, Q, quad,
    relative_inverse_action ha hA, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    star_mulVec, sqrt_adj, ← dotProduct_mulVec, mulVec_mulVec, mul_nonsing_inv _
      ((isUnit_iff_isUnit_det _).mp (sqrt_pd hA).isUnit), one_mulVec, ha,
    ← dotProduct_mulVec, mulVec_mulVec, CFC.sqrt_mul_sqrt_self _ hA.posSemidef.nonneg,
    ← quad, mul_one, add_sub_cancel_right]
  rfl

omit [DecidableEq J] in
theorem reciprocal_reduction {s W : J → ℝ} {p t : ℝ} (ht : 0 < t)
    (h₁ : ∑ j, W j = p) (h₂ : ∑ j, W j * (s j)⁻¹ = p)
    (hp : ∀ j, W j ≠ 0 → s j = t ∨ s j = t⁻¹) (f : ℝ → ℝ) :
    ∑ j, W j * f (s j) = p / (t+1) * (t * f t + f t⁻¹) := by
  by_cases he : t = t⁻¹
  · calc
      _ = ∑ j, W j * f t := sum_congr rfl fun j _ => by
        by_cases hz : W j = 0
        · simp [hz]
        · rcases hp j hz with h|h
          · rw [h]
          · rw [h, ← he]
      _ = _ := by rw [← sum_mul, h₁, ← he]; field_simp
  apply mul_right_cancel₀ (sub_ne_zero.mpr he)
  calc
    _ = ∑ j, ((t * f t - t⁻¹ * f t⁻¹) * W j +
              (f t⁻¹ - f t) * (W j * (s j)⁻¹)) := by
      rw [sum_mul]
      refine sum_congr rfl fun j _ => ?_
      by_cases hz : W j = 0
      · simp [hz]
      rcases hp j hz with h|h
      · rw [h]; ring
      · rw [h, inv_inv]; ring
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, h₁, h₂]
      field_simp
      ring

theorem reciprocal_choice (ha : star a ⬝ᵥ a = 1) (hA : A.PosDef)
    (D : Spectral (relative A (sandwich (reflection a) A))) (hs : ∀ j, 0 < D.s j) :
    let W := weights (D.Uᴴ *ᵥ (CFC.sqrt A *ᵥ a))
    ∃ t : ℝ, 0 < t ∧ t + t⁻¹ = 4 * Q A a * Q A⁻¹ a - 2 ∧
      (∀ j, W j ≠ 0 → D.s j = t ∨ D.s j = t⁻¹) ∧
      ∀ f : ℝ → ℝ, ∑ j, W j * f (D.s j) = Q A a / (t + 1) * (t * f t + f t⁻¹) := by
  let W := weights (D.Uᴴ *ᵥ (CFC.sqrt A *ᵥ a))
  obtain ⟨h₁, h₂⟩ := relative_weight_sums ha hA D hs
  obtain ⟨k,hk⟩ : ∃ k, W k ≠ 0 := by
    by_contra! h
    have he : ∑ j, W j = 0 := sum_eq_zero (fun j _ => h j)
    exact (Q_positive hA ha).ne' (h₁.symm.trans he)
  have hr := D.reciprocal (relative_pd hA (reflection_pd ha hA)) hs _
    (relative_action ha hA)
  have he := hr k hk
  have hp j (hj : W j ≠ 0) : D.s j = D.s k ∨ D.s j = (D.s k)⁻¹ := by
    have hv := (hr j hj).trans he.symm
    have hj' := hs j
    have hk' := hs k
    have hz : (D.s j - D.s k) * (D.s j - (D.s k)⁻¹) = 0 := by
      field_simp at hv ⊢
      linarith
    simpa only [mul_eq_zero, sub_eq_zero] using hz
  exact ⟨D.s k, hs k, he, hp, reciprocal_reduction (hs k) h₁ h₂ hp⟩

theorem mid_scalar {p q t : ℝ} (hp : 0 < p) (hq : 0 < q)
    (ht : 0 < t) (he : t + t⁻¹ = 4 * p * q - 2) :
    p / (t+1) * (t * exp (-(1/2) * log t) + exp (-(1/2) * log t⁻¹)) = √(p/q) := by
  have hk : t * exp (-(1/2) * log t) = exp ((1/2) * log t) := by
    conv_lhs => lhs; rw [← exp_log ht]
    rw [← exp_add]
    congr 1
    ring
  rw [hk, log_inv, neg_mul_neg]
  have hm : exp ((1/2) * log t) ^ 2 = t := by
    rw [sq, ← exp_add, show 1/2 * log t + 1/2 * log t = log t by ring, exp_log ht]
  have hd : (t+1)^2 = 4 * p * q * t := by
    field_simp at he
    linarith
  symm
  rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), mul_pow, div_pow,
    ← two_mul, mul_pow, hm, hd]
  field_simp
  ring

theorem mid_minimum {p t : ℝ} (hp : 0 < p) (ht : 0 < t) (s : ℝ) :
    p / (t+1) * (t * exp (-(1/2) * log t) + exp (-(1/2) * log t⁻¹)) ≤
    p / (t+1) * (t * exp (-s * log t) + exp (-s * log t⁻¹)) := by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [log_inv, neg_mul_neg, neg_mul_neg]
  have hk (u : ℝ) : t * exp (-u * log t) = exp ((1-u)*log t) := by
    conv_lhs => lhs; rw [← exp_log ht]
    rw [← exp_add]; congr 1; ring
  rw [hk, hk, show (1 : ℝ) - 1/2 = 1/2 by norm_num]
  have h := sq_nonneg (exp ((1-s)/2 * log t) - exp (s/2 * log t))
  rw [sub_sq, sq, sq, ← exp_add, ← exp_add, mul_assoc (2 : ℝ), ← exp_add,
    show (1-s)/2 * log t + (1-s)/2 * log t = (1-s)*log t by ring,
    show s/2 * log t + s/2 * log t = s * log t by ring,
    show (1-s)/2 * log t + s/2 * log t = 1/2 * log t by ring] at h
  linarith

theorem reflection_geometric (ha : star a ⬝ᵥ a = 1) (hA : A.PosDef) :
    let B := sandwich (reflection a) A
    Q (geometric A B (1/2)) a = √(Q A a / Q A⁻¹ a) ∧
    ∀ s, Q (geometric A B (1/2)) a ≤ Q (geometric A B s) a := by
  let B := sandwich (reflection a) A
  have hb := reflection_pd ha hA
  let D := spectral (relative_pd hA hb).posSemidef
  obtain ⟨t,ht,he,_,hk⟩ := reciprocal_choice ha hA D (relative_pd hA hb).eigenvalues_pos
  have hv (s : ℝ) : Q (geometric A B s) a =
      Q A a / (t + 1) * (t * exp (-s * log t) + exp (-s * log t⁻¹)) := by
    rw [geometric_partition hA hb]
    exact hk (fun u => exp (-s * log u))
  exact ⟨(hv _).trans (mid_scalar (Q_positive hA ha) (Q_positive hA.inv ha) ht he),
    fun s => (hv _).le.trans ((mid_minimum (Q_positive hA ha) ht s).trans_eq (hv s).symm)⟩

/-- Closed-form E_HM for every reflection pair, including commuting limits. -/
theorem reflection_formula (ha : star a ⬝ᵥ a = 1) (hA : A.PosDef) (hle : A ≤ 1) :
    let B := sandwich (reflection a) A
    exponentInf (harmonic a (pair A B)) = -log (Q (geometric A B (1/2)) a) ∧
    exponentInf (harmonic a (pair A B)) = (1/2) * log (Q A⁻¹ a / Q A a) := by
  let B := sandwich (reflection a) A
  have hb : B ≤ 1 := (sandwich_mono (reflection_adj a) hle).trans_eq
    (by rw [sandwich, mul_one, reflection_invol ha])
  obtain ⟨hv,hm⟩ := reflection_geometric ha hA
  have hp := Q_positive hA ha
  have hq := Q_positive hA.inv ha
  have hh := kubo_ando hA (reflection_pd ha hA) hle hb ha
  have hk : exponentInf (harmonic a (pair A B)) = -log (Q (geometric A B (1/2)) a) := by
    refine hh.unique ⟨⟨1/2, by constructor <;> norm_num, rfl⟩, ?_⟩
    rintro _ ⟨s,_,rfl⟩
    exact neg_le_neg (log_le_log (by rw [hv]; positivity) (hm s))
  refine ⟨hk, hk.trans ?_⟩
  rw [hv, log_sqrt (by positivity), log_div hp.ne' hq.ne', log_div hq.ne' hp.ne']
  ring

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
