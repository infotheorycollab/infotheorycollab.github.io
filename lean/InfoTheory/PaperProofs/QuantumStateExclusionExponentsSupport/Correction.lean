module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Centered

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {J X : Type} [Fintype J] [Fintype X] [DecidableEq J]
variable {a : J → ℂ} {s : X → ℝ} {A G : Op J} {δ : ℝ}

omit [DecidableEq J] in
theorem left_fixed (hG : G.IsHermitian) (ha : G *ᵥ a = a) (v : J → ℂ) :
    star a ⬝ᵥ G *ᵥ v = star a ⬝ᵥ v := by
  rw [dotProduct_mulVec, ← hG.eq, ← star_mulVec,ha]

theorem gap_pd (hG : G.PosSemidef) (ha : G *ᵥ a = a) (hδ : 0 < δ)
    (hg : ∀ v, star a ⬝ᵥ v = 0 → δ * sizeSq v ≤ Q G v) : G.PosDef := by
  apply hG.posDef_iff_mulVec_injective.mpr
  intro u v h
  have hv : G *ᵥ (u-v) = 0 := by rw [mulVec_sub,h,sub_self]
  have h₀ : star a ⬝ᵥ (u-v) = 0 := by rw [← left_fixed hG.isHermitian ha,hv,dotProduct_zero]
  have hk := hg _ h₀
  have ht : Q G (u-v) = 0 := by rw [Q,quad,hv,dotProduct_zero,Complex.zero_re]
  have hs : sizeSq (u-v) ≤ 0 := nonpos_of_mul_nonpos_right (hk.trans_eq ht) hδ
  exact sub_eq_zero.mp (size_eq_zero.mp (le_antisymm hs (size_nonneg _)))

theorem mean_bound {f : X → ℝ} {c : ℝ} (hs : law s) (h : ∀ x, f x ≤ c) :
    ∑ x, s x * f x ≤ c := by
  simpa only [← sum_mul,hs.2,one_mul] using
    sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (h i) (hs.1 i)

theorem correction_bound (hs : law s) {u : X → J → ℂ} (hδ : 0 < δ)
    (hu : ∀ x, sizeSq (u x) ≤ δ^2 / 4)
    (v : J → ℂ) (hv : δ * sizeSq v ≤ pairing v (-mixVec s u)) :
    sizeSq v ≤ 1/4 := by
  have hh (x : X) : -(2*δ) * pairing v (u x) ≤ δ^2/4 + δ^2 * sizeSq v := by
    have hk := Q_nonneg (PosSemidef.one : (1:Op J).PosSemidef) (u x - ((-δ:ℝ):ℂ) • v)
    rw [square_expand (isHermitian_one (n := J)), one_mulVec,pairing_comm] at hk
    unfold sizeSq at *
    linarith [hu x]
  have ht := mean_bound hs hh
  simp_rw [mul_left_comm (s _)] at ht
  rw [← mul_sum,← mixPair] at ht
  have he : pairing v (-mixVec s u) = -pairing v (mixVec s u) := by
    rw [pairing,pairing,dotProduct_neg,Complex.neg_re]
  rw [he] at hv
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hδ)
  linarith only [ht,mul_le_mul_of_nonneg_left hv hδ.le]

/-- A single inverse on the input space replaces an inverse on the direct
sum of all bad subspaces. The correction is orthogonal to the anchor. -/
theorem correct_average (ha : star a ⬝ᵥ a = 1) (hs : law s)
    {R : X → Op J} {u : X → J → ℂ} (hR : ∀ x, (R x).PosSemidef)
    (h₀ : ∀ x, R x *ᵥ a = 0) (hδ : 0 < δ)
    (hg : ∀ v, star a ⬝ᵥ v = 0 → δ * sizeSq v ≤ Q (mixOp s R) v)
    (hu : ∀ x, sizeSq (u x) ≤ δ^2/4)
    (he : ∀ x, star a ⬝ᵥ u x = 0) :
    ∃ v, sizeSq v ≤ 1/4 ∧ mixOp s R *ᵥ v = -mixVec s u := by
  let G := ket a + mixOp s R
  have hG : G.PosSemidef := (ket_pos _).add (mix_pos hs hR)
  have hf : G *ᵥ a = a := by
    unfold G
    rw [add_mulVec,ket_act,ha,one_smul,mixApply]
    simp [mixVec,h₀]
  have hk : G.PosDef := gap_pd hG hf hδ fun v hv => by
    unfold G
    rw [Q_add]
    exact (hg v hv).trans (le_add_of_nonneg_left (Q_nonneg (ket_pos a) v))
  let v := G⁻¹ *ᵥ (-mixVec s u)
  have ht : G *ᵥ v = -mixVec s u := inverse_apply hk _
  have hv : star a ⬝ᵥ v = 0 := by
    rw [← left_fixed hk.isHermitian hf,ht]
    simp [mixVec,dotProduct_neg,dotProduct_sum,dotProduct_smul,he]
  unfold G at ht
  rw [add_mulVec,ket_act,hv,zero_smul,zero_add] at ht
  refine ⟨v,correction_bound hs hδ hu _ ?_,ht⟩
  rw [← ht]
  exact hg v hv

omit [DecidableEq J] in
theorem orthogonal_image (hA : A.IsHermitian) (ha : A *ᵥ a = 0) (v : J → ℂ) :
    star a ⬝ᵥ A *ᵥ v = 0 := by
  rw [dotProduct_mulVec, ← hA.eq, ← star_mulVec,ha,star_zero,zero_dotProduct]

theorem corrected_error (ha : star a ⬝ᵥ a = 1) (hs : law s)
    {R : X → Op J} {u : X → J → ℂ} (hR : ∀ x, (R x).PosSemidef)
    (h₁ : ∀ x, R x ≤ 1) (h₀ : ∀ x, R x *ᵥ a = 0)
    (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hg : ∀ v, star a ⬝ᵥ v = 0 → δ * sizeSq v ≤ Q (mixOp s R) v)
    (hu : ∀ x, sizeSq (u x) ≤ δ^2/4)
    (he : ∀ x, star a ⬝ᵥ u x = 0) :
    ∃ v, let e x := u x + R x *ᵥ v
         mixVec s e = 0 ∧ ∀ x, star a ⬝ᵥ e x = 0 ∧ sizeSq (e x) ≤ 1 := by
  obtain ⟨v,hv,hk⟩ := correct_average ha hs hR h₀ hδ hg hu he
  refine ⟨v,?_,fun x => ⟨?_,?_⟩⟩
  · rw [mixApply] at hk
    simp only [mixVec,smul_add,sum_add_distrib] at hk ⊢
    rw [hk,add_neg_cancel]
  · rw [dotProduct_add,he,orthogonal_image (hR x).isHermitian (h₀ x),zero_add]
  · have hl : sizeSq (R x *ᵥ v) ≤ sizeSq v :=
      (effect_square (hR x) (h₁ x) v).trans (Q_mono (h₁ x) v)
    exact (size_triangle _ _).trans (by nlinarith [hu x])

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
