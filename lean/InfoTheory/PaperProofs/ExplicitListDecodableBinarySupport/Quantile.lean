import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.UpperCells

/-! Exact equal-mass grids for a positive regularization. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary
open Real Set Filter Topology

variable {p ε τ b x : ℝ}

@[simp] lemma mass_zero (p : ℝ) : mass p 0 = 0 := by simp [mass]
@[simp] lemma reg_zero (p ε : ℝ) : reg p ε 0 = 0 := by simp [reg]

lemma mass_cont (hp : p ∈ Ioo (0:ℝ) (1/2)) : ContinuousOn (mass p) (Icc 0 (c p)) := by
  have h := intervalIntegral.continuousOn_primitive_interval' (density_int hp) left_mem_uIcc
  rw [uIcc_of_le (c_maps hp).1.le] at h
  exact h

lemma reg_cont (hp : p ∈ Ioo (0:ℝ) (1/2)) (ε : ℝ) :
    ContinuousOn (reg p ε) (Icc 0 (c p)) :=
  (mass_cont hp).add (continuousOn_const.mul continuousOn_id)

lemma reg_pos (hp : p ∈ Ioo (0:ℝ) (1/2)) (he : 0 < ε) : 0 < reg p ε (c p) := by
  have hm := Cell.mass_nonneg hp (show Cell p 0 (c p) from ⟨le_rfl,(c_maps hp).1.le,le_rfl⟩)
  rw [mass_zero,sub_zero] at hm
  exact add_pos_of_nonneg_of_pos hm (mul_pos he (c_maps hp).1)

lemma quantiles (hp : p ∈ Ioo (0:ℝ) (1/2)) (hb : 0 < b) (he : 0 < ε)
    (ht : 0 ≤ τ) (hu : UpperTest p b ε τ) (n : ℕ) (hx : x ∈ Icc 0 (c p))
    (hs : reg p ε x = n*τ) :
    ∃ z, DepthSum p n x z ∧
      primitive p x-z ≤ n*(τ^2/2)+τ/ε*(f p 0-f p (min b x)) := by
  induction n generalizing x with
  | zero =>
    have hx₀ : x = 0 := by
      have hm := Cell.mass_nonneg hp (show Cell p 0 x from ⟨le_rfl,hx.1,hx.2⟩)
      rw [mass_zero,sub_zero] at hm
      by_contra h
      have hp' := mul_pos he (lt_of_le_of_ne hx.1 (Ne.symm h))
      rw [reg,Nat.cast_zero,zero_mul] at hs
      linarith
    subst x
    exact ⟨0,.zero,by simp [primitive,min_eq_right hb.le]⟩
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at hs
    obtain ⟨y,hy,hy'⟩ := intermediate_value_Icc hx.1
      ((reg_cont hp ε).mono (Icc_subset_Icc le_rfl hx.2))
      (show n*τ ∈ Icc (reg p ε 0) (reg p ε x) from
        ⟨by rw [reg_zero];positivity,by linarith⟩)
    obtain ⟨z,hz,h₁⟩ := ih ⟨hy.1,hy.2.trans hx.2⟩ hy'
    have h₂ := hu y x ⟨hy.1,hy.2,hx.2⟩ (by linarith)
    rw [err] at h₂
    refine ⟨_,hz.next hy.2,?_⟩
    rw [Nat.cast_succ]
    linarith only [h₁,h₂]

lemma upper_scaled (hp : p ∈ Ioo (0:ℝ) (1/2)) (hb : b ∈ Ioc 0 (c p)) (he : 0 < ε)
    {n : ℕ} (hn : 0 < (n:ℝ)) (hu : UpperTest p b ε (reg p ε (c p)/n)) :
    n*(BZ p-depth p n) ≤ (reg p ε (c p))^2/2 + reg p ε (c p)/ε*(f p 0-f p b) := by
  obtain ⟨z,hz,hi⟩ := quantiles hp hb.1 he (div_pos (reg_pos hp he) hn).le hu n
    (right_mem_Icc.mpr (c_maps hp).1.le) (mul_div_cancel₀ _ hn.ne').symm
  rw [min_eq_left hb.2] at hi
  have hle := hz.le hp le_rfl
  change (n:ℝ)*(primitive p (c p)-depth p n) ≤ _
  refine (mul_le_mul_of_nonneg_left ((sub_le_sub_left hle _).trans hi) hn.le).trans_eq ?_
  field_simp

open Lean in
run_cmd do
  for n in #[``mass_zero, ``reg_zero, ``mass_cont, ``reg_cont, ``reg_pos,
      ``quantiles, ``upper_scaled] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary
end
