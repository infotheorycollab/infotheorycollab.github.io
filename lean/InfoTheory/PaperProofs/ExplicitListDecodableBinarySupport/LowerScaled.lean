import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.LowerCells

/-! A finite lower estimate for the scaled depth loss. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary
open Real Set Filter Topology

variable {p b ε : ℝ}

lemma lower_scaled (hp : p ∈ Ioo (0:ℝ) (1/2)) (hb : b ∈ Ioc 0 (c p))
    {n : ℕ} (hn : 0 < (n:ℝ)) (ht : LowerTest p b ε (mass p (c p)/n)) :
    mass p (c p)*(mass p (c p)-mass p b-ε*(c p-b))-(1+1/(n:ℝ))*depthLoss p
      ≤ n*(BZ p-depth p n) := by
  have hh := (depth_extend hp n).telescope hb.1.le le_rfl ht
  rw [clipped,max_eq_right hb.2,Nat.cast_succ] at hh
  have h := mul_le_mul_of_nonneg_left hh hn.le
  change _ ≤ (n:ℝ)*(primitive p (c p)-depth p n)
  unfold depthLoss
  field_simp at h ⊢
  linarith only [h]

lemma lower_limit (hp : p ∈ Ioo (0:ℝ) (1/2)) (hb : b ∈ Ioc 0 (c p)) (he : 0 < ε)
    {z : ℝ} (hz : z < mass p (c p)*(mass p (c p)-mass p b-ε*(c p-b))-depthLoss p) :
    ∀ᶠ n : ℕ in atTop, z < n*(BZ p-depth p n) := by
  have ht : Tendsto (fun n : ℕ => mass p (c p)/n) atTop (𝓝[≥] 0) := by
    have hm := Cell.mass_nonneg hp (show Cell p 0 (c p) from ⟨le_rfl,(c_maps hp).1.le,le_rfl⟩)
    rw [show mass p 0 = 0 by simp [mass],sub_zero] at hm
    exact tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop,
      Eventually.of_forall (fun n => div_nonneg hm (Nat.cast_nonneg n))⟩
  have ho : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hu := (((ho.const_add 1).mul_const (depthLoss p)).const_sub
    (mass p (c p)*(mass p (c p)-mass p b-ε*(c p-b))))
  rw [add_zero,one_mul] at hu
  filter_upwards [hu.eventually (lt_mem_nhds hz),ht.eventually (lower_eventually hp hb he),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_gt_atTop 0)]
    with n hx ha hn
  exact hx.trans_le (lower_scaled hp hb hn ha)

open Lean in
run_cmd do
  for n in #[``lower_scaled, ``lower_limit] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary
end
