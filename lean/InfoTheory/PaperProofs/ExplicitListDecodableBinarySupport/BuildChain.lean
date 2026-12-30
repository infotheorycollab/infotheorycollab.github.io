import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.BuildPiece

/-! Any strict sub-depth rate permits a rational design of exactly the
prescribed depth, even when an optimizing grid has repeated points. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Build
open Set

variable {p e R z E : ℝ} {n : ℕ}

theorem chain_of_sum (hp : p ∈ Ioo (0:ℝ) (1/2)) (h : DepthSum p n e z)
    (he : e ≤ E) (hE : E ∈ Ioc (0:ℝ) (c p)) (hr : R < z) :
    ∃ L x v, Chain p L x v ∧ L.length = n ∧ (x:ℝ) ∈ Ico (0:ℝ) E ∧ R < v := by
  induction h generalizing E R with
  | zero => exact ⟨[],0,0,.nil,rfl,by simpa using hE.1,hr⟩
  | @next n b e z h ho ih =>
    by_cases hz : R < z
    · obtain ⟨L,x,v,hc,hn,hx,hv⟩ := ih (ho.trans he) hE hz
      obtain ⟨y,hy,hy'⟩ := exists_rat_btwn hx.2
      have hu := hx.1.trans_lt hy
      have hs := hy'.trans_le hE.2
      have hf := f_strict hp ⟨hu.le,hs.le⟩ (right_mem_Icc.mpr (c_maps hp).1.le) hs
      rw [f_end hp] at hf
      obtain ⟨r,t,_,ht,hR⟩ := ball hp ⟨hu,hs⟩ hf
      let D : Step p := ⟨x,y,r,t,hx.1,hy,hs,ht,hR⟩
      refine ⟨D::L,y,v+((y:ℝ)-x)*r,.cons hc D rfl,by simp [hn],⟨hu.le,hy'⟩,?_⟩
      exact hv.trans (lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hy) hR.1))
    obtain ⟨a,ha,y,r,t,hy,ht,h₁,h₂⟩ := positive_piece hp h.nonneg (he.trans hE.2)
      (sub_nonneg.mpr (le_of_not_gt hz)) (by linarith : R-z < (e-b)*f p e) ho
    have ha0 := h.nonneg.trans_lt ha.1
    obtain ⟨L,x,v,hc,hn,hx,hv⟩ := ih ha.1.le ⟨ha0,ha.2.trans (he.trans hE.2)⟩
      (show R-((y:ℝ)-a)*r < z by linarith)
    have hy' := hy.2.trans_le he
    let D : Step p := ⟨x,y,r,t,hx.1,hx.2.trans hy.1,hy'.trans_le hE.2,h₁,h₂⟩
    refine ⟨D::L,y,v+((y:ℝ)-x)*r,.cons hc D rfl,by simp [hn],
      ⟨ha0.le.trans hy.1.le,hy'⟩,?_⟩
    linarith [mul_lt_mul_of_pos_right hx.2 h₂.1]

theorem chain (hp : p ∈ Ioo (0:ℝ) (1/2)) (h : R < depth p n) :
    ∃ L x v, Chain p L x v ∧ L.length = n ∧ (x:ℝ) ∈ Ico (0:ℝ) (c p) ∧ R < v := by
  obtain ⟨e,he,hs⟩ := depth_attained hp n
  exact chain_of_sum hp hs he.2 ⟨(c_maps hp).1,le_rfl⟩ h

open Lean in
run_cmd do
  for n in #[``chain_of_sum, ``chain] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Build
end
