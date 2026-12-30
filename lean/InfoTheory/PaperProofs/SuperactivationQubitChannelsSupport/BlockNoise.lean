import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockMaximum
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Real

open Matrix Set
open scoped Matrix Kronecker ComplexOrder ComplexConjugate
open InfoTheory.PaperProofs.RegularizedReeAdditivityBounds
open InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
namespace Block
variable {I : Type} [Fintype I] [DecidableEq I]
variable {d : ℕ}
variable {J L : Type} [Fintype J] [Fintype L] [DecidableEq J] [DecidableEq L]
variable [Nonempty I] [Nonempty J] [Nonempty L]

theorem score_noise (M : FaithfulChannelMap I J) (W D : Op I) (G : Op J)
    (r t : ℝ) :
    score (M.toFun ((r:ℂ) • (W+(t:ℂ) • 1))) (M.toFun ((r:ℂ) • D)) G =
    r * (score (M.toFun W) (M.toFun D) G - t * (G*M.toFun 1*G).trace.re) := by
  simp only [score,M.map_smul,M.map_add,Matrix.mul_add,Matrix.add_mul,
    Matrix.smul_mul,Matrix.mul_smul,trace_smul,trace_add,smul_eq_mul,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.add_re]
  ring

theorem score_test {M : FaithfulChannelMap I J} {Q : FaithfulChannelMap I L}
    {W D : Op I} (hw : IsState W) (he : D.IsHermitian)
    {v : ℝ} (hv : v ∈ upperBounds (scores (Q.toFun W) (Q.toFun D)))
    {G : Op J} (hg : G.IsHermitian) (hl : v < score (M.toFun W) (M.toFun D) G) :
    ∃ A B : Op I, IsState A ∧ IsStrictlyPos A ∧ B.IsHermitian ∧
      metric Q A B (1/2) < metric M A B (1/2) := by
  let z := (G*M.toFun 1*G).trace.re
  have hz : 0 ≤ z := quadratic (M.map_posSemidef PosSemidef.one) hg
  let g := score (M.toFun W) (M.toFun D) G - v
  have hgap : 0 < g := sub_pos.mpr hl
  let t := g/(z+1)
  have ht : 0 < t := by unfold t; positivity
  have hv' : v < score (M.toFun W) (M.toFun D) G - t*z := by
    have hx : t*(z+1) = g := div_mul_cancel₀ _ (by positivity)
    unfold g at hx
    linarith
  let r := (1+t*Fintype.card I)⁻¹
  have hr : 0 < r := by unfold r; positivity
  let A := (r:ℂ) • (W+(t:ℂ) • 1)
  let B := (r:ℂ) • D
  have hp : IsStrictlyPos (1 : Op I) := ⟨PosSemidef.one,PosDef.one.eigenvalues_pos⟩
  have hf : IsStrictlyPos A := isStrictlyPos_smul
    (isStrictlyPos_add_psd_left hw.1 (isStrictlyPos_smul hp ht)) hr
  have ha : IsState A := by
    refine ⟨hf.posSemidef,?_⟩
    unfold A; rw [trace_smul,trace_add,hw.2,trace_smul,trace_one,
      smul_eq_mul,smul_eq_mul]
    have hn : r*(1+t*Fintype.card I) = 1 := inv_mul_cancel₀ (by positivity)
    exact_mod_cast hn
  have hb : B.IsHermitian := by
    rw [IsHermitian]
    simp [B,conjTranspose_smul,he.eq]
  refine ⟨A,B,ha,hf,hb,?_⟩
  have hq := maximum (Q.map_strictlyPos hf) (Q.map_hermitian hb)
  have hm := maximum (M.map_strictlyPos hf) (M.map_hermitian hb)
  obtain ⟨Y,hy,hey⟩ := hq.1
  refine lt_of_le_of_lt (b := r*v) ?_ (lt_of_lt_of_le ?_ (hm.2 ⟨G,hg,rfl⟩))
  · unfold metric
    rw [← hey]
    unfold A B
    rw [score_noise]
    exact mul_le_mul_of_nonneg_left ((sub_le_self _ (mul_nonneg ht.le
      (quadratic (Q.map_posSemidef PosSemidef.one) hy))).trans (hv ⟨Y,hy,rfl⟩)) hr.le
  · unfold A B
    rw [score_noise]
    exact mul_lt_mul_of_pos_left hv' hr

end Block
open Lean in
run_cmd do
  for n in #[``Block.score_noise, ``Block.score_test] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
