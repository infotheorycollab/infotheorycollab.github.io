import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Terminal
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Set

/-- Uniformly absorb the error away from the zero-distortion set.
This avoids taking limits of the protocol alphabets. -/
theorem penalty {a ε : ℝ} (ha : 0 ≤ a) (he : 0 < ε) :
    ∃ k : ℝ, 0 ≤ k ∧ ∀ p ∈ Icc (0:ℝ) 1, ∀ q ∈ Icc (0:ℝ) 1,
      residual a p q ≤ ε + k*err p q := by
  have hK : IsCompact square := isCompact_Icc.prod isCompact_Icc
  letI : CompactSpace square := isCompact_iff_compactSpace.mp hK
  let f := fun z : square => residual a z.val.1 z.val.2
  let g := fun z : square => err z.val.1 z.val.2
  have hf : Continuous f := continuousOn_iff_continuous_restrict.mp (continuous_residual a)
  have hg : Continuous g := continuous_err.comp continuous_subtype_val
  let B := f ⁻¹' Ici ε
  have hc : IsCompact B := (isClosed_Ici.preimage hf).isCompact
  by_cases h : B.Nonempty
  · obtain ⟨x,hx,hmin⟩ := hc.exists_isMinOn h hg.continuousOn
    obtain ⟨y,hy,hmax⟩ := hc.exists_isMaxOn h hf.continuousOn
    have hx' : ε ≤ f x := hx
    have hy' : ε ≤ f y := hy
    have hpos : 0 < g x := by
      refine lt_of_le_of_ne (err_nn x.property) ?_
      intro h₀
      exact (he.trans_le hx').not_ge
        (residual_nonpos ha x.property.1 x.property.2 h₀.symm)
    have hk := div_nonneg (he.le.trans hy') hpos.le
    refine ⟨_,hk,fun p hp q hq => ?_⟩
    let z : square := ⟨(p,q),hp,hq⟩
    change f z ≤ ε + f y/g x * g z
    by_cases hz : ε ≤ f z
    · have hm : g x ≤ g z := hmin (show z ∈ B from hz)
      have hn : f z ≤ f y := hmax (show z ∈ B from hz)
      have ht := mul_le_mul_of_nonneg_left hm hk
      rw [div_mul_cancel₀ _ hpos.ne'] at ht
      linarith only [he,hn,ht]
    exact le_add_of_le_of_nonneg (le_of_not_ge hz) (mul_nonneg hk (err_nn z.property))
  refine ⟨0,le_rfl,fun p hp q hq => ?_⟩
  rw [zero_mul,add_zero]
  exact le_of_not_ge (fun h₁ => h ⟨⟨(p,q),hp,hq⟩,h₁⟩)

open Lean in
run_cmd do
  for n in #[``penalty] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
