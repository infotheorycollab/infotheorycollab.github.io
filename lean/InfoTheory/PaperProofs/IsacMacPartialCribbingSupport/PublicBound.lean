import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.PublicTests
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.ProjectedRates
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Set Strategy
namespace Xor
variable {n : ℕ} (T : ℕ → Set Tests)

theorem test_project (h : ∀ t ∈ T n, ∃ V : PublicTests n, t = V.test) :
    regionFrom T n ⊆ projected n := by
  rintro x ⟨hr,hs,t,ht,hx⟩
  obtain ⟨V,rfl⟩ := h t ht
  obtain ⟨hu,hv,hw⟩ := first_branch hx
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hd,he⟩ := hx
  refine ⟨hr,hs,V.a,V.b,V.y,V.j,V.p,V.F,V.T,?_,hu.trans V.net₁,hv.trans V.net₂,hd,he⟩
  rw [total,mul_add]
  exact hw.trans (sub_le_self _ V.hy)

theorem test_level (h : ∀ t ∈ T n, ∃ V : PublicTests n, t = V.test) :
    level (regionFrom T) n ⊆ level projected n :=
  closure_mono (convexHull_mono (test_project T h))

theorem test_inclusion [NeZero n] (h : ∀ t ∈ T n, ∃ V : PublicTests n, t = V.test) :
    level (regionFrom T) n ⊆ closure (C.region (2*n+2)) :=
  (test_level T h).trans (projected_inclusion n)

theorem test_gap [NeZero n] (h : ∀ t ∈ T n, ∃ V : PublicTests n, t = V.test)
    {r s : ℝ} (hx : (r,s,0,0) ∈ level (regionFrom T) n) :
    r+s ≤ starRate - 9/(1024*((n:ℝ)+1)^2*log 2) ∧
    starRate - 9/(1024*((n:ℝ)+1)^2*log 2) < starRate - 0.012679/((n:ℝ)+1)^2 :=
  projected_gap (test_level T h hx)
end Xor
open Lean in
run_cmd do
  for n in #[``Xor.test_project, ``Xor.test_level, ``Xor.test_inclusion, ``Xor.test_gap] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
