import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.Symmetric
import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.Power

noncomputable section
namespace InfoTheory.PaperProofs.MutualFInformationSubadditivity
open Real Set Filter Topology
open scoped Classical BigOperators



/-- The elementary quantities reported in Example 1, together with failure. -/
structure Profile (f : ℝ → ℝ) (z k : ℝ) : Prop where
  generator : Generator f
  self_dual : ∀ x : ℝ, 0 < x → f x = x*f x⁻¹
  endpoint : Tendsto f (𝓝[>] 0) (𝓝 z)
  slope : Tendsto (fun x => f x/x) atTop (𝓝 z)
  first : HasDerivAt f 0 1
  second : HasDerivAt (deriv f) k 1
  fails : ¬Subadd f

theorem profile_of_deriv {f g : ℝ → ℝ} {z k : ℝ} (hk : 0 < k)
    (h1 : f 1 = 0) (hs : ∀ x : ℝ, 0 < x → f x = x*f x⁻¹)
    (hz : Tendsto f (𝓝[>] 0) (𝓝 z))
    (hd : ∀ x : ℝ, 0 < x → HasDerivAt f (g x) x)
    (hm : MonotoneOn g (Ioi 0)) (h0 : g 1 = 0) (h2 : HasDerivAt g k 1) :
    Profile f z k := by
  have he (x : ℝ) (hx : 0 < x) : deriv f x = g x := (hd x hx).deriv
  have hc : DifferentiableOn ℝ f (Ioi 0) :=
    fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
  have hg : Generator f := by
    refine ⟨MonotoneOn.convexOn_of_deriv (convex_Ioi _) hc.continuousOn
      (hc.mono interior_subset) ?_,h1⟩
    intro x hx y hy hxy
    rw [he x (interior_subset hx),he y (interior_subset hy)]
    exact hm (interior_subset hx) (interior_subset hy) hxy
  have hf := hd 1 one_pos
  rw [h0] at hf
  have h2' : HasDerivAt (deriv f) k 1 := h2.congr_of_eventuallyEq
    (by filter_upwards [lt_mem_nhds (show (0:ℝ)<1 by simp)] with x hx using he x hx)
  have hl : LinearSkew f 0 := by
    intro x hx
    rw [skew,hs x hx,sub_self,zero_mul]
  exact ⟨hg,hs,hz,by simpa using hl.limit hz,hf,h2',fun h =>
    hk.ne' (h2'.deriv.symm.trans (hl.flat hg h hz))⟩

open Lean in
run_cmd do
  for n in #[``Profile, ``profile_of_deriv] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MutualFInformationSubadditivity
end
