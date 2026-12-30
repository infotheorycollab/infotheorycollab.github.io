import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.Character

noncomputable section
namespace InfoTheory.PaperProofs.MutualFInformationSubadditivity
open Real Set Filter Topology
open scoped Classical BigOperators



variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable {p : Law X} {q : Law Y} {r : Law Z} {A B v : X → ℝ} {f : ℝ → ℝ}


/-- Right-hand affine pieces, allowing breakpoints to accumulate at the endpoints. -/
def RightPieces (f : ℝ → ℝ) :=
  ∀ x : ℝ, 0 < x → ∃ y a b : ℝ, x < y ∧ ∀ z ∈ Icc x y, f z = a*z+b

def AffinePositive (f : ℝ → ℝ) := ∃ a b : ℝ, ∀ x, 0 < x → f x = a*x+b

theorem RightPieces.flat (hp : RightPieces f) (hf : Smooth f) {x : ℝ} (hx : 0 < x) :
    ∀ᶠ t in 𝓝[>] x, deriv f t = deriv f x := by
  obtain ⟨y,a,b,hy,h⟩ := hp x hx
  have hd (t : ℝ) : HasDerivAt (fun z => a*z+b) a t := by
    simpa using ((hasDerivAt_id' t).const_mul a).add_const b
  have he : f =ᶠ[𝓝[>] x] fun z => a*z+b := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hy)] with z hz hz'
    exact h z ⟨le_of_lt hz,le_of_lt hz'⟩
  have eq := he.derivWithin_eq (h x (left_mem_Icc.mpr hy.le))
  rw [(hf x hx).derivWithin (uniqueDiffWithinAt_Ioi x),
    (hd x).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi x)] at eq
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hy)] with t ht ht'
  have he' : f =ᶠ[𝓝 t] fun z => a*z+b := by
    filter_upwards [Icc_mem_nhds ht ht'] with z hz using h z hz
  rw [he'.deriv_eq,(hd t).deriv,eq]

theorem RightPieces.constant (hp : RightPieces f) (hf : Smooth f) (hg : Generator f)
    {x y : ℝ} (hx : 0 < x) (hy : x ≤ y) : deriv f y = deriv f x := by
  have hc : ContinuousOn (deriv f) (Icc x y) :=
    fun _ hz => (hf.cont hg (hx.trans_le hz.1)).continuousWithinAt
  let s := deriv f ⁻¹' {deriv f x}
  have hs : IsClosed (s ∩ Icc x y) := by
    rw [inter_comm]
    exact hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hsub : Icc x y ⊆ s := by
    apply hs.Icc_subset_of_forall_mem_nhdsWithin (show x ∈ s from rfl)
    intro t ht
    have he : deriv f t = deriv f x := ht.1
    exact (hp.flat hf (hx.trans_le ht.2.1)).mono fun _ h => h.trans he
  exact hsub (right_mem_Icc.mpr hy)

theorem piecewise_failure (hg : Generator f) (hp : RightPieces f) (hn : ¬AffinePositive f) :
    ¬ Subadd f := by
  intro h
  have hf := Binary.smooth (Subadd.binary h) hg
  have he (x y : ℝ) (hx : 0 < x) (hxy : x < y) : f y-f x = deriv f x*(y-x) := by
    have hy := hx.trans hxy
    have hl := hg.1.deriv_le_slope hx hy hxy (hf x hx)
    have hu := hg.1.slope_le_deriv hx hy hxy (hf y hy)
    rw [hp.constant hf hg hx hxy.le] at hu
    exact (div_eq_iff (sub_ne_zero.mpr hxy.ne')).mp (by rw [← slope_def_field];exact hu.antisymm hl)
  apply hn
  refine ⟨deriv f 1,-deriv f 1,?_⟩
  intro x hx
  rcases lt_trichotomy x 1 with e|e|e
  · have r := he x 1 hx e
    rw [← hp.constant hf hg hx e.le] at r
    linarith [hg.2]
  · simp [e,hg.2]
  · linarith [he 1 x one_pos e,hg.2]

open Lean in
run_cmd do
  for n in #[``RightPieces, ``AffinePositive, ``RightPieces.flat, ``RightPieces.constant, ``piecewise_failure] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MutualFInformationSubadditivity
end
