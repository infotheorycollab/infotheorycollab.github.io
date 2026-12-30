import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.PassBlock
import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.PassConverse

/-! Fixed effective rate. Single-coordinate marginals suffice for one pass.
Several soft passes use the same deterministic shell schedule. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Pass
open Real Set Filter Topology

structure Fixed (r R p lam α ξ η γ : ℝ) : Prop where
  x : r ∈ Ioc (0:ℝ) 1
  frac : α ∈ Icc (0:ℝ) 1
  noise : Offset (u r) ξ η
  width : 0 < γ
  indep : γ ≤ lam
  budget : α*(u r+2*ξ) ≤ p
  slack : (r+η/2)*(1-α+3*γ) < R

variable {r R p lam α ξ η γ : ℝ} {m N : ℕ} {A C T : Type}
    [Fintype A] [Nonempty A] [Fintype C] [Nonempty C] [Fintype T]

lemma fraction_exists (hr : r ∈ Ioc (0:ℝ) 1) (hR : R ∈ Ioc 0 r)
    (hp : u r*(1-R/r) < p) :
    ∃ α ∈ Ioo (0:ℝ) 1, r*(1-α) < R ∧ α*u r < p := by
  let x := 1-R/r
  have hx : 0 ≤ x := sub_nonneg.mpr ((div_le_one hr.1).mpr hR.2)
  have hi : x < 1 := sub_lt_self _ (div_pos hR.1 hr.1)
  have ht := (show ContinuousAt (fun a => a*u r) x by fun_prop).tendsto.mono_left
    (nhdsWithin_le_nhds (s:=Ioi x))
  obtain ⟨a,ha,h⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hi)).and
    (ht.eventually (gt_mem_nhds (show x*u r < p by rw [mul_comm];exact hp)))).exists
  exact ⟨a,⟨hx.trans_lt ha.1,ha.2⟩,by
    rw [mul_comm,← lt_div_iff₀ hr.1]
    unfold x at ha
    linarith [ha.1],h⟩

lemma fixed_exists (hr : r ∈ Ioc (0:ℝ) 1) (hR : R ∈ Ioc 0 r)
    (hp : u r*(1-R/r) < p) (hl : 0 < lam) : ∃ α ξ η γ, Fixed r R p lam α ξ η γ := by
  obtain ⟨a,ha,hs,hp'⟩ := fraction_exists hr hR hp
  have hu := u_mem (Ioc_subset_Icc_self hr)
  have ht := u_strict (left_mem_Icc.mpr zero_le_one) (Ioc_subset_Icc_self hr) hr.1
  rw [u_zero] at ht
  have ho (f : ℝ → ℝ) (hc : ContinuousAt f 0) {v : ℝ} (hv : f 0 < v) :
      ∀ᶠ t in 𝓝[>] (0:ℝ), f t < v :=
    (hc.tendsto.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hv)
  obtain ⟨x,hx,hb,hw⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT (half_pos (sub_pos.mpr ht)))).and
    ((ho (fun t => a*(u r+2*t)) (by fun_prop) (v:=p) (by simpa using hp')).and
      (ho (fun t => (r+t/2)*(1-a)) (by fun_prop) (v:=R) (by simpa using hs)))).exists
  obtain ⟨e,he⟩ := offset_exists hu.1 hx.1 (by linarith [hx.2])
  let y := min e x
  have hy := lt_min he.gap hx.1
  have hi : Offset (u r) x y :=
    ⟨he.base,he.pos,he.top,hy,fun t h => (add_le_add_right (min_le_left _ _) _).trans (he.sep t h)⟩
  have hj : (r+y/2)*(1-a) < R := by
    have hyx : y ≤ x := min_le_right _ _
    nlinarith [ha.2]
  obtain ⟨g,hg,hk⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hl)).and
    (ho (fun t => (r+y/2)*(1-a+3*t)) (by fun_prop) (v:=R) (by simpa using hj))).exists
  exact ⟨a,x,y,g,hr,Ioo_subset_Icc_self ha,hi,hg.1,hg.2.le,hb.le,hk⟩

open Lean in
run_cmd do
  for n in #[``Fixed, ``fraction_exists, ``fixed_exists] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Pass
end
