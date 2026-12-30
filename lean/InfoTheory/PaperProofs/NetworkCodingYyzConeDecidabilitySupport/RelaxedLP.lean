import InfoTheory.Core
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Convex.Hull
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Set
open scoped Pointwise
namespace LP
variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {ι : Type} [Fintype ι]

/-- The two closed-ball inclusions defining a Hausdorff error bound.
For compact sets the distance to the set is attained. -/
def Covers (A F : Set E) (δ : ℝ) :=
  A ⊆ F + Metric.closedBall 0 δ ∧ F ⊆ A + Metric.closedBall 0 δ

def thick (F : Set E) (δ : ℝ) := convexHull ℝ F + Metric.closedBall 0 δ

theorem thick_bounds {A F : Set E} {δ : ℝ} (hc : Convex ℝ A) (h : Covers A F δ) :
    A ⊆ thick F δ ∧ ∀ x ∈ thick F δ, ∃ y ∈ A, ‖x-y‖ ≤ 2*δ := by
  constructor
  · rintro x hx
    obtain ⟨z,hz,w,hw,rfl⟩ := h.1 hx
    exact ⟨z,subset_convexHull ℝ F hz,w,hw,rfl⟩
  · rintro _ ⟨z,hz,w,hw,rfl⟩
    have k := convexHull_min h.2 (hc.add (convex_closedBall (0:E) δ))
    obtain ⟨y,hy,v,hv,rfl⟩ := k hz
    refine ⟨y,hy,?_⟩
    rw [show y+v+w-y = v+w by abel]
    rw [Metric.mem_closedBall,dist_zero_right] at hw hv
    linarith only [hw,hv,norm_add_le v w]

variable (M : E →L[ℝ] Y) (N : E →L[ℝ] (ι → ℝ)) (b : ι → ℝ)
    (c : E →L[ℝ] ℝ)

def feasible (A : Set E) (e : ℝ) :=
  {x ∈ A | ‖M x‖ ≤ e ∧ ∀ i, N x i ≤ b i + e}

def optimum (A : Set E) (e : ℝ) := sSup (c '' feasible M N b A e)

def slack (δ : ℝ) := (‖M‖ + ‖N‖) * δ

theorem attained {A : Set E} {e : ℝ} (ha : IsCompact A) (hne : (feasible M N b A e).Nonempty) :
    ∃ x ∈ feasible M N b A e, c x = optimum M N b c A e ∧
      ∀ y ∈ feasible M N b A e, c y ≤ c x := by
  have h : IsCompact (feasible M N b A e) := by
    change IsCompact (A ∩ ({x | ‖M x‖ ≤ e} ∩ {x | ∀ i, N x i ≤ b i + e}))
    refine ha.inter_right (IsClosed.inter (isClosed_le M.continuous.norm continuous_const) ?_)
    rw [Set.setOf_forall]
    exact isClosed_iInter fun i =>
      isClosed_le ((continuous_apply i).comp N.continuous) continuous_const
  obtain ⟨x,hx,hmax⟩ := h.exists_isMaxOn hne c.continuous.continuousOn
  have hg : IsGreatest (c '' feasible M N b A e) (c x) := by
    refine ⟨⟨x,hx,rfl⟩,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact hmax hy
  exact ⟨x,hx,hg.csSup_eq.symm,fun _ h => hmax h⟩

theorem relaxed_bound {A F : Set E} {δ : ℝ} (ha : IsCompact A) (hc : Convex ℝ A)
    (hne : (feasible M N b A 0).Nonempty) (hf : F.Finite) (hd : 0 ≤ δ) (h : Covers A F δ) :
    ∃ z ∈ feasible M N b (thick F δ) (slack M N δ),
      c z = optimum M N b c (thick F δ) (slack M N δ) ∧ optimum M N b c A 0 ≤ c z := by
  obtain ⟨x,⟨hx,hM,hN⟩,he,_⟩ := attained M N b c ha hne
  have hs : 0 ≤ slack M N δ := by unfold slack;positivity
  have k : x ∈ feasible M N b (thick F δ) (slack M N δ) :=
    ⟨(thick_bounds hc h).1 hx,hM.trans hs,fun i => (hN i).trans (add_le_add le_rfl hs)⟩
  have hf' : IsCompact (thick F δ) :=
    (hf.isCompact_convexHull ℝ).add (isCompact_closedBall 0 δ)
  obtain ⟨z,hz,he',hm⟩ := attained M N b c hf' ⟨x,k⟩
  exact ⟨z,hz,he',he ▸ hm x k⟩

end LP

open Lean in
run_cmd do
  for n in #[``LP.Covers, ``LP.thick, ``LP.thick_bounds, ``LP.feasible, ``LP.optimum, ``LP.slack, ``LP.attained, ``LP.relaxed_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
