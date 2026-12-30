import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.PerturbationFaceHessian
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.PerturbationBranchMax

/-! # The local active-face upper bound from the center Hessian certificate -/

open scoped BigOperators Topology
open Filter

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory InfoTheory.Bridge

set_option maxHeartbeats 1200000 in
/-- The active-face estimate in Theorem 5(a). Uniqueness of the scalar
center branch optimizers and negativity of the constrained center Hessian
give a uniform upper bound throughout an open law neighborhood. -/
theorem eventually_dualFuncG_product_active_face
    {Θ X₁ Y₁ Z₁ X₂ Y₂ Z₂ U₁ V₁ U₂ V₂ : Type*} [TopologicalSpace Θ]
    [Fintype X₁] [Fintype Y₁] [Fintype Z₁] [Fintype X₂] [Fintype Y₂] [Fintype Z₂]
    [Fintype U₁] [Fintype V₁] [Fintype U₂] [Fintype V₂]
    [Nonempty X₁] [Nonempty Y₁] [Nonempty Z₁] [Nonempty X₂] [Nonempty Y₂] [Nonempty Z₂]
    (T₁ : Θ → BroadcastChannel X₁ Y₁ Z₁) (T₂ : Θ → BroadcastChannel X₂ Y₂ Z₂)
    (α : Θ → ℝ) (b₁ : Θ → X₁ → ℝ) (b₂ : Θ → X₂ → ℝ) (center : Θ)
    (u₁ : X₁ → U₁) (v₁ : X₁ → V₁) (u₂ : X₂ → U₂) (v₂ : X₂ → V₂)
    (p₁₀ : ChartLaw X₁) (p₂₀ : ChartLaw X₂)
    (hT₁ : ∀ x y, Continuous (fun t => (T₁ t).trans x y))
    (hT₂ : ∀ x y, Continuous (fun t => (T₂ t).trans x y))
    (hα : Continuous α) (hUnit : ∀ t, α t ∈ Set.Icc 0 1)
    (hb₁ : ∀ x, Continuous (fun t => b₁ t x)) (hb₂ : ∀ x, Continuous (fun t => b₂ t x))
    (hP₁ : ∀ x, 0 < p₁₀.val x) (hP₂ : ∀ x, 0 < p₂₀.val x)
    (hUnique₁ : ∀ p : ChartLaw X₁, p ≠ p₁₀ →
      branchChartValue (T₁ center) (α center) (b₁ center) u₁ v₁ p <
        branchChartValue (T₁ center) (α center) (b₁ center) u₁ v₁ p₁₀)
    (hUnique₂ : ∀ p : ChartLaw X₂, p ≠ p₂₀ →
      branchChartValue (T₂ center) (α center) (b₂ center) u₂ v₂ p <
        branchChartValue (T₂ center) (α center) (b₂ center) u₂ v₂ p₂₀)
    (hNeg : ∀ d : X₁ × X₂ → ℝ, (∑ x, d x) = 0 → d ≠ 0 →
      deterministicDualQuadratic (bcProd (T₁ center) (T₂ center)) (α center)
        (fun x => (u₁ x.1, u₂ x.2)) (fun x => (v₁ x.1, v₂ x.2))
        ((ChartLaw.toProbDist p₁₀).prod (ChartLaw.toProbDist p₂₀)).pmf d < 0) :
    ∃ B : Set (X₁ × X₂ → ℝ), IsOpen B ∧
      ((ChartLaw.toProbDist p₁₀).prod (ChartLaw.toProbDist p₂₀)).pmf ∈ B ∧
      ∀ᶠ t in 𝓝 center, ∀ q : ProbDist (X₁ × X₂), q.pmf ∈ B →
        dualFuncG (bcProd (T₁ t) (T₂ t)) (α t) (fun x => b₁ t x.1 + b₂ t x.2)
          (q.map (fun x => ((u₁ x.1, u₂ x.2), (v₁ x.1, v₂ x.2), x))) ≤
        dualFuncB (T₁ t) (α t) (b₁ t) + dualFuncB (T₂ t) (α t) (b₂ t) := by
  let KP (r : ChartLaw X₁ × ChartLaw X₂) : X₁ × X₂ → ℝ :=
    ((ChartLaw.toProbDist r.1).prod (ChartLaw.toProbDist r.2)).pmf
  let p₀ := KP (p₁₀, p₂₀)
  let u (x : X₁ × X₂) := (u₁ x.1, u₂ x.2)
  let v (x : X₁ × X₂) := (v₁ x.1, v₂ x.2)
  let T (t : Θ) := bcProd (T₁ t) (T₂ t)
  have hT x y : Continuous (fun t => (T t).trans x y) :=
    (hT₁ x.1 (y.1.1, y.2.1)).mul (hT₂ x.2 (y.1.2, y.2.2))
  have hP₀ (x : X₁ × X₂) : 0 < p₀ x := mul_pos (hP₁ x.1) (hP₂ x.2)
  have hNearNeg := eventually_deterministicDualQuadratic_negative T α u v center p₀ hT hα hP₀ hNeg
  have hPos : {w : X₁ × X₂ → ℝ | ∀ x, 0 < w x} ∈ 𝓝 p₀ :=
    eventually_all.2 fun x => (continuous_apply x).continuousAt.eventually_const_lt (hP₀ x)
  obtain ⟨W, hW, C, hC, hRect⟩ := mem_nhds_prod_iff.mp hNearNeg
  obtain ⟨ε, hε, hεSub⟩ := Metric.mem_nhds_iff.mp (inter_mem hC hPos)
  let B := Metric.ball p₀ ε
  have hB : IsOpen B := Metric.isOpen_ball
  have hB₀ : p₀ ∈ B := Metric.mem_ball_self hε
  have hKP : Continuous KP := by
    apply continuous_pi
    intro x
    exact (((continuous_apply x.1).comp continuous_subtype_val).comp continuous_fst).mul
      (((continuous_apply x.2).comp continuous_subtype_val).comp continuous_snd)
  have hBack := hKP.continuousAt.preimage_mem_nhds (hB.mem_nhds hB₀)
  obtain ⟨N₁, hN₁, N₂, hN₂, hNrect⟩ := mem_nhds_prod_iff.mp hBack
  obtain ⟨M₁, hM₁N, hM₁, hpm₁⟩ := mem_nhds_iff.mp hN₁
  obtain ⟨M₂, hM₂N, hM₂, hpm₂⟩ := mem_nhds_iff.mp hN₂
  have hMax₁ := eventually_branchChart_maximizer_localizes T₁ α b₁ u₁ v₁ center p₁₀ hT₁ hα hb₁
    hM₁ hpm₁ hUnique₁
  have hMax₂ := eventually_branchChart_maximizer_localizes T₂ α b₂ u₂ v₂ center p₂₀ hT₂ hα hb₂
    hM₂ hpm₂ hUnique₂
  refine ⟨B, hB, hB₀, ?_⟩
  filter_upwards [hW, hMax₁, hMax₂] with t ht hm₁ hm₂ q hq
  obtain ⟨p₁, hp₁, hOpt₁⟩ := hm₁
  obtain ⟨p₂, hp₂, hOpt₂⟩ := hm₂
  let R₁ := ChartLaw.toProbDist p₁
  let R₂ := ChartLaw.toProbDist p₂
  let P := R₁.prod R₂
  have hPB : P.pmf ∈ B := hNrect (Set.mk_mem_prod (hM₁N hp₁) (hM₂N hp₂)
    : (p₁, p₂) ∈ N₁ ×ˢ N₂)
  have hPpos₁ (x : X₁) : 0 < R₁.pmf x := by
    let y := Classical.choice (inferInstance : Nonempty X₂)
    exact pos_of_mul_pos_left ((hεSub hPB).2 (x, y)) (R₂.nonneg y)
  have hPpos₂ (x : X₂) : 0 < R₂.pmf x := by
    let y := Classical.choice (inferInstance : Nonempty X₁)
    exact pos_of_mul_pos_right ((hεSub hPB).2 (y, x)) (R₁.nonneg y)
  apply dualFuncG_product_face_le_of_line_curvature (T₁ t) (T₂ t) (hUnit t)
    (b₁ t) (b₂ t) R₁ R₂ q u₁ v₁ u₂ v₂ hPpos₁ hPpos₂ (hεSub hq).2
  · intro s
    exact hOpt₁ (ProbDist.toChartLaw s)
  · intro s
    exact hOpt₂ (ProbDist.toChartLaw s)
  · intro hNe r hr
    let d (x : X₁ × X₂) := q.pmf x - P.pmf x
    have hD : ∑ x, d x = 0 := by
      simp [d, Finset.sum_sub_distrib, q.sum_one, P.sum_one]
    have hDne : d ≠ 0 := by
      intro hz
      apply hNe
      refine probDist_eq_of_pmf_eq fun x => ?_
      exact sub_eq_zero.mp (congrFun hz x)
    have hLineB : (1 - r) • P.pmf + r • q.pmf ∈ B :=
      (convex_ball p₀ ε) hPB hq (sub_nonneg.mpr hr.2) hr.1 (by ring)
    have hEq (x : X₁ × X₂) : P.pmf x + r * d x = ((1 - r) • P.pmf + r • q.pmf) x := by
      simp only [d, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hPosLine (x : X₁ × X₂) : 0 < P.pmf x + r * d x := by
      rw [hEq]
      exact (hεSub hLineB).2 x
    have hLine : (affineProbabilityLine P q r).pmf = (1 - r) • P.pmf + r • q.pmf := by
      funext x
      rw [affineProbabilityLine_pmf P q r (fun x => (hPosLine x).le)]
      exact hEq x
    rw [deriv_deriv_deterministic_dual_line (T t) (α t) (fun x => b₁ t x.1 + b₂ t x.2) u v P q r hPosLine]
    exact hRect (Set.mk_mem_prod ht ((hεSub (hLine.symm ▸ hLineB)).1) :
      (t, (affineProbabilityLine P q r).pmf) ∈ W ×ˢ C) d hD hDne

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open Lean in
run_cmd do
  let declaration := ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.eventually_dualFuncG_product_active_face
  let axioms ← collectAxioms declaration
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{declaration} depends on disallowed axioms: {extra}"
