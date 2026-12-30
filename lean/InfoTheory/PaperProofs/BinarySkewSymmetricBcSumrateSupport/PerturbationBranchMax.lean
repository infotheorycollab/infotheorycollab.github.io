import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.PerturbationContinuity
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.PerturbationStability

/-! # Localization of the actual scalar branch maximizers under perturbation -/

open scoped Topology
open Filter

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory InfoTheory.Bridge InfoTheory.Problems.BinarySkewSymmetricBc

/-- The actual dual objective of a fixed scalar branch assignment. -/
noncomputable def branchChartValue {X Y Z U V : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V]
    (T : BroadcastChannel X Y Z) (α : ℝ) (b : X → ℝ) (u : X → U) (v : X → V) (p : ChartLaw X) : ℝ :=
  dualFuncG T α b ((ChartLaw.toProbDist p).map (fun x => (u x, v x, x)))

set_option maxHeartbeats 800000 in
/-- Every scalar branch maximizer lies in any prescribed neighborhood of
its unique center maximizer for all sufficiently close parameters. -/
theorem eventually_branchChart_maximizer_localizes {Θ X Y Z U V : Type*} [TopologicalSpace Θ]
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V]
    (T : Θ → BroadcastChannel X Y Z) (α : Θ → ℝ) (b : Θ → X → ℝ) (u : X → U) (v : X → V)
    (center : Θ) (p₀ : ChartLaw X)
    (hT : ∀ x y, Continuous (fun t => (T t).trans x y))
    (hα : Continuous α) (hb : ∀ x, Continuous (fun t => b t x))
    {N : Set (ChartLaw X)} (hN : IsOpen N) (hp₀ : p₀ ∈ N)
    (hUnique : ∀ p : ChartLaw X, p ≠ p₀ →
      branchChartValue (T center) (α center) (b center) u v p <
        branchChartValue (T center) (α center) (b center) u v p₀) :
    ∀ᶠ t in 𝓝 center, ∃ p ∈ N, ∀ q : ChartLaw X,
      branchChartValue (T t) (α t) (b t) u v q ≤ branchChartValue (T t) (α t) (b t) u v p := by
  let f (t : Θ) (p : ChartLaw X) := branchChartValue (T t) (α t) (b t) u v p
  have hf : Continuous (fun w : Θ × ChartLaw X => f w.1 w.2) := by
    unfold f branchChartValue
    apply continuous_dualFuncG_of_coordinates
    · exact fun x y => (hT x y).comp continuous_fst
    · exact hα.comp continuous_fst
    · exact fun x => (hb x).comp continuous_fst
    · apply continuous_mapped_pmf
      intro x
      exact (continuous_apply x).comp (continuous_subtype_val.comp continuous_snd)
  have hK : IsCompact (Set.univ : Set (ChartLaw X)) := isCompact_univ
  let g (t : Θ) (p : ChartLaw X) := -f t p
  have hNeg : ∀ p ∈ (Set.univ : Set (ChartLaw X)), p ≠ p₀ → g center p₀ < g center p :=
    fun p _ h => neg_lt_neg (hUnique p h)
  have hNear := compact_unique_minimizer_localizes g center p₀ hK hN (Set.mem_univ _) hp₀ hf.neg hNeg
  obtain ⟨W, hW, hCent, hLocal⟩ := hNear
  have hHasMax (t : Θ) : ∃ p : ChartLaw X, ∀ q : ChartLaw X, f t q ≤ f t p := by
    let e (p : ChartLaw X) := (t, p)
    have he : Continuous e := continuous_const.prodMk continuous_id
    have hcont : Continuous (fun p : ChartLaw X => f (e p).1 (e p).2) :=
      Continuous.comp' (f := e) hf he
    have hc : Continuous (f t) := hcont
    obtain ⟨p, _, hmax⟩ := hK.exists_isMaxOn ⟨p₀, Set.mem_univ _⟩ hc.continuousOn
    exact ⟨p, fun q => hmax (Set.mem_univ q)⟩
  filter_upwards [hW.mem_nhds hCent] with t ht
  obtain ⟨p, hmax⟩ := hHasMax t
  refine ⟨p, hLocal t ht p (Set.mem_univ _) ?_, hmax⟩
  exact fun q _ => neg_le_neg (hmax q)

private lemma bernoulli_of_pmf_true (p : ProbDist Bool) :
    p = ProbDist.bernoulli (p.pmf true) (p.nonneg true) (pmf_le_one p true) := by
  have h := p.sum_one
  rw [Fintype.sum_bool] at h
  refine probDist_eq_of_pmf_eq fun b => ?_
  cases b
  · simpa only [ProbDist.bernoulli, Bool.false_eq_true, ite_false] using
      (show p.pmf false = 1 - p.pmf true by linarith)
  · rfl

/-- The two unperturbed scalar branches have their unique maximizing priors
at the printed algebraic prior and its mirror. -/
theorem bssc_two_branch_prior_unique (hGJNW : GengJogNairWang13 binarySkewSymmetricBC) :
    ∃ (p₁ p₂ : ProbDist Bool),
      p₁.pmf true = q_a (1 / 2) ∧ p₂.pmf true = 1 - q_a (1 / 2) ∧
      (∀ q : ProbDist Bool, q ≠ p₁ →
        dualFuncG binarySkewSymmetricBC (1 / 2) (fun _ => 0) (q.map (fun x => (x, (), x))) <
        dualFuncG binarySkewSymmetricBC (1 / 2) (fun _ => 0) (p₁.map (fun x => (x, (), x)))) ∧
      (∀ q : ProbDist Bool, q ≠ p₂ →
        dualFuncG binarySkewSymmetricBC (1 / 2) (fun _ => 0) (q.map (fun x => ((), x, x))) <
        dualFuncG binarySkewSymmetricBC (1 / 2) (fun _ => 0) (p₂.map (fun x => ((), x, x)))) := by
  obtain ⟨hq, _, hStrict, _⟩ := bssc_dualFuncB_value_and_unique hGJNW
  let q₀ := q_a (1 / 2)
  let p₁ := ProbDist.bernoulli q₀ hq.1 hq.2
  let p₂ := ProbDist.bernoulli (1 - q₀) (by linarith [hq.2]) (by linarith [hq.1])
  refine ⟨p₁, p₂, rfl, rfl, ?_, ?_⟩
  · intro q hne
    have hne' : q.pmf true ≠ q₀ := by
      intro h
      apply hne
      unfold p₁
      rw [bernoulli_of_pmf_true q]
      apply probDist_eq_of_pmf_eq
      intro b
      cases b <;> simp [ProbDist.bernoulli, h]
    have h := hStrict (q.pmf true) ⟨q.nonneg _, pmf_le_one q _⟩ hne'
    conv_lhs => rw [bernoulli_of_pmf_true q]
    rw [bssc_dual_branch_eval, bssc_dual_branch_eval]
    exact h
  · intro q hne
    have hne' : 1 - q.pmf true ≠ q₀ := by
      intro h
      apply hne
      unfold p₂
      rw [bernoulli_of_pmf_true q]
      have h' : q.pmf true = 1 - q₀ := by linarith
      apply probDist_eq_of_pmf_eq
      intro b
      cases b <;> simp [ProbDist.bernoulli, h']
    have h := hStrict (1 - q.pmf true) ⟨sub_nonneg.mpr (pmf_le_one q _), by linarith [q.nonneg true]⟩ hne'
    conv_lhs => rw [bernoulli_of_pmf_true q]
    rw [bssc_dual_branch_snd_eval, bssc_dual_branch_snd_eval]
    unfold bsscOneLetterDualBranch at h
    simpa only [sub_sub_cancel] using h

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open Lean in
run_cmd do
  for declaration in
      [``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.eventually_branchChart_maximizer_localizes,
       ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_two_branch_prior_unique] do
    let axioms ← collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
