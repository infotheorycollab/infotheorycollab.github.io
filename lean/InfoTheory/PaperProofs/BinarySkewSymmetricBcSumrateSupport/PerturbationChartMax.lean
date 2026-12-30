import Mathlib.Topology.Order.Lattice
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.PerturbationContinuity
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.NLetterWeighted

/-! # Continuity of the tilted dual via a finite family of deterministic charts -/

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory

/-- A finite deterministic encoder with a nonempty law simplex. -/
abbrev DetChart (X : Type*) [Fintype X] :=
  Σ k : Fin (Fintype.card X + 1) × Fin (Fintype.card X + 1),
    Fin (k.1.val + 1) → Fin (k.2.val + 1) → X

/-- The supremum on a single deterministic encoder chart. -/
noncomputable def detChartSup {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (T : BroadcastChannel X Y Z) (α : ℝ) (b : X → ℝ) (d : DetChart X) : ℝ :=
  sSup (Set.range (deterministicChartValue T α b d.2))

private theorem detChartSup_le_dual {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    [Nonempty X] [Nonempty Y] [Nonempty Z]
    (T : BroadcastChannel X Y Z) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (b : X → ℝ)
    (d : DetChart X) : detChartSup T α b d ≤ dualFuncB T α b := by
  let p : ProbDist (Fin (d.1.1.val + 1) × Fin (d.1.2.val + 1)) := ProbDist.uniform
  refine csSup_le ⟨_, ProbDist.toChartLaw p, rfl⟩ ?_
  rintro _ ⟨q, rfl⟩
  exact dualFuncG_le_dualFuncB T hα₀ hα₁ b _

/-- The cited deterministic reduction exhibits the actual tilted dual value as a finite
maximum of compact chart suprema. Every chart in the maximum is itself admissible. -/
theorem dualFuncB_eq_detChartMax {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    [Nonempty X] [Nonempty Y] [Nonempty Z]
    (T : BroadcastChannel X Y Z) (hAGN : AnantharamGohariNair19Thm3 T)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (b : X → ℝ)
    (hne : (Finset.univ : Finset (DetChart X)).Nonempty) :
    dualFuncB T α b = Finset.univ.sup' hne (detChartSup T α b) := by
  apply le_antisymm
  · obtain ⟨kU, kV, f, p, hk, hOpt⟩ := hAGN.det_reduction α ⟨hα₀, hα₁⟩ b
    cases kU with
    | zero =>
      have h := p.sum_one
      simp at h
    | succ u =>
      cases kV with
      | zero =>
        have h := p.sum_one
        simp at h
      | succ v =>
        let d : DetChart X := ⟨(⟨u, by omega⟩, ⟨v, by omega⟩), f⟩
        have hBound : BddAbove (Set.range (deterministicChartValue T α b d.2)) := by
          refine ⟨dualFuncB T α b, ?_⟩
          rintro _ ⟨q, rfl⟩
          exact dualFuncG_le_dualFuncB T hα₀ hα₁ b _
        have hp : dualFuncG T α b (p.map (fun uv => (uv.1, uv.2, f uv.1 uv.2))) ≤
            detChartSup T α b d :=
          le_csSup hBound ⟨ProbDist.toChartLaw p, rfl⟩
        rw [hOpt]
        exact hp.trans (Finset.le_sup' (detChartSup T α b) (Finset.mem_univ d))
  · exact Finset.sup'_le hne (detChartSup T α b) fun d _ => detChartSup_le_dual T hα₀ hα₁ b d

/-- The actual tilted dual varies continuously with the channel, the admissible weight,
and the input tilt. The proof uses the same deterministic charts throughout the family. -/
theorem continuous_dualFuncB_of_agn {Θ X Y Z : Type*} [TopologicalSpace Θ]
    [Fintype X] [Fintype Y] [Fintype Z] [Nonempty X] [Nonempty Y] [Nonempty Z]
    (T : Θ → BroadcastChannel X Y Z) (α : Θ → ℝ) (b : Θ → X → ℝ)
    (hAGN : ∀ t, AnantharamGohariNair19Thm3 (T t))
    (hT : ∀ x y, Continuous (fun t => (T t).trans x y)) (hα : Continuous α)
    (hUnit : ∀ t, α t ∈ Set.Icc (0 : ℝ) 1) (hb : ∀ x, Continuous (fun t => b t x)) :
    Continuous (fun t => dualFuncB (T t) (α t) (b t)) := by
  classical
  let d₀ : DetChart X := ⟨(0, 0), fun _ _ => Classical.choice ‹Nonempty X›⟩
  have hne : (Finset.univ : Finset (DetChart X)).Nonempty := ⟨d₀, Finset.mem_univ _⟩
  have hc (d : DetChart X) : Continuous (fun t => detChartSup (T t) (α t) (b t) d) :=
    continuous_deterministicChartSup T α b d.2 hT hα hb
  refine (Continuous.finset_sup'_apply hne (fun d _ => hc d)).congr ?_
  intro t
  exact (dualFuncB_eq_detChartMax (T t) (hAGN t) (hUnit t).1 (hUnit t).2 (b t) hne).symm

/-- Charts allowed by the deterministic cardinality bound and row/column reduction. -/
def CanonicalDetChart (X : Type*) [Fintype X] :=
  {d : DetChart X //
    (d.1.1.val + 1) + (d.1.2.val + 1) ≤ Fintype.card X + 1 ∧
    (∀ u u', (∀ v, d.2 u v = d.2 u' v) → u = u') ∧
    (∀ v v', (∀ u, d.2 u v = d.2 u v') → v = v')}

instance {X : Type*} [Fintype X] : Finite (CanonicalDetChart X) := by
  classical
  unfold CanonicalDetChart
  infer_instance

/-- A point that attains the global dual supremum exists on one of the
canonical charts. The reduction uses no channel-dependent symmetries. -/
theorem dualFuncB_attained_on_canonicalChart {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Nonempty X] [Nonempty Y] [Nonempty Z]
    (T : BroadcastChannel X Y Z) (hAGN : AnantharamGohariNair19Thm3 T)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (b : X → ℝ) :
    ∃ (d : CanonicalDetChart X) (p : ChartLaw (Fin (d.val.1.1.val + 1) × Fin (d.val.1.2.val + 1))),
      dualFuncB T α b = deterministicChartValue T α b d.val.2 p := by
  obtain ⟨kU, kV, f, P, hSize, hRow, hCol, hOpt⟩ :=
    agn_det_nonduplicate_reduction T hAGN hα₀ hα₁ b
  cases kU with
  | zero =>
    have h := P.sum_one
    simp at h
  | succ u =>
    cases kV with
    | zero =>
      have h := P.sum_one
      simp at h
    | succ v =>
      let d : DetChart X := ⟨(⟨u, by omega⟩, ⟨v, by omega⟩), f⟩
      exact ⟨⟨d, hSize, hRow, hCol⟩, ProbDist.toChartLaw P, hOpt⟩

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open Lean in
run_cmd do
  for declaration in
      [``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.dualFuncB_eq_detChartMax,
       ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.continuous_dualFuncB_of_agn,
       ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.dualFuncB_attained_on_canonicalChart] do
    let axioms ← collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
