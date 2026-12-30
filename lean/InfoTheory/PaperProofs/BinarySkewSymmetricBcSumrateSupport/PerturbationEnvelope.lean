import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.PerturbationContinuity
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.PerturbationPhi
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.PerturbationPrior

/-! # Cited fixed-prior representation and continuity of the weighted Marton value -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory

/-- Anantharam–Gohari–Nair (IEEE T-IT, 2019), equations (5)–(8) and Remark 1,
in the sum-rate case. Replacing each receiver mutual information by the
corresponding output entropy adds an affine function of the input prior.
The same term is subtracted inside the envelope and cancels by (8).

The finite space for the weighted optimization uses the two conditional
auxiliary bounds in Remark 1 and the bound on the number of mixing laws
following equation (8). -/
structure AGNPriorEnvelope {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (T : BroadcastChannel X Y Z) : Prop where
  prior_maximum : ∀ {α : ℝ}, α ∈ Set.Icc 0 1 →
    IsGreatest (Set.range (fun p : ProbDist X =>
      broadcastOutputEntropy T α p + concaveEnv (dualFuncAtPrior T α) p)) (martonPhi T α)
  finite_phi : ∀ {α : ℝ}, α ∈ Set.Icc 0 1 →
    martonPhi T α = sSup (Set.range (fun p : ChartLaw
      (Fin (Fintype.card X + 1) × Fin (Fintype.card X) × Fin (Fintype.card X) × X) =>
        martonWeightedFunc T α (ChartLaw.toProbDist p)))

private theorem continuous_cmi_of_pmf {Θ A B C : Type*} [TopologicalSpace Θ]
    [Fintype A] [Fintype B] [Fintype C] (P : Θ → ProbDist (A × B × C))
    (h : ∀ a, Continuous (fun t => (P t).pmf a)) :
    Continuous (fun t => condMutualInfo (P t)) := by
  let e₁ : A × B × C → A × C := fun t => (t.1, t.2.2)
  let e₂ : A × B × C → B × C := fun t => (t.2.1, t.2.2)
  let e₃ : A × B × C → C := fun t => t.2.2
  have h₁ := continuous_entropy_of_pmf (fun t => (P t).map e₁) (continuous_mapped_pmf P h e₁)
  have h₂ := continuous_entropy_of_pmf (fun t => (P t).map e₂) (continuous_mapped_pmf P h e₂)
  have h₃ := continuous_entropy_of_pmf (fun t => (P t).map e₃) (continuous_mapped_pmf P h e₃)
  exact ((h₁.add h₂).sub (continuous_entropy_of_pmf P h)).sub h₃

/-- The weighted objective for a fixed finite auxiliary space is continuous
in the channel rows, weight, and law. -/
theorem continuous_martonWeightedFunc_of_coordinates {Θ X Y Z W U V : Type*}
    [TopologicalSpace Θ] [Fintype X] [Fintype Y] [Fintype Z] [Fintype W] [Fintype U] [Fintype V]
    (T : Θ → BroadcastChannel X Y Z) (α : Θ → ℝ) (P : Θ → ProbDist (W × U × V × X))
    (hT : ∀ x y, Continuous (fun t => (T t).trans x y)) (hα : Continuous α)
    (hP : ∀ q, Continuous (fun t => (P t).pmf q)) :
    Continuous (fun t => martonWeightedFunc (T t) (α t) (P t)) := by
  let J := fun t => bcMartonJoint (T t) (P t)
  have hJ (q : (W × U × V × X) × (Y × Z)) : Continuous (fun t => (J t).pmf q) :=
    (hP q.1).mul (hT q.1.2.2.2 q.2)
  have hY := continuous_mi_of_pmf (fun t => (J t).map (fun j => (j.1.1, j.2.1)))
    (continuous_mapped_pmf J hJ (fun j => (j.1.1, j.2.1)))
  have hZ := continuous_mi_of_pmf (fun t => (J t).map (fun j => (j.1.1, j.2.2)))
    (continuous_mapped_pmf J hJ (fun j => (j.1.1, j.2.2)))
  have hUY := continuous_cmi_of_pmf (fun t => (J t).map (fun j => (j.1.2.1, j.2.1, j.1.1)))
    (continuous_mapped_pmf J hJ (fun j => (j.1.2.1, j.2.1, j.1.1)))
  have hVZ := continuous_cmi_of_pmf (fun t => (J t).map (fun j => (j.1.2.2.1, j.2.2, j.1.1)))
    (continuous_mapped_pmf J hJ (fun j => (j.1.2.2.1, j.2.2, j.1.1)))
  have hUV := continuous_cmi_of_pmf (fun t => (P t).map (fun j => (j.2.1, j.2.2.1, j.1)))
    (continuous_mapped_pmf P hP (fun j => (j.2.1, j.2.2.1, j.1)))
  exact ((((hα.mul hY).add ((continuous_const.sub hα).mul hZ)).add hUY).add hVZ).sub hUV

/-- Continuity of the actual one-letter weighted optimum, by compactness
of the published fixed-cardinality auxiliary space. -/
theorem continuous_martonPhi_of_agn {Θ X Y Z : Type*} [TopologicalSpace Θ]
    [Fintype X] [Fintype Y] [Fintype Z]
    (T : Θ → BroadcastChannel X Y Z) (α : Θ → ℝ)
    (hAGN : ∀ t, AGNPriorEnvelope (T t)) (hWeight : ∀ t, α t ∈ Set.Icc 0 1)
    (hT : ∀ x y, Continuous (fun t => (T t).trans x y)) (hα : Continuous α) :
    Continuous (fun t => martonPhi (T t) (α t)) := by
  let A := Fin (Fintype.card X + 1) × Fin (Fintype.card X) × Fin (Fintype.card X) × X
  let F (z : Θ × ChartLaw A) := martonWeightedFunc (T z.1) (α z.1) (ChartLaw.toProbDist z.2)
  have hF : Continuous F := by
    apply continuous_martonWeightedFunc_of_coordinates
    · exact fun x y => (hT x y).comp continuous_fst
    · exact hα.comp continuous_fst
    · intro q
      exact (continuous_apply q).comp (continuous_subtype_val.comp continuous_snd)
  have hCont := IsCompact.continuous_sSup (f := fun t p => F (t, p))
    (isCompact_univ : IsCompact (Set.univ : Set (ChartLaw A))) hF
  apply hCont.congr
  intro t
  simpa only [Set.image_univ, F] using ((hAGN t).finite_phi (hWeight t)).symm

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open Lean in
run_cmd do
  for declaration in
      [``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.continuous_martonWeightedFunc_of_coordinates,
       ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.continuous_martonPhi_of_agn] do
    let axioms ← collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
