import InfoTheory.PaperProofs.BrascampLiebStabilityExponentsSupport.OrthoBlocks

/-! # Published results used as explicit hypotheses

Each definition below is the statement of a theorem from the literature. None is an axiom:
theorems that rely on one take it as a hypothesis. -/

noncomputable section
namespace InfoTheory.PaperProofs.BrascampLiebStabilityExponents
open MeasureTheory ProbabilityTheory InformationTheory Real Module
open scoped ENNReal RealInnerProductSpace

variable {ι : Type*} [Fintype ι]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {H : ι → Type*} [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace ℝ (H j)]
  [∀ j, FiniteDimensional ℝ (H j)] [∀ j, MeasurableSpace (H j)] [∀ j, BorelSpace (H j)]

namespace Datum
variable (D : Datum ι V H)

/-- The components `U, V_1, …, V_r` of a geometric datum, in this order. -/
def comps : ∀ _ : Fin (D.r + 1), Submodule ℝ V := Fin.cons D.dep D.Vb

/-- The law of the `U`-component is a nondegenerate Gaussian `N(m, Σ)` with `Σ = A A*`
commuting with every restricted projection `P_j|_U`. Every nondegenerate Gaussian law is of the
form `A G + m` with `A` invertible, and its covariance is `A A*`. -/
def HasGaussianDep (q : Measure V) : Prop :=
  ∃ (A : D.dep ≃L[ℝ] D.dep) (m : D.dep),
    q.map D.dep.orthogonalProjectionOnto = (stdGaussian D.dep).map (fun x => A x + m) ∧
    ∀ (j : ι) (u : D.dep),
      D.P j ((A (ContinuousLinearMap.adjoint (A : D.dep →L[ℝ] D.dep) u) : D.dep) : V) =
        ((A (ContinuousLinearMap.adjoint (A : D.dep →L[ℝ] D.dep)
          ⟨D.P j u, P_mem_dep j u.2⟩) : D.dep) : V)

/-- The factorized form `γ_U ⊗ u_1 ⊗ ⋯ ⊗ u_r`: the components in `U, V_1, …, V_r` are
independent, the `V_i`-components have arbitrary Lebesgue densities, and the `U`-component is
Gaussian with covariance commuting with the restricted projections. -/
structure IsBlockForm (q : Measure V) : Prop where
  prob : IsProbabilityMeasure q
  indep : iIndepFun (fun i => ((D.comps i).orthogonalProjectionOnto : V → D.comps i)) q
  block_ac : ∀ i : Fin D.r, q.map ((D.Vb i).orthogonalProjectionOnto) ≪ volume
  gauss : D.HasGaussianDep q

/-- Squared Hellinger distance of two nonnegative functions. -/
def _root_.InfoTheory.PaperProofs.BrascampLiebStabilityExponents.hellSq {W : Type*}
    [MeasureSpace W] (f g : W → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal ((√(f y).toReal - √(g y).toReal) ^ 2)

/-- Functional Hellinger stability with constant `a`: every tuple of probability densities with
`Z = ∫ ∏ f_j(P_j x)^{c_j} dx > 0` satisfies
`inf_g a ∑ c_j H(f_j, g_j)² ≤ 1 - Z` over normalized extremizing tuples `g`. -/
def HellingerStable (a : ℝ) : Prop :=
  ∀ f : ∀ j, H j → ℝ≥0∞, (∀ j, Measurable (f j)) → (∀ j, ∫⁻ y, f j y = 1) → D.form f ≠ 0 →
    ⨅ g ∈ D.extTuples, ENNReal.ofReal a * ∑ j, ENNReal.ofReal (D.c j) * hellSq (f j) (g j) ≤
      1 - D.form f

end Datum

variable (ι V H)

/-- **Cited input: the geometric Brascamp–Lieb inequality.** K. Ball (J. London Math. Soc. 44,
1991) for rank-one projections, F. Barthe (Invent. Math. 134, 1998) in general; see also
Bennett–Carbery–Christ–Tao (GAFA 17, 2008), Proposition 2.8. If the maps are coisometries and
`∑ c_j B_j* B_j = I`, the constant is one. -/
def GeometricBrascampLieb : Prop :=
  ∀ D : Datum ι V H,
    (∀ j, D.B j ∘L (ContinuousLinearMap.adjoint (D.B j)) = ContinuousLinearMap.id ℝ (H j)) →
    ∑ j, D.c j • ((ContinuousLinearMap.adjoint (D.B j)) ∘L D.B j) = ContinuousLinearMap.id ℝ V →
    D.BL = 1

/-- **Cited input: reduction to geometric form.** Bennett–Carbery–Christ–Tao (GAFA 17, 2008),
Propositions 3.6 and 6.5: every extremizable datum is equivalent, under invertible linear
changes of variables in the domain and in the targets, to a geometric datum. -/
def ExtremizableGeometricForm : Prop :=
  ∀ D : Datum ι V H, D.Extremizable → ∃ D' : Datum ι V H, D'.IsGeom ∧ Nonempty (D.GLEquiv D')

/-- **Cited input: Valdimarsson's characterization of extremizers.** S. I. Valdimarsson,
Optimisers for the Brascamp–Lieb inequality, Israel J. Math. 168 (2008), Theorem 12, for
geometric data, as a statement about the laws `∏ g_j(P_j x)^{c_j} dx` of normalized
extremizing tuples: these are exactly the block-form laws. -/
def ValdimarssonCharacterization : Prop :=
  ∀ D : Datum ι V H, D.IsGeom →
    (∀ g ∈ D.extTuples, D.IsBlockForm (D.productLaw g)) ∧
    ∀ q, D.IsBlockForm q → ∃ g ∈ D.extTuples, D.productLaw g = q

/-- **Cited input, used only for Corollary 1: functional Hellinger stability.** B. Ammari,
arXiv:2611.39551v1 (unrefereed preprint), Theorem 1.4: every geometric datum admits a constant
`a > 0` depending on the datum. -/
def AmmariFunctionalStability : Prop :=
  ∀ D : Datum ι V H, D.IsGeom → ∃ a : ℝ, 0 < a ∧ D.HellingerStable a

end InfoTheory.PaperProofs.BrascampLiebStabilityExponents
