import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.PerturbationActiveMax
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.PerturbationActiveEncoding

/-! # The H1 active-face certificate and its local estimate -/

open scoped BigOperators Topology
open Filter

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory InfoTheory.Bridge InfoTheory.Problems.BinarySkewSymmetricBc

noncomputable def bsscProductCenter (r s : BsscBranch) : ProbDist (Bool × Bool) :=
  r.centerPrior.prod s.centerPrior

noncomputable def bsscProductBranchValue
    (r s : BsscBranch) (T : BroadcastChannel (Bool × Bool) (Bool × Bool) (Bool × Bool))
    (α : ℝ) (b : Bool × Bool → ℝ) (q : ProbDist (Bool × Bool)) : ℝ :=
  dualFuncG T α b (q.map fun x =>
    ((r.encodeU x.1, s.encodeU x.2), (r.encodeV x.1, s.encodeV x.2), x))

/-- Hypothesis (H1). At the center, the full-support product of the one-letter
maximizers uniquely maximizes each product branch. The center Hessian condition
is sufficient because the Hessian is continuous on the full-support chart. -/
def BsscActiveCenterCertificate : Prop :=
  ∀ r s : BsscBranch,
    (∀ q : ProbDist (Bool × Bool), q ≠ bsscProductCenter r s →
      bsscProductBranchValue r s (bcProd binarySkewSymmetricBC binarySkewSymmetricBC)
        (1 / 2) 0 q <
      bsscProductBranchValue r s (bcProd binarySkewSymmetricBC binarySkewSymmetricBC)
        (1 / 2) 0 (bsscProductCenter r s)) ∧
    (∀ d : Bool × Bool → ℝ, (∑ x, d x) = 0 → d ≠ 0 →
      deterministicDualQuadratic (bcProd binarySkewSymmetricBC binarySkewSymmetricBC)
        (1 / 2) (fun x => (r.encodeU x.1, s.encodeU x.2))
        (fun x => (r.encodeV x.1, s.encodeV x.2)) (bsscProductCenter r s).pmf d < 0)

private lemma bssc_scalar_center_value (hGJNW : GengJogNairWang13 binarySkewSymmetricBC)
    (r : BsscBranch) :
    dualFuncG binarySkewSymmetricBC (1 / 2) 0
      (r.centerPrior.map fun x => (r.encodeU x, r.encodeV x, x)) =
      dualFuncB binarySkewSymmetricBC (1 / 2) 0 := by
  obtain ⟨_, hValue, _, _⟩ := bssc_dualFuncB_value_and_unique hGJNW
  cases r
  · change dualFuncG binarySkewSymmetricBC (1 / 2) (fun _ => 0)
      (BsscBranch.y.centerPrior.map (fun x => (x, (), x))) =
        dualFuncB binarySkewSymmetricBC (1 / 2) (fun _ => 0)
    rw [hValue, BsscBranch.centerPrior, bssc_dual_branch_eval]
    rfl
  · change dualFuncG binarySkewSymmetricBC (1 / 2) (fun _ => 0)
      (BsscBranch.z.centerPrior.map (fun x => ((), x, x))) =
        dualFuncB binarySkewSymmetricBC (1 / 2) (fun _ => 0)
    rw [hValue, BsscBranch.centerPrior, bssc_dual_branch_snd_eval]
    simp [bsscOneLetterDualBranch]

/-- The value at a center product law is the sum of the one-letter dual values. -/
theorem bsscProductCenter_value (hGJNW : GengJogNairWang13 binarySkewSymmetricBC)
    (r s : BsscBranch) :
    bsscProductBranchValue r s (bcProd binarySkewSymmetricBC binarySkewSymmetricBC)
      (1 / 2) 0 (bsscProductCenter r s) =
    dualFuncB binarySkewSymmetricBC (1 / 2) 0 + dualFuncB binarySkewSymmetricBC (1 / 2) 0 := by
  unfold bsscProductBranchValue bsscProductCenter
  rw [show (0 : Bool × Bool → ℝ) = (fun x => (0 : Bool → ℝ) x.1 + (0 : Bool → ℝ) x.2) by
    funext x; simp]
  rw [dualFuncG_product_face_at_indep binarySkewSymmetricBC binarySkewSymmetricBC
    (1 / 2)
    0 0 r.centerPrior s.centerPrior r.encodeU r.encodeV s.encodeU s.encodeV,
    bssc_scalar_center_value hGJNW r, bssc_scalar_center_value hGJNW s]

set_option maxHeartbeats 1000000 in
/-- H1 yields a perturbed comparison bound on an open neighborhood of the
physical input prior of every active branch. -/
theorem eventually_bsscProductBranchValue_le {Θ : Type*} [TopologicalSpace Θ]
    (T₁ T₂ : Θ → BroadcastChannel Bool Bool Bool) (α : Θ → ℝ) (b₁ b₂ : Θ → Bool → ℝ)
    (center : Θ) (hT₁ : ∀ x y, Continuous (fun t => (T₁ t).trans x y))
    (hT₂ : ∀ x y, Continuous (fun t => (T₂ t).trans x y))
    (hα : Continuous α) (hUnit : ∀ t, α t ∈ Set.Icc 0 1)
    (hb₁ : ∀ x, Continuous (fun t => b₁ t x)) (hb₂ : ∀ x, Continuous (fun t => b₂ t x))
    (hCenter₁ : T₁ center = binarySkewSymmetricBC)
    (hCenter₂ : T₂ center = binarySkewSymmetricBC) (hHalf : α center = 1 / 2)
    (hZero₁ : b₁ center = 0) (hZero₂ : b₂ center = 0)
    (hGJNW : GengJogNairWang13 binarySkewSymmetricBC) (hH1 : BsscActiveCenterCertificate)
    (r s : BsscBranch) :
    ∃ B : Set (Bool × Bool → ℝ), IsOpen B ∧ (bsscProductCenter r s).pmf ∈ B ∧
      ∀ᶠ t in 𝓝 center, ∀ q : ProbDist (Bool × Bool), q.pmf ∈ B →
        bsscProductBranchValue r s (bcProd (T₁ t) (T₂ t)) (α t) (fun x => b₁ t x.1 + b₂ t x.2) q ≤
          dualFuncB (T₁ t) (α t) (b₁ t) + dualFuncB (T₂ t) (α t) (b₂ t) := by
  refine eventually_dualFuncG_product_active_face T₁ T₂ α b₁ b₂ center r.encodeU r.encodeV s.encodeU s.encodeV
    (ProbDist.toChartLaw r.centerPrior) (ProbDist.toChartLaw s.centerPrior)
    hT₁ hT₂ hα hUnit hb₁ hb₂ (bssc_centerPrior_strictSupport r) (bssc_centerPrior_strictSupport s)
    ?_ ?_ ?_
  · rw [hCenter₁, hHalf, hZero₁]
    exact bssc_center_branchChart_unique hGJNW r
  · rw [hCenter₂, hHalf, hZero₂]
    exact bssc_center_branchChart_unique hGJNW s
  · rw [hCenter₁, hCenter₂, hHalf]
    exact (hH1 r s).2

/-- The map of an encoder law to its physical input prior is continuous. -/
theorem continuous_chart_physical_prior {U V : Type*} [Fintype U] [Fintype V]
    (f : U → V → Bool × Bool) :
    Continuous (fun p : ChartLaw (U × V) => ((ChartLaw.toProbDist p).map (fun uv => f uv.1 uv.2)).pmf) := by
  apply continuous_pi fun x => ?_
  apply continuous_mapped_pmf
  intro uv
  exact (continuous_apply uv).comp continuous_subtype_val

/-- A center contact on a constant-auxiliary or product-encoder chart has the
physical center prior, including if the chart initially permits a restricted support. -/
theorem BsscProductEncoding.center_prior_of_contact {U V : Type*} [Fintype U] [Fintype V]
    {f : U → V → Bool × Bool} (role : BsscProductEncoding f)
    (hGJNW : GengJogNairWang13 binarySkewSymmetricBC) (hH1 : BsscActiveCenterCertificate)
    (p : ChartLaw (U × V))
    (hContact : dualFuncB binarySkewSymmetricBC (1 / 2) 0 + dualFuncB binarySkewSymmetricBC (1 / 2) 0 ≤
      deterministicChartValue (bcProd binarySkewSymmetricBC binarySkewSymmetricBC) (1 / 2) 0 f p) :
    (ChartLaw.toProbDist p).map (fun uv => f uv.1 uv.2) = bsscProductCenter role.first role.second := by
  by_contra! hNe
  have hStrict := (hH1 role.first role.second).1 _ hNe
  rw [bsscProductCenter_value hGJNW] at hStrict
  have hRole := role.objective_eq (bcProd binarySkewSymmetricBC binarySkewSymmetricBC)
    (1 / 2) 0 (ChartLaw.toProbDist p)
  change deterministicChartValue (bcProd binarySkewSymmetricBC binarySkewSymmetricBC) (1 / 2) 0 f p =
    bsscProductBranchValue role.first role.second (bcProd binarySkewSymmetricBC binarySkewSymmetricBC)
      (1 / 2) 0 ((ChartLaw.toProbDist p).map (fun uv => f uv.1 uv.2)) at hRole
  rw [hRole] at hContact
  exact (not_lt_of_ge hContact) hStrict

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open Lean in
run_cmd do
  for declaration in
      [``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bsscProductCenter_value,
       ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.eventually_bsscProductBranchValue_le,
       ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.BsscProductEncoding.center_prior_of_contact] do
    let axioms ← collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
