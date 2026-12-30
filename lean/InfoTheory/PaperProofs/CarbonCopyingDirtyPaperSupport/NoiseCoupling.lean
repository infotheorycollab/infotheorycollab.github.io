import InfoTheory.PaperProofs.CarbonCopyingDirtyPaperSupport.OpModel

/-!
# Lemma 3 (noise-coupling invariance)

The operational model of `OpModel` computes the error probability at receiver `k` with the
noise block `Zₖⁿ ~ N(0, σₖ² Iₙ)` alone. This file adds the model in which the noise blocks
`(Z₁ⁿ, …, Z_Kⁿ)` have an arbitrary joint law `ν` on `Fin K → Fin n → ℝ`, independent of
`(M, Θ, Sⁿ)` (a product measure), and proves:

* `errLawJoint_eq`: if every marginal of `ν` is `N(0, σₖ² Iₙ)`, the joint law of the message and
  receiver `k`'s output is the one of `OpModel`;
* `C0Joint_eq_C0`: the common-message capacity with joint noise law `ν` equals `C0`;
* `lem3_noise_coupling`: two joint noise laws with the same Gaussian marginals give the same
  capacity (the printed Lemma 3);
* `hasGaussianMarginals_indep`: the independent coupling has the required marginals, so the
  hypothesis is satisfiable.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace InfoTheory.PaperProofs.CarbonCopyingDirtyPaper

open InfoTheory.PaperProofs.MimoIcConstantDof (vectorGaussian)
open InfoTheory.PaperProofs.DirtyPaperWiretapCapacity (blockError)

variable {K n : ℕ}

/-- Joint law of the message and receiver `k`'s output when the noise blocks have joint law
`ν`, independent of `(M, Θ, Sⁿ)`. -/
def errLawJoint (c : CCCode K n) (S : Matrix (Fin K) (Fin K) ℝ)
    (ν : Measure (Fin K → Fin n → ℝ)) (k : Fin K) : Measure (Fin (c.M + 1) × (Fin n → ℝ)) :=
  ((inputLaw c S).prod ν).map
    (fun p => (p.1.1.1, c.enc p.1.1.1 p.1.1.2 p.1.2 + p.1.2 k + p.2 k))

/-- Decoding error probability of receiver `k` under the joint noise law `ν`. -/
def errProbJoint (c : CCCode K n) (S : Matrix (Fin K) (Fin K) ℝ)
    (ν : Measure (Fin K → Fin n → ℝ)) (k : Fin K) : ℝ :=
  blockError (errLawJoint c S ν k) (c.dec k)

/-- Every marginal `Zₖⁿ` of the joint noise law is `N(0, σₖ² Iₙ)`. -/
def HasGaussianMarginals (σ2 : Fin K → ℝ≥0) (ν : Measure (Fin K → Fin n → ℝ)) : Prop :=
  ∀ k, ν.map (fun z => z k) = vectorGaussian 0 (σ2 k)

theorem errLawJoint_eq (c : CCCode K n) (S : Matrix (Fin K) (Fin K) ℝ) (σ2 : Fin K → ℝ≥0)
    (ν : Measure (Fin K → Fin n → ℝ)) [SFinite ν] (hν : HasGaussianMarginals σ2 ν)
    (k : Fin K) : errLawJoint c S ν k = errLaw c S σ2 k := by
  unfold errLawJoint errLaw
  have hk : Measurable (fun z : Fin K → Fin n → ℝ => z k) := measurable_pi_apply k
  have hfac : (fun p : ((Fin (c.M + 1) × c.Θ) × (Fin K → Fin n → ℝ)) × (Fin K → Fin n → ℝ) =>
      (p.1.1.1, c.enc p.1.1.1 p.1.1.2 p.1.2 + p.1.2 k + p.2 k)) =
      (fun p : ((Fin (c.M + 1) × c.Θ) × (Fin K → Fin n → ℝ)) × (Fin n → ℝ) =>
        (p.1.1.1, c.enc p.1.1.1 p.1.1.2 p.1.2 + p.1.2 k + p.2)) ∘
        Prod.map id (fun z => z k) := rfl
  rw [hfac, ← Measure.map_map (measurable_errMap c k) (measurable_id.prodMap hk),
    ← Measure.map_prod_map _ _ measurable_id hk, Measure.map_id, hν k]

theorem errProbJoint_eq (c : CCCode K n) (S : Matrix (Fin K) (Fin K) ℝ) (σ2 : Fin K → ℝ≥0)
    (ν : Measure (Fin K → Fin n → ℝ)) [SFinite ν] (hν : HasGaussianMarginals σ2 ν)
    (k : Fin K) : errProbJoint c S ν k = errProb c S σ2 k := by
  unfold errProbJoint errProb
  rw [errLawJoint_eq c S σ2 ν hν k]

/-- Achievability with the joint noise laws `ν n` (one for each block length). -/
def AchievableJoint (K : ℕ) (P : ℝ) (S : Matrix (Fin K) (Fin K) ℝ)
    (ν : ∀ n : ℕ, Measure (Fin K → Fin n → ℝ)) (R : ℝ) : Prop :=
  ∃ c : ∀ n, CCCode K n,
    (∀ᶠ n in atTop, PowerOK (c n) S P ∧ (2 : ℝ) ^ ((n : ℝ) * R) ≤ (c n).M + 1) ∧
      ∀ k, Tendsto (fun n => errProbJoint (c n) S (ν n) k) atTop (𝓝 0)

/-- The common-message capacity with the joint noise laws `ν n`. -/
def C0Joint (K : ℕ) (P : ℝ) (S : Matrix (Fin K) (Fin K) ℝ)
    (ν : ∀ n : ℕ, Measure (Fin K → Fin n → ℝ)) : ℝ :=
  sSup {R | 0 ≤ R ∧ AchievableJoint K P S ν R}

theorem C0Joint_eq_C0 {K : ℕ} {P : ℝ} {S : Matrix (Fin K) (Fin K) ℝ} {σ2 : Fin K → ℝ≥0}
    (ν : ∀ n : ℕ, Measure (Fin K → Fin n → ℝ)) [∀ n, SFinite (ν n)]
    (hν : ∀ n, HasGaussianMarginals σ2 (ν n)) : C0Joint K P S ν = C0 K P S σ2 := by
  have he : ∀ (c : ∀ n, CCCode K n) (k : Fin K),
      (fun n => errProbJoint (c n) S (ν n) k) = fun n => errProb (c n) S σ2 k :=
    fun c k => funext fun n => errProbJoint_eq (c n) S σ2 (ν n) (hν n) k
  have h : ∀ R, AchievableJoint K P S ν R ↔ Achievable K P S σ2 R := by
    intro R
    unfold AchievableJoint Achievable
    simp only [he]
  unfold C0Joint C0
  simp only [h]

/-- **Lemma 3** (noise-coupling invariance): `C₀` does not change when the joint law of the
noise blocks, independent of `(M, Θ, Sⁿ)`, is replaced by any other such law with the same
marginals `Zₖⁿ ~ N(0, σₖ² Iₙ)`. -/
theorem lem3_noise_coupling {K : ℕ} {P : ℝ} {S : Matrix (Fin K) (Fin K) ℝ}
    {σ2 : Fin K → ℝ≥0} (ν ν' : ∀ n : ℕ, Measure (Fin K → Fin n → ℝ))
    [∀ n, SFinite (ν n)] [∀ n, SFinite (ν' n)]
    (hν : ∀ n, HasGaussianMarginals σ2 (ν n)) (hν' : ∀ n, HasGaussianMarginals σ2 (ν' n)) :
    C0Joint K P S ν = C0Joint K P S ν' := by
  rw [C0Joint_eq_C0 ν hν, C0Joint_eq_C0 ν' hν']

/-- Non-vacuity: independent noise blocks have the required marginals. -/
theorem hasGaussianMarginals_indep (σ2 : Fin K → ℝ≥0) :
    HasGaussianMarginals σ2
      (Measure.pi fun k : Fin K => vectorGaussian (0 : Fin n → ℝ) (σ2 k)) := by
  intro k
  have h := Measure.pi_map_eval (fun k : Fin K => vectorGaussian (0 : Fin n → ℝ) (σ2 k)) k
  simpa [measure_univ] using h

open Lean in
run_cmd do
  for decl in #[``errLawJoint_eq, ``errProbJoint_eq, ``C0Joint_eq_C0, ``lem3_noise_coupling,
      ``hasGaussianMarginals_indep] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CarbonCopyingDirtyPaper
