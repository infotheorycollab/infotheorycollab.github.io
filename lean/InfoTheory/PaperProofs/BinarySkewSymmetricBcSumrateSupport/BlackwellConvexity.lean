import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ConcaveEnvelope
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.SlopeObstruction
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Integral.Bochner.L1

/-!
# Theorem 1 (`thm:blackwell_convexity`): Blackwell Measure Representation, Global Convexity,
# and Exact `k`-Letter KKT Multiplier Law

Formalizes all three parts of Theorem 1 in `main.tex` over general Borel probability-constrained
measures on the `2^k`-simplex:
- Part (a): `BlackwellMeasure k` (`M_k`), elementary channel kernel `phi_k`, forward Radon–Nikodym
  representation of any measurable channel `W_{J^{(k)} | X^k}`, converse measurable realization
  `dP_x = θ_x dν` and finite-support discrete channel realization.
- Part (b): Global convexity of `F_{J^{(k)}}(U_{2^k})` on `M_k`, global joint convexity of
  `F_{G^{(k)}, K^{(k)}, λ}(U_{2^k})` on `M_k × M_k`, and `(S_k, τ)`-symmetrization monotonicity on
  skew-symmetric DMBCs.
- Part (c): Tensor-product KKT minorant `(1/k) F^{(k)}(ν) ≥ C_0^{(1)} + (1/k) ∫ ℓ_k dν`,
  product-atom identity `ℓ_k(θ^(1) ⊗ ... ⊗ θ^(k)) = 2^{-(k-1)} ∑_i ℓ_1(θ^(i))`, exact `k`-letter
  KKT multiplier law `λ_{x^k} = 2^{-(k-1)} ∑_i λ_{x_i}`, sum identity `(1/k) ∑ λ_{x^k} = λ_0 + λ_1`,
  and `δ`-margin global infimum bound.
-/

open scoped BigOperators ENNReal
open MeasureTheory

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory InfoTheory.Bridge InfoTheory.Known.Operational

/-! ### Simplex, Blackwell Measures `M_k`, and Kernel `φ_k` -/

/-- Binary `k`-vectors `{0, 1}^k`. -/
abbrev BoolVec (k : ℕ) := Fin k → Bool

/-- The probability simplex `Δ_{2^k - 1} ⊂ ℝ^{2^k}`. -/
def simplexSet (k : ℕ) : Set (BoolVec k → ℝ) :=
  { θ | (∀ x, 0 ≤ θ x) ∧ ∑ x : BoolVec k, θ x = 1 }

lemma isClosed_simplexSet (k : ℕ) : IsClosed (simplexSet k) := by
  have h1 : IsClosed { θ : BoolVec k → ℝ | ∀ x, 0 ≤ θ x } := by
    have : { θ : BoolVec k → ℝ | ∀ x, 0 ≤ θ x } = ⋂ x : BoolVec k, { θ | 0 ≤ θ x } := by
      ext θ; simp
    rw [this]
    exact isClosed_iInter fun x => isClosed_le continuous_const (continuous_apply x)
  have h2 : IsClosed { θ : BoolVec k → ℝ | ∑ x : BoolVec k, θ x = 1 } :=
    isClosed_eq (by fun_prop) continuous_const
  exact h1.inter h2

lemma measurableSet_simplexSet (k : ℕ) : MeasurableSet (simplexSet k) :=
  (isClosed_simplexSet k).measurableSet

/-- The convex space `M_k` of nonnegative Borel measures `ν` on `Δ_{2^k - 1}` satisfying
`∫ θ_x dν(θ) = 1` for all `x ∈ {0, 1}^k`. -/
structure BlackwellMeasure (k : ℕ) where
  measure : Measure (BoolVec k → ℝ)
  isFinite : IsFiniteMeasure measure
  supported : measure (simplexSet k)ᶜ = 0
  marginal_one : ∀ x : BoolVec k, ∫ θ, θ x ∂measure = 1

attribute [instance] BlackwellMeasure.isFinite

/-- `θ ∈ simplexSet k` holds `ν`-almost everywhere. -/
lemma BlackwellMeasure.ae_mem_simplex {k : ℕ} (ν : BlackwellMeasure k) :
    ∀ᵐ θ ∂ν.measure, θ ∈ simplexSet k :=
  ae_iff.mpr ν.supported

/-- Finite sum of integrable functions is integrable and commutes with Bochner integral. -/
lemma integrable_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a => ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integrable_zero]
  | insert b s hb ih =>
    simp_rw [Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self b s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma integral_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, (∑ i ∈ s, f i a) ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    simp_rw [Finset.sum_insert hb]
    rw [integral_add (hf b (Finset.mem_insert_self b s))
        (integrable_finset_sum' s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

lemma isFiniteMeasure_smul' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {c : ℝ≥0∞} (hc : c ≠ ∞) : IsFiniteMeasure (c • μ) :=
  ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top hc.lt_top (measure_lt_top μ Set.univ)⟩

lemma isFiniteMeasure_finset_sum' {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (hμ : ∀ i ∈ s, IsFiniteMeasure (μ i)) :
    IsFiniteMeasure (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; infer_instance
  | insert b s hb ih =>
    rw [Finset.sum_insert hb]
    haveI := hμ b (Finset.mem_insert_self b s)
    haveI := ih fun i hi => hμ i (Finset.mem_insert_of_mem hi)
    infer_instance

lemma finset_sum_measure_apply' {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (E : Set α) :
    (∑ i ∈ s, μ i) E = ∑ i ∈ s, μ i E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb, Measure.add_apply, ih]

lemma integrable_finset_sum_measure' {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) {f : α → ℝ}
    (hf : ∀ i ∈ s, Integrable f (μ i)) :
    Integrable f (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integrable_zero_measure]
  | insert b s hb ih =>
    rw [Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self b s)).add_measure
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma integral_finset_sum_measure' {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) {f : α → ℝ}
    (hf : ∀ i ∈ s, Integrable f (μ i)) :
    ∫ a, f a ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫ a, f a ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb]
    rw [integral_add_measure (hf b (Finset.mem_insert_self b s))
        (integrable_finset_sum_measure' s μ fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- Total mass of any `ν ∈ M_k`: `∫ 1 dν = 2^k`. -/
theorem BlackwellMeasure.integral_one {k : ℕ} (ν : BlackwellMeasure k) :
    ∫ _θ, (1 : ℝ) ∂ν.measure = (2 : ℝ) ^ k := by
  have hint : ∀ x : BoolVec k, Integrable (fun θ : BoolVec k → ℝ => θ x) ν.measure := by
    intro x
    refine Integrable.of_bound (continuous_apply x).aestronglyMeasurable 1 ?_
    filter_upwards [ν.ae_mem_simplex] with θ hθ
    rw [Real.norm_eq_abs, abs_of_nonneg (hθ.1 x)]
    calc θ x ≤ ∑ y : BoolVec k, θ y :=
          Finset.single_le_sum (fun y _ => hθ.1 y) (Finset.mem_univ x)
      _ = 1 := hθ.2
  have hsum : ∫ θ, (∑ x : BoolVec k, θ x) ∂ν.measure = ∑ x : BoolVec k, ∫ θ, θ x ∂ν.measure :=
    integral_finset_sum' _ fun x _ => hint x
  have hae : (fun _ : BoolVec k → ℝ => (1 : ℝ)) =ᵐ[ν.measure] fun θ => ∑ x : BoolVec k, θ x := by
    filter_upwards [ν.ae_mem_simplex] with θ hθ
    exact hθ.2.symm
  rw [integral_congr_ae hae, hsum]
  simp [ν.marginal_one]

/-- Elementary channel kernel `φ_k(θ; p) = ∑_x p_x θ_x log₂(θ_x / (p · θ))`
with the convention `0 log₂(0 / q) = 0`. -/
noncomputable def phi_k (k : ℕ) (θ : BoolVec k → ℝ) (p : ProbDist (BoolVec k)) : ℝ :=
  let q := ∑ x' : BoolVec k, p.pmf x' * θ x'
  ∑ x : BoolVec k, p.pmf x *
    (if θ x ≤ 0 ∨ q ≤ 0 then 0 else θ x * log2 (θ x / q))

/-- Equivalent entropy form of `φ_k(θ; p)` on the simplex:
`φ_k(θ; p) = negPLogP (∑_x p_x θ_x) - ∑_x p_x negPLogP (θ_x)`. -/
theorem phi_k_eq_negPLogP {k : ℕ} {θ : BoolVec k → ℝ} (hθ : θ ∈ simplexSet k)
    (p : ProbDist (BoolVec k)) :
    phi_k k θ p = negPLogP (∑ x : BoolVec k, p.pmf x * θ x) -
      ∑ x : BoolVec k, p.pmf x * negPLogP (θ x) := by
  unfold phi_k
  set q := ∑ x' : BoolVec k, p.pmf x' * θ x' with hqdef
  have hq0 : 0 ≤ q := Finset.sum_nonneg fun x _ => mul_nonneg (p.nonneg x) (hθ.1 x)
  rcases eq_or_lt_of_le hq0 with hq_zero | hq_pos
  · have hq0' : q = 0 := hq_zero.symm
    rw [hq0', Known.Certificates.BinarySkewSymmetricBc.negPLogP_zero, zero_sub]
    have hzero : ∀ x : BoolVec k, p.pmf x * θ x = 0 := fun x =>
      le_antisymm (by
        have hle : p.pmf x * θ x ≤ q :=
          Finset.single_le_sum (fun x' _ => mul_nonneg (p.nonneg x') (hθ.1 x')) (Finset.mem_univ x)
        linarith) (mul_nonneg (p.nonneg x) (hθ.1 x))
    have hlhs : (∑ x : BoolVec k, p.pmf x *
        (if θ x ≤ 0 ∨ q ≤ 0 then 0 else θ x * log2 (θ x / q))) = 0 := by
      refine Finset.sum_eq_zero fun x _ => by simp [hq0']
    have hrhs : (∑ x : BoolVec k, p.pmf x * negPLogP (θ x)) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      rcases mul_eq_zero.mp (hzero x) with hpx | htx
      · simp [hpx]
      · simp [htx, Known.Certificates.BinarySkewSymmetricBc.negPLogP_zero]
    dsimp only
    rw [hrhs, neg_zero]
    simp [hq0']
  · have hterm : ∀ x : BoolVec k,
        p.pmf x * (if θ x ≤ 0 ∨ q ≤ 0 then 0 else θ x * log2 (θ x / q)) =
        -(p.pmf x * negPLogP (θ x)) - p.pmf x * θ x * log2 q := by
      intro x
      by_cases htx : θ x ≤ 0
      · have htx0 : θ x = 0 := le_antisymm htx (hθ.1 x)
        simp [htx0, Known.Certificates.BinarySkewSymmetricBc.negPLogP_zero]
      · have htx_pos : 0 < θ x := lt_of_not_ge htx
        rw [if_neg (not_or.mpr ⟨htx, not_le.mpr hq_pos⟩), Bridge.log2_div_pos htx_pos hq_pos]
        unfold negPLogP
        rw [if_neg htx]
        ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul]
    unfold negPLogP
    rw [if_neg (not_le.mpr hq_pos)]
    ring

/-- On `simplexSet k`, `0 ≤ φ_k(θ; p) ≤ 1` (using `negPLogP q ≤ 1 / (e ln 2) ≤ 1` and convexity). -/
lemma phi_k_bounds {k : ℕ} {θ : BoolVec k → ℝ} (hθ : θ ∈ simplexSet k)
    (p : ProbDist (BoolVec k)) :
    0 ≤ phi_k k θ p ∧ phi_k k θ p ≤ 1 := by
  rw [phi_k_eq_negPLogP hθ p]
  have hθ_le : ∀ x, θ x ≤ 1 := fun x =>
    (Finset.single_le_sum (fun y _ => hθ.1 y) (Finset.mem_univ x)).trans_eq hθ.2
  have hq0 : 0 ≤ ∑ x, p.pmf x * θ x :=
    Finset.sum_nonneg fun x _ => mul_nonneg (p.nonneg x) (hθ.1 x)
  have hq1 : ∑ x, p.pmf x * θ x ≤ 1 := by
    calc ∑ x, p.pmf x * θ x ≤ ∑ x, p.pmf x * 1 :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hθ_le x) (p.nonneg x)
      _ = 1 := by simp [p.sum_one]
  constructor
  · -- Concavity of negMulLog: ∑ p_x negMulLog(θ_x) ≤ negMulLog(∑ p_x θ_x)
    have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hconc := Real.strictConcaveOn_negMulLog.concaveOn.le_map_sum
      (t := Finset.univ) (w := p.pmf) (p := θ)
      (fun x _ => p.nonneg x) p.sum_one (fun x _ => hθ.1 x)
    simp only [smul_eq_mul] at hconc
    rw [negPLogP_eq_div_log2 hq0]
    have hsum : ∑ x, p.pmf x * negPLogP (θ x) = (∑ x, p.pmf x * Real.negMulLog (θ x)) / Real.log 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [negPLogP_eq_div_log2 (hθ.1 x)]; ring
    rw [hsum]
    have := div_le_div_of_nonneg_right hconc hl2.le
    linarith
  · -- Upper bound: negPLogP q ≤ binaryEntropy q ≤ 1, and ∑ p_x negPLogP(θ_x) ≥ 0
    have hnn : 0 ≤ ∑ x, p.pmf x * negPLogP (θ x) :=
      Finset.sum_nonneg fun x _ => mul_nonneg (p.nonneg x) (Bridge.negPLogP_nonneg (hθ_le x))
    have hle1 : negPLogP (∑ x, p.pmf x * θ x) ≤ 1 := by
      have h1 : negPLogP (∑ x, p.pmf x * θ x) ≤ binaryEntropy (∑ x, p.pmf x * θ x) := by
        unfold binaryEntropy
        linarith [Bridge.negPLogP_nonneg (show 1 - ∑ x, p.pmf x * θ x ≤ 1 by linarith)]
      exact h1.trans (Known.binaryEntropy_le_one hq0 hq1)
    linarith

/-- Measurability and integrability of `φ_k(·; p)` against any `ν ∈ M_k`. -/
lemma phi_k_integrable {k : ℕ} (ν : BlackwellMeasure k) (p : ProbDist (BoolVec k)) :
    Integrable (fun θ => phi_k k θ p) ν.measure := by
  have hae : (fun θ => phi_k k θ p) =ᵐ[ν.measure]
      fun θ => negPLogP (∑ x, p.pmf x * θ x) - ∑ x, p.pmf x * negPLogP (θ x) := by
    filter_upwards [ν.ae_mem_simplex] with θ hθ
    exact phi_k_eq_negPLogP hθ p
  have hmeas_negPLogP : Measurable negPLogP := by
    unfold negPLogP log2
    exact Measurable.ite (measurableSet_Iic) measurable_const
      ((measurable_id.neg).mul (Real.measurable_log.div_const _))
  have hmeas : Measurable (fun θ : BoolVec k → ℝ =>
      negPLogP (∑ x, p.pmf x * θ x) - ∑ x, p.pmf x * negPLogP (θ x)) := by
    refine (hmeas_negPLogP.comp (Finset.measurable_sum _ fun x _ =>
      measurable_const.mul (measurable_pi_apply x))).sub ?_
    exact Finset.measurable_sum _ fun x _ => measurable_const.mul (hmeas_negPLogP.comp (measurable_pi_apply x))
  refine (Integrable.of_bound hmeas.aestronglyMeasurable 1 ?_).congr hae.symm
  filter_upwards [ν.ae_mem_simplex] with θ hθ
  rw [← phi_k_eq_negPLogP hθ p, Real.norm_eq_abs, abs_of_nonneg (phi_k_bounds hθ p).1]
  exact (phi_k_bounds hθ p).2

/-- Mutual information functional `I_ν(p) = ∫ φ_k(θ; p) dν(θ)` of a Blackwell measure `ν ∈ M_k`. -/
noncomputable def blackwellMI {k : ℕ} (ν : BlackwellMeasure k) (p : ProbDist (BoolVec k)) : ℝ :=
  ∫ θ, phi_k k θ p ∂ν.measure

lemma blackwellMI_nonneg {k : ℕ} (ν : BlackwellMeasure k) (p : ProbDist (BoolVec k)) :
    0 ≤ blackwellMI ν p := by
  unfold blackwellMI
  refine integral_nonneg_of_ae ?_
  filter_upwards [ν.ae_mem_simplex] with θ hθ
  exact (phi_k_bounds hθ p).1

lemma blackwellMI_le {k : ℕ} (ν : BlackwellMeasure k) (p : ProbDist (BoolVec k)) :
    blackwellMI ν p ≤ (2 : ℝ) ^ k := by
  unfold blackwellMI
  calc ∫ θ, phi_k k θ p ∂ν.measure
      ≤ ∫ _θ, (1 : ℝ) ∂ν.measure := by
        refine integral_mono_ae (phi_k_integrable ν p) (integrable_const 1) ?_
        filter_upwards [ν.ae_mem_simplex] with θ hθ
        exact (phi_k_bounds hθ p).2
    _ = (2 : ℝ) ^ k := ν.integral_one

lemma blackwellMI_bddAbove {k : ℕ} (ν : BlackwellMeasure k) :
    BddAbove (Set.range (blackwellMI ν)) :=
  ⟨(2 : ℝ) ^ k, by rintro _ ⟨p, rfl⟩; exact blackwellMI_le ν p⟩

lemma blackwellMI_bddBelow {k : ℕ} (ν : BlackwellMeasure k) :
    BddBelow (Set.range (blackwellMI ν)) :=
  ⟨0, by rintro _ ⟨p, rfl⟩; exact blackwellMI_nonneg ν p⟩

/-! ### Part (a): Blackwell Measure Representation (Converse Measurable & Discrete Realizations) -/

/-- **Theorem 1(a), converse measurable realization:**
Every `ν ∈ M_k` is realized by the measurable channel `dP_x(θ) = θ_x dν(θ)` to `(Δ_{2^k - 1}, B)`,
with `P_x` a probability measure for every `x ∈ {0, 1}^k`. -/
theorem blackwell_converse_realization {k : ℕ} (ν : BlackwellMeasure k) (x : BoolVec k) :
    IsProbabilityMeasure (ν.measure.withDensity (fun θ => ENNReal.ofReal (θ x))) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint : Integrable (fun θ : BoolVec k → ℝ => θ x) ν.measure := by
    refine Integrable.of_bound (continuous_apply x).aestronglyMeasurable 1 ?_
    filter_upwards [ν.ae_mem_simplex] with θ hθ
    rw [Real.norm_eq_abs, abs_of_nonneg (hθ.1 x)]
    exact (Finset.single_le_sum (fun y _ => hθ.1 y) (Finset.mem_univ x)).trans_eq hθ.2
  have hnn : 0 ≤ᵐ[ν.measure] fun θ : BoolVec k → ℝ => θ x := by
    filter_upwards [ν.ae_mem_simplex] with θ hθ; exact hθ.1 x
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ν.marginal_one x, ENNReal.ofReal_one]

/-- **Theorem 1(a), discrete realization:**
Every finite discrete channel `W : DMC (BoolVec k) (Fin m)` induces a finitely supported
Blackwell measure `ν_W = ∑ j, w_j δ_{θ^{(j)}} ∈ M_k` whose `blackwellMI` equals `W.mutualInfo`. -/
noncomputable def dmcToBlackwellMeasure {k m : ℕ} (W : DMC (BoolVec k) (Fin m)) :
    BlackwellMeasure k where
  measure := ∑ j : Fin m,
    let wj : ℝ := ∑ x : BoolVec k, W.trans x j
    if hw : wj = 0 then 0 else
      ENNReal.ofReal wj • Measure.dirac (fun x => W.trans x j / wj)
  isFinite := by
    refine isFiniteMeasure_finset_sum' Finset.univ _ fun j _ => ?_
    dsimp only
    split_ifs with hw
    · infer_instance
    · exact isFiniteMeasure_smul' ENNReal.ofReal_ne_top
  supported := by
    rw [finset_sum_measure_apply']
    refine Finset.sum_eq_zero fun j _ => ?_
    dsimp only
    split_ifs with hw
    · simp
    · simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_simplexSet k).compl]
      have hwpos : 0 < ∑ x : BoolVec k, W.trans x j :=
        lt_of_le_of_ne (Finset.sum_nonneg fun x _ => W.nonneg x j) (Ne.symm hw)
      have hmem : (fun x => W.trans x j / ∑ x', W.trans x' j) ∈ simplexSet k := by
        refine ⟨fun x => div_nonneg (W.nonneg x j) hwpos.le, ?_⟩
        rw [← Finset.sum_div]; exact div_self hw
      simp [hmem]
  marginal_one := fun x => by
    have hsum_int : ∀ j : Fin m, Integrable (fun θ : BoolVec k → ℝ => θ x)
        (if hw : (∑ x' : BoolVec k, W.trans x' j) = 0 then 0 else
          ENNReal.ofReal (∑ x' : BoolVec k, W.trans x' j) •
            Measure.dirac (fun x' => W.trans x' j / ∑ x'', W.trans x'' j)) := by
      intro j; split_ifs with hw
      · exact integrable_zero_measure
      · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    rw [integral_finset_sum_measure' Finset.univ _ (fun j _ => hsum_int j)]
    have hterm : ∀ j : Fin m,
        ∫ θ, θ x ∂(if hw : (∑ x' : BoolVec k, W.trans x' j) = 0 then 0 else
          ENNReal.ofReal (∑ x' : BoolVec k, W.trans x' j) •
            Measure.dirac (fun x' => W.trans x' j / ∑ x'', W.trans x'' j)) = W.trans x j := by
      intro j
      split_ifs with hw
      · rw [integral_zero_measure]
        symm
        have hle : W.trans x j ≤ ∑ x', W.trans x' j :=
          Finset.single_le_sum (fun x' _ => W.nonneg x' j) (Finset.mem_univ x)
        exact le_antisymm (by linarith) (W.nonneg x j)
      · rw [integral_smul_measure, integral_dirac' _ _ (continuous_apply x).stronglyMeasurable]
        have hwpos : 0 < ∑ x' : BoolVec k, W.trans x' j :=
          lt_of_le_of_ne (Finset.sum_nonneg fun x' _ => W.nonneg x' j) (Ne.symm hw)
        simp only [ENNReal.toReal_ofReal hwpos.le, smul_eq_mul]
        exact mul_div_cancel₀ _ hw
    simp_rw [hterm]
    exact W.sum_one x

private lemma phi_k_measurable {k : ℕ} (p : ProbDist (BoolVec k)) :
    Measurable (fun θ : BoolVec k → ℝ => phi_k k θ p) := by
  unfold phi_k log2
  dsimp only
  refine Finset.measurable_sum _ fun x _ => measurable_const.mul ?_
  have hq : Measurable (fun θ : BoolVec k → ℝ => ∑ x', p.pmf x' * θ x') :=
    Finset.measurable_sum _ fun x' _ => measurable_const.mul (measurable_pi_apply x')
  have hset : MeasurableSet { θ : BoolVec k → ℝ | θ x ≤ (0 : ℝ) ∨ ∑ x', p.pmf x' * θ x' ≤ (0 : ℝ) } :=
    (measurableSet_Iic.preimage (measurable_pi_apply x)).union (measurableSet_Iic.preimage hq)
  exact Measurable.ite hset measurable_const
    ((measurable_pi_apply x).mul ((Real.measurable_log.comp ((measurable_pi_apply x).div hq)).div_const (Real.log 2)))

/-- **Theorem 1(a), exact mutual-information match for discrete channels:**
`blackwellMI (dmcToBlackwellMeasure W) p = W.mutualInfo p`. -/
theorem blackwellMI_dmcToBlackwellMeasure {k m : ℕ} (W : DMC (BoolVec k) (Fin m))
    (p : ProbDist (BoolVec k)) :
    blackwellMI (dmcToBlackwellMeasure W) p = W.mutualInfo p := by
  unfold blackwellMI dmcToBlackwellMeasure
  dsimp only
  have hmeas_phi := (phi_k_measurable p).stronglyMeasurable
  have hint : ∀ j : Fin m, Integrable (fun θ => phi_k k θ p)
      (if hw : (∑ x' : BoolVec k, W.trans x' j) = 0 then 0 else
        ENNReal.ofReal (∑ x' : BoolVec k, W.trans x' j) •
          Measure.dirac (fun x' => W.trans x' j / ∑ x'', W.trans x'' j)) := by
    intro j; split_ifs with hw
    · exact integrable_zero_measure
    · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_finset_sum_measure' Finset.univ _ (fun j _ => hint j)]
  rw [Known.mutualInfo_eq_entropy_output_sub]
  unfold shannonEntropy
  simp only [Known.joint_snd_pmf]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun x j => p.pmf x * negPLogP (W.trans x j))]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hw : (∑ x' : BoolVec k, W.trans x' j) = 0
  · rw [dif_pos hw, integral_zero_measure]
    have hW0 : ∀ x, W.trans x j = 0 := fun x =>
      le_antisymm (by
        have hle := Finset.single_le_sum (fun x' _ => W.nonneg x' j) (Finset.mem_univ x)
        linarith) (W.nonneg x j)
    simp [hW0, Known.Certificates.BinarySkewSymmetricBc.negPLogP_zero]
  · rw [dif_neg hw, integral_smul_measure, integral_dirac' _ _ hmeas_phi]
    have hwpos : 0 < ∑ x' : BoolVec k, W.trans x' j :=
      lt_of_le_of_ne (Finset.sum_nonneg fun x' _ => W.nonneg x' j) (Ne.symm hw)
    simp only [ENNReal.toReal_ofReal hwpos.le, smul_eq_mul]
    set wj := ∑ x' : BoolVec k, W.trans x' j
    set θj : BoolVec k → ℝ := fun x => W.trans x j / wj
    have hθj : θj ∈ simplexSet k :=
      ⟨fun x => div_nonneg (W.nonneg x j) hwpos.le, by rw [← Finset.sum_div]; exact div_self hw⟩
    rw [phi_k_eq_negPLogP hθj p]
    have hq_eq : ∑ x, p.pmf x * θj x = (∑ x, p.pmf x * W.trans x j) / wj := by
      simp only [θj, ← mul_div_assoc, ← Finset.sum_div]
    rw [hq_eq, mul_sub]
    have h1 : wj * negPLogP ((∑ x, p.pmf x * W.trans x j) / wj) =
        negPLogP (∑ x, p.pmf x * W.trans x j) -
          ((∑ x, p.pmf x * W.trans x j) / wj) * negPLogP wj := by
      have hmul := negPLogP_mul_nonneg hwpos.le
        (div_nonneg (Finset.sum_nonneg (s := Finset.univ) fun x _ => mul_nonneg (p.nonneg x) (W.nonneg x j)) hwpos.le)
      rw [mul_div_cancel₀ _ hw] at hmul
      linarith
    have h2 : wj * ∑ x, p.pmf x * negPLogP (θj x) =
        (∑ x, p.pmf x * negPLogP (W.trans x j)) -
          ((∑ x, p.pmf x * W.trans x j) / wj) * negPLogP wj := by
      rw [Finset.mul_sum]
      have hterm : ∀ x, wj * (p.pmf x * negPLogP (θj x)) =
          p.pmf x * negPLogP (W.trans x j) - (p.pmf x * W.trans x j / wj) * negPLogP wj := by
        intro x
        have hmul := negPLogP_mul_nonneg hwpos.le (div_nonneg (W.nonneg x j) hwpos.le)
        rw [mul_div_cancel₀ _ hw] at hmul
        have : wj * (p.pmf x * negPLogP (θj x)) = p.pmf x * (wj * negPLogP (W.trans x j / wj)) := by ring
        rw [this]
        have hmul' : wj * negPLogP (W.trans x j / wj) =
            negPLogP (W.trans x j) - (W.trans x j / wj) * negPLogP wj := by linarith
        rw [hmul']; ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div]
    linarith

/-- The converse finite realization in Theorem 1(a). A finitely supported Blackwell measure
represented by `m` weighted atoms is the experiment of the `m`-output channel
`W(j | x) = w_j θ^{(j)}_x`. -/
theorem blackwell_finite_converse_realization {k m : ℕ} (ν : BlackwellMeasure k)
    (θ : Fin m → BoolVec k → ℝ) (w : Fin m → ℝ)
    (hθ : ∀ j, θ j ∈ simplexSet k) (hw : ∀ j, 0 ≤ w j)
    (hν : ν.measure = ∑ j : Fin m, ENNReal.ofReal (w j) • Measure.dirac (θ j)) :
    ∃ W : DMC (BoolVec k) (Fin m), (∀ x j, W.trans x j = w j * θ j x) ∧
      (∀ p, W.mutualInfo p = blackwellMI ν p) := by
  have hrows (x : BoolVec k) : ∑ j : Fin m, w j * θ j x = 1 := by
    have hint (j : Fin m) : Integrable (fun a : BoolVec k → ℝ => a x)
        (ENNReal.ofReal (w j) • Measure.dirac (θ j)) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    have hterm (j : Fin m) :
        ∫ a, a x ∂(ENNReal.ofReal (w j) • Measure.dirac (θ j)) = w j * θ j x := by
      rw [integral_smul_measure, integral_dirac' _ _ (continuous_apply x).stronglyMeasurable,
        smul_eq_mul, ENNReal.toReal_ofReal (hw j)]
    have h := ν.marginal_one x
    rw [hν, integral_finset_sum_measure' Finset.univ _ (fun j _ => hint j)] at h
    simpa only [hterm] using h
  let W : DMC (BoolVec k) (Fin m) :=
    { trans := fun x j => w j * θ j x
      nonneg := fun x j => mul_nonneg (hw j) ((hθ j).1 x)
      sum_one := hrows }
  have hmass (j : Fin m) : ∑ x : BoolVec k, W.trans x j = w j := by
    change (∑ x : BoolVec k, w j * θ j x) = w j
    rw [← Finset.mul_sum, (hθ j).2, mul_one]
  have hnormalized : (dmcToBlackwellMeasure W).measure = ν.measure := by
    rw [hν]
    unfold dmcToBlackwellMeasure
    dsimp only
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hmass]
    by_cases hj : w j = 0
    · simp [hj]
    · have hp : (fun x => W.trans x j / w j) = θ j := by
        funext x
        change w j * θ j x / w j = θ j x
        exact mul_div_cancel_left₀ _ hj
      simp [hj, hp]
  refine ⟨W, fun _ _ => rfl, fun p => ?_⟩
  have h := (blackwellMI_dmcToBlackwellMeasure W p).symm
  unfold blackwellMI at h ⊢
  rwa [hnormalized] at h

/-- A Blackwell measure supported on `m` distinct simplex points is realized on `Fin m`. -/
theorem blackwell_finite_support_realization {k m : ℕ} (ν : BlackwellMeasure k)
    (θ : Fin m → BoolVec k → ℝ) (hθ : ∀ j, θ j ∈ simplexSet k)
    (hinj : Function.Injective θ) (hν : ∀ᵐ a ∂ν.measure, a ∈ Set.range θ) :
    ∃ W : DMC (BoolVec k) (Fin m),
      (∀ x j, W.trans x j = (ν.measure {θ j}).toReal * θ j x) ∧
      (∀ p, W.mutualInfo p = blackwellMI ν p) := by
  classical
  have hae : ∀ᵐ a ∂ν.measure, a ∈ Finset.univ.image θ := by
    filter_upwards [hν] with a ha
    obtain ⟨j, rfl⟩ := ha
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
  have hsum := Measure.ae_mem_finset_iff.mp hae
  rw [Finset.sum_image hinj.injOn] at hsum
  refine blackwell_finite_converse_realization ν θ (fun j => (ν.measure {θ j}).toReal)
    hθ (fun _ => ENNReal.toReal_nonneg) ?_
  simp only [ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact hsum

/-! ### Part (b): Global Convexity and Symmetrization of `F_J^{(k)}` and `F_{G^{(k)}, K^{(k)}, λ}` -/

/-- Convex combination of two Blackwell measures `α ν₁ + (1 - α) ν₂ ∈ M_k`. -/
noncomputable def BlackwellMeasure.mix {k : ℕ} (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (ν₁ ν₂ : BlackwellMeasure k) : BlackwellMeasure k where
  measure := ENNReal.ofReal α • ν₁.measure + ENNReal.ofReal (1 - α) • ν₂.measure
  isFinite := by
    haveI := isFiniteMeasure_smul' (μ := ν₁.measure) (c := ENNReal.ofReal α) ENNReal.ofReal_ne_top
    haveI := isFiniteMeasure_smul' (μ := ν₂.measure) (c := ENNReal.ofReal (1 - α)) ENNReal.ofReal_ne_top
    infer_instance
  supported := by
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, ν₁.supported, ν₂.supported,
      mul_zero, add_zero]
  marginal_one := fun x => by
    have hint : ∀ (ν : BlackwellMeasure k), Integrable (fun θ : BoolVec k → ℝ => θ x) ν.measure := by
      intro ν
      refine Integrable.of_bound (continuous_apply x).aestronglyMeasurable 1 ?_
      filter_upwards [ν.ae_mem_simplex] with θ hθ
      rw [Real.norm_eq_abs, abs_of_nonneg (hθ.1 x)]
      exact (Finset.single_le_sum (fun y _ => hθ.1 y) (Finset.mem_univ x)).trans_eq hθ.2
    rw [integral_add_measure ((hint ν₁).smul_measure ENNReal.ofReal_ne_top)
        ((hint ν₂).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal h0, ENNReal.toReal_ofReal (by linarith),
      smul_eq_mul, smul_eq_mul, ν₁.marginal_one x, ν₂.marginal_one x]
    ring

/-- Linearity of `blackwellMI` in `ν ∈ M_k`. -/
theorem blackwellMI_mix {k : ℕ} (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (ν₁ ν₂ : BlackwellMeasure k) (p : ProbDist (BoolVec k)) :
    blackwellMI (BlackwellMeasure.mix α h0 h1 ν₁ ν₂) p =
      α * blackwellMI ν₁ p + (1 - α) * blackwellMI ν₂ p := by
  unfold blackwellMI BlackwellMeasure.mix
  dsimp only
  rw [integral_add_measure ((phi_k_integrable ν₁ p).smul_measure ENNReal.ofReal_ne_top)
      ((phi_k_integrable ν₂ p).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal h0, ENNReal.toReal_ofReal (by linarith),
    smul_eq_mul, smul_eq_mul]

/-- The two-auxiliary concave-envelope functional `F_{G^{(k)}, K^{(k)}, λ}(p)` (eq. `eq:FGKlam_def`). -/
noncomputable def funcFGKlam {k : ℕ}
    (IY IZ : ProbDist (BoolVec k) → ℝ) (lam : ℝ)
    (νG νK : BlackwellMeasure k) (p : ProbDist (BoolVec k)) : ℝ :=
  let IG := blackwellMI νG
  let IK := blackwellMI νK
  ((1 + lam) / 2) * (IY p + IZ p) +
  concaveEnv (fun q => ((1 - lam) / 2) * (IY q - IG q) + concaveEnv (fun r => IG r - IY r) q) p +
  concaveEnv (fun q => ((1 - lam) / 2) * (IZ q - IK q) + concaveEnv (fun r => IK r - IZ r) q) p +
  concaveEnv (fun q => ((1 - lam) / 2) * IK q - ((1 + lam) / 2) * IG q) p +
  concaveEnv (fun q => ((1 - lam) / 2) * IG q - ((1 + lam) / 2) * IK q) p

/-- The single-auxiliary concave-envelope functional `F_{J^{(k)}}(p)` (eq. `eq:FJ_def`). -/
noncomputable def funcFJ {k : ℕ}
    (IY IZ : ProbDist (BoolVec k) → ℝ)
    (νJ : BlackwellMeasure k) (p : ProbDist (BoolVec k)) : ℝ :=
  let IJ := blackwellMI νJ
  (1 / 2 : ℝ) * (IY p + IZ p) +
  concaveEnv (fun q => (1 / 2 : ℝ) * (IY q - IJ q) + concaveEnv (fun r => IJ r - IY r) q) p +
  concaveEnv (fun q => (1 / 2 : ℝ) * (IZ q - IJ q) + concaveEnv (fun r => IJ r - IZ r) q) p

/-- **Theorem 1(b), global joint convexity of `F_{G^{(k)}, K^{(k)}, λ}(p)` on `M_k × M_k`:**
For any bounded `IY, IZ`, any `λ ∈ [0, 1]`, any `α ∈ [0, 1]`, and any `p ∈ Δ_{2^k - 1}`,
`F_{G, K, λ}(α νG₁ + (1-α) νG₂, α νK₁ + (1-α) νK₂; p) ≤ α F(νG₁, νK₁; p) + (1-α) F(νG₂, νK₂; p)`. -/
theorem funcFGKlam_convex {k : ℕ}
    (IY IZ : ProbDist (BoolVec k) → ℝ)
    (hIY_ab : BddAbove (Set.range IY)) (hIY_bl : BddBelow (Set.range IY))
    (hIZ_ab : BddAbove (Set.range IZ)) (hIZ_bl : BddBelow (Set.range IZ))
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (νG₁ νG₂ νK₁ νK₂ : BlackwellMeasure k) (p : ProbDist (BoolVec k)) :
    funcFGKlam IY IZ lam (BlackwellMeasure.mix α hα0 hα1 νG₁ νG₂)
      (BlackwellMeasure.mix α hα0 hα1 νK₁ νK₂) p ≤
    α * funcFGKlam IY IZ lam νG₁ νK₁ p + (1 - α) * funcFGKlam IY IZ lam νG₂ νK₂ p := by
  have hnest : ∀ (IY' : ProbDist (BoolVec k) → ℝ),
      BddAbove (Set.range IY') → BddBelow (Set.range IY') →
      ∀ (ν₁ ν₂ : BlackwellMeasure k),
      concaveEnv (fun q => ((1 - lam) / 2) * (IY' q - blackwellMI (BlackwellMeasure.mix α hα0 hα1 ν₁ ν₂) q) +
        concaveEnv (fun r => blackwellMI (BlackwellMeasure.mix α hα0 hα1 ν₁ ν₂) r - IY' r) q) p ≤
      α * concaveEnv (fun q => ((1 - lam) / 2) * (IY' q - blackwellMI ν₁ q) +
        concaveEnv (fun r => blackwellMI ν₁ r - IY' r) q) p +
      (1 - α) * concaveEnv (fun q => ((1 - lam) / 2) * (IY' q - blackwellMI ν₂ q) +
        concaveEnv (fun r => blackwellMI ν₂ r - IY' r) q) p := by
    intro IY' hA hB ν₁ ν₂
    have hbdd_in1 : BddAbove (Set.range (fun r => blackwellMI ν₁ r - IY' r)) :=
      bddAbove_sub_of_bdd (blackwellMI_bddAbove ν₁) hB
    have hbdd_in2 : BddAbove (Set.range (fun r => blackwellMI ν₂ r - IY' r)) :=
      bddAbove_sub_of_bdd (blackwellMI_bddAbove ν₂) hB
    have hbdd_out1 : BddAbove (Set.range (fun q =>
        ((1 - lam) / 2) * (IY' q - blackwellMI ν₁ q) + concaveEnv (fun r => blackwellMI ν₁ r - IY' r) q)) := by
      obtain ⟨M1, hM1⟩ := bddAbove_sub_of_bdd hA (blackwellMI_bddBelow ν₁)
      obtain ⟨M2, hM2⟩ := concaveEnv_bddAbove hbdd_in1
      exact ⟨((1 - lam) / 2) * M1 + M2, by
        rintro _ ⟨q, rfl⟩
        have := hM1 ⟨q, rfl⟩
        have := hM2 ⟨q, rfl⟩
        nlinarith⟩
    have hbdd_out2 : BddAbove (Set.range (fun q =>
        ((1 - lam) / 2) * (IY' q - blackwellMI ν₂ q) + concaveEnv (fun r => blackwellMI ν₂ r - IY' r) q)) := by
      obtain ⟨M1, hM1⟩ := bddAbove_sub_of_bdd hA (blackwellMI_bddBelow ν₂)
      obtain ⟨M2, hM2⟩ := concaveEnv_bddAbove hbdd_in2
      exact ⟨((1 - lam) / 2) * M1 + M2, by
        rintro _ ⟨q, rfl⟩
        have := hM1 ⟨q, rfl⟩
        have := hM2 ⟨q, rfl⟩
        nlinarith⟩
    have hpt : ∀ q,
        ((1 - lam) / 2) * (IY' q - blackwellMI (BlackwellMeasure.mix α hα0 hα1 ν₁ ν₂) q) +
          concaveEnv (fun r => blackwellMI (BlackwellMeasure.mix α hα0 hα1 ν₁ ν₂) r - IY' r) q ≤
        α * (((1 - lam) / 2) * (IY' q - blackwellMI ν₁ q) + concaveEnv (fun r => blackwellMI ν₁ r - IY' r) q) +
        (1 - α) * (((1 - lam) / 2) * (IY' q - blackwellMI ν₂ q) + concaveEnv (fun r => blackwellMI ν₂ r - IY' r) q) := by
      intro q
      have hin : concaveEnv (fun r => blackwellMI (BlackwellMeasure.mix α hα0 hα1 ν₁ ν₂) r - IY' r) q ≤
          α * concaveEnv (fun r => blackwellMI ν₁ r - IY' r) q +
          (1 - α) * concaveEnv (fun r => blackwellMI ν₂ r - IY' r) q := by
        have hrew : (fun r => blackwellMI (BlackwellMeasure.mix α hα0 hα1 ν₁ ν₂) r - IY' r) =
            (fun r => α * (blackwellMI ν₁ r - IY' r) + (1 - α) * (blackwellMI ν₂ r - IY' r)) := by
          funext r; rw [blackwellMI_mix]; ring
        rw [hrew]
        exact concaveEnv_convex_comb_le hbdd_in1 hbdd_in2 hα0 hα1 q
      rw [blackwellMI_mix]
      linarith
    have hbdd_comb : BddAbove (Set.range (fun q =>
        α * (((1 - lam) / 2) * (IY' q - blackwellMI ν₁ q) + concaveEnv (fun r => blackwellMI ν₁ r - IY' r) q) +
        (1 - α) * (((1 - lam) / 2) * (IY' q - blackwellMI ν₂ q) + concaveEnv (fun r => blackwellMI ν₂ r - IY' r) q))) := by
      obtain ⟨M1, hM1⟩ := hbdd_out1
      obtain ⟨M2, hM2⟩ := hbdd_out2
      exact ⟨α * M1 + (1 - α) * M2, by
        rintro _ ⟨q, rfl⟩
        have := hM1 ⟨q, rfl⟩
        have := hM2 ⟨q, rfl⟩
        nlinarith⟩
    calc concaveEnv _ p
        ≤ concaveEnv (fun q =>
            α * (((1 - lam) / 2) * (IY' q - blackwellMI ν₁ q) + concaveEnv (fun r => blackwellMI ν₁ r - IY' r) q) +
            (1 - α) * (((1 - lam) / 2) * (IY' q - blackwellMI ν₂ q) + concaveEnv (fun r => blackwellMI ν₂ r - IY' r) q)) p :=
          concaveEnv_mono hbdd_comb hpt p
      _ ≤ _ := concaveEnv_convex_comb_le hbdd_out1 hbdd_out2 hα0 hα1 p
  have hmid : ∀ (νA₁ νA₂ νB₁ νB₂ : BlackwellMeasure k),
      concaveEnv (fun q => ((1 - lam) / 2) * blackwellMI (BlackwellMeasure.mix α hα0 hα1 νA₁ νA₂) q -
        ((1 + lam) / 2) * blackwellMI (BlackwellMeasure.mix α hα0 hα1 νB₁ νB₂) q) p ≤
      α * concaveEnv (fun q => ((1 - lam) / 2) * blackwellMI νA₁ q - ((1 + lam) / 2) * blackwellMI νB₁ q) p +
      (1 - α) * concaveEnv (fun q => ((1 - lam) / 2) * blackwellMI νA₂ q - ((1 + lam) / 2) * blackwellMI νB₂ q) p := by
    intro νA₁ νA₂ νB₁ νB₂
    have hrew : (fun q => ((1 - lam) / 2) * blackwellMI (BlackwellMeasure.mix α hα0 hα1 νA₁ νA₂) q -
          ((1 + lam) / 2) * blackwellMI (BlackwellMeasure.mix α hα0 hα1 νB₁ νB₂) q) =
        (fun q => α * (((1 - lam) / 2) * blackwellMI νA₁ q - ((1 + lam) / 2) * blackwellMI νB₁ q) +
          (1 - α) * (((1 - lam) / 2) * blackwellMI νA₂ q - ((1 + lam) / 2) * blackwellMI νB₂ q)) := by
      funext q; rw [blackwellMI_mix, blackwellMI_mix]; ring
    rw [hrew]
    have hbdd1 : BddAbove (Set.range (fun q =>
        ((1 - lam) / 2) * blackwellMI νA₁ q - ((1 + lam) / 2) * blackwellMI νB₁ q)) :=
      ⟨((1 - lam) / 2) * (2 : ℝ) ^ k, by
        rintro _ ⟨q, rfl⟩
        have := blackwellMI_le νA₁ q
        have := blackwellMI_nonneg νB₁ q
        nlinarith⟩
    have hbdd2 : BddAbove (Set.range (fun q =>
        ((1 - lam) / 2) * blackwellMI νA₂ q - ((1 + lam) / 2) * blackwellMI νB₂ q)) :=
      ⟨((1 - lam) / 2) * (2 : ℝ) ^ k, by
        rintro _ ⟨q, rfl⟩
        have := blackwellMI_le νA₂ q
        have := blackwellMI_nonneg νB₂ q
        nlinarith⟩
    exact concaveEnv_convex_comb_le hbdd1 hbdd2 hα0 hα1 p
  unfold funcFGKlam
  have h1 := hnest IY hIY_ab hIY_bl νG₁ νG₂
  have h2 := hnest IZ hIZ_ab hIZ_bl νK₁ νK₂
  have h3 := hmid νK₁ νK₂ νG₁ νG₂
  have h4 := hmid νG₁ νG₂ νK₁ νK₂
  linarith

/-- The single-auxiliary functional is the diagonal two-auxiliary functional at zero weight. -/
theorem funcFJ_eq_funcFGKlam_zero {k : ℕ}
    (IY IZ : ProbDist (BoolVec k) → ℝ)
    (ν : BlackwellMeasure k) (p : ProbDist (BoolVec k)) :
    funcFJ IY IZ ν p = funcFGKlam IY IZ 0 ν ν p := by
  have hzero : concaveEnv (fun q => ((1 - (0 : ℝ)) / 2) * blackwellMI ν q -
      ((1 + (0 : ℝ)) / 2) * blackwellMI ν q) p = 0 := by
    have h0 : (fun q => ((1 - (0 : ℝ)) / 2) * blackwellMI ν q -
        ((1 + (0 : ℝ)) / 2) * blackwellMI ν q) = fun _ => 0 := by
      funext q
      ring
    rw [h0]
    exact le_antisymm (concaveEnv_le_const (fun _ => le_rfl) p)
      (le_concaveEnv ⟨0, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩ p)
  unfold funcFJ funcFGKlam
  dsimp only
  rw [hzero]
  norm_num

/-- **Theorem 1(b), global convexity of `F_{J^{(k)}}(p)` on `M_k`:** -/
theorem funcFJ_convex {k : ℕ}
    (IY IZ : ProbDist (BoolVec k) → ℝ)
    (hIY_ab : BddAbove (Set.range IY)) (hIY_bl : BddBelow (Set.range IY))
    (hIZ_ab : BddAbove (Set.range IZ)) (hIZ_bl : BddBelow (Set.range IZ))
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (ν₁ ν₂ : BlackwellMeasure k) (p : ProbDist (BoolVec k)) :
    funcFJ IY IZ (BlackwellMeasure.mix α hα0 hα1 ν₁ ν₂) p ≤
    α * funcFJ IY IZ ν₁ p + (1 - α) * funcFJ IY IZ ν₂ p := by
  simp only [funcFJ_eq_funcFGKlam_zero]
  exact funcFGKlam_convex IY IZ hIY_ab hIY_bl hIZ_ab hIZ_bl le_rfl zero_le_one hα0 hα1 ν₁ ν₂ ν₁ ν₂ p

/-! ### Part (c): Product-Atom Factorization of `φ_k` and the Exact `k`-Letter KKT Multiplier Law -/

/-- One-letter kernel `φ_1(θ; t)` for `θ = (θ_0, θ_1) ∈ Δ_1` and `t ∈ [0, 1]`. -/
noncomputable def phi_1 (θ0 θ1 t : ℝ) : ℝ :=
  let q := (1 - t) * θ0 + t * θ1
  negPLogP q - ((1 - t) * negPLogP θ0 + t * negPLogP θ1)

/-- Tensor product of `k` one-letter likelihood vectors `θ^{(1)} ⊗ ... ⊗ θ^{(k)}`. -/
def prodAtom {k : ℕ} (θ : Fin k → Bool → ℝ) : BoolVec k → ℝ :=
  fun x => ∏ i : Fin k, θ i (x i)

/-- Tensor product of `k` Bernoulli input probabilities `Bern(t_1) ⊗ ... ⊗ Bern(t_k)`. -/
def prodBern {k : ℕ} (t : Fin k → ℝ) (ht0 : ∀ i, 0 ≤ t i) (ht1 : ∀ i, t i ≤ 1) :
    ProbDist (BoolVec k) where
  pmf x := ∏ i : Fin k, if x i then t i else 1 - t i
  nonneg x := Finset.prod_nonneg fun i _ => by
    cases x i <;> simp <;> linarith [ht0 i, ht1 i]
  sum_one := by
    rw [← Fintype.prod_sum (fun (i : Fin k) (b : Bool) => if b then t i else 1 - t i)]
    refine Finset.prod_eq_one fun i _ => ?_
    simp [Fintype.sum_bool]

/-- Product rule for `negPLogP` over a finite set of nonnegative reals. -/
lemma negPLogP_prod_finset {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) :
    negPLogP (∏ i ∈ s, a i) = ∑ i ∈ s, (∏ j ∈ s.erase i, a j) * negPLogP (a i) := by
  induction s using Finset.induction_on with
  | empty => simp [Known.Certificates.BinarySkewSymmetricBc.negPLogP_one]
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, negPLogP_mul_nonneg (ha b (Finset.mem_insert_self b s))
        (Finset.prod_nonneg fun i hi => ha i (Finset.mem_insert_of_mem hi))]
    rw [ih (fun i hi => ha i (Finset.mem_insert_of_mem hi)), Finset.mul_sum,
      Finset.sum_insert hb, Finset.erase_insert hb]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hib : i ≠ b := fun h => hb (h ▸ hi)
    rw [Finset.erase_insert_of_ne hib.symm, Finset.prod_insert (fun h => hb (Finset.mem_of_mem_erase h))]
    ring

/-- **Theorem 1(c), product-atom factorization of `φ_k`:**
For any product atom `θ = ⊗_i θ^{(i)}` and product input `p = ⊗_i Bern(t_i)`,
`φ_k(θ; p) = ∑_i (∏_{j ≠ i} q_j) φ_1(θ^{(i)}_0, θ^{(i)}_1; t_i)`
where `q_j = (1 - t_j) θ^{(j)}_0 + t_j θ^{(j)}_1`. -/
theorem phi_k_prodAtom {k : ℕ}
    (θ : Fin k → Bool → ℝ) (hθ0 : ∀ i b, 0 ≤ θ i b) (hθ1 : ∀ i, θ i false + θ i true = 1)
    (t : Fin k → ℝ) (ht0 : ∀ i, 0 ≤ t i) (ht1 : ∀ i, t i ≤ 1) :
    phi_k k (prodAtom θ) (prodBern t ht0 ht1) =
      ∑ i : Fin k,
        (∏ j ∈ Finset.univ.erase i, ((1 - t j) * θ j false + t j * θ j true)) *
        phi_1 (θ i false) (θ i true) (t i) := by
  have hθ_mem : prodAtom θ ∈ simplexSet k := by
    refine ⟨fun x => Finset.prod_nonneg fun i _ => hθ0 i (x i), ?_⟩
    unfold prodAtom
    rw [← Fintype.prod_sum]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [Fintype.sum_bool]; linarith [hθ1 i]
  rw [phi_k_eq_negPLogP hθ_mem]
  -- q_j := (1 - t j) * θ j false + t j * θ j true
  let q : Fin k → ℝ := fun j => (1 - t j) * θ j false + t j * θ j true
  have hq_nn : ∀ j, 0 ≤ q j := fun j =>
    add_nonneg (mul_nonneg (by linarith [ht1 j]) (hθ0 j false)) (mul_nonneg (ht0 j) (hθ0 j true))
  have hQ_prod : (∑ x : BoolVec k, (prodBern t ht0 ht1).pmf x * prodAtom θ x) = ∏ j : Fin k, q j := by
    simp only [prodBern, prodAtom, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun (j : Fin k) (b : Bool) => (if b then t j else 1 - t j) * θ j b)]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [Fintype.sum_bool, ite_true, ite_false, Bool.false_eq_true, q]
    ring
  rw [hQ_prod, negPLogP_prod_finset Finset.univ q (fun j _ => hq_nn j)]
  -- Expand ∑_x p_x negPLogP(∏_i θ_i(x_i))
  have hsum_neg : (∑ x : BoolVec k, (prodBern t ht0 ht1).pmf x * negPLogP (prodAtom θ x)) =
      ∑ i : Fin k, (∏ j ∈ Finset.univ.erase i, q j) *
        ((1 - t i) * negPLogP (θ i false) + t i * negPLogP (θ i true)) := by
    have hinner : ∀ x : BoolVec k,
        (prodBern t ht0 ht1).pmf x * negPLogP (prodAtom θ x) =
        ∑ i : Fin k, (prodBern t ht0 ht1).pmf x *
          ((∏ j ∈ Finset.univ.erase i, θ j (x j)) * negPLogP (θ i (x i))) := by
      intro x
      unfold prodAtom
      rw [negPLogP_prod_finset Finset.univ (fun i => θ i (x i)) (fun i _ => hθ0 i (x i)), Finset.mul_sum]
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    -- Split the sum over x : BoolVec k into x i and (fun j : {j // j ≠ i} => x j)
    let f : Fin k → Bool → ℝ := fun j b =>
      if j = i then (if b then t i else 1 - t i) * negPLogP (θ i b)
      else (if b then t j else 1 - t j) * θ j b
    have hprod_f : ∀ x : BoolVec k,
        (prodBern t ht0 ht1).pmf x * ((∏ j ∈ Finset.univ.erase i, θ j (x j)) * negPLogP (θ i (x i))) =
        ∏ j : Fin k, f j (x j) := by
      intro x
      rw [← Finset.mul_prod_erase Finset.univ (fun j => f j (x j)) (Finset.mem_univ i)]
      have h1 : f i (x i) = (if x i then t i else 1 - t i) * negPLogP (θ i (x i)) := by simp [f]
      have h2 : ∏ j ∈ Finset.univ.erase i, f j (x j) =
          (∏ j ∈ Finset.univ.erase i, if x j then t j else 1 - t j) *
          (∏ j ∈ Finset.univ.erase i, θ j (x j)) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j hj => ?_
        simp [f, Finset.ne_of_mem_erase hj]
      rw [h1, h2]
      unfold prodBern
      dsimp only
      rw [← Finset.mul_prod_erase Finset.univ (fun j => if x j then t j else 1 - t j) (Finset.mem_univ i)]
      ring
    simp_rw [hprod_f]
    rw [← Fintype.prod_sum, ← Finset.mul_prod_erase Finset.univ (fun j => ∑ b : Bool, f j b) (Finset.mem_univ i)]
    have hfi : (∑ b : Bool, f i b) = (1 - t i) * negPLogP (θ i false) + t i * negPLogP (θ i true) := by
      simp only [Fintype.sum_bool, f, ↓reduceIte, Bool.false_eq_true]; ring
    have hfj : ∀ j ∈ Finset.univ.erase i, (∑ b : Bool, f j b) = q j := by
      intro j hj
      simp only [Fintype.sum_bool, f, Finset.ne_of_mem_erase hj, ↓reduceIte, Bool.false_eq_true, q]
      ring
    rw [hfi, Finset.prod_congr rfl hfj]
    ring
  rw [hsum_neg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold phi_1 q
  ring

/-- **Theorem 1(c), exact `k`-letter KKT multiplier law (eq. `eq:k_mult_law`):**
Given one-letter multipliers `(λ₀, λ₁) ∈ ℝ²`, define
`λ_{x^k} := 2^{-(k-1)} ∑_{i=1}^k λ_{x_i}` for `x^k ∈ {0, 1}^k`.
Then:
1. On every product atom `θ = ⊗ θ^{(i)}`, if `ℓ₁(θ^{(i)}) = λ₀ θ^{(i)}_0 + λ₁ θ^{(i)}_1`
   for every `i`, then `2^{-(k-1)} ∑_i ℓ₁(θ^{(i)}) = ∑_{x^k} λ_{x^k} θ_{x^k}`;
2. `(1 / k) ∑_{x^k} λ_{x^k} = λ₀ + λ₁` (for `k ≥ 1`);
3. If `ℓ_k(θ) ≥ ∑_{x^k} λ_{x^k} θ_{x^k} - δ` for all `θ ∈ Δ_{2^k - 1}`, then for every
   `ν ∈ M_k`, `(1/k) ∫ ℓ_k dν ≥ λ₀ + λ₁ - (2^k / k) δ`. -/
noncomputable def kLetterMultiplier (k : ℕ) (lam0 lam1 : ℝ) (x : BoolVec k) : ℝ :=
  ((2 : ℝ) ^ (k - 1))⁻¹ * ∑ i : Fin k, if x i then lam1 else lam0

theorem kLetterMultiplier_prodAtom {k : ℕ} (lam0 lam1 : ℝ)
    (θ : Fin k → Bool → ℝ) (hθ1 : ∀ i, θ i false + θ i true = 1) :
    ((2 : ℝ) ^ (k - 1))⁻¹ * ∑ i : Fin k, (lam0 * θ i false + lam1 * θ i true) =
      ∑ x : BoolVec k, kLetterMultiplier k lam0 lam1 x * prodAtom θ x := by
  unfold kLetterMultiplier prodAtom
  simp_rw [mul_assoc, ← Finset.mul_sum]
  congr 1
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  let f : Fin k → Bool → ℝ := fun j b =>
    if j = i then (if b then lam1 else lam0) * θ i b else θ j b
  have hprod : ∀ x : BoolVec k,
      (if x i then lam1 else lam0) * (∏ j : Fin k, θ j (x j)) = ∏ j : Fin k, f j (x j) := by
    intro x
    rw [← Finset.mul_prod_erase Finset.univ (fun j => f j (x j)) (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ (fun j => θ j (x j)) (Finset.mem_univ i)]
    have h1 : f i (x i) = (if x i then lam1 else lam0) * θ i (x i) := by simp [f]
    have h2 : ∏ j ∈ Finset.univ.erase i, f j (x j) = ∏ j ∈ Finset.univ.erase i, θ j (x j) :=
      Finset.prod_congr rfl fun j hj => by simp [f, Finset.ne_of_mem_erase hj]
    rw [h1, h2]; ring
  simp_rw [hprod]
  rw [← Fintype.prod_sum, ← Finset.mul_prod_erase Finset.univ (fun j => ∑ b : Bool, f j b) (Finset.mem_univ i)]
  have h1 : (∑ b : Bool, f i b) = lam0 * θ i false + lam1 * θ i true := by
    simp only [Fintype.sum_bool, f, ↓reduceIte, Bool.false_eq_true]; ring
  have h2 : ∏ j ∈ Finset.univ.erase i, (∑ b : Bool, f j b) = 1 := by
    refine Finset.prod_eq_one fun j hj => ?_
    simp only [Fintype.sum_bool, f, Finset.ne_of_mem_erase hj, ↓reduceIte]
    linarith [hθ1 j]
  rw [h1, h2, mul_one]

theorem kLetterMultiplier_sum {k : ℕ} (hk : 1 ≤ k) (lam0 lam1 : ℝ) :
    (∑ x : BoolVec k, kLetterMultiplier k lam0 lam1 x) = (k : ℝ) * (lam0 + lam1) := by
  have h := kLetterMultiplier_prodAtom (k := k) lam0 lam1 (fun (_ : Fin k) (_ : Bool) => (1 / 2 : ℝ))
    (fun _ => by norm_num)
  have hprod : ∀ x : BoolVec k, prodAtom (fun _ _ => (1 / 2 : ℝ)) x = ((2 : ℝ) ^ k)⁻¹ := by
    intro x; unfold prodAtom; simp [Finset.prod_const, inv_pow]
  simp_rw [hprod, ← Finset.sum_mul] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have hpow : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
    ring
  have h2ne : (2 : ℝ) ^ (k - 1) ≠ 0 := by positivity
  have h2kne : (2 : ℝ) ^ k ≠ 0 := by positivity
  have hmul := congrArg (· * (2 : ℝ) ^ k) h
  rw [mul_assoc (∑ i, kLetterMultiplier k lam0 lam1 i), inv_mul_cancel₀ h2kne, mul_one] at hmul
  rw [← hmul, hpow]
  field_simp [h2ne]

/-- **Theorem 1(c), `δ`-margin global lower bound over `M_k`:**
If `ℓ_k(θ) ≥ ∑_{x^k} λ_{x^k} θ_{x^k} - δ` for all `θ ∈ Δ_{2^k - 1}` and `ℓ_k` is integrable
against `ν ∈ M_k`, then `(1 / k) ∫ ℓ_k dν ≥ λ₀ + λ₁ - (2^k / k) δ`. -/
theorem kLetter_kkt_delta_lower_bound {k : ℕ} (hk : 1 ≤ k) (lam0 lam1 δ : ℝ)
    (ell_k : (BoolVec k → ℝ) → ℝ) (ν : BlackwellMeasure k)
    (hint : Integrable ell_k ν.measure)
    (hdom : ∀ θ ∈ simplexSet k,
      (∑ x : BoolVec k, kLetterMultiplier k lam0 lam1 x * θ x) - δ ≤ ell_k θ) :
    lam0 + lam1 - ((2 : ℝ) ^ k / (k : ℝ)) * δ ≤ ((k : ℝ)⁻¹) * ∫ θ, ell_k θ ∂ν.measure := by
  have hθ_int : ∀ x : BoolVec k, Integrable (fun θ : BoolVec k → ℝ => θ x) ν.measure := by
    intro x
    refine Integrable.of_bound (continuous_apply x).aestronglyMeasurable 1 ?_
    filter_upwards [ν.ae_mem_simplex] with θ hθ
    rw [Real.norm_eq_abs, abs_of_nonneg (hθ.1 x)]
    exact (Finset.single_le_sum (fun y _ => hθ.1 y) (Finset.mem_univ x)).trans_eq hθ.2
  have hlin_int : Integrable (fun θ : BoolVec k → ℝ =>
      (∑ x : BoolVec k, kLetterMultiplier k lam0 lam1 x * θ x) - δ) ν.measure :=
    (integrable_finset_sum' _ fun x _ => (hθ_int x).const_mul _).sub (integrable_const δ)
  have hmono : ∫ θ, ((∑ x : BoolVec k, kLetterMultiplier k lam0 lam1 x * θ x) - δ) ∂ν.measure ≤
      ∫ θ, ell_k θ ∂ν.measure := by
    refine integral_mono_ae hlin_int hint ?_
    filter_upwards [ν.ae_mem_simplex] with θ hθ
    exact hdom θ hθ
  rw [integral_sub (integrable_finset_sum' _ fun x _ => (hθ_int x).const_mul _) (integrable_const δ),
      integral_finset_sum' _ fun x _ => (hθ_int x).const_mul _] at hmono
  have hconst : ∫ _θ, δ ∂ν.measure = δ * (2 : ℝ) ^ k := by
    have : ∫ _θ, δ ∂ν.measure = δ * ∫ _θ, (1 : ℝ) ∂ν.measure := by
      rw [← integral_const_mul]; simp
    rw [this, ν.integral_one]
  simp_rw [integral_const_mul, ν.marginal_one, mul_one] at hmono
  rw [kLetterMultiplier_sum hk lam0 lam1, hconst] at hmono
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hdiv := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hkpos.le)
  have hlhs : (k : ℝ)⁻¹ * ((k : ℝ) * (lam0 + lam1) - δ * (2 : ℝ) ^ k) =
      lam0 + lam1 - ((2 : ℝ) ^ k / (k : ℝ)) * δ := by
    field_simp [hkpos.ne']
  linarith

/-! ### Part (a) Forward Radon–Nikodym Representation for Arbitrary Measurable Channels -/

/-- Reference uniform mixture measure `M = 2^{-k} ∑_x P_x` of a measurable channel `P : BoolVec k → Measure J`. -/
noncomputable def measurableChannelRef {k : ℕ} {J : Type*} [MeasurableSpace J]
    (P : BoolVec k → Measure J) : Measure J :=
  ((2 : ℝ≥0∞) ^ k)⁻¹ • ∑ x : BoolVec k, P x

/-- Input-weighted output mixture measure `P_p = ∑_x p_x P_x`. -/
noncomputable def measurableChannelOut {k : ℕ} {J : Type*} [MeasurableSpace J]
    (P : BoolVec k → Measure J) (p : ProbDist (BoolVec k)) : Measure J :=
  ∑ x : BoolVec k, ENNReal.ofReal (p.pmf x) • P x

/-- Radon–Nikodym likelihood-ratio vector `Θ(j)(x) = 2^{-k} (dP_x / dM)(j)`. -/
noncomputable def measurableChannelTheta {k : ℕ} {J : Type*} [MeasurableSpace J]
    (P : BoolVec k → Measure J) (j : J) (x : BoolVec k) : ℝ :=
  ((2 : ℝ) ^ k)⁻¹ * ((P x).rnDeriv (measurableChannelRef P) j).toReal

/-- KL divergence `D_KL(μ ‖ ν) = ∫ (dμ/dν) log₂(dμ/dν) dν` in bits for general measures. -/
noncomputable def measureKLBits {J : Type*} [MeasurableSpace J] (μ ν : Measure J) : ℝ :=
  ∫ j, (let r := (μ.rnDeriv ν j).toReal; if r ≤ 0 then 0 else r * log2 r) ∂ν

/-- Mutual information `I_P(p) = ∑_x p_x D_KL(P_x ‖ P_p)` of an arbitrary measurable channel
`P : BoolVec k → Measure J`. -/
noncomputable def measurableChannelMI {k : ℕ} {J : Type*} [MeasurableSpace J]
    (P : BoolVec k → Measure J) (p : ProbDist (BoolVec k)) : ℝ :=
  ∑ x : BoolVec k, p.pmf x * measureKLBits (P x) (measurableChannelOut P p)

lemma isProbabilityMeasure_measurableChannelRef {k : ℕ} {J : Type*} [MeasurableSpace J]
    (P : BoolVec k → Measure J) (hP : ∀ x, IsProbabilityMeasure (P x)) :
    IsProbabilityMeasure (measurableChannelRef P) := by
  constructor
  unfold measurableChannelRef
  rw [Measure.smul_apply, smul_eq_mul, finset_sum_measure_apply']
  have h1 : (∑ x : BoolVec k, P x Set.univ) = (2 : ℝ≥0∞) ^ k := by
    simp_rw [(hP _).measure_univ]
    simp [Finset.sum_const, Fintype.card_pi, Fintype.card_bool]
  rw [h1]
  exact ENNReal.inv_mul_cancel (by positivity) (ENNReal.pow_ne_top (by simp))

lemma measurableChannel_ac_ref {k : ℕ} {J : Type*} [MeasurableSpace J]
    (P : BoolVec k → Measure J) (x : BoolVec k) :
    P x ≪ measurableChannelRef P := by
  refine Measure.AbsolutelyContinuous.mk fun s _ hs => ?_
  unfold measurableChannelRef at hs
  rw [Measure.smul_apply, smul_eq_mul, finset_sum_measure_apply'] at hs
  have hinv : ((2 : ℝ≥0∞) ^ k)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top (by simp : (2 : ℝ≥0∞) ≠ ∞))
  have hsum0 : (∑ y : BoolVec k, P y s) = 0 := (mul_eq_zero.mp hs).resolve_left hinv
  exact le_antisymm (hsum0 ▸ Finset.single_le_sum (f := fun y => P y s) (fun y _ => zero_le) (Finset.mem_univ x)) zero_le

lemma measurableChannelOut_ac_ref {k : ℕ} {J : Type*} [MeasurableSpace J]
    (P : BoolVec k → Measure J) (p : ProbDist (BoolVec k)) :
    measurableChannelOut P p ≪ measurableChannelRef P := by
  refine Measure.AbsolutelyContinuous.mk fun s _ h0 => ?_
  unfold measurableChannelOut
  rw [finset_sum_measure_apply']
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [Measure.smul_apply, smul_eq_mul, measurableChannel_ac_ref P x h0, mul_zero]

lemma measurableChannel_ac_out {k : ℕ} {J : Type*} [MeasurableSpace J]
    (P : BoolVec k → Measure J) (p : ProbDist (BoolVec k)) {x : BoolVec k}
    (hpx : 0 < p.pmf x) :
    P x ≪ measurableChannelOut P p := by
  refine Measure.AbsolutelyContinuous.mk fun s _ hs => ?_
  unfold measurableChannelOut at hs
  rw [finset_sum_measure_apply'] at hs
  have hle : ENNReal.ofReal (p.pmf x) * P x s ≤ ∑ y : BoolVec k, (ENNReal.ofReal (p.pmf y) • P y) s := by
    have := Finset.single_le_sum (f := fun y => (ENNReal.ofReal (p.pmf y) • P y) s)
      (fun y _ => zero_le) (Finset.mem_univ x)
    simpa [Measure.smul_apply, smul_eq_mul] using this
  have hmul0 : ENNReal.ofReal (p.pmf x) * P x s = 0 := le_antisymm (hs ▸ hle) zero_le
  exact (mul_eq_zero.mp hmul0).resolve_left (ENNReal.ofReal_pos.mpr hpx).ne'

lemma rnDeriv_finset_sum {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (ν : Measure α) [SigmaFinite ν]
    (hμ : ∀ i ∈ s, IsFiniteMeasure (μ i)) :
    (∑ i ∈ s, μ i).rnDeriv ν =ᵐ[ν] fun a => ∑ i ∈ s, (μ i).rnDeriv ν a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Measure.rnDeriv_zero ν
  | insert b s hb ih =>
    haveI : IsFiniteMeasure (μ b) := hμ b (Finset.mem_insert_self b s)
    haveI : IsFiniteMeasure (∑ i ∈ s, μ i) :=
      isFiniteMeasure_finset_sum' s μ (fun i hi => hμ i (Finset.mem_insert_of_mem hi))
    rw [Finset.sum_insert hb]
    filter_upwards [Measure.rnDeriv_add (μ b) (∑ i ∈ s, μ i) ν,
      ih (fun i hi => hμ i (Finset.mem_insert_of_mem hi))] with a ha1 ha2
    simp only [Pi.add_apply] at ha1
    rw [ha1, ha2, Finset.sum_insert hb]

lemma measurableChannelTheta_ae_mem_simplex {k : ℕ} {J : Type*} [MeasurableSpace J]
    (P : BoolVec k → Measure J) (hP : ∀ x, IsProbabilityMeasure (P x)) :
    ∀ᵐ j ∂(measurableChannelRef P), measurableChannelTheta P j ∈ simplexSet k := by
  haveI : IsProbabilityMeasure (measurableChannelRef P) :=
    isProbabilityMeasure_measurableChannelRef P hP
  have hsum_rn := rnDeriv_finset_sum (Finset.univ : Finset (BoolVec k)) P (measurableChannelRef P)
    (fun x _ => by haveI := hP x; infer_instance)
  have hsum_eq : (∑ x : BoolVec k, P x) = ((2 : ℝ≥0∞) ^ k) • measurableChannelRef P := by
    unfold measurableChannelRef
    rw [smul_smul, ENNReal.mul_inv_cancel (by positivity) (ENNReal.pow_ne_top (by simp : (2 : ℝ≥0∞) ≠ ∞)), one_smul]
  have hsmul_rn : (((2 : ℝ≥0∞) ^ k) • measurableChannelRef P).rnDeriv (measurableChannelRef P) =ᵐ[measurableChannelRef P]
      fun _ => (2 : ℝ≥0∞) ^ k := by
    filter_upwards [Measure.rnDeriv_smul_left_of_ne_top (measurableChannelRef P) (measurableChannelRef P)
        (ENNReal.pow_ne_top (by simp : (2 : ℝ≥0∞) ≠ ∞)),
      Measure.rnDeriv_self (measurableChannelRef P)] with j h1 h2
    simp only [Pi.smul_apply, smul_eq_mul] at h1
    rw [h1, h2, mul_one]
  have hlt : ∀ x : BoolVec k, ∀ᵐ j ∂(measurableChannelRef P),
      (P x).rnDeriv (measurableChannelRef P) j ≠ ∞ := fun x => by
    filter_upwards [Measure.rnDeriv_lt_top (P x) (measurableChannelRef P)] with j hj
    exact hj.ne
  have hlt_all : ∀ᵐ j ∂(measurableChannelRef P), ∀ x : BoolVec k,
      (P x).rnDeriv (measurableChannelRef P) j ≠ ∞ := ae_all_iff.mpr hlt
  filter_upwards [hsum_rn, hsmul_rn, hlt_all] with j hj1 hj2 hj3
  refine ⟨fun x => mul_nonneg (by positivity) ENNReal.toReal_nonneg, ?_⟩
  unfold measurableChannelTheta
  rw [← Finset.mul_sum, ← ENNReal.toReal_sum (fun x _ => hj3 x)]
  rw [← hj1, hsum_eq, hj2]
  have h2k : ((2 : ℝ≥0∞) ^ k).toReal = (2 : ℝ) ^ k := by simp
  rw [h2k]
  exact inv_mul_cancel₀ (by positivity)

/-- **Theorem 1(a), forward Radon–Nikodym representation:**
Every measurable channel `P : BoolVec k → Measure J` (with `P x` a probability measure on any
measurable space `(J, mJ)`) induces a `BlackwellMeasure k` via `ν_P = 2^k · Θ_# M`. -/
noncomputable def measurableChannelToBlackwell {k : ℕ} {J : Type*} [MeasurableSpace J]
    (P : BoolVec k → Measure J) (hP : ∀ x, IsProbabilityMeasure (P x)) :
    BlackwellMeasure k where
  measure := ((2 : ℝ≥0∞) ^ k) • Measure.map (measurableChannelTheta P) (measurableChannelRef P)
  isFinite := by
    haveI : IsProbabilityMeasure (measurableChannelRef P) :=
      isProbabilityMeasure_measurableChannelRef P hP
    haveI : IsFiniteMeasure (Measure.map (measurableChannelTheta P) (measurableChannelRef P)) :=
      Measure.isFiniteMeasure_map (measurableChannelRef P) (measurableChannelTheta P)
    exact isFiniteMeasure_smul' (ENNReal.pow_ne_top (by simp : (2 : ℝ≥0∞) ≠ ∞))
  supported := by
    haveI : IsProbabilityMeasure (measurableChannelRef P) :=
      isProbabilityMeasure_measurableChannelRef P hP
    have hmeas : Measurable (measurableChannelTheta P) :=
      Measurable.of_eval fun x =>
        measurable_const.mul ((Measure.measurable_rnDeriv (P x) (measurableChannelRef P)).ennreal_toReal)
    rw [Measure.smul_apply, smul_eq_mul,
      Measure.map_apply hmeas (measurableSet_simplexSet k).compl]
    have h0 : measurableChannelRef P (measurableChannelTheta P ⁻¹' (simplexSet k)ᶜ) = 0 :=
      ae_iff.mp (measurableChannelTheta_ae_mem_simplex P hP)
    rw [h0, mul_zero]
  marginal_one := fun x => by
    haveI : IsProbabilityMeasure (measurableChannelRef P) :=
      isProbabilityMeasure_measurableChannelRef P hP
    have hmeas : Measurable (measurableChannelTheta P) :=
      Measurable.of_eval fun y =>
        measurable_const.mul ((Measure.measurable_rnDeriv (P y) (measurableChannelRef P)).ennreal_toReal)
    rw [integral_smul_measure,
      integral_map hmeas.aemeasurable (continuous_apply x).aestronglyMeasurable]
    have h2k : ((2 : ℝ≥0∞) ^ k).toReal = (2 : ℝ) ^ k := by simp
    rw [h2k, smul_eq_mul, ← integral_const_mul]
    have heq : (fun j => (2 : ℝ) ^ k * measurableChannelTheta P j x) =
        fun j => ((P x).rnDeriv (measurableChannelRef P) j).toReal := by
      funext j; unfold measurableChannelTheta
      rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    rw [heq, Measure.integral_toReal_rnDeriv (measurableChannel_ac_ref P x),
      Measure.real, (hP x).measure_univ, ENNReal.toReal_one]

/-- **Theorem 1(a), exact mutual-information match for arbitrary measurable channels:**
`measurableChannelMI P p = blackwellMI (measurableChannelToBlackwell P hP) p` for all `p`. -/
theorem measurableChannelMI_eq_blackwellMI {k : ℕ} {J : Type*} [MeasurableSpace J]
    (P : BoolVec k → Measure J) (hP : ∀ x, IsProbabilityMeasure (P x))
    (p : ProbDist (BoolVec k)) :
    measurableChannelMI P p = blackwellMI (measurableChannelToBlackwell P hP) p := by
  haveI : IsProbabilityMeasure (measurableChannelRef P) :=
    isProbabilityMeasure_measurableChannelRef P hP
  have hmeas_Θ : Measurable (measurableChannelTheta P) :=
    Measurable.of_eval fun x =>
      measurable_const.mul ((Measure.measurable_rnDeriv (P x) (measurableChannelRef P)).ennreal_toReal)
  have hmeas_phi : Measurable (fun θ : BoolVec k → ℝ => phi_k k θ p) := by
    unfold phi_k log2
    dsimp only
    refine Finset.measurable_sum _ fun x _ => measurable_const.mul ?_
    have hq : Measurable (fun θ : BoolVec k → ℝ => ∑ x', p.pmf x' * θ x') :=
      Finset.measurable_sum _ fun x' _ => measurable_const.mul (measurable_pi_apply x')
    have hset : MeasurableSet { θ : BoolVec k → ℝ | θ x ≤ (0 : ℝ) ∨ ∑ x', p.pmf x' * θ x' ≤ (0 : ℝ) } :=
      (measurableSet_Iic.preimage (measurable_pi_apply x)).union (measurableSet_Iic.preimage hq)
    exact Measurable.ite hset measurable_const
      ((measurable_pi_apply x).mul ((Real.measurable_log.comp ((measurable_pi_apply x).div hq)).div_const (Real.log 2)))
  -- Compute RHS = 2^k * ∫ j, phi_k k (Θ j) p ∂M
  have hrhs : blackwellMI (measurableChannelToBlackwell P hP) p =
      (2 : ℝ) ^ k * ∫ j, phi_k k (measurableChannelTheta P j) p ∂(measurableChannelRef P) := by
    unfold blackwellMI measurableChannelToBlackwell
    dsimp only
    rw [integral_smul_measure, integral_map hmeas_Θ.aemeasurable hmeas_phi.aestronglyMeasurable]
    have h2k : ((2 : ℝ≥0∞) ^ k).toReal = (2 : ℝ) ^ k := by simp
    rw [h2k, smul_eq_mul]
  -- Compute d(P_p)/dM = 2^k * ∑_x p_x Θ_x  M-a.e.
  haveI : IsFiniteMeasure (measurableChannelOut P p) := by
    unfold measurableChannelOut
    refine isFiniteMeasure_finset_sum' Finset.univ _ fun x _ =>
      isFiniteMeasure_smul' ENNReal.ofReal_ne_top
  have hPp_rn : (measurableChannelOut P p).rnDeriv (measurableChannelRef P) =ᵐ[measurableChannelRef P]
      fun j => ENNReal.ofReal ((2 : ℝ) ^ k * ∑ x : BoolVec k, p.pmf x * measurableChannelTheta P j x) := by
    have hsum := rnDeriv_finset_sum Finset.univ (fun x => ENNReal.ofReal (p.pmf x) • P x)
      (measurableChannelRef P) (fun x _ => by
        haveI := hP x
        haveI := isFiniteMeasure_smul' (μ := P x) (c := ENNReal.ofReal (p.pmf x)) ENNReal.ofReal_ne_top
        infer_instance)
    have hsmul : ∀ x : BoolVec k,
        (ENNReal.ofReal (p.pmf x) • P x).rnDeriv (measurableChannelRef P) =ᵐ[measurableChannelRef P]
        fun j => ENNReal.ofReal (p.pmf x) * (P x).rnDeriv (measurableChannelRef P) j := fun x => by
      haveI := hP x
      filter_upwards [Measure.rnDeriv_smul_left_of_ne_top (P x) (measurableChannelRef P)
        ENNReal.ofReal_ne_top] with j hj
      simpa [Pi.smul_apply, smul_eq_mul] using hj
    have hlt : ∀ᵐ j ∂(measurableChannelRef P), ∀ x : BoolVec k,
        (P x).rnDeriv (measurableChannelRef P) j ≠ ∞ := ae_all_iff.mpr fun x => by
      haveI := hP x
      filter_upwards [Measure.rnDeriv_lt_top (P x) (measurableChannelRef P)] with j hj; exact hj.ne
    filter_upwards [hsum, ae_all_iff.mpr hsmul, hlt] with j hj1 hj2 hj3
    unfold measurableChannelOut measurableChannelTheta
    rw [hj1]
    simp_rw [hj2]
    have h2k_nn : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
    have hinv_nn : (0 : ℝ) ≤ ((2 : ℝ) ^ k)⁻¹ := by positivity
    conv_rhs =>
      rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun x _ =>
        mul_nonneg h2k_nn (mul_nonneg (p.nonneg x) (mul_nonneg hinv_nn ENNReal.toReal_nonneg)))]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hrew : (2 : ℝ) ^ k * (p.pmf x * (((2 : ℝ) ^ k)⁻¹ * ((P x).rnDeriv (measurableChannelRef P) j).toReal)) =
        p.pmf x * ((P x).rnDeriv (measurableChannelRef P) j).toReal := by
      field_simp [show (2 : ℝ) ^ k ≠ 0 by positivity]
    rw [hrew, ENNReal.ofReal_mul (p.nonneg x), ENNReal.ofReal_toReal (hj3 x)]
  -- For each x with p_x > 0, express p_x * measureKLBits (P x) P_p as an integral over M
  have hterm : ∀ x : BoolVec k,
      p.pmf x * measureKLBits (P x) (measurableChannelOut P p) =
      (2 : ℝ) ^ k * ∫ j, p.pmf x *
        (let q := ∑ x' : BoolVec k, p.pmf x' * measurableChannelTheta P j x'
         if measurableChannelTheta P j x ≤ 0 ∨ q ≤ 0 then 0
         else measurableChannelTheta P j x * log2 (measurableChannelTheta P j x / q))
        ∂(measurableChannelRef P) := by
    intro x
    rcases eq_or_lt_of_le (p.nonneg x) with hpx0 | hpx_pos
    · rw [← hpx0]; simp
    · have hkl : measureKLBits (P x) (measurableChannelOut P p) =
          ∫ j, ((measurableChannelOut P p).rnDeriv (measurableChannelRef P) j).toReal •
            (let r := ((P x).rnDeriv (measurableChannelOut P p) j).toReal
             if r ≤ 0 then 0 else r * log2 r) ∂(measurableChannelRef P) := by
        have hwd : measurableChannelOut P p =
            (measurableChannelRef P).withDensity ((measurableChannelOut P p).rnDeriv (measurableChannelRef P)) :=
          (Measure.withDensity_rnDeriv_eq _ _ (measurableChannelOut_ac_ref P p)).symm
        calc measureKLBits (P x) (measurableChannelOut P p)
            = ∫ j, (let r := ((P x).rnDeriv (measurableChannelOut P p) j).toReal
                    if r ≤ 0 then 0 else r * log2 r)
                ∂((measurableChannelRef P).withDensity ((measurableChannelOut P p).rnDeriv (measurableChannelRef P))) := by
              unfold measureKLBits; congr 1
          _ = _ := integral_withDensity_eq_integral_toReal_smul
              (Measure.measurable_rnDeriv _ _) (Measure.rnDeriv_lt_top _ _) _
      rw [hkl, ← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae ?_
      haveI := hP x
      have hmul : (P x).rnDeriv (measurableChannelOut P p) *
          (measurableChannelOut P p).rnDeriv (measurableChannelRef P) =ᵐ[measurableChannelRef P]
          (P x).rnDeriv (measurableChannelRef P) :=
        Measure.rnDeriv_mul_rnDeriv (measurableChannel_ac_out P p hpx_pos)
      have hlt_x := Measure.rnDeriv_lt_top (P x) (measurableChannelRef P)
      have hlt_p := Measure.rnDeriv_lt_top (measurableChannelOut P p) (measurableChannelRef P)
      have hlt_xp : ∀ᵐ j ∂(measurableChannelRef P),
          (measurableChannelOut P p).rnDeriv (measurableChannelRef P) j ≠ 0 →
          (P x).rnDeriv (measurableChannelOut P p) j ≠ ∞ := by
        filter_upwards [hmul, hlt_x] with j hmj hltx hne0
        intro htop
        have : ((P x).rnDeriv (measurableChannelOut P p) * (measurableChannelOut P p).rnDeriv (measurableChannelRef P)) j = ∞ := by
          simp [Pi.mul_apply, htop, hne0]
        rw [hmj] at this
        exact hltx.ne this
      filter_upwards [hPp_rn, hmul, hlt_x, hlt_p, hlt_xp,
        measurableChannelTheta_ae_mem_simplex P hP] with j hPpj hmj hltx hltp hltxp hΘj
      simp only [smul_eq_mul]
      set q := ∑ x' : BoolVec k, p.pmf x' * measurableChannelTheta P j x' with hqdef
      have hq_nn : 0 ≤ q := Finset.sum_nonneg fun y _ => mul_nonneg (p.nonneg y) (hΘj.1 y)
      have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hdPp : ((measurableChannelOut P p).rnDeriv (measurableChannelRef P) j).toReal =
          (2 : ℝ) ^ k * q := by
        rw [hPpj, ENNReal.toReal_ofReal (mul_nonneg h2k_pos.le hq_nn)]
      rw [hdPp]
      rcases eq_or_lt_of_le hq_nn with hq0 | hq_pos
      · rw [← hq0]; simp
      · have hdPp_ne0 : (measurableChannelOut P p).rnDeriv (measurableChannelRef P) j ≠ 0 := by
          rw [hPpj]; exact (ENNReal.ofReal_pos.mpr (mul_pos h2k_pos hq_pos)).ne'
        have hr_eq : ((P x).rnDeriv (measurableChannelOut P p) j).toReal =
            measurableChannelTheta P j x / q := by
          have h1 := congrArg ENNReal.toReal hmj
          simp only [Pi.mul_apply, ENNReal.toReal_mul] at h1
          rw [hdPp] at h1
          have h2 : ((P x).rnDeriv (measurableChannelRef P) j).toReal =
              (2 : ℝ) ^ k * measurableChannelTheta P j x := by
            unfold measurableChannelTheta; field_simp [h2k_pos.ne']
          rw [h2] at h1
          field_simp [h2k_pos.ne', hq_pos.ne'] at h1 ⊢
          linarith
        rw [hr_eq]
        have hΘx_nn : 0 ≤ measurableChannelTheta P j x := hΘj.1 x
        rcases eq_or_lt_of_le hΘx_nn with hΘx0 | hΘx_pos
        · rw [← hΘx0]; simp
        · have hdiv_pos : 0 < measurableChannelTheta P j x / q := div_pos hΘx_pos hq_pos
          rw [if_neg (not_le.mpr hdiv_pos),
              if_neg (not_or.mpr ⟨not_le.mpr hΘx_pos, not_le.mpr hq_pos⟩)]
          field_simp [hq_pos.ne']
  -- Sum over x : BoolVec k
  unfold measurableChannelMI
  simp_rw [hterm]
  rw [← Finset.mul_sum, hrhs]
  congr 1
  -- Interchange finite sum and Bochner integral
  have hint_x : ∀ x : BoolVec k, Integrable (fun j => p.pmf x *
      (let q := ∑ x' : BoolVec k, p.pmf x' * measurableChannelTheta P j x'
       if measurableChannelTheta P j x ≤ 0 ∨ q ≤ 0 then 0
       else measurableChannelTheta P j x * log2 (measurableChannelTheta P j x / q)))
      (measurableChannelRef P) := by
    intro x
    have hmeas_x : Measurable (fun j => p.pmf x *
        (let q := ∑ x' : BoolVec k, p.pmf x' * measurableChannelTheta P j x'
         if measurableChannelTheta P j x ≤ 0 ∨ q ≤ 0 then 0
         else measurableChannelTheta P j x * log2 (measurableChannelTheta P j x / q))) := by
      refine measurable_const.mul ?_
      have htx : Measurable (fun j => measurableChannelTheta P j x) :=
        (measurable_pi_apply x).comp hmeas_Θ
      have hq : Measurable (fun j => ∑ x', p.pmf x' * measurableChannelTheta P j x') :=
        Finset.measurable_sum _ fun x' _ => measurable_const.mul ((measurable_pi_apply x').comp hmeas_Θ)
      have hset : MeasurableSet { j | measurableChannelTheta P j x ≤ (0 : ℝ) ∨
          ∑ x', p.pmf x' * measurableChannelTheta P j x' ≤ (0 : ℝ) } :=
        (measurableSet_Iic.preimage htx).union (measurableSet_Iic.preimage hq)
      exact Measurable.ite hset measurable_const
        (htx.mul ((Real.measurable_log.comp (htx.div hq)).div_const (Real.log 2)))
    -- Bound |p_x * θ_x * log2(θ_x / q)| ≤ 1 + |log2(p_x)| (since p_x θ_x ≤ q ≤ 1)
    let C : ℝ := 1 + |log2 (p.pmf x)| + 1
    refine Integrable.of_bound hmeas_x.aestronglyMeasurable C ?_
    filter_upwards [measurableChannelTheta_ae_mem_simplex P hP] with j hΘj
    set θx := measurableChannelTheta P j x
    set q := ∑ x' : BoolVec k, p.pmf x' * measurableChannelTheta P j x'
    dsimp only
    rw [Real.norm_eq_abs]
    split_ifs with h
    · rw [mul_zero, abs_zero]; positivity
    · push Not at h
      rcases eq_or_lt_of_le (p.nonneg x) with hpx0 | hpx_pos
      · rw [← hpx0, zero_mul, abs_zero]; positivity
      have hθx_le1 : θx ≤ 1 := (Finset.single_le_sum (fun y _ => hΘj.1 y) (Finset.mem_univ x)).trans_eq hΘj.2
      have hq_le1 : q ≤ 1 := by
        calc q ≤ ∑ y : BoolVec k, p.pmf y * 1 :=
              Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
                ((Finset.single_le_sum (fun z _ => hΘj.1 z) (Finset.mem_univ y)).trans_eq hΘj.2) (p.nonneg y)
          _ = 1 := by simp [p.sum_one]
      have hpxθ_le_q : p.pmf x * θx ≤ q :=
        Finset.single_le_sum (fun y _ => mul_nonneg (p.nonneg y) (hΘj.1 y)) (Finset.mem_univ x)
      -- θx / q ∈ [θx, 1 / p_x]
      have hlog_ub : log2 (θx / q) ≤ -log2 (p.pmf x) := by
        have hdiv_le : θx / q ≤ (p.pmf x)⁻¹ := by
          rw [div_le_iff₀ h.2, inv_mul_eq_div, le_div_iff₀ hpx_pos]; linarith
        have h1 : log2 (θx / q) ≤ log2 (p.pmf x)⁻¹ := by
          unfold log2
          exact div_le_div_of_nonneg_right
            (Real.log_le_log (div_pos h.1 h.2) hdiv_le) (Real.log_pos one_lt_two).le
        have h2 : log2 (p.pmf x)⁻¹ = -log2 (p.pmf x) := by
          unfold log2; rw [Real.log_inv]; ring
        linarith
      have hlog_lb : log2 θx ≤ log2 (θx / q) := by
        unfold log2
        refine div_le_div_of_nonneg_right (Real.log_le_log h.1 ?_) (Real.log_pos one_lt_two).le
        exact le_div_iff₀ h.2 |>.mpr (mul_le_of_le_one_right h.1.le hq_le1)
      have hneg_le1 : - (θx * log2 θx) ≤ 1 := by
        have h1 : -(θx * log2 θx) = negPLogP θx := by unfold negPLogP; rw [if_neg (not_le.mpr h.1)]; ring
        rw [h1]
        have h2 : negPLogP θx ≤ binaryEntropy θx := by
          unfold binaryEntropy; linarith [Bridge.negPLogP_nonneg (show 1 - θx ≤ 1 by linarith [h.1])]
        exact h2.trans (Known.binaryEntropy_le_one h.1.le hθx_le1)
      have hpx_le1 : p.pmf x ≤ 1 :=
        (Finset.single_le_sum (fun y _ => p.nonneg y) (Finset.mem_univ x)).trans_eq p.sum_one
      rw [abs_le]
      constructor
      · have h1 : θx * log2 θx ≤ θx * log2 (θx / q) := mul_le_mul_of_nonneg_left hlog_lb h.1.le
        have h2 : -1 ≤ θx * log2 (θx / q) := by linarith
        have h3 : p.pmf x * (-1) ≤ p.pmf x * (θx * log2 (θx / q)) :=
          mul_le_mul_of_nonneg_left h2 hpx_pos.le
        have h4 : -C ≤ p.pmf x * (-1) := by dsimp only [C]; linarith [abs_nonneg (log2 (p.pmf x))]
        linarith
      · have h1 : θx * log2 (θx / q) ≤ θx * (-log2 (p.pmf x)) := mul_le_mul_of_nonneg_left hlog_ub h.1.le
        have h2 : -log2 (p.pmf x) ≤ |log2 (p.pmf x)| := neg_le_abs _
        have h3 : θx * (-log2 (p.pmf x)) ≤ 1 * |log2 (p.pmf x)| :=
          mul_le_mul hθx_le1 h2 (by
            have : log2 (p.pmf x) ≤ 0 := div_nonpos_of_nonpos_of_nonneg
              (Real.log_nonpos hpx_pos.le hpx_le1) (Real.log_pos one_lt_two).le
            linarith) zero_le_one
        have h4 : p.pmf x * (θx * log2 (θx / q)) ≤ 1 * |log2 (p.pmf x)| := by
          calc p.pmf x * (θx * log2 (θx / q)) ≤ p.pmf x * |log2 (p.pmf x)| :=
                mul_le_mul_of_nonneg_left (le_trans h1 (by linarith)) hpx_pos.le
            _ ≤ 1 * |log2 (p.pmf x)| := mul_le_mul_of_nonneg_right hpx_le1 (abs_nonneg _)
        dsimp only [C]; linarith
  rw [← integral_finset_sum' Finset.univ (fun x _ => hint_x x)]
  rfl

private theorem blackwell_realization_via_coordinates {k : ℕ} {J : Type*} [MeasurableSpace J]
    (ν : BlackwellMeasure k) (μ : Measure J) [IsFiniteMeasure μ]
    (coords : J → BoolVec k → ℝ) (hcoords : Measurable coords)
    (hmap : μ.map coords = ν.measure) :
    let P : BoolVec k → Measure J :=
      fun x => μ.withDensity (fun j => ENNReal.ofReal (coords j x))
    (∀ x, IsProbabilityMeasure (P x)) ∧
      (∀ p, measurableChannelMI P p = blackwellMI ν p) := by
  let P : BoolVec k → Measure J := fun x => μ.withDensity (fun j => ENNReal.ofReal (coords j x))
  have hcoord_meas (x : BoolVec k) : Measurable (fun j => ENNReal.ofReal (coords j x)) :=
    ((measurable_pi_apply x).comp hcoords).ennreal_ofReal
  have hP (x : BoolVec k) : IsProbabilityMeasure (P x) := by
    constructor
    change μ.withDensity (fun j => ENNReal.ofReal (coords j x)) Set.univ = 1
    have h := (blackwell_converse_realization ν x).measure_univ
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h ⊢
    rw [← lintegral_map (measurable_pi_apply x).ennreal_ofReal hcoords, hmap]
    exact h
  refine ⟨hP, fun p => ?_⟩
  have hsimplex : ∀ᵐ j ∂μ, coords j ∈ simplexSet k := by
    apply (ae_map_iff (μ := μ) hcoords.aemeasurable (measurableSet_simplexSet k)).mp
    rw [hmap]
    exact ν.ae_mem_simplex
  have hs : ∑ x : BoolVec k, P x = μ := by
    ext s hs
    rw [finset_sum_measure_apply']
    simp_rw [P, withDensity_apply _ hs]
    rw [← lintegral_finsetSum Finset.univ (fun x _ => hcoord_meas x)]
    have hae : (fun j : J => ∑ x, ENNReal.ofReal (coords j x)) =ᵐ[μ] fun _ => 1 := by
      filter_upwards [hsimplex] with j hj
      rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => hj.1 x), hj.2, ENNReal.ofReal_one]
    rw [lintegral_congr_ae (ae_restrict_of_ae hae)]
    simp
  have href : measurableChannelRef P = ((2 : ℝ≥0∞) ^ k)⁻¹ • μ := by
    unfold measurableChannelRef
    rw [hs]
  have hnz : (2 : ℝ≥0∞) ^ k ≠ 0 := by positivity
  have htop : (2 : ℝ≥0∞) ^ k ≠ ∞ := ENNReal.pow_ne_top (by simp)
  have hθx (x : BoolVec k) : ∀ᵐ j ∂μ, measurableChannelTheta P j x = coords j x := by
    haveI : IsProbabilityMeasure (P x) := hP x
    haveI : (P x).HaveLebesgueDecomposition μ := Measure.haveLebesgueDecomposition_withDensity _ (hcoord_meas x)
    have hrn := Measure.rnDeriv_smul_right_of_ne_top (P x) μ
      (ENNReal.inv_ne_zero.mpr htop) (ENNReal.inv_ne_top.mpr hnz)
    have hden := Measure.rnDeriv_withDensity μ (hcoord_meas x)
    filter_upwards [hrn, hden, hsimplex] with j hj hdenj hs
    change (P x).rnDeriv μ j = ENNReal.ofReal (coords j x) at hdenj
    unfold measurableChannelTheta
    rw [href, hj, Pi.smul_apply, smul_eq_mul, hdenj, inv_inv, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (hs.1 x)]
    have h2k : ((2 : ℝ≥0∞) ^ k).toReal = (2 : ℝ) ^ k := by simp
    rw [h2k, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  have hθ : measurableChannelTheta P =ᵐ[μ] coords := by
    filter_upwards [ae_all_iff.mpr hθx] with j h
    exact funext h
  have hmeas : Measurable (measurableChannelTheta P) :=
    Measurable.of_eval fun x => measurable_const.mul
      ((Measure.measurable_rnDeriv (P x) (measurableChannelRef P)).ennreal_toReal)
  have hν : (measurableChannelToBlackwell P hP).measure = ν.measure := by
    change ((2 : ℝ≥0∞) ^ k) • Measure.map (measurableChannelTheta P) (measurableChannelRef P) = ν.measure
    rw [href, Measure.map_smul _ hmeas.aemeasurable, Measure.map_congr hθ, hmap,
      ← smul_assoc, smul_eq_mul, ENNReal.mul_inv_cancel hnz htop, one_smul]
  have h := measurableChannelMI_eq_blackwellMI P hP p
  unfold blackwellMI at h ⊢
  rwa [hν] at h

/-- Theorem 1(a), converse realization on the Borel simplex itself, with the printed densities. -/
theorem blackwell_converse_measurable_MI {k : ℕ} (ν : BlackwellMeasure k) :
    let coords : simplexSet k → BoolVec k → ℝ := Subtype.val
    let μ := ν.measure.comap coords
    let P : BoolVec k → Measure (simplexSet k) :=
      fun x => μ.withDensity (fun θ => ENNReal.ofReal (coords θ x))
    (∀ x, IsProbabilityMeasure (P x)) ∧
      (∀ p, measurableChannelMI P p = blackwellMI ν p) := by
  let coords : simplexSet k → BoolVec k → ℝ := Subtype.val
  let μ := ν.measure.comap coords
  have hcoords : Measurable coords := measurable_subtype_coe
  have hmap : μ.map coords = ν.measure := by
    change (ν.measure.comap (Subtype.val : simplexSet k → BoolVec k → ℝ)).map Subtype.val = _
    rw [map_comap_subtype_coe (measurableSet_simplexSet k),
      Measure.restrict_eq_self_of_ae_mem ν.ae_mem_simplex]
  exact blackwell_realization_via_coordinates ν μ coords hcoords hmap

/-! ### Part (b): `(S_k, τ)`-Symmetrization Invariance and Monotonicity -/

/-- Reindexing a `BlackwellMeasure k` along a bijection `e : BoolVec k ≃ BoolVec k`:
`ν' = (fun θ => θ ∘ e.symm)_# ν`. -/
noncomputable def BlackwellMeasure.reindex {k : ℕ} (e : BoolVec k ≃ BoolVec k)
    (ν : BlackwellMeasure k) : BlackwellMeasure k where
  measure := Measure.map (fun (θ : BoolVec k → ℝ) (x : BoolVec k) => θ (e.symm x)) ν.measure
  isFinite := by
    have hmeas : Measurable (fun (θ : BoolVec k → ℝ) (x : BoolVec k) => θ (e.symm x)) :=
      Measurable.of_eval fun x => measurable_pi_apply (e.symm x)
    exact Measure.isFiniteMeasure_map ν.measure _
  supported := by
    have hmeas : Measurable (fun (θ : BoolVec k → ℝ) (x : BoolVec k) => θ (e.symm x)) :=
      Measurable.of_eval fun x => measurable_pi_apply (e.symm x)
    rw [Measure.map_apply hmeas (measurableSet_simplexSet k).compl]
    refine measure_mono_null (fun θ hθ => ?_) ν.supported
    intro hmem
    apply hθ
    refine ⟨fun x => hmem.1 (e.symm x), ?_⟩
    rw [Fintype.sum_equiv e.symm (fun x => θ (e.symm x)) (fun y => θ y) (fun _ => rfl)]
    exact hmem.2
  marginal_one := fun x => by
    have hmeas : Measurable (fun (θ : BoolVec k → ℝ) (y : BoolVec k) => θ (e.symm y)) :=
      Measurable.of_eval fun y => measurable_pi_apply (e.symm y)
    rw [integral_map hmeas.aemeasurable (continuous_apply x).aestronglyMeasurable]
    exact ν.marginal_one (e.symm x)

private lemma phi_k_reindex {k : ℕ} (e : BoolVec k ≃ BoolVec k)
    (θ : BoolVec k → ℝ) (p : ProbDist (BoolVec k)) :
    phi_k k (θ ∘ e.symm) p = phi_k k θ (p.map e.symm) := by
  change phi_k k (fun x => θ (e.symm x)) p = _
  have hpmf : ∀ y : BoolVec k, (p.map e.symm).pmf y = p.pmf (e y) := fun y => by
    classical
    unfold ProbDist.map; dsimp only
    rw [Finset.sum_eq_single (e y)]
    · simp
    · intro x _ hx; rw [ite_eq_right]; intro heq; exact hx (e.symm.injective (by simpa using heq))
    · intro h'; exact absurd (Finset.mem_univ _) h'
  unfold phi_k
  dsimp only
  have hq : (∑ x' : BoolVec k, p.pmf x' * θ (e.symm x')) =
      ∑ y' : BoolVec k, (p.map e.symm).pmf y' * θ y' := by
    rw [Fintype.sum_equiv e.symm (fun x' => p.pmf x' * θ (e.symm x'))
      (fun y' => (p.map e.symm).pmf y' * θ y') (fun x' => by rw [hpmf, e.apply_symm_apply])]
  rw [hq]
  exact Fintype.sum_equiv e.symm
    (fun x => p.pmf x * (if θ (e.symm x) ≤ 0 ∨ ∑ y', (p.map e.symm).pmf y' * θ y' ≤ 0 then 0
      else θ (e.symm x) * log2 (θ (e.symm x) / ∑ y', (p.map e.symm).pmf y' * θ y')))
    (fun y => (p.map e.symm).pmf y * (if θ y ≤ 0 ∨ ∑ y', (p.map e.symm).pmf y' * θ y' ≤ 0 then 0
      else θ y * log2 (θ y / ∑ y', (p.map e.symm).pmf y' * θ y')))
    (fun x => by rw [hpmf, e.apply_symm_apply])

/-- `blackwellMI (ν.reindex e) p = blackwellMI ν (p.map e.symm)`. -/
theorem blackwellMI_reindex {k : ℕ} (e : BoolVec k ≃ BoolVec k)
    (ν : BlackwellMeasure k) (p : ProbDist (BoolVec k)) :
    blackwellMI (ν.reindex e) p = blackwellMI ν (p.map e.symm) := by
  have hmeas_re : Measurable (fun (θ : BoolVec k → ℝ) (y : BoolVec k) => θ (e.symm y)) :=
    Measurable.of_eval fun y => measurable_pi_apply (e.symm y)
  unfold blackwellMI BlackwellMeasure.reindex
  dsimp only
  rw [integral_map hmeas_re.aemeasurable (phi_k_measurable p).aestronglyMeasurable]
  exact integral_congr_ae (Filter.Eventually.of_forall fun θ => phi_k_reindex e θ p)

/-- Coordinate permutation bijection `σ : S_k` on `BoolVec k`. -/
def permBoolVecEquiv {k : ℕ} (σ : Equiv.Perm (Fin k)) : BoolVec k ≃ BoolVec k where
  toFun x i := x (σ.symm i)
  invFun x i := x (σ i)
  left_inv x := funext fun i => by simp
  right_inv x := funext fun i => by simp

/-- Bit-complementation bijection `τ` on `BoolVec k`. -/
def tauBoolVecEquiv (k : ℕ) : BoolVec k ≃ BoolVec k where
  toFun x i := !(x i)
  invFun x i := !(x i)
  left_inv x := funext fun i => Bool.not_not (x i)
  right_inv x := funext fun i => Bool.not_not (x i)

private lemma probDist_map_tau_twice {k : ℕ} (p : ProbDist (BoolVec k)) :
    (p.map (tauBoolVecEquiv k).symm).map (tauBoolVecEquiv k).symm = p := by
  rw [Bridge.map_comp_eq]
  have hcomp : ((tauBoolVecEquiv k).symm ∘ (tauBoolVecEquiv k).symm) = id :=
    funext fun x => funext fun i => Bool.not_not (x i)
  rw [hcomp]
  classical
  refine probDist_eq_of_pmf_eq fun x => ?_
  unfold ProbDist.map
  dsimp only
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    simp [hy]
  · intro hx
    exact absurd (Finset.mem_univ x) hx


/-- Uniform average of a nonempty finite family of `BlackwellMeasure k`. -/
noncomputable def BlackwellMeasure.avg {k : ℕ} {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (hs : s.Nonempty) (ν : ι → BlackwellMeasure k) : BlackwellMeasure k where
  measure := ENNReal.ofReal ((s.card : ℝ)⁻¹) • ∑ i ∈ s, (ν i).measure
  isFinite := by
    haveI := isFiniteMeasure_finset_sum' s (fun i => (ν i).measure) (fun i _ => (ν i).isFinite)
    exact isFiniteMeasure_smul' ENNReal.ofReal_ne_top
  supported := by
    rw [Measure.smul_apply, smul_eq_mul, finset_sum_measure_apply']
    have h0 : ∑ i ∈ s, (ν i).measure (simplexSet k)ᶜ = 0 :=
      Finset.sum_eq_zero fun i _ => (ν i).supported
    rw [h0, mul_zero]
  marginal_one := fun x => by
    have hint : ∀ i ∈ s, Integrable (fun θ : BoolVec k → ℝ => θ x) (ν i).measure := fun i _ => by
      refine Integrable.of_bound (continuous_apply x).aestronglyMeasurable 1 ?_
      filter_upwards [(ν i).ae_mem_simplex] with θ hθ
      rw [Real.norm_eq_abs, abs_of_nonneg (hθ.1 x)]
      exact (Finset.single_le_sum (fun y _ => hθ.1 y) (Finset.mem_univ x)).trans_eq hθ.2
    rw [integral_smul_measure, integral_finset_sum_measure' s _ hint]
    have hpos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
    rw [ENNReal.toReal_ofReal (inv_nonneg.mpr hpos.le), smul_eq_mul]
    simp_rw [(ν _).marginal_one x, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ hpos.ne'

lemma probDist_uniform_map_equiv {ι : Type*} [Fintype ι] [Nonempty ι] (e : ι ≃ ι) :
    (ProbDist.uniform : ProbDist ι).map e = ProbDist.uniform := by
  classical
  refine probDist_eq_of_pmf_eq fun y => ?_
  unfold ProbDist.map ProbDist.uniform; dsimp only
  rw [Finset.sum_eq_single (e.symm y)]
  · simp
  · intro x _ hx; rw [ite_eq_right]; intro heq; exact hx (e.injective (by simpa using heq))
  · intro h'; exact absurd (Finset.mem_univ _) h'

/-- **Theorem 1(b), invariance of `funcFGKlam` at `U_{2^k}` under `S_k` and mirror `τ`:** -/
theorem funcFGKlam_reindex_uniform {k : ℕ}
    (IY IZ : ProbDist (BoolVec k) → ℝ) (lam : ℝ)
    (νG νK : BlackwellMeasure k) :
    (∀ (e : BoolVec k ≃ BoolVec k),
      (∀ p, IY (p.map e.symm) = IY p) → (∀ p, IZ (p.map e.symm) = IZ p) →
      funcFGKlam IY IZ lam (νG.reindex e) (νK.reindex e) ProbDist.uniform =
        funcFGKlam IY IZ lam νG νK ProbDist.uniform) ∧
    (∀ (e : BoolVec k ≃ BoolVec k),
      (∀ p, IY (p.map e.symm) = IZ p) → (∀ p, IZ (p.map e.symm) = IY p) →
      funcFGKlam IY IZ lam (νK.reindex e) (νG.reindex e) ProbDist.uniform =
        funcFGKlam IY IZ lam νG νK ProbDist.uniform) := by
  constructor
  · intro e hIY hIZ
    unfold funcFGKlam
    dsimp only
    have h1 : ∀ f : ProbDist (BoolVec k) → ℝ,
        concaveEnv (fun q => f (q.map e.symm)) ProbDist.uniform = concaveEnv f ProbDist.uniform := by
      intro f; rw [concaveEnv_map_equiv e.symm, probDist_uniform_map_equiv]
    simp_rw [blackwellMI_reindex]
    have hA : (fun q => ((1 - lam) / 2) * (IY q - blackwellMI νG (q.map e.symm)) +
          concaveEnv (fun r => blackwellMI νG (r.map e.symm) - IY r) q) =
        fun q => ((1 - lam) / 2) * (IY (q.map e.symm) - blackwellMI νG (q.map e.symm)) +
          concaveEnv (fun r => blackwellMI νG r - IY r) (q.map e.symm) := by
      funext q
      rw [hIY q, ← concaveEnv_map_equiv e.symm]
      congr 2; funext r; rw [hIY r]
    have hB : (fun q => ((1 - lam) / 2) * (IZ q - blackwellMI νK (q.map e.symm)) +
          concaveEnv (fun r => blackwellMI νK (r.map e.symm) - IZ r) q) =
        fun q => ((1 - lam) / 2) * (IZ (q.map e.symm) - blackwellMI νK (q.map e.symm)) +
          concaveEnv (fun r => blackwellMI νK r - IZ r) (q.map e.symm) := by
      funext q
      rw [hIZ q, ← concaveEnv_map_equiv e.symm]
      congr 2; funext r; rw [hIZ r]
    rw [hA, hB,
      h1 (fun q => ((1 - lam) / 2) * (IY q - blackwellMI νG q) + concaveEnv (fun r => blackwellMI νG r - IY r) q),
      h1 (fun q => ((1 - lam) / 2) * (IZ q - blackwellMI νK q) + concaveEnv (fun r => blackwellMI νK r - IZ r) q),
      h1 (fun q => ((1 - lam) / 2) * blackwellMI νK q - ((1 + lam) / 2) * blackwellMI νG q),
      h1 (fun q => ((1 - lam) / 2) * blackwellMI νG q - ((1 + lam) / 2) * blackwellMI νK q)]
  · intro e hIY hIZ
    unfold funcFGKlam
    dsimp only
    have h1 : ∀ f : ProbDist (BoolVec k) → ℝ,
        concaveEnv (fun q => f (q.map e.symm)) ProbDist.uniform = concaveEnv f ProbDist.uniform := by
      intro f; rw [concaveEnv_map_equiv e.symm, probDist_uniform_map_equiv]
    simp_rw [blackwellMI_reindex]
    have hA : (fun q => ((1 - lam) / 2) * (IY q - blackwellMI νK (q.map e.symm)) +
          concaveEnv (fun r => blackwellMI νK (r.map e.symm) - IY r) q) =
        fun q => ((1 - lam) / 2) * (IZ (q.map e.symm) - blackwellMI νK (q.map e.symm)) +
          concaveEnv (fun r => blackwellMI νK r - IZ r) (q.map e.symm) := by
      funext q
      rw [← hIZ q, ← concaveEnv_map_equiv e.symm]
      congr 2; funext r; rw [hIZ r]
    have hB : (fun q => ((1 - lam) / 2) * (IZ q - blackwellMI νG (q.map e.symm)) +
          concaveEnv (fun r => blackwellMI νG (r.map e.symm) - IZ r) q) =
        fun q => ((1 - lam) / 2) * (IY (q.map e.symm) - blackwellMI νG (q.map e.symm)) +
          concaveEnv (fun r => blackwellMI νG r - IY r) (q.map e.symm) := by
      funext q
      rw [← hIY q, ← concaveEnv_map_equiv e.symm]
      congr 2; funext r; rw [hIY r]
    rw [hA, hB,
      h1 (fun q => ((1 - lam) / 2) * (IZ q - blackwellMI νK q) + concaveEnv (fun r => blackwellMI νK r - IZ r) q),
      h1 (fun q => ((1 - lam) / 2) * (IY q - blackwellMI νG q) + concaveEnv (fun r => blackwellMI νG r - IY r) q),
      h1 (fun q => ((1 - lam) / 2) * blackwellMI νG q - ((1 + lam) / 2) * blackwellMI νK q),
      h1 (fun q => ((1 - lam) / 2) * blackwellMI νK q - ((1 + lam) / 2) * blackwellMI νG q)]
    ring

/-- Jensen's inequality for `funcFGKlam` over any finite uniform average of Blackwell measures. -/
theorem funcFGKlam_avg_le {k : ℕ} {ι : Type*} [DecidableEq ι]
    (IY IZ : ProbDist (BoolVec k) → ℝ)
    (hIY_ab : BddAbove (Set.range IY)) (hIY_bl : BddBelow (Set.range IY))
    (hIZ_ab : BddAbove (Set.range IZ)) (hIZ_bl : BddBelow (Set.range IZ))
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (s : Finset ι) (hs : s.Nonempty) (νG νK : ι → BlackwellMeasure k)
    (p : ProbDist (BoolVec k)) :
    funcFGKlam IY IZ lam (BlackwellMeasure.avg s hs νG) (BlackwellMeasure.avg s hs νK) p ≤
      ((s.card : ℝ)⁻¹) * ∑ i ∈ s, funcFGKlam IY IZ lam (νG i) (νK i) p := by
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a t ha ih =>
    by_cases ht : t.Nonempty
    · have hcard_pos : (0 : ℝ) < (t.card : ℝ) + 1 := by positivity
      set α : ℝ := 1 / ((t.card : ℝ) + 1)
      have hα0 : 0 ≤ α := by positivity
      have hα1 : α ≤ 1 := by rw [div_le_one hcard_pos]; linarith [Nat.cast_nonneg (α := ℝ) t.card]
      have hmix_eq : ∀ (ν : ι → BlackwellMeasure k),
          BlackwellMeasure.avg (insert a t) (Finset.insert_nonempty a t) ν =
          BlackwellMeasure.mix α hα0 hα1 (ν a) (BlackwellMeasure.avg t ht ν) := by
        intro ν
        have h1m : 1 - α = (t.card : ℝ) / ((t.card : ℝ) + 1) := by
          dsimp only [α]; field_simp [hcard_pos.ne']; ring
        have hcard_ins : ((insert a t).card : ℝ) = (t.card : ℝ) + 1 := by
          rw [Finset.card_insert_of_notMem ha]; push_cast; ring
        have hmeas_eq : (BlackwellMeasure.avg (insert a t) (Finset.insert_nonempty a t) ν).measure =
            (BlackwellMeasure.mix α hα0 hα1 (ν a) (BlackwellMeasure.avg t ht ν)).measure := by
          simp only [BlackwellMeasure.avg, BlackwellMeasure.mix, Finset.sum_insert ha,
            hcard_ins, smul_add, smul_smul]
          congr 1
          · congr 1; dsimp only [α]; rw [one_div]
          · congr 1
            rw [← ENNReal.ofReal_mul (by linarith : 0 ≤ 1 - α), h1m]
            congr 1
            have htpos : (t.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht.card_pos.ne'
            field_simp [htpos, hcard_pos.ne']
        cases h1 : BlackwellMeasure.avg (insert a t) (Finset.insert_nonempty a t) ν
        cases h2 : BlackwellMeasure.mix α hα0 hα1 (ν a) (BlackwellMeasure.avg t ht ν)
        rw [h1, h2] at hmeas_eq
        simpa using hmeas_eq
      rw [hmix_eq νG, hmix_eq νK]
      have hconv := funcFGKlam_convex IY IZ hIY_ab hIY_bl hIZ_ab hIZ_bl hlam0 hlam1 hα0 hα1
        (νG a) (BlackwellMeasure.avg t ht νG) (νK a) (BlackwellMeasure.avg t ht νK) p
      have hih := ih ht
      have h1m : 1 - α = (t.card : ℝ) / ((t.card : ℝ) + 1) := by
        dsimp only [α]; field_simp [hcard_pos.ne']; ring
      have hcard_ins : ((insert a t).card : ℝ) = (t.card : ℝ) + 1 := by
        rw [Finset.card_insert_of_notMem ha]; push_cast; ring
      rw [hcard_ins, Finset.sum_insert ha]
      have htpos : (t.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht.card_pos.ne'
      have h2 : (1 - α) * ((t.card : ℝ)⁻¹ * ∑ i ∈ t, funcFGKlam IY IZ lam (νG i) (νK i) p) =
          ((t.card : ℝ) + 1)⁻¹ * ∑ i ∈ t, funcFGKlam IY IZ lam (νG i) (νK i) p := by
        rw [h1m]; field_simp [htpos, hcard_pos.ne']
      have h3 : α * funcFGKlam IY IZ lam (νG a) (νK a) p =
          ((t.card : ℝ) + 1)⁻¹ * funcFGKlam IY IZ lam (νG a) (νK a) p := by
        dsimp only [α]; rw [one_div]
      nlinarith [mul_le_mul_of_nonneg_left hih (show 0 ≤ 1 - α by linarith)]
    · obtain rfl : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
      have hsingle : ∀ (ν : ι → BlackwellMeasure k),
          BlackwellMeasure.avg {a} (Finset.singleton_nonempty a) ν = ν a := by
        intro ν
        cases h : BlackwellMeasure.avg {a} (Finset.singleton_nonempty a) ν with
        | mk m _ _ _ =>
          have hm : m = (ν a).measure := by
            have := congrArg BlackwellMeasure.measure h
            simpa [BlackwellMeasure.avg] using this.symm
          cases hν : ν a; rw [hν] at hm; simp only [hm]
      simp [hsingle]

/-- **Theorem 1(b), `(S_k, τ)`-symmetrization monotonicity on skew-symmetric DMBCs:**
Replacing `(ν_G, ν_K)` by the `S_k`-symmetrized mirror pair
`(avg_σ (1/2)(σ_# ν_G + (σ∘τ)_# ν_K), avg_σ (1/2)(σ_# ν_K + (σ∘τ)_# ν_G))`
does not increase `F_{G^{(k)}, K^{(k)}, λ}(U_{2^k})`. -/
theorem funcFGKlam_symmetrize_le {k : ℕ}
    (IY IZ : ProbDist (BoolVec k) → ℝ)
    (hIY_ab : BddAbove (Set.range IY)) (hIY_bl : BddBelow (Set.range IY))
    (hIZ_ab : BddAbove (Set.range IZ)) (hIZ_bl : BddBelow (Set.range IZ))
    (hpermY : ∀ (σ : Equiv.Perm (Fin k)) p, IY (p.map (permBoolVecEquiv σ).symm) = IY p)
    (hpermZ : ∀ (σ : Equiv.Perm (Fin k)) p, IZ (p.map (permBoolVecEquiv σ).symm) = IZ p)
    (hskewY : ∀ p, IY (p.map (tauBoolVecEquiv k).symm) = IZ p)
    (hskewZ : ∀ p, IZ (p.map (tauBoolVecEquiv k).symm) = IY p)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (νG νK : BlackwellMeasure k) :
    let νG_sym := BlackwellMeasure.avg (Finset.univ : Finset (Equiv.Perm (Fin k)))
      ⟨1, Finset.mem_univ 1⟩
      (fun σ => BlackwellMeasure.mix (1 / 2) (by norm_num) (by norm_num)
        (νG.reindex (permBoolVecEquiv σ))
        (νK.reindex ((tauBoolVecEquiv k).trans (permBoolVecEquiv σ))))
    let νK_sym := BlackwellMeasure.avg (Finset.univ : Finset (Equiv.Perm (Fin k)))
      ⟨1, Finset.mem_univ 1⟩
      (fun σ => BlackwellMeasure.mix (1 / 2) (by norm_num) (by norm_num)
        (νK.reindex (permBoolVecEquiv σ))
        (νG.reindex ((tauBoolVecEquiv k).trans (permBoolVecEquiv σ))))
    funcFGKlam IY IZ lam νG_sym νK_sym ProbDist.uniform ≤
      funcFGKlam IY IZ lam νG νK ProbDist.uniform := by
  dsimp only
  have havg := funcFGKlam_avg_le IY IZ hIY_ab hIY_bl hIZ_ab hIZ_bl hlam0 hlam1
    (Finset.univ : Finset (Equiv.Perm (Fin k))) ⟨1, Finset.mem_univ 1⟩
    (fun σ => BlackwellMeasure.mix (1 / 2) (by norm_num) (by norm_num)
      (νG.reindex (permBoolVecEquiv σ))
      (νK.reindex ((tauBoolVecEquiv k).trans (permBoolVecEquiv σ))))
    (fun σ => BlackwellMeasure.mix (1 / 2) (by norm_num) (by norm_num)
      (νK.reindex (permBoolVecEquiv σ))
      (νG.reindex ((tauBoolVecEquiv k).trans (permBoolVecEquiv σ))))
    ProbDist.uniform
  have hterm : ∀ σ : Equiv.Perm (Fin k),
      funcFGKlam IY IZ lam
        (BlackwellMeasure.mix (1 / 2) (by norm_num) (by norm_num)
          (νG.reindex (permBoolVecEquiv σ))
          (νK.reindex ((tauBoolVecEquiv k).trans (permBoolVecEquiv σ))))
        (BlackwellMeasure.mix (1 / 2) (by norm_num) (by norm_num)
          (νK.reindex (permBoolVecEquiv σ))
          (νG.reindex ((tauBoolVecEquiv k).trans (permBoolVecEquiv σ))))
        ProbDist.uniform ≤
      funcFGKlam IY IZ lam νG νK ProbDist.uniform := by
    intro σ
    have hc := funcFGKlam_convex IY IZ hIY_ab hIY_bl hIZ_ab hIZ_bl hlam0 hlam1
      (α := 1 / 2) (by norm_num) (by norm_num)
      (νG.reindex (permBoolVecEquiv σ))
      (νK.reindex ((tauBoolVecEquiv k).trans (permBoolVecEquiv σ)))
      (νK.reindex (permBoolVecEquiv σ))
      (νG.reindex ((tauBoolVecEquiv k).trans (permBoolVecEquiv σ)))
      ProbDist.uniform
    have h1 := (funcFGKlam_reindex_uniform IY IZ lam νG νK).1 (permBoolVecEquiv σ)
      (hpermY σ) (hpermZ σ)
    have h2 := (funcFGKlam_reindex_uniform IY IZ lam νG νK).2
      ((tauBoolVecEquiv k).trans (permBoolVecEquiv σ))
      (fun p => by
        have hm : p.map ((tauBoolVecEquiv k).trans (permBoolVecEquiv σ)).symm =
            (p.map (permBoolVecEquiv σ).symm).map (tauBoolVecEquiv k).symm := by
          rw [Bridge.map_comp_eq]; rfl
        rw [hm, hskewY, hpermZ σ])
      (fun p => by
        have hm : p.map ((tauBoolVecEquiv k).trans (permBoolVecEquiv σ)).symm =
            (p.map (permBoolVecEquiv σ).symm).map (tauBoolVecEquiv k).symm := by
          rw [Bridge.map_comp_eq]; rfl
        rw [hm, hskewZ, hpermY σ])
    linarith
  calc _ ≤ ((Finset.univ : Finset (Equiv.Perm (Fin k))).card : ℝ)⁻¹ *
          ∑ σ : Equiv.Perm (Fin k), funcFGKlam IY IZ lam νG νK ProbDist.uniform := by
        refine le_trans havg (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => hterm σ) (by positivity))
    _ = funcFGKlam IY IZ lam νG νK ProbDist.uniform := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Finset.Nonempty.card_pos ⟨1, Finset.mem_univ 1⟩).ne'),
          one_mul]

/-- **Theorem 1(b), `(S_k, τ)`-symmetrization monotonicity for `F_{J^{(k)}}`:** -/
theorem funcFJ_symmetrize_le {k : ℕ}
    (IY IZ : ProbDist (BoolVec k) → ℝ)
    (hIY_ab : BddAbove (Set.range IY)) (hIY_bl : BddBelow (Set.range IY))
    (hIZ_ab : BddAbove (Set.range IZ)) (hIZ_bl : BddBelow (Set.range IZ))
    (hpermY : ∀ (σ : Equiv.Perm (Fin k)) p, IY (p.map (permBoolVecEquiv σ).symm) = IY p)
    (hpermZ : ∀ (σ : Equiv.Perm (Fin k)) p, IZ (p.map (permBoolVecEquiv σ).symm) = IZ p)
    (hskewY : ∀ p, IY (p.map (tauBoolVecEquiv k).symm) = IZ p)
    (hskewZ : ∀ p, IZ (p.map (tauBoolVecEquiv k).symm) = IY p)
    (νJ : BlackwellMeasure k) :
    let νJ_sym := BlackwellMeasure.avg (Finset.univ : Finset (Equiv.Perm (Fin k)))
      ⟨1, Finset.mem_univ 1⟩
      (fun σ => BlackwellMeasure.mix (1 / 2) (by norm_num) (by norm_num)
        (νJ.reindex (permBoolVecEquiv σ))
        (νJ.reindex ((tauBoolVecEquiv k).trans (permBoolVecEquiv σ))))
    funcFJ IY IZ νJ_sym ProbDist.uniform ≤ funcFJ IY IZ νJ ProbDist.uniform := by
  simp only [funcFJ_eq_funcFGKlam_zero]
  exact funcFGKlam_symmetrize_le IY IZ hIY_ab hIY_bl hIZ_ab hIZ_bl hpermY hpermZ hskewY hskewZ
    le_rfl zero_le_one νJ νJ

/-! ### Part (c): Actual `k`-Letter Tensor-Product Chord Minorant (`eq:k_minorant`, `eq:ellk_prod`) -/

/-- One-letter chord witness parameters for Theorem 1(c). -/
structure ChordWitness where
  xL : ℝ
  rL : ℝ
  xR : ℝ
  bR : ℝ
  lam : ℝ
  hxL0 : 0 < xL
  hxL_lt : xL < 1 / 2
  hrL_gt : 1 / 2 < rL
  hrL_lt : rL < xR
  hxR_lt : xR < 1
  hbR_gt : 1 / 2 < bR
  hbR_lt : bR < 1
  hlam0 : 0 ≤ lam
  hlam1 : lam ≤ 1

noncomputable def ChordWitness.wL (cw : ChordWitness) : ℝ := (cw.xR - 1 / 2) / (cw.xR - cw.xL)
noncomputable def ChordWitness.wR (cw : ChordWitness) : ℝ := 1 - cw.wL
noncomputable def ChordWitness.uL1 (cw : ChordWitness) : ℝ := cw.xL / cw.rL
noncomputable def ChordWitness.uB1 (cw : ChordWitness) : ℝ := 1 / (2 * cw.bR)

/-- One-letter KKT constant `C_0^{(1)}` in Theorem 1(c). -/
noncomputable def ChordWitness.C0 (cw : ChordWitness) (IY1 : ℝ → ℝ) : ℝ :=
  (1 + cw.lam) * IY1 (1 / 2) +
  cw.wL * ((1 - cw.lam) * IY1 cw.xL - 2 * cw.uL1 * IY1 cw.rL) -
  cw.wR * (1 + cw.lam) * IY1 cw.xR

/-- One-letter KKT kernel `ℓ_1(θ_0, θ_1)` for `F_{G, K, λ}` in Theorem 1(c). -/
noncomputable def ChordWitness.ell1 (cw : ChordWitness) (θ0 θ1 : ℝ) : ℝ :=
  -cw.wL * (1 - cw.lam) * phi_1 θ0 θ1 cw.xL +
  2 * cw.wL * cw.uL1 * phi_1 θ0 θ1 cw.rL +
  cw.wR * (1 + cw.lam) * phi_1 θ0 θ1 cw.xR +
  cw.uB1 * (1 - cw.lam) * phi_1 θ0 θ1 (1 - cw.bR) -
  cw.uB1 * (1 + cw.lam) * phi_1 θ0 θ1 cw.bR

/-- Outer chord weight `wOuter(s) = ∏_i (if s_i then w_R else w_L)`. -/
noncomputable def ChordWitness.wOuter (cw : ChordWitness) {k : ℕ} (s : BoolVec k) : ℝ :=
  ∏ i : Fin k, if s i then cw.wR else cw.wL

/-- Outer chord input `pOuter(s) = ⊗_i Bern(if s_i then x_R else x_L)`. -/
noncomputable def ChordWitness.pOuter (cw : ChordWitness) {k : ℕ} (s : BoolVec k) :
    ProbDist (BoolVec k) :=
  prodBern (fun i => if s i then cw.xR else cw.xL)
    (fun i => by cases s i <;> simp <;> linarith [cw.hxL0, cw.hxL_lt, cw.hrL_gt, cw.hrL_lt])
    (fun i => by cases s i <;> simp <;> linarith [cw.hxL_lt, cw.hxR_lt])

/-- Inner chord weight `wInner(s, a)` at outer point `s`. -/
noncomputable def ChordWitness.wInner (cw : ChordWitness) {k : ℕ} (s a : BoolVec k) : ℝ :=
  ∏ i : Fin k, if s i then (if a i then 1 else 0) else (if a i then cw.uL1 else 1 - cw.uL1)

/-- Inner chord input `pInner(s, a)`. -/
noncomputable def ChordWitness.pInner (cw : ChordWitness) {k : ℕ} (s a : BoolVec k) :
    ProbDist (BoolVec k) :=
  prodBern (fun i => if s i then cw.xR else if a i then cw.rL else 0)
    (fun i => by cases s i <;> cases a i <;> simp <;> linarith [cw.hxL0, cw.hxL_lt, cw.hrL_gt, cw.hrL_lt])
    (fun i => by cases s i <;> cases a i <;> simp <;> linarith [cw.hrL_lt, cw.hxR_lt])

/-- `b`-leg chord weight `wB(b)`. -/
noncomputable def ChordWitness.wB (cw : ChordWitness) {k : ℕ} (b : BoolVec k) : ℝ :=
  ∏ i : Fin k, if b i then cw.uB1 else 1 - cw.uB1

/-- `b`-leg chord input `pB(b)`. -/
noncomputable def ChordWitness.pB (cw : ChordWitness) {k : ℕ} (b : BoolVec k) :
    ProbDist (BoolVec k) :=
  prodBern (fun i => if b i then cw.bR else 0)
    (fun i => by cases b i <;> simp <;> linarith [cw.hbR_gt])
    (fun i => by cases b i <;> simp <;> linarith [cw.hbR_lt])

/-- Actual `k`-letter chord-induced KKT kernel `ℓ_k(θ)` for `F_{G^{(k)}, K^{(k)}, λ}` in Theorem 1(c). -/
noncomputable def ChordWitness.ell_k (cw : ChordWitness) (k : ℕ) (θ : BoolVec k → ℝ) : ℝ :=
  -(1 - cw.lam) * (∑ s : BoolVec k, cw.wOuter s * phi_k k θ (cw.pOuter s)) +
  2 * (∑ s : BoolVec k, cw.wOuter s * ∑ a : BoolVec k, cw.wInner s a * phi_k k θ (cw.pInner s a)) +
  (1 - cw.lam) * (∑ b : BoolVec k, cw.wB b * phi_k k θ ((cw.pB b).map (tauBoolVecEquiv k).symm)) -
  (1 + cw.lam) * (∑ b : BoolVec k, cw.wB b * phi_k k θ (cw.pB b))

private lemma ChordWitness.ell_k_term1_integrable {k : ℕ}
    (cw : ChordWitness) (ν : BlackwellMeasure k) :
    Integrable (fun θ => -(1 - cw.lam) * ∑ s : BoolVec k, cw.wOuter s * phi_k k θ (cw.pOuter s)) ν.measure :=
  (integrable_finset_sum' _ fun s _ => (phi_k_integrable ν _).const_mul _).const_mul _

private lemma ChordWitness.ell_k_term2_integrable {k : ℕ}
    (cw : ChordWitness) (ν : BlackwellMeasure k) :
    Integrable (fun θ => 2 * ∑ s : BoolVec k, cw.wOuter s *
        ∑ a : BoolVec k, cw.wInner s a * phi_k k θ (cw.pInner s a)) ν.measure :=
  (integrable_finset_sum' _ fun s _ =>
        (integrable_finset_sum' _ fun a _ => (phi_k_integrable ν _).const_mul _).const_mul _).const_mul _

private lemma ChordWitness.ell_k_term3_integrable {k : ℕ}
    (cw : ChordWitness) (ν : BlackwellMeasure k) :
    Integrable (fun θ => (1 - cw.lam) * ∑ b : BoolVec k, cw.wB b *
        phi_k k θ ((cw.pB b).map (tauBoolVecEquiv k).symm)) ν.measure :=
  (integrable_finset_sum' _ fun b _ => (phi_k_integrable ν _).const_mul _).const_mul _

private lemma ChordWitness.ell_k_term4_integrable {k : ℕ}
    (cw : ChordWitness) (ν : BlackwellMeasure k) :
    Integrable (fun θ => (1 + cw.lam) * ∑ b : BoolVec k, cw.wB b * phi_k k θ (cw.pB b)) ν.measure :=
  (integrable_finset_sum' _ fun b _ => (phi_k_integrable ν _).const_mul _).const_mul _

private lemma ChordWitness.ell_k_integrable {k : ℕ}
    (cw : ChordWitness) (ν : BlackwellMeasure k) : Integrable (cw.ell_k k) ν.measure :=
  (((cw.ell_k_term1_integrable ν).add (cw.ell_k_term2_integrable ν)).add
    (cw.ell_k_term3_integrable ν)).sub (cw.ell_k_term4_integrable ν)

lemma ChordWitness.wL_pos (cw : ChordWitness) : 0 < cw.wL :=
  div_pos (by linarith [cw.hrL_gt, cw.hrL_lt]) (by linarith [cw.hxL_lt, cw.hrL_gt, cw.hrL_lt])

lemma ChordWitness.wR_pos (cw : ChordWitness) : 0 < cw.wR := by
  unfold wR wL
  have hd : 0 < cw.xR - cw.xL := by linarith [cw.hxL_lt, cw.hrL_gt, cw.hrL_lt]
  rw [sub_pos, div_lt_one hd]; linarith [cw.hxL_lt]

lemma ChordWitness.w_mean (cw : ChordWitness) : cw.wL * cw.xL + cw.wR * cw.xR = 1 / 2 := by
  unfold wR wL
  have hd : cw.xR - cw.xL ≠ 0 := by linarith [cw.hxL_lt, cw.hrL_gt, cw.hrL_lt]
  field_simp [hd]; ring

lemma ChordWitness.uL1_mem (cw : ChordWitness) : 0 < cw.uL1 ∧ cw.uL1 < 1 := by
  unfold uL1
  have hr : 0 < cw.rL := by linarith [cw.hrL_gt]
  exact ⟨div_pos cw.hxL0 hr, (div_lt_one hr).mpr (by linarith [cw.hxL_lt, cw.hrL_gt])⟩

lemma ChordWitness.uB1_mem (cw : ChordWitness) : 0 < cw.uB1 ∧ cw.uB1 < 1 := by
  unfold uB1
  have hb : 0 < 2 * cw.bR := by linarith [cw.hbR_gt]
  exact ⟨div_pos one_pos hb, (div_lt_one hb).mpr (by linarith [cw.hbR_gt])⟩

lemma ChordWitness.wOuter_sum (cw : ChordWitness) (k : ℕ) : ∑ s : BoolVec k, cw.wOuter s = 1 := by
  unfold wOuter BoolVec
  rw [← Fintype.prod_sum (fun (_ : Fin k) (b : Bool) => if b then cw.wR else cw.wL)]
  refine Finset.prod_eq_one fun i _ => ?_
  simp only [Fintype.sum_bool, Bool.false_eq_true, ite_true, ite_false, wR]; ring

lemma ChordWitness.wInner_sum (cw : ChordWitness) {k : ℕ} (s : BoolVec k) :
    ∑ a : BoolVec k, cw.wInner s a = 1 := by
  unfold wInner BoolVec
  rw [← Fintype.prod_sum (fun (i : Fin k) (b : Bool) =>
    if s i then (if b then 1 else 0) else (if b then cw.uL1 else 1 - cw.uL1))]
  refine Finset.prod_eq_one fun i _ => ?_
  cases h : s i <;> simp [h, Fintype.sum_bool]

lemma ChordWitness.wB_sum (cw : ChordWitness) (k : ℕ) : ∑ b : BoolVec k, cw.wB b = 1 := by
  unfold wB BoolVec
  rw [← Fintype.prod_sum (fun (_ : Fin k) (bi : Bool) => if bi then cw.uB1 else 1 - cw.uB1)]
  refine Finset.prod_eq_one fun i _ => ?_
  simp [Fintype.sum_bool]

lemma ChordWitness.pOuter_mean (cw : ChordWitness) {k : ℕ} (x : BoolVec k) :
    ∑ s : BoolVec k, cw.wOuter s * (cw.pOuter s).pmf x = (ProbDist.uniform : ProbDist (BoolVec k)).pmf x := by
  unfold wOuter pOuter prodBern ProbDist.uniform BoolVec
  dsimp only
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : Fin k) (b : Bool) =>
    (if b then cw.wR else cw.wL) * (if x i then (if b then cw.xR else cw.xL) else 1 - (if b then cw.xR else cw.xL)))]
  have hcoord : ∀ i : Fin k,
      (∑ b : Bool, (if b then cw.wR else cw.wL) *
        (if x i then (if b then cw.xR else cw.xL) else 1 - (if b then cw.xR else cw.xL))) = 1 / 2 := by
    intro i
    cases x i <;> simp only [Fintype.sum_bool, Bool.false_eq_true, ite_true, ite_false]
    · have := cw.w_mean; unfold wR at this ⊢; linarith
    · linarith [cw.w_mean]
  simp_rw [hcoord, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat, one_div_pow]

lemma ChordWitness.pInner_mean (cw : ChordWitness) {k : ℕ} (s x : BoolVec k) :
    ∑ a : BoolVec k, cw.wInner s a * (cw.pInner s a).pmf x = (cw.pOuter s).pmf x := by
  unfold wInner pInner pOuter prodBern BoolVec
  dsimp only
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : Fin k) (b : Bool) =>
    (if s i then (if b then 1 else 0) else (if b then cw.uL1 else 1 - cw.uL1)) *
    (if x i then (if s i then cw.xR else if b then cw.rL else 0) else 1 - (if s i then cw.xR else if b then cw.rL else 0)))]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hu : cw.uL1 * cw.rL = cw.xL := div_mul_cancel₀ _ (by linarith [cw.hrL_gt])
  cases s i <;> cases x i <;> simp only [Fintype.sum_bool, Bool.false_eq_true, ite_true, ite_false] <;> nlinarith

lemma ChordWitness.pB_mean (cw : ChordWitness) {k : ℕ} (x : BoolVec k) :
    ∑ b : BoolVec k, cw.wB b * (cw.pB b).pmf x = (ProbDist.uniform : ProbDist (BoolVec k)).pmf x := by
  unfold wB pB prodBern ProbDist.uniform BoolVec
  dsimp only
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : Fin k) (bi : Bool) =>
    (if bi then cw.uB1 else 1 - cw.uB1) *
    (if x i then (if bi then cw.bR else 0) else 1 - (if bi then cw.bR else 0)))]
  have hu : cw.uB1 * cw.bR = 1 / 2 := by
    unfold uB1; field_simp [show cw.bR ≠ 0 by linarith [cw.hbR_gt]]
  have hcoord : ∀ i : Fin k,
      (∑ bi : Bool, (if bi then cw.uB1 else 1 - cw.uB1) *
        (if x i then (if bi then cw.bR else 0) else 1 - (if bi then cw.bR else 0))) = 1 / 2 := by
    intro i; cases x i <;> simp only [Fintype.sum_bool, Bool.false_eq_true, ite_true, ite_false] <;> nlinarith
  simp_rw [hcoord, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat, one_div_pow]

/-- **Theorem 1(c), unconditional `k`-letter tensor-product chord minorant (`eq:k_minorant`):**
On any skew-symmetric `k`-fold product channel (`IY_k(prodBern t) = ∑_i IY1(t_i)` with `IY1(0) = 0`),
for every `ν ∈ M_k` (with mirror `ν_K = τ_# ν`),
`(1 / k) F_{G^{(k)}, K^{(k)}, λ}(ν, τ_# ν)(U_{2^k}) ≥ C_0^{(1)} + (1 / k) ∫ ℓ_k dν`. -/
theorem kLetter_chord_minorant {k : ℕ} (hk : 1 ≤ k) (cw : ChordWitness)
    (IY1 : ℝ → ℝ) (hIY1_zero : IY1 0 = 0)
    (IY_k IZ_k : ProbDist (BoolVec k) → ℝ)
    (hIY_ab : BddAbove (Set.range IY_k)) (hIY_bl : BddBelow (Set.range IY_k))
    (hIZ_ab : BddAbove (Set.range IZ_k)) (hIZ_bl : BddBelow (Set.range IZ_k))
    (hIY_prod : ∀ (t : Fin k → ℝ) (ht0 : ∀ i, 0 ≤ t i) (ht1 : ∀ i, t i ≤ 1),
      IY_k (prodBern t ht0 ht1) = ∑ i : Fin k, IY1 (t i))
    (hskewY : ∀ p, IY_k (p.map (tauBoolVecEquiv k).symm) = IZ_k p)
    (hskewZ : ∀ p, IZ_k (p.map (tauBoolVecEquiv k).symm) = IY_k p)
    (ν : BlackwellMeasure k) :
    cw.C0 IY1 + ((k : ℝ)⁻¹) * ∫ θ, cw.ell_k k θ ∂ν.measure ≤
      ((k : ℝ)⁻¹) * funcFGKlam IY_k IZ_k cw.lam ν (ν.reindex (tauBoolVecEquiv k)) ProbDist.uniform := by
  set νK := ν.reindex (tauBoolVecEquiv k)
  have hτ_inv : (tauBoolVecEquiv k).symm = tauBoolVecEquiv k := rfl
  have hmirror_K : ∀ q, blackwellMI νK q = blackwellMI ν (q.map (tauBoolVecEquiv k).symm) :=
    fun q => blackwellMI_reindex (tauBoolVecEquiv k) ν q
  -- Mirror symmetry of the Y/Z legs and b-legs at ProbDist.uniform
  have hIZ_unif : IZ_k ProbDist.uniform = IY_k ProbDist.uniform := by
    rw [← hskewY, probDist_uniform_map_equiv]
  have hleg_eq :
      concaveEnv (fun q => ((1 - cw.lam) / 2) * (IZ_k q - blackwellMI νK q) +
        concaveEnv (fun r => blackwellMI νK r - IZ_k r) q) ProbDist.uniform =
      concaveEnv (fun q => ((1 - cw.lam) / 2) * (IY_k q - blackwellMI ν q) +
        concaveEnv (fun r => blackwellMI ν r - IY_k r) q) ProbDist.uniform := by
    have hrew : (fun q => ((1 - cw.lam) / 2) * (IZ_k q - blackwellMI νK q) +
          concaveEnv (fun r => blackwellMI νK r - IZ_k r) q) =
        fun q => ((1 - cw.lam) / 2) * (IY_k (q.map (tauBoolVecEquiv k).symm) -
          blackwellMI ν (q.map (tauBoolVecEquiv k).symm)) +
          concaveEnv (fun r => blackwellMI ν r - IY_k r) (q.map (tauBoolVecEquiv k).symm) := by
      funext q
      rw [hskewY q, hmirror_K q, ← concaveEnv_map_equiv (tauBoolVecEquiv k).symm]
      congr 2; funext r; rw [hskewY r, hmirror_K r]
    rw [hrew,
      concaveEnv_map_equiv (tauBoolVecEquiv k).symm
        (fun q => ((1 - cw.lam) / 2) * (IY_k q - blackwellMI ν q) + concaveEnv (fun r => blackwellMI ν r - IY_k r) q),
      probDist_uniform_map_equiv]
  have hbleg_eq :
      concaveEnv (fun q => ((1 - cw.lam) / 2) * blackwellMI ν q -
        ((1 + cw.lam) / 2) * blackwellMI νK q) ProbDist.uniform =
      concaveEnv (fun q => ((1 - cw.lam) / 2) * blackwellMI νK q -
        ((1 + cw.lam) / 2) * blackwellMI ν q) ProbDist.uniform := by
    have hrew : (fun q => ((1 - cw.lam) / 2) * blackwellMI ν q -
          ((1 + cw.lam) / 2) * blackwellMI νK q) =
        fun q => ((1 - cw.lam) / 2) * blackwellMI νK (q.map (tauBoolVecEquiv k).symm) -
          ((1 + cw.lam) / 2) * blackwellMI ν (q.map (tauBoolVecEquiv k).symm) := by
      funext q
      rw [hmirror_K q, hmirror_K (q.map (tauBoolVecEquiv k).symm),
        probDist_map_tau_twice]
    rw [hrew,
      concaveEnv_map_equiv (tauBoolVecEquiv k).symm
        (fun q => ((1 - cw.lam) / 2) * blackwellMI νK q - ((1 + cw.lam) / 2) * blackwellMI ν q),
      probDist_uniform_map_equiv]
  -- Evaluate outer, inner, and b-leg concave envelopes on the tensor-product chords
  have hbdd_in : BddAbove (Set.range (fun r => blackwellMI ν r - IY_k r)) :=
    bddAbove_sub_of_bdd (blackwellMI_bddAbove ν) hIY_bl
  have hbdd_out : BddAbove (Set.range (fun q => ((1 - cw.lam) / 2) * (IY_k q - blackwellMI ν q) +
      concaveEnv (fun r => blackwellMI ν r - IY_k r) q)) := by
    obtain ⟨M1, hM1⟩ := bddAbove_sub_of_bdd hIY_ab (blackwellMI_bddBelow ν)
    obtain ⟨M2, hM2⟩ := concaveEnv_bddAbove hbdd_in
    exact ⟨((1 - cw.lam) / 2) * M1 + M2, by
      rintro _ ⟨q, rfl⟩; have := hM1 ⟨q, rfl⟩; have := hM2 ⟨q, rfl⟩; nlinarith [cw.hlam1]⟩
  have hbdd_b : BddAbove (Set.range (fun q => ((1 - cw.lam) / 2) * blackwellMI νK q -
      ((1 + cw.lam) / 2) * blackwellMI ν q)) :=
    ⟨((1 - cw.lam) / 2) * (2 : ℝ) ^ k, by
      rintro _ ⟨q, rfl⟩; have := blackwellMI_le νK q; have := blackwellMI_nonneg ν q; nlinarith [cw.hlam0, cw.hlam1]⟩
  have hinner_lb : ∀ s : BoolVec k,
      ∑ a : BoolVec k, cw.wInner s a * (blackwellMI ν (cw.pInner s a) - IY_k (cw.pInner s a)) ≤
      concaveEnv (fun r => blackwellMI ν r - IY_k r) (cw.pOuter s) := by
    intro s
    have e := Fintype.equivFin (BoolVec k)
    have h := convexComb_le_concaveEnv hbdd_in (cw.pOuter s)
      (fun j => cw.wInner s (e.symm j)) (fun j => cw.pInner s (e.symm j))
      (fun j => Finset.prod_nonneg fun i _ => by
        cases s i <;> cases (e.symm j) i <;> simp <;> linarith [cw.uL1_mem.1, cw.uL1_mem.2])
      (by rw [Fintype.sum_equiv e.symm (fun j => cw.wInner s (e.symm j)) (fun a => cw.wInner s a) (fun _ => rfl)]; exact cw.wInner_sum s)
      (fun x => by rw [Fintype.sum_equiv e.symm (fun j => cw.wInner s (e.symm j) * (cw.pInner s (e.symm j)).pmf x)
        (fun a => cw.wInner s a * (cw.pInner s a).pmf x) (fun _ => rfl)]; exact cw.pInner_mean s x)
    rwa [Fintype.sum_equiv e.symm
      (fun j => cw.wInner s (e.symm j) * (blackwellMI ν (cw.pInner s (e.symm j)) - IY_k (cw.pInner s (e.symm j))))
      (fun a => cw.wInner s a * (blackwellMI ν (cw.pInner s a) - IY_k (cw.pInner s a))) (fun _ => rfl)] at h
  have houter_lb :
      ∑ s : BoolVec k, cw.wOuter s *
        (((1 - cw.lam) / 2) * (IY_k (cw.pOuter s) - blackwellMI ν (cw.pOuter s)) +
         ∑ a : BoolVec k, cw.wInner s a * (blackwellMI ν (cw.pInner s a) - IY_k (cw.pInner s a))) ≤
      concaveEnv (fun q => ((1 - cw.lam) / 2) * (IY_k q - blackwellMI ν q) +
        concaveEnv (fun r => blackwellMI ν r - IY_k r) q) ProbDist.uniform := by
    have hstep1 : ∑ s : BoolVec k, cw.wOuter s *
        (((1 - cw.lam) / 2) * (IY_k (cw.pOuter s) - blackwellMI ν (cw.pOuter s)) +
         ∑ a : BoolVec k, cw.wInner s a * (blackwellMI ν (cw.pInner s a) - IY_k (cw.pInner s a))) ≤
      ∑ s : BoolVec k, cw.wOuter s *
        (((1 - cw.lam) / 2) * (IY_k (cw.pOuter s) - blackwellMI ν (cw.pOuter s)) +
         concaveEnv (fun r => blackwellMI ν r - IY_k r) (cw.pOuter s)) :=
      Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (by linarith [hinner_lb s])
        (Finset.prod_nonneg fun i _ => by cases s i <;> simp <;> linarith [cw.wL_pos, cw.wR_pos])
    have e := Fintype.equivFin (BoolVec k)
    have hstep2 := convexComb_le_concaveEnv hbdd_out ProbDist.uniform
      (fun j => cw.wOuter (e.symm j)) (fun j => cw.pOuter (e.symm j))
      (fun j => Finset.prod_nonneg fun i _ => by
        cases (e.symm j) i <;> simp <;> linarith [cw.wL_pos, cw.wR_pos])
      (by rw [Fintype.sum_equiv e.symm (fun j => cw.wOuter (e.symm j)) (fun s => cw.wOuter s) (fun _ => rfl)]; exact cw.wOuter_sum k)
      (fun x => by rw [Fintype.sum_equiv e.symm (fun j => cw.wOuter (e.symm j) * (cw.pOuter (e.symm j)).pmf x)
        (fun s => cw.wOuter s * (cw.pOuter s).pmf x) (fun _ => rfl)]; exact cw.pOuter_mean x)
    rw [Fintype.sum_equiv e.symm
      (fun j => cw.wOuter (e.symm j) * (((1 - cw.lam) / 2) * (IY_k (cw.pOuter (e.symm j)) - blackwellMI ν (cw.pOuter (e.symm j))) +
        concaveEnv (fun r => blackwellMI ν r - IY_k r) (cw.pOuter (e.symm j))))
      (fun s => cw.wOuter s * (((1 - cw.lam) / 2) * (IY_k (cw.pOuter s) - blackwellMI ν (cw.pOuter s)) +
        concaveEnv (fun r => blackwellMI ν r - IY_k r) (cw.pOuter s))) (fun _ => rfl)] at hstep2
    exact le_trans hstep1 hstep2
  have hb_lb :
      ∑ b : BoolVec k, cw.wB b *
        (((1 - cw.lam) / 2) * blackwellMI νK (cw.pB b) -
         ((1 + cw.lam) / 2) * blackwellMI ν (cw.pB b)) ≤
      concaveEnv (fun q => ((1 - cw.lam) / 2) * blackwellMI νK q -
        ((1 + cw.lam) / 2) * blackwellMI ν q) ProbDist.uniform := by
    have e := Fintype.equivFin (BoolVec k)
    have h := convexComb_le_concaveEnv hbdd_b ProbDist.uniform
      (fun j => cw.wB (e.symm j)) (fun j => cw.pB (e.symm j))
      (fun j => Finset.prod_nonneg fun i _ => by
        cases (e.symm j) i <;> simp <;> linarith [cw.uB1_mem.1, cw.uB1_mem.2])
      (by rw [Fintype.sum_equiv e.symm (fun j => cw.wB (e.symm j)) (fun b => cw.wB b) (fun _ => rfl)]; exact cw.wB_sum k)
      (fun x => by rw [Fintype.sum_equiv e.symm (fun j => cw.wB (e.symm j) * (cw.pB (e.symm j)).pmf x)
        (fun b => cw.wB b * (cw.pB b).pmf x) (fun _ => rfl)]; exact cw.pB_mean x)
    rwa [Fintype.sum_equiv e.symm
      (fun j => cw.wB (e.symm j) * (((1 - cw.lam) / 2) * blackwellMI νK (cw.pB (e.symm j)) -
        ((1 + cw.lam) / 2) * blackwellMI ν (cw.pB (e.symm j))))
      (fun b => cw.wB b * (((1 - cw.lam) / 2) * blackwellMI νK (cw.pB b) -
        ((1 + cw.lam) / 2) * blackwellMI ν (cw.pB b))) (fun _ => rfl)] at h
  -- Evaluate the IY_k sums
  have hIY_unif : IY_k ProbDist.uniform = (k : ℝ) * IY1 (1 / 2) := by
    have hu : (ProbDist.uniform : ProbDist (BoolVec k)) =
        prodBern (fun _ => (1 / 2 : ℝ)) (fun _ => by norm_num) (fun _ => by norm_num) := by
      refine probDist_eq_of_pmf_eq fun x => ?_
      unfold ProbDist.uniform prodBern; dsimp only
      have hhalf : ∀ i : Fin k, (if x i then (1 / 2 : ℝ) else 1 - 1 / 2) = 1 / 2 := fun i => by
        cases x i <;> norm_num
      simp_rw [hhalf, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      change 1 / ((Fintype.card (Fin k → Bool) : ℕ) : ℝ) = _
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat, one_div_pow]
    rw [hu, hIY_prod]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hIY_outer : ∑ s : BoolVec k, cw.wOuter s * IY_k (cw.pOuter s) =
      (k : ℝ) * (cw.wL * IY1 cw.xL + cw.wR * IY1 cw.xR) := by
    simp_rw [ChordWitness.pOuter, hIY_prod, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hcoord : ∀ i : Fin k,
        (∑ s : BoolVec k, cw.wOuter s * IY1 (if s i then cw.xR else cw.xL)) =
        cw.wL * IY1 cw.xL + cw.wR * IY1 cw.xR := by
      intro i
      let f : Fin k → Bool → ℝ := fun j b =>
        if j = i then (if b then cw.wR else cw.wL) * IY1 (if b then cw.xR else cw.xL)
        else (if b then cw.wR else cw.wL)
      have hprod : ∀ s : BoolVec k,
          cw.wOuter s * IY1 (if s i then cw.xR else cw.xL) = ∏ j : Fin k, f j (s j) := fun s => by
        unfold ChordWitness.wOuter
        rw [← Finset.mul_prod_erase Finset.univ (fun j => f j (s j)) (Finset.mem_univ i),
            ← Finset.mul_prod_erase Finset.univ (fun j => if s j then cw.wR else cw.wL) (Finset.mem_univ i)]
        have h1 : f i (s i) = (if s i then cw.wR else cw.wL) * IY1 (if s i then cw.xR else cw.xL) := by simp [f]
        have h2 : ∏ j ∈ Finset.univ.erase i, f j (s j) =
            ∏ j ∈ Finset.univ.erase i, if s j then cw.wR else cw.wL :=
          Finset.prod_congr rfl fun j hj => by simp [f, Finset.ne_of_mem_erase hj]
        rw [h1, h2]; ring
      simp_rw [hprod]
      change ∑ s : Fin k → Bool, ∏ j : Fin k, f j (s j) = _
      rw [← Fintype.prod_sum, ← Finset.mul_prod_erase Finset.univ (fun j => ∑ b : Bool, f j b) (Finset.mem_univ i)]
      have hfi : ∑ b : Bool, f i b = cw.wL * IY1 cw.xL + cw.wR * IY1 cw.xR := by
        simp only [Fintype.sum_bool, f, ↓reduceIte, Bool.false_eq_true, ite_true, ite_false]; ring
      have hfj : ∏ j ∈ Finset.univ.erase i, (∑ b : Bool, f j b) = 1 :=
        Finset.prod_eq_one fun j hj => by
          simp only [Fintype.sum_bool, f, Finset.ne_of_mem_erase hj, ↓reduceIte, Bool.false_eq_true, ite_true, ite_false, ChordWitness.wR]; ring
      rw [hfi, hfj, mul_one]
    simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hIY_inner : ∑ s : BoolVec k, cw.wOuter s * ∑ a : BoolVec k, cw.wInner s a * IY_k (cw.pInner s a) =
      (k : ℝ) * (cw.wL * cw.uL1 * IY1 cw.rL + cw.wR * IY1 cw.xR) := by
    have hinner_s : ∀ s : BoolVec k,
        ∑ a : BoolVec k, cw.wInner s a * IY_k (cw.pInner s a) =
        ∑ i : Fin k, if s i then IY1 cw.xR else cw.uL1 * IY1 cw.rL := by
      intro s
      simp_rw [ChordWitness.pInner, hIY_prod, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      let f : Fin k → Bool → ℝ := fun j b =>
        if j = i then
          (if s i then (if b then 1 else 0) else (if b then cw.uL1 else 1 - cw.uL1)) *
            IY1 (if s i then cw.xR else if b then cw.rL else 0)
        else (if s j then (if b then 1 else 0) else (if b then cw.uL1 else 1 - cw.uL1))
      have hprod : ∀ a : BoolVec k,
          cw.wInner s a * IY1 (if s i then cw.xR else if a i then cw.rL else 0) =
          ∏ j : Fin k, f j (a j) := fun a => by
        unfold ChordWitness.wInner
        rw [← Finset.mul_prod_erase Finset.univ (fun j => f j (a j)) (Finset.mem_univ i),
            ← Finset.mul_prod_erase Finset.univ (fun j => if s j then (if a j then 1 else 0) else (if a j then cw.uL1 else 1 - cw.uL1)) (Finset.mem_univ i)]
        have h1 : f i (a i) = (if s i then (if a i then 1 else 0) else (if a i then cw.uL1 else 1 - cw.uL1)) *
            IY1 (if s i then cw.xR else if a i then cw.rL else 0) := by simp [f]
        have h2 : ∏ j ∈ Finset.univ.erase i, f j (a j) =
            ∏ j ∈ Finset.univ.erase i, (if s j then (if a j then 1 else 0) else (if a j then cw.uL1 else 1 - cw.uL1)) :=
          Finset.prod_congr rfl fun j hj => by simp [f, Finset.ne_of_mem_erase hj]
        rw [h1, h2]; ring
      simp_rw [hprod]
      change ∑ a : Fin k → Bool, ∏ j : Fin k, f j (a j) = _
      rw [← Fintype.prod_sum, ← Finset.mul_prod_erase Finset.univ (fun j => ∑ b : Bool, f j b) (Finset.mem_univ i)]
      have hfi : ∑ b : Bool, f i b = if s i then IY1 cw.xR else cw.uL1 * IY1 cw.rL := by
        cases h : s i <;> simp [h, Fintype.sum_bool, f, hIY1_zero]
      have hfj : ∏ j ∈ Finset.univ.erase i, (∑ b : Bool, f j b) = 1 :=
        Finset.prod_eq_one fun j hj => by
          cases s j <;> simp [Fintype.sum_bool, f, Finset.ne_of_mem_erase hj]
      rw [hfi, hfj, mul_one]
    simp_rw [hinner_s, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hcoord : ∀ i : Fin k,
        (∑ s : BoolVec k, cw.wOuter s * (if s i then IY1 cw.xR else cw.uL1 * IY1 cw.rL)) =
        cw.wL * cw.uL1 * IY1 cw.rL + cw.wR * IY1 cw.xR := by
      intro i
      let f : Fin k → Bool → ℝ := fun j b =>
        if j = i then (if b then cw.wR else cw.wL) * (if b then IY1 cw.xR else cw.uL1 * IY1 cw.rL)
        else (if b then cw.wR else cw.wL)
      have hprod : ∀ s : BoolVec k,
          cw.wOuter s * (if s i then IY1 cw.xR else cw.uL1 * IY1 cw.rL) = ∏ j : Fin k, f j (s j) := fun s => by
        unfold ChordWitness.wOuter
        rw [← Finset.mul_prod_erase Finset.univ (fun j => f j (s j)) (Finset.mem_univ i),
            ← Finset.mul_prod_erase Finset.univ (fun j => if s j then cw.wR else cw.wL) (Finset.mem_univ i)]
        have h1 : f i (s i) = (if s i then cw.wR else cw.wL) * (if s i then IY1 cw.xR else cw.uL1 * IY1 cw.rL) := by simp [f]
        have h2 : ∏ j ∈ Finset.univ.erase i, f j (s j) =
            ∏ j ∈ Finset.univ.erase i, if s j then cw.wR else cw.wL :=
          Finset.prod_congr rfl fun j hj => by simp [f, Finset.ne_of_mem_erase hj]
        rw [h1, h2]; ring
      simp_rw [hprod]
      change ∑ s : Fin k → Bool, ∏ j : Fin k, f j (s j) = _
      rw [← Fintype.prod_sum, ← Finset.mul_prod_erase Finset.univ (fun j => ∑ b : Bool, f j b) (Finset.mem_univ i)]
      have hfi : ∑ b : Bool, f i b = cw.wL * cw.uL1 * IY1 cw.rL + cw.wR * IY1 cw.xR := by
        simp only [Fintype.sum_bool, f, ↓reduceIte, Bool.false_eq_true, ite_true, ite_false]; ring
      have hfj : ∏ j ∈ Finset.univ.erase i, (∑ b : Bool, f j b) = 1 :=
        Finset.prod_eq_one fun j hj => by
          simp only [Fintype.sum_bool, f, Finset.ne_of_mem_erase hj, ↓reduceIte, Bool.false_eq_true, ite_true, ite_false, ChordWitness.wR]; ring
      rw [hfi, hfj, mul_one]
    simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- Evaluate the integral of ell_k against ν
  have hell_int : ∫ θ, cw.ell_k k θ ∂ν.measure =
      -(1 - cw.lam) * (∑ s : BoolVec k, cw.wOuter s * blackwellMI ν (cw.pOuter s)) +
      2 * (∑ s : BoolVec k, cw.wOuter s * ∑ a : BoolVec k, cw.wInner s a * blackwellMI ν (cw.pInner s a)) +
      (1 - cw.lam) * (∑ b : BoolVec k, cw.wB b * blackwellMI νK (cw.pB b)) -
      (1 + cw.lam) * (∑ b : BoolVec k, cw.wB b * blackwellMI ν (cw.pB b)) := by
    unfold ChordWitness.ell_k
    have h1 := cw.ell_k_term1_integrable ν
    have h2 := cw.ell_k_term2_integrable ν
    have h3 := cw.ell_k_term3_integrable ν
    have h4 := cw.ell_k_term4_integrable ν
    have h12 : Integrable (fun θ => -(1 - cw.lam) * (∑ s : BoolVec k, cw.wOuter s * phi_k k θ (cw.pOuter s)) +
        2 * (∑ s : BoolVec k, cw.wOuter s * ∑ a : BoolVec k, cw.wInner s a * phi_k k θ (cw.pInner s a))) ν.measure := h1.add h2
    have h123 : Integrable (fun θ => -(1 - cw.lam) * (∑ s : BoolVec k, cw.wOuter s * phi_k k θ (cw.pOuter s)) +
        2 * (∑ s : BoolVec k, cw.wOuter s * ∑ a : BoolVec k, cw.wInner s a * phi_k k θ (cw.pInner s a)) +
        (1 - cw.lam) * (∑ b : BoolVec k, cw.wB b * phi_k k θ ((cw.pB b).map (tauBoolVecEquiv k).symm))) ν.measure := h12.add h3
    rw [integral_sub h123 h4, integral_add h12 h3, integral_add h1 h2,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_finset_sum' _ fun s _ => (phi_k_integrable ν _).const_mul _,
      integral_finset_sum' _ fun s _ => (integrable_finset_sum' _ fun a _ => (phi_k_integrable ν _).const_mul _).const_mul _,
      integral_finset_sum' _ fun b _ => (phi_k_integrable ν _).const_mul _,
      integral_finset_sum' _ fun b _ => (phi_k_integrable ν _).const_mul _]
    simp_rw [integral_const_mul,
      integral_finset_sum' _ fun a _ => (phi_k_integrable ν _).const_mul _,
      integral_const_mul, hmirror_K]
    rfl
  -- Combine everything
  have hF_lb : (k : ℝ) * cw.C0 IY1 + ∫ θ, cw.ell_k k θ ∂ν.measure ≤
      funcFGKlam IY_k IZ_k cw.lam ν νK ProbDist.uniform := by
    unfold funcFGKlam
    dsimp only
    rw [hIZ_unif, hleg_eq, hbleg_eq]
    have hcomb1 : ∑ s : BoolVec k, cw.wOuter s *
        (((1 - cw.lam) / 2) * (IY_k (cw.pOuter s) - blackwellMI ν (cw.pOuter s)) +
         ∑ a : BoolVec k, cw.wInner s a * (blackwellMI ν (cw.pInner s a) - IY_k (cw.pInner s a))) =
      ((1 - cw.lam) / 2) * (∑ s : BoolVec k, cw.wOuter s * IY_k (cw.pOuter s)) -
      ((1 - cw.lam) / 2) * (∑ s : BoolVec k, cw.wOuter s * blackwellMI ν (cw.pOuter s)) +
      (∑ s : BoolVec k, cw.wOuter s * ∑ a : BoolVec k, cw.wInner s a * blackwellMI ν (cw.pInner s a)) -
      (∑ s : BoolVec k, cw.wOuter s * ∑ a : BoolVec k, cw.wInner s a * IY_k (cw.pInner s a)) := by
      simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_sub, Finset.sum_sub_distrib]
      have hswap : ∀ s : BoolVec k, cw.wOuter s * ((1 - cw.lam) / 2 * IY_k (cw.pOuter s)) =
          (1 - cw.lam) / 2 * (cw.wOuter s * IY_k (cw.pOuter s)) := fun s => by ring
      have hswap2 : ∀ s : BoolVec k, cw.wOuter s * ((1 - cw.lam) / 2 * blackwellMI ν (cw.pOuter s)) =
          (1 - cw.lam) / 2 * (cw.wOuter s * blackwellMI ν (cw.pOuter s)) := fun s => by ring
      simp_rw [hswap, hswap2]
      rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
    have hcomb2 : ∑ b : BoolVec k, cw.wB b *
        (((1 - cw.lam) / 2) * blackwellMI νK (cw.pB b) -
         ((1 + cw.lam) / 2) * blackwellMI ν (cw.pB b)) =
      ((1 - cw.lam) / 2) * (∑ b : BoolVec k, cw.wB b * blackwellMI νK (cw.pB b)) -
      ((1 + cw.lam) / 2) * (∑ b : BoolVec k, cw.wB b * blackwellMI ν (cw.pB b)) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      have h1 : ∀ b : BoolVec k, cw.wB b * ((1 - cw.lam) / 2 * blackwellMI νK (cw.pB b)) =
          (1 - cw.lam) / 2 * (cw.wB b * blackwellMI νK (cw.pB b)) := fun b => by ring
      have h2 : ∀ b : BoolVec k, cw.wB b * ((1 + cw.lam) / 2 * blackwellMI ν (cw.pB b)) =
          (1 + cw.lam) / 2 * (cw.wB b * blackwellMI ν (cw.pB b)) := fun b => by ring
      simp_rw [h1, h2, ← Finset.mul_sum]
    rw [hcomb1] at houter_lb
    rw [hcomb2] at hb_lb
    rw [hIY_unif, hell_int]
    rw [hIY_outer, hIY_inner] at houter_lb
    unfold ChordWitness.C0
    linarith
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hdiv := mul_le_mul_of_nonneg_left hF_lb (inv_nonneg.mpr hkpos.le)
  have hlhs : (k : ℝ)⁻¹ * ((k : ℝ) * cw.C0 IY1 + ∫ θ, cw.ell_k k θ ∂ν.measure) =
      cw.C0 IY1 + (k : ℝ)⁻¹ * ∫ θ, cw.ell_k k θ ∂ν.measure := by
    field_simp [hkpos.ne']
  linarith

/-- **Theorem 1(c), exact product-atom identity (`eq:ellk_prod`):**
For the actual chord-induced `k`-letter kernel `cw.ell_k k`, on every product atom
`θ = θ^{(1)} ⊗ ... ⊗ θ^{(k)}`,
`ell_k (prodAtom θ) = 2^{-(k-1)} ∑_{i=1}^k ell_1(θ^{(i)}_0, θ^{(i)}_1)`. -/
theorem ChordWitness.ell_k_prodAtom {k : ℕ} (cw : ChordWitness)
    (θ : Fin k → Bool → ℝ) (hθ0 : ∀ i b, 0 ≤ θ i b) (hθ1 : ∀ i, θ i false + θ i true = 1) :
    cw.ell_k k (prodAtom θ) =
      ((2 : ℝ) ^ (k - 1))⁻¹ * ∑ i : Fin k, cw.ell1 (θ i false) (θ i true) := by
  have hphi_zero : ∀ a b : ℝ, phi_1 a b 0 = 0 := fun a b => by unfold phi_1; ring
  have hphi_one : ∀ a b : ℝ, phi_1 a b 1 = 0 := fun a b => by unfold phi_1; ring
  -- Helper: expectation of phi_k(prodAtom θ, prodBern t) over independent Bernoulli-indexed choices
  have hE_prod : ∀ (wF wT tF tT : ℝ)
      (_ : wF + wT = 1) (_ : wF * tF + wT * tT = 1 / 2)
      (htF0 : 0 ≤ tF) (htF1 : tF ≤ 1) (htT0 : 0 ≤ tT) (htT1 : tT ≤ 1),
      (∑ s : BoolVec k, (∏ j : Fin k, if s j then wT else wF) *
        phi_k k (prodAtom θ) (prodBern (fun j => if s j then tT else tF)
          (fun j => by cases s j <;> simp [htF0, htT0])
          (fun j => by cases s j <;> simp [htF1, htT1]))) =
      ((2 : ℝ) ^ (k - 1))⁻¹ * ∑ i : Fin k,
        (wF * phi_1 (θ i false) (θ i true) tF + wT * phi_1 (θ i false) (θ i true) tT) := by
    intro wF wT tF tT hws hwm htF0 htF1 htT0 htT1
    simp_rw [phi_k_prodAtom θ hθ0 hθ1, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    let f : Fin k → Bool → ℝ := fun j b =>
      if j = i then (if b then wT else wF) * phi_1 (θ i false) (θ i true) (if b then tT else tF)
      else (if b then wT else wF) * ((1 - (if b then tT else tF)) * θ j false + (if b then tT else tF) * θ j true)
    have hprod : ∀ s : BoolVec k,
        (∏ j : Fin k, if s j then wT else wF) *
          ((∏ j ∈ Finset.univ.erase i,
              ((1 - (if s j then tT else tF)) * θ j false + (if s j then tT else tF) * θ j true)) *
            phi_1 (θ i false) (θ i true) (if s i then tT else tF)) =
        ∏ j : Fin k, f j (s j) := fun s => by
      rw [← Finset.mul_prod_erase Finset.univ (fun j => f j (s j)) (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ (fun j => if s j then wT else wF) (Finset.mem_univ i)]
      have h1 : f i (s i) = (if s i then wT else wF) * phi_1 (θ i false) (θ i true) (if s i then tT else tF) := by
        simp [f]
      have h2 : ∏ j ∈ Finset.univ.erase i, f j (s j) =
          (∏ j ∈ Finset.univ.erase i, if s j then wT else wF) *
          (∏ j ∈ Finset.univ.erase i,
            ((1 - (if s j then tT else tF)) * θ j false + (if s j then tT else tF) * θ j true)) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j hj => by simp [f, Finset.ne_of_mem_erase hj]
      rw [h1, h2]; ring
    simp_rw [hprod]
    change ∑ s : Fin k → Bool, ∏ j : Fin k, f j (s j) = _
    rw [← Fintype.prod_sum, ← Finset.mul_prod_erase Finset.univ (fun j => ∑ b : Bool, f j b) (Finset.mem_univ i)]
    have hfi : ∑ b : Bool, f i b = wF * phi_1 (θ i false) (θ i true) tF + wT * phi_1 (θ i false) (θ i true) tT := by
      simp only [Fintype.sum_bool, f, ↓reduceIte, Bool.false_eq_true, ite_true, ite_false]; ring
    have hfj : ∀ j ∈ Finset.univ.erase i, ∑ b : Bool, f j b = 1 / 2 := fun j hj => by
      simp only [Fintype.sum_bool, f, Finset.ne_of_mem_erase hj, ↓reduceIte, Bool.false_eq_true, ite_true, ite_false]
      have := hθ1 j
      linear_combination (1 / 2) * this + (θ j true - θ j false) * hwm + θ j false * hws
    rw [hfi, Finset.prod_congr rfl hfj, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin, one_div, inv_pow, mul_comm]
  -- Apply hE_prod to Term 1 (pOuter), Term 3 (pB.map τ), Term 4 (pB)
  have hT1 : ∑ s : BoolVec k, cw.wOuter s * phi_k k (prodAtom θ) (cw.pOuter s) =
      ((2 : ℝ) ^ (k - 1))⁻¹ * ∑ i : Fin k,
        (cw.wL * phi_1 (θ i false) (θ i true) cw.xL + cw.wR * phi_1 (θ i false) (θ i true) cw.xR) :=
    hE_prod cw.wL cw.wR cw.xL cw.xR (by unfold ChordWitness.wR; ring) cw.w_mean
      cw.hxL0.le (by linarith [cw.hxL_lt]) (by linarith [cw.hxL0, cw.hxL_lt, cw.hrL_gt, cw.hrL_lt]) cw.hxR_lt.le
  have hT4 : ∑ b : BoolVec k, cw.wB b * phi_k k (prodAtom θ) (cw.pB b) =
      ((2 : ℝ) ^ (k - 1))⁻¹ * ∑ i : Fin k, (cw.uB1 * phi_1 (θ i false) (θ i true) cw.bR) := by
    have h := hE_prod (1 - cw.uB1) cw.uB1 0 cw.bR (by ring)
      (by unfold ChordWitness.uB1; field_simp [show cw.bR ≠ 0 by linarith [cw.hbR_gt]]; ring)
      le_rfl zero_le_one (by linarith [cw.hbR_gt]) cw.hbR_lt.le
    simp only [hphi_zero, mul_zero, zero_add] at h
    exact h
  have hT3 : ∑ b : BoolVec k, cw.wB b * phi_k k (prodAtom θ) ((cw.pB b).map (tauBoolVecEquiv k).symm) =
      ((2 : ℝ) ^ (k - 1))⁻¹ * ∑ i : Fin k, (cw.uB1 * phi_1 (θ i false) (θ i true) (1 - cw.bR)) := by
    have hmap_pB : ∀ b : BoolVec k,
        (cw.pB b).map (tauBoolVecEquiv k).symm =
        prodBern (fun j => if b j then 1 - cw.bR else 1)
          (fun j => by cases b j <;> simp <;> linarith [cw.hbR_lt])
          (fun j => by cases b j <;> simp <;> linarith [cw.hbR_gt]) := fun b => by
      classical
      refine probDist_eq_of_pmf_eq fun x => ?_
      unfold ProbDist.map ChordWitness.pB prodBern; dsimp only
      rw [Finset.sum_eq_single (tauBoolVecEquiv k x)]
      · rw [if_pos ((tauBoolVecEquiv k).symm_apply_apply x)]
        simp only [tauBoolVecEquiv, Equiv.coe_fn_mk]
        refine Finset.prod_congr rfl fun j _ => ?_
        have hbool : ∀ (bb xx : Bool),
            (if (!xx) = true then if bb = true then cw.bR else 0 else 1 - if bb = true then cw.bR else 0) =
            if xx = true then if bb = true then 1 - cw.bR else 1 else 1 - if bb = true then 1 - cw.bR else 1 := by
          intro bb xx; cases bb <;> cases xx <;> simp
        exact hbool (b j) (x j)
      · intro y _ hy; rw [ite_eq_right]; intro heq
        exact hy ((tauBoolVecEquiv k).symm.injective (by simpa [tauBoolVecEquiv] using heq))
      · intro h'; exact absurd (Finset.mem_univ _) h'
    simp_rw [hmap_pB]
    have h := hE_prod (1 - cw.uB1) cw.uB1 1 (1 - cw.bR) (by ring)
      (by unfold ChordWitness.uB1; field_simp [show cw.bR ≠ 0 by linarith [cw.hbR_gt]]; ring)
      zero_le_one le_rfl (by linarith [cw.hbR_lt]) (by linarith [cw.hbR_gt])
    simpa [ChordWitness.wB, hphi_one] using h
  -- Term 2 (nested sum over s and a): for each coordinate, the joint (s_i, a_i) distribution
  -- puts mass wR on xR, wL * uL1 on rL, wL * (1 - uL1) on 0, with mean 1/2!
  have hT2 : ∑ s : BoolVec k, cw.wOuter s *
        ∑ a : BoolVec k, cw.wInner s a * phi_k k (prodAtom θ) (cw.pInner s a) =
      ((2 : ℝ) ^ (k - 1))⁻¹ * ∑ i : Fin k,
        (cw.wL * cw.uL1 * phi_1 (θ i false) (θ i true) cw.rL + cw.wR * phi_1 (θ i false) (θ i true) cw.xR) := by
    simp_rw [ChordWitness.pInner, phi_k_prodAtom θ hθ0 hθ1, Finset.mul_sum]
    have hswap : ∀ s : BoolVec k,
        (∑ a : BoolVec k, ∑ i : Fin k, cw.wOuter s * (cw.wInner s a *
          ((∏ j ∈ Finset.univ.erase i,
              ((1 - (if s j then cw.xR else if a j then cw.rL else 0)) * θ j false +
               (if s j then cw.xR else if a j then cw.rL else 0) * θ j true)) *
            phi_1 (θ i false) (θ i true) (if s i then cw.xR else if a i then cw.rL else 0)))) =
        ∑ i : Fin k, ∑ a : BoolVec k, cw.wOuter s * (cw.wInner s a *
          ((∏ j ∈ Finset.univ.erase i,
              ((1 - (if s j then cw.xR else if a j then cw.rL else 0)) * θ j false +
               (if s j then cw.xR else if a j then cw.rL else 0) * θ j true)) *
            phi_1 (θ i false) (θ i true) (if s i then cw.xR else if a i then cw.rL else 0))) :=
      fun s => Finset.sum_comm
    simp_rw [hswap]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    -- Pair (s, a) into a single product over Fin k of (Bool × Bool)
    let ePair : (BoolVec k × BoolVec k) ≃ (Fin k → Bool × Bool) :=
      { toFun := fun sa j => (sa.1 j, sa.2 j)
        invFun := fun f => (fun j => (f j).1, fun j => (f j).2)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl }
    rw [← Fintype.sum_prod_type']
    let f : Fin k → (Bool × Bool) → ℝ := fun j p =>
      let wj := (if p.1 then cw.wR else cw.wL) *
        (if p.1 then (if p.2 then 1 else 0) else (if p.2 then cw.uL1 else 1 - cw.uL1))
      let tj := if p.1 then cw.xR else if p.2 then cw.rL else 0
      if j = i then wj * phi_1 (θ i false) (θ i true) tj
      else wj * ((1 - tj) * θ j false + tj * θ j true)
    have hprod : ∀ sa : BoolVec k × BoolVec k,
        cw.wOuter sa.1 * (cw.wInner sa.1 sa.2 *
          ((∏ j ∈ Finset.univ.erase i,
              ((1 - (if sa.1 j then cw.xR else if sa.2 j then cw.rL else 0)) * θ j false +
               (if sa.1 j then cw.xR else if sa.2 j then cw.rL else 0) * θ j true)) *
            phi_1 (θ i false) (θ i true) (if sa.1 i then cw.xR else if sa.2 i then cw.rL else 0))) =
        ∏ j : Fin k, f j (ePair sa j) := fun sa => by
      unfold ChordWitness.wOuter ChordWitness.wInner
      rw [← Finset.mul_prod_erase Finset.univ (fun j => f j (ePair sa j)) (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ (fun j => if sa.1 j then cw.wR else cw.wL) (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ (fun j => if sa.1 j then (if sa.2 j then 1 else 0) else (if sa.2 j then cw.uL1 else 1 - cw.uL1)) (Finset.mem_univ i)]
      have h1 : f i (ePair sa i) =
          ((if sa.1 i then cw.wR else cw.wL) *
            (if sa.1 i then (if sa.2 i then 1 else 0) else (if sa.2 i then cw.uL1 else 1 - cw.uL1))) *
          phi_1 (θ i false) (θ i true) (if sa.1 i then cw.xR else if sa.2 i then cw.rL else 0) := by
        simp [f, ePair]
      have h2 : ∏ j ∈ Finset.univ.erase i, f j (ePair sa j) =
          (∏ j ∈ Finset.univ.erase i, if sa.1 j then cw.wR else cw.wL) *
          (∏ j ∈ Finset.univ.erase i, if sa.1 j then (if sa.2 j then 1 else 0) else (if sa.2 j then cw.uL1 else 1 - cw.uL1)) *
          (∏ j ∈ Finset.univ.erase i,
            ((1 - (if sa.1 j then cw.xR else if sa.2 j then cw.rL else 0)) * θ j false +
             (if sa.1 j then cw.xR else if sa.2 j then cw.rL else 0) * θ j true)) := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j hj => by simp [f, ePair, Finset.ne_of_mem_erase hj]
      rw [h1, h2]; ring
    simp_rw [hprod]
    rw [Fintype.sum_equiv ePair (fun sa => ∏ j, f j (ePair sa j)) (fun g => ∏ j, f j (g j)) (fun _ => rfl)]
    rw [← Fintype.prod_sum, ← Finset.mul_prod_erase Finset.univ (fun j => ∑ p : Bool × Bool, f j p) (Finset.mem_univ i)]
    have hfi : ∑ p : Bool × Bool, f i p =
        cw.wL * cw.uL1 * phi_1 (θ i false) (θ i true) cw.rL + cw.wR * phi_1 (θ i false) (θ i true) cw.xR := by
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, f, ↓reduceIte, Bool.false_eq_true, ite_true, ite_false, hphi_zero]
      ring
    have huL : cw.uL1 * cw.rL = cw.xL := div_mul_cancel₀ _ (by linarith [cw.hrL_gt])
    have hfj : ∀ j ∈ Finset.univ.erase i, ∑ p : Bool × Bool, f j p = 1 / 2 := fun j hj => by
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, f, Finset.ne_of_mem_erase hj, ↓reduceIte, Bool.false_eq_true, ite_true, ite_false]
      have h1 := hθ1 j
      have h2 := cw.w_mean
      have h3 : cw.wL + cw.wR = 1 := by unfold ChordWitness.wR; ring
      linear_combination (1 / 2) * h1 + (θ j true - θ j false) * h2 + θ j false * h3 +
        cw.wL * (θ j true - θ j false) * huL
    rw [hfi, Finset.prod_congr rfl hfj, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin, one_div, inv_pow, mul_comm]
  unfold ChordWitness.ell_k ChordWitness.ell1
  rw [hT1, hT2, hT3, hT4]
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc]
  have h1 : ∀ a b : ℝ, a * ((2 : ℝ) ^ (k - 1))⁻¹ * b = ((2 : ℝ) ^ (k - 1))⁻¹ * (a * b) := fun a b => by ring
  rw [h1, h1, h1, h1, ← mul_add, ← mul_add, ← mul_sub]
  congr 1
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- The single-auxiliary kernel is the complement average of the mirror kernel at zero weight. -/
noncomputable def ChordWitness.ell_kJ (cw : ChordWitness) (k : ℕ) (θ : BoolVec k → ℝ) : ℝ :=
  (cw.ell_k k θ + cw.ell_k k (θ ∘ (tauBoolVecEquiv k).symm)) / 2

/-- The one-letter single-auxiliary kernel in the printed minorant. -/
noncomputable def ChordWitness.ell1J (cw : ChordWitness) (θ0 θ1 : ℝ) : ℝ :=
  (cw.ell1 θ0 θ1 + cw.ell1 θ1 θ0) / 2

private lemma phi_1_complement (θ0 θ1 t : ℝ) :
    phi_1 θ0 θ1 (1 - t) = phi_1 θ1 θ0 t := by
  unfold phi_1
  dsimp only
  rw [show (1 - (1 - t)) * θ0 + (1 - t) * θ1 = (1 - t) * θ1 + t * θ0 by ring]
  ring

/-- The extra mirror chord cancels in the single-auxiliary kernel at zero weight. -/
theorem ChordWitness.ell1J_eq {cw : ChordWitness} (hlam : cw.lam = 0) (θ0 θ1 : ℝ) :
    cw.ell1J θ0 θ1 =
      (-cw.wL * (phi_1 θ0 θ1 cw.xL + phi_1 θ1 θ0 cw.xL) +
        2 * cw.wL * cw.uL1 * (phi_1 θ0 θ1 cw.rL + phi_1 θ1 θ0 cw.rL) +
        cw.wR * (phi_1 θ0 θ1 cw.xR + phi_1 θ1 θ0 cw.xR)) / 2 := by
  unfold ChordWitness.ell1J ChordWitness.ell1
  rw [hlam, phi_1_complement, phi_1_complement]
  ring

private lemma ChordWitness.ell_k_flip_integrable {k : ℕ}
    (cw : ChordWitness) (ν : BlackwellMeasure k) :
    Integrable (fun θ => cw.ell_k k (θ ∘ (tauBoolVecEquiv k).symm)) ν.measure :=
  (cw.ell_k_integrable (ν.reindex (tauBoolVecEquiv k))).comp_measurable
    (Measurable.of_eval fun x => measurable_pi_apply ((tauBoolVecEquiv k).symm x))

private lemma ChordWitness.ell_kJ_integrable {k : ℕ}
    (cw : ChordWitness) (ν : BlackwellMeasure k) : Integrable (cw.ell_kJ k) ν.measure :=
  ((cw.ell_k_integrable ν).add (cw.ell_k_flip_integrable ν)).div_const 2

private lemma ChordWitness.integral_ell_kJ {k : ℕ} (cw : ChordWitness) (ν : BlackwellMeasure k) :
    (∫ θ, cw.ell_kJ k θ ∂ν.measure) =
      ∫ θ, cw.ell_k k θ ∂(BlackwellMeasure.mix (1 / 2) (by norm_num) (by norm_num)
        ν (ν.reindex (tauBoolVecEquiv k))).measure := by
  have hmap : (∫ θ, cw.ell_k k θ ∂(ν.reindex (tauBoolVecEquiv k)).measure) =
      ∫ θ, cw.ell_k k (θ ∘ (tauBoolVecEquiv k).symm) ∂ν.measure := by
    exact integral_map
      (Measurable.of_eval (fun x => measurable_pi_apply ((tauBoolVecEquiv k).symm x))).aemeasurable
      (cw.ell_k_integrable (ν.reindex (tauBoolVecEquiv k))).aestronglyMeasurable
  unfold ChordWitness.ell_kJ BlackwellMeasure.mix
  dsimp only
  rw [integral_div, integral_add (cw.ell_k_integrable ν) (cw.ell_k_flip_integrable ν),
    integral_add_measure ((cw.ell_k_integrable ν).smul_measure ENNReal.ofReal_ne_top)
      ((cw.ell_k_integrable (ν.reindex (tauBoolVecEquiv k))).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num),
    smul_eq_mul, smul_eq_mul, hmap]
  ring

/-- Theorem 1(c), the single-auxiliary form of the tensor-product chord minorant. -/
theorem kLetter_chord_minorant_FJ {k : ℕ} (hk : 1 ≤ k) (cw : ChordWitness)
    (hlam : cw.lam = 0) (IY1 : ℝ → ℝ) (hIY1_zero : IY1 0 = 0)
    (IY_k IZ_k : ProbDist (BoolVec k) → ℝ)
    (hIY_ab : BddAbove (Set.range IY_k)) (hIY_bl : BddBelow (Set.range IY_k))
    (hIZ_ab : BddAbove (Set.range IZ_k)) (hIZ_bl : BddBelow (Set.range IZ_k))
    (hIY_prod : ∀ (t : Fin k → ℝ) (ht0 : ∀ i, 0 ≤ t i) (ht1 : ∀ i, t i ≤ 1),
      IY_k (prodBern t ht0 ht1) = ∑ i : Fin k, IY1 (t i))
    (hskewY : ∀ p, IY_k (p.map (tauBoolVecEquiv k).symm) = IZ_k p)
    (hskewZ : ∀ p, IZ_k (p.map (tauBoolVecEquiv k).symm) = IY_k p)
    (ν : BlackwellMeasure k) :
    cw.C0 IY1 + (k : ℝ)⁻¹ * ∫ θ, cw.ell_kJ k θ ∂ν.measure ≤
      (k : ℝ)⁻¹ * funcFJ IY_k IZ_k ν ProbDist.uniform := by
  let τ := tauBoolVecEquiv k
  let νplus := BlackwellMeasure.mix (1 / 2) (by norm_num) (by norm_num) ν (ν.reindex τ)
  have hplus : ∀ p, blackwellMI (νplus.reindex τ) p = blackwellMI νplus p := by
    intro p
    rw [blackwellMI_reindex]
    simp only [νplus, blackwellMI_mix, blackwellMI_reindex, τ, probDist_map_tau_twice]
    ring
  have hdiag : funcFGKlam IY_k IZ_k cw.lam νplus (νplus.reindex τ) ProbDist.uniform =
      funcFJ IY_k IZ_k νplus ProbDist.uniform := by
    rw [hlam, funcFJ_eq_funcFGKlam_zero]
    unfold funcFGKlam
    simp only [hplus]
  have hinv : funcFJ IY_k IZ_k (ν.reindex τ) ProbDist.uniform =
      funcFJ IY_k IZ_k ν ProbDist.uniform := by
    simp only [funcFJ_eq_funcFGKlam_zero]
    exact (funcFGKlam_reindex_uniform IY_k IZ_k 0 ν ν).2 τ hskewY hskewZ
  have hconv : funcFJ IY_k IZ_k νplus ProbDist.uniform ≤
      funcFJ IY_k IZ_k ν ProbDist.uniform := by
    have h := funcFJ_convex IY_k IZ_k hIY_ab hIY_bl hIZ_ab hIZ_bl
      (α := 1 / 2) (by norm_num) (by norm_num) ν (ν.reindex τ) ProbDist.uniform
    rw [hinv] at h
    change funcFJ IY_k IZ_k νplus ProbDist.uniform ≤ _ at h
    linarith
  have hminorant := kLetter_chord_minorant hk cw IY1 hIY1_zero IY_k IZ_k
    hIY_ab hIY_bl hIZ_ab hIZ_bl hIY_prod hskewY hskewZ νplus
  change _ ≤ (k : ℝ)⁻¹ * funcFGKlam IY_k IZ_k cw.lam νplus (νplus.reindex τ)
    ProbDist.uniform at hminorant
  rw [hdiag] at hminorant
  rw [cw.integral_ell_kJ]
  exact hminorant.trans (mul_le_mul_of_nonneg_left hconv (by positivity))

/-- Theorem 1(c), the exact product-atom identity for the single-auxiliary kernel. -/
theorem ChordWitness.ell_kJ_prodAtom {k : ℕ} (cw : ChordWitness)
    (θ : Fin k → Bool → ℝ) (hθ0 : ∀ i b, 0 ≤ θ i b) (hθ1 : ∀ i, θ i false + θ i true = 1) :
    cw.ell_kJ k (prodAtom θ) =
      ((2 : ℝ) ^ (k - 1))⁻¹ * ∑ i : Fin k, cw.ell1J (θ i false) (θ i true) := by
  let θflip : Fin k → Bool → ℝ := fun i b => θ i (!b)
  have hflip : prodAtom θ ∘ (tauBoolVecEquiv k).symm = prodAtom θflip := rfl
  have hflip_sum : ∀ i, θflip i false + θflip i true = 1 :=
    fun i => (add_comm (θ i true) (θ i false)).trans (hθ1 i)
  rw [ChordWitness.ell_kJ, hflip, cw.ell_k_prodAtom θ hθ0 hθ1,
    cw.ell_k_prodAtom θflip (fun i b => hθ0 i (!b)) hflip_sum]
  simp only [ChordWitness.ell1J, θflip, Bool.not_false, Bool.not_true]
  simp_rw [div_eq_mul_inv, add_mul, Finset.sum_add_distrib, ← Finset.sum_mul]
  ring

private lemma map_pmf_of_equiv {A B : Type*} [Fintype A] [Fintype B]
    (p : ProbDist A) (e : A ≃ B) (y : B) : (p.map e).pmf y = p.pmf (e.symm y) := by
  classical
  unfold ProbDist.map
  dsimp only
  rw [Finset.sum_eq_single (e.symm y)]
  · simp
  · intro x _ hx
    rw [ite_eq_right]
    exact fun h => hx (e.eq_symm_apply.mpr h)
  · intro hy
    exact absurd (Finset.mem_univ (e.symm y)) hy

private lemma dmc_mi_relabel {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (WY : DMC X Y) (WZ : DMC X Z) (eX : X ≃ X) (eY : Y ≃ Z)
    (htrans : ∀ x y, WY.trans (eX x) y = WZ.trans x (eY y)) (p : ProbDist X) :
    WY.mutualInfo (p.map eX) = WZ.mutualInfo p := by
  have hjoint : WY.joint (p.map eX) = (WZ.joint p).map (eX.prodCongr eY.symm) := by
    refine probDist_eq_of_pmf_eq fun ⟨x, y⟩ => ?_
    rw [map_pmf_of_equiv]
    change (p.map eX).pmf x * WY.trans x y = p.pmf (eX.symm x) * WZ.trans (eX.symm x) (eY y)
    rw [map_pmf_of_equiv, ← htrans, eX.apply_symm_apply]
  exact (congrArg mutualInfo hjoint).trans (mutualInfo_map_equiv _ eX eY.symm)

private lemma dmcPower_mi_coord_perm {k : ℕ} {Y : Type*} [Fintype Y]
    (W : DMC Bool Y) (σ : Equiv.Perm (Fin k)) (p : ProbDist (BoolVec k)) :
    (W.power k).mutualInfo (p.map (permBoolVecEquiv σ).symm) = (W.power k).mutualInfo p := by
  let eY : (Fin k → Y) ≃ (Fin k → Y) :=
    { toFun := fun y i => y (σ.symm i)
      invFun := fun y i => y (σ i)
      left_inv := fun y => funext fun i => by simp
      right_inv := fun y => funext fun i => by simp }
  apply dmc_mi_relabel (W.power k) (W.power k) (permBoolVecEquiv σ).symm eY _ p
  intro x y
  change (∏ i : Fin k, W.trans (x (σ i)) (y i)) =
    ∏ i : Fin k, W.trans (x i) (y (σ.symm i))
  exact Fintype.prod_equiv σ _ _ (fun i => by rw [σ.symm_apply_apply])

private lemma dmcPower_mi_of_complement {k : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]
    (WY : DMC Bool Y) (WZ : DMC Bool Z) (e : Y ≃ Z)
    (hskew : ∀ x y, WY.trans (!x) y = WZ.trans x (e y)) (p : ProbDist (BoolVec k)) :
    (WY.power k).mutualInfo (p.map (tauBoolVecEquiv k).symm) = (WZ.power k).mutualInfo p := by
  let ek : (Fin k → Y) ≃ (Fin k → Z) :=
    { toFun := fun y i => e (y i)
      invFun := fun z i => e.symm (z i)
      left_inv := fun y => funext fun i => by simp
      right_inv := fun z => funext fun i => by simp }
  apply dmc_mi_relabel (WY.power k) (WZ.power k) (tauBoolVecEquiv k).symm ek _ p
  intro x y
  change (∏ i : Fin k, WY.trans (!(x i)) (y i)) = ∏ i : Fin k, WZ.trans (x i) (e (y i))
  exact Finset.prod_congr rfl fun i _ => hskew (x i) (y i)

private lemma marginalFst_bcPower {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (W : BroadcastChannel X Y Z) (k : ℕ) :
    marginalFst (bcPower W k) = (marginalFst W).power k := by
  refine dmc_eq_of_trans_eq (funext fun x => funext fun y => ?_)
  exact (Fintype.prod_sum (fun (i : Fin k) (z : Z) => W.trans (x i) (y i, z))).symm

private lemma marginalSnd_bcPower {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (W : BroadcastChannel X Y Z) (k : ℕ) :
    marginalSnd (bcPower W k) = (marginalSnd W).power k := by
  refine dmc_eq_of_trans_eq (funext fun x => funext fun z => ?_)
  exact (Fintype.prod_sum (fun (i : Fin k) (y : Y) => W.trans (x i) (y, z i))).symm

private lemma dmcPower_mi_piProdDist {X Y : Type*} [Fintype X] [Fintype Y] {k : ℕ}
    (W : DMC X Y) (p : Fin k → ProbDist X) :
    (W.power k).mutualInfo (piProdDist p) = ∑ i : Fin k, W.mutualInfo (p i) := by
  have hout : ((W.power k).joint (piProdDist p)).snd = piProdDist (fun i => (W.joint (p i)).snd) := by
    refine probDist_eq_of_pmf_eq fun y => ?_
    change (∑ x : Fin k → X, (∏ i : Fin k, (p i).pmf (x i)) *
      (∏ i : Fin k, W.trans (x i) (y i))) = ∏ i : Fin k, ∑ x : X, (p i).pmf x * W.trans x (y i)
    simp_rw [← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum (fun (i : Fin k) (x : X) => (p i).pmf x * W.trans x (y i))).symm
  let e := zipEquiv X Y k
  have hjoint : ((W.power k).joint (piProdDist p)).map e = piProdDist (fun i => W.joint (p i)) := by
    refine probDist_eq_of_pmf_eq fun z => ?_
    rw [map_pmf_of_equiv]
    change (∏ i : Fin k, (p i).pmf (z i).1) * (∏ i : Fin k, W.trans (z i).1 (z i).2) =
      ∏ i : Fin k, (p i).pmf (z i).1 * W.trans (z i).1 (z i).2
    exact Finset.prod_mul_distrib.symm
  simp only [DMC.mutualInfo, mutualInfo, dmc_joint_fst]
  rw [hout, ← shannonEntropy_map_equiv e, hjoint,
    shannonEntropy_piProdDist, shannonEntropy_piProdDist, shannonEntropy_piProdDist]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]

/-- Mutual information adds over the independent Bernoulli coordinates of the BSSC. -/
theorem bssc_y_mi_prodBern {k : ℕ} (t : Fin k → ℝ) (ht0 : ∀ i, 0 ≤ t i) (ht1 : ∀ i, t i ≤ 1) :
    (marginalFst (bcPower binarySkewSymmetricBC k)).mutualInfo (prodBern t ht0 ht1) =
      ∑ i : Fin k, f_a (1 / 2) (t i) := by
  rw [marginalFst_bcPower]
  change ((marginalFst binarySkewSymmetricBC).power k).mutualInfo
    (piProdDist (fun i => ProbDist.bernoulli (t i) (ht0 i) (ht1 i))) = _
  rw [dmcPower_mi_piProdDist]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← skewSymZChannel_half, skewSymZChannel_marginalFst_mutualInfo]
  rfl

private lemma bssc_yz_complement (x y : Bool) :
    (marginalFst binarySkewSymmetricBC).trans (!x) y =
      (marginalSnd binarySkewSymmetricBC).trans x (!y) := by
  cases x <;> cases y <;> norm_num [binarySkewSymmetricBC, marginalFst, marginalSnd, Fintype.sum_bool]

/-- Complementing every input coordinate exchanges the two BSSC power marginals in mutual information. -/
theorem bssc_y_mi_skew {k : ℕ} (p : ProbDist (BoolVec k)) :
    (marginalFst (bcPower binarySkewSymmetricBC k)).mutualInfo (p.map (tauBoolVecEquiv k).symm) =
      (marginalSnd (bcPower binarySkewSymmetricBC k)).mutualInfo p := by
  rw [marginalFst_bcPower, marginalSnd_bcPower]
  exact dmcPower_mi_of_complement _ _ ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
    bssc_yz_complement p

private lemma bssc_z_mi_skew {k : ℕ} (p : ProbDist (BoolVec k)) :
    (marginalSnd (bcPower binarySkewSymmetricBC k)).mutualInfo (p.map (tauBoolVecEquiv k).symm) =
      (marginalFst (bcPower binarySkewSymmetricBC k)).mutualInfo p := by
  rw [← bssc_y_mi_skew, probDist_map_tau_twice]

private lemma dmc_mi_bdd {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] (W : DMC X Y) :
    BddAbove (Set.range W.mutualInfo) ∧ BddBelow (Set.range W.mutualInfo) :=
  ⟨⟨log2 (Fintype.card X), by rintro _ ⟨p, rfl⟩; exact Known.dmc_mutualInfo_le_log_card_input W p⟩,
    ⟨0, by rintro _ ⟨p, rfl⟩; exact Known.dmc_mutualInfo_nonneg W p⟩⟩

/-- The complement average turns any auxiliary pair into a mirror pair with no larger objective. -/
theorem funcFGKlam_mirror_le {k : ℕ}
    (IY IZ : ProbDist (BoolVec k) → ℝ)
    (hIY_ab : BddAbove (Set.range IY)) (hIY_bl : BddBelow (Set.range IY))
    (hIZ_ab : BddAbove (Set.range IZ)) (hIZ_bl : BddBelow (Set.range IZ))
    (hskewY : ∀ p, IY (p.map (tauBoolVecEquiv k).symm) = IZ p)
    (hskewZ : ∀ p, IZ (p.map (tauBoolVecEquiv k).symm) = IY p)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (νG νK : BlackwellMeasure k) :
    let ν := BlackwellMeasure.mix (1 / 2) (by norm_num) (by norm_num)
      νG (νK.reindex (tauBoolVecEquiv k))
    funcFGKlam IY IZ lam ν (ν.reindex (tauBoolVecEquiv k)) ProbDist.uniform ≤
      funcFGKlam IY IZ lam νG νK ProbDist.uniform := by
  let τ := tauBoolVecEquiv k
  let ν := BlackwellMeasure.mix (1 / 2) (by norm_num) (by norm_num) νG (νK.reindex τ)
  let ν' := BlackwellMeasure.mix (1 / 2) (by norm_num) (by norm_num) νK (νG.reindex τ)
  have hmi : ∀ p, blackwellMI (ν.reindex τ) p = blackwellMI ν' p := by
    intro p
    simp only [ν, ν', blackwellMI_reindex, blackwellMI_mix, τ, probDist_map_tau_twice]
    ring
  have hrel : funcFGKlam IY IZ lam ν (ν.reindex τ) ProbDist.uniform =
      funcFGKlam IY IZ lam ν ν' ProbDist.uniform := by
    unfold funcFGKlam
    simp only [hmi]
  change funcFGKlam IY IZ lam ν (ν.reindex τ) ProbDist.uniform ≤ _
  rw [hrel]
  have h := funcFGKlam_convex IY IZ hIY_ab hIY_bl hIZ_ab hIZ_bl hlam0 hlam1
    (α := 1 / 2) (by norm_num) (by norm_num) νG (νK.reindex τ) νK (νG.reindex τ) ProbDist.uniform
  rw [(funcFGKlam_reindex_uniform IY IZ lam νG νK).2 τ hskewY hskewZ] at h
  change funcFGKlam IY IZ lam ν ν' ProbDist.uniform ≤ _ at h
  linarith

/-- Part (b) for arbitrary binary-input channels with complementary receiver marginals. -/
theorem blackwell_bcPower_symmetrize_le {k : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]
    (W : BroadcastChannel Bool Y Z) (e : Y ≃ Z)
    (hskew : ∀ x y, (marginalFst W).trans (!x) y = (marginalSnd W).trans x (e y))
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (νJ νG νK : BlackwellMeasure k) :
    let IY := (marginalFst (bcPower W k)).mutualInfo
    let IZ := (marginalSnd (bcPower W k)).mutualInfo
    let sym (νA νB : BlackwellMeasure k) := BlackwellMeasure.avg
      (Finset.univ : Finset (Equiv.Perm (Fin k))) ⟨1, Finset.mem_univ 1⟩
      (fun σ => BlackwellMeasure.mix (1 / 2) (by norm_num) (by norm_num)
        (νA.reindex (permBoolVecEquiv σ))
        (νB.reindex ((tauBoolVecEquiv k).trans (permBoolVecEquiv σ))))
    funcFJ IY IZ (sym νJ νJ) ProbDist.uniform ≤ funcFJ IY IZ νJ ProbDist.uniform ∧
      funcFGKlam IY IZ lam (sym νG νK) (sym νK νG) ProbDist.uniform ≤
        funcFGKlam IY IZ lam νG νK ProbDist.uniform := by
  simp only [marginalFst_bcPower, marginalSnd_bcPower]
  let WY := marginalFst W
  let WZ := marginalSnd W
  obtain ⟨hYa, hYb⟩ := dmc_mi_bdd (WY.power k)
  obtain ⟨hZa, hZb⟩ := dmc_mi_bdd (WZ.power k)
  have hY := dmcPower_mi_of_complement (k := k) WY WZ e hskew
  have hZ : ∀ p, (WZ.power k).mutualInfo (p.map (tauBoolVecEquiv k).symm) =
      (WY.power k).mutualInfo p := by
    intro p
    rw [← hY, probDist_map_tau_twice]
  exact ⟨funcFJ_symmetrize_le _ _ hYa hYb hZa hZb (dmcPower_mi_coord_perm WY)
      (dmcPower_mi_coord_perm WZ) hY hZ νJ,
    funcFGKlam_symmetrize_le _ _ hYa hYb hZa hZb (dmcPower_mi_coord_perm WY)
      (dmcPower_mi_coord_perm WZ) hY hZ hlam0 hlam1 νG νK⟩

/-- Both chord minorants on the BSSC product channel, with the printed one-letter constant. -/
theorem bssc_kLetter_chord_minorants {k : ℕ} (hk : 1 ≤ k) (cw : ChordWitness)
    (ν : BlackwellMeasure k) :
    let IY := (marginalFst (bcPower binarySkewSymmetricBC k)).mutualInfo
    let IZ := (marginalSnd (bcPower binarySkewSymmetricBC k)).mutualInfo
    (cw.C0 (f_a (1 / 2)) + (k : ℝ)⁻¹ * ∫ θ, cw.ell_k k θ ∂ν.measure ≤
        (k : ℝ)⁻¹ * funcFGKlam IY IZ cw.lam ν (ν.reindex (tauBoolVecEquiv k)) ProbDist.uniform) ∧
      (cw.lam = 0 → cw.C0 (f_a (1 / 2)) + (k : ℝ)⁻¹ * ∫ θ, cw.ell_kJ k θ ∂ν.measure ≤
        (k : ℝ)⁻¹ * funcFJ IY IZ ν ProbDist.uniform) := by
  let WY := marginalFst (bcPower binarySkewSymmetricBC k)
  let WZ := marginalSnd (bcPower binarySkewSymmetricBC k)
  obtain ⟨hYa, hYb⟩ := dmc_mi_bdd WY
  obtain ⟨hZa, hZb⟩ := dmc_mi_bdd WZ
  have hzero : f_a (1 / 2) 0 = 0 := by
    simp [f_a, binaryEntropy, negPLogP, log2]
  exact ⟨kLetter_chord_minorant hk cw _ hzero _ _ hYa hYb hZa hZb
      bssc_y_mi_prodBern bssc_y_mi_skew bssc_z_mi_skew ν,
    fun h => kLetter_chord_minorant_FJ hk cw h _ hzero _ _ hYa hYb hZa hZb
      bssc_y_mi_prodBern bssc_y_mi_skew bssc_z_mi_skew ν⟩

/-- The exact product-atom multiplier law for both kernels in Theorem 1(c). -/
theorem bssc_kLetter_multiplier_law {k : ℕ} (hk : 1 ≤ k) (cw : ChordWitness)
    (lam0 lam1 : ℝ) (θ : Fin k → Bool → ℝ) (hθ0 : ∀ i b, 0 ≤ θ i b)
    (hθ1 : ∀ i, θ i false + θ i true = 1) :
    ((∀ i, cw.ell1 (θ i false) (θ i true) = lam0 * θ i false + lam1 * θ i true) →
      cw.ell_k k (prodAtom θ) = ∑ x, kLetterMultiplier k lam0 lam1 x * prodAtom θ x) ∧
    ((∀ i, cw.ell1J (θ i false) (θ i true) = lam0 * θ i false + lam1 * θ i true) →
      cw.ell_kJ k (prodAtom θ) = ∑ x, kLetterMultiplier k lam0 lam1 x * prodAtom θ x) ∧
    (k : ℝ)⁻¹ * (∑ x, kLetterMultiplier k lam0 lam1 x) = lam0 + lam1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    simp only [cw.ell_k_prodAtom θ hθ0 hθ1, h, kLetterMultiplier_prodAtom lam0 lam1 θ hθ1]
  · intro h
    simp only [cw.ell_kJ_prodAtom θ hθ0 hθ1, h, kLetterMultiplier_prodAtom lam0 lam1 θ hθ1]
  · rw [kLetterMultiplier_sum hk, ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)), one_mul]

private lemma blackwellMeasure_nonempty (k : ℕ) : Nonempty (BlackwellMeasure k) := by
  let W : DMC (BoolVec k) (Fin 1) :=
    { trans := fun _ _ => 1
      nonneg := fun _ _ => zero_le_one
      sum_one := fun _ => by simp }
  exact ⟨dmcToBlackwellMeasure W⟩

/-- The uniform lower bound on the infima in the two cases of Theorem 1(c). -/
theorem bssc_kLetter_infima {k : ℕ} (hk : 1 ≤ k) (cw : ChordWitness) (lam0 lam1 δ : ℝ) :
    let IY := (marginalFst (bcPower binarySkewSymmetricBC k)).mutualInfo
    let IZ := (marginalSnd (bcPower binarySkewSymmetricBC k)).mutualInfo
    let lower := cw.C0 (f_a (1 / 2)) + lam0 + lam1 - ((2 : ℝ) ^ k / k) * δ
    let affine θ := (∑ x, kLetterMultiplier k lam0 lam1 x * θ x) - δ
    ((∀ θ ∈ simplexSet k, affine θ ≤ cw.ell_k k θ) →
      lower ≤ sInf (Set.range (fun ν : BlackwellMeasure k =>
        (k : ℝ)⁻¹ * funcFGKlam IY IZ cw.lam ν (ν.reindex (tauBoolVecEquiv k)) ProbDist.uniform))) ∧
    (cw.lam = 0 → (∀ θ ∈ simplexSet k, affine θ ≤ cw.ell_kJ k θ) →
      lower ≤ sInf (Set.range (fun ν : BlackwellMeasure k =>
        (k : ℝ)⁻¹ * funcFJ IY IZ ν ProbDist.uniform))) := by
  let _ := blackwellMeasure_nonempty k
  dsimp only
  constructor
  · intro hdom
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨ν, rfl⟩
    have hδ := kLetter_kkt_delta_lower_bound hk lam0 lam1 δ _ ν (cw.ell_k_integrable ν) hdom
    have hminorant := (bssc_kLetter_chord_minorants hk cw ν).1
    linarith
  · intro hlam hdom
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨ν, rfl⟩
    have hδ := kLetter_kkt_delta_lower_bound hk lam0 lam1 δ _ ν (cw.ell_kJ_integrable ν) hdom
    have hminorant := (bssc_kLetter_chord_minorants hk cw ν).2 hlam
    linarith

/-- The mirror-only chord cancels pointwise under complement averaging at zero weight. -/
theorem ChordWitness.ell_kJ_eq {k : ℕ} {cw : ChordWitness} (hlam : cw.lam = 0)
    (θ : BoolVec k → ℝ) :
    cw.ell_kJ k θ =
      (-(∑ s : BoolVec k, cw.wOuter s * (phi_k k θ (cw.pOuter s) +
          phi_k k (θ ∘ (tauBoolVecEquiv k).symm) (cw.pOuter s))) +
        2 * (∑ s : BoolVec k, cw.wOuter s * ∑ a : BoolVec k, cw.wInner s a *
          (phi_k k θ (cw.pInner s a) + phi_k k (θ ∘ (tauBoolVecEquiv k).symm) (cw.pInner s a)))) / 2 := by
  unfold ChordWitness.ell_kJ ChordWitness.ell_k
  simp only [hlam, sub_zero, add_zero, one_mul, neg_mul]
  simp_rw [phi_k_reindex, probDist_map_tau_twice]
  simp only [mul_add, Finset.sum_add_distrib]
  ring

/-- Part (b)'s convexity on every binary-input memoryless broadcast channel. -/
theorem blackwell_bcPower_convex {k : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]
    (W : BroadcastChannel Bool Y Z) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (νJ₁ νJ₂ νG₁ νG₂ νK₁ νK₂ : BlackwellMeasure k) :
    let IY := (marginalFst (bcPower W k)).mutualInfo
    let IZ := (marginalSnd (bcPower W k)).mutualInfo
    let u : ProbDist (BoolVec k) := ProbDist.uniform
    funcFJ IY IZ (BlackwellMeasure.mix a ha0 ha1 νJ₁ νJ₂) u ≤
      a * funcFJ IY IZ νJ₁ u + (1 - a) * funcFJ IY IZ νJ₂ u ∧
    funcFGKlam IY IZ lam (BlackwellMeasure.mix a ha0 ha1 νG₁ νG₂)
        (BlackwellMeasure.mix a ha0 ha1 νK₁ νK₂) u ≤
      a * funcFGKlam IY IZ lam νG₁ νK₁ u + (1 - a) * funcFGKlam IY IZ lam νG₂ νK₂ u := by
  let WY := marginalFst (bcPower W k)
  let WZ := marginalSnd (bcPower W k)
  obtain ⟨hYa, hYb⟩ := dmc_mi_bdd WY
  obtain ⟨hZa, hZb⟩ := dmc_mi_bdd WZ
  exact ⟨funcFJ_convex _ _ hYa hYb hZa hZb ha0 ha1 νJ₁ νJ₂ _,
    funcFGKlam_convex _ _ hYa hYb hZa hZb hlam0 hlam1 ha0 ha1 νG₁ νG₂ νK₁ νK₂ _⟩

/-- The printed mirror evaluation on the BSSC is bounded above by the original pair. -/
theorem bssc_kLetter_mirror_le {k : ℕ} {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (νG νK : BlackwellMeasure k) :
    let IY := (marginalFst (bcPower binarySkewSymmetricBC k)).mutualInfo
    let IZ := (marginalSnd (bcPower binarySkewSymmetricBC k)).mutualInfo
    let ν := BlackwellMeasure.mix (1 / 2) (by norm_num) (by norm_num)
      νG (νK.reindex (tauBoolVecEquiv k))
    funcFGKlam IY IZ lam ν (ν.reindex (tauBoolVecEquiv k)) ProbDist.uniform ≤
      funcFGKlam IY IZ lam νG νK ProbDist.uniform := by
  let WY := marginalFst (bcPower binarySkewSymmetricBC k)
  let WZ := marginalSnd (bcPower binarySkewSymmetricBC k)
  obtain ⟨hYa, hYb⟩ := dmc_mi_bdd WY
  obtain ⟨hZa, hZb⟩ := dmc_mi_bdd WZ
  exact funcFGKlam_mirror_le _ _ hYa hYb hZa hZb bssc_y_mi_skew bssc_z_mi_skew hlam0 hlam1 νG νK

/-- An affine minorant for the KKT kernel gives a pointwise bound over all
single auxiliaries or all pairs, including pairs without mirror symmetry. -/
theorem bssc_kLetter_pointwise_lower {k : ℕ} (hk : 1 ≤ k) (cw : ChordWitness) (lam₀ lam₁ δ : ℝ) :
    let IY := (marginalFst (bcPower binarySkewSymmetricBC k)).mutualInfo
    let IZ := (marginalSnd (bcPower binarySkewSymmetricBC k)).mutualInfo
    let lower := cw.C0 (f_a (1 / 2)) + lam₀ + lam₁ - ((2 : ℝ) ^ k / k) * δ
    let affine θ := (∑ x, kLetterMultiplier k lam₀ lam₁ x * θ x) - δ
    ((∀ θ ∈ simplexSet k, affine θ ≤ cw.ell_k k θ) →
      ∀ ν ρ, lower ≤ (k : ℝ)⁻¹ * funcFGKlam IY IZ cw.lam ν ρ ProbDist.uniform) ∧
    (cw.lam = 0 → (∀ θ ∈ simplexSet k, affine θ ≤ cw.ell_kJ k θ) →
      ∀ ν, lower ≤ (k : ℝ)⁻¹ * funcFJ IY IZ ν ProbDist.uniform) := by
  dsimp only
  constructor
  · intro hDom ν ρ
    let μ := BlackwellMeasure.mix (1 / 2) (by norm_num) (by norm_num) ν (ρ.reindex (tauBoolVecEquiv k))
    have hMirror := bssc_kLetter_mirror_le cw.hlam0 cw.hlam1 ν ρ
    have hDomμ := kLetter_kkt_delta_lower_bound hk lam₀ lam₁ δ _ μ (cw.ell_k_integrable μ) hDom
    have hChord := (bssc_kLetter_chord_minorants hk cw μ).1
    have hScaled := mul_le_mul_of_nonneg_left hMirror
      (show 0 ≤ (k : ℝ)⁻¹ from inv_nonneg.mpr (Nat.cast_nonneg k))
    linarith only [hDomμ, hChord, hScaled]
  · intro hLam hDom ν
    have hDomν := kLetter_kkt_delta_lower_bound hk lam₀ lam₁ δ _ ν (cw.ell_kJ_integrable ν) hDom
    have hChord := (bssc_kLetter_chord_minorants hk cw ν).2 hLam
    linarith only [hDomν, hChord]

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.measurableChannelMI_eq_blackwellMI,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.blackwell_converse_measurable_MI,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.blackwell_finite_support_realization,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.blackwell_bcPower_convex,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.blackwell_bcPower_symmetrize_le,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_y_mi_skew,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_kLetter_mirror_le,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_kLetter_chord_minorants,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.ChordWitness.ell1J_eq,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.ChordWitness.ell_kJ_eq,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.ChordWitness.ell_k_prodAtom,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.ChordWitness.ell_kJ_prodAtom,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_kLetter_multiplier_law,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_kLetter_infima,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_kLetter_pointwise_lower] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
