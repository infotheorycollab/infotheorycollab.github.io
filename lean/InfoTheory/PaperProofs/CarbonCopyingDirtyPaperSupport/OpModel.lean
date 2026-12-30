import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.FanoConverse
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.StandardGaussianChannel
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# The operational model: Gaussian carbon-copying channel with a common message

`Y_{k,i} = X_i + S_{k,i} + Z_{k,i}`, `k ∈ Fin K`, `i ∈ Fin n`.

* The state letters `S_i ∈ ℝ^K` are i.i.d. centered jointly Gaussian with covariance `Σ`
  (`stateLetter Σ`, the Mathlib `multivariateGaussian 0 Σ`); `stateBlock n Σ` is the block law,
  written receiver-major (`s k i = S_{k,i}`).
* A code (`CCCode K n`) has `M + 1` equiprobable messages, an encoder randomized by a seed `θ`
  with an arbitrary law, which sees the message and the whole state block, and `K` decoders.
* The error probability at receiver `k` is computed with noise `Zₖⁿ ~ N(0, σₖ² Iₙ)`
  independent of `(M, θ, Sⁿ)` (`errProb`). Since it only involves the law of `Zₖⁿ`, the
  noise-coupling invariance (Lemma 3 of the paper) is built into the definition.
* `Achievable` and `C0` are the usual capacity notions (rates in bits).
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace InfoTheory.PaperProofs.CarbonCopyingDirtyPaper

open InfoTheory InfoTheory.Bridge
open InfoTheory.PaperProofs.MimoIcConstantDof (vectorGaussian)
open InfoTheory.PaperProofs.DirtyPaperWiretapCapacity (blockError blockInformationBits)

/-- The law of one state letter: centered jointly Gaussian with covariance `Σ`. -/
def stateLetter {K : ℕ} (S : Matrix (Fin K) (Fin K) ℝ) : Measure (Fin K → ℝ) :=
  (multivariateGaussian 0 S).map WithLp.ofLp

/-- The state block: i.i.d. letters, written receiver-major (`s k i = S_{k,i}`). -/
def stateBlock {K : ℕ} (n : ℕ) (S : Matrix (Fin K) (Fin K) ℝ) :
    Measure (Fin K → Fin n → ℝ) :=
  (Measure.pi fun _ : Fin n => stateLetter S).map (fun s k i => s i k)

/-- The uniform message law on `M + 1` messages. -/
def msgLaw (M : ℕ) : Measure (Fin (M + 1)) := toMeasure (ProbDist.uniform (α := Fin (M + 1)))

instance (M : ℕ) : IsProbabilityMeasure (msgLaw M) := by unfold msgLaw; infer_instance

/-- A block code for the common message. -/
structure CCCode (K n : ℕ) where
  /-- `M + 1` messages. -/
  M : ℕ
  /-- The encoder's private randomness. -/
  Θ : Type
  [mΘ : MeasurableSpace Θ]
  θlaw : Measure Θ
  [hθ : IsProbabilityMeasure θlaw]
  /-- The encoder sees the message, its seed and the whole state block. -/
  enc : Fin (M + 1) → Θ → (Fin K → Fin n → ℝ) → Fin n → ℝ
  enc_meas : Measurable (fun p : (Fin (M + 1) × Θ) × (Fin K → Fin n → ℝ) => enc p.1.1 p.1.2 p.2)
  /-- Decoder `k` sees only its own output block. -/
  dec : Fin K → (Fin n → ℝ) → Fin (M + 1)
  dec_meas : ∀ k, Measurable (dec k)

attribute [instance] CCCode.mΘ CCCode.hθ

variable {K n : ℕ}

theorem map_fst_prob {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
    (ν : Measure β) [SFinite μ] [IsProbabilityMeasure ν] : (μ.prod ν).map Prod.fst = μ := by
  rw [Measure.map_fst_prod]; simp

theorem map_snd_prob {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
    (ν : Measure β) [IsProbabilityMeasure μ] [SFinite ν] : (μ.prod ν).map Prod.snd = ν := by
  rw [Measure.map_snd_prod]; simp

instance stateLetter_prob (S : Matrix (Fin K) (Fin K) ℝ) :
    IsProbabilityMeasure (stateLetter S) := by
  unfold stateLetter
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

theorem measurable_swapKI :
    Measurable (fun (s : Fin n → Fin K → ℝ) (k : Fin K) (i : Fin n) => s i k) :=
  measurable_pi_iff.mpr (fun k => measurable_pi_iff.mpr (fun i =>
    (measurable_pi_apply k).comp (measurable_pi_apply i)))

instance stateBlock_prob (S : Matrix (Fin K) (Fin K) ℝ) :
    IsProbabilityMeasure (stateBlock n S) := by
  unfold stateBlock
  exact (Measure.isProbabilityMeasure_map_iff measurable_swapKI.aemeasurable).mpr inferInstance

/-- The joint law of message, seed and state block. -/
def inputLaw (c : CCCode K n) (S : Matrix (Fin K) (Fin K) ℝ) :
    Measure ((Fin (c.M + 1) × c.Θ) × (Fin K → Fin n → ℝ)) :=
  ((msgLaw c.M).prod c.θlaw).prod (stateBlock n S)

/-- The average power constraint `∑ᵢ E[Xᵢ²] ≤ nP` (with integrability). -/
def PowerOK (c : CCCode K n) (S : Matrix (Fin K) (Fin K) ℝ) (P : ℝ) : Prop :=
  Integrable (fun p => ∑ i, (c.enc p.1.1 p.1.2 p.2 i) ^ 2) (inputLaw c S) ∧
    ∫ p, ∑ i, (c.enc p.1.1 p.1.2 p.2 i) ^ 2 ∂(inputLaw c S) ≤ n * P

/-- The joint law of the message and the output block of receiver `k`, with noise variance
`σ2 k`. -/
def errLaw (c : CCCode K n) (S : Matrix (Fin K) (Fin K) ℝ) (σ2 : Fin K → ℝ≥0) (k : Fin K) :
    Measure (Fin (c.M + 1) × (Fin n → ℝ)) :=
  ((inputLaw c S).prod (vectorGaussian 0 (σ2 k))).map
    (fun p => (p.1.1.1, c.enc p.1.1.1 p.1.1.2 p.1.2 + p.1.2 k + p.2))

/-- The decoding error probability of receiver `k`. -/
def errProb (c : CCCode K n) (S : Matrix (Fin K) (Fin K) ℝ) (σ2 : Fin K → ℝ≥0) (k : Fin K) :
    ℝ :=
  blockError (errLaw c S σ2 k) (c.dec k)

/-- `R` (bits per channel use) is achievable: there are codes with at least `2^{nR}` messages,
meeting the power constraint, whose error probability at every receiver tends to zero. -/
def Achievable (K : ℕ) (P : ℝ) (S : Matrix (Fin K) (Fin K) ℝ) (σ2 : Fin K → ℝ≥0) (R : ℝ) :
    Prop :=
  ∃ c : ∀ n, CCCode K n,
    (∀ᶠ n in atTop, PowerOK (c n) S P ∧ (2 : ℝ) ^ ((n : ℝ) * R) ≤ (c n).M + 1) ∧
      ∀ k, Tendsto (fun n => errProb (c n) S σ2 k) atTop (𝓝 0)

/-- The common-message capacity. -/
def C0 (K : ℕ) (P : ℝ) (S : Matrix (Fin K) (Fin K) ℝ) (σ2 : Fin K → ℝ≥0) : ℝ :=
  sSup {R | 0 ≤ R ∧ Achievable K P S σ2 R}

/-- Statistically equivalent state covariance `Q[(1-β)I + βJ]`. -/
def eqCov (K : ℕ) (Q β : ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  Q • ((1 - β) • (1 : Matrix (Fin K) (Fin K) ℝ) + β • Matrix.of (fun _ _ => (1 : ℝ)))

instance inputLaw_prob (c : CCCode K n) (S : Matrix (Fin K) (Fin K) ℝ) :
    IsProbabilityMeasure (inputLaw c S) := by
  unfold inputLaw; infer_instance

theorem measurable_errMap (c : CCCode K n) (k : Fin K) :
    Measurable (fun p : ((Fin (c.M + 1) × c.Θ) × (Fin K → Fin n → ℝ)) × (Fin n → ℝ) =>
      (p.1.1.1, c.enc p.1.1.1 p.1.1.2 p.1.2 + p.1.2 k + p.2)) := by
  have h1 : Measurable (fun p : ((Fin (c.M + 1) × c.Θ) × (Fin K → Fin n → ℝ)) × (Fin n → ℝ) =>
      c.enc p.1.1.1 p.1.1.2 p.1.2) := c.enc_meas.comp measurable_fst
  have h2 : Measurable (fun p : ((Fin (c.M + 1) × c.Θ) × (Fin K → Fin n → ℝ)) × (Fin n → ℝ) =>
      p.1.2 k) := (measurable_pi_apply k).comp measurable_fst.snd
  exact measurable_fst.fst.fst.prodMk ((h1.add h2).add measurable_snd)

instance errLaw_prob (c : CCCode K n) (S : Matrix (Fin K) (Fin K) ℝ) (σ2 : Fin K → ℝ≥0)
    (k : Fin K) : IsProbabilityMeasure (errLaw c S σ2 k) := by
  unfold errLaw
  exact (Measure.isProbabilityMeasure_map_iff (measurable_errMap c k).aemeasurable).mpr
    inferInstance

theorem errLaw_fst (c : CCCode K n) (S : Matrix (Fin K) (Fin K) ℝ) (σ2 : Fin K → ℝ≥0)
    (k : Fin K) : (errLaw c S σ2 k).fst = msgLaw c.M := by
  unfold errLaw
  rw [Measure.fst, Measure.map_map measurable_fst (measurable_errMap c k)]
  have : (Prod.fst ∘ fun p : ((Fin (c.M + 1) × c.Θ) × (Fin K → Fin n → ℝ)) × (Fin n → ℝ) =>
      (p.1.1.1, c.enc p.1.1.1 p.1.1.2 p.1.2 + p.1.2 k + p.2)) =
      (Prod.fst ∘ Prod.fst) ∘ Prod.fst := rfl
  rw [this, ← Measure.map_map (measurable_fst.comp measurable_fst) measurable_fst,
    map_fst_prob, inputLaw, ← Measure.map_map measurable_fst measurable_fst, map_fst_prob,
    map_fst_prob]

/-- **Fano at receiver `k`.** -/
theorem fano_receiver (c : CCCode K n) (S : Matrix (Fin K) (Fin K) ℝ) (σ2 : Fin K → ℝ≥0)
    (k : Fin K) :
    (1 - errProb c S σ2 k) * log2 ((c.M : ℝ) + 1) - 1 ≤
      blockInformationBits (errLaw c S σ2 k) := by
  have h := DirtyPaperWiretapCapacity.blockInformationBits_ge_fano_of_uniform
    (errLaw c S σ2 k) (by rw [errLaw_fst]; rfl) (c.dec k) (c.dec_meas k)
  simpa [errProb] using h

/-! ### A sanity instance: rate zero is achievable. -/

/-- The one-message code. -/
def trivialCode (K n : ℕ) : CCCode K n where
  M := 0
  Θ := Unit
  θlaw := Measure.dirac ()
  enc := fun _ _ _ => 0
  enc_meas := measurable_const
  dec := fun _ _ => 0
  dec_meas := fun _ => measurable_const

theorem achievable_zero (K : ℕ) {P : ℝ} (hP : 0 ≤ P) (S : Matrix (Fin K) (Fin K) ℝ)
    (σ2 : Fin K → ℝ≥0) : Achievable K P S σ2 0 := by
  refine ⟨fun n => trivialCode K n, Eventually.of_forall fun n => ⟨⟨?_, ?_⟩, ?_⟩, fun k => ?_⟩
  · have h0 : (fun p : (Fin 1 × Unit) × (Fin K → Fin n → ℝ) =>
        ∑ i, ((trivialCode K n).enc p.1.1 p.1.2 p.2 i) ^ 2) = fun _ => (0 : ℝ) := by
      funext p; simp [trivialCode]
    exact h0 ▸ integrable_const (0 : ℝ)
  · have h0 : (fun p : (Fin 1 × Unit) × (Fin K → Fin n → ℝ) =>
        ∑ i, ((trivialCode K n).enc p.1.1 p.1.2 p.2 i) ^ 2) = fun _ => (0 : ℝ) := by
      funext p; simp [trivialCode]
    have hnP : (0 : ℝ) ≤ n * P := mul_nonneg (Nat.cast_nonneg _) hP
    refine le_trans (le_of_eq (integral_eq_zero_of_ae (Eventually.of_forall fun p => ?_))) hnP
    simp [trivialCode]
  · simp [trivialCode]
  · have : ∀ n, errProb (trivialCode K n) S σ2 k = 0 := by
      intro n
      unfold errProb blockError
      have : {p : Fin 1 × (Fin n → ℝ) | (0 : Fin 1) ≠ p.1} = ∅ := by
        ext p; simp [Subsingleton.elim (0 : Fin 1) p.1]
      simp only [trivialCode] at this ⊢
      rw [this]; exact measureReal_empty
    simp [this]

/-- Capacity from a converse and an achievability statement. -/
theorem C0_eq_of {K : ℕ} {P : ℝ} {S : Matrix (Fin K) (Fin K) ℝ} {σ2 : Fin K → ℝ≥0} {F : ℝ}
    (hF : 0 ≤ F) (hconv : ∀ R, Achievable K P S σ2 R → R ≤ F)
    (hach : ∀ R, 0 ≤ R → R < F → Achievable K P S σ2 R) : C0 K P S σ2 = F := by
  have hbdd : BddAbove {R | 0 ≤ R ∧ Achievable K P S σ2 R} :=
    ⟨F, fun R hR => hconv R hR.2⟩
  apply le_antisymm
  · exact Real.sSup_le (fun R hR => hconv R hR.2) hF
  · rcases eq_or_lt_of_le hF with h0 | hpos
    · rw [← h0]
      apply Real.sSup_nonneg
      intro R hR; exact hR.1
    · apply le_of_forall_lt
      intro c hc
      obtain ⟨R, hR1, hR2⟩ := exists_between (max_lt hc hpos)
      have hR0 : 0 ≤ R := le_of_lt (lt_of_le_of_lt (le_max_right c 0) hR1)
      exact lt_of_lt_of_le (lt_of_le_of_lt (le_max_left c 0) hR1)
        (le_csSup hbdd ⟨hR0, hach R hR0 hR2⟩)

open Lean in
run_cmd do
  for decl in #[``errLaw_fst, ``fano_receiver, ``achievable_zero, ``C0_eq_of] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CarbonCopyingDirtyPaper
