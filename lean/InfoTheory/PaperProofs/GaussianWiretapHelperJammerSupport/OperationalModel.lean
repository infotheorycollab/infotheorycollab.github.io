import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.UniformOn
import Lean.Util.CollectAxioms

/-!
# The canonical Gaussian wiretap channel with an independent helper

The encoder is a probability kernel from the message to the transmitted block. The helper
supplies a separate probability law, so its block is independent of both the message and the
transmitted block. Each observation adds independent standard Gaussian noise with the scale
in the channel equation. Leakage is the KL divergence from the product of the message and
observation marginals, in nats.
-/

open Filter InformationTheory MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

noncomputable section

namespace InfoTheory.PaperProofs.GaussianWiretapHelperJammer.Operational

abbrev Block (n : ℕ) := Fin n → ℝ

/-- The uniform law on `m + 1` messages. -/
def messageLaw (m : ℕ) : Measure (Fin (m + 1)) := uniformOn Set.univ

instance messageLaw_probability (m : ℕ) : IsProbabilityMeasure (messageLaw m) := by
  unfold messageLaw
  infer_instance

/-- The law of a block with independent `N(0,1)` coordinates. -/
def standardNoise (n : ℕ) : Measure (Block n) := Measure.pi fun _ => gaussianReal 0 1

instance (n : ℕ) : IsProbabilityMeasure (standardNoise n) := by
  unfold standardNoise
  infer_instance

/-- A stochastic encoder, an independent helper, and a measurable receiver decoder. -/
structure Code (n : ℕ) where
  /-- One less than the number of equiprobable messages. -/
  m : ℕ
  encoder : Kernel (Fin (m + 1)) (Block n)
  [encoderMarkov : IsMarkovKernel encoder]
  helper : Measure (Block n)
  [helperProbability : IsProbabilityMeasure helper]
  decode : Block n → Fin (m + 1)
  measurable_decode : Measurable decode

attribute [instance] Code.encoderMarkov Code.helperProbability

namespace Code

variable {n : ℕ} (code : Code n)

/-- Joint law of `(M, Xⁿ)`. -/
def senderLaw : Measure (Fin (code.m + 1) × Block n) := messageLaw code.m ⊗ₘ code.encoder

instance : IsProbabilityMeasure code.senderLaw := by
  unfold senderLaw
  infer_instance

@[simp]
theorem senderLaw_fst : code.senderLaw.fst = messageLaw code.m := by
  unfold senderLaw
  exact Measure.fst_compProd _ _

/-- Joint law of `((M, Xⁿ), Jⁿ)`. -/
def transmissionLaw : Measure ((Fin (code.m + 1) × Block n) × Block n) :=
  code.senderLaw.prod code.helper

instance : IsProbabilityMeasure code.transmissionLaw := by
  unfold transmissionLaw
  infer_instance

/-- Independent channel noise with law `standardNoise n` before scaling. -/
def messageObservation (helperGain noiseScale : ℝ) : Measure (Fin (code.m + 1) × Block n) :=
  (code.transmissionLaw.prod (standardNoise n)).map
    (fun p => (p.1.1.1, p.1.1.2 + helperGain • p.1.2 + noiseScale • p.2))

instance (helperGain noiseScale : ℝ) :
    IsProbabilityMeasure (code.messageObservation helperGain noiseScale) := by
  unfold messageObservation
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

@[simp]
theorem messageObservation_fst (helperGain noiseScale : ℝ) :
    (code.messageObservation helperGain noiseScale).fst = messageLaw code.m := by
  unfold messageObservation
  rw [Measure.fst_map_prodMk (by fun_prop) (by fun_prop)]
  change (code.transmissionLaw.prod (standardNoise n)).map
    ((Prod.fst ∘ Prod.fst) ∘ Prod.fst) = _
  rw [← Measure.map_map (by fun_prop) measurable_fst]
  change (code.transmissionLaw.prod (standardNoise n)).fst.map
    (Prod.fst ∘ Prod.fst) = _
  rw [Measure.fst_prod]
  rw [← Measure.map_map measurable_fst measurable_fst]
  change code.transmissionLaw.fst.fst = _
  simp [transmissionLaw]

/-- Block-averaged power constraints, with finite second moments. -/
def PowerOK (P Q : ℝ) : Prop :=
  Integrable (fun p => ∑ i, p.2 i ^ 2) code.senderLaw ∧
  Integrable (fun j => ∑ i, j i ^ 2) code.helper ∧
  (∫ p, ∑ i, p.2 i ^ 2 ∂code.senderLaw) ≤ (n : ℝ) * P ∧
  (∫ j, ∑ i, j i ^ 2 ∂code.helper) ≤ (n : ℝ) * Q

/-- The probability of decoding the wrong message from `Yⁿ = Xⁿ + (1+d)Jⁿ + Nⁿ`. -/
def error (d : ℝ) : ℝ≥0∞ :=
  code.messageObservation (1 + d) 1 {p | code.decode p.2 ≠ p.1}

/-- Message leakage to `Eⁿ = Xⁿ + Jⁿ + τN'ⁿ` in nats. -/
def leakage (τ : ℝ) : ℝ≥0∞ :=
  let law := code.messageObservation 1 τ
  klDiv law (law.fst.prod law.snd)

end Code

/-- Both transmitters are silent and the decoder returns the sole possible message. -/
def silentCode (n : ℕ) : Code n where
  m := 0
  encoder := Kernel.const _ (Measure.dirac 0)
  helper := Measure.dirac 0
  decode := fun _ => 0
  measurable_decode := measurable_const

private theorem silentCode_power (n : ℕ) {P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    (silentCode n).PowerOK P Q := by
  let energy : Block n → ℝ := fun x => ∑ i, x i ^ 2
  have hmeas : Measurable energy := by fun_prop
  have hdir : Integrable energy (Measure.dirac 0) := integrable_dirac (by simp)
  have hsender : (silentCode n).senderLaw = (messageLaw 0).prod (Measure.dirac 0) :=
    Measure.compProd_const
  have hmap : ((silentCode n).senderLaw.map Prod.snd) = Measure.dirac 0 := by
    letI : IsProbabilityMeasure (messageLaw 0) := messageLaw_probability 0
    rw [hsender]
    exact Measure.snd_prod (μ := messageLaw 0)
  change Integrable (energy ∘ Prod.snd) (silentCode n).senderLaw ∧
    Integrable energy (Measure.dirac 0) ∧
    (∫ x, energy x.2 ∂(silentCode n).senderLaw) ≤ (n : ℝ) * P ∧
    (∫ j, energy j ∂Measure.dirac 0) ≤ (n : ℝ) * Q
  refine ⟨?_, hdir, ?_, ?_⟩
  · rw [← integrable_map_measure hmeas.aestronglyMeasurable measurable_snd.aemeasurable, hmap]
    exact hdir
  · rw [← integral_map measurable_snd.aemeasurable hmeas.aestronglyMeasurable, hmap, integral_dirac]
    simpa [energy] using mul_nonneg (Nat.cast_nonneg n) hP
  · rw [integral_dirac]
    simpa [energy] using mul_nonneg (Nat.cast_nonneg n) hQ

@[simp]
theorem silentCode_error (n : ℕ) (d : ℝ) : (silentCode n).error d = 0 := by
  unfold Code.error
  have h : {p : Fin ((silentCode n).m + 1) × Block n | (silentCode n).decode p.2 ≠ p.1} = ∅ := by
    ext p
    change (0 : Fin 1) ≠ p.1 ↔ False
    have heq : (0 : Fin 1) = p.1 := Subsingleton.elim _ _
    exact ⟨fun hne => hne heq, False.elim⟩
  rw [h, measure_empty]

@[simp]
theorem silentCode_leakage (n : ℕ) (τ : ℝ) : (silentCode n).leakage τ = 0 := by
  unfold Code.leakage
  let law : Measure (Fin 1 × Block n) := (silentCode n).messageObservation 1 τ
  letI : IsProbabilityMeasure law := inferInstanceAs
    (IsProbabilityMeasure ((silentCode n).messageObservation 1 τ))
  have hprod : law.fst.prod law.snd = law := by
    apply Measure.prod_eq
    intro s t hs ht
    rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
    · simp
    have heq : s = Set.univ := Set.eq_univ_of_forall fun y => by
      rw [Subsingleton.elim y x]
      exact hx
    rw [heq, measure_univ, one_mul, Measure.snd_apply ht, Set.univ_prod]
  change klDiv law (law.fst.prod law.snd) = 0
  rw [hprod, klDiv_self]

inductive Secrecy where
  | weak
  | strong

/-- A helper mode restricts the complete block law. A Gaussian law may have arbitrary mean
and singular or non-diagonal covariance. -/
inductive HelperMode where
  | unrestricted
  | gaussian

def HelperMode.Allows (mode : HelperMode) {n : ℕ} (law : Measure (Block n)) : Prop :=
  match mode with
  | .unrestricted => True
  | .gaussian => IsGaussian law

/-- The exact message count is `floor (exp (n * R))`. For each positive tolerance there are
power-compliant codes at all sufficiently large lengths with both error and the applicable
leakage criterion at most that tolerance. -/
def Achievable (secrecy : Secrecy) (helperMode : HelperMode) (P Q τ d R : ℝ) : Prop :=
  0 ≤ R ∧ ∀ δ : ℝ≥0∞, 0 < δ → ∀ᶠ n : ℕ in atTop,
    ∃ code : Code n, code.m + 1 = ⌊Real.exp ((n : ℝ) * R)⌋₊ ∧
      code.PowerOK P Q ∧ helperMode.Allows code.helper ∧ code.error d ≤ δ ∧
      (match secrecy with
       | .weak => code.leakage τ / (n : ℝ≥0∞)
       | .strong => code.leakage τ) ≤ δ

theorem achievable_zero (secrecy : Secrecy) (mode : HelperMode) {P Q : ℝ}
    (τ d : ℝ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) : Achievable secrecy mode P Q τ d 0 := by
  refine ⟨le_rfl, fun δ _ => Eventually.of_forall fun n => ?_⟩
  have hmode : mode.Allows (silentCode n).helper := by
    cases mode
    · trivial
    · change IsGaussian (Measure.dirac (0 : Block n))
      infer_instance
  refine ⟨silentCode n, by simp [silentCode], silentCode_power n hP hQ, hmode, by simp, ?_⟩
  cases secrecy <;> simp

theorem achievable_weak_of_strong {mode : HelperMode} {P Q τ d R : ℝ}
    (h : Achievable .strong mode P Q τ d R) : Achievable .weak mode P Q τ d R := by
  refine ⟨h.1, fun δ hδ => ?_⟩
  filter_upwards [h.2 δ hδ, eventually_ge_atTop 1] with n hcode hn
  obtain ⟨code, hsize, hp, hmode, herr, hleak⟩ := hcode
  refine ⟨code, hsize, hp, hmode, herr, le_trans ?_ hleak⟩
  have hn' : (1 : ℝ≥0∞) ≤ n := by exact_mod_cast hn
  have hinv : (n : ℝ≥0∞)⁻¹ ≤ 1 := by simpa using ENNReal.inv_le_inv.mpr hn'
  calc
    code.leakage τ / (n : ℝ≥0∞) = code.leakage τ * (n : ℝ≥0∞)⁻¹ := div_eq_mul_inv _ _
    _ ≤ code.leakage τ * 1 := mul_le_mul' le_rfl hinv
    _ = code.leakage τ := mul_one _

/-- The operational capacity as a supremum of nonnegative rates. It lives in `ℝ≥0∞` so
the definition does not assume the converse bound needed to show finiteness. -/
def capacity (secrecy : Secrecy) (mode : HelperMode) (P Q τ d : ℝ) : ℝ≥0∞ :=
  ⨆ (R : ℝ) (_ : Achievable secrecy mode P Q τ d R), ENNReal.ofReal R

theorem rate_le_capacity {secrecy : Secrecy} {mode : HelperMode} {P Q τ d R : ℝ}
    (h : Achievable secrecy mode P Q τ d R) :
    ENNReal.ofReal R ≤ capacity secrecy mode P Q τ d :=
  le_iSup_of_le R (le_iSup_of_le h le_rfl)

theorem strong_capacity_le_weak (mode : HelperMode) (P Q τ d : ℝ) :
    capacity .strong mode P Q τ d ≤ capacity .weak mode P Q τ d := by
  unfold capacity at ⊢
  exact iSup₂_le fun _ h => rate_le_capacity (achievable_weak_of_strong h)

open Lean in
run_cmd do
  for decl in [``Code.messageObservation_fst, ``achievable_zero, ``strong_capacity_le_weak] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.GaussianWiretapHelperJammer.Operational
