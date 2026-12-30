import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Tactic

/-! # Relative-entropy tools

Chain rule against product references, the Pythagorean identity for the product of the
marginals, the supermodularity that expresses strong subadditivity, and the compensation
identity for two-component mixtures. -/

noncomputable section
namespace InfoTheory.PaperProofs.BrascampLiebStabilityExponents
open MeasureTheory ProbabilityTheory InformationTheory Real
open scoped ENNReal

theorem isProb_map {Ω D : Type*} [MeasurableSpace Ω] [MeasurableSpace D] (τ : Measure Ω)
    [IsProbabilityMeasure τ] {f : Ω → D} (hf : Measurable f) : IsProbabilityMeasure (τ.map f) :=
  (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance

section Maps
variable {Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]

theorem klDiv_map_le_of_factor (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : Ω → A} {g : Ω → B} (hg : Measurable g) {h : B → A} (hh : Measurable h)
    (hf : f = h ∘ g) : klDiv (μ.map f) (ν.map f) ≤ klDiv (μ.map g) (ν.map g) := by
  have := (Measure.isProbabilityMeasure_map_iff (μ := μ) hg.aemeasurable).mpr inferInstance
  have := (Measure.isProbabilityMeasure_map_iff (μ := ν) hg.aemeasurable).mpr inferInstance
  rw [hf, ← Measure.map_map hh hg, ← Measure.map_map hh hg]
  exact klDiv_map_le _ _ hh

theorem klDiv_map_congr_factor (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : Ω → A} {g : Ω → B} (hf : Measurable f) (hg : Measurable g)
    {h : B → A} (hh : Measurable h) (hfg : f = h ∘ g)
    {k : A → B} (hk : Measurable k) (hgf : g = k ∘ f) :
    klDiv (μ.map f) (ν.map f) = klDiv (μ.map g) (ν.map g) :=
  le_antisymm (klDiv_map_le_of_factor μ ν hg hh hfg) (klDiv_map_le_of_factor μ ν hf hk hgf)

theorem klDiv_map_equiv (μ ν : Measure A) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (e : A ≃ᵐ B) : klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  have h := klDiv_map_congr_factor μ ν e.measurable measurable_id (f := e) (g := id)
    e.measurable rfl e.symm.measurable (by ext x; simp)
  simpa using h

end Maps

section Chain
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Chain rule: replace the first reference marginal by the true marginal. -/
theorem klDiv_prod_chain_fst [StandardBorelSpace Y] [Nonempty Y] (μ : Measure (X × Y))
    [IsProbabilityMeasure μ] (ρ : Measure X) [IsProbabilityMeasure ρ]
    (σ : Measure Y) [IsProbabilityMeasure σ] :
    klDiv μ (ρ.prod σ) = klDiv μ.fst ρ + klDiv μ (μ.fst.prod σ) := by
  have h := klDiv_compProd_eq_add μ.fst ρ μ.condKernel (Kernel.const X σ)
  rwa [Measure.disintegrate, Measure.compProd_const, Measure.compProd_const] at h

theorem klDiv_prod_chain_snd [StandardBorelSpace X] [Nonempty X] (μ : Measure (X × Y))
    [IsProbabilityMeasure μ] (ρ : Measure X) [IsProbabilityMeasure ρ]
    (σ : Measure Y) [IsProbabilityMeasure σ] :
    klDiv μ (ρ.prod σ) = klDiv μ.snd σ + klDiv μ (ρ.prod μ.snd) := by
  have : IsProbabilityMeasure (μ.map Prod.swap) :=
    (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).mpr inferInstance
  have h := klDiv_prod_chain_fst (μ.map Prod.swap) σ ρ
  rw [Measure.fst_map_swap, ← Measure.prod_swap, ← Measure.prod_swap (μ := ρ)] at h
  have he (τ : Measure (X × Y)) [IsProbabilityMeasure τ] :
      klDiv (μ.map Prod.swap) (τ.map Prod.swap) = klDiv μ τ :=
    klDiv_map_equiv μ τ MeasurableEquiv.prodComm
  rwa [he, he] at h

end Chain

section Supermodular
variable {Ω A B C : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
  [MeasurableSpace C]

/-- Strong subadditivity of differential entropy, in relative form. If `a` is independent of
`(b, c)` under the reference, the relative entropy is supermodular in the observations. -/
theorem klDiv_supermodular [StandardBorelSpace A] [Nonempty A] (μ ν : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {a : Ω → A} {b : Ω → B} {c : Ω → C} (ha : Measurable a) (hb : Measurable b)
    (hc : Measurable c)
    (hind : ν.map (fun x => (a x, (b x, c x))) =
      (ν.map a).prod (ν.map (fun x => (b x, c x)))) :
    klDiv (μ.map (fun x => (a x, c x))) (ν.map (fun x => (a x, c x))) +
      klDiv (μ.map (fun x => (b x, c x))) (ν.map (fun x => (b x, c x))) ≤
    klDiv (μ.map (fun x => (a x, (b x, c x)))) (ν.map (fun x => (a x, (b x, c x)))) +
      klDiv (μ.map c) (ν.map c) := by
  have hbc : Measurable (fun x => (b x, c x)) := hb.prodMk hc
  have hac : Measurable (fun x => (a x, c x)) := ha.prodMk hc
  have habc : Measurable (fun x => (a x, (b x, c x))) := ha.prodMk hbc
  have := isProb_map μ ha; have := isProb_map ν ha; have := isProb_map μ hc; have := isProb_map ν hc
  have := isProb_map μ hbc; have := isProb_map ν hbc; have := isProb_map μ hac; have := isProb_map ν hac
  have := isProb_map μ habc; have := isProb_map ν habc
  let q : A × (B × C) → A × C := fun z => (z.1, z.2.2)
  have hq : Measurable q := by fun_prop
  have hind' : ν.map (fun x => (a x, c x)) = (ν.map a).prod (ν.map c) := by
    have h1 : ν.map (fun x => (a x, c x)) = (ν.map (fun x => (a x, (b x, c x)))).map q := by
      rw [Measure.map_map hq habc]; rfl
    rw [h1, hind]
    have h2 : q = Prod.map id Prod.snd := rfl
    rw [h2, ← Measure.map_prod_map _ _ measurable_id measurable_snd, Measure.map_id,
      Measure.map_map measurable_snd hbc]
    rfl
  have e1 := klDiv_prod_chain_snd (μ.map (fun x => (a x, (b x, c x)))) (ν.map a)
    (ν.map (fun x => (b x, c x)))
  have e2 := klDiv_prod_chain_snd (μ.map (fun x => (a x, c x))) (ν.map a) (ν.map c)
  have s1 : (μ.map (fun x => (a x, (b x, c x)))).snd = μ.map (fun x => (b x, c x)) := by
    rw [Measure.snd, Measure.map_map measurable_snd habc]; rfl
  have s2 : (μ.map (fun x => (a x, c x))).snd = μ.map c := by
    rw [Measure.snd, Measure.map_map measurable_snd hac]; rfl
  rw [s1] at e1
  rw [s2] at e2
  rw [hind, hind', e1, e2]
  have hd : klDiv (μ.map (fun x => (a x, c x))) ((ν.map a).prod (μ.map c)) ≤
      klDiv (μ.map (fun x => (a x, (b x, c x)))) ((ν.map a).prod (μ.map (fun x => (b x, c x)))) := by
    have h := klDiv_map_le (μ.map (fun x => (a x, (b x, c x))))
      ((ν.map a).prod (μ.map (fun x => (b x, c x)))) hq
    have h3 : ((ν.map a).prod (μ.map (fun x => (b x, c x)))).map q =
        (ν.map a).prod (μ.map c) := by
      have h2 : q = Prod.map id Prod.snd := rfl
      rw [h2, ← Measure.map_prod_map _ _ measurable_id measurable_snd, Measure.map_id,
        Measure.map_map measurable_snd hbc]
      rfl
    rw [Measure.map_map hq habc, h3] at h
    exact h
  calc _ = klDiv (μ.map (fun x => (a x, c x))) ((ν.map a).prod (μ.map c)) +
        (klDiv (μ.map c) (ν.map c) + klDiv (μ.map (fun x => (b x, c x)))
          (ν.map (fun x => (b x, c x)))) := by ring
    _ ≤ _ := by
      refine (add_le_add_left hd _).trans_eq ?_
      ring

end Supermodular

section Pi

/-- Pythagorean identity: relative entropy to a product law splits into the total correlation
and the marginal relative entropies. -/
theorem klDiv_pi_eq : ∀ {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    [∀ i, StandardBorelSpace (X i)] [∀ i, Nonempty (X i)]
    (μ : Measure (∀ i, X i)) [IsProbabilityMeasure μ]
    (Q : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (Q i)],
    klDiv μ (Measure.pi Q) = klDiv μ (Measure.pi fun i => μ.map (fun x => x i)) +
      ∑ i, klDiv (μ.map (fun x => x i)) (Q i) := by
  intro n
  induction n with
  | zero =>
    intro X _ _ _ μ _ Q _
    have h (τ : Measure (∀ i, X i)) [IsProbabilityMeasure τ] : τ = Measure.dirac default := by
      ext s _
      rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
      · simp
      · have : s = Set.univ := Set.eq_univ_of_forall fun y => by
          rwa [Subsingleton.elim y x]
        simp [this]
    have (i : Fin 0) : IsProbabilityMeasure (μ.map (fun x : (∀ i, X i) => x i)) := i.elim0
    rw [h (Measure.pi Q), h (Measure.pi fun i => μ.map (fun x => x i))]
    simp
  | succ n ih =>
    intro X _ _ _ μ _ Q _
    let e := MeasurableEquiv.piFinSuccAbove X 0
    let X' : Fin n → Type _ := fun i => X ((0 : Fin (n + 1)).succAbove i)
    have hm (i : Fin (n + 1)) : IsProbabilityMeasure (μ.map (fun x => x i)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).mpr inferInstance
    have : IsProbabilityMeasure (μ.map e) :=
      (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).mpr inferInstance
    let ν : Measure (∀ i, X' i) := (μ.map e).snd
    have hfst : (μ.map e).fst = μ.map (fun x => x 0) := by
      rw [Measure.fst, Measure.map_map measurable_fst e.measurable]; rfl
    have hsnd (i : Fin n) : ν.map (fun x => x i) =
        μ.map (fun x => x ((0 : Fin (n + 1)).succAbove i)) := by
      rw [show ν = (μ.map e).map Prod.snd from rfl,
        Measure.map_map measurable_snd e.measurable,
        Measure.map_map (measurable_pi_apply i) (measurable_snd.comp e.measurable)]
      rfl
    have key (R : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (R i)] :
        klDiv μ (Measure.pi R) = klDiv (μ.map (fun x => x 0)) (R 0) +
          (klDiv ν (Measure.pi fun i : Fin n => R ((0 : Fin (n + 1)).succAbove i)) +
            klDiv (μ.map e) ((μ.map (fun x => x 0)).prod ν)) := by
      rw [← klDiv_map_equiv μ (Measure.pi R) e, (measurePreserving_piFinSuccAbove R 0).map_eq,
        klDiv_prod_chain_fst, hfst, klDiv_prod_chain_snd]
    have : ∀ i, IsProbabilityMeasure (μ.map (fun x : (∀ i, X i) => x i)) := hm
    rw [key Q, key (fun i => μ.map (fun x => x i)), klDiv_self, zero_add, ih ν, Fin.sum_univ_succ]
    simp_rw [hsnd]
    have arith (a b s d : ℝ≥0∞) : a + (b + s + d) = b + d + (a + s) := by ring
    exact arith _ _ _ _

end Pi

section Mixture
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The two-component mixture with weights `1 - ε` and `ε`. -/
def mix (ε : ℝ) (P Q : Measure Ω) : Measure Ω :=
  ENNReal.ofReal (1 - ε) • P + ENNReal.ofReal ε • Q

variable {ε : ℝ} (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem isProbabilityMeasure_mix (h0 : 0 < ε) (h1 : ε < 1) : IsProbabilityMeasure (mix ε P Q) := by
  constructor
  simp only [mix, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by linarith) h0.le]
  simp

theorem map_mix {A : Type*} [MeasurableSpace A] {f : Ω → A} (hf : Measurable f)
    (P Q : Measure Ω) : (mix ε P Q).map f = mix ε (P.map f) (Q.map f) := by
  rw [mix, Measure.map_add _ _ hf, Measure.map_smul _ hf.aemeasurable,
    Measure.map_smul _ hf.aemeasurable]
  rfl

theorem left_le_mix (P Q : Measure Ω) (h1 : ε < 1) :
    P ≤ ENNReal.ofReal (1 - ε)⁻¹ • mix ε P Q := by
  have h : 0 < 1 - ε := by linarith
  calc P = ENNReal.ofReal (1 - ε)⁻¹ • (ENNReal.ofReal (1 - ε) • P) := by
        rw [smul_smul, ← ENNReal.ofReal_mul (inv_nonneg.mpr h.le), inv_mul_cancel₀ h.ne',
          ENNReal.ofReal_one, one_smul]
    _ ≤ _ := by
        gcongr
        exact Measure.le_add_right le_rfl

theorem right_le_mix (P Q : Measure Ω) (h0 : 0 < ε) :
    Q ≤ ENNReal.ofReal ε⁻¹ • mix ε P Q := by
  calc Q = ENNReal.ofReal ε⁻¹ • (ENNReal.ofReal ε • Q) := by
        rw [smul_smul, ← ENNReal.ofReal_mul (inv_nonneg.mpr h0.le), inv_mul_cancel₀ h0.ne',
          ENNReal.ofReal_one, one_smul]
    _ ≤ _ := by
        gcongr
        exact Measure.le_add_left le_rfl

/-- A measure dominated by `K` times a probability measure has relative entropy at most `log K`. -/
theorem klDiv_le_log_of_le (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {K : ℝ} (hK : 1 ≤ K) (h : μ ≤ ENNReal.ofReal K • ν) :
    klDiv μ ν ≤ ENNReal.ofReal (log K) := by
  have hac : μ ≪ ν := (Measure.absolutelyContinuous_of_le h).trans
    (Measure.smul_absolutelyContinuous)
  have hb : ∀ᵐ x ∂ν, μ.rnDeriv ν x ≤ ENNReal.ofReal K := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv _ _)
      fun s hs _ => ?_
    rw [Measure.setLIntegral_rnDeriv hac, setLIntegral_const]
    simpa using h s
  have hb' : ∀ᵐ x ∂μ, llr μ ν x ≤ log K := by
    filter_upwards [hac.ae_le hb, Measure.rnDeriv_pos hac, hac.ae_le (Measure.rnDeriv_lt_top μ ν)]
      with x hx hp ht
    exact log_le_log (ENNReal.toReal_pos hp.ne' ht.ne)
      ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hx).trans_eq
        (ENNReal.toReal_ofReal (by linarith)))
  have hint : Integrable (llr μ ν) μ := by
    rw [← integrable_rnDeriv_mul_log_iff hac]
    have hm : AEStronglyMeasurable (fun x => (μ.rnDeriv ν x).toReal * log (μ.rnDeriv ν x).toReal) ν :=
      ((Measure.measurable_rnDeriv _ _).ennreal_toReal.mul
        (measurable_log.comp (Measure.measurable_rnDeriv _ _).ennreal_toReal)).aestronglyMeasurable
    refine Integrable.of_bound hm (1 + K * log K) ?_
    filter_upwards [hb] with x hx
    have hr0 : 0 ≤ (μ.rnDeriv ν x).toReal := ENNReal.toReal_nonneg
    have hr1 : (μ.rnDeriv ν x).toReal ≤ K := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hx).trans_eq
        (ENNReal.toReal_ofReal (by linarith))
    have hlK : 0 ≤ log K := log_nonneg hK
    set r := (μ.rnDeriv ν x).toReal
    rw [Real.norm_eq_abs, abs_le]
    have hlow : -1 ≤ r * log r := by
      have := klFun_nonneg hr0
      rw [klFun_apply] at this
      linarith
    constructor
    · nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ K) hlK]
    · rcases eq_or_lt_of_le hr0 with h' | h'
      · rw [← h']; simp; nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ K) hlK]
      · have : r * log r ≤ K * log K :=
          (mul_le_mul_of_nonneg_left (log_le_log h' hr1) hr0).trans
            (mul_le_mul_of_nonneg_right hr1 hlK)
        linarith
  rw [klDiv_of_ac_of_integrable hac hint]
  apply ENNReal.ofReal_le_ofReal
  have := integral_mono_ae hint (integrable_const (log K)) hb'
  simpa using this

/-- Joint information carried by the mixture label through the observation, as a real number. -/
def labelInfo (ε : ℝ) (P Q : Measure Ω) : ℝ :=
  (1 - ε) * (klDiv P (mix ε P Q)).toReal + ε * (klDiv Q (mix ε P Q)).toReal

theorem klDiv_left_mix_le (h0 : 0 < ε) (h1 : ε < 1) :
    klDiv P (mix ε P Q) ≤ ENNReal.ofReal (log (1 - ε)⁻¹) :=
  have := isProbabilityMeasure_mix P Q h0 h1
  klDiv_le_log_of_le _ _ ((one_le_inv₀ (by linarith)).mpr (by linarith)) (left_le_mix P Q h1)

theorem klDiv_right_mix_le (h0 : 0 < ε) (h1 : ε < 1) :
    klDiv Q (mix ε P Q) ≤ ENNReal.ofReal (log ε⁻¹) :=
  have := isProbabilityMeasure_mix P Q h0 h1
  klDiv_le_log_of_le _ _ ((one_le_inv₀ h0).mpr h1.le) (right_le_mix P Q h0)

theorem labelInfo_nonneg (h0 : 0 < ε) (h1 : ε < 1) (P Q : Measure Ω) : 0 ≤ labelInfo ε P Q :=
  add_nonneg (mul_nonneg (by linarith) ENNReal.toReal_nonneg)
    (mul_nonneg h0.le ENNReal.toReal_nonneg)

theorem labelInfo_le_binEntropy (h0 : 0 < ε) (h1 : ε < 1) :
    labelInfo ε P Q ≤ binEntropy ε := by
  have a := ENNReal.toReal_mono ENNReal.ofReal_ne_top (klDiv_left_mix_le P Q h0 h1)
  have b := ENNReal.toReal_mono ENNReal.ofReal_ne_top (klDiv_right_mix_le P Q h0 h1)
  rw [ENNReal.toReal_ofReal (log_nonneg ((one_le_inv₀ (by linarith)).mpr (by linarith)))] at a
  rw [ENNReal.toReal_ofReal (log_nonneg ((one_le_inv₀ h0).mpr h1.le))] at b
  unfold labelInfo binEntropy
  have := mul_le_mul_of_nonneg_left a (show 0 ≤ 1 - ε by linarith)
  have := mul_le_mul_of_nonneg_left b h0.le
  linarith

theorem labelInfo_map_le {A : Type*} [MeasurableSpace A] {f : Ω → A} (hf : Measurable f)
    (h0 : 0 < ε) (h1 : ε < 1) :
    labelInfo ε (P.map f) (Q.map f) ≤ labelInfo ε P Q := by
  have := isProbabilityMeasure_mix P Q h0 h1
  unfold labelInfo
  rw [← map_mix hf]
  have a := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (klDiv_left_mix_le P Q h0 h1)) (klDiv_map_le P (mix ε P Q) hf)
  have b := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (klDiv_right_mix_le P Q h0 h1)) (klDiv_map_le Q (mix ε P Q) hf)
  have := mul_le_mul_of_nonneg_left a (show 0 ≤ 1 - ε by linarith)
  have := mul_le_mul_of_nonneg_left b h0.le
  linarith

/-- Compensation identity for a two-component mixture. -/
theorem klDiv_mix (R : Measure Ω) [IsProbabilityMeasure R] (h0 : 0 < ε) (h1 : ε < 1)
    (hP : klDiv P R ≠ ∞) (hQ : klDiv Q R ≠ ∞) :
    klDiv (mix ε P Q) R ≠ ∞ ∧
      (klDiv (mix ε P Q) R).toReal =
        (1 - ε) * (klDiv P R).toReal + ε * (klDiv Q R).toReal - labelInfo ε P Q := by
  have := isProbabilityMeasure_mix P Q h0 h1
  obtain ⟨aP, iP⟩ := klDiv_ne_top_iff.mp hP
  obtain ⟨aQ, iQ⟩ := klDiv_ne_top_iff.mp hQ
  set M := mix ε P Q with hMdef
  have aM : M ≪ R := by
    refine Measure.AbsolutelyContinuous.add_left ?_ ?_
    · exact (Measure.smul_absolutelyContinuous).trans aP
    · exact (Measure.smul_absolutelyContinuous).trans aQ
  have hPM := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (klDiv_left_mix_le P Q h0 h1)
  have hQM := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (klDiv_right_mix_le P Q h0 h1)
  obtain ⟨aPM, iPM⟩ := klDiv_ne_top_iff.mp hPM
  obtain ⟨aQM, iQM⟩ := klDiv_ne_top_iff.mp hQM
  have split (T : Measure Ω) [IsProbabilityMeasure T] (hT : T ≪ M) :
      llr M R =ᵐ[T] fun x => llr T R x - llr T M x := by
    filter_upwards [(hT.trans aM).ae_le (Measure.rnDeriv_mul_rnDeriv (κ := R) hT),
      Measure.rnDeriv_pos hT, hT.ae_le (Measure.rnDeriv_lt_top T M),
      hT.ae_le (Measure.rnDeriv_pos aM), (hT.trans aM).ae_le (Measure.rnDeriv_lt_top M R)]
      with x hx p1 t1 p2 t2
    simp only [llr_def]
    rw [← hx, Pi.mul_apply, ENNReal.toReal_mul,
      log_mul (ENNReal.toReal_pos p1.ne' t1.ne).ne' (ENNReal.toReal_pos p2.ne' t2.ne).ne']
    ring
  have jP : Integrable (llr M R) P := (iP.sub iPM).congr (split P aPM).symm
  have jQ : Integrable (llr M R) Q := (iQ.sub iQM).congr (split Q aQM).symm
  have jM : Integrable (llr M R) M :=
    (jP.smul_measure ENNReal.ofReal_ne_top).add_measure (jQ.smul_measure ENNReal.ofReal_ne_top)
  have hne : klDiv M R ≠ ∞ := klDiv_ne_top aM jM
  refine ⟨hne, ?_⟩
  have E {S T : Measure Ω} [IsProbabilityMeasure S] [IsProbabilityMeasure T] (h : S ≪ T) :
      (klDiv S T).toReal = ∫ x, llr S T x ∂S := toReal_klDiv_of_measure_eq h (by simp)
  have vP : ∫ x, llr M R x ∂P = (klDiv P R).toReal - (klDiv P M).toReal := by
    rw [integral_congr_ae (split P aPM), integral_sub iP iPM, E aP, E aPM]
  have vQ : ∫ x, llr M R x ∂Q = (klDiv Q R).toReal - (klDiv Q M).toReal := by
    rw [integral_congr_ae (split Q aQM), integral_sub iQ iQM, E aQ, E aQM]
  rw [E aM]
  have : ∫ x, llr M R x ∂M = (1 - ε) * ∫ x, llr M R x ∂P + ε * ∫ x, llr M R x ∂Q := by
    conv_lhs => rw [show (∫ x, llr M R x ∂M) = ∫ x, llr M R x ∂(ENNReal.ofReal (1 - ε) • P +
      ENNReal.ofReal ε • Q) from rfl]
    rw [integral_add_measure (jP.smul_measure ENNReal.ofReal_ne_top)
      (jQ.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal h0.le, smul_eq_mul, smul_eq_mul]
  rw [this, vP, vQ]
  unfold labelInfo
  ring

theorem labelInfo_self (h0 : 0 < ε) (h1 : ε < 1) : labelInfo ε P P = 0 := by
  have : mix ε P P = P := by
    rw [mix, ← add_smul, ← ENNReal.ofReal_add (by linarith) h0.le]
    simp
  simp [labelInfo, this]

/-- Mutually singular components reveal the label. -/
theorem labelInfo_of_singular (h0 : 0 < ε) (h1 : ε < 1) {s : Set Ω} (hs : MeasurableSet s)
    (hPs : P s = 0) (hQs : Q sᶜ = 0) : labelInfo ε P Q = binEntropy ε := by
  have := isProbabilityMeasure_mix P Q h0 h1
  have key (T S : Measure Ω) [IsProbabilityMeasure T] [IsProbabilityMeasure S] {w : ℝ}
      (hw : 0 < w) (t : Set Ω) (ht : MeasurableSet t) (hT : T tᶜ = 0)
      (hd : ∀ u, MeasurableSet u → u ⊆ t → S u = ENNReal.ofReal w * T u) :
      (klDiv T S).toReal = log w⁻¹ := by
    have hTd : T = S.withDensity (t.indicator fun _ => ENNReal.ofReal w⁻¹) := by
      ext u hu
      rw [withDensity_indicator ht, withDensity_const, Measure.smul_apply,
        Measure.restrict_apply hu, hd _ (hu.inter ht) Set.inter_subset_right, smul_eq_mul,
        ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hw.le), inv_mul_cancel₀ hw.ne',
        ENNReal.ofReal_one, one_mul]
      refine le_antisymm ?_ (measure_mono Set.inter_subset_left)
      calc T u ≤ T (u ∩ t) + T (u ∩ tᶜ) := measure_le_inter_add_diff T u t
        _ = T (u ∩ t) := by rw [measure_mono_null Set.inter_subset_right hT, add_zero]
    have hac : T ≪ S := by
      conv_lhs => rw [hTd]
      exact withDensity_absolutelyContinuous _ _
    rw [toReal_klDiv_of_measure_eq hac (by simp)]
    have : llr T S =ᵐ[T] fun _ => log w⁻¹ := by
      have h1 := Measure.rnDeriv_withDensity S
        (f := t.indicator fun _ => ENNReal.ofReal w⁻¹) (measurable_const.indicator ht)
      rw [← hTd] at h1
      have h2 : ∀ᵐ x ∂T, x ∈ t := by rw [ae_iff]; exact hT
      filter_upwards [hac.ae_le h1, h2] with x hx hxt
      rw [llr_def]
      simp only
      rw [hx, Set.indicator_of_mem hxt, ENNReal.toReal_ofReal (inv_nonneg.mpr hw.le)]
    rw [integral_congr_ae this]
    simp
  unfold labelInfo binEntropy
  rw [key P (mix ε P Q) (show 0 < 1 - ε by linarith) sᶜ hs.compl (by simpa using hPs)
      (fun u _ hu => by simp [mix, measure_mono_null hu hQs]),
    key Q (mix ε P Q) h0 s hs hQs
      (fun u _ hu => by simp [mix, measure_mono_null hu hPs])]
  ring

end Mixture

end InfoTheory.PaperProofs.BrascampLiebStabilityExponents
