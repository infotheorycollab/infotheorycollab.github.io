import InfoTheory.PaperProofs.ComputeAndForwardMacBoundsSupport.GaussianTools
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Compute-and-Forward Symmetric Gaussian MAC Model, Fano Inequality, and Capacity

Defines:
- `unifM α`: uniform probability measure on a nonempty finite type `α`.
- `MACCode G n`: length-`n` randomized MAC computation code over any finite group `(G, ·)`
  with private encoder randomness `(Ω₁, ν₁), (Ω₂, ν₂)` and measurable encoders/decoder.
- `MACCode.PowerLE c P`: expected average power constraint `(1/n) E[‖Xᵢ‖²] ≤ P`.
- `MACCode.MI_UY c`, `MACCode.RMI c`, `Cap x := ½ ln(1 + x)`, `MACCode.deficit c P`.
- `MACCode.fano`: finite-group Fano inequality (eq. (3) of the paper).
- `AchievableFp`, `Ccomp`, `AchievableGroup`, `CcompGroup`, and `Ccomp_le_of_RMI_le`.
-/

open MeasureTheory ProbabilityTheory Real InformationTheory
open scoped ENNReal NNReal BigOperators
open InfoTheory.PaperProofs.TwoWayRelayStrictConverse

namespace InfoTheory.PaperProofs.ComputeAndForwardMacBounds

/-! ### Uniform probability measure on a finite type -/

/-- Uniform probability measure on a finite measurable space. -/
noncomputable def unifM (α : Type*) [Fintype α] [MeasurableSpace α] : Measure α :=
  (Fintype.card α : ℝ≥0∞)⁻¹ • Measure.count

lemma isProb_unifM (α : Type*) [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] : IsProbabilityMeasure (unifM α) := ⟨by
  unfold unifM
  rw [Measure.smul_apply, smul_eq_mul, Measure.count_apply MeasurableSet.univ, Set.encard_univ,
    ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)⟩

lemma lintegral_unifM {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (f : α → ℝ≥0∞) :
    ∫⁻ x, f x ∂(unifM α) = (Fintype.card α : ℝ≥0∞)⁻¹ * ∑ x, f x := by
  unfold unifM
  rw [lintegral_smul_measure, lintegral_count, tsum_fintype, smul_eq_mul]

lemma integral_unifM {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (f : α → ℝ) :
    ∫ x, f x ∂(unifM α) = (Fintype.card α : ℝ)⁻¹ * ∑ x, f x := by
  haveI := isProb_unifM α
  rw [integral_fintype Integrable.of_finite, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [Measure.real, unifM, Measure.count_singleton']

lemma unifM_prod_eq {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [MeasurableSpace β] [DiscreteMeasurableSpace β] :
    (unifM α).prod (unifM β) = unifM (α × β) := by
  haveI := isProb_unifM α
  haveI := isProb_unifM β
  refine Measure.ext fun s hs => ?_
  rw [← lintegral_indicator_one hs]
  change ∫⁻ p, s.indicator (fun _ => (1 : ℝ≥0∞)) p ∂((unifM α).prod (unifM β)) = unifM (α × β) s
  rw [lintegral_prod _ (measurable_const.indicator hs).aemeasurable, lintegral_unifM]
  simp_rw [lintegral_unifM]
  rw [← lintegral_indicator_one hs, lintegral_unifM, Fintype.card_prod, Nat.cast_mul,
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      (Or.inl (ENNReal.natCast_ne_top _)),
    ← Finset.mul_sum, Fintype.sum_prod_type, mul_assoc]
  rfl

/-! ### Channel capacity function `C(x) = ½ ln(1 + x)` -/

/-- Point-to-point Gaussian capacity in nats: `C(x) = ½ ln(1 + x)`. -/
noncomputable def Cap (x : ℝ) : ℝ := (1 / 2 : ℝ) * Real.log (1 + x)

lemma Cap_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Cap x := by
  unfold Cap
  exact mul_nonneg (by positivity) (Real.log_nonneg (by linarith))

lemma Cap_pos {x : ℝ} (hx : 0 < x) : 0 < Cap x := by
  unfold Cap
  exact mul_pos (by positivity) (Real.log_pos (by linarith))

lemma gaussEnt_sub_gaussEnt_one (n : ℕ) {v : ℝ} (hv : 0 < v) :
    gaussEnt n v - gaussEnt n 1 = (n : ℝ) / 2 * Real.log v := by
  unfold gaussEnt
  have h1 : 2 * π * Real.exp 1 * v = (2 * π * Real.exp 1 * 1) * v := by ring
  rw [h1, Real.log_mul (by positivity) hv.ne']
  ring

lemma gaussEnt_B_sub_one (n : ℕ) {P : ℝ} (hP : 0 < P) :
    gaussEnt n (1 + P) - gaussEnt n 1 = (n : ℝ) * Cap P := by
  rw [gaussEnt_sub_gaussEnt_one n (by linarith), Cap]; ring

/-! ### Compute-and-Forward MAC Code -/

/-- A length-`n` randomized MAC computation code over a finite group `(G, ·)` with private
encoder randomness `(Ω₁, ν₁)` and `(Ω₂, ν₂)`. -/
structure MACCode (G : Type) [Group G] [Fintype G] (n : ℕ) where
  Ω₁ : Type
  Ω₂ : Type
  instM₁ : MeasurableSpace Ω₁
  instM₂ : MeasurableSpace Ω₂
  ν₁ : Measure Ω₁
  ν₂ : Measure Ω₂
  instP₁ : IsProbabilityMeasure ν₁
  instP₂ : IsProbabilityMeasure ν₂
  f₁ : G → Ω₁ → V n
  f₂ : G → Ω₂ → V n
  g : V n → G
  mf₁ : ∀ w, Measurable (f₁ w)
  mf₂ : ∀ w, Measurable (f₂ w)
  mg : ∀ u : G, MeasurableSet (g ⁻¹' {u})

attribute [instance] MACCode.instM₁ MACCode.instM₂ MACCode.instP₁ MACCode.instP₂

namespace MACCode

variable {G : Type} [Group G] [Fintype G] {n : ℕ} (c : MACCode G n)

/-- Discrete measurable space on the finite group `G`. -/
local instance : MeasurableSpace G := ⊤
local instance : DiscreteMeasurableSpace G := ⟨fun _ => trivial⟩
local instance : Nonempty G := ⟨1⟩

lemma measurable_g : Measurable c.g := by
  intro s _
  have hs : c.g ⁻¹' s = ⋃ u ∈ s, c.g ⁻¹' {u} := by ext y; simp
  rw [hs]
  exact MeasurableSet.biUnion (Set.to_countable s) fun u _ => c.mg u

lemma measurable_f₁_pair : Measurable (fun p : G × c.Ω₁ => c.f₁ p.1 p.2) :=
  measurable_from_prod_countable_right c.mf₁

lemma measurable_f₂_pair : Measurable (fun p : G × c.Ω₂ => c.f₂ p.1 p.2) :=
  measurable_from_prod_countable_right c.mf₂

/-- Marginal law of encoder 1's channel input `X₁ = f₁(W₁, Θ₁)`. -/
noncomputable def X₁Law : Measure (V n) :=
  ((unifM G).prod c.ν₁).map (fun p => c.f₁ p.1 p.2)

/-- Marginal law of encoder 2's channel input `X₂ = f₂(W₂, Θ₂)`. -/
noncomputable def X₂Law : Measure (V n) :=
  ((unifM G).prod c.ν₂).map (fun p => c.f₂ p.1 p.2)

lemma isProb_X₁Law : IsProbabilityMeasure c.X₁Law := by
  haveI := isProb_unifM G
  exact ⟨by rw [X₁Law, Measure.map_apply c.measurable_f₁_pair MeasurableSet.univ]; simp⟩

lemma isProb_X₂Law : IsProbabilityMeasure c.X₂Law := by
  haveI := isProb_unifM G
  exact ⟨by rw [X₂Law, Measure.map_apply c.measurable_f₂_pair MeasurableSet.univ]; simp⟩

/-- Expected average power constraint `(1/n) E[‖Xᵢ‖²] ≤ P` for `i = 1, 2`. -/
structure PowerLE (P : ℝ) : Prop where
  hm₁ : HasFinSecMom c.X₁Law
  hm₂ : HasFinSecMom c.X₂Law
  p₁ : secMom c.X₁Law ≤ n * P
  p₂ : secMom c.X₂Law ≤ n * P

/-- Law of `S = X₁ + X₂`. -/
noncomputable def sumLaw : Measure (V n) :=
  (c.X₁Law.prod c.X₂Law).map (fun p => p.1 + p.2)

/-- Conditional law of `S = X₁ + X₂` given `U = W₁ * W₂ = u`. -/
noncomputable def condSumLaw (u : G) : Measure (V n) :=
  ((unifM G).prod (c.ν₁.prod c.ν₂)).map (fun p => c.f₁ (u * p.1⁻¹) p.2.1 + c.f₂ p.1 p.2.2)

/-- Joint law of `((W₁, W₂), (Θ₁, Θ₂), Z)` on `(G × G) × (Ω₁ × Ω₂) × V n`. -/
noncomputable def jointLaw : Measure ((G × G) × (c.Ω₁ × c.Ω₂) × V n) :=
  (unifM (G × G)).prod ((c.ν₁.prod c.ν₂).prod (gam n 1))

lemma isProb_jointLaw : IsProbabilityMeasure c.jointLaw := by
  haveI := isProb_unifM (G × G)
  unfold jointLaw; infer_instance

/-- Target group product `U = W₁ * W₂`. -/
def U_rv (ω : (G × G) × (c.Ω₁ × c.Ω₂) × V n) : G := ω.1.1 * ω.1.2

/-- Channel output `Y = X₁ + X₂ + Z`. -/
def Y_rv (ω : (G × G) × (c.Ω₁ × c.Ω₂) × V n) : V n :=
  c.f₁ ω.1.1 ω.2.1.1 + c.f₂ ω.1.2 ω.2.1.2 + ω.2.2

lemma measurable_U_rv : Measurable c.U_rv := by
  have hmul : Measurable (fun p : G × G => p.1 * p.2) :=
    measurable_from_prod_countable_right fun _ => measurable_of_countable _
  exact hmul.comp measurable_fst

lemma measurable_Y_rv : Measurable c.Y_rv := by
  have h1 : Measurable (fun ω : (G × G) × (c.Ω₁ × c.Ω₂) × V n => c.f₁ ω.1.1 ω.2.1.1) :=
    c.measurable_f₁_pair.comp ((measurable_fst.comp measurable_fst).prodMk
      (measurable_fst.comp (measurable_fst.comp measurable_snd)))
  have h2 : Measurable (fun ω : (G × G) × (c.Ω₁ × c.Ω₂) × V n => c.f₂ ω.1.2 ω.2.1.2) :=
    c.measurable_f₂_pair.comp ((measurable_snd.comp measurable_fst).prodMk
      (measurable_snd.comp (measurable_fst.comp measurable_snd)))
  exact (h1.add h2).add (measurable_snd.comp measurable_snd)

/-- Decoding error probability `P_e = Pr[g(Y) ≠ U]`. -/
noncomputable def perr : ℝ :=
  (c.jointLaw {ω | c.g (c.Y_rv ω) ≠ c.U_rv ω}).toReal

lemma perr_nonneg : 0 ≤ c.perr := ENNReal.toReal_nonneg

lemma perr_le_one : c.perr ≤ 1 := by
  haveI := c.isProb_jointLaw
  unfold perr
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

/-- Mutual information `I(U; Y) = ln |G| - H(U | Y)` in nats. -/
noncomputable def MI_UY : ℝ :=
  haveI := c.isProb_jointLaw
  Real.log (Fintype.card G) - condEnt c.jointLaw c.U_rv c.Y_rv

/-- Mutual information rate `R_MI = I(U; Y) / n` in nats per channel use. -/
noncomputable def RMI : ℝ := c.MI_UY / (n : ℝ)

/-- Cut-set deficit `δ = C(P) - R_MI` in nats per channel use. -/
noncomputable def deficit (P : ℝ) : ℝ := Cap P - c.RMI

/-- **Fano's inequality (eq. (3))**: `(1 - P_e) (ln |G| / n) ≤ R_MI + ln 2 / n` for `|G| ≥ 2`. -/
theorem fano (hG : 2 ≤ Fintype.card G) (hn : 0 < n) :
    (1 - c.perr) * (Real.log (Fintype.card G) / (n : ℝ)) ≤ c.RMI + Real.log 2 / (n : ℝ) := by
  classical
  haveI := c.isProb_jointLaw
  have hcard : (2 : ℝ) ≤ Fintype.card G := Nat.cast_le.mpr hG
  have hcard1 : (1 : ℝ) ≤ (Fintype.card G : ℝ) - 1 := by linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  -- Step 1: H(U | Y) ≤ H(U | g(Y)) by data processing
  have hdp : condEnt c.jointLaw c.U_rv c.Y_rv ≤
      condEnt c.jointLaw c.U_rv (fun ω => c.g (c.Y_rv ω)) :=
    condEnt_le_comp c.measurable_U_rv c.measurable_Y_rv c.measurable_g
  -- Step 2: H(U | g(Y)) ≤ ln 2 + P_e * ln |G|
  have hfano_ent : condEnt c.jointLaw c.U_rv (fun ω => c.g (c.Y_rv ω)) ≤
      Real.log 2 + c.perr * Real.log (Fintype.card G) := by
    set pe := c.perr with hpe
    have hpe0 : 0 ≤ pe := c.perr_nonneg
    have hpe1 : pe ≤ 1 := c.perr_le_one
    set E : Set ((G × G) × (c.Ω₁ × c.Ω₂) × V n) := {ω | c.g (c.Y_rv ω) ≠ c.U_rv ω} with hE
    have hEm : MeasurableSet E :=
      (measurableSet_eq_fun (c.measurable_g.comp c.measurable_Y_rv) c.measurable_U_rv).compl
    have hmuE : c.jointLaw E = ENNReal.ofReal pe := by
      rw [hpe, perr, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have hmuEc : c.jointLaw Eᶜ = ENNReal.ofReal (1 - pe) := by
      rw [measure_compl hEm (measure_ne_top _ _), measure_univ, hmuE,
        ENNReal.ofReal_sub _ hpe0, ENNReal.ofReal_one]
    -- Case split on pe = 0, pe = 1, or 0 < pe < 1
    rcases hpe0.eq_or_lt with h0 | hpos
    · -- pe = 0: U = g(Y) a.e., so H(U | g(Y)) ≤ 0 ≤ ln 2
      have hae : ∀ᵐ ω ∂c.jointLaw, c.g (c.Y_rv ω) = c.U_rv ω := by
        rw [ae_iff]
        have hzero : c.jointLaw E = 0 := by rw [hmuE, ← h0, ENNReal.ofReal_zero]
        exact hzero
      have htest := condEnt_le_of_test (μ := c.jointLaw) (U := c.U_rv)
        (O := fun ω => c.g (c.Y_rv ω)) c.measurable_U_rv
        (c.measurable_g.comp c.measurable_Y_rv)
        (F := fun u uhat => if u = uhat then (1 : ℝ) else 0)
        (fun _ => measurable_of_countable _)
        (fun u uhat => by split_ifs <;> norm_num)
        (fun uhat => by simp)
        (hae.mono fun ω hω => by simp [hω])
        ((integrable_const (0 : ℝ)).congr (hae.mono fun ω hω => by simp [hω]))
      have hint0 : ∫ ω, Real.log (if c.U_rv ω = c.g (c.Y_rv ω) then (1 : ℝ) else 0) ∂c.jointLaw = 0 := by
        rw [integral_congr_ae (hae.mono fun ω hω =>
          show Real.log (if c.U_rv ω = c.g (c.Y_rv ω) then (1 : ℝ) else 0) = 0 by simp [hω])]
        simp
      rw [hint0, neg_zero] at htest
      have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      rw [← h0, zero_mul, add_zero]
      linarith
    · rcases hpe1.eq_or_lt with h1 | hlt1
      · -- pe = 1: use uniform test distribution 1/|G|
        have htest := condEnt_le_of_test (μ := c.jointLaw) (U := c.U_rv)
          (O := fun ω => c.g (c.Y_rv ω)) c.measurable_U_rv
          (c.measurable_g.comp c.measurable_Y_rv)
          (F := fun _ _ => (Fintype.card G : ℝ)⁻¹)
          (fun _ => measurable_const)
          (fun _ _ => by positivity)
          (fun _ => by simp)
          (ae_of_all _ fun _ => by positivity)
          (integrable_const _)
        simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, Real.log_inv, neg_neg] at htest
        have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        rw [h1, one_mul]; linarith
      · -- 0 < pe < 1: standard Fano test distribution
        have h1m : 0 < 1 - pe := by linarith
        have hgm1 : 0 < (Fintype.card G : ℝ) - 1 := by linarith
        let F : G → G → ℝ := fun u uhat =>
          if u = uhat then 1 - pe else pe / ((Fintype.card G : ℝ) - 1)
        have hFpos : ∀ u uhat, 0 < F u uhat := fun u uhat => by
          dsimp only [F]; split_ifs <;> positivity
        have hFsum : ∀ uhat, ∑ u : G, F u uhat = 1 := fun uhat => by
          dsimp only [F]
          rw [Finset.sum_ite, Finset.filter_eq' Finset.univ uhat]
          simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_singleton,
            nsmul_eq_mul, Nat.cast_one, one_mul]
          have hcard_ne : (Finset.filter (fun x : G => x ≠ uhat) Finset.univ).card =
              Fintype.card G - 1 := by
            rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ uhat), Finset.card_univ]
          rw [hcard_ne, Nat.cast_sub (by omega : 1 ≤ Fintype.card G), Nat.cast_one]
          field_simp [hgm1.ne']
          ring
        have hFint : Integrable (fun ω => Real.log (F (c.U_rv ω) (c.g (c.Y_rv ω)))) c.jointLaw := by
          have hbdd : ∀ ω, |Real.log (F (c.U_rv ω) (c.g (c.Y_rv ω)))| ≤
              |Real.log (1 - pe)| + |Real.log (pe / ((Fintype.card G : ℝ) - 1))| := fun ω => by
            dsimp only [F]
            split_ifs
            · linarith [abs_nonneg (Real.log (pe / ((Fintype.card G : ℝ) - 1)))]
            · linarith [abs_nonneg (Real.log (1 - pe))]
          refine (integrable_const _).mono'
            ((measurable_eval_finite (fun _ => measurable_of_countable _)
              c.measurable_U_rv (c.measurable_g.comp c.measurable_Y_rv)).log.aestronglyMeasurable)
            (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hbdd ω)
        have htest := condEnt_le_of_test (μ := c.jointLaw) (U := c.U_rv)
          (O := fun ω => c.g (c.Y_rv ω)) c.measurable_U_rv
          (c.measurable_g.comp c.measurable_Y_rv) (fun _ => measurable_of_countable _)
          (fun u uhat => (hFpos u uhat).le) (fun uhat => (hFsum uhat).le)
          (ae_of_all _ fun ω => hFpos _ _) hFint
        have hval : ∫ ω, Real.log (F (c.U_rv ω) (c.g (c.Y_rv ω))) ∂c.jointLaw =
            (1 - pe) * Real.log (1 - pe) + pe * Real.log (pe / ((Fintype.card G : ℝ) - 1)) := by
          have hrew : (fun ω => Real.log (F (c.U_rv ω) (c.g (c.Y_rv ω)))) =
              fun ω => Eᶜ.indicator (fun _ => Real.log (1 - pe)) ω +
                E.indicator (fun _ => Real.log (pe / ((Fintype.card G : ℝ) - 1))) ω := by
            funext ω
            dsimp only [F, E]
            by_cases h : c.U_rv ω = c.g (c.Y_rv ω)
            · have hmem : ω ∈ {ω | c.g (c.Y_rv ω) ≠ c.U_rv ω}ᶜ := by simp [h]
              have hnot : ω ∉ {ω | c.g (c.Y_rv ω) ≠ c.U_rv ω} := by simp [h]
              rw [if_pos h, Set.indicator_of_mem hmem, Set.indicator_of_notMem hnot, add_zero]
            · have hmem : ω ∈ {ω | c.g (c.Y_rv ω) ≠ c.U_rv ω} := fun heq => h heq.symm
              have hnot : ω ∉ {ω | c.g (c.Y_rv ω) ≠ c.U_rv ω}ᶜ := by simp [hmem]
              rw [if_neg h, Set.indicator_of_notMem hnot, Set.indicator_of_mem hmem, zero_add]
          rw [hrew, integral_add ((integrable_const _).indicator hEm.compl)
            ((integrable_const _).indicator hEm),
            integral_indicator_const _ hEm.compl, integral_indicator_const _ hEm]
          simp only [Measure.real, hmuEc, hmuE, ENNReal.toReal_ofReal h1m.le,
            ENNReal.toReal_ofReal hpe0, smul_eq_mul]
        rw [hval] at htest
        -- Now show: -(1-pe) ln(1-pe) - pe ln pe ≤ ln 2 and ln(|G|-1) ≤ ln |G|
        have hbin : -((1 - pe) * Real.log (1 - pe) + pe * Real.log pe) ≤ Real.log 2 := by
          have h1 : (1 - pe) * Real.log (1 / (2 * (1 - pe))) ≤ (1 - pe) * (1 / (2 * (1 - pe)) - 1) :=
            mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity)) h1m.le
          have h2 : pe * Real.log (1 / (2 * pe)) ≤ pe * (1 / (2 * pe) - 1) :=
            mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity)) hpe0
          have hl1 : Real.log (1 / (2 * (1 - pe))) = -Real.log 2 - Real.log (1 - pe) := by
            rw [one_div, Real.log_inv, Real.log_mul (by norm_num) h1m.ne']; ring
          have hl2 : Real.log (1 / (2 * pe)) = -Real.log 2 - Real.log pe := by
            rw [one_div, Real.log_inv, Real.log_mul (by norm_num) hpos.ne']; ring
          rw [hl1] at h1; rw [hl2] at h2
          have hr1 : (1 - pe) * (1 / (2 * (1 - pe)) - 1) = 1 / 2 - (1 - pe) := by
            field_simp [h1m.ne']
          have hr2 : pe * (1 / (2 * pe) - 1) = 1 / 2 - pe := by
            field_simp [hpos.ne']
          rw [hr1] at h1; rw [hr2] at h2
          linarith
        have hlog_sub : Real.log (pe / ((Fintype.card G : ℝ) - 1)) =
            Real.log pe - Real.log ((Fintype.card G : ℝ) - 1) :=
          Real.log_div hpos.ne' hgm1.ne'
        have hlog_le : Real.log ((Fintype.card G : ℝ) - 1) ≤ Real.log (Fintype.card G) :=
          Real.log_le_log hgm1 (by linarith)
        rw [hlog_sub] at htest
        nlinarith
  -- Combine Steps 1 and 2
  unfold RMI MI_UY
  rw [← add_div, mul_div_assoc', div_le_div_iff_of_pos_right hn_pos]
  linarith

end MACCode

/-! ### Achievability and Computation Capacity -/

/-- A length-`n` MAC computation code over an arbitrary finite group `G` (`|G| ≥ 2`) achieving
rate at least `R - ε` bits, power `≤ P`, and error `≤ ε`. -/
def GoodCodeGroup (P R ε : ℝ) (n : ℕ) : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : Fintype G) (c : MACCode G n),
    2 ≤ Fintype.card G ∧ R - ε ≤ Real.logb 2 (Fintype.card G) / (n : ℝ) ∧
      c.PowerLE P ∧ c.perr ≤ ε

/-- A length-`n` MAC computation code over `(𝔽_p^k, +)` (as a multiplicative group) achieving
rate at least `R - ε` bits, power `≤ P`, and error `≤ ε`. -/
def GoodCodeFp (P R ε : ℝ) (n : ℕ) : Prop :=
  ∃ (p k : ℕ) (_ : Fact (Nat.Prime p)) (_ : 1 ≤ k)
    (c : MACCode (Multiplicative (Fin k → ZMod p)) n),
    R - ε ≤ (k : ℝ) / (n : ℝ) * Real.logb 2 p ∧ c.PowerLE P ∧ c.perr ≤ ε

/-- Rate `R ≥ 0` (bits per use) is achievable over arbitrary finite groups. -/
def AchievableGroup (P R : ℝ) : Prop :=
  0 ≤ R ∧ ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀, GoodCodeGroup P R ε n

/-- Rate `R ≥ 0` (bits per use) is achievable over `𝔽_p^k`. -/
def AchievableFp (P R : ℝ) : Prop :=
  0 ≤ R ∧ ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀, GoodCodeFp P R ε n

/-- Computation capacity `C_comp(P)` over `𝔽_p^k` (bits per channel use). -/
noncomputable def Ccomp (P : ℝ) : ℝ := sSup {R | AchievableFp P R}

/-- Computation capacity over arbitrary finite groups (bits per channel use). -/
noncomputable def CcompGroup (P : ℝ) : ℝ := sSup {R | AchievableGroup P R}

lemma goodCodeFp_imp_group {P R ε : ℝ} {n : ℕ} (h : GoodCodeFp P R ε n) :
    GoodCodeGroup P R ε n := by
  obtain ⟨p, k, hp, hk, c, hrate, hpow, herr⟩ := h
  refine ⟨Multiplicative (Fin k → ZMod p), inferInstance, inferInstance, c, ?_, ?_, hpow, herr⟩
  · have hcard : Fintype.card (Multiplicative (Fin k → ZMod p)) = p ^ k := by
      simp [Fintype.card_pi, ZMod.card]
    rw [hcard]
    calc 2 ≤ p := hp.out.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ k := Nat.pow_le_pow_right hp.out.pos hk
  · have hcard : (Fintype.card (Multiplicative (Fin k → ZMod p)) : ℝ) = (p : ℝ) ^ k := by
      simp [Fintype.card_pi, ZMod.card]
    rw [hcard, Real.logb_pow]
    have heq : (k : ℝ) * Real.logb 2 p / (n : ℝ) = (k : ℝ) / (n : ℝ) * Real.logb 2 p := by ring
    linarith

lemma achievableFp_imp_group {P R : ℝ} (h : AchievableFp P R) : AchievableGroup P R :=
  ⟨h.1, fun ε hε => let ⟨n₀, hn₀⟩ := h.2 ε hε; ⟨n₀, fun n hn => goodCodeFp_imp_group (hn₀ n hn)⟩⟩

/-- Passing a blocklength-independent mutual-information converse `R_MI ≤ B₀` to `C_comp(P) ≤ B₀ / ln 2`
(both over `𝔽_p^k` and over arbitrary finite groups). -/
theorem CcompGroup_le_of_RMI_le {P B₀ : ℝ} (hB₀ : 0 ≤ B₀)
    (hconv : ∀ (n : ℕ) (G : Type) [Group G] [Fintype G] (c : MACCode G n),
      0 < n → 2 ≤ Fintype.card G → c.PowerLE P → c.RMI ≤ B₀) :
    CcompGroup P ≤ B₀ / Real.log 2 ∧ Ccomp P ≤ B₀ / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbound : ∀ R, AchievableGroup P R → R ≤ B₀ / Real.log 2 := by
    intro R ⟨_, hach⟩
    by_contra hlt
    push_neg at hlt
    set δ := R - B₀ / Real.log 2
    have hδ : 0 < δ := by linarith
    set ε := min (1 / 2) (δ / (2 * (R + 2)))
    have hε : 0 < ε := by
      have hRpos : 0 < R + 2 := by
        have : 0 ≤ B₀ / Real.log 2 := div_nonneg hB₀ hlog2.le
        linarith
      exact lt_min (by norm_num) (div_pos hδ (by positivity))
    have hε12 : ε ≤ 1 / 2 := min_le_left _ _
    have hε2 : ε ≤ δ / (2 * (R + 2)) := min_le_right _ _
    obtain ⟨n₀, hn₀⟩ := hach ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ)
    set n := max n₀ (max 1 N)
    have hn_pos : 0 < n := lt_of_lt_of_le Nat.one_pos (le_trans (le_max_left _ _) (le_max_right _ _))
    have hn_N : (2 / δ : ℝ) < n := lt_of_lt_of_le hN (by exact_mod_cast le_trans (le_max_right _ _) (le_max_right _ _))
    obtain ⟨G, _, _, c, hG, hrate, hpow, herr⟩ := hn₀ n (le_max_left _ _)
    have hfano := c.fano hG hn_pos
    have hrmi := hconv n G c hn_pos hG hpow
    have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    -- Divide Fano by ln 2: (1 - pe) * (log₂ |G| / n) ≤ B₀ / ln 2 + 1 / n
    have hdiv : (1 - c.perr) * (Real.logb 2 (Fintype.card G) / (n : ℝ)) ≤
        B₀ / Real.log 2 + 1 / (n : ℝ) := by
      have h1 : (1 - c.perr) * (Real.log (Fintype.card G) / (n : ℝ)) ≤ B₀ + Real.log 2 / (n : ℝ) :=
        hfano.trans (by linarith)
      have h2 := div_le_div_of_nonneg_right h1 hlog2.le
      have h3 : (1 - c.perr) * (Real.log (Fintype.card G) / (n : ℝ)) / Real.log 2 =
          (1 - c.perr) * (Real.logb 2 (Fintype.card G) / (n : ℝ)) := by
        rw [Real.logb]; ring
      have h4 : (B₀ + Real.log 2 / (n : ℝ)) / Real.log 2 = B₀ / Real.log 2 + 1 / (n : ℝ) := by
        field_simp [hlog2.ne']
      linarith
    have h1m : 1 - ε ≤ 1 - c.perr := by linarith
    have h1m_pos : 0 < 1 - ε := by linarith
    have hlogb_nn : 0 ≤ Real.logb 2 (Fintype.card G) / (n : ℝ) := by
      apply div_nonneg _ hn_real.le
      exact Real.logb_nonneg (by norm_num) (by exact_mod_cast le_trans (by omega : 1 ≤ 2) hG)
    have hprod : (1 - ε) * (R - ε) ≤ (1 - c.perr) * (Real.logb 2 (Fintype.card G) / (n : ℝ)) := by
      calc (1 - ε) * (R - ε) ≤ (1 - ε) * (Real.logb 2 (Fintype.card G) / (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hrate h1m_pos.le
        _ ≤ (1 - c.perr) * (Real.logb 2 (Fintype.card G) / (n : ℝ)) :=
            mul_le_mul_of_nonneg_right h1m hlogb_nn
    have hinv_n : 1 / (n : ℝ) < δ / 2 := by
      rw [div_lt_iff₀ hn_real]
      have h5 := (div_lt_iff₀ hδ).mp hn_N
      linarith
    have hRpos : 0 < R + 2 := by
      have : 0 ≤ B₀ / Real.log 2 := div_nonneg hB₀ hlog2.le
      linarith
    have hεR : ε * (R + 1) < δ / 2 := by
      have h5 : ε * (2 * (R + 2)) ≤ δ := (le_div_iff₀ (by positivity)).mp hε2
      nlinarith
    -- (1 - ε)(R - ε) = R - ε(R + 1) + ε² ≥ R - ε(R + 1) > R - δ/2
    -- while B₀/ln 2 + 1/n < B₀/ln 2 + δ/2 = R - δ/2, contradiction!
    nlinarith [sq_nonneg ε]
  have hG_le : CcompGroup P ≤ B₀ / Real.log 2 := by
    unfold CcompGroup
    by_cases hne : {R | AchievableGroup P R}.Nonempty
    · exact csSup_le hne hbound
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
      exact div_nonneg hB₀ hlog2.le
  have hF_le : Ccomp P ≤ B₀ / Real.log 2 := by
    unfold Ccomp
    by_cases hne : {R | AchievableFp P R}.Nonempty
    · exact csSup_le hne fun R hR => hbound R (achievableFp_imp_group hR)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
      exact div_nonneg hB₀ hlog2.le
  exact ⟨hG_le, hF_le⟩

end InfoTheory.PaperProofs.ComputeAndForwardMacBounds
