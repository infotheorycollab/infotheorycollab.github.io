import InfoTheory.PaperProofs.GaussianBcNonlinearFeedbackSupport.BinaryScheme

/-!
# Three-Phase Nonlinear Feedback Scheme and Lemma 4 (Equal Conditional Energies)

Defines the three-phase nonlinear feedback scheme of Section IV-A of *Nonlinear Feedback Beats
Linear Feedback on the Gaussian Broadcast Channel at Low SNR* (blocklength `n = 2 R + 1`,
parameters `h₁, h₂, ε, c₀, c₁, ρ₁, ρ₂, ζ`), its single-receiver test statistics `F₁, F₂`,
and proves **Lemma 4** (`threePhase_condEnergy_eq`):

For every choice of parameters, `condEnergy` is the same for all four `(u₁, u₂) ∈ Bool × Bool`.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

noncomputable section

namespace InfoTheory.PaperProofs.GaussianBcNonlinearFeedbackSupport

open InfoTheory InfoTheory.Problems.GaussianBcFeedbackSumCapacity
open InfoTheory.Known.Certificates.GaussianBcFeedbackSumCapacity

/-- Parameters of the three-phase nonlinear scheme of blocklength `n = 2 * R + 1`
    on the channel `Y_{k,i} = h_k X_i + Z_{k,i}` (`Z_{k,i} ~ N(0, 1)`, `h_k = 1 / σ_k`). -/
structure ThreePhaseParams where
  R : ℕ
  h₁ : ℝ
  h₂ : ℝ
  ε : ℝ
  c₀ : ℝ
  c₁ : ℝ
  ρ₁ : ℝ
  ρ₂ : ℝ
  ζ : ℝ

namespace ThreePhaseParams

/-- Phase-0 sum `S_{k0} = ∑_{j < R} y_j / h_k` for a single receiver's output block. -/
def sumPhase0 (R : ℕ) (h : ℝ) (y : Fin (2 * R + 1) → ℝ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun t : Fin (2 * R + 1) => t.val < R), y j / h

/-- Phase-1 sum `S_{k1} = ∑_{R ≤ j < 2R} y_j / h_k` for a single receiver's output block. -/
def sumPhase1 (R : ℕ) (h : ℝ) (y : Fin (2 * R + 1) → ℝ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun t : Fin (2 * R + 1) => R ≤ t.val ∧ t.val < 2 * R), y j / h

/-- Encoder of the three-phase nonlinear scheme (Section IV-A). -/
def enc (p : ThreePhaseParams) (i : Fin (2 * p.R + 1)) (u₁ u₂ : Bool)
    (y : BcBlock (2 * p.R + 1)) : ℝ :=
  if i.val < p.R then
    -p.ε * p.c₀ * bsign u₂ -
      p.ε ^ 2 * p.h₂ ^ 2 * p.c₀ ^ 2 *
        ∑ j ∈ Finset.univ.filter (fun t : Fin (2 * p.R + 1) => t.val < i.val), y.2 j / p.h₂
  else if i.val < 2 * p.R then
    p.ε * p.c₁ * bsign u₁ -
      p.ε ^ 2 * p.h₁ ^ 2 * p.c₁ ^ 2 *
        ∑ j ∈ Finset.univ.filter (fun t : Fin (2 * p.R + 1) => p.R ≤ t.val ∧ t.val < i.val),
          y.1 j / p.h₁ -
      p.ε ^ 2 * p.ζ * bsign u₁ * bsign u₂ * sumPhase0 p.R p.h₁ y.1
  else
    let s10 := sumPhase0 p.R p.h₁ y.1
    let s20 := sumPhase0 p.R p.h₂ y.2
    let s11 := sumPhase1 p.R p.h₁ y.1
    let s21 := sumPhase1 p.R p.h₂ y.2
    p.ε * (-p.ρ₁ * bsign u₁ * s10 + p.ρ₂ * bsign u₂ * s21) +
      p.ε ^ 2 * (p.h₁ ^ 2 * p.ρ₁ * p.c₁ * s10 * s11 + p.h₂ ^ 2 * p.ρ₂ * p.c₀ * s21 * s20)

lemma enc_causal (p : ThreePhaseParams) (i : Fin (2 * p.R + 1)) (u₁ u₂ : Bool)
    (y y' : BcBlock (2 * p.R + 1))
    (h : ∀ t : Fin (2 * p.R + 1), t < i → y.1 t = y'.1 t ∧ y.2 t = y'.2 t) :
    p.enc i u₁ u₂ y = p.enc i u₁ u₂ y' := by
  unfold enc
  split_ifs with h1 h2
  · congr 1; congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rw [(h j (Fin.lt_def.mpr hj)).2]
  · have hs10 : sumPhase0 p.R p.h₁ y.1 = sumPhase0 p.R p.h₁ y'.1 := by
      unfold sumPhase0
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [(h j (Fin.lt_def.mpr (by omega))).1]
    have hsum :
        ∑ j ∈ Finset.univ.filter (fun t : Fin (2 * p.R + 1) => p.R ≤ t.val ∧ t.val < i.val),
          y.1 j / p.h₁ =
        ∑ j ∈ Finset.univ.filter (fun t : Fin (2 * p.R + 1) => p.R ≤ t.val ∧ t.val < i.val),
          y'.1 j / p.h₁ := by
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [(h j (Fin.lt_def.mpr hj.2)).1]
    rw [hs10, hsum]
  · have hi : i.val = 2 * p.R := by omega
    have hs10 : sumPhase0 p.R p.h₁ y.1 = sumPhase0 p.R p.h₁ y'.1 := by
      unfold sumPhase0
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [(h j (Fin.lt_def.mpr (by omega))).1]
    have hs20 : sumPhase0 p.R p.h₂ y.2 = sumPhase0 p.R p.h₂ y'.2 := by
      unfold sumPhase0
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [(h j (Fin.lt_def.mpr (by omega))).2]
    have hs11 : sumPhase1 p.R p.h₁ y.1 = sumPhase1 p.R p.h₁ y'.1 := by
      unfold sumPhase1
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [(h j (Fin.lt_def.mpr (by omega))).1]
    have hs21 : sumPhase1 p.R p.h₂ y.2 = sumPhase1 p.R p.h₂ y'.2 := by
      unfold sumPhase1
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [(h j (Fin.lt_def.mpr (by omega))).2]
    dsimp only
    rw [hs10, hs20, hs11, hs21]

lemma measurable_sumPhase0 (R : ℕ) (h : ℝ) : Measurable (sumPhase0 R h) := by
  unfold sumPhase0
  exact Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).div measurable_const

lemma measurable_sumPhase1 (R : ℕ) (h : ℝ) : Measurable (sumPhase1 R h) := by
  unfold sumPhase1
  exact Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).div measurable_const

lemma measurable_enc (p : ThreePhaseParams) (i : Fin (2 * p.R + 1)) (u₁ u₂ : Bool) :
    Measurable (p.enc i u₁ u₂) := by
  unfold enc
  split_ifs
  · refine measurable_const.sub (measurable_const.mul ?_)
    exact Finset.measurable_sum (Finset.univ.filter (fun t : Fin (2 * p.R + 1) => t.val < i.val))
      (f := fun j (y : BcBlock (2 * p.R + 1)) => y.2 j / p.h₂)
      fun j _ => ((measurable_pi_apply j).comp measurable_snd).div measurable_const
  · refine (measurable_const.sub (measurable_const.mul ?_)).sub (measurable_const.mul ?_)
    · exact Finset.measurable_sum
        (Finset.univ.filter (fun t : Fin (2 * p.R + 1) => p.R ≤ t.val ∧ t.val < i.val))
        (f := fun j (y : BcBlock (2 * p.R + 1)) => y.1 j / p.h₁)
        fun j _ => ((measurable_pi_apply j).comp measurable_fst).div measurable_const
    · exact (measurable_sumPhase0 p.R p.h₁).comp measurable_fst
  · have m10 : Measurable (fun y : BcBlock (2 * p.R + 1) => sumPhase0 p.R p.h₁ y.1) :=
      (measurable_sumPhase0 p.R p.h₁).comp measurable_fst
    have m20 : Measurable (fun y : BcBlock (2 * p.R + 1) => sumPhase0 p.R p.h₂ y.2) :=
      (measurable_sumPhase0 p.R p.h₂).comp measurable_snd
    have m11 : Measurable (fun y : BcBlock (2 * p.R + 1) => sumPhase1 p.R p.h₁ y.1) :=
      (measurable_sumPhase1 p.R p.h₁).comp measurable_fst
    have m21 : Measurable (fun y : BcBlock (2 * p.R + 1) => sumPhase1 p.R p.h₂ y.2) :=
      (measurable_sumPhase1 p.R p.h₂).comp measurable_snd
    exact (measurable_const.mul ((measurable_const.mul m10).add (measurable_const.mul m21))).add
      (measurable_const.mul (((measurable_const.mul m10).mul m11).add
        ((measurable_const.mul m21).mul m20)))

/-- The three-phase nonlinear scheme as a `BinaryFeedbackScheme (2 * p.R + 1)`. -/
def toScheme (p : ThreePhaseParams) : BinaryFeedbackScheme (2 * p.R + 1) where
  enc := p.enc
  causal := p.enc_causal
  measurable_enc := p.measurable_enc

/-- Receiver 1's test statistic `F₁ = a₁ (c₁ S₁₁ - ρ₁ S₁₀ Y_{1,n})` (eq. (8)). -/
def statF1 (p : ThreePhaseParams) (y₁ : Fin (2 * p.R + 1) → ℝ) : ℝ :=
  p.h₁ ^ 2 * (p.c₁ * sumPhase1 p.R p.h₁ y₁ -
    p.ρ₁ * sumPhase0 p.R p.h₁ y₁ * (y₁ ⟨2 * p.R, by omega⟩ / p.h₁))

/-- Receiver 2's test statistic `F₂ = a₂ (-c₀ S₂₀ + ρ₂ S₂₁ Y_{2,n})` (eq. (8)). -/
def statF2 (p : ThreePhaseParams) (y₂ : Fin (2 * p.R + 1) → ℝ) : ℝ :=
  p.h₂ ^ 2 * (-p.c₀ * sumPhase0 p.R p.h₂ y₂ +
    p.ρ₂ * sumPhase1 p.R p.h₂ y₂ * (y₂ ⟨2 * p.R, by omega⟩ / p.h₂))

lemma measurable_statF1 (p : ThreePhaseParams) : Measurable p.statF1 := by
  unfold statF1
  exact measurable_const.mul ((measurable_const.mul (measurable_sumPhase1 p.R p.h₁)).sub
    ((measurable_const.mul (measurable_sumPhase0 p.R p.h₁)).mul
      ((measurable_pi_apply (⟨2 * p.R, by omega⟩ : Fin (2 * p.R + 1))).div measurable_const)))

lemma measurable_statF2 (p : ThreePhaseParams) : Measurable p.statF2 := by
  unfold statF2
  exact measurable_const.mul ((measurable_const.mul (measurable_sumPhase0 p.R p.h₂)).add
    ((measurable_const.mul (measurable_sumPhase1 p.R p.h₂)).mul
      ((measurable_pi_apply (⟨2 * p.R, by omega⟩ : Fin (2 * p.R + 1))).div measurable_const)))

/-! ### Measure-preserving sign-flip involutions for Lemma 4 -/

/-- Coordinatewise sign-flip on `Fin n → ℝ`: negates coordinates satisfying `pred`. -/
def flipCoords {n : ℕ} (pred : Fin n → Bool) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => if pred i then -x i else x i

lemma measurePreserving_neg_gaussianReal :
    MeasurePreserving (fun x : ℝ => -x) (gaussianReal 0 1) (gaussianReal 0 1) := by
  refine ⟨measurable_neg, ?_⟩
  rw [show (fun x : ℝ => -x) = (fun x : ℝ => (-1 : ℝ) * x) by funext x; ring]
  rw [gaussianReal_map_const_mul]
  simp

lemma measurePreserving_flipCoords {n : ℕ} (pred : Fin n → Bool) :
    MeasurePreserving (flipCoords pred) (awgnNoise n 1) (awgnNoise n 1) := by
  unfold awgnNoise
  have hcoord : ∀ i : Fin n,
      MeasurePreserving (fun x : ℝ => if pred i then -x else x)
        (gaussianReal 0 1) (gaussianReal 0 1) := by
    intro i
    cases h : pred i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact MeasurePreserving.id (gaussianReal 0 1)
    · simp only [↓reduceIte]
      exact measurePreserving_neg_gaussianReal
  have hm : Measurable (flipCoords pred) :=
    measurable_pi_iff.mpr fun i => (hcoord i).measurable.comp (measurable_pi_apply i)
  refine ⟨hm, ?_⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : flipCoords pred ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i => (fun x : ℝ => if pred i then -x else x) ⁻¹' s i) := by
    ext x; simp [flipCoords, Set.mem_pi]
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  simpa using (hcoord i).measure_preimage (hs i).nullMeasurableSet

/-- Block sign-flip on `BcBlock n`: applies `flipCoords pred` to both receivers' noise blocks. -/
def flipBlock {n : ℕ} (pred : Fin n → Bool) (y : BcBlock n) : BcBlock n :=
  (flipCoords pred y.1, flipCoords pred y.2)

lemma measurePreserving_flipBlock {n : ℕ} (pred : Fin n → Bool) :
    MeasurePreserving (flipBlock pred) (BcFeedbackCode.noise n) (BcFeedbackCode.noise n) :=
  (measurePreserving_flipCoords pred).prod (measurePreserving_flipCoords pred)

/-- Predicate selecting Phase 0 and Phase 2 (used by map `α`). -/
def pred02 (R : ℕ) (t : Fin (2 * R + 1)) : Bool :=
  decide (t.val < R ∨ t.val = 2 * R)

/-- Predicate selecting Phase 0 and Phase 1 (used by map `β`). -/
def pred01 (R : ℕ) (t : Fin (2 * R + 1)) : Bool :=
  decide (t.val < 2 * R)

lemma sumPhase0_flip02 (R : ℕ) (h : ℝ) (y : Fin (2 * R + 1) → ℝ) :
    sumPhase0 R h (flipCoords (pred02 R) y) = -sumPhase0 R h y := by
  unfold sumPhase0 flipCoords pred02
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  have : decide (j.val < R ∨ j.val = 2 * R) = true := decide_eq_true (Or.inl hj)
  rw [this, if_pos rfl, neg_div]

lemma sumPhase1_flip02 (R : ℕ) (h : ℝ) (y : Fin (2 * R + 1) → ℝ) :
    sumPhase1 R h (flipCoords (pred02 R) y) = sumPhase1 R h y := by
  unfold sumPhase1 flipCoords pred02
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  have : decide (j.val < R ∨ j.val = 2 * R) = false := decide_eq_false (by omega)
  rw [this]; simp

lemma sumPhase0_flip01 (R : ℕ) (h : ℝ) (y : Fin (2 * R + 1) → ℝ) :
    sumPhase0 R h (flipCoords (pred01 R) y) = -sumPhase0 R h y := by
  unfold sumPhase0 flipCoords pred01
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  have : decide (j.val < 2 * R) = true := decide_eq_true (by omega)
  rw [this, if_pos rfl, neg_div]

lemma sumPhase1_flip01 (R : ℕ) (h : ℝ) (y : Fin (2 * R + 1) → ℝ) :
    sumPhase1 R h (flipCoords (pred01 R) y) = -sumPhase1 R h y := by
  unfold sumPhase1 flipCoords pred01
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  have : decide (j.val < 2 * R) = true := decide_eq_true hj.2
  rw [this, if_pos rfl, neg_div]

/-- Equivariance of `enc` under map `α`: negating `(U₂, Z^{(0)}, Z^{(2)})` negates
    Phase 0 and Phase 2 inputs and preserves Phase 1 inputs. -/
lemma enc_alpha (p : ThreePhaseParams) (i : Fin (2 * p.R + 1)) (u₁ u₂ : Bool)
    (y : BcBlock (2 * p.R + 1)) :
    p.enc i u₁ (!u₂) (flipBlock (pred02 p.R) y) =
      if pred02 p.R i then -p.enc i u₁ u₂ y else p.enc i u₁ u₂ y := by
  unfold enc
  by_cases h1 : i.val < p.R
  · have hp : pred02 p.R i = true := decide_eq_true (Or.inl h1)
    simp only [h1, hp, ↓reduceIte]
    have hsum :
        ∑ j ∈ Finset.univ.filter (fun t : Fin (2 * p.R + 1) => t.val < i.val),
          (flipBlock (pred02 p.R) y).2 j / p.h₂ =
        -∑ j ∈ Finset.univ.filter (fun t : Fin (2 * p.R + 1) => t.val < i.val),
          y.2 j / p.h₂ := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have : pred02 p.R j = true := decide_eq_true (Or.inl (by omega))
      simp [flipBlock, flipCoords, this, neg_div]
    rw [hsum, bsign_not]; ring
  · by_cases h2 : i.val < 2 * p.R
    · have hp : pred02 p.R i = false := decide_eq_false (by omega)
      simp only [h1, h2, hp, Bool.false_eq_true, ↓reduceIte]
      have hsum :
          ∑ j ∈ Finset.univ.filter (fun t : Fin (2 * p.R + 1) => p.R ≤ t.val ∧ t.val < i.val),
            (flipBlock (pred02 p.R) y).1 j / p.h₁ =
          ∑ j ∈ Finset.univ.filter (fun t : Fin (2 * p.R + 1) => p.R ≤ t.val ∧ t.val < i.val),
            y.1 j / p.h₁ := by
        refine Finset.sum_congr rfl fun j hj => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have : pred02 p.R j = false := decide_eq_false (by omega)
        simp [flipBlock, flipCoords, this]
      rw [hsum, flipBlock, sumPhase0_flip02, bsign_not]; ring
    · have hp : pred02 p.R i = true := decide_eq_true (Or.inr (by omega))
      simp only [h1, h2, hp, ↓reduceIte]
      dsimp only [flipBlock]
      rw [sumPhase0_flip02, sumPhase0_flip02, sumPhase1_flip02, sumPhase1_flip02, bsign_not]
      ring

/-- Equivariance of `enc` under map `β`: negating `(U₁, U₂, Z^{(0)}, Z^{(1)})` negates
    Phase 0 and Phase 1 inputs and preserves Phase 2 input. -/
lemma enc_beta (p : ThreePhaseParams) (i : Fin (2 * p.R + 1)) (u₁ u₂ : Bool)
    (y : BcBlock (2 * p.R + 1)) :
    p.enc i (!u₁) (!u₂) (flipBlock (pred01 p.R) y) =
      if pred01 p.R i then -p.enc i u₁ u₂ y else p.enc i u₁ u₂ y := by
  unfold enc
  by_cases h1 : i.val < p.R
  · have hp : pred01 p.R i = true := decide_eq_true (by omega)
    simp only [h1, hp, ↓reduceIte]
    have hsum :
        ∑ j ∈ Finset.univ.filter (fun t : Fin (2 * p.R + 1) => t.val < i.val),
          (flipBlock (pred01 p.R) y).2 j / p.h₂ =
        -∑ j ∈ Finset.univ.filter (fun t : Fin (2 * p.R + 1) => t.val < i.val),
          y.2 j / p.h₂ := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have : pred01 p.R j = true := decide_eq_true (by omega)
      simp [flipBlock, flipCoords, this, neg_div]
    rw [hsum, bsign_not]; ring
  · by_cases h2 : i.val < 2 * p.R
    · have hp : pred01 p.R i = true := decide_eq_true h2
      simp only [h1, h2, hp, ↓reduceIte]
      have hsum :
          ∑ j ∈ Finset.univ.filter (fun t : Fin (2 * p.R + 1) => p.R ≤ t.val ∧ t.val < i.val),
            (flipBlock (pred01 p.R) y).1 j / p.h₁ =
          -∑ j ∈ Finset.univ.filter (fun t : Fin (2 * p.R + 1) => p.R ≤ t.val ∧ t.val < i.val),
            y.1 j / p.h₁ := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have : pred01 p.R j = true := decide_eq_true (by omega)
        simp [flipBlock, flipCoords, this, neg_div]
      rw [hsum, flipBlock, sumPhase0_flip01, bsign_not, bsign_not]; ring
    · have hp : pred01 p.R i = false := decide_eq_false (by omega)
      simp only [h1, h2, hp, Bool.false_eq_true, ↓reduceIte]
      dsimp only [flipBlock]
      rw [sumPhase0_flip01, sumPhase0_flip01, sumPhase1_flip01, sumPhase1_flip01,
        bsign_not, bsign_not]
      ring

lemma output_alpha (p : ThreePhaseParams) (u₁ u₂ : Bool) (z : BcBlock (2 * p.R + 1)) :
    p.toScheme.output p.h₁ p.h₂ u₁ (!u₂) (flipBlock (pred02 p.R) z) =
      flipBlock (pred02 p.R) (p.toScheme.output p.h₁ p.h₂ u₁ u₂ z) := by
  symm
  refine p.toScheme.eq_output_of_fixed p.h₁ p.h₂ u₁ (!u₂) (flipBlock (pred02 p.R) z) _ ?_
  have hfix := p.toScheme.output_fixed p.h₁ p.h₂ u₁ u₂ z
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · have h1 := congrFun (congrArg Prod.fst hfix) i
    simp only [BinaryFeedbackScheme.step] at h1 ⊢
    change p.h₁ * p.enc i u₁ (!u₂) (flipBlock (pred02 p.R) (p.toScheme.output p.h₁ p.h₂ u₁ u₂ z)) +
        (flipBlock (pred02 p.R) z).1 i =
      (flipBlock (pred02 p.R) (p.toScheme.output p.h₁ p.h₂ u₁ u₂ z)).1 i
    rw [enc_alpha]
    simp only [flipBlock, flipCoords]
    change p.h₁ * p.enc i u₁ u₂ (p.toScheme.output p.h₁ p.h₂ u₁ u₂ z) + z.1 i =
      (p.toScheme.output p.h₁ p.h₂ u₁ u₂ z).1 i at h1
    split_ifs <;> linarith
  · have h2 := congrFun (congrArg Prod.snd hfix) i
    simp only [BinaryFeedbackScheme.step] at h2 ⊢
    change p.h₂ * p.enc i u₁ (!u₂) (flipBlock (pred02 p.R) (p.toScheme.output p.h₁ p.h₂ u₁ u₂ z)) +
        (flipBlock (pred02 p.R) z).2 i =
      (flipBlock (pred02 p.R) (p.toScheme.output p.h₁ p.h₂ u₁ u₂ z)).2 i
    rw [enc_alpha]
    simp only [flipBlock, flipCoords]
    change p.h₂ * p.enc i u₁ u₂ (p.toScheme.output p.h₁ p.h₂ u₁ u₂ z) + z.2 i =
      (p.toScheme.output p.h₁ p.h₂ u₁ u₂ z).2 i at h2
    split_ifs <;> linarith

lemma output_beta (p : ThreePhaseParams) (u₁ u₂ : Bool) (z : BcBlock (2 * p.R + 1)) :
    p.toScheme.output p.h₁ p.h₂ (!u₁) (!u₂) (flipBlock (pred01 p.R) z) =
      flipBlock (pred01 p.R) (p.toScheme.output p.h₁ p.h₂ u₁ u₂ z) := by
  symm
  refine p.toScheme.eq_output_of_fixed p.h₁ p.h₂ (!u₁) (!u₂) (flipBlock (pred01 p.R) z) _ ?_
  have hfix := p.toScheme.output_fixed p.h₁ p.h₂ u₁ u₂ z
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · have h1 := congrFun (congrArg Prod.fst hfix) i
    simp only [BinaryFeedbackScheme.step] at h1 ⊢
    change p.h₁ * p.enc i (!u₁) (!u₂) (flipBlock (pred01 p.R) (p.toScheme.output p.h₁ p.h₂ u₁ u₂ z)) +
        (flipBlock (pred01 p.R) z).1 i =
      (flipBlock (pred01 p.R) (p.toScheme.output p.h₁ p.h₂ u₁ u₂ z)).1 i
    rw [enc_beta]
    simp only [flipBlock, flipCoords]
    change p.h₁ * p.enc i u₁ u₂ (p.toScheme.output p.h₁ p.h₂ u₁ u₂ z) + z.1 i =
      (p.toScheme.output p.h₁ p.h₂ u₁ u₂ z).1 i at h1
    split_ifs <;> linarith
  · have h2 := congrFun (congrArg Prod.snd hfix) i
    simp only [BinaryFeedbackScheme.step] at h2 ⊢
    change p.h₂ * p.enc i (!u₁) (!u₂) (flipBlock (pred01 p.R) (p.toScheme.output p.h₁ p.h₂ u₁ u₂ z)) +
        (flipBlock (pred01 p.R) z).2 i =
      (flipBlock (pred01 p.R) (p.toScheme.output p.h₁ p.h₂ u₁ u₂ z)).2 i
    rw [enc_beta]
    simp only [flipBlock, flipCoords]
    change p.h₂ * p.enc i u₁ u₂ (p.toScheme.output p.h₁ p.h₂ u₁ u₂ z) + z.2 i =
      (p.toScheme.output p.h₁ p.h₂ u₁ u₂ z).2 i at h2
    split_ifs <;> linarith

lemma condEnergy_alpha (p : ThreePhaseParams) (u₁ u₂ : Bool) :
    p.toScheme.condEnergy p.h₁ p.h₂ u₁ (!u₂) = p.toScheme.condEnergy p.h₁ p.h₂ u₁ u₂ := by
  unfold BinaryFeedbackScheme.condEnergy
  have hmp := measurePreserving_flipBlock (pred02 p.R)
  have hmeas : Measurable (fun z : BcBlock (2 * p.R + 1) =>
      ENNReal.ofReal (∑ i : Fin (2 * p.R + 1),
        (p.toScheme.input p.h₁ p.h₂ u₁ (!u₂) z i) ^ 2)) := by
    refine ENNReal.measurable_ofReal.comp (Finset.measurable_sum _ fun i _ => ?_)
    exact ((p.measurable_enc i u₁ (!u₂)).comp (p.toScheme.measurable_output p.h₁ p.h₂ u₁ (!u₂))).pow_const 2
  rw [← hmp.lintegral_comp hmeas]
  refine lintegral_congr fun z => ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [BinaryFeedbackScheme.input]
  rw [output_alpha]
  change (p.enc i u₁ (!u₂) (flipBlock (pred02 p.R) (p.toScheme.output p.h₁ p.h₂ u₁ u₂ z))) ^ 2 =
    (p.enc i u₁ u₂ (p.toScheme.output p.h₁ p.h₂ u₁ u₂ z)) ^ 2
  rw [enc_alpha]
  split_ifs <;> ring

lemma condEnergy_beta (p : ThreePhaseParams) (u₁ u₂ : Bool) :
    p.toScheme.condEnergy p.h₁ p.h₂ (!u₁) (!u₂) = p.toScheme.condEnergy p.h₁ p.h₂ u₁ u₂ := by
  unfold BinaryFeedbackScheme.condEnergy
  have hmp := measurePreserving_flipBlock (pred01 p.R)
  have hmeas : Measurable (fun z : BcBlock (2 * p.R + 1) =>
      ENNReal.ofReal (∑ i : Fin (2 * p.R + 1),
        (p.toScheme.input p.h₁ p.h₂ (!u₁) (!u₂) z i) ^ 2)) := by
    refine ENNReal.measurable_ofReal.comp (Finset.measurable_sum _ fun i _ => ?_)
    exact ((p.measurable_enc i (!u₁) (!u₂)).comp (p.toScheme.measurable_output p.h₁ p.h₂ (!u₁) (!u₂))).pow_const 2
  rw [← hmp.lintegral_comp hmeas]
  refine lintegral_congr fun z => ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [BinaryFeedbackScheme.input]
  rw [output_beta]
  change (p.enc i (!u₁) (!u₂) (flipBlock (pred01 p.R) (p.toScheme.output p.h₁ p.h₂ u₁ u₂ z))) ^ 2 =
    (p.enc i u₁ u₂ (p.toScheme.output p.h₁ p.h₂ u₁ u₂ z)) ^ 2
  rw [enc_beta]
  split_ifs <;> ring

/-- **Lemma 4 (`lem:energy`).** For every choice of parameters, the conditional energy
    `e(u₁, u₂)` of the three-phase nonlinear scheme is identical for all four
    `(u₁, u₂) ∈ Bool × Bool`. -/
theorem condEnergy_eq (p : ThreePhaseParams) (u₁ u₂ v₁ v₂ : Bool) :
    p.toScheme.condEnergy p.h₁ p.h₂ u₁ u₂ = p.toScheme.condEnergy p.h₁ p.h₂ v₁ v₂ := by
  have h_eq_tt : ∀ a b : Bool,
      p.toScheme.condEnergy p.h₁ p.h₂ a b = p.toScheme.condEnergy p.h₁ p.h₂ true true := by
    intro a b
    cases a <;> cases b
    · simpa using p.condEnergy_beta true true
    · rw [show true = !false from rfl, p.condEnergy_alpha false false]
      simpa using p.condEnergy_beta true true
    · simpa using p.condEnergy_alpha true true
    · rfl
  rw [h_eq_tt u₁ u₂, h_eq_tt v₁ v₂]

end ThreePhaseParams

end InfoTheory.PaperProofs.GaussianBcNonlinearFeedbackSupport
