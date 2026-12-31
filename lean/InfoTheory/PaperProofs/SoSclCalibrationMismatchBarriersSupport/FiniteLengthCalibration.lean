module
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/- Pointwise and integrated calibration bounds on the positive codebook support. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriers
open MeasureTheory Filter

/-- A = selected word, B = list, M = missing, H = estimated missing.
Lean's total division implements the zero convention for the list. -/
structure Mass where
  A : ℝ
  B : ℝ
  M : ℝ
  H : ℝ
  ha : 0 ≤ A
  hab : A ≤ B
  hm : 0 ≤ M
  hh : 0 ≤ H

namespace Mass
variable (x : Mass)
def q := x.A/(x.B+x.M)
def est := x.A/(x.B+x.H)
def within := x.A/x.B
def U := x.M/(x.B+x.M)
def Y := x.H/(x.B+x.H)
def h := x.H/(x.B+x.M)
def weighted := x.est^2*x.U + x.within^2*x.Y*(1-x.Y)*x.h

theorem bnonneg : 0 ≤ x.B := x.ha.trans x.hab
theorem ht : 0 ≤ x.B + x.M := add_nonneg x.bnonneg x.hm

theorem unit {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : a/b ∈ Set.Icc (0:ℝ) 1 := by
  have hb := ha.trans hab
  refine ⟨div_nonneg ha hb, ?_⟩
  rcases hb.eq_or_lt with he | he
  · simp [← he]
  exact (div_le_one he).mpr hab

theorem boxU : x.U ∈ Set.Icc (0:ℝ) 1 :=
  unit x.hm (le_add_of_nonneg_left x.bnonneg)

theorem boxEst : x.est ∈ Set.Icc (0:ℝ) 1 :=
  unit x.ha (x.hab.trans (le_add_of_nonneg_right x.hh))

theorem h_nonneg : 0 ≤ x.h := div_nonneg x.hh x.ht

theorem bias : x.est - x.q = x.est * (x.U - x.h) := by
  rcases x.bnonneg.eq_or_lt with he|he
  · have ha : x.A = 0 := le_antisymm (x.hab.trans he.ge) x.ha
    simp [est, q, ha]
  have hb := add_pos_of_pos_of_nonneg he x.hh
  have ht := add_pos_of_pos_of_nonneg he x.hm
  unfold est q U h
  field_simp
  ring

theorem slack : x.weighted - (x.est-x.q)^2 = x.within^2*x.U*(1-x.U) := by
  rcases x.bnonneg.eq_or_lt with he|he
  · have ha : x.A = 0 := le_antisymm (x.hab.trans he.ge) x.ha
    simp [weighted, est, q, within, ha]
  have hb := add_pos_of_pos_of_nonneg he x.hh
  have ht := add_pos_of_pos_of_nonneg he x.hm
  unfold weighted est q within U Y h
  field_simp
  ring

theorem md (τ : ℝ) (accept : 1-τ ≤ x.est) :
    max (1-x.q-τ) 0 ≤ max (x.est-x.q) 0 ∧
    max (x.est-x.q) 0 ≤ x.est*x.U ∧ x.est*x.U ≤ x.U := by
  refine ⟨max_le_max (by linarith) le_rfl, max_le ?_ (mul_nonneg x.boxEst.1 x.boxU.1), ?_⟩
  · rw [x.bias]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ x.h_nonneg) x.boxEst.1
  · exact mul_le_of_le_one_left x.boxU.1 x.boxEst.2

theorem bounds : (x.est-x.q)^2 ≤ x.weighted ∧ x.weighted ≤ x.U + x.h/4 := by
  constructor
  · apply sub_nonneg.mp
    rw [x.slack]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) x.boxU.1) (sub_nonneg.mpr x.boxU.2)
  have hw : x.within ∈ Set.Icc (0:ℝ) 1 := unit x.ha x.hab
  have sq1 {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) : a^2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ ha.1 ha.2 2
  unfold weighted
  refine add_le_add (mul_le_of_le_one_left x.boxU.1 (sq1 x.boxEst)) ?_
  have hy : x.Y*(1-x.Y) ≤ 1/4 := by linarith only [sq_nonneg (x.Y-1/2)]
  have h1 : x.within^2*x.Y*(1-x.Y) ≤ 1/4 := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hy (sq_nonneg _)).trans
      (mul_le_of_le_one_left (by norm_num) (sq1 hw))
  linarith only [mul_le_mul_of_nonneg_right h1 x.h_nonneg]

end Mass

theorem expected {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (X : Ω → Mass)
    (iU : Integrable (fun ω => (X ω).U) μ) (ih : Integrable (fun ω => (X ω).h) μ)
    (iW : Integrable (fun ω => (X ω).weighted) μ)
    (iM : Integrable (fun ω => ((X ω).est-(X ω).q)^2) μ)
    (mass : (∫ ω, (X ω).h ∂μ) ≤ ∫ ω, (X ω).U ∂μ) :
    (∫ ω, ((X ω).est-(X ω).q)^2 ∂μ) ≤ (∫ ω, (X ω).weighted ∂μ) ∧
    (∫ ω, (X ω).weighted ∂μ) ≤ 5/4 * ∫ ω, (X ω).U ∂μ := by
  refine ⟨integral_mono iM iW (fun ω => (X ω).bounds.1), ?_⟩
  calc
    _ ≤ ∫ ω, (X ω).U + (1/4:ℝ) * (X ω).h ∂μ := by
      apply integral_mono iW (iU.add (ih.const_mul (1/4:ℝ)))
      intro ω
      change (X ω).weighted ≤ (X ω).U + 1/4 * (X ω).h
      linarith only [(X ω).bounds.2]
    _ ≤ _ := by
      rw [integral_add iU (ih.const_mul _), integral_const_mul]
      linarith only [mass]

/-! All densities below absorb the common factor 2^(N-K). The output reference
measure can be arbitrary. In particular a released pruning density need not be
absolutely continuous with respect to the actual code output law. -/

namespace Mass
variable (x : Mass)

def T := x.B + x.M
def correction := x.within^2 * x.Y * (1 - x.Y)

theorem off (h : ¬0 < x.T) : x.A = 0 ∧ x.B = 0 ∧ x.M = 0 := by
  unfold T at h
  have := x.bnonneg
  exact ⟨by linarith [x.ha, x.hab, x.hm], by linarith [x.hm], by linarith [x.hm]⟩

theorem mass_h : x.h * x.T = if 0 < x.T then x.H else 0 := by
  change x.H / x.T * x.T = _
  split
  · exact div_mul_cancel₀ _ (by positivity)
  · rename_i h
    have : x.T = 0 := le_antisymm (le_of_not_gt h) x.ht
    simp [this]

theorem mass_U : x.U * x.T = x.M := by
  by_cases h : 0 < x.T
  · exact div_mul_cancel₀ _ h.ne'
  simp [U, (x.off h).2.2]

theorem mass_q : x.q * x.T = x.A := by
  by_cases h : 0 < x.T
  · exact div_mul_cancel₀ _ h.ne'
  simp [q, (x.off h).1]

theorem bias_density : (x.est-x.q)*x.T = x.est*x.M - x.est*x.H := by
  rw [x.bias, mul_assoc, sub_mul, x.mass_U, x.mass_h, mul_sub]
  split
  · rfl
  · rename_i h
    simp [est, (x.off h).1]

theorem slack_density :
    x.est^2*x.M + x.correction*x.H - (x.est-x.q)^2*x.T =
      x.within^2*x.U*(1-x.U)*x.T := by
  have hc : x.correction * x.H = x.correction * (x.h*x.T) := by
    rw [x.mass_h]
    split
    · rfl
    · rename_i h
      simp [correction, within, (x.off h).1]
  rw [hc, ← mul_assoc, ← show x.est^2 * x.U * x.T = x.est^2 * x.M by rw [mul_assoc, x.mass_U],
    ← add_mul, ← sub_mul]
  exact congrArg (· * x.T) x.slack

theorem correction_box : 0 ≤ x.correction ∧ x.correction ≤ 1/4 := by
  have hy : x.Y ∈ Set.Icc (0:ℝ) 1 := unit x.hh (le_add_of_nonneg_left x.bnonneg)
  have hw : x.within ∈ Set.Icc (0:ℝ) 1 := unit x.ha x.hab
  have hs : x.within^2 ≤ 1 := by simpa using pow_le_pow_left₀ hw.1 hw.2 2
  unfold correction
  rw [mul_assoc]
  refine ⟨mul_nonneg (sq_nonneg _) (mul_nonneg hy.1 (sub_nonneg.mpr hy.2)), ?_⟩
  exact (mul_le_of_le_one_left (mul_nonneg hy.1 (sub_nonneg.mpr hy.2)) hs).trans
    (by linarith [sq_nonneg (x.Y-1/2)])

end Mass

open scoped ENNReal

structure Densities {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (ι : Type*) [Fintype ι] where
  X : Ω → Mass
  actual : ι → Ω → ℝ
  released : ι → Ω → ℝ
  actual_sum : ∀ y, ∑ i, actual i y = (X y).M
  released_sum : ∀ y, ∑ i, released i y = (X y).H
  actual_nonneg : ∀ i y, 0 ≤ actual i y
  released_nonneg : ∀ i y, 0 ≤ released i y
  ia : ∀ i, Integrable (actual i) μ
  ir : ∀ i, Integrable (released i) μ
  iT : Integrable (fun y => (X y).T) μ
  iA : Integrable (fun y => (X y).A) μ

namespace Densities
variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype ι]
variable (d : Densities μ ι)

theorem iM : Integrable (fun y => (d.X y).M) μ := by
  simp_rw [← d.actual_sum]
  exact integrable_finsetSum _ (fun i _ => d.ia i)

theorem iH : Integrable (fun y => (d.X y).H) μ := by
  simp_rw [← d.released_sum]
  exact integrable_finsetSum _ (fun i _ => d.ir i)

theorem iB : Integrable (fun y => (d.X y).B) μ := by
  exact (d.iT.sub d.iM).congr (Eventually.of_forall fun y => by simp [Mass.T])

theorem mEst : AEStronglyMeasurable (fun y => (d.X y).est) μ :=
  (d.iA.aemeasurable.div (d.iB.add d.iH).aemeasurable).aestronglyMeasurable

theorem mQ : AEStronglyMeasurable (fun y => (d.X y).q) μ := (d.iA.aemeasurable.div d.iT.aemeasurable).aestronglyMeasurable

theorem mCorr : AEStronglyMeasurable (fun y => (d.X y).correction) μ := by
  have hw := d.iA.aemeasurable.div d.iB.aemeasurable
  have hy := d.iH.aemeasurable.div (d.iB.add d.iH).aemeasurable
  exact (((hw.pow_const 2).mul hy).mul ((aemeasurable_const (b := (1:ℝ))).sub hy)).aestronglyMeasurable

/-- Weighted change of measure with no boundedness requirement on the test function. -/
theorem weighted_com (f : Ω → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ y, f y * ENNReal.ofReal ((d.X y).h * (d.X y).T) ∂μ) =
    ∑ i, ∫⁻ y, f y * ENNReal.ofReal
      (if 0 < (d.X y).T then d.released i y else 0) ∂μ := by
  rw [← lintegral_finsetSum']
  · apply lintegral_congr
    intro y
    rw [Mass.mass_h, ← d.released_sum, ← Finset.mul_sum]
    split
    · exact congrArg (f y * ·) (ENNReal.ofReal_sum_of_nonneg (fun i _ => d.released_nonneg i y))
    · simp
  intro i _
  refine hf.aemeasurable.mul (AEMeasurable.ennreal_ofReal ?_)

  have hi := (d.ir i).aemeasurable.indicator₀ (s := {y | 0 < (d.X y).T})
    (nullMeasurableSet_lt aemeasurable_const d.iT.aemeasurable)

  exact hi.congr (Eventually.of_forall fun y => by simp [Set.indicator])

theorem iEstMul {g : Ω → ℝ} (ig : Integrable g μ) :
    Integrable (fun y => (d.X y).est * g y) μ :=
  ig.bdd_mul (c := 1) d.mEst (Eventually.of_forall fun y => by
    rw [Real.norm_eq_abs, abs_of_nonneg (d.X y).boxEst.1]
    exact (d.X y).boxEst.2)

theorem bias (s : Set Ω) :
    (∫ y in s, ((d.X y).est - (d.X y).q) * (d.X y).T ∂μ) =
      ∑ i, ((∫ y in s, (d.X y).est * d.actual i y ∂μ) -
            (∫ y in s, (d.X y).est * d.released i y ∂μ)) := by
  simp_rw [Mass.bias_density]
  rw [integral_sub (d.iEstMul d.iM).integrableOn (d.iEstMul d.iH).integrableOn,
    Finset.sum_sub_distrib, ← integral_finsetSum _ (fun i _ => (d.iEstMul (d.ia i)).integrableOn),
    ← integral_finsetSum _ (fun i _ => (d.iEstMul (d.ir i)).integrableOn)]
  simp_rw [← Finset.mul_sum, d.actual_sum, d.released_sum]

theorem iBias : Integrable (fun y => ((d.X y).est - (d.X y).q) * (d.X y).T) μ := by
  simp_rw [Mass.bias_density]
  exact (d.iEstMul d.iM).sub (d.iEstMul d.iH)

theorem exact_md (s : Set Ω) (τ : ℝ) (hp : 0 < ∫ y in s, (d.X y).T ∂μ) :
    max ((∫ y in s, ((d.X y).T - (d.X y).A) ∂μ) / (∫ y in s, (d.X y).T ∂μ) - τ) 0 =
    max ((∫ y in s, (1-(d.X y).est-τ)*(d.X y).T ∂μ) +
      ∑ i, ((∫ y in s, (d.X y).est * d.actual i y ∂μ) -
            (∫ y in s, (d.X y).est * d.released i y ∂μ))) 0 /
      (∫ y in s, (d.X y).T ∂μ) := by
  have i : Integrable (fun y => (1-(d.X y).est-τ)*(d.X y).T) μ := by
    simp_rw [sub_mul, one_mul]
    exact (d.iT.sub (d.iEstMul d.iT)).sub (d.iT.const_mul τ)
  rw [← d.bias, ← integral_add i.integrableOn d.iBias.integrableOn]
  have he (y : Ω) : (1-(d.X y).est-τ)*(d.X y).T + ((d.X y).est-(d.X y).q)*(d.X y).T =
      ((d.X y).T - (d.X y).A) - τ*(d.X y).T := by
    linarith only [(d.X y).mass_q]
  simp_rw [he]
  rw [integral_sub (d.iT.sub' d.iA).integrableOn (d.iT.const_mul τ).integrableOn, integral_const_mul,
      ← max_div_div_right hp.le, zero_div, sub_div, mul_div_cancel_right₀ _ hp.ne']

theorem md (s : Set Ω) (hs : MeasurableSet s) (τ : ℝ)
    (ha : ∀ y ∈ s, 1-τ ≤ (d.X y).est) (hp : 0 < ∫ y in s, (d.X y).T ∂μ) :
    let P := ∫ y in s, (d.X y).T ∂μ
    let err := ∫ y in s, (d.X y).T - (d.X y).A ∂μ
    let gap := ∫ y in s, max ((d.X y).est-(d.X y).q) 0 * (d.X y).T ∂μ
    let proxy := ∫ y in s, (d.X y).est * (d.X y).M ∂μ
    let miss := ∫ y in s, (d.X y).M ∂μ
    max (err/P-τ) 0 ≤ gap/P ∧ gap/P ≤ proxy/P ∧ proxy/P ≤ miss/P := by
  dsimp only
  have gapI : Integrable (fun y => max ((d.X y).est-(d.X y).q) 0 * (d.X y).T) μ := by
    apply d.iBias.pos_part.congr
    exact Eventually.of_forall fun y => by
      simpa only [zero_mul] using (max_mul_of_nonneg _ (0:ℝ) (show 0 ≤ (d.X y).T from (d.X y).ht)).symm
  refine ⟨max_le ?_ (div_nonneg (integral_nonneg fun y =>
    mul_nonneg (le_max_right _ _) (d.X y).ht) hp.le), ?_, ?_⟩
  · apply (sub_le_iff_le_add).mpr
    rw [← mul_div_cancel_right₀ τ hp.ne', ← add_div]
    apply div_le_div_of_nonneg_right _ hp.le
    rw [← integral_const_mul, ← integral_add gapI.integrableOn (d.iT.const_mul τ).integrableOn]
    apply integral_mono_ae (d.iT.sub' d.iA).integrableOn (gapI.add (d.iT.const_mul τ)).integrableOn
    filter_upwards [ae_restrict_mem hs] with y hy
    have h := le_trans (le_max_left _ _) ((d.X y).md τ (ha y hy)).1
    change (d.X y).T - (d.X y).A ≤ _ + _
    linarith only [(d.X y).mass_q, mul_le_mul_of_nonneg_right h
      (show 0 ≤ (d.X y).T from (d.X y).ht)]
  · apply div_le_div_of_nonneg_right _ hp.le
    apply integral_mono gapI.integrableOn (d.iEstMul d.iM).integrableOn
    intro y
    have h := mul_le_mul_of_nonneg_right
      ((d.X y).md (1-(d.X y).est) (by linarith)).2.1 (show 0 ≤ (d.X y).T from (d.X y).ht)
    rwa [mul_assoc (d.X y).est, (d.X y).mass_U] at h
  · apply div_le_div_of_nonneg_right _ hp.le
    apply integral_mono (d.iEstMul d.iM).integrableOn d.iM.integrableOn
    exact fun y => mul_le_of_le_one_left (d.X y).hm (d.X y).boxEst.2

theorem iCorrMul {g : Ω → ℝ} (ig : Integrable g μ) :
    Integrable (fun y => (d.X y).correction * g y) μ :=
  ig.bdd_mul (c := 1/4) d.mCorr (Eventually.of_forall fun y => by
    rw [Real.norm_eq_abs, abs_of_nonneg (d.X y).correction_box.1]
    exact (d.X y).correction_box.2)

/-- The weighted functional is integrated over the entire released output space. -/
def W := (∫ y, (d.X y).est^2*(d.X y).M ∂μ) +
    ∑ i, ∫ y, (d.X y).correction*d.released i y ∂μ

theorem iSq : Integrable (fun y => (d.X y).est^2*(d.X y).M) μ := by
  simp_rw [sq, mul_assoc]
  exact d.iEstMul (d.iEstMul d.iM)

theorem W_eq : d.W = (∫ y, (d.X y).est^2*(d.X y).M ∂μ) +
    ∫ y, (d.X y).correction*(d.X y).H ∂μ := by
  unfold W
  rw [← integral_finsetSum _ (fun i _ => d.iCorrMul (d.ir i))]
  simp_rw [← Finset.mul_sum, d.released_sum]

theorem sq_bound : (fun y => (d.X y).est^2*(d.X y).M) ≤ᵐ[μ] (fun y => (d.X y).M) := by
  refine Eventually.of_forall fun y => mul_le_of_le_one_left (d.X y).hm ?_
  simpa using pow_le_pow_left₀ (d.X y).boxEst.1 (d.X y).boxEst.2 2

theorem corr_bound (symm : ∀ i, (∫ y, d.released i y ∂μ) = ∫ y, d.actual i y ∂μ) :
    (∫ y, (d.X y).correction*(d.X y).H ∂μ) ≤ 1/4 * ∫ y, (d.X y).M ∂μ := by
  have heq : (∫ y, (d.X y).H ∂μ) = ∫ y, (d.X y).M ∂μ := by
    simp_rw [← d.released_sum, ← d.actual_sum]
    rw [integral_finsetSum _ (fun i _ => d.ir i), integral_finsetSum _ (fun i _ => d.ia i)]
    simp_rw [symm]
  rw [← heq, ← integral_const_mul]
  apply integral_mono (d.iCorrMul d.iH) (d.iH.const_mul _)
  exact fun y => mul_le_mul_of_nonneg_right (d.X y).correction_box.2 (d.X y).hh

theorem mse (symm : ∀ i, (∫ y, d.released i y ∂μ) = ∫ y, d.actual i y ∂μ) :
    (∫ y, ((d.X y).est-(d.X y).q)^2 * (d.X y).T ∂μ) ≤ d.W ∧
    d.W ≤ 5/4 * ∫ y, (d.X y).M ∂μ := by
  have imse : Integrable (fun y => ((d.X y).est-(d.X y).q)^2 * (d.X y).T) μ := by
    apply d.iT.bdd_mul (c := 1) ((d.mEst.sub d.mQ).pow 2)
    refine Eventually.of_forall fun y => ?_
    have hq : (d.X y).q ∈ Set.Icc (0:ℝ) 1 := Mass.unit (d.X y).ha
      ((d.X y).hab.trans (le_add_of_nonneg_right (d.X y).hm))
    change ‖((d.X y).est - (d.X y).q)^2‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h := (d.X y).boxEst
    nlinarith [h.1,h.2,hq.1,hq.2]
  rw [d.W_eq]
  constructor
  · rw [← integral_add d.iSq (d.iCorrMul d.iH)]
    apply integral_mono imse (d.iSq.add (d.iCorrMul d.iH))
    intro y
    apply sub_nonneg.mp
    simp only [Pi.add_apply]
    rw [Mass.slack_density]
    exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (d.X y).boxU.1)
      (sub_nonneg.mpr (d.X y).boxU.2)) (d.X y).ht
  linarith only [integral_mono_ae d.iSq d.iM d.sq_bound, d.corr_bound symm]

theorem W_strict (symm : ∀ i, (∫ y, d.released i y ∂μ) = ∫ y, d.actual i y ∂μ)
    (support : ∀ y, 0 < (d.X y).M → 0 < (d.X y).H)
    (ha : 0 < ∫ y, (d.X y).M ∂μ) :
    d.W < 5/4 * ∫ y, (d.X y).M ∂μ := by
  rw [d.W_eq]
  have hlt := lt_of_le_of_ne (integral_mono_ae d.iSq d.iM d.sq_bound)
  suffices hne : (∫ y, (d.X y).est^2*(d.X y).M ∂μ) ≠ ∫ y, (d.X y).M ∂μ by
    linarith only [hlt hne, d.corr_bound symm]
  intro he
  have heq := (integral_eq_iff_of_ae_le d.iSq d.iM d.sq_bound).mp he
  have hz : (fun y => (d.X y).M) =ᵐ[μ] fun _ => 0 := by
    filter_upwards [heq] with y hy
    rcases (d.X y).hm.eq_or_lt with hm|hm
    · exact hm.symm
    have hh := support y hm
    have he' : (d.X y).est < 1 :=
      (div_lt_one (add_pos_of_nonneg_of_pos (d.X y).bnonneg hh)).mpr
        ((d.X y).hab.trans_lt (lt_add_of_pos_right _ hh))
    have hs : (d.X y).est^2 < 1 := by nlinarith [(d.X y).boxEst.1]
    exact False.elim ((mul_lt_of_lt_one_left hm hs).ne hy)
  rw [integral_congr_ae hz, integral_zero] at ha
  exact lt_irrefl _ ha

end Densities

/-- Raw masses for a two-bit erasure observation (0, ?) with u₂ frozen to
zero, L=1. The branches tie and the pruned one has no compatible codeword. -/
theorem pointwise_obstruction :
    ∃ x : Mass, x.U = 0 ∧ x.weighted = 1/9 ∧ x.weighted > 5/4*x.U := by
  refine ⟨⟨1/2, 1/2, 0, 1/4, by norm_num, le_rfl, le_rfl, by norm_num⟩, ?_⟩
  norm_num [Mass.weighted, Mass.est, Mass.U, Mass.Y, Mass.h, Mass.within]

end InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriers
