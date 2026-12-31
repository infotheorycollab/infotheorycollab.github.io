import InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriersSupport.ReleasedSuffix
import InfoTheory.Bridge.Coding

/-! Nats, with zero-mass summands interpreted by continuity. Each pair of
fine densities represents a common observation and one discarded prefix.
The logarithms are only compared under the proved support inclusion. -/

noncomputable section
namespace InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriers

open MeasureTheory Real

def term (x y : ℝ) := x * log (x/y)

theorem tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (supp : 0 < x → 0 < y) :
    x - y ≤ term x y := by
  rcases hx.eq_or_lt with hx | hx
  · simp [← hx, term, hy]
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos (supp hx) hx)) hx.le
  rw [mul_sub, mul_div_cancel₀ _ hx.ne', show y/x = (x/y)⁻¹ by rw [inv_div], log_inv] at h
  unfold term
  linarith

theorem log_sum {I : Type*} [Fintype I] (x y : I → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (supp : ∀ i, 0 < x i → 0 < y i) :
    term (∑ i, x i) (∑ i, y i) ≤ ∑ i, term (x i) (y i) := by
  by_cases h : ∃ i, 0 < x i
  · obtain ⟨k, hk⟩ := h
    have hx' : 0 < ∑ i, x i := Finset.sum_pos' (fun i _ => hx i) ⟨k, Finset.mem_univ _, hk⟩
    have hy' : 0 < ∑ i, y i := Finset.sum_pos' (fun i _ => hy i) ⟨k, Finset.mem_univ _, supp k hk⟩
    let r := (∑ i, x i)/(∑ i, y i)
    have hr : 0 < r := div_pos hx' hy'
    have step (i : I) :
        x i * log r + (x i - y i * r) ≤ term (x i) (y i) := by
      have g := tangent (hx i) (mul_nonneg (hy i) hr.le) (fun hi => mul_pos (supp i hi) hr)
      rcases (hx i).eq_or_lt with hi | hi
      · simpa [← hi, term] using g
      unfold term at *
      rw [show x i/(y i * r) = x i/y i/r by simp only [div_eq_mul_inv, mul_inv, mul_assoc], log_div (div_pos hi (supp i hi)).ne' hr.ne'] at g
      linarith
    have g := Finset.sum_le_sum (s := Finset.univ) fun i _ => step i
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
      show (∑ i, y i)*r = ∑ i, x i from mul_div_cancel₀ _ hy'.ne', sub_self, add_zero] at g
    exact g
  push Not at h
  have hz : x = fun _ => 0 := funext fun i => le_antisymm (h i) (hx i)
  simp [hz, term]

def binary (p : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) : ProbDist Bool where
  pmf b := if b then p else 1-p
  nonneg b := by cases b; exact sub_nonneg.mpr hp.2; exact hp.1
  sum_one := by simp

theorem binary_pinsker {p q : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (hq : q ∈ Set.Icc (0:ℝ) 1)
    (support : q = 0 → p = 0) (support' : 1-q = 0 → 1-p = 0) :
    2 * (p-q)^2 ≤ term p q + term (1-p) (1-q) := by
  have h := Bridge.pinsker_bool (binary p hp) (binary q hq)
    (by intro b; cases b; exact support'; exact support)
  have aux (x y : ℝ) (hx : 0 ≤ x) :
      log 2 * (if x ≤ 0 then 0 else x*log2 (x/y)) = term x y := by
    unfold term log2
    rcases hx.eq_or_lt with e | e
    · simp [← e]
    rw [ite_eq_right (not_le.mpr e)]
    field_simp [(log_pos (show (1:ℝ) < 2 by norm_num)).ne']
  simp only [klDivergence, Fintype.sum_bool, binary, Bool.false_eq_true, ite_false, ite_true,
    mul_add, aux _ _ hp.1, aux _ _ (sub_nonneg.mpr hp.2)] at h
  exact h

namespace Mass
variable (x : Mass)

theorem pinsker (supp : 0 < x.M → 0 < x.H) :
    2 * (x.est-x.q)^2 * x.T ≤ term x.M x.H + x.H - x.M := by
  by_cases hb : 0 < x.B
  · have ht : 0 < x.B+x.M := add_pos_of_pos_of_nonneg hb x.hm
    have hs : 0 < x.B+x.H := add_pos_of_pos_of_nonneg hb x.hh
    have hu : 1-x.U = x.B/(x.B+x.M) := by unfold U; field_simp; ring
    have hy : 1-x.Y = x.B/(x.B+x.H) := by unfold Y; field_simp; ring
    have hp := binary_pinsker x.boxU
      (show x.Y ∈ Set.Icc (0:ℝ) 1 from unit x.hh (le_add_of_nonneg_left hb.le))
      (by
        intro h
        have hh := (div_eq_zero_iff.mp h).resolve_right hs.ne'
        have hm := le_antisymm (not_lt.mp fun he => (supp he).ne' hh) x.hm
        simp [U, hm])
      (by rw [hy]; exact fun e => False.elim ((div_pos hb hs).ne' e))
    have hq : x.est-x.q = x.within*(x.U-x.Y) := by
      unfold est q within U Y
      field_simp
      ring
    have he : (x.est-x.q)^2 ≤ (x.U-x.Y)^2 := by
      rw [hq, mul_pow]
      have hw : x.within ∈ Set.Icc (0:ℝ) 1 := unit x.ha x.hab
      exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [hw.1, hw.2])
    have h1 : term (1-x.U) (1-x.Y)*(x.B+x.M) = x.B * log ((x.B+x.H)/(x.B+x.M)) := by
      rw [hu, hy, term, mul_right_comm, div_mul_cancel₀ _ ht.ne']
      congr 2
      field_simp
    have h2 : term x.U x.Y*(x.B+x.M) = term x.M x.H + x.M * log ((x.B+x.H)/(x.B+x.M)) := by
      rcases x.hm.eq_or_lt with hm | hm
      · simp [U, ← hm, term]
      have hh := supp hm
      rw [term, term, mul_right_comm, show x.U*(x.B+x.M) = x.M from x.mass_U, ← mul_add,
        ← log_mul (div_pos hm hh).ne' (div_pos hs ht).ne']
      unfold U Y
      congr 2
      field_simp
    have h3 := mul_le_mul_of_nonneg_right hp ht.le
    rw [add_mul, h1, h2] at h3
    have h4 := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hs ht)) ht.le
    rw [mul_sub, mul_div_cancel₀ _ ht.ne'] at h4
    unfold T
    linarith only [h3,h4,mul_le_mul_of_nonneg_right he ht.le]
  have h0 := le_antisymm (le_of_not_gt hb) x.bnonneg
  have ha := le_antisymm (x.hab.trans h0.le) x.ha
  simp only [est, q, ha, zero_div, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul]
  linarith [tangent x.hm x.hh supp]

end Mass
namespace Densities
open Filter
variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype ι]
variable (d : Densities μ ι)

theorem mse_kl (symm : ∀ i, (∫ y, d.released i y ∂μ) = ∫ y, d.actual i y ∂μ)
    (R : ℝ) (hr : 0 < R) (dom : ∀ y, (d.X y).M ≤ R * (d.X y).H) :
    2 * (∫ y, ((d.X y).est-(d.X y).q)^2 * (d.X y).T ∂μ) ≤
    ∫ y, term (d.X y).M (d.X y).H ∂μ := by
  have hs (y : Ω) (hm : 0 < (d.X y).M) : 0 < (d.X y).H := by
    exact pos_of_mul_pos_right (hm.trans_le (dom y)) hr.le
  have imse : Integrable (fun y => ((d.X y).est-(d.X y).q)^2 * (d.X y).T) μ := by
    apply d.iT.bdd_mul (c := 1) ((d.mEst.sub d.mQ).pow 2)
    refine Eventually.of_forall fun y => ?_
    have hq : (d.X y).q ∈ Set.Icc (0:ℝ) 1 := Mass.unit (d.X y).ha
      ((d.X y).hab.trans (le_add_of_nonneg_right (d.X y).hm))
    change ‖((d.X y).est - (d.X y).q)^2‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h := (d.X y).boxEst
    nlinarith [h.1,h.2,hq.1,hq.2]
  have ik : Integrable (fun y => term (d.X y).M (d.X y).H) μ := by
    apply ((d.iM.mul_const |log R|).add d.iH).mono'
    · exact (d.iM.aemeasurable.mul (d.iM.aemeasurable.div d.iH.aemeasurable).log).aestronglyMeasurable
    refine Eventually.of_forall fun y => ?_
    simp only [Real.norm_eq_abs, Pi.add_apply]
    apply abs_le.mpr
    have h := mul_nonneg (d.X y).hm (abs_nonneg (log R))
    constructor
    · linarith [tangent (d.X y).hm (d.X y).hh (hs y), (d.X y).hm]
    rcases (d.X y).hm.eq_or_lt with hm|hm
    · simp [term, ← hm, (d.X y).hh]
    have hu := log_le_log (div_pos hm (hs y hm)) ((div_le_iff₀ (hs y hm)).mpr (dom y))
    exact (mul_le_mul_of_nonneg_left (hu.trans (le_abs_self _)) hm.le).trans
      (le_add_of_nonneg_right (d.X y).hh)
  have heq : (∫ y, (d.X y).H ∂μ) = ∫ y, (d.X y).M ∂μ := by
    simp_rw [← d.released_sum, ← d.actual_sum]
    rw [integral_finsetSum _ (fun i _ => d.ir i), integral_finsetSum _ (fun i _ => d.ia i)]
    simp_rw [symm]
  have iht : Integrable (fun y => term (d.X y).M (d.X y).H + (d.X y).H) μ := ik.add d.iH
  have iht' : Integrable (fun y => term (d.X y).M (d.X y).H + (d.X y).H - (d.X y).M) μ :=
    iht.sub d.iM
  have h := integral_mono (imse.const_mul 2) iht'
    (fun y => by simpa only [mul_assoc] using (d.X y).pinsker (hs y))
  rw [integral_const_mul, integral_sub iht d.iM, integral_add ik d.iH, heq,
    add_sub_cancel_right] at h
  exact h
end Densities

namespace Decoder
variable {Ω C ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {R : ι → Type*} [∀ i, Fintype (R i)] [∀ i, AddGroup (R i)]
  [Fintype C] [Fintype ι] (d : Decoder μ C R)

omit [Fintype ι] in
theorem dominates (i : ι) (y : Ω) :
    d.loss i y ≤ Fintype.card (R i) * d.released i y := by
  rw [d.released_eq, Translation.avg, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  have h := Finset.single_le_sum (f := fun r => d.loss i (d.G.shift i r y))
    (fun r _ => d.loss_nonneg _ _) (Finset.mem_univ (0 : R i))
  rwa [d.G.zero] at h

theorem mse_kl :
    2 * (∫ y, ((d.raw y).est-(d.raw y).q)^2 * (d.raw y).T ∂μ) ≤
    ∫ y, term (d.raw y).M (d.raw y).H ∂μ := by
  apply d.densities.mse_kl d.symmetry (1 + ∑ i, (Fintype.card (R i) : ℝ)) (by positivity)
  intro y
  rw [← d.densities.actual_sum, ← d.densities.released_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  refine (d.dominates i y).trans (mul_le_mul_of_nonneg_right ?_ (d.released_nonneg i y))
  exact (Finset.single_le_sum (f := fun i => (Fintype.card (R i) : ℝ))
    (fun i _ => Nat.cast_nonneg _) (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)

end Decoder
end InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriers
