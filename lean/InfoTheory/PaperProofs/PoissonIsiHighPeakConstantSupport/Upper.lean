import InfoTheory.PaperProofs.PoissonIsiHighPeakConstantSupport.UpperStep
import InfoTheory.PaperProofs.PoissonIsiHighPeakConstantSupport.PoissonEntropy
import InfoTheory.PaperProofs.PoissonIsiHighPeakConstantSupport.Info

/-! The capacity upper bound for given parameters of the output weights. -/

noncomputable section
namespace InfoTheory.PaperProofs.PoissonIsiHighPeakConstant
open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal NNReal

/-- A sub-probability vector on a countable set is dominated by a probability measure. -/
lemma exists_prob_ge {Y : Type*} [MeasurableSpace Y] [Countable Y] [MeasurableSingletonClass Y]
    [Nonempty Y] {q : Y → ℝ≥0∞} (hq : ∑' y, q y ≤ 1) :
    ∃ Q : Measure Y, IsProbabilityMeasure Q ∧ ∀ y, q y ≤ Q {y} := by
  classical
  let y0 : Y := Classical.arbitrary Y
  refine ⟨Measure.sum (fun y => q y • Measure.dirac y) + (1 - ∑' y, q y) • Measure.dirac y0,
    ⟨?_⟩, fun y => ?_⟩
  · simp [Measure.sum_apply _ MeasurableSet.univ, add_tsub_cancel_of_le hq]
  · rw [Measure.add_apply, Measure.sum_apply _ (measurableSet_singleton y)]
    refine le_trans ?_ (le_self_add)
    refine le_trans ?_ (ENNReal.le_tsum y)
    simp

lemma pi_eval_integral {n : ℕ} (m : Fin n → ℝ) (t : Fin n) {f : ℕ → ℝ}
    (hf : Integrable f (Po (m t))) :
    Integrable (fun y : Fin n → ℕ => f (y t)) (Measure.pi fun t => Po (m t)) ∧
      ∫ y : Fin n → ℕ, f (y t) ∂(Measure.pi fun t => Po (m t)) = ∫ k, f k ∂Po (m t) := by
  have hp := measurePreserving_eval (fun t => Po (m t)) t
  have hfm : AEStronglyMeasurable f (Po (m t)) := hf.aestronglyMeasurable
  refine ⟨(hp.integrable_comp hfm).mpr hf, ?_⟩
  conv_rhs => rw [← hp.map_eq]
  rw [integral_map hp.measurable.aemeasurable (by rw [hp.map_eq]; exact hfm)]

/-- Entropy of a product of Poisson laws. -/
lemma pi_entropy {n : ℕ} (m : Fin n → ℝ) (hm : ∀ t, 0 ≤ m t) :
    Integrable (fun y => -Real.log ((Measure.pi fun t => Po (m t)).real {y}))
        (Measure.pi fun t => Po (m t)) ∧
      ∫ y, -Real.log ((Measure.pi fun t => Po (m t)).real {y}) ∂(Measure.pi fun t => Po (m t)) =
        ∑ t, poissonEntropy (m t) := by
  set μ := Measure.pi fun t => Po (m t)
  have hr : ∀ y : Fin n → ℕ, μ.real {y} = ∏ t, (Po (m t)).real {y t} := fun y => by
    simp only [μ, measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  have hae : (fun y => -Real.log (μ.real {y})) =ᵐ[μ]
      fun y => ∑ t, -Real.log ((Po (m t)).real {y t}) := by
    refine ae_iff_of_countable.mpr fun y hy => ?_
    have hy' : μ.real {y} ≠ 0 := by
      rw [measureReal_def]; exact ENNReal.toReal_ne_zero.mpr ⟨hy, measure_ne_top _ _⟩
    rw [hr] at hy'
    change -Real.log (μ.real {y}) = ∑ t, -Real.log ((Po (m t)).real {y t})
    rw [hr, Real.log_prod fun t ht => (Finset.prod_ne_zero_iff.mp hy') t ht, Finset.sum_neg_distrib]
  have hi : ∀ t ∈ Finset.univ, Integrable
      (fun y : Fin n → ℕ => -Real.log ((Po (m t)).real {y t})) μ := fun t _ =>
    (pi_eval_integral m t (poissonEntropy_integrable (hm t))).1
  refine ⟨(integrable_finsetSum _ hi).congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, integral_finsetSum _ hi]
  exact Finset.sum_congr rfl fun t _ =>
    (pi_eval_integral m t (poissonEntropy_integrable (hm t))).2

namespace Params
variable {P : Params}

/-- The penalty for inaccurate states, per step. -/
def drift (P : Params) : ℝ := P.kap * P.T * ((Real.sqrt P.M + 1) / (P.p0 * P.A))

/-- **Mean cost of one step minus the conditional entropy.** -/
lemma mean_cost_le (h : P.Good) {m0 V : ℝ} (hm0 : 0 < m0)
    (hsmall : -Real.log P.eta + P.osc + 2 * Real.log (m0 + 2) + P.drift ≤ V)
    (hbig : -Real.log (1 - P.eta) + Real.log P.Z -
      1 / 2 * Real.log (2 * Real.pi * Real.exp 1) + 5 / (2 * m0) +
        2 * Real.sqrt P.M / (P.M + 2) + P.drift ≤ V) {m : ℝ} (hm : 0 ≤ m) (hmM : m ≤ P.M) :
    Integrable (P.cost m0 m) (Po m) ∧ ∫ y, P.cost m0 m y ∂Po m ≤ V + poissonEntropy m := by
  have hk := h.kap0
  have h0 := h.h0
  have hA := h.hA
  have hM := h.M0
  obtain ⟨ia, ea⟩ := po_abs hm
  have hsq : Real.sqrt m ≤ Real.sqrt P.M := Real.sqrt_le_sqrt hmM
  have hD : Integrable (fun y : ℕ => P.kap * P.T * ((|(y : ℝ) - m| + 1) / (P.p0 * P.A))) (Po m) :=
    ((ia.add (integrable_const 1)).div_const _).const_mul _
  have eD : ∫ y : ℕ, P.kap * P.T * ((|(y : ℝ) - m| + 1) / (P.p0 * P.A)) ∂Po m ≤ P.drift := by
    rw [integral_const_mul, integral_div, integral_add ia (integrable_const 1)]
    simp only [integral_const, probReal_univ, one_smul]
    unfold drift
    gcongr
    exact ea.trans hsq
  unfold cost
  split_ifs with hc
  · have hmp : 0 < m := hm0.trans hc
    obtain ⟨il, el⟩ := po_log hm (le_refl (1 : ℝ))
    have i1 : Integrable (fun y : ℕ => -Real.log (1 - P.eta) + Real.log P.Z +
        1 / 2 * Real.log ((y : ℝ) + 1)) (Po m) := (integrable_const _).add (il.const_mul _)
    have i2 : Integrable (fun y : ℕ => 2 * |(y : ℝ) - m| / (P.M + 2)) (Po m) :=
      (ia.const_mul 2).div_const _
    have ib : Integrable (P.big m) (Po m) := i1.add i2
    refine ⟨ib.add hD, ?_⟩
    rw [integral_add ib hD]
    have eb : ∫ y, P.big m y ∂Po m ≤ -Real.log (1 - P.eta) + Real.log P.Z +
        1 / 2 * Real.log (m + 1) + 2 * Real.sqrt P.M / (P.M + 2) := by
      unfold big
      rw [integral_add i1 i2, integral_add (integrable_const _) (il.const_mul _),
        integral_const_mul, integral_div, integral_const_mul]
      simp only [integral_const, probReal_univ, one_smul]
      have : 2 * ∫ y : ℕ, |(y : ℝ) - m| ∂Po m ≤ 2 * Real.sqrt P.M := by linarith
      have : (2 * ∫ y : ℕ, |(y : ℝ) - m| ∂Po m) / (P.M + 2) ≤ 2 * Real.sqrt P.M / (P.M + 2) := by
        gcongr
      linarith
    have hH := poissonEntropy_ge hmp
    have e1 : Real.log (2 * Real.pi * Real.exp 1 * m) =
        Real.log (2 * Real.pi * Real.exp 1) + Real.log m :=
      Real.log_mul (by positivity) hmp.ne'
    have e2 : Real.log (m + 1) ≤ Real.log m + 1 / m := by
      have := Real.log_le_sub_one_of_pos (show 0 < (m + 1) / m by positivity)
      rw [Real.log_div (by positivity) hmp.ne', add_div, div_self hmp.ne'] at this
      linarith
    have e3 : 1 / m ≤ 1 / m0 := one_div_le_one_div_of_le hm0 hc.le
    have e4 : 2 / m = 2 * (1 / m) := by ring
    have e5 : 5 / (2 * m0) = 5 / 2 * (1 / m0) := by field_simp
    rw [e1, e4] at hH
    rw [e5] at hbig
    linarith
  · obtain ⟨il, el⟩ := po_log hm (show (1 : ℝ) ≤ 2 by norm_num)
    have is : Integrable P.small (Po m) := (integrable_const _).add (il.const_mul 2)
    refine ⟨is.add hD, ?_⟩
    rw [integral_add is hD]
    have es : ∫ y, P.small y ∂Po m ≤ -Real.log P.eta + P.osc + 2 * Real.log (m0 + 2) := by
      unfold small
      rw [integral_add (integrable_const _) (il.const_mul 2), integral_const_mul]
      simp only [integral_const, probReal_univ, one_smul]
      have := Real.log_le_log (by positivity) (show m + 2 ≤ m0 + 2 by linarith [not_lt.mp hc])
      linarith
    have := poissonEntropy_nonneg m
    linarith

/-- **Capacity upper bound for given parameters.** -/
theorem capN_le_param (h : P.Good) {m0 V : ℝ} (hm0 : 0 < m0) (hV : 0 ≤ V)
    (hsmall : -Real.log P.eta + P.osc + 2 * Real.log (m0 + 2) + P.drift ≤ V)
    (hbig : -Real.log (1 - P.eta) + Real.log P.Z -
      1 / 2 * Real.log (2 * Real.pi * Real.exp 1) + 5 / (2 * m0) +
        2 * Real.sqrt P.M / (P.M + 2) + P.drift ≤ V) {n : ℕ} (hn : 0 < n) :
    capN P.l0 P.p0 P.p1 P.A n ≤ ENNReal.ofReal (V + P.osc / n + P.rst / P.T) := by
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hA := h.hA
  have hT : (0 : ℝ) < P.T := by exact_mod_cast h.hT
  obtain ⟨Q, hQ, hQge⟩ := exists_prob_ge (tsum_wP_le h n 0 h00 0)
  have key : ∀ x : Fin n → ℝ, (∀ t, x t ∈ Icc 0 P.A) →
      klDiv (isiChannelZero P.l0 P.p0 P.p1 n x) Q ≤
        ENNReal.ofReal (n * (V + P.osc / n + P.rst / P.T)) := by
    intro x hx
    set u : Fin n → ℝ := fun t => x t / P.A
    have hu : ∀ t, u t ∈ Icc (0 : ℝ) 1 := fun t =>
      ⟨div_nonneg (hx t).1 hA.le, (div_le_one hA).mpr (hx t).2⟩
    set u' : Fin (n + 1) → ℝ := Fin.cons 0 u
    have hu' : ∀ t, u' t ∈ Icc (0 : ℝ) 1 := fun t => Fin.cases h00 hu t
    set m : Fin n → ℝ := fun t => P.mean (u' t.castSucc) (u t) with hm
    have hlaw : isiChannelZero P.l0 P.p0 P.p1 n x = Measure.pi fun t => Po (m t) := by
      rw [isiChannelZero_apply]
      unfold isiLaw
      congr 1; ext1 t
      have e1 : ∀ i : Fin (n + 1), startZero x i = P.A * u' i := fun i =>
        Fin.cases (by simp [startZero, u']) (fun j => by
          simp only [startZero, u', u, Fin.cons_succ]; field_simp) i
      have e2 : outMean P.l0 P.p0 P.p1 (startZero x) t = m t := by
        unfold outMean
        rw [e1, e1]; rfl
      rw [e2]
    have hmn : ∀ t, 0 ≤ m t := fun t => mean_nonneg h (hu' _) (hu t)
    have hcost := fun t => mean_cost_le h hm0 hsmall hbig (hmn t) (mean_le h (hu' _) (hu t))
    obtain ⟨hHi, hHe⟩ := pi_entropy m hmn
    rw [hlaw]
    have hi : ∀ t ∈ Finset.univ, Integrable (fun y : Fin n → ℕ => P.cost m0 (m t) (y t))
        (Measure.pi fun t => Po (m t)) := fun t _ => (pi_eval_integral m t (hcost t).1).1
    have hsum := integrable_finsetSum _ hi
    set K : ℝ := P.osc + P.rst * (n / P.T) with hK
    refine (klDiv_le_crossEntropy _ Q (q := P.wP n 0 0)
      (a := fun y => ∑ t, P.cost m0 (m t) (y t) + K) (wP_pos h n 0 0) hQge (fun y => ?_)
      (hsum.add (integrable_const K)) hHi).trans (ENNReal.ofReal_le_ofReal ?_)
    · have := neg_log_wP_le h m0 n 0 h.hT 0 h00 0 h00 u hu y
      refine this.trans (le_of_eq ?_)
      simp only [sub_self, abs_zero, mul_zero, add_zero, Nat.cast_zero, zero_add, hK, osc]
      ring
    · rw [integral_add hsum (integrable_const K), integral_finsetSum _ hi, hHe]
      simp only [integral_const, probReal_univ, one_smul]
      have h1 : ∑ t, ∫ y : Fin n → ℕ, P.cost m0 (m t) (y t) ∂(Measure.pi fun t => Po (m t)) ≤
          ∑ t, (V + poissonEntropy (m t)) := Finset.sum_le_sum fun t _ => by
        rw [(pi_eval_integral m t (hcost t).1).2]; exact (hcost t).2
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at h1
      have e : (n : ℝ) * (V + P.osc / n + P.rst / P.T) = n * V + K := by
        rw [hK]; field_simp; ring
      rw [e]; linarith
  unfold capN
  refine ENNReal.div_le_of_le_mul (iSup₂_le fun R hR => ?_)
  haveI := hR.prob
  have e : ENNReal.ofReal (V + P.osc / n + P.rst / P.T) * (n : ℝ≥0∞) =
      ENNReal.ofReal (n * (V + P.osc / n + P.rst / P.T)) := by
    rw [mul_comm, ENNReal.ofReal_mul hn0.le, ENNReal.ofReal_natCast]
  rw [e]
  refine info_le_of_forall_klDiv R _ Q ?_
  filter_upwards [hR.peak] with x hx
  exact key x hx

end Params
end InfoTheory.PaperProofs.PoissonIsiHighPeakConstant
