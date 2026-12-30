import InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport.CarrySeparatedMix
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Continuity of finite-input carry channels under dominated approximation

The output alphabet may be countable and the noise entropy may be infinite. A
positive input probability controls its corresponding row's likelihood ratio.
This permits dominated convergence of the row KL sums under PMF truncation.
-/

open scoped BigOperators
open Filter Topology MeasureTheory

namespace InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport

private theorem carryKLTerm_abs_le {a p q : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) (hp : 0 ≤ p)
    (hq : 0 ≤ q) (ham : a * p ≤ q) :
    |carryKLTerm p q| ≤ q + p * (-Real.log a) := by
  have hca : 0 ≤ -Real.log a := neg_nonneg.mpr (Real.log_nonpos ha.le ha₁)
  rcases hp.eq_or_lt with h₀ | h₁
  · simp [← h₀, carryKLTerm, hq]
  have hq₁ : 0 < q := (mul_pos ha h₁).trans_le ham
  rw [carryKLTerm_eq_mul_log, abs_mul, abs_of_nonneg hp]
  by_cases h : p ≤ q
  · have hlog := Real.log_le_sub_one_of_pos (div_pos hq₁ h₁)
    have hneg : Real.log (p / q) ≤ 0 := Real.log_nonpos (div_nonneg hp hq)
      ((div_le_one hq₁).mpr h)
    rw [abs_of_nonpos hneg, Real.log_div h₁.ne' hq₁.ne']
    rw [Real.log_div hq₁.ne' h₁.ne'] at hlog
    calc
      p * -(Real.log p - Real.log q) = p * (Real.log q - Real.log p) := by ring
      _ ≤ p * (q / p - 1) := mul_le_mul_of_nonneg_left hlog hp
      _ = q - p := by field_simp [h₁.ne']
      _ ≤ q + p * (-Real.log a) := by linarith only [hp, mul_nonneg hp hca]
  · have hposlog : 0 ≤ Real.log (p / q) := Real.log_nonneg ((one_le_div hq₁).mpr (le_of_not_ge h))
    rw [abs_of_nonneg hposlog]
    have hdiv : p / q ≤ 1 / a := by
      rw [div_le_div_iff₀ hq₁ ha, one_mul, mul_comm p]
      exact ham
    have hlog := Real.log_le_log (div_pos h₁ hq₁) hdiv
    rw [Real.log_div one_ne_zero ha.ne', Real.log_one, zero_sub] at hlog
    exact (mul_le_mul_of_nonneg_left hlog hp).trans (le_add_of_nonneg_left hq)

private theorem carryKLTerm_eq_negMulLog_sub {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    carryKLTerm p q = -Real.negMulLog p - p * Real.log q := by
  rcases hp.eq_or_lt with h₀ | h₁
  · simp [← h₀, carryKLTerm]
  rw [carryKLTerm_eq_mul_log, Real.log_div h₁.ne' hq.ne']
  unfold Real.negMulLog
  ring

private theorem carryKLTerm_tendsto {ι : Type*} {l : Filter ι} {a p q : ℝ} {pn qn : ι → ℝ}
    (ha : 0 < a) (ha₁ : a ≤ 1) (hp : 0 ≤ p) (hq : 0 ≤ q) (ham : a * p ≤ q)
    (hpn : ∀ n, 0 ≤ pn n) (hqn : ∀ n, 0 ≤ qn n) (hamn : ∀ n, a * pn n ≤ qn n)
    (hp_t : Tendsto pn l (𝓝 p)) (hq_t : Tendsto qn l (𝓝 q)) :
    Tendsto (fun n => carryKLTerm (pn n) (qn n)) l (𝓝 (carryKLTerm p q)) := by
  rcases hq.eq_or_lt with hq₀ | hq₁
  · have hp₀ : p = 0 := by
      have hmul : a * p = 0 := le_antisymm (ham.trans_eq hq₀.symm) (mul_nonneg ha.le hp)
      exact (mul_eq_zero.mp hmul).resolve_left ha.ne'
    have hlim := hq_t.add (hp_t.mul_const (-Real.log a))
    have hlim₀ : Tendsto (fun n => qn n + pn n * (-Real.log a)) l (𝓝 0) := by
      simpa only [← hq₀, hp₀, zero_mul, add_zero] using hlim
    have ht : Tendsto (fun n => carryKLTerm (pn n) (qn n)) l (𝓝 0) :=
      squeeze_zero_norm (fun n => by
        rw [Real.norm_eq_abs]
        exact carryKLTerm_abs_le ha ha₁ (hpn n) (hqn n) (hamn n)) hlim₀
    simpa [carryKLTerm, hp₀] using ht
  · have hlog := (Real.continuousAt_log hq₁.ne').tendsto.comp hq_t
    have hφ := Real.continuous_negMulLog.continuousAt.tendsto.comp hp_t
    have ht := hφ.neg.sub (hp_t.mul hlog)
    rw [← carryKLTerm_eq_negMulLog_sub hp hq₁] at ht
    refine ht.congr' ?_
    filter_upwards [hq_t.eventually (Ioi_mem_nhds hq₁)] with n hn
    exact (carryKLTerm_eq_negMulLog_sub (hpn n) hn).symm

/-- A likelihood ratio bound controls the total absolute KL sum. -/
theorem carryKLSum_norm_le_of_domination {β : Type*} (P Q : GroupPMF β)
    {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) (hdom : ∀ y, a * P.pmf y ≤ Q.pmf y) :
    ‖∑' y : β, carryKLTerm (P.pmf y) (Q.pmf y)‖ ≤ 1 - Real.log a := by
  have hb (y : β) : ‖carryKLTerm (P.pmf y) (Q.pmf y)‖ ≤ Q.pmf y + P.pmf y * (-Real.log a) := by
    rw [Real.norm_eq_abs]
    exact carryKLTerm_abs_le ha ha₁ (P.nonneg y) (Q.nonneg y) (hdom y)
  have hi := Q.summable.add (P.summable.mul_right (-Real.log a))
  have hn := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hi
  have hsum := (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum hb hi)
  rw [Q.summable.tsum_add (P.summable.mul_right (-Real.log a)), tsum_mul_right,
    Q.tsum_one, P.tsum_one, one_mul] at hsum
  simpa only [sub_eq_add_neg] using hsum

/-- Pointwise PMF approximation preserves the KL sum under common likelihood
ratio and summable output bounds. -/
theorem carryKLSum_tendsto_of_domination {ι β : Type*} {l : Filter ι}
    (P Q : GroupPMF β) (Pn Qn : ι → GroupPMF β) {a C : ℝ}
    (ha : 0 < a) (ha₁ : a ≤ 1) (hdom : ∀ y, a * P.pmf y ≤ Q.pmf y)
    (hdomn : ∀ n y, a * (Pn n).pmf y ≤ (Qn n).pmf y)
    (hbP : ∀ᶠ n in l, ∀ y, (Pn n).pmf y ≤ C * P.pmf y)
    (hbQ : ∀ᶠ n in l, ∀ y, (Qn n).pmf y ≤ C * Q.pmf y)
    (hp : ∀ y, Tendsto (fun n => (Pn n).pmf y) l (𝓝 (P.pmf y)))
    (hq : ∀ y, Tendsto (fun n => (Qn n).pmf y) l (𝓝 (Q.pmf y))) :
    Tendsto (fun n => ∑' y : β, carryKLTerm ((Pn n).pmf y) ((Qn n).pmf y)) l
      (𝓝 (∑' y : β, carryKLTerm (P.pmf y) (Q.pmf y))) := by
  let b (y : β) := C * (Q.pmf y + P.pmf y * (-Real.log a))
  have hbs : Summable b := (Q.summable.add (P.summable.mul_right (-Real.log a))).mul_left C
  refine tendsto_tsum_of_dominated_convergence hbs (fun y => ?_) ?_
  · exact carryKLTerm_tendsto ha ha₁ (P.nonneg y) (Q.nonneg y) (hdom y)
      (fun n => (Pn n).nonneg y) (fun n => (Qn n).nonneg y) (fun n => hdomn n y)
      (hp y) (hq y)
  · filter_upwards [hbP, hbQ] with n hnP hnQ y
    have hlog : 0 ≤ -Real.log a := neg_nonneg.mpr (Real.log_nonpos ha.le ha₁)
    rw [Real.norm_eq_abs]
    calc
      _ ≤ (Qn n).pmf y + (Pn n).pmf y * (-Real.log a) :=
        carryKLTerm_abs_le ha ha₁ ((Pn n).nonneg y) ((Qn n).nonneg y) (hdomn n y)
      _ ≤ C * Q.pmf y + (C * P.pmf y) * (-Real.log a) :=
        add_le_add (hnQ y) (mul_le_mul_of_nonneg_right (hnP y) hlog)
      _ = b y := by dsimp only [b]; ring

/-- Finite-input information converges under pointwise convergence and a
uniform integrable envelope for the output PMFs. In particular, the envelope
can be twice the limiting outputs, as in conditioning on expanding finite sets. -/
theorem treeChannelMI_tendsto_of_dominated {ι V β : Type*} [Fintype V] {l : Filter ι}
    (J : ProbDist V) (P : V → GroupPMF β) (Pn : ι → V → GroupPMF β)
    {C : ℝ} (_hC : 0 ≤ C)
    (hbound : ∀ᶠ n in l, ∀ v y, (Pn n v).pmf y ≤ C * (P v).pmf y)
    (hconv : ∀ v y, Tendsto (fun n => (Pn n v).pmf y) l (𝓝 ((P v).pmf y))) :
    Tendsto (fun n => treeChannelMI J (Pn n)) l (𝓝 (treeChannelMI J P)) := by
  let M (A : V → GroupPMF β) (y : β) := carryChannelMarginal J A y
  have hmNonneg (A : V → GroupPMF β) (y : β) : 0 ≤ M A y :=
    Finset.sum_nonneg fun v _ => mul_nonneg (J.nonneg v) ((A v).nonneg y)
  have hmGe (A : V → GroupPMF β) (v : V) (y : β) : J.pmf v * (A v).pmf y ≤ M A y :=
    Finset.single_le_sum (fun w _ => mul_nonneg (J.nonneg w) ((A w).nonneg y)) (Finset.mem_univ v)
  have hmSummable (A : V → GroupPMF β) : Summable (M A) :=
    summable_sum fun v _ => (A v).summable.mul_left _
  have hmLimit (y : β) : Tendsto (fun n => M (Pn n) y) l (𝓝 (M P y)) :=
    tendsto_finsetSum _ fun v _ => (hconv v y).const_mul _
  change
    Tendsto (fun n => ∑ v : V, J.pmf v * ∑' y : β, carryKLTerm ((Pn n v).pmf y) (M (Pn n) y))
      l (𝓝 (∑ v : V, J.pmf v * ∑' y : β, carryKLTerm ((P v).pmf y) (M P y)))
  apply tendsto_finsetSum
  intro v _
  by_cases hv : 0 < J.pmf v
  · let a := J.pmf v
    have ha₁ : a ≤ 1 := by
      rw [← J.sum_one]
      exact Finset.single_le_sum (fun w _ => J.nonneg w) (Finset.mem_univ v)
    let u (y : β) := C * (M P y + (P v).pmf y * (-Real.log a))
    have hu : Summable u :=
      ((hmSummable P).add ((P v).summable.mul_right _)).mul_left _
    apply Tendsto.const_mul a
    refine tendsto_tsum_of_dominated_convergence hu (fun y => ?_) ?_
    · exact carryKLTerm_tendsto hv ha₁ ((P v).nonneg y) (hmNonneg P y) (hmGe P v y)
        (fun n => (Pn n v).nonneg y) (fun n => hmNonneg (Pn n) y) (fun n => hmGe (Pn n) v y)
        (hconv v y) (hmLimit y)
    · filter_upwards [hbound] with n hn y
      have hmC : M (Pn n) y ≤ C * M P y := by
        dsimp only [M, carryChannelMarginal]
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro j _
        rw [mul_left_comm C]
        exact mul_le_mul_of_nonneg_left (hn j y) (J.nonneg j)
      have hc : 0 ≤ -Real.log a := neg_nonneg.mpr (Real.log_nonpos hv.le ha₁)
      rw [Real.norm_eq_abs]
      calc
        _ ≤ M (Pn n) y + (Pn n v).pmf y * (-Real.log a) :=
          carryKLTerm_abs_le hv ha₁ ((Pn n v).nonneg y) (hmNonneg (Pn n) y) (hmGe (Pn n) v y)
        _ ≤ C * M P y + (C * (P v).pmf y) * (-Real.log a) :=
          add_le_add hmC (mul_le_mul_of_nonneg_right (hn v y) hc)
        _ = u y := by dsimp only [u]; ring
  · have heq : J.pmf v = 0 := le_antisymm (not_lt.mp hv) (J.nonneg v)
    simp only [heq, zero_mul]
    exact tendsto_const_nhds

/-- Absolute information of a finite-input channel is bounded by its input
alphabet size, uniformly over countable output laws. -/
theorem treeChannelMI_abs_le_card {V β : Type*} [Fintype V] (J : ProbDist V)
    (P : V → GroupPMF β) : |treeChannelMI J P| ≤ Fintype.card V := by
  let M := carryChannelMarginal J P
  have hmSummable : Summable M := summable_sum fun v _ => (P v).summable.mul_left _
  have hmOne : ∑' y : β, M y = 1 := by
    unfold M carryChannelMarginal
    rw [Summable.tsum_finsetSum fun v _ => (P v).summable.mul_left _]
    simp_rw [tsum_mul_left, (P _).tsum_one, mul_one]
    exact J.sum_one
  have hrow (v : V) : |J.pmf v * ∑' y : β, carryKLTerm ((P v).pmf y) (M y)| ≤ 1 := by
    let a := J.pmf v
    by_cases ha : 0 < a
    · have ha₁ : a ≤ 1 := by
        rw [← J.sum_one]
        exact Finset.single_le_sum (fun w _ => J.nonneg w) (Finset.mem_univ v)
      have hb (y : β) : ‖carryKLTerm ((P v).pmf y) (M y)‖ ≤ M y + (P v).pmf y * (-Real.log a) := by
        rw [Real.norm_eq_abs]
        apply carryKLTerm_abs_le ha ha₁ ((P v).nonneg y)
        · exact Finset.sum_nonneg fun w _ => mul_nonneg (J.nonneg w) ((P w).nonneg y)
        · exact Finset.single_le_sum (fun w _ => mul_nonneg (J.nonneg w) ((P w).nonneg y))
            (Finset.mem_univ v)
      have hi := hmSummable.add ((P v).summable.mul_right (-Real.log a))
      have hnorm := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hi
      have hr := (norm_tsum_le_tsum_norm hnorm).trans (hnorm.tsum_le_tsum hb hi)
      rw [hmSummable.tsum_add ((P v).summable.mul_right (-Real.log a)), tsum_mul_right,
        hmOne, (P v).tsum_one, one_mul, Real.norm_eq_abs] at hr
      change |a * _| ≤ 1
      rw [abs_mul, abs_of_nonneg ha.le]
      calc
        _ ≤ a * (1 + (-Real.log a)) := mul_le_mul_of_nonneg_left hr ha.le
        _ = a + Real.negMulLog a := by unfold Real.negMulLog; ring
        _ ≤ 1 := by linarith only [Real.negMulLog_le_one_sub_self ha.le]
    · have heq : J.pmf v = 0 := le_antisymm (not_lt.mp ha) (J.nonneg v)
      simp [heq]
  change |∑ v : V, J.pmf v * ∑' y : β, carryKLTerm ((P v).pmf y) (M y)| ≤ _
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun v _ => hrow v).trans_eq (by simp))

private noncomputable def carryPhaseKernel
    (k : ℕ) (hk : 1 ≤ k) (r : ℕ) (W : GroupPMF ℤ) (f : ℝ) : ℝ :=
  if h : 0 < f ∧ f < 1 then
    treeChannelMI (carryCondDist k hk f h.1 h.2) (fun j : Fin k => shiftPMF W ((r : ℤ) * (j : ℤ)))
  else 0

private theorem carryPhaseKernel_measurable (k : ℕ) (hk : 1 ≤ k) (r : ℕ) (W : GroupPMF ℤ) :
    Measurable (carryPhaseKernel k hk r W) := by
  let P (j : Fin k) := shiftPMF W ((r : ℤ) * (j : ℤ))
  let p (j : Fin k) (f : ℝ) := irwinHallPDF k ((j : ℝ) + f)
  let M (y : ℤ) (f : ℝ) := ∑ j : Fin k, p j f * (P j).pmf y
  let B (f : ℝ) := ∑ j : Fin k, p j f * ∑' y : ℤ, carryKLTerm ((P j).pmf y) (M y f)
  have heq : carryPhaseKernel k hk r W = (Set.Ioo (0 : ℝ) 1).indicator B := by
    funext f
    by_cases hf : f ∈ Set.Ioo (0 : ℝ) 1
    · rw [Set.indicator_of_mem hf]
      unfold carryPhaseKernel
      rw [dite_eq_left (Set.mem_Ioo.mp hf)]
      rfl
    · rw [Set.indicator_of_notMem hf]
      exact dite_eq_right hf
  have hp (j : Fin k) : Measurable (p j) :=
    (irwinHallPDF_measurable k).comp (measurable_const.add measurable_id)
  have hM (y : ℤ) : Measurable (M y) := Finset.measurable_sum _ fun j _ =>
    (hp j).mul measurable_const
  rw [heq]
  refine Measurable.indicator (Finset.measurable_sum _ fun j _ => (hp j).mul ?_) measurableSet_Ioo
  apply Measurable.tsum
  intro y
  simp_rw [carryKLTerm_eq_mul_log]
  exact measurable_const.mul (Real.measurable_log.comp (measurable_const.div (hM y)))

/-- The carry-jitter overhead converges under dominated pointwise approximation
of its integer noise law. -/
theorem carryJitterOverhead_tendsto_of_dominated {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (k : ℕ) (hk : 1 ≤ k) (r : ℕ) (W : GroupPMF ℤ) (Wn : ι → GroupPMF ℤ)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ᶠ n in l, ∀ z, (Wn n).pmf z ≤ C * W.pmf z)
    (hconv : ∀ z, Tendsto (fun n => (Wn n).pmf z) l (𝓝 (W.pmf z))) :
    Tendsto (fun n => carryJitterOverhead k hk r (Wn n)) l (𝓝 (carryJitterOverhead k hk r W)) := by
  change Tendsto (fun n => ∫ f in Set.Ioo (0 : ℝ) 1, carryPhaseKernel k hk r (Wn n) f)
    l (𝓝 (∫ f in Set.Ioo (0 : ℝ) 1, carryPhaseKernel k hk r W f))
  refine tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ => (k : ℝ))
    (Eventually.of_forall fun n => (carryPhaseKernel_measurable k hk r (Wn n)).aestronglyMeasurable)
    ?_ (integrableOn_const (hs := measure_Ioo_lt_top.ne)) ?_
  · exact Eventually.of_forall fun n => by
      filter_upwards [ae_restrict_mem (measurableSet_Ioo : MeasurableSet (Set.Ioo (0 : ℝ) 1))]
        with f hf
      unfold carryPhaseKernel
      rw [dite_eq_left (Set.mem_Ioo.mp hf), Real.norm_eq_abs]
      simpa using treeChannelMI_abs_le_card (carryCondDist k hk f hf.1 hf.2)
        (fun j : Fin k => shiftPMF (Wn n) ((r : ℤ) * (j : ℤ)))
  · filter_upwards [ae_restrict_mem (measurableSet_Ioo : MeasurableSet (Set.Ioo (0 : ℝ) 1))]
      with f hf
    simp only [carryPhaseKernel, dite_eq_left (Set.mem_Ioo.mp hf)]
    refine treeChannelMI_tendsto_of_dominated _ _ _ hC ?_ ?_
    · filter_upwards [hbound] with n hn j z
      exact hn (z - (r : ℤ) * (j : ℤ))
    · intro j z
      exact hconv (z - (r : ℤ) * (j : ℤ))

private theorem carryPhaseKernel_integrable (k : ℕ) (hk : 1 ≤ k) (r : ℕ) (W : GroupPMF ℤ) :
    IntegrableOn (carryPhaseKernel k hk r W) (Set.Ioo 0 1) volume := by
  have hc : IntegrableOn (fun _ : ℝ => (k : ℝ)) (Set.Ioo 0 1) volume :=
    integrableOn_const (hs := measure_Ioo_lt_top.ne)
  refine hc.mono' (carryPhaseKernel_measurable k hk r W).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioo : MeasurableSet (Set.Ioo (0 : ℝ) 1))]
    with f hf
  unfold carryPhaseKernel
  rw [dite_eq_left (Set.mem_Ioo.mp hf), Real.norm_eq_abs]
  simpa using treeChannelMI_abs_le_card (carryCondDist k hk f hf.1 hf.2)
    (fun j : Fin k => shiftPMF W ((r : ℤ) * (j : ℤ)))

/-- Revealing the component of a finite mixture gives an upper bound on its
carry-jitter overhead. -/
theorem carryJitterOverhead_finiteMixture_le {ι : Type*} [Fintype ι] (w : ProbDist ι)
    (k : ℕ) (hk : 1 ≤ k) (r : ℕ) (P : ι → GroupPMF ℤ) (S : Finset ℤ)
    (hS : ∀ i (j : Fin k) z, z ∉ S → (P i).pmf (z - (r : ℤ) * (j : ℤ)) = 0) :
    carryJitterOverhead k hk r (carryPMFFiniteMixture w P) ≤
      ∑ i : ι, w.pmf i * carryJitterOverhead k hk r (P i) := by
  let μ := (volume : Measure ℝ).restrict (Set.Ioo 0 1)
  change (∫ f, carryPhaseKernel k hk r (carryPMFFiniteMixture w P) f ∂μ) ≤
    ∑ i : ι, w.pmf i * ∫ f, carryPhaseKernel k hk r (P i) f ∂μ
  have hI (i : ι) : Integrable (fun f => w.pmf i * carryPhaseKernel k hk r (P i) f) μ :=
    (carryPhaseKernel_integrable k hk r (P i)).const_mul _
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun i _ => hI i)]
  change (∫ f in Set.Ioo (0 : ℝ) 1, carryPhaseKernel k hk r (carryPMFFiniteMixture w P) f) ≤
    ∫ f in Set.Ioo (0 : ℝ) 1, ∑ i : ι, w.pmf i * carryPhaseKernel k hk r (P i) f
  apply setIntegral_mono_on (carryPhaseKernel_integrable k hk r _) (integrable_finsetSum _ (fun i _ =>
    hI i)) measurableSet_Ioo
  intro f hf
  simp only [carryPhaseKernel, dite_eq_left (Set.mem_Ioo.mp hf)]
  let J := carryCondDist k hk f hf.1 hf.2
  have hshift (j : Fin k) : shiftPMF (carryPMFFiniteMixture w P) ((r : ℤ) * (j : ℤ)) =
      carryPMFFiniteMixture w (fun i => shiftPMF (P i) ((r : ℤ) * (j : ℤ))) :=
    GroupPMF.ext fun _ => rfl
  simp_rw [hshift]
  exact treeChannelMI_finiteMixture_le w J
    (fun i j => shiftPMF (P i) ((r : ℤ) * (j : ℤ))) S hS

run_cmd do
  for result in #[``carryKLSum_norm_le_of_domination, ``carryKLSum_tendsto_of_domination,
      ``treeChannelMI_tendsto_of_dominated, ``treeChannelMI_abs_le_card,
      ``carryJitterOverhead_tendsto_of_dominated, ``carryJitterOverhead_finiteMixture_le] do
    let extra := (← Lean.collectAxioms result).filter
      (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
