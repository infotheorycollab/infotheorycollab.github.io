import InfoTheory.PaperProofs.GaussianErasureFadingDispersionSupport.ShellMoments
import InfoTheory.PaperProofs.GaussianErasureFadingDispersionSupport.RandomCode

/-! # Average probability that a wrong shell codeword wins -/

namespace InfoTheory.PaperProofs.GaussianErasureFadingDispersion.Fading

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

/-- Observations with at least `8 m` good coordinates. -/
def goodObs (h1 h2 : ℝ) (m n : ℕ) : Set (Fin n → ℝ × ℝ) := {o | 8 * m ≤ (goodSet h1 h2 o).card}

lemma measurableSet_goodObs (h1 h2 : ℝ) (m n : ℕ) : MeasurableSet (goodObs h1 h2 m n) := by
  classical
  have : Measurable fun o : Fin n → ℝ × ℝ => (goodSet h1 h2 o).card := by
    simp only [goodSet, Finset.card_filter]
    refine Finset.measurable_fun_sum _ fun i _ => ?_
    have h1' : Measurable fun o : Fin n → ℝ × ℝ => (o i).1 :=
      measurable_fst.comp (measurable_pi_apply i)
    have h2' : Measurable fun o : Fin n → ℝ × ℝ => (o i).2 :=
      measurable_snd.comp (measurable_pi_apply i)
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (measurableSet_le measurable_const (continuous_abs.measurable.comp h1')).inter
      ((measurableSet_le (continuous_abs.measurable.comp h1') measurable_const).inter (measurableSet_le measurable_const (continuous_abs.measurable.comp h2')))
  exact measurableSet_le measurable_const this

section Windows
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma exp_tail_integrable {Y : Ω → ℝ} (hY : Measurable Y) (a : ℝ) :
    Integrable ({ω | a < Y ω}.indicator fun ω => Real.exp (-Y ω)) μ ∧
    ∫ ω, {ω | a < Y ω}.indicator (fun ω => Real.exp (-Y ω)) ω ∂μ ≤ Real.exp (-a) := by
  have hm : MeasurableSet {ω | a < Y ω} := measurableSet_lt measurable_const hY
  have hb : ∀ ω, {ω | a < Y ω}.indicator (fun ω => Real.exp (-Y ω)) ω ≤ Real.exp (-a) := fun ω => by
    by_cases h : ω ∈ {ω | a < Y ω}
    · rw [indicator_of_mem h]; exact Real.exp_le_exp.2 (neg_le_neg (le_of_lt h))
    · rw [indicator_of_notMem h]; exact (Real.exp_pos _).le
  have hi : Integrable ({ω | a < Y ω}.indicator fun ω => Real.exp (-Y ω)) μ :=
    .of_bound (hY.neg.exp.indicator hm).aestronglyMeasurable (Real.exp (-a)) (.of_forall fun ω => by
      rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _)]; exact hb ω)
  refine ⟨hi, (integral_mono hi (integrable_const _) hb).trans ?_⟩
  simp

/-- A bound on unit windows gives a bound on an exponentially discounted tail. -/
lemma exp_tail_windows {Y : Ω → ℝ} (hY : Measurable Y) {a w : ℝ} (hw : 0 ≤ w)
    (h : ∀ j : ℕ, μ.real {ω | a + j < Y ω ∧ Y ω ≤ a + j + 1} ≤ w) :
    ∫ ω, {ω | a < Y ω}.indicator (fun ω => Real.exp (-Y ω)) ω ∂μ ≤ 2 * Real.exp (-a) * w := by
  let D : ℕ → Set Ω := fun j => {ω | a + j < Y ω ∧ Y ω ≤ a + j + 1}
  have hD (j) : MeasurableSet (D j) :=
    (measurableSet_lt measurable_const hY).inter (measurableSet_le hY measurable_const)
  have hm : MeasurableSet {ω | a < Y ω} := measurableSet_lt measurable_const hY
  have hq0 : 0 ≤ Real.exp (-1) := (Real.exp_pos _).le
  have hq1 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    apply one_div_le_one_div_of_le two_pos
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hsum : Summable fun j : ℕ => Real.exp (-a) * w * Real.exp (-1) ^ j :=
    (summable_geometric_of_lt_one hq0 (by linarith)).mul_left _
  have hexp : Measurable fun ω => Real.exp (-Y ω) := hY.neg.exp
  have hTm : Measurable fun ω => {ω | a < Y ω}.indicator (fun ω => Real.exp (-Y ω)) ω :=
    hexp.indicator hm
  rw [integral_eq_lintegral_of_nonneg_ae
    (.of_forall fun ω => indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _)
    hTm.aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  calc ∫⁻ ω, ENNReal.ofReal ({ω | a < Y ω}.indicator (fun ω => Real.exp (-Y ω)) ω) ∂μ
      ≤ ∫⁻ ω, ∑' j, (D j).indicator (fun _ => ENNReal.ofReal (Real.exp (-(a + j)))) ω ∂μ := by
        refine lintegral_mono fun ω => ?_
        by_cases hω : ω ∈ {ω | a < Y ω}
        · rw [indicator_of_mem hω]
          have hpos : 0 < Y ω - a := sub_pos.2 hω
          set j := ⌈Y ω - a⌉₊ - 1 with hj
          have hc1 : 1 ≤ ⌈Y ω - a⌉₊ := Nat.one_le_ceil_iff.2 hpos
          have hjr : (j : ℝ) + 1 = ⌈Y ω - a⌉₊ := by
            rw [hj]; push_cast [Nat.cast_sub hc1]; ring
          have hmem : ω ∈ D j := by
            constructor
            · have := Nat.ceil_lt_add_one hpos.le; linarith
            · have := Nat.le_ceil (Y ω - a); linarith
          refine le_trans ?_ (ENNReal.le_tsum j)
          rw [indicator_of_mem hmem]
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg hmem.1.le))
        · rw [indicator_of_notMem hω]; simp
    _ = ∑' j : ℕ, ENNReal.ofReal (Real.exp (-(a + j))) * μ (D j) := by
        rw [lintegral_tsum fun j => (measurable_const.indicator (hD j)).aemeasurable]
        exact tsum_congr fun j => lintegral_indicator_const (hD j) _
    _ ≤ ∑' j : ℕ, ENNReal.ofReal (Real.exp (-a) * w * Real.exp (-1) ^ j) := by
        refine ENNReal.tsum_le_tsum fun j => ?_
        rw [← ofReal_measureReal, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        apply ENNReal.ofReal_le_ofReal
        calc _ ≤ Real.exp (-(a + j)) * w := by gcongr; exact h j
          _ = _ := by
              rw [← Real.exp_nat_mul, show -(a + (j : ℝ)) = -a + j * (-1) by ring, Real.exp_add]
              ring
    _ = ENNReal.ofReal (∑' j : ℕ, Real.exp (-a) * w * Real.exp (-1) ^ j) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hsum).symm
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 (by linarith)]
        have : (1 - Real.exp (-1))⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ (by linarith) two_pos]; linarith
        calc _ ≤ Real.exp (-a) * w * 2 := by gcongr
          _ = _ := by ring
end Windows

variable {μH : Measure ℝ} [IsProbabilityMeasure μH]

set_option maxHeartbeats 1000000 in
attribute [local irreducible] score blockScore in
/-- For a transmitted word `x`, the average over an independent shell word of the probability that
it wins is `O(n ^ (-1/2))` times the discounted tail of the transmitted score. -/
theorem pair_error {P : ℝ} (hP : 0 < P) {h1 h2 : ℝ} (hh1 : 0 < h1) :
    ∃ K > 0, ∀ (n m : ℕ), 4 ≤ n → 1 ≤ m → ∀ (x : Fin n → ℝ) (a : ℝ),
      ∫ x', (blockLaw μH n).real {ω | received x ω ∈ goodObs h1 h2 m n ∧
        a < blockScore P (received x ω) x ∧
        blockScore P (received x ω) x ≤ blockScore P (received x ω) x'} ∂shellLaw P n ≤
      K * √n / m * ∫ ω, {ω | a < blockScore P (received x ω) x}.indicator
        (fun ω => Real.exp (-blockScore P (received x ω) x)) ω ∂blockLaw μH n := by
  obtain ⟨K, hK, hpair⟩ := pairwise_gauss hP (h2 := h2) hh1
  refine ⟨24 * K, by positivity, fun n m hn hm x a => ?_⟩
  have := shellLaw_prob hP hn
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  set Λ := blockLaw μH n with hΛ
  set Q := shellLaw P n with hQ
  set Y : (Fin n → ℝ × ℝ) → ℝ := fun ω => blockScore P (received x ω) x with hY
  have hrm := measurable_received x
  have hYm : Measurable Y :=
    (measurable_blockScore P).comp (measurable_const.prodMk hrm)
  obtain ⟨hTi, -⟩ := exp_tail_integrable (μ := Λ) hYm a
  set T : (Fin n → ℝ × ℝ) → ℝ := {ω | a < Y ω}.indicator fun ω => Real.exp (-Y ω) with hT
  have hT0 : ∀ ω, 0 ≤ T ω := fun ω => indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _
  -- conditional probability of a strong competitor
  have hcomp (o : Fin n → ℝ × ℝ) (ho : o ∈ goodObs h1 h2 m n) (t : ℝ) :
      Q {x' | t ≤ blockScore P o x'} ≤ ENNReal.ofReal (24 * K * √n / m * Real.exp (-t)) := by
    rw [hQ, shellLaw, cond_apply (measurableSet_shell P n)]
    have e1 : shell P n ∩ {x' | t ≤ blockScore P o x'} = {g | t ≤ blockScore P o g ∧
        (n - 2) * P ≤ energy g ∧ energy g ≤ n * P} := by
      ext g; exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
    rw [e1]
    have h2 : (gaussBlock P n (shell P n))⁻¹ ≤ ENNReal.ofReal (24 * √n) := by
      have h3 : ENNReal.ofReal (1 / (24 * √n)) ≤ gaussBlock P n (shell P n) := by
        rw [← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal (shell_prob hP hn)
      calc _ ≤ (ENNReal.ofReal (1 / (24 * √n)))⁻¹ := ENNReal.inv_le_inv.2 h3
        _ = _ := by rw [← ENNReal.ofReal_inv_of_pos (by positivity)]; simp
    have h4 := hpair n m hm o ho t
    calc _ ≤ ENNReal.ofReal (24 * √n) * ENNReal.ofReal (K / m * Real.exp (-t)) := by
          gcongr
          rw [← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal h4
      _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  set Ev : Set ((Fin n → ℝ) × (Fin n → ℝ × ℝ)) := {q | received x q.2 ∈ goodObs h1 h2 m n ∧
    a < Y q.2 ∧ Y q.2 ≤ blockScore P (received x q.2) q.1} with hEv
  have hEvm : MeasurableSet Ev := by
    have b1 : Measurable fun q : (Fin n → ℝ) × (Fin n → ℝ × ℝ) => Y q.2 := hYm.comp measurable_snd
    have b2 : Measurable fun q : (Fin n → ℝ) × (Fin n → ℝ × ℝ) =>
        blockScore P (received x q.2) q.1 :=
      (measurable_blockScore P).comp (measurable_fst.prodMk (hrm.comp measurable_snd))
    exact ((hrm.comp measurable_snd) (measurableSet_goodObs h1 h2 m n)).inter
      ((measurableSet_lt measurable_const b1).inter (measurableSet_le b1 b2))
  have hswap : ∫⁻ x', Λ (Prod.mk x' ⁻¹' Ev) ∂Q = ∫⁻ ω, Q ((fun x' => (x', ω)) ⁻¹' Ev) ∂Λ := by
    rw [← Measure.prod_apply hEvm, Measure.prod_apply_symm hEvm]
  have hbd : ∫⁻ ω, Q ((fun x' => (x', ω)) ⁻¹' Ev) ∂Λ ≤
      ENNReal.ofReal (24 * K * √n / m * ∫ ω, T ω ∂Λ) := by
    rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hTi.const_mul _)
      (.of_forall fun ω => mul_nonneg (by positivity) (hT0 ω))]
    refine lintegral_mono fun ω => ?_
    by_cases hω : received x ω ∈ goodObs h1 h2 m n ∧ a < Y ω
    · have e1 : ((fun x' => (x', ω)) ⁻¹' Ev) = {x' | Y ω ≤ blockScore P (received x ω) x'} := by
        ext x'; exact ⟨fun h => h.2.2, fun h => ⟨hω.1, hω.2, h⟩⟩
      rw [e1]
      refine (hcomp _ hω.1 _).trans (le_of_eq ?_)
      rw [hT, indicator_of_mem (show ω ∈ {ω | a < Y ω} from hω.2)]
    · have e1 : ((fun x' => (x', ω)) ⁻¹' Ev) = ∅ := by
        ext x'
        simp only [mem_empty_iff_false, iff_false]
        exact fun h => hω ⟨h.1, h.2.1⟩
      rw [e1, measure_empty]; exact zero_le
  have hmr : Measurable fun x' => Λ (Prod.mk x' ⁻¹' Ev) := measurable_measure_prodMk_left hEvm
  have hfin : ∫ x', Λ.real (Prod.mk x' ⁻¹' Ev) ∂Q = (∫⁻ x', Λ (Prod.mk x' ⁻¹' Ev) ∂Q).toReal := by
    simp only [measureReal_def]
    exact integral_toReal hmr.aemeasurable (.of_forall fun x' => measure_lt_top _ _)
  have hgoal : ∫ x', Λ.real (Prod.mk x' ⁻¹' Ev) ∂Q ≤ 24 * K * √n / m * ∫ ω, T ω ∂Λ := by
    rw [hfin, hswap]
    exact ENNReal.toReal_le_of_le_ofReal
      (mul_nonneg (by positivity) (integral_nonneg hT0)) hbd
  exact hgoal

end InfoTheory.PaperProofs.GaussianErasureFadingDispersion.Fading
