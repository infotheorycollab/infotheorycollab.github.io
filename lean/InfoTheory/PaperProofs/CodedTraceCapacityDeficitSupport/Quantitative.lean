import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.Qualitative
import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.MaskPairs

namespace InfoTheory.PaperProofs.CodedTraceCapacityDeficit
open InfoTheory.Bridge InfoTheory.Solutions.DnaStorageUnorderedChannel Filter Topology

/-- Bounded losses in each of two divergent logarithmic factors are absorbed
by an arbitrarily small increase in the positive coefficient. -/
private theorem exponent_margin {c d : ℝ} (hc : 0 < c) (hd : c < d)
    {U V U' V' : ℕ → ℝ} (hU : Tendsto U atTop atTop) (hV : Tendsto V atTop atTop)
    (hu : ∀ᶠ i in atTop, U i - Real.log 2 ≤ U' i)
    (hv : ∀ᶠ i in atTop, V i - Real.log 2 ≤ V' i) :
    ∀ᶠ i in atTop, U i * (c * V i) ≤ U' i * (d * V' i) := by
  let t := Real.sqrt (c / d)
  have hd' := hc.trans hd
  have h0 : 0 < t := Real.sqrt_pos.mpr (div_pos hc hd')
  have h1 : t < 1 := (Real.sqrt_lt' zero_lt_one).mpr
    (by simpa using (div_lt_one hd').mpr hd)
  have he : t^2 * d = c := by
    rw [Real.sq_sqrt (div_pos hc hd').le, div_mul_cancel₀ _ hd'.ne']
  have hr : 0 < 1-t := sub_pos.mpr h1
  filter_upwards [hu,hv,hU.eventually_gt_atTop 0,hV.eventually_gt_atTop 0,
    (hU.const_mul_atTop hr).eventually_ge_atTop (Real.log 2),
    (hV.const_mul_atTop hr).eventually_ge_atTop (Real.log 2)]
    with i hi hj hu0 hv0 hi' hj'
  have hi'' : t * U i ≤ U' i := by linarith
  have hj'' : t * V i ≤ V' i := by linarith
  calc
    _ = t * U i * (d * (t * V i)) := by rw [← he]; ring
    _ ≤ _ := mul_le_mul hi'' (mul_le_mul_of_nonneg_left hj'' hd'.le) (by positivity)
      ((by positivity : 0 ≤ t * U i).trans hi'')

theorem quantitative_scale {ε q : ℕ → ℝ} (he : ∀ i, ε i ∈ Set.Ioo 0 (1/4))
    (hq : ∀ i, q i ∈ Set.Ioo 0 1) (he0 : Tendsto ε atTop (𝓝 0))
    (hs : Tendsto (fun i => (q i)^3 * Real.log (log2 (1/ε i))) atTop atTop)
    {c d : ℝ} (hc : 0 < c) (hd : c < d) :
    Tendsto (fun i => hardLength (ε i)) atTop atTop ∧
    Tendsto (fun i => (q i)^3 * Real.log (hardLength (ε i))) atTop atTop ∧
    ∀ᶠ i in atTop, (log2 (1/ε i)) ^ (c * Real.log ((q i)^3 * Real.log (log2 (1/ε i)))) ≤
      (hardLength (ε i):ℝ) ^ (d * Real.log ((q i)^3 * Real.log (hardLength (ε i)))) := by
  have he' : Tendsto ε atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨he0, Eventually.of_forall fun i => (he i).1⟩
  let L (i : ℕ) := log2 (1/ε i)
  let m (i : ℕ) := (hardLength (ε i):ℝ)
  let U (i : ℕ) := Real.log (L i)
  let U' (i : ℕ) := Real.log (m i)
  let S (i : ℕ) := (q i)^3 * U i
  let S' (i : ℕ) := (q i)^3 * U' i
  have hL : Tendsto L atTop atTop := log_budget_tendsto.comp he'
  have hU : Tendsto U atTop atTop := Real.tendsto_log_atTop.comp hL
  have hm (i : ℕ) : 0 < m i :=
    Nat.cast_pos.mpr (hardLength_bounds (he i).1 (he i).2).1
  have hu : ∀ᶠ i in atTop, U i - Real.log 2 ≤ U' i := by
    filter_upwards [hL.eventually_ge_atTop 16] with i hi
    have hh : L i / 2 ≤ m i := by
      have hb : L i ≤ 2 * m i := hardLength_half hi
      linarith
    have hp : 0 < L i := by linarith
    unfold U U'
    rw [← Real.log_div hp.ne' (by norm_num)]
    exact Real.log_le_log (by positivity) hh
  have hss : ∀ᶠ i in atTop, S i / 2 ≤ S' i := by
    filter_upwards [hu,hU.eventually_ge_atTop (2 * Real.log 2)] with i hi h
    have hq0 := (hq i).1
    unfold S S'
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hS : Tendsto S atTop atTop := hs
  have hv : ∀ᶠ i in atTop, Real.log (S i) - Real.log 2 ≤ Real.log (S' i) := by
    filter_upwards [hss,hS.eventually_gt_atTop 0] with i hi hp
    rw [← Real.log_div hp.ne' (by norm_num)]
    exact Real.log_le_log (by positivity) hi
  refine ⟨hardLength_tendsto.comp he',
    tendsto_atTop_mono' atTop hss (hS.atTop_div_const (by norm_num : (0:ℝ)<2)),?_⟩
  filter_upwards [exponent_margin hc hd hU (Real.tendsto_log_atTop.comp hS) hu hv,
    hL.eventually_gt_atTop 0] with i hi hl
  rw [Real.rpow_def_of_pos hl, Real.rpow_def_of_pos (hm i)]
  exact Real.exp_le_exp.mpr hi

/-- Uniform transfer along sequences with possibly vanishing deletion rate. -/
theorem quantitative_transfer (h : QuantitativePairs) {ε q : ℕ → ℝ}
    (he : ∀ i, ε i ∈ Set.Ioo 0 (1/4)) (hq : ∀ i, q i ∈ Set.Ioo 0 1)
    (he0 : Tendsto ε atTop (𝓝 0))
    (hs : Tendsto (fun i => (q i)^3 * Real.log (log2 (1/ε i))) atTop atTop)
    {c : ℝ} (hc : c ∈ Set.Ioo 0 (1 / (4 * Real.log 2))) :
    ∀ᶠ i in atTop, ∀ T : ℕ,
      (T:ℝ) ≤ (log2 (1/ε i)) ^ (c * Real.log ((q i)^3 * Real.log (log2 (1/ε i)))) →
      (¬ Feasible (q i) (hq i).1.le (hq i).2.le (ε i) T) ∧
      ∃ E : ℝ, 0 < E ∧ ∀ n : ℕ, hardLength (ε i) ≤ n →
      ∀ (M : Type) [Fintype M] [Nonempty M] (e : M ↪ (Fin n → Bool)) (D : DMC (Fin T → Trace n) M),
        1 - ε i ≤ log2 (Fintype.card M) / n →
        1 - decoderError (traceDMC (q i) (hq i).1.le (hq i).2.le T n) e D ≤
          (2:ℝ) ^ ((hardLength (ε i):ℝ) - E * n) := by
  obtain ⟨d,hd,hc'⟩ := exists_between hc.2
  obtain ⟨hm,hs',hh⟩ := quantitative_scale he hq he0 hs hc.1 hd
  have hp := h d ⟨hc.1.trans hd,hc'⟩ _ q hq hm hs'
  filter_upwards [hp,hh] with i hi hh'
  obtain ⟨u,v,hne,ht⟩ := hi
  intro T hT
  have hv := ht T (hT.trans hh')
  have hE := trace_tv_budget (q i) (hq i).1.le (hq i).2.le (he i).1 (he i).2 hne hv
  exact ⟨fun hf => lt_irrefl _ (hE.1 T hf),
    trace_tv_exponential (q i) (hq i).1.le (hq i).2.le (he i).1 (he i).2 hne hv⟩

theorem quantitative_minimum (h : QuantitativePairs) {ε q : ℕ → ℝ}
    (he : ∀ i, ε i ∈ Set.Ioo 0 (1/4)) (hq : ∀ i, q i ∈ Set.Ioo 0 1)
    (he0 : Tendsto ε atTop (𝓝 0))
    (hs : Tendsto (fun i => (q i)^3 * Real.log (log2 (1/ε i))) atTop atTop)
    {c : ℝ} (hc : c ∈ Set.Ioo 0 (1 / (4 * Real.log 2))) :
    ∀ᶠ i in atTop, ∀ T : ℕ, Feasible (q i) (hq i).1.le (hq i).2.le (ε i) T →
      (log2 (1/ε i)) ^ (c * Real.log ((q i)^3 * Real.log (log2 (1/ε i)))) < (T:ℝ) := by
  filter_upwards [quantitative_transfer h he hq he0 hs hc] with i hi
  exact fun T hf => lt_of_not_ge fun ht => (hi T ht).1 hf

end InfoTheory.PaperProofs.CodedTraceCapacityDeficit

open Lean InfoTheory.PaperProofs.CodedTraceCapacityDeficit in
run_cmd do
  for result in [``quantitative_scale, ``quantitative_transfer, ``quantitative_minimum] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
