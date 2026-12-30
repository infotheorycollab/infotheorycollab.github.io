import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.SharpSource
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.HazardPair

/-! For near-optimal short-memory sources the conditional comparison
error accumulated over a fixed multiple of the noise scale vanishes. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open MeasureTheory Filter
open scoped Topology
noncomputable section

variable {ι : Type*} {l : Filter ι} {μ : ι → ProbabilityMeasure Paths}
    {hs : ∀ i, ShiftStationary (μ i)} {m : ι → ℕ} {t : ι → ℝ} {a : ℝ}

structure RarePairs (l : Filter ι) (μ : ι → ProbabilityMeasure Paths)
    (hs : ∀ i, ShiftStationary (μ i)) (s q e : ι → ℝ) (a : ℝ) : Prop where
  scale : Tendsto s l atTop
  rate : Tendsto (fun i => s i*q i) l (𝓝 (2*a))
  slack : Tendsto (fun i => s i*e i) l (𝓝 0)
  bias : Tendsto (fun i => (fromPaths (μ i) (hs i)).bias) l (𝓝 0)
  small : Tendsto q l (𝓝 0)
  valid : ∀ᶠ i in l, LegalPaths (μ i) ∧ PairControl (μ i) (q i) (e i)
  positive : 0 < a

theorem SharpStats.rare (h : SharpStats l μ hs m t a) :
    RarePairs l μ hs (fun i => corrScale (t i)) (fun i => contextQ (hs i) (m i))
      (fun i => pairSlack (fromPaths (μ i) (hs i)).bias (contextQ (hs i) (m i))
        (contextMass (μ i) (m i))) a := by
  let s := fun i => corrScale (t i)
  let d := fun i => (fromPaths (μ i) (hs i)).bias
  let q := fun i => contextQ (hs i) (m i)
  let p := fun i => contextMass (μ i) (m i)
  have ht : ∀ᶠ i in l, 0 < t i := h.small.eventually self_mem_nhdsWithin
  have hx := (h.small.mono_right nhdsWithin_le_nhds).rpow_const_nhds_zero
    (by norm_num : (0:ℝ)<1/3)
  have hs' : ∀ᶠ i in l, 0 < s i := ht.mono fun _ hi => Real.rpow_pos_of_pos hi _
  have hu : Tendsto s l atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [ht,(hx.const_mul b).eventually (gt_mem_nhds (show b*0 < 1 by simp))]
      with i hi hh
    rw [show s i = ((t i)^(1/3:ℝ))⁻¹ by unfold s corrScale; rw [Real.rpow_neg hi.le],
      ← one_div,le_div_iff₀ (Real.rpow_pos_of_pos hi _)]
    exact le_of_lt hh
  have hd : Tendsto d l (𝓝 0) := by
    refine (h.bias.div_atTop hu).congr' ?_
    filter_upwards [hs'] with i hi
    exact mul_div_cancel_left₀ _ hi.ne'
  have hq : Tendsto q l (𝓝 0) := by
    refine (h.hazard.div_atTop hu).congr' ?_
    filter_upwards [hs'] with i hi
    exact mul_div_cancel_left₀ _ hi.ne'
  have hz : Tendsto (fun i => (m i:ℝ)*d i) l (𝓝 0) := by
    have hh := h.thin.mul h.bias
    rw [zero_mul] at hh
    refine hh.congr' ?_
    filter_upwards [ht] with i hi
    rw [corrScale,Real.rpow_neg hi.le]
    have hp := Real.rpow_pos_of_pos hi (1/3:ℝ)
    unfold d
    field_simp
  have hA : ∀ᶠ i in l, 1/2-m i*d i ≤ p i ∧ 0 < p i := by
    filter_upwards [h.legal,hz.eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num))]
      with i hi hmi
    have hh := (alternating_bounds (hs i) hi.1 (m i)).1
    have hd' := (stationary_lags _ (fromPaths_legal _ (hs i) hi.1)).1
    unfold alternatingMass at hh
    have he : 1/2-m i*d i ≤ p i := by
      unfold p d contextMass
      linarith only [hh,hd',context_one_mass (hs i) (m i)]
    exact ⟨he,lt_of_lt_of_le (sub_pos.mpr hmi) he⟩
  refine ⟨hu,h.hazard,?_,hd,hq,?_,h.positive⟩
  · have hr : Tendsto (fun i => s i*(d i-p i*q i)) l (𝓝 0) := by
      have hh := h.bias.sub ((hz.const_sub (1/2)).mul h.hazard)
      rw [show a-(1/2-0)*(2*a) = 0 by ring] at hh
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
      · filter_upwards [hs',h.legal] with i hi hl
        exact mul_nonneg hi.le (sub_nonneg.mpr (by rw [mul_comm]; exact context_defect_mass (hs i) hl.1 _))
      filter_upwards [hs',hA] with i hi hh'
      have hn : 0 ≤ q i := (historyRow (hs i) (altWord false (m i))).nonneg _
      change s i*(d i-p i*q i) ≤ s i*d i-(1/2-m i*d i)*(s i*q i)
      linarith only [mul_le_mul_of_nonneg_right hh'.1 (mul_nonneg hi.le hn)]
    have hv := ((h.bias.mul hq).add (hr.const_mul 2)).add
      (((h.bias.const_mul 2).sub h.hazard).abs)
    rw [mul_zero,mul_zero,sub_self,abs_zero,add_zero,add_zero] at hv
    refine hv.congr' ?_
    filter_upwards [hs'] with i hi
    change s i*d i*q i+2*(s i*(d i-p i*q i))+|2*(s i*d i)-s i*q i| =
      s i*pairSlack (d i) (q i) (p i)
    rw [pairSlack,show 2*(s i*d i)-s i*q i = s i*(2*d i-q i) by ring,abs_mul,abs_of_pos hi]
    ring
  filter_upwards [h.legal,hA] with i hi hh
  exact ⟨hi.1,hazard_pair (hs i) hi.1 hi.2 hh.2⟩

end
run_cmd do
  for result in #[``SharpStats.rare] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
