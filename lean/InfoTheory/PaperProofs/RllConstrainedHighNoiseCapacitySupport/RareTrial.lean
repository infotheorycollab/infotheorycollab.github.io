import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.SharpControl
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.TrialLimit

/-! A single increment, conditionally on any event in the earlier
history. The estimate holds for events and endpoints varying with t. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open MeasureTheory Filter
open scoped Topology
noncomputable section

variable {ι : Type*} {l : Filter ι} {μ : ι → ProbabilityMeasure Paths}
    {hs : ∀ i, ShiftStationary (μ i)} {s q e : ι → ℝ} {a b : ℝ} {k : ι → ℕ}

lemma scaled_half (ht : Tendsto s l atTop)
    (hk : Tendsto (fun i => (k i:ℝ)/s i) l (𝓝 b)) :
    Tendsto (fun i => ((k i/2:ℕ):ℝ)/s i) l (𝓝 (b/2)) := by
  have h := (hk.div_const 2).sub ((tendsto_const_nhds (x := (1:ℝ))).div_atTop ht)
  rw [sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h (hk.div_const 2) ?_ ?_
  · filter_upwards [ht.eventually (eventually_gt_atTop 0)] with i hi
    have ha : (k i:ℝ) ≤ 2*((k i/2:ℕ):ℝ)+1 := by
      exact_mod_cast (show k i ≤ 2*(k i/2)+1 by omega)
    field_simp
    linarith
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with i hi
  have ha : 2*((k i/2:ℕ):ℝ) ≤ k i := by exact_mod_cast (show 2*(k i/2) ≤ k i by omega)
  field_simp
  linarith

lemma RarePairs.scaled (h : RarePairs l μ hs s q e a)
    (hk : Tendsto (fun i => (k i:ℝ)/s i) l (𝓝 b)) :
    Tendsto (fun i => ((k i/2:ℕ):ℝ)*q i) l (𝓝 (a*b)) ∧
    Tendsto (fun i => 4*((k i/2:ℕ):ℝ)*e i+(fromPaths (μ i) (hs i)).bias) l (𝓝 0) := by
  have ht := scaled_half h.scale hk
  have hr := ht.mul h.rate
  have he := ((ht.mul h.slack).const_mul 4).add h.bias
  rw [show b/2*(2*a) = a*b by ring] at hr
  rw [mul_zero,mul_zero,add_zero] at he
  exact ⟨hr.congr' (by
    filter_upwards [h.scale.eventually (eventually_gt_atTop 0)] with i hi
    field_simp),he.congr' (by
    filter_upwards [h.scale.eventually (eventually_gt_atTop 0)] with i hi
    field_simp)⟩

theorem RarePairs.increment (h : RarePairs l μ hs s q e a)
    (hk : Tendsto (fun i => (k i:ℝ)/s i) l (𝓝 b)) (j : ℕ)
    {P : ι → Set Paths} {u : ι → ℤ} {c : ℝ}
    (hP : ∀ i, MeasurableSet[historySigma (u i)] (P i))
    (hc : Tendsto (fun i => (μ i : Measure Paths).real (P i)) l (𝓝 c)) :
    Tendsto (fun i => hitProb (μ i) (P i) (u i) (k i) (fun x => x = j)) l
      (𝓝 (c*poissonAtom (a*b) j)) := by
  obtain ⟨hr,he⟩ := h.scaled hk
  have hv := hc.mul (trial_poisson (h.valid.mono fun _ hi => hi.2.prob.1) h.small hr j)
  have hl := hv.sub he
  have hu := hv.add he
  rw [sub_zero] at hl
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_ <;>
    filter_upwards [h.valid] with i hi
  · have hh := (abs_le.mp (count_compare (hs i) hi.1 hi.2 (hP i) (k i) (fun x => x = j))).1
    linarith only [hh]
  exact sub_le_iff_le_add'.mp (abs_le.mp
    (count_compare (hs i) hi.1 hi.2 (hP i) (k i) (fun x => x = j))).2

end
run_cmd do
  for result in #[``scaled_half, ``RarePairs.scaled, ``RarePairs.increment] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
