import InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport.CarryRuns

/-!
# Mass and inverse-length weights for carry-run layers
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport

/-- Total mass of a constant-height layer on its run. -/
noncomputable def CarryRunLayer.weight (l : CarryRunLayer) : ℝ :=
  l.height * (l.length : ℝ)

theorem CarryRunLayer.weight_pos (l : CarryRunLayer) : 0 < l.weight :=
  mul_pos l.height_pos (Nat.cast_pos.mpr l.length_pos)

private theorem carryRun_card {r : ℤ} (hr : r ≠ 0) (a : ℤ) (L : ℕ) :
    (carryRun r a L).card = L := by
  have hi : Function.Injective (fun j : ℕ => a + r * (j : ℤ)) := by
    intro j k hk
    exact Int.ofNat_injective (mul_right_injective₀ hr (add_left_cancel hk))
  rw [carryRun, Finset.card_image_of_injective _ hi, Finset.card_range]

private theorem CarryRunLayer.summable_contribution (r : ℤ) (l : CarryRunLayer) :
    Summable (l.contribution r) :=
  summable_of_ne_finset_zero (s := carryRun r l.start l.length) fun _ hz => ite_eq_right hz

theorem CarryRunLayer.tsum_contribution {r : ℤ} (hr : r ≠ 0) (l : CarryRunLayer) :
    (∑' z : ℤ, l.contribution r z) = l.weight := by
  rw [tsum_eq_sum (f := l.contribution r) (s := carryRun r l.start l.length)
    (fun _ hz => ite_eq_right hz)]
  calc
    _ = ∑ _ ∈ carryRun r l.start l.length, l.height :=
      Finset.sum_congr rfl fun _ hz => ite_eq_left hz
    _ = _ := by
      rw [Finset.sum_const, carryRun_card hr, nsmul_eq_mul, mul_comm, CarryRunLayer.weight]

private theorem carryLayerSum_summable (r : ℤ) (layers : List CarryRunLayer) :
    Summable (fun z : ℤ => (layers.map (fun l => l.contribution r z)).sum) := by
  induction layers with
  | nil => simp
  | cons l layers ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (l.summable_contribution r).add ih

/-- An interval decomposition of a probability law has weights summing to one. -/
theorem carryLayerWeights_sum_eq_one {r : ℤ} (hr : r ≠ 0) (p : ℤ → ℝ)
    (hp : (∑' z : ℤ, p z) = 1) (layers : List CarryRunLayer)
    (hlayers : ∀ z, p z = (layers.map (fun l => l.contribution r z)).sum) :
    (layers.map CarryRunLayer.weight).sum = 1 := by
  have hsum (layers : List CarryRunLayer) : (∑' z : ℤ, (layers.map (fun l => l.contribution r z)).sum) =
      (layers.map CarryRunLayer.weight).sum := by
    induction layers with
    | nil => simp
    | cons l ls ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [(l.summable_contribution r).tsum_add (carryLayerSum_summable r ls),
        l.tsum_contribution hr, ih]
  rw [← hsum layers, ← hp]
  exact tsum_congr fun z => (hlayers z).symm

/-- Weighting each layer by its reciprocal length recovers its height. -/
theorem carryLayerWeights_mean_inverse_eq_height (layers : List CarryRunLayer) :
    (layers.map (fun l => l.weight / (l.length : ℝ))).sum = (layers.map CarryRunLayer.height).sum := by
  have hweight (l : CarryRunLayer) : l.weight / (l.length : ℝ) = l.height := by
    unfold CarryRunLayer.weight
    rw [mul_comm]
    exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr l.length_pos.ne')
  simp_rw [hweight]

run_cmd do
  for result in #[``CarryRunLayer.weight, ``CarryRunLayer.weight_pos, ``CarryRunLayer.tsum_contribution,
      ``carryLayerWeights_sum_eq_one, ``carryLayerWeights_mean_inverse_eq_height] do
    let extra := (← Lean.collectAxioms result).filter
      (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
