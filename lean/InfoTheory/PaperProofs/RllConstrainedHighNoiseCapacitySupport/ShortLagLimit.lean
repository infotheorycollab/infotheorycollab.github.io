import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ShortDecay

/-! When x=t^(1/3), m*x→0 and d/x→a, every lower geometric
profile with decay c>2a works uniformly on fixed scaled horizons. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open MeasureTheory Filter
open scoped Topology
noncomputable section

variable {ι : Type*} {l : Filter ι} {x : ι → ℝ} {m : ι → ℕ}
  {μ : ι → ProbabilityMeasure Paths} (hs : ∀ i, ShiftStationary (μ i))
  {a : ℝ}

include hs in
lemma short_lag_limit (hx : Tendsto x l (𝓝 0)) (hp : ∀ᶠ i in l, 0 < x i)
    (hm : Tendsto (fun i => (m i:ℝ)*x i) l (𝓝 0))
    (hleg : ∀ᶠ i in l, LegalPaths (μ i) ∧ MarkovOrder (μ i) (m i+1))
    (ha : Tendsto (fun i => (x i)⁻¹*(fromPaths (μ i) (hs i)).bias) l (𝓝 a))
    {c η : ℝ} (hc : 0 < c) (hc' : 2*a < c) (he : 0 < η) (B : ℝ) :
    ∀ᶠ i in l, ∀ k : ℕ, k*x i ≤ B →
      (1-c*x i)^k-η ≤ (fromPaths (μ i) (hs i)).r k := by
  let d := fun i => (fromPaths (μ i) (hs i)).bias
  let z := fun i => (m i:ℝ)*d i
  have hd : Tendsto d l (𝓝 0) := by
    have hh := hx.mul ha
    rw [zero_mul] at hh
    refine hh.congr' ?_
    filter_upwards [hp] with i hi
    change x i*((x i)⁻¹*d i) = d i
    field_simp
  have hz : Tendsto z l (𝓝 0) := by
    have hh := hm.mul ha
    rw [zero_mul] at hh
    refine hh.congr' ?_
    filter_upwards [hp] with i hi
    change (m i:ℝ)*x i*((x i)⁻¹*d i) = (m i:ℝ)*d i
    field_simp
  let ρ := η/(8*c)
  have hρ : 0 < ρ := by unfold ρ; positivity
  have herr := ((hz.const_mul 2).add (((hx.const_mul 4).add
    (((hx.const_mul 2).const_add B).mul (hz.add hd))).div_const ρ)).add_const (4*ρ*c)
  have hl : 2*0+(4*0+(B+2*0)*(0+0))/ρ+4*ρ*c < η := by
    rw [show 4*ρ*c = η/2 by unfold ρ; field_simp; norm_num]
    simp
    linarith
  have hA := ha.eventually_lt ((hz.const_sub (1/2)).mul
    (((hx.const_mul (c^2)).div_const 2).const_sub c)) (by linarith)
  filter_upwards [hp,hleg,hA,hx.eventually (gt_mem_nhds hρ),
    (hx.const_mul c).eventually (gt_mem_nhds (by norm_num : c*0 < 1)),
    hz.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/8)),
    herr.eventually (gt_mem_nhds hl)] with i hi hi' hiA hiρ hic hiz hie
  intro k hk
  have h := short_decay (hs i) hi'.1 hi'.2 hc hi hic (le_of_lt hiρ) (le_of_lt hiz)
    hiA.le k hk
  exact (sub_le_sub_left (le_of_lt hie) _).trans h

end
run_cmd do
  for result in #[``short_lag_limit] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
