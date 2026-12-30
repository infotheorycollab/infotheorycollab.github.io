import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ShortUniform

/-! A short-memory comparison at the actual alternating-context hazard. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open MeasureTheory Filter
open scoped Topology
noncomputable section

def contextQ {μ : ProbabilityMeasure Paths} (hs : ShiftStationary μ) (m : ℕ) :=
  (historyRow hs (altWord false m)).pmf false

variable {ι : Type*} {l : Filter ι} {x : ι → ℝ} {m : ι → ℕ}
  {μ : ι → ProbabilityMeasure Paths} (hs : ∀ i, ShiftStationary (μ i))
  {a b : ℝ}

include hs in
lemma sharp_lag_limit (hx : Tendsto x l (𝓝 0)) (hp : ∀ᶠ i in l, 0 < x i)
    (hm : Tendsto (fun i => (m i:ℝ)*x i) l (𝓝 0))
    (hleg : ∀ᶠ i in l, LegalPaths (μ i) ∧ MarkovOrder (μ i) (m i+1))
    (ha : Tendsto (fun i => (x i)⁻¹*(fromPaths (μ i) (hs i)).bias) l (𝓝 a))
    (hQ : Tendsto (fun i => (x i)⁻¹*contextQ (hs i) (m i)) l (𝓝 b))
    {c η : ℝ} (hc : 0 < c) (hc' : b < c) (he : 0 < η) (B : ℝ) :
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
  have hA := hQ.eventually_lt (((hx.const_mul (c^2)).div_const 2).const_sub c) (by linarith)
  filter_upwards [hp,hleg,hA,hx.eventually (gt_mem_nhds hρ),
    (hx.const_mul c).eventually (gt_mem_nhds (by norm_num : c*0 < 1)),
    hz.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/8)),
    herr.eventually (gt_mem_nhds hl)] with i hi hi' hiA hiρ hic hiz hie
  intro k hk
  have hsx : c*x i < 1 := hic
  have hm' : m i*(fromPaths (μ i) (hs i)).bias ≤ 1/8 := le_of_lt hiz
  obtain ⟨hb,hb',_,hq,_,_,u,hu,h⟩ := alternating_return (hs i) hi'.1 hi'.2 hm'
  have hq' : contextQ (hs i) (m i) ≤ x i*(c-c^2*x i/2) := by
    have hz' := mul_le_mul_of_nonneg_left (le_of_lt hiA) hi.le
    rw [← mul_assoc,mul_inv_cancel₀ hi.ne',one_mul] at hz'
    exact hz'
  have hq'' : contextQ (hs i) (m i) ≤ c*x i := by linarith only [hq',sq_nonneg (c*x i)]
  have h3 := short_return_error k hb hb'
    (stationary_lags _ (fromPaths_legal _ (hs i) hi'.1)).1 hi hρ hk hq''
  have h4 := (abs_le.mp ((h k (ρ/x i) ((one_le_div hi).mpr (le_of_lt hiρ))).trans h3)).1
  have h5 := short_decay_power hq hu hc hi hsx hq' k
  unfold z d at hie
  linarith only [h4,h5,le_of_lt hie]

end
run_cmd do
  for result in #[``sharp_lag_limit] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
