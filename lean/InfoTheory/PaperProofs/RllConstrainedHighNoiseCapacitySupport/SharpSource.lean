import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.SharpUnique
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ShortChannels

/-! Near-optimal stationary inputs in Proposition 1. The integer m
counts the history bits before the current bit, so the order is m+1. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open MeasureTheory Filter
open scoped Topology
noncomputable section

variable {ι : Type*} {l : Filter ι} {μ : ι → ProbabilityMeasure Paths} {m : ι → ℕ}
  {t Δ p : ι → ℝ} {F : ℝ → ℝ} {J : ℝ}

structure NearShort (l : Filter ι) (μ : ι → ProbabilityMeasure Paths)
    (m : ι → ℕ) (t Δ : ι → ℝ) (J : ℝ) : Prop where
  small : Tendsto t l (𝓝[>] 0)
  legal : ∀ᶠ i in l, LegalPaths (μ i) ∧ MarkovOrder (μ i) (m i+1)
  order : Tendsto (fun i => ((m i+1:ℕ):ℝ)/corrScale (t i)) l (𝓝 0)
  loss : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, Δ i ≤ (profileC J+ε)*(t i)^(5/3:ℝ)

structure SharpStats (l : Filter ι) (μ : ι → ProbabilityMeasure Paths)
    (hs : ∀ i, ShiftStationary (μ i)) (m : ι → ℕ) (t : ι → ℝ) (a : ℝ) : Prop where
  small : Tendsto t l (𝓝[>] 0)
  positive : 0 < a
  legal : ∀ᶠ i in l, LegalPaths (μ i) ∧ MarkovOrder (μ i) (m i+1)
  thin : Tendsto (fun i => (m i:ℝ)*(t i)^(1/3:ℝ)) l (𝓝 0)
  bias : Tendsto (fun i => corrScale (t i)*(fromPaths (μ i) (hs i)).bias) l (𝓝 a)
  hazard : Tendsto (fun i => corrScale (t i)*contextQ (hs i) (m i)) l (𝓝 (2*a))

variable (hs : ∀ i, ShiftStationary (μ i))

theorem sharp_source (h : NearShort l μ m t Δ J) (hF : ShortProfile F J) (hj : 0 < J)
    (hw : ∀ i, PairWitness (fromPaths (μ i) (hs i)) F (t i) (Δ i)) :
    SharpStats l μ hs m t (biasOpt J) := by
  let x := fun i => (t i)^(1/3:ℝ)
  have hx := (h.small.mono_right nhdsWithin_le_nhds).rpow_const_nhds_zero
    (by norm_num : (0:ℝ)<1/3)
  have ht : ∀ᶠ i in l, 0 < t i := h.small.eventually self_mem_nhdsWithin
  have hp : ∀ᶠ i in l, 0 < x i := ht.mono fun _ hi => Real.rpow_pos_of_pos hi _
  have hm : Tendsto (fun i => (m i:ℝ)*x i) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h.order ?_ ?_
    · filter_upwards [hp] with i hi
      positivity
    filter_upwards [ht,hp] with i hi hxi
    rw [corrScale,Real.rpow_neg hi.le,div_inv_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ _) hxi.le
  have hz := sharp_hazard_limits (Δ := Δ) hs hF hj hx hp hm h.legal
    (ht.mono fun i hi => by rw [(first_order_scale hi).1]; exact hw i)
    (fun ε he => (ht.and (h.loss ε he)).mono fun i hh => by
      rw [(first_order_scale hh.1).2]; exact hh.2)
  rw [nhds_prod_eq] at hz
  refine ⟨h.small,(short_optimum hj).1,h.legal,hm,hz.fst.congr' ?_,hz.snd.congr' ?_⟩ <;>
    filter_upwards [ht] with i hi <;> simp only [corrScale,Real.rpow_neg hi.le]

theorem bec_sharp_stats (ht : ∀ i, 0 ≤ t i) (hu : ∀ i, t i ≤ 1)
    (h : NearShort l μ m t
      (fun i => t i*Real.log 2-stationaryNats (erasureDmc (t i) (ht i) (hu i))
        (fromPaths (μ i) (hs i))) erasureArea) :
    SharpStats l μ hs m t (biasOpt erasureArea) := by
  refine sharp_source hs h short_bec erasure_area_pos ?_
  intro i
  obtain ⟨_,hR,_⟩ := bec_gap_limit (fromPaths (μ i) (hs i)) _ (ht i) (hu i)
  rw [rate_nats hR]
  exact bec_witness _ _ _ _ hR

theorem bsc_sharp_stats (hp : ∀ i, 0 ≤ p i) (hu : ∀ i, p i ≤ 1)
    (h : NearShort l μ m (fun i => (1-2*p i)^2)
      (fun i => Real.log 2-Real.binEntropy (p i)-stationaryNats (bsc (p i) (hp i) (hu i))
        (fromPaths (μ i) (hs i))) (1/4)) :
    SharpStats l μ hs m (fun i => (1-2*p i)^2) (biasOpt (1/4)) := by
  refine sharp_source hs h short_bsc (by norm_num) ?_
  intro i
  obtain ⟨_,hR,_⟩ := bsc_gap_limit (fromPaths (μ i) (hs i)) _ (hp i) (hu i)
  rw [rate_nats hR]
  exact bsc_witness _ _ _ _ hR

end
run_cmd do
  for result in #[``sharp_source, ``bec_sharp_stats, ``bsc_sharp_stats] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
