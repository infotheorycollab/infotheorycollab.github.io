import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ShortLimits

/-! Theorem 3 on the original erasure and symmetric channels for
any family approaching full noise with positive t and m/s→0. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Filter
open scoped Topology
noncomputable section

variable {ι : Type*} {l : Filter ι} {m : ι → ℕ}

theorem bec_short_memory {t : ι → ℝ} (ht : ∀ i, 0 ≤ t i) (hu : ∀ i, t i ≤ 1)
    (h : Tendsto t l (𝓝[>] 0)) (hm : ∀ᶠ i in l, 1 ≤ m i)
    (hmem : Tendsto (fun i => (m i:ℝ)/corrScale (t i)) l (𝓝 0)) :
    ShortLimits l (fun i => erasureDmc (t i) (ht i) (hu i)) t
      (fun i => t i*Real.log 2) m (Real.log 2-Real.pi^2/24) (Real.log 2-1/2) := by
  have hs : ShortLaws l (fun i => erasureDmc (t i) (ht i) (hu i)) t
      (fun i => t i*Real.log 2) deficit erasureArea := by
    refine ⟨short_bec,erasure_area_pos,h,
      fun i => bec_stationary_reduction _ (ht i) (hu i),
      fun i S _ hr => bec_witness S _ (ht i) (hu i) hr,?_⟩
    intro a ε ha he
    filter_upwards [h.eventually (first_order_bec ha he)] with i hi
    obtain ⟨R,hR,_,hl⟩ := hi (ht i) (hu i)
    exact ⟨R,hR,hl⟩
  exact hs.limits hm hmem (fun i hp hv => high_noise_capacity.1 (t i) hp hv)

theorem bsc_short_memory {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hu : ∀ i, p i ≤ 1)
    (h : Tendsto (fun i => (1-2*p i)^2) l (𝓝[>] 0)) (hm : ∀ᶠ i in l, 1 ≤ m i)
    (hmem : Tendsto (fun i => (m i:ℝ)/corrScale ((1-2*p i)^2)) l (𝓝 0)) :
    ShortLimits l (fun i => bsc (p i) (hp i) (hu i)) (fun i => (1-2*p i)^2)
      (fun i => Real.log 2-Real.binEntropy (p i)) m (1/4) (1/6) := by
  have hs : ShortLaws l (fun i => bsc (p i) (hp i) (hu i)) (fun i => (1-2*p i)^2)
      (fun i => Real.log 2-Real.binEntropy (p i)) (fun x => x^2/2) (1/4) := by
    refine ⟨short_bsc,by norm_num,h,
      fun i => bsc_stationary_reduction _ (hp i) (hu i),
      fun i S _ hr => bsc_witness S _ (hp i) (hu i) hr,?_⟩
    intro a ε ha he
    filter_upwards [h.eventually (first_order_bsc ha he)] with i hi
    obtain ⟨R,hR,_,hl⟩ := hi (p i) (hp i) (hu i) rfl
    refine ⟨R,hR,hl.trans_eq ?_⟩
    ring
  exact hs.limits hm hmem (fun i ht hv => high_noise_capacity.2 (p i) (hp i) (hu i) ht hv)

end
run_cmd do
  for result in #[``bec_short_memory, ``bsc_short_memory] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
