import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.MemoryExcess
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.MemoryNumbers

/-! Corollary 3. Both physical channels, with the same ceiling
convention and all limits in nats. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Filter
open scoped Topology
noncomputable section

variable {ι : Type*} {l : Filter ι} {B : Type} [Fintype B]

structure MemoryBounds (l : Filter ι) (W : ι → DMC Bool B) (t C : ι → ℝ)
    (F : ℝ → ℝ) (J a S : ℝ) : Prop where
  comparison : renewalCost F 32 1 < a ∧ a < profileC S
  finite : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l,
    (C i-markovCapacity (W i) (memoryOrder 34 (t i)))/(t i)^(5/3:ℝ) ≤ renewalCost F 32 1+ε
  coeff : memoryK (lengthFactor J) < 22
  multiple : ∀ b : ℝ, 6*lengthFactor J ≤ b → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l,
    (constrainedCapacity (W i)-markovCapacity (W i) (memoryOrder b (t i)))/(t i)^(5/3:ℝ) ≤
      memoryK (lengthFactor J)/b+ε
  large : ∀ m : ι → ℕ, Tendsto (fun i => (m i:ℝ)/corrScale (t i)) l atTop →
    Tendsto (fun i => (constrainedCapacity (W i)-markovCapacity (W i) (m i))/(t i)^(5/3:ℝ))
      l (𝓝 0)

theorem MemoryLaws.bounds {W : ι → DMC Bool B} {t C : ι → ℝ}
    {F : ℝ → ℝ} {J a S : ℝ} (h : MemoryLaws l W t C F J)
    (ha : renewalCost F 32 1 < a ∧ a < profileC S) (hk : memoryK (lengthFactor J) < 22) :
    MemoryBounds l W t C F J a S :=
  ⟨ha,fun _ he => h.loss32 he,hk,fun _ hb _ he =>
    h.excess hb (Eventually.of_forall fun _ => le_rfl) he,fun _ hm => h.large hm⟩

theorem bec_memory_bounds {t : ι → ℝ} (ht : ∀ i, 0 ≤ t i) (hu : ∀ i, t i ≤ 1)
    (h : Tendsto t l (𝓝[>] 0)) :
    MemoryBounds l (fun i => erasureDmc (t i) (ht i) (hu i)) t (fun i => t i*Real.log 2)
      deficit (Real.log 2-1/2) 0.3762 erasureArea := by
  refine MemoryLaws.bounds ?_ ⟨renewal_32_numbers.1,renewal_32_numbers.2.1⟩ memoryK_numbers.1
  refine ⟨h,fun i => bec_stationary_reduction _ (ht i) (hu i),profile_bec,
    fun N hn => (renewal_areas N hn).1.2,?_,fun n _ hr =>
    bec_renewal_limit n ht hu h hr (memory_scale_limit h hr)⟩
  filter_upwards [(h.mono_right nhdsWithin_le_nhds).eventually
    (gt_mem_nhds (show (0:ℝ)<1/8 by norm_num))] with i hi
  exact bec_capacity_converse _ (ht i) (le_of_lt hi)

theorem bsc_memory_bounds {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hu : ∀ i, p i ≤ 1)
    (h : Tendsto (fun i => (1-2*p i)^2) l (𝓝[>] 0)) :
    MemoryBounds l (fun i => bsc (p i) (hp i) (hu i)) (fun i => (1-2*p i)^2)
      (fun i => Real.log 2-Real.binEntropy (p i)) (fun x => x^2/2) (1/6) 0.3493 (1/4) := by
  refine MemoryLaws.bounds ?_ renewal_32_numbers.2.2 memoryK_numbers.2
  refine ⟨h,fun i => bsc_stationary_reduction _ (hp i) (hu i),profile_bsc,
    fun N hn => (renewal_areas N hn).2.2,?_,fun n _ hr =>
    bsc_renewal_limit n hp hu h hr (memory_scale_limit h hr)⟩
  filter_upwards [(h.mono_right nhdsWithin_le_nhds).eventually
    (gt_mem_nhds (show (0:ℝ)<1/8 by norm_num))] with i hi
  exact bsc_capacity_converse _ (hp i) (hu i) (le_of_lt hi)

end
run_cmd do
  for result in #[``MemoryLaws.bounds, ``bec_memory_bounds, ``bsc_memory_bounds] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
