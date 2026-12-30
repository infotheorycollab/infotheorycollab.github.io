import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.RenewalLimit
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.MemorySchedule
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.MemoryCost

/-! Transfers from the stationary renewal source to the order-constrained
supremum. Limsup inequalities are given in eventual epsilon form. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Filter
open scoped Topology
noncomputable section

variable {ι : Type*} {B : Type} [Fintype B]

structure MemoryLaws (l : Filter ι) (W : ι → DMC Bool B) (t C : ι → ℝ)
    (F : ℝ → ℝ) (J : ℝ) : Prop where
  small : Tendsto t l (𝓝[>] 0)
  reduction : ∀ i, StationaryReduction (W i)
  profile : ProfileData F J
  area : ∀ N : ℕ, 1 ≤ N → renewalJ F N < J+1/(2*N+1)
  lower : ∀ᶠ i in l, profileC J*(t i)^(5/3:ℝ)-7*(t i)^2 ≤ C i-constrainedCapacity (W i)
  renewal : ∀ (n : ℕ) (r : ℝ), 0 < r → Tendsto (fun i =>
    (C i-stationaryNats (W i) (renewalSource n (memoryScale r (t i))))/(t i)^(5/3:ℝ))
      l (𝓝 (renewalCost F (n+1) r))

variable {l : Filter ι} {W : ι → DMC Bool B} {t C : ι → ℝ} {F : ℝ → ℝ} {J : ℝ}
    (h : MemoryLaws l W t C F J)
include h

theorem MemoryLaws.loss (n : ℕ) {r b : ℝ} (hr : 0 < r) (hb : ((n:ℝ)+2)*r < b)
    {m : ι → ℕ} (hm : ∀ᶠ i in l, memoryOrder b (t i) ≤ m i) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in l, (C i-markovCapacity (W i) (m i))/(t i)^(5/3:ℝ) ≤ renewalCost F (n+1) r+ε := by
  have hL := renewal_scale_large h.small hr (memory_scale_limit h.small hr)
  filter_upwards [hm,h.small.eventually self_mem_nhdsWithin,hL.eventually (eventually_ge_atTop 3),
    memory_order_limit h.small hr n hb,
    (h.renewal n r hr).eventually (gt_mem_nhds (lt_add_of_pos_right _ he))]
    with i hi ht hl ho hv
  have hp : 0 < t i := ht
  have hu := rate_le_markov (h.reduction i) (renewal_rate (n := n) hl (ho.trans hi) (h.reduction i)).2
  exact (div_le_div_of_nonneg_right (sub_le_sub_left hu _) (Real.rpow_pos_of_pos hp _).le).trans
    (le_of_lt hv)

theorem MemoryLaws.loss32 {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in l, (C i-markovCapacity (W i) (memoryOrder 34 (t i)))/(t i)^(5/3:ℝ) ≤
      renewalCost F 32 1+ε :=
  h.loss 31 (b := 34) (by norm_num) (by norm_num) (Eventually.of_forall fun _ => le_rfl) he

lemma MemoryLaws.lower_scaled {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in l, profileC J-ε ≤ (C i-constrainedCapacity (W i))/(t i)^(5/3:ℝ) := by
  have hx := (h.small.mono_right nhdsWithin_le_nhds).rpow_const_nhds_zero
    (by norm_num : (0:ℝ)<1/3)
  filter_upwards [h.lower,h.small.eventually self_mem_nhdsWithin,
    (hx.const_mul 7).eventually (gt_mem_nhds (show (7:ℝ)*0 < ε by linarith))] with i hi ht ha
  have hp : 0 < t i := ht
  have hs : (t i)^(1/3:ℝ)*(t i)^(5/3:ℝ) = (t i)^2 := by
    rw [← Real.rpow_add hp]
    norm_num
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hp _)]
  rw [← hs] at hi
  linarith only [hi,mul_le_mul_of_nonneg_right (le_of_lt ha) (Real.rpow_pos_of_pos hp (5/3:ℝ)).le]

end
run_cmd do
  for result in #[``MemoryLaws.loss, ``MemoryLaws.loss32, ``MemoryLaws.lower_scaled] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
