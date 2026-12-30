import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.RenewalScale
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.DefectLimit

/-! Integer schedules for the renewal cells and visible memory. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Filter
open scoped Topology
noncomputable section

def memoryScale (r t : ℝ) := ⌊r*corrScale t⌋₊
def memoryOrder (b t : ℝ) := ⌈b*corrScale t⌉₊

variable {ι : Type*} {l : Filter ι} {t : ι → ℝ} {r b : ℝ}

lemma memory_scale_limit (ht : Tendsto t l (𝓝[>] 0)) (hr : 0 < r) :
    Tendsto (fun i => (memoryScale r (t i):ℝ)/corrScale (t i)) l (𝓝 r) := by
  have hx := (ht.mono_right nhdsWithin_le_nhds).rpow_const_nhds_zero
    (by norm_num : (0:ℝ)<1/3)
  have ha := (tendsto_const_nhds (x := r)).sub hx
  rw [sub_zero] at ha
  have he : ∀ᶠ i in l, r-(t i)^(1/3:ℝ) ≤ (memoryScale r (t i):ℝ)/corrScale (t i) ∧
      (memoryScale r (t i):ℝ)/corrScale (t i) ≤ r := by
    filter_upwards [ht.eventually self_mem_nhdsWithin] with i hi
    have hp : 0 < t i := hi
    have hs : 0 < corrScale (t i) := Real.rpow_pos_of_pos hp _
    rw [le_div_iff₀ hs,div_le_iff₀ hs,memoryScale,sub_mul,mul_comm ((t i)^(1/3:ℝ)),
      corrScale_mul hp]
    exact ⟨by linarith only [Nat.lt_floor_add_one (r*corrScale (t i))],
      Nat.floor_le (by positivity)⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ha tendsto_const_nhds
    (he.mono fun _ h => h.1) (he.mono fun _ h => h.2)

lemma memory_order_limit (ht : Tendsto t l (𝓝[>] 0)) (hr : 0 < r)
    (n : ℕ) (hb : ((n:ℝ)+2)*r < b) :
    ∀ᶠ i in l, (n+2)*memoryScale r (t i)+11 ≤ memoryOrder b (t i) := by
  have hx := (ht.mono_right nhdsWithin_le_nhds).rpow_const_nhds_zero
    (by norm_num : (0:ℝ)<1/3)
  have hl := ((memory_scale_limit ht hr).const_mul ((n:ℝ)+2)).add (hx.const_mul 11)
  rw [mul_zero,add_zero] at hl
  filter_upwards [ht.eventually self_mem_nhdsWithin,hl.eventually (gt_mem_nhds hb)] with i hi he
  have hp : 0 < t i := hi
  have hs : 0 < corrScale (t i) := Real.rpow_pos_of_pos hp _
  have hh := mul_le_mul_of_nonneg_right (le_of_lt he) hs.le
  rw [add_mul,mul_assoc,div_mul_cancel₀ _ hs.ne',mul_assoc,mul_comm ((t i)^(1/3:ℝ)),
    corrScale_mul hp,mul_one] at hh
  unfold memoryOrder
  exact_mod_cast hh.trans (Nat.le_ceil _)

end
run_cmd do
  for result in #[``memory_scale_limit, ``memory_order_limit] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
