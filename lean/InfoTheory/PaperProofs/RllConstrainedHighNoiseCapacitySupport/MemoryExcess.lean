import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.MemoryRate

/-! Uniform finite-multiple bound and the supercritical memory limit. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Filter
open scoped Topology
noncomputable section

lemma choose_cells {b r : ℝ} (hr : 0 < r) (hb : 6*r ≤ b) :
    ∃ n : ℕ, ((n:ℝ)+2)*r < b ∧ b/(2*r) ≤ 2*((n+1:ℕ):ℝ)+1 := by
  have hx : 3 ≤ b/(2*r) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hn : 3 ≤ ⌊b/(2*r)⌋₊ := Nat.le_floor (by norm_num; exact hx)
  obtain ⟨n,he⟩ := Nat.exists_eq_succ_of_ne_zero
    (show ⌊b/(2*r)⌋₊ ≠ 0 by omega)
  have hl := Nat.floor_le (show 0 ≤ b/(2*r) by linarith)
  have hu := Nat.lt_floor_add_one (b/(2*r))
  rw [he] at hl hu
  rw [le_div_iff₀ (by positivity)] at hl
  refine ⟨n,?_,?_⟩
  · push_cast at hl
    linarith
  push_cast at hu ⊢
  linarith [Nat.cast_nonneg (α := ℝ) n]

variable {ι : Type*} {B : Type} [Fintype B]
    {l : Filter ι} {W : ι → DMC Bool B} {t C : ι → ℝ} {F : ℝ → ℝ} {J : ℝ}
    (h : MemoryLaws l W t C F J)
include h

theorem MemoryLaws.excess {b : ℝ} (hb : 6*lengthFactor J ≤ b)
    {m : ι → ℕ} (hm : ∀ᶠ i in l, memoryOrder b (t i) ≤ m i) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in l, (constrainedCapacity (W i)-markovCapacity (W i) (m i))/(t i)^(5/3:ℝ) ≤
      memoryK (lengthFactor J)/b+ε := by
  obtain ⟨hr,hc⟩ := length_factor_opt h.profile
  obtain ⟨n,hn,hb'⟩ := choose_cells hr hb
  have hk := memory_cost (by omega : 1 ≤ n+1) hr (by linarith) hb' hc (h.area _ (by omega))
  filter_upwards [h.loss n hr hn hm (show 0 < ε/2 by positivity),
    h.lower_scaled (show 0 < ε/2 by positivity)] with i hi hu
  rw [sub_div] at hi hu ⊢
  linarith only [hi,hu,hk]

theorem MemoryLaws.large {m : ι → ℕ}
    (hm : Tendsto (fun i => (m i:ℝ)/corrScale (t i)) l atTop) :
    Tendsto (fun i => (constrainedCapacity (W i)-markovCapacity (W i) (m i))/(t i)^(5/3:ℝ))
      l (𝓝 0) := by
  apply tends_sandwich
  intro ε he
  let b := max (6*lengthFactor J) (2*memoryK (lengthFactor J)/ε)
  have hb : 6*lengthFactor J ≤ b := le_max_left _ _
  have hp : 0 < b := lt_of_lt_of_le (mul_pos (by norm_num) (length_factor_opt h.profile).1) hb
  have hk : memoryK (lengthFactor J)/b ≤ ε/2 := by
    rw [div_le_iff₀ hp]
    linarith only [(div_le_iff₀ he).mp (show 2*memoryK (lengthFactor J)/ε ≤ b from le_max_right _ _)]
  have ho : ∀ᶠ i in l, memoryOrder b (t i) ≤ m i := by
    filter_upwards [hm.eventually (eventually_ge_atTop b),h.small.eventually self_mem_nhdsWithin]
      with i hi ht
    have hs : 0 < corrScale (t i) := Real.rpow_pos_of_pos (show 0 < t i from ht) _
    exact Nat.ceil_le.mpr ((le_div_iff₀ hs).mp hi)
  filter_upwards [h.excess hb ho (show 0 < ε/2 by positivity),h.small.eventually self_mem_nhdsWithin]
    with i hi ht
  have hu := markov_capacity_le (W i) (h.reduction i) (m i)
  have ht' : 0 < t i := ht
  exact ⟨(sub_nonpos.mpr he.le).trans (div_nonneg (sub_nonneg.mpr hu) (by positivity)),
    by linarith only [hi,hk]⟩

end
run_cmd do
  for result in #[``choose_cells, ``MemoryLaws.excess, ``MemoryLaws.large] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
