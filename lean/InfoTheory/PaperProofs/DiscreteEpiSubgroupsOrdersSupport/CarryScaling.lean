import InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport.CarryAttainment
import InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport.CarryChannelLimit
import InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport.CarryLayerWeights
import Mathlib.Analysis.Convex.Jensen

/-!
# Transport of the carry-channel attainability statement to arbitrary lattice steps
-/

open MeasureTheory
open scoped BigOperators

namespace InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport

open GroupPMF

private theorem pmf_map_apply_of_injective {α β : Type*} (f : α → β) (hf : Function.Injective f)
    (P : GroupPMF α) (x : α) :
    (P.map f).pmf (f x) = P.pmf x := by
  classical
  change (∑' z : α, if f z = f x then P.pmf z else 0) = P.pmf x
  simp only [hf.eq_iff, tsum_ite_eq]

private theorem pmf_map_apply_of_not_mem_range {α β : Type*} (f : α → β)
    (P : GroupPMF α) {y : β} (hy : y ∉ Set.range f) :
    (P.map f).pmf y = 0 := by
  classical
  change (∑' z : α, if f z = y then P.pmf z else 0) = 0
  have hz (z : α) : f z ≠ y := fun h => hy ⟨z, h⟩
  simp [hz]

private theorem tsum_comp_of_vanish_outside_range {α β : Type*} (f : α → β)
    (hf : Function.Injective f) (g : β → ℝ) (hg : ∀ y ∉ Set.range f, g y = 0) :
    (∑' y : β, g y) = ∑' x : α, g (f x) := by
  have hsupport : Function.support g ⊆ Set.range f := by
    intro y hy
    by_contra h
    exact hy (hg _ h)
  let e : α ≃ Set.range f := Equiv.ofInjective f hf
  calc
    _ = ∑' y : Set.range f, g y.1 := (tsum_subtype_eq_of_support_subset hsupport).symm
    _ = _ := (e.tsum_eq fun y => g y.1).symm

private theorem tvDist_map_injective {α β : Type*} (f : α → β) (hf : Function.Injective f)
    (P Q : GroupPMF α) : tvDist (P.map f) (Q.map f) = tvDist P Q := by
  unfold tvDist
  congr 1
  rw [tsum_comp_of_vanish_outside_range f hf _
    (fun y hy => by rw [pmf_map_apply_of_not_mem_range f P hy,
      pmf_map_apply_of_not_mem_range f Q hy, sub_self, abs_zero])]
  simp_rw [pmf_map_apply_of_injective f hf]

private theorem treeChannelMI_mapOutputs_injective {V α β : Type*} [Fintype V]
    (J : ProbDist V) (P : V → GroupPMF α) (f : α → β) (hf : Function.Injective f) :
    treeChannelMI J (fun v => (P v).map f) = treeChannelMI J P := by
  unfold treeChannelMI
  apply Finset.sum_congr rfl
  intro v _
  congr 1
  rw [tsum_comp_of_vanish_outside_range f hf _
    (fun y hy => by rw [pmf_map_apply_of_not_mem_range f (P v) hy, ite_eq_left rfl])]
  simp_rw [pmf_map_apply_of_injective f hf]

private theorem shiftPMF_map_mul (W : GroupPMF ℤ) (r t : ℤ) :
    shiftPMF (W.map (r * ·)) (r * t) = (shiftPMF W t).map (r * ·) := by
  classical
  apply GroupPMF.ext
  intro y
  unfold GroupPMF.map shiftPMF
  dsimp only
  let g (x : ℤ) := if r * x = y - r * t then W.pmf x else 0
  calc
    _ = ∑' x : ℤ, g x := by
      apply tsum_congr
      intro x
      by_cases hx : r * x = y - r * t
      · simp only [g, ite_eq_left hx]
      · simp only [g, ite_eq_right hx]
    _ = ∑' x : ℤ, g (x - t) := ((Equiv.subRight t).tsum_eq g).symm
    _ = _ := by
      apply tsum_congr
      intro x
      have he : r * (x - t) = y - r * t ↔ r * x = y := by
        rw [mul_sub, sub_left_inj]
      by_cases hx : r * x = y
      · simp only [g, ite_eq_left (he.mpr hx), ite_eq_left hx]
      · simp only [g, ite_eq_right (mt he.mp hx), ite_eq_right hx]

/-- Scaling the inputs of the integer noise by a positive lattice step transports
the unit shift distance to the corresponding shift on the scaled noise. -/
theorem shiftTV_map_mul_of_ne_zero (W : GroupPMF ℤ) {r : ℤ} (hr : r ≠ 0) :
    shiftTV (W.map (r * ·)) r = shiftTV W 1 := by
  rw [← tvDist_shift_eq_shiftTV, ← tvDist_shift_eq_shiftTV]
  have hshift := shiftPMF_map_mul W r 1
  rw [mul_one] at hshift
  rw [hshift, tvDist_map_injective _ (mul_right_injective₀ hr)]

/-- Scaling by a nonzero lattice step only relabels the carry channel outputs. -/
theorem carryJitterOverhead_map_mul_of_pos (k : ℕ) (hk : 1 ≤ k) {r : ℕ} (hr : 0 < r)
    (W : GroupPMF ℤ) :
    carryJitterOverhead k hk r (W.map ((r : ℤ) * ·)) = carryJitterOverhead k hk 1 W := by
  unfold carryJitterOverhead
  apply setIntegral_congr_fun measurableSet_Ioo
  intro f hf
  dsimp only
  simp only [dite_eq_left (Set.mem_Ioo.mp hf)]
  simp only [Nat.cast_one, one_mul]
  simp_rw [shiftPMF_map_mul W (r : ℤ)]
  exact treeChannelMI_mapOutputs_injective _ _ _ (mul_right_injective₀ (by exact_mod_cast hr.ne'))

/-- The carry perspective value is attained by a mixture on two separated
lattice intervals at every positive shift distance and integer step. -/
theorem carryJitterPsi_attained {k r : ℕ} (hk : 2 ≤ k) (hr : 0 < r)
    {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ ≤ 1) :
    ∃ (L : ℕ) (hL : 0 < L) (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1),
      let W := (carrySeparatedPair k L hL a ha ha').map ((r : ℤ) * ·)
      shiftTV W r = θ ∧ carryJitterOverhead k (by omega) r W = carryJitterPsi k θ := by
  obtain ⟨L, hL, a, ha, ha', hTV, hA⟩ := carryJitterPsi_attained_unitStep hk hθ hθ₁
  refine ⟨L, hL, a, ha, ha', ?_, ?_⟩
  · rw [shiftTV_map_mul_of_ne_zero _ (by exact_mod_cast hr.ne' : (r : ℤ) ≠ 0), hTV]
  · rw [carryJitterOverhead_map_mul_of_pos _ _ hr, hA]

/-- The probability law obtained by normalizing a layer of a carry run. -/
noncomputable def CarryRunLayer.noise (r : ℤ) (l : CarryRunLayer) : GroupPMF ℤ :=
  shiftPMF ((uniformCarryInterval l.length l.length_pos).map (r * ·)) l.start

private theorem CarryRunLayer.pmf_weight_eq_contribution {r : ℤ} (hr : r ≠ 0)
    (l : CarryRunLayer) (y : ℤ) :
    l.weight * (l.noise r).pmf y = l.contribution r y := by
  let W := uniformCarryInterval l.length l.length_pos
  change l.weight * (W.map (r * ·)).pmf (y - l.start) = _
  by_cases hy : y ∈ carryRun r l.start l.length
  · obtain ⟨j, hj, hje⟩ := Finset.mem_image.mp hy
    have he : y - l.start = r * (j : ℤ) := by rw [← hje, add_sub_cancel_left]
    rw [he, pmf_map_apply_of_injective _ (mul_right_injective₀ hr)]
    have hj' : (j : ℤ) < (l.length : ℤ) := by exact_mod_cast Finset.mem_range.mp hj
    have hmem : (j : ℤ) ∈ Finset.Ico 0 (l.length : ℤ) :=
      Finset.mem_Ico.mpr ⟨Int.natCast_nonneg j, hj'⟩
    change l.weight * (if (j : ℤ) ∈ Finset.Ico 0 (l.length : ℤ)
      then 1 / (l.length : ℝ) else 0) = _
    rw [ite_eq_left hmem, CarryRunLayer.contribution, ite_eq_left hy, CarryRunLayer.weight]
    have hL : (l.length : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr l.length_pos.ne'
    rw [mul_assoc, mul_one_div_cancel hL, mul_one]
  · rw [CarryRunLayer.contribution, ite_eq_right hy]
    by_cases h : y - l.start ∈ Set.range (r * ·)
    · obtain ⟨j, hj⟩ := h
      change r * j = y - l.start at hj
      rw [← hj, pmf_map_apply_of_injective _ (mul_right_injective₀ hr)]
      have hj' : j ∉ Finset.Ico 0 (l.length : ℤ) := by
        intro hmem
        have ⟨hj₀, hjL⟩ := Finset.mem_Ico.mp hmem
        have hcast : (j.toNat : ℤ) = j := Int.toNat_of_nonneg hj₀
        apply hy
        refine Finset.mem_image.mpr ⟨j.toNat, Finset.mem_range.mpr ?_, ?_⟩
        · exact_mod_cast (show (j.toNat : ℤ) < (l.length : ℤ) by rwa [hcast])
        · rw [hcast, hj, add_sub_cancel]
      change l.weight * (if j ∈ Finset.Ico 0 (l.length : ℤ) then 1 / (l.length : ℝ) else 0) = 0
      rw [ite_eq_right hj', mul_zero]
    · rw [pmf_map_apply_of_not_mem_range _ W h, mul_zero]

private theorem CarryRunLayer.noise_overhead {k r : ℕ} (hk : 1 ≤ k) (hr : 0 < r)
    (l : CarryRunLayer) : carryJitterOverhead k hk r (l.noise r) =
      carryJitterPsi k (1 / (l.length : ℝ)) := by
  rw [CarryRunLayer.noise, carryJitterOverhead_shiftPMF, carryJitterOverhead_map_mul_of_pos _ _ hr,
    carryJitterOverhead_uniformCarryInterval_eq_psi hk l.length_pos,
    shiftTV_uniformCarryInterval l.length_pos]

/-- The carry-jitter perspective bounds the overhead for every finitely supported
integer noise law. Decompose its mass into constant-height runs, reveal the
component, then apply concavity to the inverse-length average. -/
theorem carryJitterOverhead_le_psi_of_finSupp {k r : ℕ} (hk : 2 ≤ k) (hr : 0 < r)
    (W : GroupPMF ℤ) (S : Finset ℤ) (hS : ∀ z ∉ S, W.pmf z = 0) :
    carryJitterOverhead k (by omega) r W ≤ carryJitterPsi k (shiftTV W r) := by
  classical
  let T := S.filter (fun z => 0 < W.pmf z)
  have ht0 (z : ℤ) (hz : z ∉ T) : W.pmf z = 0 := by
    by_cases hzS : z ∈ S
    · exact le_antisymm (not_lt.mp (fun h => hz (Finset.mem_filter.mpr ⟨hzS, h⟩))) (W.nonneg z)
    · exact hS z hzS
  have htpos (z : ℤ) (hz : z ∈ T) : 0 < W.pmf z := (Finset.mem_filter.mp hz).2
  obtain ⟨layers, hdecomp, hvar⟩ := carryRunLayer_decomposition
    (r := (r : ℤ)) (by exact_mod_cast hr) T W.pmf ht0 htpos
  let ι := Fin layers.length
  let L (i : ι) := layers[i.1]
  let w : ProbDist ι :=
    { pmf := fun i => (L i).weight
      nonneg := fun i => (L i).weight_pos.le
      sum_one := by
        change (∑ i : Fin layers.length, layers[i.1].weight) = 1
        rw [Fin.sum_univ_fun_getElem]
        exact carryLayerWeights_sum_eq_one (by exact_mod_cast hr.ne' : (r : ℤ) ≠ 0)
          W.pmf W.tsum_one layers hdecomp }
  let N (i : ι) := (L i).noise (r : ℤ)
  let t (i : ι) := 1 / ((L i).length : ℝ)
  have hN : W = carryPMFFiniteMixture w N := by
    apply GroupPMF.ext
    intro z
    change W.pmf z = ∑ i : Fin layers.length, layers[i.1].weight * (layers[i.1].noise r).pmf z
    simp_rw [CarryRunLayer.pmf_weight_eq_contribution (by exact_mod_cast hr.ne' : (r : ℤ) ≠ 0)]
    exact (hdecomp z).trans
      (Fin.sum_univ_fun_getElem layers (fun l => l.contribution (r : ℤ) z)).symm
  have hmean : (∑ i : ι, w.pmf i * t i) = shiftTV W r := by
    change (∑ i : Fin layers.length, layers[i.1].weight * (1 / (layers[i.1].length : ℝ))) = _
    simp_rw [mul_one_div]
    rw [Fin.sum_univ_fun_getElem _ (fun l : CarryRunLayer => l.weight / (l.length : ℝ)),
      carryLayerWeights_mean_inverse_eq_height, ← hvar,
      ← tvDist_shift_eq_shiftTV, tvDist_eq_tsum_pos_sub]
    rfl
  let S' := (Finset.univ : Finset ι).biUnion fun i =>
    (Finset.univ : Finset (Fin k)).biUnion fun j =>
      (carryRun r (L i).start (L i).length).image (fun z => z + (r : ℤ) * (j : ℤ))
  have hsupport (i : ι) (j : Fin k) (z : ℤ) (hz : z ∉ S') :
      (N i).pmf (z - (r : ℤ) * (j : ℤ)) = 0 := by
    let y := z - (r : ℤ) * (j : ℤ)
    have hy : y ∉ carryRun r (L i).start (L i).length := by
      intro hm
      apply hz
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_biUnion.mpr
        ⟨j, Finset.mem_univ _, Finset.mem_image.mpr ⟨y, hm, by dsimp [y]; ring⟩⟩⟩
    have hm := (L i).pmf_weight_eq_contribution
      (by exact_mod_cast hr.ne' : (r : ℤ) ≠ 0) y
    rw [CarryRunLayer.contribution, ite_eq_right hy] at hm
    exact (mul_eq_zero.mp hm).resolve_left (L i).weight_pos.ne'
  have hOverhead (i : ι) :
      carryJitterOverhead k (by omega) r (N i) = carryJitterPsi k (t i) :=
    (L i).noise_overhead (by omega) hr
  calc
    carryJitterOverhead k (by omega) r W ≤
        ∑ i : ι, w.pmf i * carryJitterOverhead k (by omega) r (N i) := by
      rw [hN]
      exact carryJitterOverhead_finiteMixture_le w k (by omega) r N S' hsupport
    _ = ∑ i : ι, w.pmf i * carryJitterPsi k (t i) := by simp_rw [hOverhead]
    _ ≤ carryJitterPsi k (∑ i : ι, w.pmf i * t i) := by
      have hJ := (carryJitterPsi_concave hk).le_map_sum (t := Finset.univ) (p := t)
        (fun i _ => w.nonneg i) w.sum_one
        (fun i _ => by
          change 0 < 1 / ((L i).length : ℝ)
          exact one_div_pos.mpr (Nat.cast_pos.mpr (L i).length_pos))
      simpa only [smul_eq_mul] using hJ
    _ = _ := by rw [hmean]

run_cmd do
  for result in #[``shiftTV_map_mul_of_ne_zero, ``carryJitterOverhead_map_mul_of_pos,
      ``carryJitterPsi_attained, ``carryJitterOverhead_le_psi_of_finSupp] do
    let extra := (← Lean.collectAxioms result).filter
      (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
