import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ContinuousAlohaPhysicalSlot
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ContinuousAlohaPersistentLimit
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ContinuousAlohaPhysicalCommunication
import Lean.Util.CollectAxioms

/-! The fixed-access inclusion and the exact closed continuous-time region. -/

open MeasureTheory Filter Finset Set unitInterval
open scoped BigOperators Topology NNReal

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

/-- Physical continuous-time stability is convergence in distribution
from empty to a probability law of finite queue vectors. -/
def alohaCTFixedAccessRegion {m : ℕ} (p : Fin m → I) : Set (Fin m → ℝ) :=
  {a | ∃ (rates : Fin m → ℝ≥0) (π : ProbabilityMeasure (AlohaCTState m)),
    (∀ i, a i = (rates i : ℝ)) ∧ Tendsto (alohaCTEmptyLaw rates 0 p) atTop (𝓝 π)}

/-- The physical three-user fixed-access region lies in the persistent
region with componentwise access bounds. -/
theorem aloha_ct_three_fixed_access_inclusion (p : Fin 3 → I) :
    alohaCTFixedAccessRegion p ⊆ hatLambda (fun i => (p i : ℝ)) := by
  rintro a ⟨rates, π, hA, hstable⟩
  rw [show a = (fun i => (rates i : ℝ)) from funext hA]
  exact (aloha_ct_three_fixed_rate_of_physical_flux rates p π hstable
    (aloha_ct_physical_flux_of_weak_limit rates p π hstable)
    (aloha_ct_physical_reachable_class_of_weak_limit rates p π hstable)).1

/-- Strict slack below every persistent throughput is sufficient for
physical stability from empty. -/
theorem aloha_ct_strict_persistent_stable {m : ℕ} (rates : Fin m → ℝ≥0) (p : Fin m → I)
    (hLoad : ∀ i, (rates i : ℝ) < alohaThroughput (fun j => (p j : ℝ)) i) :
    (fun i => (rates i : ℝ)) ∈ alohaCTFixedAccessRegion p := by
  obtain ⟨π, hStable, _⟩ := aloha_ct_persistent_stationary_limit rates p hLoad
  exact ⟨rates, π, fun _ => rfl, hStable⟩

/-- Every persistent throughput vector is a limit of actual stable
positive-rate systems with interior access probabilities. -/
theorem aloha_ct_persistent_image_subset_closed_union {m : ℕ} (hm : 0 < m) :
    regionM m ⊆ closure (⋃ p : Fin m → I, alohaCTFixedAccessRegion p) := by
  intro a ha
  have haImage : a ∈ (fun q : Fin m → ℝ => alohaThroughput q) '' {q | ∀ j, q j ∈ Icc (0 : ℝ) 1} := by
    rw [aloha_persistent_image_eq_regionM hm]
    exact ha
  obtain ⟨q, hq, rfl⟩ := haImage
  let ε := fun n : ℕ => 1 / ((n : ℝ) + 2)
  let qn := fun (n : ℕ) (i : Fin m) => (1 - ε n) * q i + ε n / 2
  have hε (n : ℕ) : 0 < ε n ∧ ε n < 1 := by
    unfold ε
    refine ⟨by positivity, (div_lt_one (by positivity)).mpr ?_⟩
    linarith only [Nat.cast_nonneg (α := ℝ) n]
  have hqn (n : ℕ) (i : Fin m) : 0 < qn n i ∧ qn n i < 1 := by
    have hq₀ : 0 ≤ q i := (hq i).1
    have hq₁ : q i ≤ 1 := (hq i).2
    have hε₀ : 0 < ε n := (hε n).1
    have hε₁ : 0 ≤ 1 - ε n := sub_nonneg.mpr (hε n).2.le
    have h₁ := mul_le_mul_of_nonneg_left hq₁ hε₁
    unfold qn
    exact ⟨add_pos_of_nonneg_of_pos (mul_nonneg hε₁ hq₀) (half_pos hε₀), by linarith only [h₁, hε₀]⟩
  let pn := fun (n : ℕ) (i : Fin m) => (⟨qn n i, ⟨(hqn n i).1.le, (hqn n i).2.le⟩⟩ : I)
  have hThrough (n : ℕ) (i : Fin m) : 0 < alohaThroughput (qn n) i :=
    mul_pos (hqn n i).1 (Finset.prod_pos fun j _ => sub_pos.mpr (hqn n j).2)
  let a := fun n i => (1 - ε n) * alohaThroughput (qn n) i
  have hPos (n : ℕ) (i : Fin m) : 0 < a n i := mul_pos (sub_pos.mpr (hε n).2) (hThrough n i)
  let rates := fun n i => (⟨a n i, (hPos n i).le⟩ : ℝ≥0)
  have hMem (n : ℕ) : a n ∈ ⋃ p : Fin m → I, alohaCTFixedAccessRegion p := by
    refine Set.mem_iUnion.mpr ⟨pn n, aloha_ct_strict_persistent_stable (rates n) (pn n) (fun i => ?_)⟩
    exact mul_lt_of_lt_one_left (hThrough n i) (sub_lt_self _ (hε n).1)
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    have hn : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    simpa only [ε, one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hn
  have hOne : Tendsto (fun n => 1 - ε n) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hεlim
  have hQ (i : Fin m) : Tendsto (fun n => qn n i) atTop (𝓝 (q i)) := by
    simpa only [qn, one_mul, zero_div, add_zero] using (hOne.mul_const (q i)).add (hεlim.div_const 2)
  have hA : Tendsto a atTop (𝓝 (alohaThroughput q)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have hProd := tendsto_finsetProd (Finset.univ.erase i) (fun j _ =>
      (tendsto_const_nhds (x := (1 : ℝ))).sub (hQ j))
    simpa only [a, alohaThroughput, one_mul] using hOne.mul ((hQ i).mul hProd)
  exact mem_closure_of_tendsto hA (Eventually.of_forall hMem)

/-- The exact continuous-time three-user region, with the fixed-access
bound for every access vector and the closed union over all access vectors. -/
theorem aloha_ct_three_exact_region :
    (∀ p : Fin 3 → I, alohaCTFixedAccessRegion p ⊆ hatLambda (fun i => (p i : ℝ)) ∧
      hatLambda (fun i => (p i : ℝ)) ⊆ regionM 3) ∧
    closure (⋃ p : Fin 3 → I, alohaCTFixedAccessRegion p) = regionM 3 := by
  have hUpper (p : Fin 3 → I) : hatLambda (fun i => (p i : ℝ)) ⊆ regionM 3 :=
    hatLambda_subset_regionM fun i => (p i).2
  refine ⟨fun p => ⟨aloha_ct_three_fixed_access_inclusion p, hUpper p⟩, ?_⟩
  apply Set.Subset.antisymm _ (aloha_ct_persistent_image_subset_closed_union (by decide))
  apply closure_minimal _ (regionM_isCompact 3).isClosed
  intro a ha
  obtain ⟨p, hp⟩ := Set.mem_iUnion.mp ha
  exact hUpper p (aloha_ct_three_fixed_access_inclusion p hp)

open Lean Elab Command in
run_cmd do
  for n in [``alohaCTFixedAccessRegion, ``aloha_ct_three_fixed_access_inclusion,
      ``aloha_ct_strict_persistent_stable, ``aloha_ct_persistent_image_subset_closed_union,
      ``aloha_ct_three_exact_region] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
