import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ErasureIncrement

/-! Both finite-past inequalities and equality in the infinite-past limit. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open InfoTheory.Bridge Finset Filter
open scoped Topology
noncomputable section

theorem gap_limit {B : Type} [Fintype B] (W : DMC Bool B) (S : StationaryInput)
    (C : ℝ) (g : ℕ → ℝ) (hm : Monotone g) (hb : BddAbove (Set.range g))
    (he : ∀ n, blockNats W (S.law (n+1)) - blockNats W (S.law n) = C-g n) :
    ∃ R, RateLimit W S R ∧ (∀ k, g k ≤ C-R) ∧ Tendsto g atTop (𝓝 (C-R)) := by
  have ha := tendsto_atTop_ciSup hm hb
  have hz : blockNats W (S.law 0) = 0 := by
    have h := dmcPower_mutualInfo_le_mul_capacity W 0 (S.law 0)
    rw [Nat.cast_zero,zero_mul] at h
    unfold blockNats DMC.mutualInfo
    rw [le_antisymm h (mutualInfo_nonneg _),mul_zero]
  refine ⟨C - ⨆ n, g n, ?_, ?_, ?_⟩
  · unfold RateLimit
    refine Tendsto.congr' ?_ ((tendsto_const_nhds (x := C)).sub ha).cesaro
    refine Eventually.of_forall fun n => ?_
    simp only [← he, sum_range_sub (fun i => blockNats W (S.law i)), hz, sub_zero]
    ring
  · rw [sub_sub_cancel]
    exact fun i => le_ciSup hb i
  · rw [sub_sub_cancel]
    exact ha

theorem bec_gap_limit (S : StationaryInput) (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) :
    let W := erasureDmc t ht hu
    let g := fun k => t*(Real.log 2 - Real.log 2*condEntropy (inputPast W S k))
    ∃ R, RateLimit W S R ∧ (∀ k, g k ≤ t*Real.log 2 - R) ∧
      Tendsto g atTop (𝓝 (t*Real.log 2 - R)) := by
  intro W g
  have hl := (Real.log_pos (by norm_num : (1:ℝ) < 2)).le
  apply gap_limit
  · intro i j hij
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub_left (mul_le_mul_of_nonneg_left (inputPast_anti W S hij) hl) _) ht
  · refine ⟨t*Real.log 2,?_⟩
    rintro _ ⟨k,rfl⟩
    exact mul_le_mul_of_nonneg_left
      (sub_le_self _ (mul_nonneg hl (condEntropy_nonneg _))) ht
  · intro n
    unfold blockNats g W
    rw [← mul_sub, erasure_information_step S t ht hu n]
    ring

theorem bsc_gap_limit (S : StationaryInput) (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1) :
    let C := Real.log 2 - Real.binEntropy p
    let g := fun k => Real.log 2 - Real.log 2*increment p hp hu S k
    ∃ R, RateLimit (bsc p hp hu) S R ∧ (∀ k, g k ≤ C - R) ∧
      Tendsto g atTop (𝓝 (C - R)) := by
  intro C g
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  apply gap_limit
  · intro i j hij
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (increment_anti p hp hu S hij) hl.le) _
  · refine ⟨Real.log 2,?_⟩
    rintro _ ⟨k,rfl⟩
    exact sub_le_self _ (mul_nonneg hl.le (condEntropy_nonneg _))
  · intro n
    unfold blockNats C g
    rw [block_bsc_mi p hp hu S, block_bsc_mi p hp hu S, increment_eq, Nat.cast_succ,
      InfoTheory.Known.binaryEntropy_eq_binEntropy hp hu]
    field_simp
    <;> ring

end

run_cmd do
  for result in #[``gap_limit, ``bec_gap_limit, ``bsc_gap_limit] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
