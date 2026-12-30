import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.MixDepth

/-! The controlled windows reach well beyond the cell scale but
stay short enough that the second-order channel remainder vanishes. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Filter
open scoped Topology
noncomputable section

lemma forecastHalf_le (n L : ℕ) (hL : 1 ≤ L) : L ≤ forecastHalf n L := by
  have hp : 1 ≤ mixDepth L := mixDepth_le.mpr (by simpa using hL)
  have hn : 0 < mixFactor n := by unfold mixFactor mixCount; positivity
  exact (Nat.le_mul_of_pos_left L hn).trans (Nat.le_mul_of_pos_right _ hp)

variable {ι : Type*} {l : Filter ι} {L : ι → ℕ}

lemma mixResidual_zero (n : ℕ) (hl : Tendsto L l atTop) :
    Tendsto (fun i => mixResidual n (L i)) l (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one (mix_base n).1 (mix_base n).2).comp (mixDepth_top hl)

lemma forecast_ready (n : ℕ) (hl : Tendsto L l atTop) :
    ∀ᶠ i in l, WindowReady n (L i) (forecastHalf n (L i)) (mixResidual n (L i)) := by
  have ht := (mixResidual_zero n hl).add (renewal_delta_zero n hl)
  rw [add_zero] at ht
  obtain ⟨hb,hc⟩ := mix_base n
  filter_upwards [hl.eventually (eventually_ge_atTop 1),
    hl.eventually (eventually_ge_atTop (8*mixCount n)),
    ht.eventually (gt_mem_nhds (show (0:ℝ) < 1/8 by norm_num))] with i hL hi hh
  refine ⟨hL,pow_nonneg hb _,le_of_lt hh,?_⟩
  intro y j hj
  apply ((renewal_minorization n _ hi).mixing y j).trans
  apply pow_le_pow_of_le_one hb hc.le
  apply (Nat.le_div_iff_mul_le (mixTime_bounds n _).1).mpr
  rw [mul_comm]
  apply le_trans _ hj
  apply Nat.mul_le_mul_right
  apply (mixTime_bounds n _).2.trans
  rw [mixFactor,Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  nlinarith

lemma forecast_square (n : ℕ) (hl : Tendsto L l atTop) :
    Tendsto (fun i => ((2*forecastHalf n (L i):ℕ):ℝ)^2/(L i:ℝ)^3) l (𝓝 0) := by
  have ha : Tendsto (fun i => (mixDepth (L i):ℝ)) l atTop :=
    tendsto_natCast_atTop_atTop.comp (mixDepth_top hl)
  have he := (tendsto_const_nhds (x := (2*(mixFactor n:ℝ))^2)).div_atTop ha
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he ?_ ?_
  · filter_upwards with i
    positivity
  filter_upwards [hl.eventually (eventually_ge_atTop 1),
    (mixDepth_top hl).eventually (eventually_ge_atTop 1)] with i hi hd
  have hp : 0 < (L i:ℝ) := by exact_mod_cast hi
  have hq : 0 < (mixDepth (L i):ℝ) := by exact_mod_cast hd
  have hb : (mixDepth (L i):ℝ)^3 ≤ (L i:ℝ) := by
    exact_mod_cast (Nat.pow_le_pow_right hd (by decide : 3 ≤ 4)).trans (mixDepth_le.mp le_rfl)
  unfold forecastHalf
  push_cast
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left hb (sq_nonneg (mixFactor n:ℝ))]

end
run_cmd do
  for result in #[``forecastHalf_le, ``mixResidual_zero, ``forecast_ready, ``forecast_square] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
