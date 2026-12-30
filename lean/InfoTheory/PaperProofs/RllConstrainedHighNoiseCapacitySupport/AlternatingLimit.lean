import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.AlternatingBounds

/-! At lags k/L* tending to z below one, the two bounds on alternating
mass have the same limit. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open MeasureTheory Filter
open scoped Topology
noncomputable section

variable {α : Type*} {l : Filter α} {t Δ : α → ℝ} {S : α → StationaryInput}
    {F : ℝ → ℝ} {J z : ℝ} {k : α → ℕ}

lemma idealLength_le {t : ℝ} (hF : StableProfile F J) (ht : 0 < t) :
    idealLength J t ≤ 2*corrScale t := by
  have ha := (biasOpt_bounds J hF.lower hF.upper).1
  unfold idealLength
  rw [div_le_iff₀ (by linarith)]
  linarith only [mul_le_mul_of_nonneg_left ha (corrScale_pos ht).le,corrScale_pos ht]

lemma scaled_defects_limit (hF : StableProfile F J) (hne : NearOptimal l t Δ J)
    (h : ∀ᶠ i in l, (S i).Legal ∧ PairWitness (S i) F (t i) (Δ i))
    (hk : Tendsto (fun i => (k i:ℝ)/idealLength J (t i)) l (𝓝 z)) :
    Tendsto (fun i => (k i:ℝ)*(S i).bias) l (𝓝 (z/2)) := by
  have ha : 0 < biasOpt J := by linarith [(biasOpt_bounds J hF.lower hF.upper).1]
  have he := (hk.mul (bias_limit hF hne h)).div_const (2*biasOpt J)
  rw [show z*biasOpt J/(2*biasOpt J) = z/2 by field_simp] at he
  refine he.congr' ?_
  filter_upwards [hne.positive] with i ht
  have hs := corrScale_pos ht
  unfold idealLength
  field_simp

lemma scaled_lag_limit (hF : StableProfile F J) (hne : NearOptimal l t Δ J)
    (h : ∀ᶠ i in l, (S i).Legal ∧ PairWitness (S i) F (t i) (Δ i))
    (hz : z < 1) (hk : Tendsto (fun i => (k i:ℝ)/idealLength J (t i)) l (𝓝 z)) :
    Tendsto (fun i => (S i).r (k i)) l (𝓝 (1-z)) := by
  have herr : Tendsto (fun i => (S i).r (k i) - (1-(k i:ℝ)/idealLength J (t i))) l (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro δ hd
    filter_upwards [hne.positive,hk.eventually (gt_mem_nhds hz),
      triangle_uniform hF hne h 2 hd] with i ht hu hi
    have hu' : (k i:ℝ)/idealLength J (t i) < 1 := hu
    have hl := (div_lt_one (idealLength_pos hF ht)).mp hu'
    have he := hi (k i) (hl.le.trans (idealLength_le hF ht))
    unfold idealLag at he
    rw [max_eq_left (sub_nonneg.mpr hu'.le)] at he
    rwa [Real.dist_eq,sub_zero]
  simpa using herr.add (hk.const_sub 1)

theorem alternating_limit {μ : α → ProbabilityMeasure Paths}
    (hs : ∀ i, ShiftStationary (μ i)) (hF : StableProfile F J) (hne : NearOptimal l t Δ J)
    (h : ∀ᶠ i in l, LegalPaths (μ i) ∧ PairWitness (fromPaths (μ i) (hs i)) F (t i) (Δ i))
    (hz : z < 1) (hk : Tendsto (fun i => (k i:ℝ)/idealLength J (t i)) l (𝓝 z)) :
    Tendsto (fun i => alternatingMass (μ i) (k i)) l (𝓝 (1-z/2)) := by
  have h' : ∀ᶠ i in l, (fromPaths (μ i) (hs i)).Legal ∧
      PairWitness (fromPaths (μ i) (hs i)) F (t i) (Δ i) := by
    filter_upwards [h] with i hi
    exact ⟨fromPaths_legal _ _ hi.1,hi.2⟩
  have h1 := (scaled_defects_limit hF hne h' hk).const_sub 1
  have h2 := ((scaled_lag_limit hF hne h' hz hk).const_add 1).div_const 2
  rw [show (1+(1-z))/2 = 1-z/2 by ring] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_
  · filter_upwards [h] with i hi
    exact (alternating_bounds (hs i) hi.1 (k i)).1
  filter_upwards [h] with i hi
  exact (alternating_bounds (hs i) hi.1 (k i)).2

end
run_cmd do
  for result in #[``idealLength_le, ``scaled_defects_limit, ``scaled_lag_limit, ``alternating_limit] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
