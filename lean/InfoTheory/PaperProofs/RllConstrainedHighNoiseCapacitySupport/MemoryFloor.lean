import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.AlternatingLimit

/-! Theorem 2(c). Take three equally spaced integer lags whose limiting
locations relative to L* lie in [0,1). The limiting masses give a
strictly positive midpoint difference, excluding the exact Markov identity. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open MeasureTheory Filter
open scoped Topology
noncomputable section

variable {α : Type*} {l : Filter α} {t Δ : α → ℝ} {μ : α → ProbabilityMeasure Paths}
    {F : ℝ → ℝ} {J : ℝ} {m : α → ℕ}

lemma lag_floor_limit (hF : StableProfile F J) (hne : NearOptimal l t Δ J)
    {q : ℝ} (hq : 0 ≤ q) :
    Tendsto (fun i => (⌊q*idealLength J (t i)⌋₊:ℝ)/idealLength J (t i)) l (𝓝 q) := by
  have hr := hne.limit.rpow_const_nhds_zero (by norm_num : (0:ℝ) < 1/3)
  have hl := (hr.const_mul (2*biasOpt J)).const_sub q
  rw [mul_zero,sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [hne.positive] with i hi
    have h := idealLength_pos hF hi
    have ha : 0 < biasOpt J := by linarith [(biasOpt_bounds J hF.lower hF.upper).1]
    have he : 2*biasOpt J*(t i)^(1/3:ℝ)*idealLength J (t i) = 1 := by
      unfold idealLength
      field_simp
      linarith only [corrScale_mul hi]
    rw [le_div_iff₀ h]
    linarith only [he,Nat.lt_floor_add_one (q*idealLength J (t i))]
  filter_upwards [hne.positive] with i hi
  have h := idealLength_pos hF hi
  exact (div_le_iff₀ h).mpr (Nat.floor_le (mul_nonneg hq h.le))

lemma lag_interval_limit {k h : α → ℕ} {a b : ℝ}
    (hk : Tendsto (fun i => (k i:ℝ)/idealLength J (t i)) l (𝓝 a))
    (hh : Tendsto (fun i => (h i:ℝ)/idealLength J (t i)) l (𝓝 b)) (c : ℕ) :
    Tendsto (fun i => ((k i+c*h i:ℕ):ℝ)/idealLength J (t i)) l (𝓝 (a+c*b)) := by
  refine (hk.add (hh.const_mul (c:ℝ))).congr' (Eventually.of_forall fun i => ?_)
  push_cast
  ring

theorem memory_threshold (hs : ∀ i, ShiftStationary (μ i)) (hF : StableProfile F J)
    (hne : NearOptimal l t Δ J)
    (h : ∀ᶠ i in l, LegalPaths (μ i) ∧ PairWitness (fromPaths (μ i) (hs i)) F (t i) (Δ i))
    (hm : ∀ᶠ i in l, MarkovOrder (μ i) (m i)) {q : ℝ} (hq : 0 ≤ q) (hu : q < 1) :
    ∀ᶠ i in l, q < (m i:ℝ)/idealLength J (t i) := by
  let b := (1-q)/8
  have hb : 0 < b := by unfold b; linarith
  let k := fun i => ⌊q*idealLength J (t i)⌋₊
  let j := fun i => ⌊b*idealLength J (t i)⌋₊
  have hk : Tendsto (fun i => (k i:ℝ)/idealLength J (t i)) l (𝓝 q) :=
    lag_floor_limit hF hne hq
  have hj : Tendsto (fun i => (j i:ℝ)/idealLength J (t i)) l (𝓝 b) :=
    lag_floor_limit hF hne hb.le
  have ha := alternating_limit hs hF hne h hu hk
  have ha2 := alternating_limit (k := fun i => k i+2*j i) hs hF hne h
    (by norm_num; unfold b; linarith : q+(2:ℕ)*b < 1) (lag_interval_limit hk hj 2)
  have ha4 := alternating_limit (k := fun i => k i+4*j i) hs hF hne h
    (by norm_num; unfold b; linarith : q+(4:ℕ)*b < 1) (lag_interval_limit hk hj 4)
  have gap := (ha.mul ha4).eventually_lt (ha2.pow 2) (by
    push_cast
    linarith only [sq_pos_of_pos hb])
  filter_upwards [gap,hm,hne.positive] with i hi hmi hti
  by_contra! hle
  have hbound : m i ≤ k i := Nat.le_floor ((div_le_iff₀ (idealLength_pos hF hti)).mp hle)
  exact (ne_of_lt hi) (alternating_geometric (hs i) hmi (k i) (j i) (by omega)).symm

theorem memory_liminf (hs : ∀ i, ShiftStationary (μ i)) (hF : StableProfile F J)
    (hne : NearOptimal l t Δ J)
    (h : ∀ᶠ i in l, LegalPaths (μ i) ∧ PairWitness (fromPaths (μ i) (hs i)) F (t i) (Δ i))
    (hm : ∀ᶠ i in l, MarkovOrder (μ i) (m i)) :
    1 ≤ liminf (fun i => (((m i:ℝ)/idealLength J (t i) : ℝ) : EReal)) l := by
  rw [le_liminf_iff]
  intro y hy
  obtain ⟨z,hyz,hz⟩ := EReal.exists_between_coe_real hy
  have hz' : z < 1 := by exact_mod_cast hz
  filter_upwards [memory_threshold hs hF hne h hm (le_max_left 0 z)
    (max_lt zero_lt_one hz')] with i hi
  exact hyz.trans (EReal.coe_lt_coe_iff.mpr ((le_max_right 0 z).trans_lt hi))

end
run_cmd do
  for result in #[``lag_floor_limit, ``lag_interval_limit, ``memory_threshold, ``memory_liminf] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
