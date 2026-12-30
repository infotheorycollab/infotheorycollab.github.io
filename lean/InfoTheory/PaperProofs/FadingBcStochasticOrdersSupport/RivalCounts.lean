import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.SuperpositionTests

/-! Rounding the split messages for superposition coding. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory Topology

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

private theorem count_test {k : ℕ → ℕ} {R C : ℝ} {I : ℝ≥0∞}
    (hR : 0 ≤ R) (hi : R < I.toReal)
    (h : ∀ n, (k n : ℝ) ≤ C * Real.exp ((n : ℝ)*R)) : fadingRivalCount k I := by
  obtain ⟨r,hr,hri⟩ := exists_between hi
  have he : Tendsto (fun n : ℕ => Real.exp ((n : ℝ)*(r-R))) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.mpr hr))
  refine Or.inr ⟨r, ((ENNReal.ofReal_lt_ofReal_iff (hR.trans_lt hi)).mpr hri).trans_le
    ENNReal.ofReal_toReal_le, ?_⟩
  filter_upwards [he.eventually (eventually_ge_atTop C)] with n hn
  refine (h n).trans ((mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le).trans_eq ?_)
  rw [← Real.exp_add, mul_sub, sub_add_cancel]

private theorem ceil_count_bound (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (fadingMessageCount n r : ℝ) ≤ 2 * Real.exp ((n : ℝ)*r) := by
  have h : (fadingMessageCount n r : ℝ) < Real.exp ((n : ℝ)*r) + 1 :=
    Nat.ceil_lt_add_one (Real.exp_nonneg _)
  have : 1 ≤ Real.exp ((n : ℝ)*r) := Real.one_le_exp_iff.mpr (by positivity)
  linarith

private theorem count_pair (n : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ((fadingMessageCount n x * fadingMessageCount n y : ℕ) : ℝ) ≤
      4 * Real.exp ((n : ℝ)*(x+y)) := by
  rw [Nat.cast_mul, mul_add, Real.exp_add]
  refine (mul_le_mul (ceil_count_bound n hx) (ceil_count_bound n hy)
    (by positivity) (by positivity)).trans_eq ?_
  ring

/-- Every original strong message fits in the split rectangular alphabet. -/
theorem fadingMessageCount_split_le (n : ℕ) (r s : ℝ) :
    fadingMessageCount n r ≤ fadingMessageCount n (r-s) * fadingMessageCount n s := by
  unfold fadingMessageCount
  apply Nat.ceil_le.mpr
  rw [Nat.cast_mul]
  conv_lhs => rw [show (n:ℝ)*r = (n:ℝ)*(r-s) + (n:ℝ)*s by ring, Real.exp_add]
  exact mul_le_mul (Nat.le_ceil _) (Nat.le_ceil _) (Real.exp_nonneg _) (by positivity)

/-- Split first-user rates and bound the exact numbers of rival codewords
for the two decoders, including a satellite or cloud of size one. -/
theorem fading_split_rival_counts {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t)
    {a b c : ℝ≥0∞} (hw : t = 0 ∨ t < b.toReal)
    (ha : r+t < a.toReal) (hc : r+t < b.toReal+c.toReal) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ r ∧
      let C := fun n => fadingMessageCount n (r-s) * fadingMessageCount n t
      let S := fun n => fadingMessageCount n s
      fadingRivalCount (fun n => C n - 1) b ∧
      fadingRivalCount (fun n => S n - 1) c ∧
      fadingRivalCount (fun n => (C n - 1)*S n) a := by
  obtain ⟨s,d,hs,hsr,hd,rfl,hc',hb',ha'⟩ := fading_strict_rate_split hr ht
    ENNReal.toReal_nonneg hw ha hc
  refine ⟨s,hs,hsr,?_,?_,?_⟩
  · rcases hb' with hz | hb
    · have hu : r-s = 0 := by linarith
      have hv : t = 0 := by linarith
      exact Or.inl (Eventually.of_forall fun n => by simp [hu,hv,fadingMessageCount])
    · apply count_test (C := 4) hd hb
      intro n
      exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (count_pair n (sub_nonneg.mpr hsr) ht)
  · rcases hc' with hz | hc''
    · exact Or.inl (Eventually.of_forall fun n => by simp [hz,fadingMessageCount])
    · apply count_test (C := 2) hs hc''
      intro n
      exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (ceil_count_bound n hs)
  · apply count_test (C := 8) (add_nonneg hd hs) ha'
    intro n
    have hm : ((fadingMessageCount n (r-s) * fadingMessageCount n t - 1 : ℕ) : ℝ) ≤
        4 * Real.exp ((n:ℝ)*(r-s+t)) :=
      (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (count_pair n (sub_nonneg.mpr hsr) ht)
    rw [Nat.cast_mul, mul_add, Real.exp_add]
    refine (mul_le_mul hm (ceil_count_bound n hs) (by positivity) (by positivity)).trans_eq ?_
    ring

open Lean in
run_cmd do
  for result in #[``fadingMessageCount_split_le, ``fading_split_rival_counts] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
