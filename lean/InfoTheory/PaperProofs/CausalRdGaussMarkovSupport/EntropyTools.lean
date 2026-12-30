import InfoTheory.PaperProofs.CausalRdGaussMarkovSupport.Disc

/-! # Entropy of countable-valued variables: functions, subadditivity, binary variables -/

open MeasureTheory ProbabilityTheory Filter Real
open scoped ENNReal Topology

namespace InfoTheory.PaperProofs.CausalRdGaussMarkov

variable {Ω S T : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace T] [MeasurableSingletonClass T]

/-- A function of a countable-valued variable has no larger entropy. -/
theorem discEntropy_comp_le {Z : Ω → S} (hZ : Measurable Z) (hc : (Set.range Z).Countable)
    {V : Ω → T} (hV : Measurable V) (hVc : (Set.range V).Countable) (g : S → T)
    (h : ∀ ω, V ω = g (Z ω)) : discEntropy μ V ≤ discEntropy μ Z := by
  classical
  unfold discEntropy
  have h1 : ∀ v z, μ (V ⁻¹' {v} ∩ Z ⁻¹' {z}) = if g z = v then μ (Z ⁻¹' {z}) else 0 := by
    intro v z
    split_ifs with hgz
    · congr 1; ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, and_iff_right_iff_imp]
      intro hz; rw [h, hz, hgz]
    · convert measure_empty (μ := μ)
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro hv hz; exact hgz (by rw [← hz, ← h, hv])
  have h2 : ∀ v, ENNReal.ofReal (negMulLog (μ.real (V ⁻¹' {v})))
      ≤ ∑' z, if g z = v then ENNReal.ofReal (negMulLog (μ.real (Z ⁻¹' {z}))) else 0 := by
    intro v
    have e : ENNReal.ofReal (negMulLog (μ.real (V ⁻¹' {v})))
        = ENNReal.ofReal (-log (μ.real (V ⁻¹' {v}))) * μ (V ⁻¹' {v}) := by
      rw [← ofReal_measureReal (μ := μ) (s := V ⁻¹' {v}), ← ENNReal.ofReal_mul
        (neg_nonneg.2 (log_nonpos measureReal_nonneg measureReal_le_one))]
      congr 1; simp [negMulLog, measureReal_def]; ring
    rw [e, ← tsum_measure_inter_preimage (μ := μ) hZ hc _ (hV (measurableSet_singleton v)),
      ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun z => ?_
    rw [h1]
    split_ifs with hgz
    swap; · simp
    rcases eq_or_ne (μ.real (Z ⁻¹' {z})) 0 with h0 | h0
    · have : μ (Z ⁻¹' {z}) = 0 := by
        rwa [measureReal_def, ENNReal.toReal_eq_zero_iff, or_iff_left (measure_ne_top _ _)] at h0
      simp [this]
    · have hpos : 0 < μ.real (Z ⁻¹' {z}) := lt_of_le_of_ne measureReal_nonneg (Ne.symm h0)
      have hle : μ.real (Z ⁻¹' {z}) ≤ μ.real (V ⁻¹' {v}) := by
        refine measureReal_mono fun ω hω => ?_
        have : Z ω = z := hω
        show V ω = v
        rw [h, this, hgz]
      rw [← ofReal_measureReal (μ := μ) (s := Z ⁻¹' {z}), ← ENNReal.ofReal_mul
        (neg_nonneg.2 (log_nonpos measureReal_nonneg measureReal_le_one))]
      refine ENNReal.ofReal_le_ofReal ?_
      have := log_le_log hpos hle
      have e2 : (μ (Z ⁻¹' {z})).toReal = μ.real (Z ⁻¹' {z}) := rfl
      simp only [negMulLog]
      nlinarith
  refine (ENNReal.tsum_le_tsum h2).trans (le_of_eq ?_)
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun z => ?_
  rw [tsum_eq_single (g z)]
  · simp
  · intro v hv; simp [Ne.symm hv]

/-- Subadditivity of entropy. -/
theorem discEntropy_prod_le {A : Ω → S} {B : Ω → T} (hA : Measurable A)
    (hAc : (Set.range A).Countable) (hB : Measurable B) (hBc : (Set.range B).Countable) :
    discEntropy μ (fun ω => (A ω, B ω)) ≤ discEntropy μ A + discEntropy μ B := by
  classical
  have e : ∀ a b, (fun ω => (A ω, B ω)) ⁻¹' {(a, b)} = A ⁻¹' {a} ∩ B ⁻¹' {b} := by
    intro a b; ext ω; simp
  have hsA : ∑' a, μ (A ⁻¹' {a}) = 1 := by
    have := tsum_measure_inter_preimage (μ := μ) hA hAc Set.univ MeasurableSet.univ
    simpa using this
  have hsB : ∑' b, μ (B ⁻¹' {b}) = 1 := by
    have := tsum_measure_inter_preimage (μ := μ) hB hBc Set.univ MeasurableSet.univ
    simpa using this
  have key : discEntropy μ (fun ω => (A ω, B ω)) + 1 ≤ discEntropy μ A + discEntropy μ B + 1 := by
    have L : discEntropy μ (fun ω => (A ω, B ω)) + 1 = ∑' a, ∑' b,
        (ENNReal.ofReal (negMulLog (μ.real (A ⁻¹' {a} ∩ B ⁻¹' {b}))) + μ (A ⁻¹' {a} ∩ B ⁻¹' {b})) := by
      simp_rw [ENNReal.tsum_add]
      congr 1
      · unfold discEntropy; rw [ENNReal.tsum_prod']; simp_rw [e]
      · simp_rw [tsum_measure_inter_preimage (μ := μ) hB hBc _ (hA (measurableSet_singleton _))]
        exact hsA.symm
    have R1 : discEntropy μ A = ∑' a, ∑' b,
        ENNReal.ofReal (-log (μ.real (A ⁻¹' {a}))) * μ (A ⁻¹' {a} ∩ B ⁻¹' {b}) := by
      unfold discEntropy
      refine tsum_congr fun a => ?_
      rw [ENNReal.tsum_mul_left,
        tsum_measure_inter_preimage (μ := μ) hB hBc _ (hA (measurableSet_singleton _)),
        ← ofReal_measureReal (μ := μ) (s := A ⁻¹' {a}), ← ENNReal.ofReal_mul
          (neg_nonneg.2 (log_nonpos measureReal_nonneg measureReal_le_one))]
      congr 1; simp [negMulLog, measureReal_def]; ring
    have R2 : discEntropy μ B = ∑' a, ∑' b,
        ENNReal.ofReal (-log (μ.real (B ⁻¹' {b}))) * μ (A ⁻¹' {a} ∩ B ⁻¹' {b}) := by
      rw [ENNReal.tsum_comm]
      unfold discEntropy
      refine tsum_congr fun b => ?_
      have : ∑' a, μ (A ⁻¹' {a} ∩ B ⁻¹' {b}) = μ (B ⁻¹' {b}) := by
        rw [← tsum_measure_inter_preimage (μ := μ) hA hAc _ (hB (measurableSet_singleton b))]
        simp_rw [Set.inter_comm]
      rw [ENNReal.tsum_mul_left, this,
        ← ofReal_measureReal (μ := μ) (s := B ⁻¹' {b}), ← ENNReal.ofReal_mul
          (neg_nonneg.2 (log_nonpos measureReal_nonneg measureReal_le_one))]
      congr 1; simp [negMulLog, measureReal_def]; ring
    have R3 : (1 : ℝ≥0∞) = ∑' a, ∑' b, μ (A ⁻¹' {a}) * μ (B ⁻¹' {b}) := by
      simp_rw [ENNReal.tsum_mul_left, hsB, mul_one]; exact hsA.symm
    rw [L, R1, R2]
    nth_rewrite 1 [R3]
    simp_rw [← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun a => ENNReal.tsum_le_tsum fun b => ?_
    set x := μ.real (A ⁻¹' {a} ∩ B ⁻¹' {b}) with hx
    set y := μ.real (A ⁻¹' {a}) with hy
    set z := μ.real (B ⁻¹' {b}) with hz
    have hxy : x ≤ y := measureReal_mono Set.inter_subset_left
    have hxz : x ≤ z := measureReal_mono Set.inter_subset_right
    have hy1 : y ≤ 1 := measureReal_le_one
    have hz1 : z ≤ 1 := measureReal_le_one
    have hx0 : 0 ≤ x := measureReal_nonneg
    have ly : 0 ≤ -log y := neg_nonneg.2 (log_nonpos (hx0.trans hxy) hy1)
    have lz : 0 ≤ -log z := neg_nonneg.2 (log_nonpos (hx0.trans hxz) hz1)
    rw [← ofReal_measureReal (μ := μ) (s := A ⁻¹' {a} ∩ B ⁻¹' {b}),
      ← ofReal_measureReal (μ := μ) (s := A ⁻¹' {a}), ← ofReal_measureReal (μ := μ) (s := B ⁻¹' {b}),
      ← hx, ← hy, ← hz,
      ← ENNReal.ofReal_add (negMulLog_nonneg hx0 (hxy.trans hy1)) hx0,
      ← ENNReal.ofReal_mul ly, ← ENNReal.ofReal_mul lz, ← ENNReal.ofReal_mul (hx0.trans hxy),
      ← ENNReal.ofReal_add (mul_nonneg ly hx0) (mul_nonneg lz hx0),
      ← ENNReal.ofReal_add (add_nonneg (mul_nonneg ly hx0) (mul_nonneg lz hx0))
        (mul_nonneg (hx0.trans hxy) (hx0.trans hxz))]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases eq_or_lt_of_le hx0 with h0 | h0
    · rw [← h0]; simp only [negMulLog_zero, mul_zero, add_zero, zero_add]
      exact mul_nonneg (hx0.trans hxy) (hx0.trans hxz)
    · have hy0 : 0 < y := h0.trans_le hxy
      have hz0 : 0 < z := h0.trans_le hxz
      have h3 := log_le_sub_one_of_pos (show 0 < y * z / x by positivity)
      rw [log_div (by positivity) h0.ne', log_mul hy0.ne' hz0.ne'] at h3
      have h4 := mul_le_mul_of_nonneg_left h3 h0.le
      have h5 : x * (y * z / x - 1) = y * z - x := by field_simp
      simp only [negMulLog]
      nlinarith
  exact (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).1 key

/-- Entropy of a binary variable. -/
theorem discEntropy_bool {Z : Ω → Bool} (hZ : Measurable Z) :
    discEntropy μ Z = ENNReal.ofReal (binEntropy (μ.real (Z ⁻¹' {true}))) := by
  have h : μ.real (Z ⁻¹' {false}) = 1 - μ.real (Z ⁻¹' {true}) := by
    have h := probReal_add_probReal_compl (μ := μ) (hZ (measurableSet_singleton true))
    have e : (Z ⁻¹' {true})ᶜ = Z ⁻¹' {false} := by ext ω; simp
    rw [e] at h; linarith
  unfold discEntropy
  rw [tsum_fintype, Fintype.sum_bool, h, binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    ← ENNReal.ofReal_add (negMulLog_nonneg_of_prob _)]
  rw [← h]; exact negMulLog_nonneg_of_prob _

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- A constant variable has zero entropy. -/
theorem discEntropy_const (c : S) : discEntropy μ (fun _ : Ω => c) = 0 := by
  classical
  unfold discEntropy
  refine ENNReal.tsum_eq_zero.2 fun s => ?_
  by_cases h : c = s
  · subst h; simp
  · have : (fun _ : Ω => c) ⁻¹' {s} = ∅ := by ext; simp [h]
    simp [this]

end InfoTheory.PaperProofs.CausalRdGaussMarkov
