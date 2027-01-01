import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.RealGaussianDesignConditioning
import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.SmallMagnitudeTails

open MeasureTheory ProbabilityTheory InnerProductSpace Module Submodule Set
open scoped RealInnerProductSpace ENNReal BigOperators

namespace InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse

/-- Fewer than `d` vectors in dimension `d` leave a unit vector in the orthogonal complement. -/
private theorem exists_unit_orthogonal_span {d n : ℕ} (h : n < d)
    (c : Fin n → EuclideanSpace ℝ (Fin d)) :
    let V := span ℝ (range c)
    ∃ v : EuclideanSpace ℝ (Fin d), v ∈ Vᗮ ∧ ‖v‖ = 1 := by
  classical
  intro V
  let : Fintype (range c) := Fintype.ofFinite _
  have hV : finrank ℝ V ≤ n := (finrank_span_le_card (R := ℝ) (range c)).trans (by
    rw [Set.toFinset_card]
    simpa only [Fintype.card_fin] using Fintype.card_range_le c)
  have hs := V.finrank_add_finrank_orthogonal
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by simp
  have : Nontrivial Vᗮ := nontrivial_of_finrank_pos (show 0 < finrank ℝ Vᗮ by omega)
  obtain ⟨x, hx⟩ := exists_ne (0 : Vᗮ)
  have hnorm : ‖(x : EuclideanSpace ℝ (Fin d))‖ ≠ 0 := by
    exact norm_ne_zero_iff.mpr (fun hz => hx (Subtype.ext hz))
  refine ⟨‖(x : EuclideanSpace ℝ (Fin d))‖⁻¹ • (x : EuclideanSpace ℝ (Fin d)),
    Submodule.smul_mem _ _ x.property, ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_cancel₀ hnorm]

/-- A Gaussian column is within distance `ε` of any fixed smaller span with probability at most `ε`. -/
theorem real_gaussian_dist_smaller_span_le {d n : ℕ} (h : n < d)
    (c : Fin n → EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε : 0 ≤ ε) :
    let V := span ℝ (range c)
    stdGaussian (EuclideanSpace ℝ (Fin d)) {x | ‖Vᗮ.starProjection x‖ < ε} ≤ ENNReal.ofReal ε := by
  intro V
  obtain ⟨v, hvV, hv⟩ := exists_unit_orthogonal_span h c
  have hscalar := gaussianReal_centered_smallBall hε
  rw [← stdGaussian_map_real_inner_unit hv, Measure.map_apply (by fun_prop)
    (measurableSet_lt (by fun_prop) measurable_const)] at hscalar
  refine (measure_mono ?_).trans hscalar
  intro x hx
  change ‖Vᗮ.starProjection x‖ < ε at hx
  change |⟪v, x⟫| < ε
  have heq := Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (K := Vᗮ) ⟨v, hvV⟩ x
  change ⟪v, Vᗮ.starProjection x⟫ = ⟪v, x⟫ at heq
  rw [← heq, ← Real.norm_eq_abs]
  exact (norm_inner_le_norm v (Vᗮ.starProjection x)).trans_lt (by simpa [hv] using hx)

private theorem measurable_real_span_residual_sublevel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {n : ℕ} (ε : ℝ) :
    MeasurableSet {q : E × (Fin n → E) | ‖(span ℝ (range q.2))ᗮ.starProjection q.1‖ < ε} := by
  have heq (q : E × (Fin n → E)) :
      gramSchmidt ℝ (Fin.snoc q.2 q.1) (Fin.last n) = (span ℝ (range q.2))ᗮ.starProjection q.1 := by
    have hs : Fin.snoc q.2 q.1 '' Iio (Fin.last n) = range q.2 := by
      ext y
      constructor
      · rintro ⟨i, hi, rfl⟩
        let l : Fin n := ⟨i, hi⟩
        have hl : l.castSucc = i := Fin.ext rfl
        exact ⟨l, by rw [← hl, Fin.snoc_castSucc]⟩
      · rintro ⟨i, rfl⟩
        exact ⟨i.castSucc, by simp, by simp⟩
    rw [gramSchmidt_eq_starProjection_orthogonal, hs, Fin.snoc_last]
  have hsnoc : Measurable (fun p : E × (Fin n → E) => Fin.snoc (α := fun _ => E) p.2 p.1) := by
    apply Measurable.of_eval
    intro i
    refine Fin.lastCases ?_ (fun l => ?_) i
    · simpa only [Fin.snoc_last] using (measurable_fst : Measurable (Prod.fst : E × (Fin n → E) → E))
    · simpa only [Fin.snoc_castSucc, Function.comp_def] using (measurable_pi_apply l).comp
        (measurable_snd : Measurable (Prod.snd : E × (Fin n → E) → (Fin n → E)))
  have hm := ((measurable_gramSchmidt_fin (𝕜 := ℝ) (Fin.last n)).comp hsnoc).norm
  change MeasurableSet {q : E × (Fin n → E) | _}
  simp_rw [← heq]
  exact measurableSet_lt hm measurable_const

/-- Leaving any one independent real Gaussian column out, its distance to the
    others is at least `ε` simultaneously for all columns except with probability `d ε`. -/
theorem real_gaussian_leave_one_out_union_tail {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε) :
    let E := EuclideanSpace ℝ (Fin (n + 1))
    let ρ : Measure (Fin (n + 1) → E) := Measure.pi fun _ => stdGaussian E
    ρ {c | ∃ j, ‖(span ℝ (range (c ∘ j.succAbove)))ᗮ.starProjection (c j)‖ < ε} ≤
      (n + 1 : ℕ) * ENNReal.ofReal ε := by
  intro E ρ
  let μ : Measure E := stdGaussian E
  let τ : Measure (Fin n → E) := Measure.pi fun _ => μ
  let U (j : Fin (n + 1)) := {c : Fin (n + 1) → E |
    ‖(span ℝ (range (c ∘ j.succAbove)))ᗮ.starProjection (c j)‖ < ε}
  have hU (j : Fin (n + 1)) : ρ (U j) ≤ ENNReal.ofReal ε := by
    let σ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => E) j
    let B := {q : E × (Fin n → E) | ‖(span ℝ (range q.2))ᗮ.starProjection q.1‖ < ε}
    have hB : MeasurableSet B := measurable_real_span_residual_sublevel ε
    have hmap : ρ.map σ = μ.prod τ :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) j).map_eq
    change ρ (σ ⁻¹' B) ≤ _
    rw [← Measure.map_apply σ.measurable hB, hmap]
    rw [← Measure.prod_swap, Measure.map_apply measurable_swap hB,
      Measure.prod_apply (measurable_swap hB)]
    calc
      _ ≤ ∫⁻ _, ENNReal.ofReal ε ∂τ := lintegral_mono fun c => real_gaussian_dist_smaller_span_le (by omega) c hε
      _ = _ := by simp
  have hbad : {c | ∃ j, ‖(span ℝ (range (c ∘ j.succAbove)))ᗮ.starProjection (c j)‖ < ε} =
      ⋃ j, U j := by ext c; simp [U]
  rw [hbad]
  refine (measure_iUnion_le U).trans ?_
  refine (tsum_le_tsum hU).trans_eq ?_
  simp [tsum_fintype, nsmul_eq_mul]

/-- If every column has distance at least `ε` from the others, a unit coefficient
    vector has image norm at least `ε / d`. This bound already gives the manuscript's
    `m⁻³` threshold for the submatrix argument with `ε = m⁻²`. -/
theorem real_column_sum_norm_ge_of_leave_one_out {n m : ℕ}
    (c : Fin (n + 1) → EuclideanSpace ℝ (Fin m))
    {ε : ℝ} (hε : 0 ≤ ε)
    (hc : ∀ j, ε ≤ ‖(span ℝ (range (c ∘ j.succAbove)))ᗮ.starProjection (c j)‖)
    (w : EuclideanSpace ℝ (Fin (n + 1))) (hw : ‖w‖ = 1) :
    ε / (n + 1 : ℕ) ≤ ‖∑ j, w j • c j‖ := by
  classical
  let b := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  have hsum : (∑ j, w j • b j) = w := b.sum_repr w
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (n + 1)))
    (fun j => |w j|) Finset.univ_nonempty
  have hnorm : 1 ≤ ((n + 1 : ℕ) : ℝ) * |w j| := by
    calc
      1 = ‖∑ i, w i • b i‖ := by rw [hsum, hw]
      _ ≤ ∑ i, ‖w i • b i‖ := norm_sum_le _ _
      _ = ∑ i, |w i| := by simp [norm_smul, Real.norm_eq_abs, b.orthonormal.norm_eq_one]
      _ ≤ ∑ _i : Fin (n + 1), |w j| := Finset.sum_le_sum (fun i hi => hj i hi)
      _ = _ := by simp [nsmul_eq_mul]
  let V := span ℝ (range (c ∘ j.succAbove))
  have hproj (i : Fin (n + 1)) (hi : i ≠ j) : Vᗮ.starProjection (c i) = 0 := by
    obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hi
    apply Submodule.starProjection_orthogonal_apply_eq_zero
    exact Submodule.subset_span (Set.mem_range_self l)
  have hsingle : Vᗮ.starProjection (∑ i, w i • c i) = w j • Vᗮ.starProjection (c j) := by
    rw [map_sum]
    simp_rw [map_smul]
    refine Finset.sum_eq_single j ?_ (fun hj' => (hj' (Finset.mem_univ j)).elim)
    intro i _ hi
    rw [hproj i hi, smul_zero]
  calc
    ε / (n + 1 : ℕ) = (1 / ((n + 1 : ℕ) : ℝ)) * ε := by ring
    _ ≤ |w j| * ‖Vᗮ.starProjection (c j)‖ := by
      apply mul_le_mul _ (hc j) hε (abs_nonneg _)
      rw [div_le_iff₀ (by positivity)]
      simpa only [mul_comm] using hnorm
    _ = ‖Vᗮ.starProjection (∑ i, w i • c i)‖ := by rw [hsingle, norm_smul, Real.norm_eq_abs]
    _ ≤ _ := Vᗮ.norm_starProjection_apply_le _


/-- Selecting distinct rows from an independent finite array preserves the product law. -/
private theorem map_pi_row_selection {ι κ E : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] (f : κ → ι) (hf : Function.Injective f) :
    (Measure.pi (fun _ : ι => μ)).map (fun r : ι → E => r ∘ f) = Measure.pi (fun _ : κ => μ) := by
  classical
  let ν : Measure (ι → E) := Measure.pi fun _ => μ
  have hind : iIndepFun (fun i (r : ι → E) => r i) ν := iIndepFun_pi fun _ => measurable_id.aemeasurable
  have him := (hind.precomp hf).map_fun_eq_pi_map (fun j => (measurable_pi_apply (f j)).aemeasurable)
  have hcoord (j : κ) : ν.map (fun r => r (f j)) = μ := by
    rw [Measure.pi_map_eval]
    simp only [measure_univ, Finset.prod_const_one, one_smul]
  change ν.map (fun r : ι → E => r ∘ f) = _
  exact him.trans (congrArg Measure.pi (funext hcoord))

/-- The Euclidean norm cannot increase when retaining only distinct coordinates. -/
private theorem real_norm_coordinate_selection_le {n m : ℕ} (f : Fin n → Fin m)
    (hf : Function.Injective f) (y : EuclideanSpace ℝ (Fin m)) :
    ‖WithLp.toLp 2 (fun i => y (f i))‖ ≤ ‖y‖ := by
  classical
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  change (∑ i, y (f i) ^ 2) ≤ ∑ i, y i ^ 2
  calc
    _ = ∑ i ∈ (Finset.univ : Finset (Fin n)).image f, y i ^ 2 :=
      (Finset.sum_image (fun _ _ _ _ he => hf he)).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)

/-- A rectangular Gaussian design with at least as many rows as columns obeys
    the leave-one-out lower bound for all unit vectors outside probability `d ε`. -/
theorem real_gaussian_unit_sensing_lower_tail {n m : ℕ} (hm : n + 1 ≤ m) {ε : ℝ} (hε : 0 ≤ ε) :
    let E := EuclideanSpace ℝ (Fin (n + 1))
    let μ : Measure (Fin m → E) := Measure.pi fun _ => stdGaussian E
    μ {a | ∃ w : E, ‖w‖ = 1 ∧ ‖realSensingMap a w‖ < ε / (n + 1 : ℕ)} ≤
      (n + 1 : ℕ) * ENNReal.ofReal ε := by
  classical
  intro E μ
  let f : Fin (n + 1) → Fin m := Fin.castLE hm
  have hf : Function.Injective f := fun i j h => Fin.ext (congrArg (fun z : Fin m => z.val) h)
  let c (a : Fin m → E) (j : Fin (n + 1)) : E := WithLp.toLp 2 (fun i => a (f i) j)
  let ρ : Measure (Fin (n + 1) → E) := Measure.pi fun _ => stdGaussian E
  let T := {c' : Fin (n + 1) → E | ∃ j,
    ‖(span ℝ (range (c' ∘ j.succAbove)))ᗮ.starProjection (c' j)‖ < ε}
  have hofLp : Measurable (WithLp.ofLp : E → Fin (n + 1) → ℝ) := by dsimp [E]; fun_prop
  have htoLp : Measurable (WithLp.toLp 2 : (Fin (n + 1) → ℝ) → E) := by fun_prop
  have hproj (j : Fin (n + 1)) : Measurable (fun w : E => w j) :=
    (measurable_pi_apply j).comp hofLp
  have hc : Measurable c := Measurable.of_eval fun j => htoLp.comp (Measurable.of_eval fun i =>
    (hproj j).comp (measurable_pi_apply (f i)))
  have hcLaw : μ.map c = ρ := by
    let R (a : Fin m → E) := a ∘ f
    let C (a : Fin (n + 1) → E) (j : Fin (n + 1)) : E := WithLp.toLp 2 (fun i => a i j)
    have hR : Measurable R := Measurable.of_eval fun i => measurable_pi_apply (f i)
    have hC : Measurable C := Measurable.of_eval fun j => htoLp.comp (Measurable.of_eval fun i =>
      (hproj j).comp (measurable_pi_apply i))
    change μ.map (C ∘ R) = _
    rw [← Measure.map_map hC hR, map_pi_row_selection (stdGaussian E) f hf]
    exact map_stdGaussian_rows_columns
  have hsubset : {a | ∃ w : E, ‖w‖ = 1 ∧ ‖realSensingMap a w‖ < ε / (n + 1 : ℕ)} ⊆ c ⁻¹' T := by
    rintro a ⟨w, hw, hbad⟩
    change c a ∈ T
    by_contra hgood
    have hdist (j : Fin (n + 1)) : ε ≤ ‖(span ℝ (range (c a ∘ j.succAbove)))ᗮ.starProjection (c a j)‖ :=
      le_of_not_gt fun hj => hgood ⟨j, hj⟩
    have hsum : (∑ j, w j • c a j) = WithLp.toLp 2 (fun i => realSensingMap a w (f i)) := by
      apply WithLp.ofLp_injective 2
      let D := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n + 1) => ℝ)).toContinuousLinearMap
      change D (∑ j, w j • c a j) = D (WithLp.toLp 2 (fun i => realSensingMap a w (f i)))
      rw [map_sum]
      simp_rw [map_smul]
      funext i
      simp [D, c, realSensingMap, PiLp.inner_apply, RCLike.inner_apply]
    have hnorm := real_column_sum_norm_ge_of_leave_one_out (c a) hε hdist w hw
    rw [hsum] at hnorm
    exact hbad.not_ge (hnorm.trans (real_norm_coordinate_selection_le f hf (realSensingMap a w)))
  have htail := real_gaussian_leave_one_out_union_tail (n := n) hε
  have hpre : μ (c ⁻¹' T) ≤ (n + 1 : ℕ) * ENNReal.ofReal ε := by
    have hT : MeasurableSet T := by
      let U (j : Fin (n + 1)) := {c' : Fin (n + 1) → E |
        ‖(span ℝ (range (c' ∘ j.succAbove)))ᗮ.starProjection (c' j)‖ < ε}
      have hU (j : Fin (n + 1)) : MeasurableSet (U j) := by
        let σ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => E) j
        change MeasurableSet (σ ⁻¹' {q : E × (Fin n → E) |
          ‖(span ℝ (range q.2))ᗮ.starProjection q.1‖ < ε})
        exact σ.measurable (measurable_real_span_residual_sublevel ε)
      have heq : T = ⋃ j, U j := by ext x; simp [T, U]
      rw [heq]
      exact MeasurableSet.iUnion hU
    rw [← Measure.map_apply hc hT, hcLaw]
    exact htail
  exact (measure_mono hsubset).trans hpre

/-- The real typicality condition on the sensing map fails with probability at most `1/m`. -/
theorem real_gaussian_unit_sensing_typical_tail {n m : ℕ} (hm : n + 1 ≤ m) :
    let E := EuclideanSpace ℝ (Fin (n + 1))
    let μ : Measure (Fin m → E) := Measure.pi fun _ => stdGaussian E
    μ {a | ∃ w : E, ‖w‖ = 1 ∧ ‖realSensingMap a w‖ < ((m : ℝ) ^ 3)⁻¹} ≤
      ENNReal.ofReal ((m : ℝ)⁻¹) := by
  intro E μ
  let ε := ((m : ℝ) ^ 2)⁻¹
  have hd : ((n + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hm
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hp : ((m : ℝ) ^ 3)⁻¹ ≤ ε / (n + 1 : ℕ) := by
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ ≤ ((m : ℝ) ^ 3)⁻¹ * m := mul_le_mul_of_nonneg_left hd (by positivity)
      _ = ε := by
        dsimp [ε]
        field_simp [hmR.ne'] <;> ring
  have H := real_gaussian_unit_sensing_lower_tail hm (ε := ε) (by positivity)
  have hsub : {a : Fin m → E | ∃ w : E, ‖w‖ = 1 ∧ ‖realSensingMap a w‖ < ((m : ℝ) ^ 3)⁻¹} ⊆
      {a : Fin m → E | ∃ w : E, ‖w‖ = 1 ∧ ‖realSensingMap a w‖ < ε / (n + 1 : ℕ)} := by
    rintro a ⟨w, hw, hlt⟩
    exact ⟨w, hw, hlt.trans_le hp⟩
  refine ((measure_mono hsub).trans H).trans ?_
  rw [← ENNReal.ofReal_natCast (n + 1), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (m : ℝ) * ε := mul_le_mul_of_nonneg_right hd (by positivity)
    _ = _ := by
      dsimp [ε]
      field_simp [hmR.ne'] <;> ring

end InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse
