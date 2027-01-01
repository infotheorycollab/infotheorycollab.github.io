import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.SmallMagnitudeTails
import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.RealGaussianLeastSingularValue
import Mathlib.Probability.Moments.Basic

open MeasureTheory ProbabilityTheory InnerProductSpace Module Set
open scoped RealInnerProductSpace ENNReal

namespace InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse

/-- Two-sided Chernoff tail of a standard real Gaussian. -/
theorem gaussianReal_centered_largeBall {u : ℝ} (hu : 0 ≤ u) :
    gaussianReal 0 1 {z | u < |z|} ≤ ENNReal.ofReal (2 * Real.exp (-(u ^ 2) / 2)) := by
  let μ := gaussianReal 0 1
  have hpos := measure_ge_le_exp_mul_mgf (μ := μ) (X := id) u hu
    (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) u)
  have hneg := measure_le_le_exp_mul_mgf (μ := μ) (X := id) (-u) (neg_nonpos.mpr hu)
    (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-u))
  rw [mgf_id_gaussianReal] at hpos hneg
  have hright : μ (Ici u) ≤ ENNReal.ofReal (Real.exp (-(u ^ 2) / 2)) := by
    rw [← ofReal_measureReal]
    apply ENNReal.ofReal_le_ofReal
    change μ.real {z | u ≤ id z} ≤ _
    refine hpos.trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    norm_num
    ring
  have hleft : μ (Iic (-u)) ≤ ENNReal.ofReal (Real.exp (-(u ^ 2) / 2)) := by
    rw [← ofReal_measureReal]
    apply ENNReal.ofReal_le_ofReal
    change μ.real {z | id z ≤ -u} ≤ _
    refine hneg.trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    norm_num
    ring
  have hsub : {z : ℝ | u < |z|} ⊆ Iic (-u) ∪ Ici u := by
    intro z hz
    by_contra h
    have h' : -u < z ∧ z < u := by simpa [Set.mem_union, Set.mem_Ici, Set.mem_Iic, not_le] using h
    exact (not_lt_of_ge (abs_lt.mpr h').le) hz
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [two_mul, ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
  exact add_le_add hleft hright

/-- The normalized real reading is a centered Gaussian with scale `‖x‖ / √d`. -/
theorem normalized_gaussian_real_reading_law {d : ℕ} (hd : 1 ≤ d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun a => ⟪a, x⟫ / Real.sqrt d) =
      (gaussianReal 0 1).map (fun z => (‖x‖ / Real.sqrt d) * z) := by
  let E := EuclideanSpace ℝ (Fin d)
  let v := ‖x‖⁻¹ • x
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hdR : 0 < Real.sqrt d := by positivity
  have hv : ‖v‖ = 1 := by
    dsimp only [v]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
  let G (a : E) := ⟪v, a⟫
  let F (t : ℝ) := (‖x‖ / Real.sqrt d) * t
  have hG : Measurable G := by dsimp [G]; fun_prop
  have hF : Measurable F := by dsimp [F]; fun_prop
  have heq : (fun a : E => ⟪a, x⟫ / Real.sqrt d) = F ∘ G := by
    funext a
    change ⟪a, x⟫ / Real.sqrt d = (‖x‖ / Real.sqrt d) * ⟪‖x‖⁻¹ • x, a⟫
    rw [real_inner_smul_left, real_inner_comm x a]
    field_simp
  rw [heq, ← Measure.map_map hF hG, stdGaussian_map_real_inner_unit hv]

/-- The real lower and upper magnitude failures for one row, uniform over the typical signal norms. -/
theorem normalized_gaussian_real_bad_reading {d : ℕ} (hd : 1 ≤ d)
    {x : EuclideanSpace ℝ (Fin d)} (hlo : Real.sqrt d / 2 ≤ ‖x‖) (hhi : ‖x‖ ≤ 2 * Real.sqrt d)
    {ε M : ℝ} (hε : 0 ≤ ε) (hM : 0 ≤ M) :
    stdGaussian (EuclideanSpace ℝ (Fin d)) {a | |⟪a, x⟫ / Real.sqrt d| < ε ∨ M < |⟪a, x⟫ / Real.sqrt d|} ≤
      ENNReal.ofReal (2 * ε) + ENNReal.ofReal (2 * Real.exp (-(M ^ 2) / 8)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let σ := ‖x‖ / Real.sqrt d
  have hdR : 0 < Real.sqrt d := by positivity
  have hσlo : 1 / 2 ≤ σ := by dsimp [σ]; exact (le_div_iff₀ hdR).mpr (by linarith)
  have hσhi : σ ≤ 2 := by dsimp [σ]; exact (div_le_iff₀ hdR).mpr hhi
  have hσ : 0 < σ := lt_of_lt_of_le (by norm_num) hσlo
  have hx : x ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hlo)
  let F (t : ℝ) := σ * t
  let G (a : E) := ⟪a, x⟫ / Real.sqrt d
  have hF : Measurable F := by dsimp [F]; fun_prop
  have hG : Measurable G := by dsimp [G]; fun_prop
  let Q := {t : ℝ | |t| < ε ∨ M < |t|}
  have hAbs : Measurable (fun t : ℝ => |t|) := by simpa only [Real.norm_eq_abs, id_eq] using
    (measurable_id : Measurable (id : ℝ → ℝ)).norm
  have hQ : MeasurableSet Q := (measurableSet_lt hAbs measurable_const).union
    (measurableSet_lt measurable_const hAbs)
  have H := normalized_gaussian_real_reading_law hd hx
  change stdGaussian E (G ⁻¹' Q) ≤ _
  rw [← Measure.map_apply hG hQ, H, Measure.map_apply hF hQ]
  have hsub : F ⁻¹' Q ⊆ {z | |z| < 2 * ε} ∪ {z | M / 2 < |z|} := by
    intro z hz
    change |σ * z| < ε ∨ M < |σ * z| at hz
    rw [abs_mul, abs_of_pos hσ] at hz
    rcases hz with hlo' | hhi'
    · left
      have h := mul_le_mul_of_nonneg_right hσlo (abs_nonneg z)
      change |z| < 2 * ε
      linarith
    · right
      have h := mul_le_mul_of_nonneg_right hσhi (abs_nonneg z)
      change M / 2 < |z|
      linarith
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add
    (gaussianReal_centered_smallBall (by positivity)) ?_))
  have H' := gaussianReal_centered_largeBall (u := M / 2) (by positivity)
  have he : -((M / 2) ^ 2) / 2 = -(M ^ 2) / 8 := by ring
  rw [he] at H'
  exact H'

/-- If both signal-norm bounds hold, a real design has uniformly bounded probability
    of at least one anomalously small or large normalized reading. -/
theorem real_normalized_reading_union_tail {m d : ℕ} (hd : 1 ≤ d)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    {ε M : ℝ} (hε : 0 ≤ ε) (hM : 0 ≤ M) :
    let E := EuclideanSpace ℝ (Fin d)
    let ν : Measure (Fin m → E) := Measure.pi fun _ => stdGaussian E
    let B := {x : E | ¬(Real.sqrt d / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * Real.sqrt d)}
    let S := {p : E × (Fin m → E) | ∃ i : Fin m,
      |⟪p.2 i, p.1⟫ / Real.sqrt d| < ε ∨ M < |⟪p.2 i, p.1⟫ / Real.sqrt d|}
    (μ.prod ν) S ≤ μ B + m * (ENNReal.ofReal (2 * ε) + ENNReal.ofReal (2 * Real.exp (-(M ^ 2) / 8))) := by
  intro E ν B S
  let R := ENNReal.ofReal (2 * ε) + ENNReal.ofReal (2 * Real.exp (-(M ^ 2) / 8))
  have hB : MeasurableSet B := by
    change MeasurableSet {x : E | ¬(Real.sqrt d / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * Real.sqrt d)}
    exact ((measurableSet_le measurable_const measurable_id.norm).inter
      (measurableSet_le measurable_id.norm measurable_const)).compl
  let U (i : Fin m) := {p : E × (Fin m → E) |
    |⟪p.2 i, p.1⟫ / Real.sqrt d| < ε ∨ M < |⟪p.2 i, p.1⟫ / Real.sqrt d|}
  have hU (i : Fin m) : MeasurableSet (U i) := by
    have hinner : Measurable (fun p : E × (Fin m → E) => ⟪p.2 i, p.1⟫) :=
      continuous_inner.measurable2 ((measurable_pi_apply i).comp measurable_snd) measurable_fst
    have h : Measurable (fun p : E × (Fin m → E) => |⟪p.2 i, p.1⟫ / Real.sqrt d|) := by
      simpa only [Real.norm_eq_abs] using (hinner.div_const (Real.sqrt d)).norm
    exact (measurableSet_lt h measurable_const).union (measurableSet_lt measurable_const h)
  have hS : MeasurableSet S := by
    have heq : S = ⋃ i, U i := by ext p; simp [S, U]
    rw [heq]
    exact MeasurableSet.iUnion hU
  have hcond (x : E) (hx : x ∉ B) : ν (Prod.mk x ⁻¹' S) ≤ (m : ℝ≥0∞) * R := by
    have hx' : Real.sqrt d / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * Real.sqrt d := by simpa [B] using hx
    let Q := {a : E | |⟪a, x⟫ / Real.sqrt d| < ε ∨ M < |⟪a, x⟫ / Real.sqrt d|}
    let W (i : Fin m) := (Function.eval i : (Fin m → E) → E) ⁻¹' Q
    have hI : Prod.mk x ⁻¹' S = ⋃ i, W i := by ext a; simp [S, W, Q]
    have hIP : Measurable (fun a : E => ⟪a, x⟫) := by fun_prop
    have hAbs : Measurable (fun a : E => |⟪a, x⟫ / Real.sqrt d|) := by
      simpa only [Real.norm_eq_abs] using (hIP.div_const (Real.sqrt d)).norm
    have hQ : MeasurableSet Q := (measurableSet_lt hAbs measurable_const).union
      (measurableSet_lt measurable_const hAbs)
    have hW (i : Fin m) : ν (W i) ≤ R := by
      change ν ((Function.eval i : (Fin m → E) → E) ⁻¹' Q) ≤ R
      rw [← Measure.map_apply (measurable_pi_apply i) hQ, Measure.pi_map_eval]
      simpa only [measure_univ, Finset.prod_const_one, one_smul] using
        normalized_gaussian_real_bad_reading hd hx'.1 hx'.2 hε hM
    rw [hI]
    refine (measure_iUnion_le W).trans ((tsum_le_tsum hW).trans_eq ?_)
    simp [tsum_fintype, nsmul_eq_mul]
  exact product_event_le_bad_add_conditional μ ν hS hB hcond

/-- A standard real Gaussian signal leaves its typical norm interval with exponentially small probability. -/
theorem real_gaussian_norm_typical_tail {d : ℕ} (hd : 1 ≤ d) :
    let E := EuclideanSpace ℝ (Fin d)
    stdGaussian E {x | ¬(Real.sqrt d / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * Real.sqrt d)} ≤
      ENNReal.ofReal (Real.exp (-(d : ℝ) * (3 / 4 : ℝ)^2 / 4)) +
        ENNReal.ofReal (Real.exp (-(d : ℝ) / 2 * (3 - Real.log 4))) := by
  intro E
  let μ := stdGaussian E
  have hsq := Real.sq_sqrt (show 0 ≤ (d : ℝ) by positivity)
  have hnorm : μ.map (fun x : E => ‖x‖ ^ 2) = gammaMeasure ((d : ℝ) / 2) (1 / 2) := by
    simpa [E, μ] using stdGaussian_map_norm_sq (E := E) (by simpa [E] using hd)
  have hlo₀ := chiSq_lower_tail_cramer hd (t := 3 / 4) (by norm_num) (by norm_num)
  have hlo := hlo₀.1.trans (ENNReal.ofReal_le_ofReal hlo₀.2)
  have hhi := chiSq_upper_tail_le hd (t := 3) (by norm_num)
  rw [← hnorm, Measure.map_apply (by fun_prop) measurableSet_Iic] at hlo
  rw [← hnorm, Measure.map_apply (by fun_prop) measurableSet_Ici] at hhi
  have hsub : {x : E | ¬(Real.sqrt d / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * Real.sqrt d)} ⊆
      ((fun x : E => ‖x‖ ^ 2) ⁻¹' Iic ((1 - 3 / 4 : ℝ) * d)) ∪
      ((fun x : E => ‖x‖ ^ 2) ⁻¹' Ici ((1 + 3 : ℝ) * d)) := by
    intro x hx
    have hx' : ‖x‖ < Real.sqrt d / 2 ∨ 2 * Real.sqrt d < ‖x‖ := by
      change ¬ (Real.sqrt d / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * Real.sqrt d) at hx
      by_cases h : Real.sqrt d / 2 ≤ ‖x‖
      · exact Or.inr (lt_of_not_ge (fun h' => hx ⟨h, h'⟩))
      · exact Or.inl (lt_of_not_ge h)
    rcases hx' with hlo' | hhi'
    · left
      have h := (sq_lt_sq₀ (norm_nonneg x) (by positivity)).mpr hlo'
      rw [div_pow, hsq] at h
      change ‖x‖ ^ 2 ≤ (1 - 3 / 4 : ℝ) * d
      linarith
    · right
      have h := (sq_lt_sq₀ (by positivity) (norm_nonneg x)).mpr hhi'
      rw [mul_pow, hsq] at h
      change (1 + 3 : ℝ) * d ≤ ‖x‖ ^ 2
      linarith
  have hloE : -((d : ℝ) * (3 / 4 : ℝ)^2 / 4) = -(d : ℝ) * (3 / 4 : ℝ)^2 / 4 := by ring
  rw [hloE] at hlo
  have h4 : (1 + 3 : ℝ) = 4 := by norm_num
  rw [h4] at hhi
  have hhi' : μ ((fun x : E => ‖x‖ ^ 2) ⁻¹' Ici ((1 + 3 : ℝ) * d)) ≤
      ENNReal.ofReal (Real.exp (-(d : ℝ) / 2 * (3 - Real.log 4))) := by
    simpa only [h4, neg_div] using hhi
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add hlo hhi'))

/-- The observation-measurable event used in the real recovery proof has an explicit failure bound. -/
theorem real_typical_signal_and_reading_tail {m d : ℕ} (hd : 1 ≤ d) {ε M : ℝ}
    (hε : 0 ≤ ε) (hM : 0 ≤ M) :
    let E := EuclideanSpace ℝ (Fin d)
    let μ := stdGaussian E
    let ν : Measure (Fin m → E) := Measure.pi fun _ => stdGaussian E
    let B := {x : E | ¬(Real.sqrt d / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * Real.sqrt d)}
    let S := {p : E × (Fin m → E) | ∃ i : Fin m,
      |⟪p.2 i, p.1⟫ / Real.sqrt d| < ε ∨ M < |⟪p.2 i, p.1⟫ / Real.sqrt d|}
    (μ.prod ν) (Prod.fst ⁻¹' B ∪ S) ≤
      2 * (ENNReal.ofReal (Real.exp (-(d : ℝ) * (3 / 4 : ℝ)^2 / 4)) +
        ENNReal.ofReal (Real.exp (-(d : ℝ) / 2 * (3 - Real.log 4)))) +
      m * (ENNReal.ofReal (2 * ε) + ENNReal.ofReal (2 * Real.exp (-(M ^ 2) / 8))) := by
  intro E μ ν B S
  have hB : MeasurableSet B := by
    change MeasurableSet {x : E | ¬(Real.sqrt d / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * Real.sqrt d)}
    exact ((measurableSet_le measurable_const measurable_id.norm).inter
      (measurableSet_le measurable_id.norm measurable_const)).compl
  have hfst : (μ.prod ν) ((Prod.fst : E × (Fin m → E) → E) ⁻¹' B) = μ B := by
    rw [← Measure.map_apply measurable_fst hB, Measure.map_fst_prod, measure_univ, one_smul]
  have H := real_normalized_reading_union_tail (m := m) hd μ hε hM
  have hnorm := real_gaussian_norm_typical_tail hd
  refine (measure_union_le _ _).trans ?_
  rw [hfst, two_mul, add_assoc]
  exact add_le_add hnorm (H.trans (add_le_add_left hnorm _))

/-- Every coordinate of the isotropic standard real Gaussian has the standard one-dimensional law. -/
theorem stdGaussian_real_map_coordinate {d : ℕ} (j : Fin d) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun x => x j) = gaussianReal 0 1 := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have h := stdGaussian_map_real_inner_unit (v := b j) (b.orthonormal.norm_eq_one j)
  simpa only [b, EuclideanSpace.basisFun_inner] using h

/-- Entrywise upper-tail estimate for a rectangular real Gaussian sensing matrix. -/
theorem real_gaussian_entry_max_tail {m d : ℕ} {M : ℝ} (hM : 0 ≤ M) :
    let E := EuclideanSpace ℝ (Fin d)
    let ν : Measure (Fin m → E) := Measure.pi fun _ => stdGaussian E
    ν {a | ∃ (i : Fin m) (j : Fin d), M < |a i j|} ≤
      (m : ℝ≥0∞) * d * ENNReal.ofReal (2 * Real.exp (-(M ^ 2) / 2)) := by
  intro E ν
  let Q := {z : ℝ | M < |z|}
  let U (ij : Fin m × Fin d) := {a : Fin m → E | M < |a ij.1 ij.2|}
  let R := ENNReal.ofReal (2 * Real.exp (-(M ^ 2) / 2))
  have hAbs : Measurable (fun z : ℝ => |z|) := by simpa only [Real.norm_eq_abs, id_eq] using
    (measurable_id : Measurable (id : ℝ → ℝ)).norm
  have hQ : MeasurableSet Q := measurableSet_lt measurable_const hAbs
  have hU (ij : Fin m × Fin d) : ν (U ij) ≤ R := by
    let f (x : E) := x ij.2
    have hf : Measurable f := by dsimp [f, E]; fun_prop
    have heval : Measurable (Function.eval ij.1 : (Fin m → E) → E) := measurable_pi_apply _
    change ν ((f ∘ Function.eval ij.1) ⁻¹' Q) ≤ _
    rw [← Measure.map_apply (hf.comp heval) hQ, ← Measure.map_map hf heval, Measure.pi_map_eval]
    simp only [measure_univ, Finset.prod_const_one, one_smul]
    have hLaw : (stdGaussian E).map f = gaussianReal 0 1 := stdGaussian_real_map_coordinate ij.2
    rw [hLaw]
    exact gaussianReal_centered_largeBall hM
  have hset : {a : Fin m → E | ∃ (i : Fin m) (j : Fin d), M < |a i j|} = ⋃ ij, U ij := by
    ext a
    simp [U, Prod.exists]
  rw [hset]
  refine (measure_iUnion_le U).trans ((tsum_le_tsum hU).trans_eq ?_)
  simp [tsum_fintype, nsmul_eq_mul, R]

/-- The real typicality event has an explicit finite-dimensional failure estimate. -/
theorem real_gaussian_typicality_finite_bound {n m : ℕ} (hm : n + 1 ≤ m) :
    let d := n + 1
    let E := EuclideanSpace ℝ (Fin d)
    let μ := stdGaussian E
    let ν : Measure (Fin m → E) := Measure.pi fun _ => stdGaussian E
    let ε := ((m : ℝ)^2)⁻¹
    let B₀ := {x : E | ¬(Real.sqrt d / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * Real.sqrt d)}
    let S := {p : E × (Fin m → E) | ∃ i : Fin m,
      |⟪p.2 i, p.1⟫ / Real.sqrt d| < ε ∨ (m : ℝ) < |⟪p.2 i, p.1⟫ / Real.sqrt d|}
    let B₁ := {a : Fin m → E | ∃ (i : Fin m) (j : Fin d), (m : ℝ) < |a i j|}
    let B₂ := {a : Fin m → E | ∃ w : E, ‖w‖ = 1 ∧ ‖realSensingMap a w‖ < ((m : ℝ)^3)⁻¹}
    (μ.prod ν) ((Prod.fst ⁻¹' B₀ ∪ S) ∪ (Prod.snd ⁻¹' (B₁ ∪ B₂))) ≤
      (2 * (ENNReal.ofReal (Real.exp (-(d : ℝ) * (3 / 4 : ℝ)^2 / 4)) +
        ENNReal.ofReal (Real.exp (-(d : ℝ) / 2 * (3 - Real.log 4)))) +
          m * (ENNReal.ofReal (2 * ε) + ENNReal.ofReal (2 * Real.exp (-((m : ℝ) ^ 2) / 8)))) +
      ((m : ℝ≥0∞) * d * ENNReal.ofReal (2 * Real.exp (-((m : ℝ) ^ 2) / 2)) +
        ENNReal.ofReal ((m : ℝ)⁻¹)) := by
  intro d E μ ν ε B₀ S B₁ B₂
  have hd : 1 ≤ d := by dsimp [d]; omega
  have H₀ := real_typical_signal_and_reading_tail (m := m) hd (ε := ε) (M := m) (by positivity) (by positivity)
  have H₁ := real_gaussian_entry_max_tail (m := m) (d := d) (M := m) (by positivity)
  have H₂ := real_gaussian_unit_sensing_typical_tail hm
  have hsnd : (μ.prod ν) ((Prod.snd : E × (Fin m → E) → (Fin m → E)) ⁻¹' (B₁ ∪ B₂)) = ν (B₁ ∪ B₂) := by
    rw [← Set.univ_prod, Measure.prod_prod, measure_univ, one_mul]
  refine (measure_union_le _ _).trans ?_
  rw [hsnd]
  exact add_le_add H₀ ((measure_union_le _ _).trans (add_le_add H₁ H₂))

private theorem mul_exp_neg_le_one (r : ℝ) : r * Real.exp (-r) ≤ 1 := by
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos r)]
  linarith [Real.add_one_le_exp r]

/-- Explicit arithmetic converting the finite typicality estimate to an `O(1/m)` bound. -/
theorem real_typicality_rate_arithmetic {d m : ℝ} (hd : 0 < d) (hm : 1 ≤ m)
    (h₁ : d ≤ m) (h₂ : m ≤ 2 * d) :
    2 * (Real.exp (-d * (3 / 4 : ℝ)^2 / 4) + Real.exp (-d / 2 * (3 - Real.log 4))) +
      m * (2 * (m ^ 2)⁻¹ + 2 * Real.exp (-(m ^ 2) / 8)) +
      (m * d * (2 * Real.exp (-(m ^ 2) / 2)) + m⁻¹) ≤ 100 / m := by
  let L := Real.exp (-d * (3 / 4 : ℝ)^2 / 4)
  let U := Real.exp (-d / 2 * (3 - Real.log 4))
  let G := Real.exp (-(m ^ 2) / 8)
  let A := Real.exp (-(m ^ 2) / 2)
  have hm' : 0 < m := lt_of_lt_of_le zero_lt_one hm
  have hlog : Real.log 4 < 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_lt_sub_one_of_pos (by norm_num : 0 < (2 : ℝ)) (by norm_num)]
  have hL : d * L ≤ 8 := by
    have h := mul_exp_neg_le_one (d * (3 / 4 : ℝ)^2 / 4)
    rw [show -(d * (3 / 4 : ℝ)^2 / 4) = -d * (3 / 4 : ℝ)^2 / 4 by ring] at h
    change (d * (3 / 4 : ℝ)^2 / 4) * L ≤ 1 at h
    nlinarith
  have hU : d * U ≤ 2 := by
    let k := (3 - Real.log 4) / 2
    have hk : 1 / 2 ≤ k := by dsimp [k]; linarith
    have he : -(k * d) = -d / 2 * (3 - Real.log 4) := by dsimp [k]; ring
    have h := mul_exp_neg_le_one (k * d)
    rw [he, mul_assoc] at h
    change k * (d * U) ≤ 1 at h
    have h' := (mul_le_mul_of_nonneg_right hk (by dsimp [U]; positivity : 0 ≤ d * U)).trans h
    linarith
  have hLm : m * L ≤ 16 := by
    have h := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ L by dsimp [L]; positivity)
    linarith
  have hUm : m * U ≤ 4 := by
    have h := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ U by dsimp [U]; positivity)
    linarith
  have hG : m ^ 2 * G ≤ 8 := by
    have h := mul_exp_neg_le_one (m ^ 2 / 8)
    rw [show -(m ^ 2 / 8) = -(m ^ 2) / 8 by ring] at h
    change m ^ 2 / 8 * G ≤ 1 at h
    linarith
  let P := Real.exp (-(m ^ 2) / 4)
  have hP : m ^ 2 * P ≤ 4 := by
    have h := mul_exp_neg_le_one (m ^ 2 / 4)
    rw [show -(m ^ 2 / 4) = -(m ^ 2) / 4 by ring] at h
    change m ^ 2 / 4 * P ≤ 1 at h
    linarith
  have hAP : P ^ 2 = A := by
    dsimp [P, A]
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hA : m ^ 4 * A ≤ 16 := by
    have h := (sq_le_sq₀ (by dsimp [P]; positivity : 0 ≤ m ^ 2 * P) (by norm_num : (0 : ℝ) ≤ 4)).mpr hP
    rw [mul_pow, hAP] at h
    convert h using 1 <;> ring
  have hA' : m ^ 2 * d * A ≤ 16 := by
    have hm₂ : m ≤ m ^ 2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hm) (zero_le_one.trans hm)]
    calc
      _ ≤ (m ^ 2 * (m ^ 2)) * A :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h₁.trans hm₂) (sq_nonneg m))
          (by dsimp [A]; positivity)
      _ = m ^ 4 * A := by ring
      _ ≤ _ := hA
  have hInv : m ^ 2 * (m ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  have hInv' : m * m⁻¹ = 1 := mul_inv_cancel₀ hm'.ne'
  change 2 * (L + U) + m * (2 * (m ^ 2)⁻¹ + 2 * G) + (m * d * (2 * A) + m⁻¹) ≤ 100 / m
  apply (le_div_iff₀ hm').mpr
  calc
    _ = 2 * (m * L + m * U) + 2 * (m ^ 2 * (m ^ 2)⁻¹ + m ^ 2 * G) +
      (2 * (m ^ 2 * d * A) + m * m⁻¹) := by ring
    _ ≤ 100 := by rw [hInv,hInv']; linarith

/-- The real typicality failure probability is `O(1/m)` over the manuscript's measurement range. -/
theorem real_gaussian_typicality_tail {n m : ℕ} (hm : n + 1 ≤ m) (hm₂ : m ≤ 2 * (n + 1)) :
    let d := n + 1
    let E := EuclideanSpace ℝ (Fin d)
    let μ := stdGaussian E
    let ν : Measure (Fin m → E) := Measure.pi fun _ => stdGaussian E
    let ε := ((m : ℝ)^2)⁻¹
    let B₀ := {x : E | ¬(Real.sqrt d / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * Real.sqrt d)}
    let S := {p : E × (Fin m → E) | ∃ i : Fin m,
      |⟪p.2 i, p.1⟫ / Real.sqrt d| < ε ∨ (m : ℝ) < |⟪p.2 i, p.1⟫ / Real.sqrt d|}
    let B₁ := {a : Fin m → E | ∃ (i : Fin m) (j : Fin d), (m : ℝ) < |a i j|}
    let B₂ := {a : Fin m → E | ∃ w : E, ‖w‖ = 1 ∧ ‖realSensingMap a w‖ < ((m : ℝ)^3)⁻¹}
    (μ.prod ν) ((Prod.fst ⁻¹' B₀ ∪ S) ∪ (Prod.snd ⁻¹' (B₁ ∪ B₂))) ≤
      ENNReal.ofReal (100 / (m : ℝ)) := by
  intro d E μ ν ε B₀ S B₁ B₂
  have hd : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by dsimp [d]; omega)
  have hm₀ : 1 ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have hdm : (d : ℝ) ≤ m := by exact_mod_cast hm
  have hmd : (m : ℝ) ≤ 2 * d := by exact_mod_cast hm₂
  have h := ENNReal.ofReal_le_ofReal (real_typicality_rate_arithmetic hd hm₀ hdm hmd)
  refine (real_gaussian_typicality_finite_bound hm).trans ?_
  simpa (disch := positivity) only [ENNReal.ofReal_add, ENNReal.ofReal_mul, ENNReal.ofReal_ofNat,
    ENNReal.ofReal_natCast] using h

end InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse
