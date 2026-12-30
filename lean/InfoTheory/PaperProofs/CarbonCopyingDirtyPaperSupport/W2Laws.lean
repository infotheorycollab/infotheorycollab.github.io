import InfoTheory.PaperProofs.CarbonCopyingDirtyPaperSupport.Thm1Laws

/-!
# Block laws for the weighted-genie converse (Theorem 2(2)–(3))

Two receivers, state covariance `cov2 Q₁ Q₂ β` (equation (state-cov)).

* `state_law2`: if `G₀ ~ N(0, σ_G²)` and `W ~ N(0, q_m)` are independent i.i.d. blocks, then
  `S₁ = a G₀ + W`, `S₂ = (1 - κa) G₀ - κ W` is the state block, provided the three covariance
  identities of Lemma 4(1) hold;
* `lin2_vG`: `c₀ A + c₁ B ~ N(0, c₀² u₀ + c₁² u₁)` for independent i.i.d. Gaussian blocks;
* `refW_law`: the reference `N(0, u) ⊗ N(0, κu)` of `(V₁, V₂)` maps under
  `(V₁, V₂) ↦ (κV₁ + V₂, V₁ - V₂)` to the product `N(0, κ(1+κ)u) ⊗ N(0, (1+κ)u)`;
* `integral_sq_add_gauss`: `E‖F + γ Y‖² = E‖F‖² + γ² n u` for `Y ~ N(0, u I)` independent of `F`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix

noncomputable section

namespace InfoTheory.PaperProofs.CarbonCopyingDirtyPaper

open InfoTheory.PaperProofs.MimoIcConstantDof (vectorGaussian)

/-- The two-receiver state covariance of equation (state-cov). -/
def cov2 (Q1 Q2 β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Q1, β * Real.sqrt (Q1 * Q2); β * Real.sqrt (Q1 * Q2), Q2]

theorem cov2_quad (Q1 Q2 β : ℝ) (t : Fin 2 → ℝ) :
    t ⬝ᵥ cov2 Q1 Q2 β *ᵥ t =
      Q1 * t 0 ^ 2 + 2 * (β * Real.sqrt (Q1 * Q2)) * t 0 * t 1 + Q2 * t 1 ^ 2 := by
  simp only [cov2, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one, Matrix.head_cons]
  ring

/-- The quadratic form of the latent state map. -/
theorem state_quad {Q1 Q2 β : ℝ} {σ qm a κ : ℝ} (h1 : a ^ 2 * σ + qm = Q1)
    (h12 : a * (1 - κ * a) * σ - κ * qm = β * Real.sqrt (Q1 * Q2))
    (h2 : (1 - κ * a) ^ 2 * σ + κ ^ 2 * qm = Q2) (t : Fin 2 → ℝ) :
    σ * (a * t 0 + (1 - κ * a) * t 1) ^ 2 + qm * (t 0 - κ * t 1) ^ 2 =
      t ⬝ᵥ cov2 Q1 Q2 β *ᵥ t := by
  rw [cov2_quad, ← h12, ← h1, ← h2]
  ring

theorem cov2_posSemidef {Q1 Q2 β : ℝ} {σ qm a κ : ℝ} (hσ : 0 ≤ σ) (hqm : 0 ≤ qm)
    (h1 : a ^ 2 * σ + qm = Q1) (h12 : a * (1 - κ * a) * σ - κ * qm = β * Real.sqrt (Q1 * Q2))
    (h2 : (1 - κ * a) ^ 2 * σ + κ ^ 2 * qm = Q2) : (cov2 Q1 Q2 β).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ (fun x => ?_)
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [cov2]
  · simp only [star_trivial]
    rw [← state_quad h1 h12 h2]
    positivity

/-- Pairs of independent blocks as a product over `Fin 2`. -/
theorem pair_pi {X : Type*} [MeasurableSpace X] (μ0 μ1 : Measure X) [IsProbabilityMeasure μ0]
    [IsProbabilityMeasure μ1] :
    (μ0.prod μ1).map (fun p => (![p.1, p.2] : Fin 2 → X)) = Measure.pi ![μ0, μ1] := by
  have : ∀ i, IsProbabilityMeasure (![μ0, μ1] i) := by
    intro i; fin_cases i
    · simpa using (inferInstance : IsProbabilityMeasure μ0)
    · simpa using (inferInstance : IsProbabilityMeasure μ1)
  have h := (measurePreserving_piFinTwo (α := fun _ => X) ![μ0, μ1]).map_eq
  have e0 : (![μ0, μ1] : Fin 2 → Measure X) 0 = μ0 := rfl
  have e1 : (![μ0, μ1] : Fin 2 → Measure X) 1 = μ1 := rfl
  rw [e0, e1] at h
  have hm : Measurable (fun p : X × X => (![p.1, p.2] : Fin 2 → X)) := by
    refine measurable_pi_iff.mpr (fun j => ?_)
    fin_cases j
    · exact measurable_fst
    · exact measurable_snd
  rw [← h, Measure.map_map hm (MeasurableEquiv.measurable _)]
  have hid : ((fun p : X × X => (![p.1, p.2] : Fin 2 → X)) ∘
      (MeasurableEquiv.piFinTwo fun _ => X)) = id := by
    funext V j
    fin_cases j <;> rfl
  rw [hid, Measure.map_id]

theorem pi_vG_two {n : ℕ} (u0 u1 : ℝ≥0) :
    Measure.pi ![vectorGaussian (0 : Fin n → ℝ) u0, vectorGaussian 0 u1] =
      Measure.pi fun j : Fin 2 => Measure.pi fun _ : Fin n => gaussianReal 0 (![u0, u1] j) := by
  congr 1
  funext j
  fin_cases j <;> rfl

/-- Linear combinations of two independent Gaussian blocks. -/
theorem lin2_vG {n : ℕ} (u0 u1 w : ℝ≥0) (c0 c1 : ℝ)
    (hw : (w : ℝ) = u0 * c0 ^ 2 + u1 * c1 ^ 2) :
    ((vectorGaussian (0 : Fin n → ℝ) u0).prod (vectorGaussian 0 u1)).map
        (fun p => c0 • p.1 + c1 • p.2) = vectorGaussian 0 w := by
  have hL : Measurable (fun x : Fin 2 → ℝ => ∑ j, x j * ![c0, c1] j) := by fun_prop
  have hm : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => (![p.1, p.2] : Fin 2 → _)) := by
    refine measurable_pi_iff.mpr (fun j => ?_)
    fin_cases j
    · exact measurable_fst
    · exact measurable_snd
  have hcomp : (fun p : (Fin n → ℝ) × (Fin n → ℝ) => c0 • p.1 + c1 • p.2) =
      (fun V (i : Fin n) => (fun x : Fin 2 → ℝ => ∑ j, x j * ![c0, c1] j) (fun j => V j i)) ∘
        (fun p : (Fin n → ℝ) × (Fin n → ℝ) => (![p.1, p.2] : Fin 2 → _)) := by
    funext p i
    simp [Fin.sum_univ_two] <;> ring
  have hblk : Measurable (fun (V : Fin 2 → Fin n → ℝ) (i : Fin n) =>
      (fun x : Fin 2 → ℝ => ∑ j, x j * ![c0, c1] j) (fun j => V j i)) := by fun_prop
  rw [hcomp, ← Measure.map_map hblk hm, pair_pi, pi_vG_two,
    block_letter (fun j => gaussianReal 0 (![u0, u1] j)) _ hL,
    pi_lin_eq_gaussianReal (fun j => ![u0, u1] j) (fun j => ![c0, c1] j) w
      (by rw [hw, Fin.sum_univ_two]; rfl), vG_def]

/-- **State law** for the weighted genie. -/
theorem state_law2 {n : ℕ} {Q1 Q2 β : ℝ} (σ qm : ℝ≥0) (a κ : ℝ) (h1 : a ^ 2 * σ + qm = Q1)
    (h12 : a * (1 - κ * a) * σ - κ * qm = β * Real.sqrt (Q1 * Q2))
    (h2 : (1 - κ * a) ^ 2 * σ + κ ^ 2 * qm = Q2) :
    ((vectorGaussian (0 : Fin n → ℝ) σ).prod (vectorGaussian 0 qm)).map
        (fun p => (![a • p.1 + p.2, (1 - κ * a) • p.1 - κ • p.2] : Fin 2 → Fin n → ℝ)) =
      stateBlock n (cov2 Q1 Q2 β) := by
  have hS := cov2_posSemidef σ.2 qm.2 h1 h12 h2
  set B : Fin 2 → Fin 2 → ℝ := ![![a, 1 - κ * a], ![1, -κ]] with hB
  have hq : ∀ t : Fin 2 → ℝ, ∑ j, ((![σ, qm] j : ℝ≥0) : ℝ) * (∑ k, B j k * t k) ^ 2 =
      t ⬝ᵥ cov2 Q1 Q2 β *ᵥ t := by
    intro t
    rw [← state_quad h1 h12 h2]
    simp only [hB, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons]
    ring
  have hL : Measurable (fun (x : Fin 2 → ℝ) (k : Fin 2) => ∑ j, x j * B j k) := by fun_prop
  have hm : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => (![p.1, p.2] : Fin 2 → _)) := by
    refine measurable_pi_iff.mpr (fun j => ?_)
    fin_cases j
    · exact measurable_fst
    · exact measurable_snd
  have hcomp : (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      (![a • p.1 + p.2, (1 - κ * a) • p.1 - κ • p.2] : Fin 2 → Fin n → ℝ)) =
      ((fun (s : Fin n → Fin 2 → ℝ) k i => s i k) ∘
        (fun V (i : Fin n) => (fun (x : Fin 2 → ℝ) (k : Fin 2) => ∑ j, x j * B j k)
          (fun j => V j i))) ∘
        (fun p : (Fin n → ℝ) × (Fin n → ℝ) => (![p.1, p.2] : Fin 2 → _)) := by
    funext p k i
    fin_cases k <;> simp [hB, Fin.sum_univ_two] <;> ring
  have hblk : Measurable (fun (V : Fin 2 → Fin n → ℝ) (i : Fin n) =>
      (fun (x : Fin 2 → ℝ) (k : Fin 2) => ∑ j, x j * B j k) (fun j => V j i)) := by fun_prop
  have hlin := pi_lin_eq_mvG (fun j => ![σ, qm] j) B hS hq
  rw [hcomp, ← Measure.map_map (measurable_swapKI.comp hblk) hm, pair_pi, pi_vG_two,
    ← Measure.map_map measurable_swapKI hblk,
    block_letter (fun j => gaussianReal 0 (![σ, qm] j)) _ hL, hlin]
  rfl

/-- The weighted output map `(V₁, V₂) ↦ (κV₁ + V₂, V₁ - V₂)`. -/
def Tw {n : ℕ} (κ : ℝ) (V : Fin 2 → Fin n → ℝ) : (Fin n → ℝ) × (Fin n → ℝ) :=
  (κ • V 0 + V 1, V 0 - V 1)

/-- Its inverse. -/
def Twinv {n : ℕ} (κ : ℝ) (p : (Fin n → ℝ) × (Fin n → ℝ)) : Fin 2 → Fin n → ℝ :=
  ![(1 / (1 + κ)) • (p.1 + p.2), (1 / (1 + κ)) • (p.1 - κ • p.2)]

theorem measurable_Tw {n : ℕ} (κ : ℝ) : Measurable (Tw (n := n) κ) := by
  unfold Tw; fun_prop

theorem measurable_Twinv {n : ℕ} (κ : ℝ) : Measurable (Twinv (n := n) κ) := by
  refine measurable_pi_iff.mpr (fun j => ?_)
  fin_cases j
  · show Measurable fun p : (Fin n → ℝ) × (Fin n → ℝ) => (1 / (1 + κ)) • (p.1 + p.2)
    fun_prop
  · show Measurable fun p : (Fin n → ℝ) × (Fin n → ℝ) => (1 / (1 + κ)) • (p.1 - κ • p.2)
    fun_prop

theorem Twinv_Tw {n : ℕ} {κ : ℝ} (hκ : 0 < κ) : Twinv (n := n) κ ∘ Tw κ = id := by
  have h1 : (1 + κ) ≠ 0 := by positivity
  funext V j i
  fin_cases j
  · simp [Twinv, Tw]
    field_simp
    ring
  · simp [Twinv, Tw]
    field_simp
    ring

/-- **Reference law** under the weighted map. -/
theorem refW_law {n : ℕ} {κ : ℝ} (hκ : 0 < κ) (u : ℝ≥0) :
    (Measure.pi ![vectorGaussian (0 : Fin n → ℝ) u,
        vectorGaussian 0 (κ.toNNReal * u)]).map (Tw κ) =
      (vectorGaussian (0 : Fin n → ℝ) ((κ * (1 + κ)).toNNReal * u)).prod
        (vectorGaussian 0 ((1 + κ).toNNReal * u)) := by
  set B : Fin 2 → Fin 2 → ℝ := ![![κ, 1], ![1, -1]] with hB
  set v : Fin 2 → ℝ≥0 := ![u, κ.toNNReal * u] with hv
  set w : Fin 2 → ℝ≥0 := ![(κ * (1 + κ)).toNNReal * u, (1 + κ).toNNReal * u] with hw
  have hκ1 : (0 : ℝ) ≤ 1 + κ := by linarith
  have hκκ : (0 : ℝ) ≤ κ * (1 + κ) := by positivity
  have hletter : (Measure.pi fun j => gaussianReal 0 (v j)).map
      (fun (x : Fin 2 → ℝ) (k : Fin 2) => ∑ j, x j * B j k) =
      Measure.pi fun k => gaussianReal 0 (w k) := by
    have h := pi_lin_eq_of_quad v B w (fun j' k => if j' = k then (1 : ℝ) else 0) (fun t => by
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      simp [hB, hv, hw, Fin.sum_univ_two, max_eq_left hκ.le, max_eq_left hκ1,
        max_eq_left hκκ] <;> ring)
    have hid : (fun (x : Fin 2 → ℝ) (k : Fin 2) =>
        ∑ j', x j' * (if j' = k then (1 : ℝ) else 0)) = id := by
      funext x k; simp
    beta_reduce at h
    rw [hid, Measure.map_id] at h
    exact h
  have hL : Measurable (fun (x : Fin 2 → ℝ) (k : Fin 2) => ∑ j, x j * B j k) := by fun_prop
  have hpiv : Measure.pi ![vectorGaussian (0 : Fin n → ℝ) u, vectorGaussian 0 (κ.toNNReal * u)] =
      Measure.pi fun j : Fin 2 => Measure.pi fun _ : Fin n => gaussianReal 0 (v j) :=
    pi_vG_two _ _
  have hlin : (Measure.pi ![vectorGaussian (0 : Fin n → ℝ) u,
      vectorGaussian 0 (κ.toNNReal * u)]).map
        (fun (V : Fin 2 → Fin n → ℝ) k i => ∑ j, V j i * B j k) =
      Measure.pi fun k : Fin 2 => Measure.pi fun _ : Fin n => gaussianReal 0 (w k) := by
    have hcomp : (fun (V : Fin 2 → Fin n → ℝ) k i => ∑ j, V j i * B j k) =
        (fun (s : Fin n → Fin 2 → ℝ) k i => s i k) ∘
          (fun V (i : Fin n) => (fun (x : Fin 2 → ℝ) (k : Fin 2) => ∑ j, x j * B j k)
            (fun j => V j i)) := rfl
    rw [hpiv, hcomp, ← Measure.map_map measurable_swapKI (by fun_prop),
      block_letter (fun j => gaussianReal 0 (v j)) _ hL, hletter,
      pi_pi_swap (fun (_ : Fin n) (k : Fin 2) => gaussianReal 0 (w k))]
  have hpf : (fun W : Fin 2 → Fin n → ℝ => (W 0, W 1)) =
      ⇑(MeasurableEquiv.piFinTwo fun _ : Fin 2 => Fin n → ℝ) := rfl
  have hsplit : Tw (n := n) κ = (fun W : Fin 2 → Fin n → ℝ => (W 0, W 1)) ∘
      (fun (V : Fin 2 → Fin n → ℝ) k i => ∑ j, V j i * B j k) := by
    funext V
    refine Prod.ext ?_ ?_ <;> funext i <;> simp [Tw, hB, Fin.sum_univ_two] <;> ring
  have hw2 : Measure.pi (fun k : Fin 2 => Measure.pi fun _ : Fin n => gaussianReal 0 (w k)) =
      Measure.pi ![vectorGaussian (0 : Fin n → ℝ) ((κ * (1 + κ)).toNNReal * u),
        vectorGaussian 0 ((1 + κ).toNNReal * u)] := (pi_vG_two _ _).symm
  have hsf : ∀ i : Fin 2, SigmaFinite (![vectorGaussian (0 : Fin n → ℝ)
      ((κ * (1 + κ)).toNNReal * u), vectorGaussian 0 ((1 + κ).toNNReal * u)] i) := by
    intro i
    fin_cases i
    · exact (inferInstance : SigmaFinite (vectorGaussian (0 : Fin n → ℝ) _))
    · exact (inferInstance : SigmaFinite (vectorGaussian (0 : Fin n → ℝ) _))
  rw [hsplit, ← Measure.map_map (by fun_prop) (by fun_prop), hlin, hw2, hpf,
    (measurePreserving_piFinTwo (α := fun _ => Fin n → ℝ) _).map_eq]
  try rfl

/-- Coordinate moments of an i.i.d. Gaussian block. -/
theorem vG_coord {n : ℕ} (u : ℝ≥0) (i : Fin n) :
    Integrable (fun y : Fin n → ℝ => y i) (vectorGaussian 0 u) ∧
    Integrable (fun y : Fin n → ℝ => y i ^ 2) (vectorGaussian 0 u) ∧
    ∫ y, y i ∂(vectorGaussian (0 : Fin n → ℝ) u) = 0 ∧
    ∫ y, y i ^ 2 ∂(vectorGaussian (0 : Fin n → ℝ) u) = u := by
  have hmap : (vectorGaussian (0 : Fin n → ℝ) u).map (fun y => y i) = gaussianReal 0 u := by
    rw [vG_def]
    exact (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 u) i).map_eq
  have hev : Measurable (fun y : Fin n → ℝ => y i) := measurable_pi_apply i
  have hm1 : Integrable (fun x : ℝ => x) (gaussianReal 0 u) :=
    (memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl
  have hm2 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 u) :=
    (memLp_id_gaussianReal' 2 (by simp)).integrable_sq
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := hm1; rw [← hmap] at this
    exact (integrable_map_measure (Measurable.aestronglyMeasurable (by fun_prop))
      hev.aemeasurable).mp this
  · have := hm2; rw [← hmap] at this
    exact (integrable_map_measure (Measurable.aestronglyMeasurable (by fun_prop))
      hev.aemeasurable).mp this
  · rw [← integral_map (f := fun x : ℝ => x) hev.aemeasurable
      (Measurable.aestronglyMeasurable (by fun_prop)), hmap]
    exact integral_id_gaussianReal
  · rw [← integral_map (f := fun x : ℝ => x ^ 2) hev.aemeasurable
      (Measurable.aestronglyMeasurable (by fun_prop)), hmap]
    have h := variance_of_integral_eq_zero (X := (id : ℝ → ℝ)) (μ := gaussianReal 0 u)
      aemeasurable_id integral_id_gaussianReal
    rw [variance_id_gaussianReal] at h
    simpa using h.symm

/-- **Second moment with an independent Gaussian term.** -/
theorem integral_sq_add_gauss {α : Type*} [MeasurableSpace α] {n : ℕ} (μ : Measure α)
    [IsProbabilityMeasure μ] (F : α → Fin n → ℝ) (hF : Measurable F)
    (hint : Integrable (fun x => ∑ i, F x i ^ 2) μ) (γ : ℝ) (u : ℝ≥0) :
    Integrable (fun p : α × (Fin n → ℝ) => ∑ i, (F p.1 i + γ * p.2 i) ^ 2)
        (μ.prod (vectorGaussian 0 u)) ∧
      ∫ p, ∑ i, (F p.1 i + γ * p.2 i) ^ 2 ∂(μ.prod (vectorGaussian 0 u)) =
        ∫ x, ∑ i, F x i ^ 2 ∂μ + γ ^ 2 * (n * u) := by
  have hFi2 : ∀ i, Integrable (fun x => F x i ^ 2) μ := fun i =>
    hint.mono' (((measurable_pi_apply i).comp hF).pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact Finset.single_le_sum (f := fun j => F x j ^ 2) (fun j _ => sq_nonneg _)
          (Finset.mem_univ i))
  have hFi : ∀ i, Integrable (fun x => F x i) μ := fun i =>
    ((memLp_two_iff_integrable_sq ((measurable_pi_apply i).comp hF).aestronglyMeasurable).mpr
      (hFi2 i)).integrable one_le_two
  have hY := fun i => vG_coord (n := n) u i
  have hexp : ∀ p : α × (Fin n → ℝ), ∑ i, (F p.1 i + γ * p.2 i) ^ 2 =
      ∑ i, F p.1 i ^ 2 + (2 * γ) * ∑ i, F p.1 i * p.2 i + γ ^ 2 * ∑ i, p.2 i ^ 2 := by
    intro p
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have i1 : Integrable (fun p : α × (Fin n → ℝ) => ∑ i, F p.1 i ^ 2)
      (μ.prod (vectorGaussian 0 u)) := hint.comp_fst _
  have i2 : Integrable (fun p : α × (Fin n → ℝ) => ∑ i, F p.1 i * p.2 i)
      (μ.prod (vectorGaussian 0 u)) :=
    integrable_finsetSum _ fun i _ => (hFi i).mul_prod (hY i).1
  have i3 : Integrable (fun p : α × (Fin n → ℝ) => ∑ i, p.2 i ^ 2)
      (μ.prod (vectorGaussian 0 u)) :=
    (integrable_finsetSum _ fun i _ => (hY i).2.1).comp_snd _
  simp_rw [hexp]
  refine ⟨(i1.add (i2.const_mul _)).add (i3.const_mul _), ?_⟩
  have i12 : Integrable (fun p : α × (Fin n → ℝ) =>
      ∑ i, F p.1 i ^ 2 + 2 * γ * ∑ i, F p.1 i * p.2 i) (μ.prod (vectorGaussian 0 u)) :=
    i1.add (i2.const_mul _)
  rw [integral_add i12 (i3.const_mul _), integral_add i1 (i2.const_mul _),
    integral_const_mul, integral_const_mul, integral_fun_fst (f := fun x => ∑ i, F x i ^ 2),
    integral_finsetSum _ (fun i _ => (hFi i).mul_prod (hY i).1),
    integral_fun_snd (f := fun y : Fin n → ℝ => ∑ i, y i ^ 2),
    integral_finsetSum _ (fun i _ => (hY i).2.1)]
  have h0 : ∀ i, ∫ p, F p.1 i * p.2 i ∂(μ.prod (vectorGaussian 0 u)) = 0 := by
    intro i
    rw [integral_prod_mul (fun x => F x i) (fun y : Fin n → ℝ => y i), (hY i).2.2.1, mul_zero]
  simp only [h0, Finset.sum_const_zero, mul_zero, add_zero, (fun i => (hY i).2.2.2),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, probReal_univ]
  ring

open Lean in
run_cmd do
  for decl in #[``cov2_quad, ``state_quad, ``cov2_posSemidef, ``pair_pi, ``lin2_vG,
      ``state_law2, ``Twinv_Tw, ``refW_law, ``vG_coord, ``integral_sq_add_gauss] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CarbonCopyingDirtyPaper
