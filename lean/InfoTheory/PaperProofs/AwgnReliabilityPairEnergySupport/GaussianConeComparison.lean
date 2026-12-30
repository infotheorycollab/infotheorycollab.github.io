import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.GaussianShellLocalEstimate

/-! Comparison of the conditional spherical cap union with actual ML error. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set InfoTheory InfoTheory.Known.GaussianChannel
open scoped ENNReal BigOperators RealInnerProductSpace

namespace InfoTheory.PaperProofs.AwgnReliabilityPairEnergy

/-- The aligned cone cap union has probability at most the error of an
actual maximizing decoder, with its original energy and noise law. -/
theorem gaussian_cone_cap_union_le_ml_error {n L K : ℕ} (hn : 1 ≤ n)
    (C : AwgnCode (n + 1) L) (i : Fin L) (j : Fin K ↪ Fin L)
    (hJ : ∀ k, i ≠ j k) {E : ℝ} (hE : 0 < E)
    (hEnergy : ∀ k, sqNorm (C.encoder k) = E)
    (hDistinct : ∀ k, i ≠ k → 0 < sqDist (C.encoder i) (C.encoder k))
    (hMax : ∀ z k, awgnBlockLLR 1 1 (C.encoder k) z ≤
      awgnBlockLLR 1 1 (C.encoder (C.decoder z)) z)
    (T : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (hAlign : T (WithLp.toLp 2 (C.encoder i)) =
      EuclideanSpace.single (Fin.last n) (Real.sqrt E)) :
    let r := Real.sqrt E
    let v (k : Fin K) (d : Fin (n + 1)) := T (WithLp.toLp 2 (C.encoder (j k))) d / r
    let x (k : Fin K) := 1 - v k (Fin.last n)
    let u (k : Fin K) (d : Fin n) := v k d.castSucc / Real.sqrt (x k * (2 - x k))
    let σ := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
    let ρ := gaussianPolarRadiusMeasure n
    let σ₁ := (σ univ)⁻¹ • σ
    let ρ₁ := (ρ univ)⁻¹ • ρ
    (∀ k, 0 < x k ∧ x k < 2) →
      (((gaussianReal r 1).prod ρ₁).prod σ₁).real
        {p | ∃ k, x k * p.1.1 / (p.1.2.val * Real.sqrt (x k * (2 - x k))) ≤
          innerProd p.2.val.ofLp (u k)} ≤ (awgnErrorProb C 1 i).toReal := by
  intro r v x u σ ρ σ₁ ρ₁ hInterior
  change T (WithLp.toLp 2 (C.encoder i)) = EuclideanSpace.single (Fin.last n) r at hAlign
  let A := EuclideanSpace ℝ (Fin (n + 1))
  let B := EuclideanSpace ℝ (Fin n)
  let S := Metric.sphere (0 : B) 1
  let I := Ioi (0 : ℝ)
  let f (z : Fin (n + 1) → ℝ) : A := T (WithLp.toLp 2 z)
  let split (z : A) : ℝ × B :=
    (z (Fin.last n) + r, WithLp.toLp 2 (fun d : Fin n => z d.castSucc))
  let pol (p : (ℝ × I) × S) : ℝ × B := (p.1.1, p.1.2.val • p.2.val)
  let μ := ((gaussianReal r 1).prod ρ₁).prod σ₁
  let U : Set (ℝ × B) := {p | ∃ k, p.1 ≤ innerProd (Fin.snoc p.2.ofLp p.1) (v k)}
  let H : Set (Fin (n + 1) → ℝ) := {z | ∃ k ∈ Set.range j,
    sqDist (C.encoder i) (C.encoder k) / 2 ≤ innerProd (C.encoder k - C.encoder i) z}
  have hr : 0 < r := Real.sqrt_pos.mpr hE
  have hFpres : MeasurePreserving f (awgnRefLaw (n + 1) 1) (stdGaussian A) :=
    gaussian_rotated_reference_law T
  have hPol : Measurable pol := by unfold pol; fun_prop
  have hSplit : Measurable split := by
    let q := (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).symm
    let q' := MeasurableEquiv.toLp 2 (Fin n → ℝ)
    change Measurable (fun z : A => ((q z) (Fin.last n) + r, q' (fun d : Fin n => q z d.castSucc)))
    refine (((measurable_pi_apply _).comp q.measurable).add_const _).prodMk
      (q'.measurable.comp (Measurable.of_eval (fun d => (measurable_pi_apply d.castSucc).comp q.measurable)))
  have hImage : μ.map pol = (awgnRefLaw (n + 1) 1).map (split ∘ f) := by
    rw [← Measure.map_map hSplit hFpres.measurable, hFpres.map_eq]
    exact (gaussian_shell_observation_product hn r).2.2
  have hU : MeasurableSet U := by
    let q := (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm
    have hDot (k : Fin K) : Measurable (fun p : ℝ × B => innerProd (Fin.snoc p.2.ofLp p.1) (v k)) := by
      unfold innerProd
      simp_rw [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
      exact (Finset.measurable_sum _ (fun d _ =>
        (((measurable_pi_apply d).comp q.measurable).comp measurable_snd).mul_const _)).add
        (measurable_fst.mul_const _)
    have hEq : U = ⋃ k, {p : ℝ × B | p.1 ≤ innerProd (Fin.snoc p.2.ofLp p.1) (v k)} := by
      ext p
      simp [U]
    rw [hEq]
    exact MeasurableSet.iUnion (fun k => measurableSet_le measurable_fst (hDot k))
  have hv (k : Fin K) : OnUnitSphere (v k) := by
    let Y := T (WithLp.toLp 2 (C.encoder (j k)))
    have hY : ‖Y‖ ^ 2 = E := by
      rw [show Y = T (WithLp.toLp 2 (C.encoder (j k))) from rfl, T.norm_map,
        EuclideanSpace.real_norm_sq_eq]
      exact hEnergy (j k)
    change (∑ d, (Y d / r) ^ 2) = 1
    simp_rw [div_pow, ← Finset.sum_div, ← EuclideanSpace.real_norm_sq_eq, hY,
      show r ^ 2 = E from Real.sq_sqrt hE.le, div_self hE.ne']
  have hCapEq : pol ⁻¹' U =
      {p | ∃ k, x k * p.1.1 / (p.1.2.val * Real.sqrt (x k * (2 - x k))) ≤
        innerProd p.2.val.ofLp (u k)} := by
    ext p
    change (∃ k, p.1.1 ≤ innerProd (Fin.snoc (fun d => p.1.2.val * p.2.val d) p.1.1) (v k)) ↔ _
    exact exists_congr (fun k => (gaussian_shell_aligned_cap (hv k) p.1.2.prop
      p.2.val.ofLp (hInterior k).1 (hInterior k).2).2)
  have hH : (split ∘ f) ⁻¹' U = H := by
    ext z
    let p := split (f z)
    let Y : A := T (WithLp.toLp 2 (C.encoder i + z))
    have hObs : Y = WithLp.toLp 2 (Fin.snoc p.2.ofLp p.1) := by
      change T ((WithLp.toLp 2 (C.encoder i) : A) + WithLp.toLp 2 z) = _
      rw [T.map_add, hAlign]
      ext d
      refine Fin.lastCases ?_ (fun l => ?_) d
      · simp [p, split, f, PiLp.add_apply, PiLp.single_apply, Fin.snoc_last, add_comm]
      · simp [p, split, f, PiLp.add_apply, PiLp.single_apply, Fin.snoc_castSucc,
          Fin.castSucc_ne_last]
    have hComp (k : Fin K) :
        p.1 ≤ innerProd (Fin.snoc p.2.ofLp p.1) (v k) ↔
        sqDist (C.encoder i) (C.encoder (j k)) / 2 ≤ innerProd (C.encoder (j k) - C.encoder i) z := by
      have hScale : T (WithLp.toLp 2 (C.encoder (j k))) = r • (WithLp.toLp 2 (v k) : A) := by
        ext d
        change T (WithLp.toLp 2 (C.encoder (j k))) d =
          r * (T (WithLp.toLp 2 (C.encoder (j k))) d / r)
        field_simp [hr.ne']
      have hEquiv := (gaussian_equal_energy_rotated_comparison T
        (z := z) (show sqNorm (C.encoder i) = sqNorm (C.encoder (j k)) by rw [hEnergy, hEnergy])).symm
      change (⟪Y, T (WithLp.toLp 2 (C.encoder i))⟫ ≤
        ⟪Y, T (WithLp.toLp 2 (C.encoder (j k)))⟫) ↔ _ at hEquiv
      rw [hAlign, hScale, inner_smul_right, hObs] at hEquiv
      have hOne : ⟪(WithLp.toLp 2 (Fin.snoc p.2.ofLp p.1) : A),
          EuclideanSpace.single (Fin.last n) r⟫ = r * p.1 := by
        rw [EuclideanSpace.inner_single_right]
        simp [Fin.snoc_last]
      rw [hOne, ← awgn_innerProd_toLp, mul_le_mul_iff_right₀ hr] at hEquiv
      exact hEquiv
    change (∃ k, p.1 ≤ innerProd (Fin.snoc p.2.ofLp p.1) (v k)) ↔
      ∃ k ∈ Set.range j, _
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨j k, ⟨k, rfl⟩, (hComp k).mp hk⟩
    · rintro ⟨_, ⟨k, rfl⟩, hk⟩
      exact ⟨k, (hComp k).mpr hk⟩
  have hMass : μ.real (pol ⁻¹' U) = (awgnRefLaw (n + 1) 1).real H := by
    rw [Measure.real, ← Measure.map_apply hPol hU, hImage,
      Measure.map_apply (hSplit.comp hFpres.measurable) hU, hH, ← Measure.real]
  change μ.real _ ≤ _
  rw [← hCapEq, hMass]
  exact awgn_closed_shell_union_le_error C i (by
    rintro ⟨k, hk⟩
    exact hJ k hk.symm) hDistinct hMax

end InfoTheory.PaperProofs.AwgnReliabilityPairEnergy
