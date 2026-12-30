import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.GaussianConeComparison
import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.GaussianConeConditionalEstimate

/-! The error and energy estimates for a populated compact cone shell. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set InfoTheory InfoTheory.Known.GaussianChannel
open scoped ENNReal BigOperators RealInnerProductSpace

namespace InfoTheory.PaperProofs.AwgnReliabilityPairEnergy

/-- Rotation and normalization preserve the pair geometry, with the
axial coordinate recording distance to the transmitted word. -/
theorem gaussian_shell_rotated_geometry {n M : ℕ}
    (T : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (x : Fin M → Fin (n + 1) → ℝ) (i : Fin M) {E : ℝ} (hE : 0 < E)
    (hEnergy : ∀ j, sqNorm (x j) = E)
    (hAlign : T (WithLp.toLp 2 (x i)) = EuclideanSpace.single (Fin.last n) (Real.sqrt E)) :
    let v (j : Fin M) (k : Fin (n + 1)) := T (WithLp.toLp 2 (x j)) k / Real.sqrt E
    (∀ j, OnUnitSphere (v j)) ∧
    (∀ j k, sqDist (x j) (x k) = 2 * E * (1 - innerProd (v j) (v k))) ∧
    ∀ j, sqDist (x i) (x j) = 2 * E * (1 - v j (Fin.last n)) := by
  intro v
  let X (j : Fin M) := T (WithLp.toLp 2 (x j))
  let y (j : Fin M) := (X j).ofLp
  let a := Real.sqrt E
  have ha : 0 < a := Real.sqrt_pos.mpr hE
  have haSq : a ^ 2 = E := Real.sq_sqrt hE.le
  have hNorm (j : Fin M) : sqNorm (y j) = E := by
    change (∑ k, (X j k) ^ 2) = E
    rw [← EuclideanSpace.real_norm_sq_eq]
    unfold X
    rw [T.norm_map, EuclideanSpace.real_norm_sq_eq]
    exact hEnergy j
  have hInner (j k : Fin M) : innerProd (y j) (y k) = innerProd (x j) (x k) := by
    rw [awgn_innerProd_toLp, awgn_innerProd_toLp]
    simp only [y, WithLp.toLp_ofLp, X, T.inner_map_map]
  have hSame (j k : Fin M) : sqDist (y j) (y k) = sqDist (x j) (x k) := by
    rw [sqDist_eq_expand, sqDist_eq_expand, hNorm j, hNorm k, hEnergy j, hEnergy k, hInner]
  obtain ⟨hUnit, hPair⟩ := gaussian_normalize_spherical_pair y hE hNorm
  refine ⟨hUnit, ?_, ?_⟩
  · intro j k
    rw [← hSame j k]
    exact hPair j k
  · intro j
    have hAxis : innerProd (x i) (x j) = E * v j (Fin.last n) := by
      rw [awgn_innerProd_toLp, ← T.inner_map_map, hAlign, EuclideanSpace.inner_single_left]
      change (starRingEnd ℝ) a * X j (Fin.last n) = E * (X j (Fin.last n) / a)
      simp only [starRingEnd_apply, star_trivial, ← haSq]
      field_simp [ha.ne'] <;> ring
    rw [sqDist_eq_expand, hEnergy i, hEnergy j, hAxis]
    ring


/-- Bound the energy of one nonempty compact shell by the actual Gaussian
ML error and the regularized worst-shell overlap penalty. -/
theorem gaussian_cone_compact_shell_energy_le {n L K : ℕ} (hn : 6 ≤ n) (hK : 1 ≤ K)
    (C : AwgnCode (n + 1) L) (i : Fin L) (j : Fin K ↪ Fin L) (hJ : ∀ k, i ≠ j k)
    {P R R' F δ τ c z : ℝ} (hP : 0 < P) (hR' : 0 < R') (hF : 0 < F) (hF₁ : F ≤ P / 4)
    (hδ : 0 < δ) (hτ : 0 < τ)
    (hPower : ∀ k, sqNorm (C.encoder k) = (n : ℝ) * P)
    (hSep : ∀ j k, j ≠ k → 8 * (n : ℝ) * F ≤ sqDist (C.encoder j) (C.encoder k))
    (hMax : ∀ z k, awgnBlockLLR 1 1 (C.encoder k) z ≤
      awgnBlockLLR 1 1 (C.encoder (C.decoder z)) z)
    (T : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (hAlign : T (WithLp.toLp 2 (C.encoder i)) =
      EuclideanSpace.single (Fin.last n) (Real.sqrt ((n : ℝ) * P)))
    (hz₀ : δ ≤ z) (hz₁ : z ≤ 2 - δ) (hCut : z ≤ 4 * (F + R') / P)
    (hCard : (K : ℝ) - 1 ≤ Real.exp ((n : ℝ) * R))
    (hCcap : gaussianShellThresholdVariation P δ ≤ c)
    (hCmid : 1 / δ ^ 2 + 1 / δ ^ 5 ≤ c)
    (hCcapSmall : c / (n : ℝ) ≤ 1 / (2 * (1 + P / 4)))
    (hCmidSmall : c / (n : ℝ) ≤ (P / 4 * δ ^ 2 / (1 + P / 4)) / 4)
    (hCSepSmall : c / (n : ℝ) ≤ (4 * F / P) / 4)
    (hAxialPos : 1 / (n : ℝ) < Real.sqrt P * δ / 2) :
    let E := (n : ℝ) * P
    let v (k : Fin L) (l : Fin (n + 1)) := T (WithLp.toLp 2 (C.encoder k)) l / Real.sqrt E
    let x (k : Fin K) := 1 - v (j k) (Fin.last n)
    let lay := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
    let σ := (lay univ)⁻¹ • lay
    let ν := σ.map (fun w => w.val.ofLp)
    let β := Real.sqrt (1 + P / 4)
    let a₀ := P / 4 * δ ^ 2 / (1 + P / 4)
    let lam := max (1 - muP F R' P) ((1 + P / 4) * τ)
    let c₀ := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-Real.sqrt P - 1 / 2) *
      (Real.exp (-β - 1 / 2) / (5 * β))
    let c₁ := Real.exp (-3 - c / (1 / (2 * (1 + P / 4)))) / 2
    let c₂ := Real.exp ((2 * c / (a₀ / 4) ^ 2) / τ) / Real.sqrt (a₀ / 2)
    (∀ k, z ≤ x k ∧ x k ≤ 2 - δ ∧ |x k - z| ≤ 1 / (n : ℝ)) →
    (∀ e, OnUnitSphere e → ν.map (fun w => innerProd w e) = sphereCoordinateDensity n) →
    (∑ k, Real.exp (-sqDist (C.encoder i) (C.encoder (j k)) / 8)) ≤
      ((1 + c₂ / c₁) * (1 + Real.exp (-(Real.log τ) / 2)) / (c₀ * c₁)) *
        (n : ℝ) ^ 4 * (awgnErrorProb C 1 i).toReal *
        Real.exp ((n : ℝ) * max 0 (R + Real.log lam / 2)) := by
  intro E v x lay σ ν β a₀ lam c₀ c₁ c₂ hShell hDensity
  let H := 1 + P / 4 * (z * (2 - z))
  let s := Real.sqrt (n : ℝ)
  let y₀ := Real.sqrt P * (1 - z / 2)
  let r₀ := Real.sqrt H
  let B := EuclideanSpace ℝ (Fin n)
  let ρ := gaussianPolarRadiusMeasure n
  let ρ₁ := (ρ univ)⁻¹ • ρ
  let axis := gaussianReal (Real.sqrt E) 1
  let μ := axis.prod ρ₁
  let A := Icc (s * y₀ - s⁻¹) (s * y₀) ×ˢ
    {r : Ioi (0 : ℝ) | s * r₀ ≤ r.val ∧ r.val ≤ s * (r₀ + 1 / (n : ℝ))}
  let u (k : Fin K) (d : Fin n) := v (j k) d.castSucc / Real.sqrt (x k * (2 - x k))
  let t (k : Fin K) (a : ℝ × Ioi (0 : ℝ)) :=
    x k * a.1 / (a.2.val * Real.sqrt (x k * (2 - x k)))
  let w := Real.exp (-(n : ℝ) * P * z / 4)
  let q₁ := c₁ / (n : ℝ) * (1 / H) ^ (((n : ℝ) - 1) / 2)
  let q₂ := c₂ * (lam * (1 / H)) ^ (((n : ℝ) - 1) / 2)
  let p := (awgnErrorProb C 1 i).toReal
  have hn₀ : 1 ≤ n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hE : 0 < E := mul_pos hn' hP
  have hz : 0 < z := hδ.trans_le hz₀
  have hz₂ : z < 2 := by linarith only [hz₁, hδ]
  have hHx : 0 < H := by unfold H; positivity
  have hlam : τ ≤ lam :=
    (by
      have h := le_mul_of_one_le_right hτ.le (le_add_of_nonneg_right (by positivity : 0 ≤ P / 4))
      rw [mul_comm] at h
      exact h.trans (le_max_right _ _))
  have hlamPos := hτ.trans_le hlam
  have ha₀ : 0 < a₀ := by unfold a₀; positivity
  have hc₀ : 0 < c₀ := by dsimp [c₀, β]; positivity
  have hc₁ : 0 < c₁ := by dsimp [c₁]; positivity
  have hc₂ : 0 ≤ c₂ := by dsimp [c₂]; positivity
  have hq₁ : 0 < q₁ := mul_pos (div_pos hc₁ hn') (Real.rpow_pos_of_pos (one_div_pos.mpr hHx) _)
  have hq₂ : 0 ≤ q₂ := mul_nonneg hc₂ (Real.rpow_nonneg (mul_nonneg hlamPos.le (one_div_nonneg.mpr hHx.le)) _)
  have hA : MeasurableSet A := measurableSet_Icc.prod
    ((measurableSet_le measurable_const measurable_subtype_coe).inter
      (measurableSet_le measurable_subtype_coe measurable_const))
  have hLaw := gaussian_standard_polar_probability_product hn₀
  haveI : IsProbabilityMeasure σ := hLaw.1
  haveI : IsProbabilityMeasure ρ₁ := hLaw.2.1
  have hMeasDir : Measurable (fun w : Metric.sphere (0 : B) 1 => w.val.ofLp) :=
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurable.comp measurable_subtype_coe
  haveI : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hMeasDir.aemeasurable).mpr inferInstance
  have hUnit := gaussian_shell_direction_support n σ
  obtain ⟨hV, hPair, hAxis⟩ := gaussian_shell_rotated_geometry T C.encoder i hE hPower hAlign
  have hInterior (k : Fin K) : 0 < x k ∧ x k < 2 :=
    ⟨hδ.trans_le (hz₀.trans (hShell k).1), by linarith only [(hShell k).2.1, hδ]⟩
  have hU (k : Fin K) : OnUnitSphere (u k) :=
    (gaussian_shell_aligned_cap (hV (j k)) (y := 0) (ρ := 1) (by norm_num)
      (0 : Fin n → ℝ) (hInterior k).1 (hInterior k).2).1
  have hAY (a : ℝ × Ioi (0 : ℝ)) (ha : a ∈ A) : 0 < a.1 := by
    have hy₀lo : Real.sqrt P * δ / 2 ≤ y₀ := by
      unfold y₀
      nlinarith only [mul_le_mul_of_nonneg_left (show δ / 2 ≤ 1 - z / 2 by
        linarith only [hz₁]) (Real.sqrt_nonneg P)]
    have hs : 0 < s := Real.sqrt_pos.mpr hn'
    have hLower : 0 < s * y₀ - s⁻¹ := by
      have h := mul_lt_mul_of_pos_left (hAxialPos.trans_le hy₀lo) hs
      have hOne : s * (1 / (n : ℝ)) = s⁻¹ := by
        rw [show (n : ℝ) = s ^ 2 from (Real.sq_sqrt hn'.le).symm]
        field_simp [hs.ne'] <;> ring
      rw [hOne] at h
      linarith only [h]
    exact hLower.trans_le ha.1.1
  have htMeas (k : Fin K) : Measurable (t k) := by unfold t; fun_prop
  have hCaps (a : ℝ × Ioi (0 : ℝ)) (ha : a ∈ A) (k : Fin K) :
      q₁ ≤ ν.real {w | t k a ≤ innerProd w (u k)} := by
    have h := gaussian_shell_rectangle_cap_lower hn ν (u k) (hDensity _ (hU k))
      hP hδ (hz₀.trans (hShell k).1) (hShell k).2.1 hz₀ hz₁ (hShell k).2.2 (hAY a ha)
      ha.1.1 ha.1.2 ha.2.1 ha.2.2 hCcap hCcapSmall
    simpa only [q₁, c₁, div_div, t, H] using h
  have hLenses (a : ℝ × Ioi (0 : ℝ)) (ha : a ∈ A) (k l : Fin K) (hkl : k ≠ l) :
      ν.real {w | t k a ≤ innerProd w (u k) ∧ t l a ≤ innerProd w (u l)} ≤ q₂ := by
    let g := innerProd (v (j k)) (v (j l))
    have hg : g ≤ 1 - 4 * F / P := by
      have h := hSep (j k) (j l) (fun h => hkl (j.injective h))
      rw [hPair] at h
      apply le_of_mul_le_mul_left _ hE
      rw [mul_sub, mul_one]
      have hScale : E * (4 * F / P) = 4 * (n : ℝ) * F := by
        unfold E
        field_simp [hP.ne'] <;> ring
      rw [hScale]
      change 8 * (n : ℝ) * F ≤ 2 * E * (1 - g) at h
      linarith only [h]
    have hTrans := gaussian_aligned_transverse_innerProd (v (j k)) (v (j l))
      (Real.sqrt (x k * (2 - x k))) (Real.sqrt (x l * (2 - x l)))
    have hTrans' :
        innerProd (u k) (u l) = (g - (1 - x k) * (1 - x l)) /
          (Real.sqrt (x k * (2 - x k)) * Real.sqrt (x l * (2 - x l))) := by
      simpa only [u, g, x, sub_sub_cancel] using hTrans
    exact gaussian_shell_rectangle_lens_upper hn ν hUnit hDensity (hU k) (hU l)
      hP hR' hF hF₁ hδ hτ (hz₀.trans (hShell k).1) (hShell k).2.1
      (hz₀.trans (hShell l).1) (hShell l).2.1 hz₀ hz₁ hCut
      (hShell k).2.2 (hShell l).2.2 (hAY a ha)
      ha.1.1 ha.1.2 ha.2.1 ha.2.2 hCcap hCmid hCmidSmall hCSepSmall hg hTrans'
  have hUnion := gaussian_shell_conditional_union_ge hK μ σ A hA u t htMeas hq₁ hq₂ hCaps hLenses
  have hErr := gaussian_cone_cap_union_le_ml_error hn₀ C i j hJ hE hPower
      (fun k hk => (by positivity : 0 < 8 * (n : ℝ) * F).trans_le (hSep _ _ hk))
      hMax T hAlign hInterior
  have hProb : μ.real A * ((K : ℝ) * q₁ / (1 + ((K : ℝ) - 1) * q₂ / q₁)) ≤ p :=
    hUnion.trans hErr
  have hMass : c₀ / ((n : ℝ) * Real.sqrt n) * w ≤
      μ.real A * (1 / H) ^ (((n : ℝ) - 1) / 2) := by
    have hMean : Real.sqrt E = s * Real.sqrt P := Real.sqrt_mul (Nat.cast_nonneg n) P
    simpa only [μ, axis, hMean, A, s, y₀, r₀, H, ρ₁, ρ, c₀, β, w] using
      (gaussian_shell_saddle_mass_times_cap hn₀ hP hz.le hz₂.le)
  have hRows : (∑ k, Real.exp (-sqDist (C.encoder i) (C.encoder (j k)) / 8)) ≤ (K : ℝ) * w := by
    have hOne (k : Fin K) : Real.exp (-sqDist (C.encoder i) (C.encoder (j k)) / 8) ≤ w := by
      rw [hAxis (j k)]
      change Real.exp (-(2 * E * x k) / 8) ≤ Real.exp (-(n : ℝ) * P * z / 4)
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left (hShell k).1 hE.le
      unfold E at h ⊢
      linarith only [h]
    calc
      _ ≤ ∑ _ : Fin K, w := Finset.sum_le_sum (fun k _ => hOne k)
      _ = _ := by simp
  exact gaussian_shell_energy_from_rectangle hn₀ hK (Real.exp_pos _).le ENNReal.toReal_nonneg
    measureReal_nonneg (one_div_pos.mpr hHx) hτ hlam hc₀ hc₁ hc₂ hq₂ hCard
    hMass le_rfl le_rfl hProb hRows

end InfoTheory.PaperProofs.AwgnReliabilityPairEnergy
