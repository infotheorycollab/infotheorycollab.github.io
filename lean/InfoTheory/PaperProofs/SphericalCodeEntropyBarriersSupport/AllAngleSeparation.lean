import InfoTheory.PaperProofs.SphericalCodeEntropyBarriersSupport.LargeDeviationCollapse

namespace InfoTheory.PaperProofs.SphericalCodeEntropyBarriers

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-- The supremum in the proposed rate formula, over probability laws
supported on the cube. The zero-dimensional value is immaterial. -/
noncomputable def cubeLDRate (n : ℕ) (θ ε : ℝ) : ℝ≥0∞ :=
  if hn : 0 < n then
    ⨆ P : {P : Measure (Euc n) // IsProbabilityMeasure P ∧ P (unitCube n)ᶜ = 0},
      ldRateFunctional hn θ ε P.1
  else 0

/-- The rate of the maximum clipped code, using the exact code-size identity. -/
noncomputable def clippedCodeRate (n : ℕ) (θ : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.log (maxCodeSize n (Real.cos θ) : ℝ) / (n : ℝ))

/-- The angular upper bound tends to zero as clipping approaches the threshold. -/
theorem theorem_6b_clipping_limit (θ : ℝ) :
    Tendsto (fun ε : ℝ => (ε / ((1 / 2 : ℝ) + ε)) * (-Real.log (Real.sin (θ / 4))))
      (𝓝[>] 0) (𝓝 0) := by
  have hDenom : ContinuousAt (fun ε : ℝ => (1 / 2 : ℝ) + ε) 0 :=
    continuousAt_const.add continuousAt_id
  have hDenom0 : (1 / 2 : ℝ) + 0 ≠ 0 := by norm_num
  have hRatio : ContinuousAt (fun ε : ℝ => ε / (1 / 2 + ε)) 0 :=
    continuousAt_id.div hDenom hDenom0
  have hProduct : ContinuousAt
      (fun ε : ℝ => (ε / ((1 / 2 : ℝ) + ε)) * (-Real.log (Real.sin (θ / 4)))) 0 :=
    hRatio.mul continuousAt_const
  simpa using hProduct.tendsto.mono_left nhdsWithin_le_nhds

private theorem angleLog_pos {θ : ℝ} (hθ0 : 0 < θ) (hθhalf : θ < Real.pi / 2) :
    0 < -Real.log (Real.sin θ) := by
  have hsin0 := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
  have hsin1 : Real.sin θ < 1 := by
    have h := Real.strictMonoOn_sin
      (show θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) from ⟨by linarith [Real.pi_pos], hθhalf.le⟩)
      (show Real.pi / 2 ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) from
        ⟨by linarith [Real.pi_pos], le_rfl⟩) hθhalf
    simpa only [Real.sin_pi_div_two] using h
  exact neg_pos.mpr (Real.log_neg hsin0 hsin1)

/-- The cap-covering exponent is a lower bound on the clipped code rate. -/
theorem theorem_6a_clipped_rate_lower {θ : ℝ} (hθ0 : 0 < θ) (hθhalf : θ < Real.pi / 2)
    (hCap : SphericalCapAsymptoticsProp) :
    ENNReal.ofReal (-Real.log (Real.sin θ)) ≤ liminf (fun n => clippedCodeRate n θ) atTop := by
  apply ENNReal.le_of_forall_pos_nnreal_lt
  intro r _ hr
  let A := -Real.log (Real.sin θ)
  have hA : 0 < A := angleLog_pos hθ0 hθhalf
  have hr' : (r : ℝ) < A := (ENNReal.ofReal_lt_ofReal_iff hA).mp (by simpa using hr)
  have hδ : 0 < A - (r : ℝ) := sub_pos.mpr hr'
  refine le_liminf_of_le (isCoboundedUnder_ge_of_le atTop
    (show ∀ n : ℕ, clippedCodeRate n θ ≤ ⊤ from fun _ => le_top)) ?_
  filter_upwards [hCap.lower_bound θ hθ0 hθhalf (A - (r : ℝ)) hδ] with n hn
  have hFloor : (r : ℝ) ≤ Real.log (maxCodeSize n (Real.cos θ) : ℝ) / (n : ℝ) := by
    change A - (A - (r : ℝ)) ≤ _ at hn
    linarith
  simpa [clippedCodeRate] using ENNReal.ofReal_le_ofReal hFloor

/-- The supremum of the proposed cube rate obeys the printed limsup bound. -/
theorem theorem_6b_cube_rate_upper {θ ε : ℝ} (hθ0 : 0 < θ) (hθhalf : θ < Real.pi / 2)
    (hε : 0 < ε) (hCap : SphericalCapAsymptoticsProp) :
    limsup (fun n => cubeLDRate n θ ε) atTop ≤
      ENNReal.ofReal (ε / ((1 / 2 : ℝ) + ε) * (-Real.log (Real.sin (θ / 4)))) := by
  let B := ε / ((1 / 2 : ℝ) + ε) * (-Real.log (Real.sin (θ / 4)))
  have hC : 0 < -Real.log (Real.sin (θ / 4)) :=
    angleLog_pos (by linarith) (by linarith [Real.pi_pos])
  have hB : 0 < B := mul_pos (div_pos hε (by linarith)) hC
  apply ENNReal.le_of_forall_pos_le_add
  intro δ hδ _
  have hδ' : 0 < (δ : ℝ) := by exact_mod_cast hδ
  change _ ≤ ENNReal.ofReal B + (δ : ℝ≥0∞)
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add hB.le hδ'.le]
  refine limsup_le_of_le (isCoboundedUnder_le_of_le atTop
    (show ∀ n : ℕ, ⊥ ≤ cubeLDRate n θ ε from fun _ => bot_le)) ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    theorem_6b_asymptotic_collapse hθ0 hθhalf hε hCap δ hδ'] with n hn hBound
  have hn0 : 0 < n := by omega
  rw [cubeLDRate, dif_pos hn0]
  apply iSup_le
  intro P
  letI : IsProbabilityMeasure P.1 := P.2.1
  exact hBound hn0 P.1

/-- All acute angles give a strict separation of the proposed and actual
rates. Taking `R = 1` gives exactly the stated sufficient threshold on `ε`.
Arbitrary `R ≥ 1` gives an arbitrarily large multiplicative separation. -/
theorem theorem_6_all_angle_multiplicative_gap {θ ε R : ℝ}
    (hθ0 : 0 < θ) (hθhalf : θ < Real.pi / 2) (hε : 0 < ε) (hR : 1 ≤ R)
    (hSmall : ε < (-Real.log (Real.sin θ)) / (2 * R * (-Real.log (Real.sin (θ / 4)))))
    (hCap : SphericalCapAsymptoticsProp) :
    ENNReal.ofReal R * limsup (fun n => cubeLDRate n θ ε) atTop <
      liminf (fun n => clippedCodeRate n θ) atTop := by
  let A := -Real.log (Real.sin θ)
  let C := -Real.log (Real.sin (θ / 4))
  let B := ε / ((1 / 2 : ℝ) + ε) * C
  have hA : 0 < A := angleLog_pos hθ0 hθhalf
  have hC : 0 < C := angleLog_pos (by linarith) (by linarith [Real.pi_pos])
  have hR0 : 0 < R := by linarith
  have hCoeff : ε / ((1 / 2 : ℝ) + ε) < 2 * ε := by
    rw [div_lt_iff₀ (by linarith : 0 < (1 / 2 : ℝ) + ε)]
    nlinarith [sq_pos_of_pos hε]
  have hGap : R * B < A := by
    have hCut := (lt_div_iff₀ (show 0 < 2 * R * C by positivity)).mp hSmall
    calc
      R * B < R * (2 * ε * C) := mul_lt_mul_of_pos_left
        (mul_lt_mul_of_pos_right hCoeff hC) hR0
      _ = ε * (2 * R * C) := by ring
      _ < A := hCut
  calc
    ENNReal.ofReal R * limsup (fun n => cubeLDRate n θ ε) atTop ≤
        ENNReal.ofReal R * ENNReal.ofReal B :=
      mul_le_mul_right (theorem_6b_cube_rate_upper hθ0 hθhalf hε hCap) _
    _ = ENNReal.ofReal (R * B) := (ENNReal.ofReal_mul hR0.le).symm
    _ < ENNReal.ofReal A := (ENNReal.ofReal_lt_ofReal_iff hA).mpr hGap
    _ ≤ liminf (fun n => clippedCodeRate n θ) atTop :=
      theorem_6a_clipped_rate_lower hθ0 hθhalf hCap


/-- Both the lower and the upper asymptotic rate identities fail under the
printed all-angle threshold. -/
theorem theorem_6_all_angle_rate_identities_fail {θ ε : ℝ}
    (hθ0 : 0 < θ) (hθhalf : θ < Real.pi / 2) (hε : 0 < ε)
    (hSmall : ε < (-Real.log (Real.sin θ)) / (2 * (-Real.log (Real.sin (θ / 4)))))
    (hCap : SphericalCapAsymptoticsProp) :
    liminf (fun n => cubeLDRate n θ ε) atTop < liminf (fun n => clippedCodeRate n θ) atTop ∧
    limsup (fun n => cubeLDRate n θ ε) atTop < limsup (fun n => clippedCodeRate n θ) atTop := by
  have hGap : limsup (fun n => cubeLDRate n θ ε) atTop <
      liminf (fun n => clippedCodeRate n θ) atTop := by
    simpa using theorem_6_all_angle_multiplicative_gap hθ0 hθhalf hε (R := 1) le_rfl
      (by simpa only [mul_one] using hSmall) hCap
  have hOrder (f : ℕ → ℝ≥0∞) : liminf f atTop ≤ limsup f atTop :=
    liminf_le_limsup (isBoundedUnder_of ⟨⊤, fun _ => le_top⟩)
      (isBoundedUnder_of ⟨⊥, fun _ => bot_le⟩)
  exact ⟨(hOrder _).trans_lt hGap, hGap.trans_le (hOrder _)⟩

/-- The finite-dimensional uniform bound with the supremum over cube laws
made explicit. -/
theorem theorem_6b_cube_rate_finite {n : ℕ} (hn : 2 ≤ n) {θ ε : ℝ}
    (hθ0 : 0 < θ) (hθhalf : θ < Real.pi / 2) (hε : 0 < ε) :
    cubeLDRate n θ ε ≤ ENNReal.ofReal (ε / ((1 / 2 : ℝ) + ε) *
      (Real.log (maxCodeSize n (Real.cos (θ / 2)) : ℝ) / (n : ℝ))) := by
  have hn0 : 0 < n := by omega
  rw [cubeLDRate, dif_pos hn0]
  apply iSup_le
  intro P
  letI : IsProbabilityMeasure P.1 := P.2.1
  exact theorem_6b_finite_n_collapse hn hθ0 hθhalf hε P.1

/-- Theorem 6 as a single declaration. The classical spherical-cap covering
and packing exponents are the sole literature input. Wyner (1967),
Lemma 1 and (1a)–(1b), gives the lower bound. Wyner’s (3a)–(4) and
Rankin (1955), Section 2, give the disjoint-cap upper bound. -/
theorem theorem_6_all_angle_collapse {θ ε : ℝ}
    (hθ0 : 0 < θ) (hθhalf : θ < Real.pi / 2) (hε : 0 < ε)
    (hCap : SphericalCapAsymptoticsProp) :
    (∀ n : ℕ, ∀ hn : 2 ≤ n, let hn0 : 0 < n := by omega
      (∀ C : Finset (Euc n), IsClippedCode n hn0 θ ε C → C.card ≤ maxCodeSize n (Real.cos θ)) ∧
      (∃ C : Finset (Euc n), IsClippedCode n hn0 θ ε C ∧ C.card = maxCodeSize n (Real.cos θ))) ∧
    (0 < -Real.log (Real.sin θ) ∧
      ENNReal.ofReal (-Real.log (Real.sin θ)) ≤ liminf (fun n => clippedCodeRate n θ) atTop) ∧
    (∀ n : ℕ, 2 ≤ n → cubeLDRate n θ ε ≤ ENNReal.ofReal (ε / ((1 / 2 : ℝ) + ε) *
      (Real.log (maxCodeSize n (Real.cos (θ / 2)) : ℝ) / (n : ℝ)))) ∧
    (limsup (fun n => cubeLDRate n θ ε) atTop ≤
      ENNReal.ofReal (ε / ((1 / 2 : ℝ) + ε) * (-Real.log (Real.sin (θ / 4))))) ∧
    Tendsto (fun e : ℝ => (e / ((1 / 2 : ℝ) + e)) * (-Real.log (Real.sin (θ / 4))))
      (𝓝[>] 0) (𝓝 0) ∧
    (ε < (-Real.log (Real.sin θ)) / (2 * (-Real.log (Real.sin (θ / 4)))) →
      liminf (fun n => cubeLDRate n θ ε) atTop < liminf (fun n => clippedCodeRate n θ) atTop ∧
      limsup (fun n => cubeLDRate n θ ε) atTop < limsup (fun n => clippedCodeRate n θ) atTop) ∧
    (∀ R : ℝ, 1 ≤ R → ∃ ε₀ > 0, ∀ e ∈ Ioo 0 ε₀,
      ENNReal.ofReal R * limsup (fun n => cubeLDRate n θ e) atTop <
        liminf (fun n => clippedCodeRate n θ) atTop) := by
  refine ⟨fun _ hn => theorem_6a_exact_code_size hn hθ0 hθhalf hε,
    ⟨angleLog_pos hθ0 hθhalf, theorem_6a_clipped_rate_lower hθ0 hθhalf hCap⟩,
    fun _ hn => theorem_6b_cube_rate_finite hn hθ0 hθhalf hε,
    theorem_6b_cube_rate_upper hθ0 hθhalf hε hCap, theorem_6b_clipping_limit θ,
    fun hSmall => theorem_6_all_angle_rate_identities_fail hθ0 hθhalf hε hSmall hCap, ?_⟩
  intro R hR
  have hR0 : 0 < R := by linarith
  have hθquarter : 0 < -Real.log (Real.sin (θ / 4)) :=
    angleLog_pos (by linarith) (by linarith [Real.pi_pos])
  refine ⟨(-Real.log (Real.sin θ)) / (2 * R * (-Real.log (Real.sin (θ / 4)))),
    div_pos (angleLog_pos hθ0 hθhalf) (by positivity), ?_⟩
  intro e he
  exact theorem_6_all_angle_multiplicative_gap hθ0 hθhalf he.1 hR he.2 hCap

open Lean in
run_cmd do
  for name in #[``theorem_6b_clipping_limit, ``theorem_6a_clipped_rate_lower,
      ``theorem_6b_cube_rate_upper, ``theorem_6_all_angle_multiplicative_gap,
      ``theorem_6_all_angle_rate_identities_fail, ``theorem_6b_cube_rate_finite,
      ``theorem_6_all_angle_collapse] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.SphericalCodeEntropyBarriers
