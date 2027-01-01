import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianRefinementNoiseLaw
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianRefinementDistortion
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianUncodedRisk
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianStrongDecoderCap

/-! A Gaussian JSCC code with a systematic analog prefix and digital refinement. -/

noncomputable section

open MeasureTheory ProbabilityTheory InfoTheory Real
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

private theorem integral_comp_measurePreserving {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {μ : Measure Ω} {ν : Measure E} {f : Ω → E} {F : E → ℝ}
    (h : MeasurePreserving f μ ν) (hF : Integrable F ν) :
    (∫ ω, (F ∘ f) ω ∂μ) = ∫ x, F x ∂ν := by
  have hMeas : AEStronglyMeasurable F (μ.map f) := h.map_eq.symm ▸ hF.aestronglyMeasurable
  have hEq := integral_map h.measurable.aemeasurable hMeas
  rw [h.map_eq] at hEq
  exact hEq.symm

/-- The systematic construction uses the first k channel uses for scaled
source symbols and the remaining r uses for the refinement index.
Every weak receiver uses its analog prefix alone. -/
theorem exists_gaussianRefinement_code {K k r M : ℕ} [NeZero K]
    {P : ℝ} {N : Fin K → ℝ} (hk : 0 < k) (hP : 0 < P) (hN : ∀ j, 0 < N j)
    (C : AwgnCode r M) (hPower : C.SatisfiesPower P)
    {ε B D : ℝ} (hε : 0 ≤ ε) (hB : 0 ≤ B)
    (hMax : ∀ m, awgnErrorProb C (N 0) m ≤ ENNReal.ofReal ε)
    (enc : (Fin k → ℝ) → Fin M) (hEnc : Measurable enc)
    (dec : Fin M × (Fin k → ℝ) → (Fin k → ℝ)) (hDec : Measurable dec)
    (hCap : ∀ m y i, |dec (m, y) i| ≤ B)
    (hNom : (∫ z : (Fin k → ℝ) × (Fin k → ℝ),
      vecNormSq (z.1 - dec (enc z.1, (sqrt P)⁻¹ • (sqrt P • z.1 + z.2)))
        ∂((awgnNoise k 1).prod (awgnNoise k (N 0)))) / (k : ℝ) ≤ D) :
    ∃ code : JsccCode K P N k (k + r),
      code.distortion 0 ≤ D + 2 * ε * (1 + B^2) ∧
      ∀ j : Fin K, j ≠ 0 → code.distortion j = N j / (P + N j) := by
  classical
  obtain ⟨base, _, _⟩ := exists_silent_gaussian_code (K := K) (k := k) (n := k + r) (N := N) hP.le
  let μ := base.prob
  let Xd (ω : base.Ω) := C.encoder (enc (base.S ω))
  let X (ω : base.Ω) := Fin.append (sqrt P • base.S ω) (Xd ω)
  let h (y : Fin (k + r) → ℝ) :=
    dec (C.decoder (gaussianRefinementSuffix y), (sqrt P)⁻¹ • gaussianRefinementPrefix y)
  let a (j : Fin K) (y : Fin (k + r) → ℝ) :=
    (sqrt P / (P + N j)) • gaussianRefinementPrefix y
  let g (j : Fin K) := if j = 0 then h else a j
  let encodeSource (s : Fin k → ℝ) := Fin.append (sqrt P • s) (C.encoder (enc s))
  have hDigital : Measurable (C.encoder ∘ enc) := (measurable_of_finite _).comp hEnc
  have hEncodeSource : Measurable encodeSource := by
    apply measurable_pi_iff.mpr
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro l
      simp only [encodeSource, Fin.append_left]
      have hScale : Measurable (fun x : Fin k → ℝ => sqrt P • x) := measurable_const_smul _
      exact (measurable_pi_apply l).comp hScale
    · intro l
      simp only [encodeSource, Fin.append_right]
      exact (measurable_pi_apply l).comp hDigital
  have hXd : Measurable Xd := hDigital.comp base.S_meas
  have hX : Measurable X := hEncodeSource.comp base.S_meas
  have hPrefixScale (a : ℝ) : Measurable (fun y : Fin (k + r) → ℝ =>
      a • (gaussianRefinementPrefix y : Fin k → ℝ)) :=
    (measurable_const_smul a).comp gaussianRefinementPrefix_measurable
  have hh : Measurable h :=
    hDec.comp ((C.measurable_decoder.comp gaussianRefinementSuffix_measurable).prodMk
      (hPrefixScale (sqrt P)⁻¹))
  have hg (j : Fin K) : Measurable (g j) := by
    by_cases hj : j = 0
    · simpa only [g, if_pos hj] using hh
    · simpa only [g, if_neg hj] using hPrefixScale (sqrt P / (P + N j))
  have hXdI : Integrable (fun ω => vecNormSq (Xd ω)) μ := by
    refine (integrable_const ((r : ℝ) * P)).mono'
      (measurable_vecNormSq.comp hXd).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (vecNormSq_nonneg _)]
    exact hPower (enc (base.S ω))
  have hXS (ω : base.Ω) : vecNormSq (X ω) = P * vecNormSq (base.S ω) + vecNormSq (Xd ω) := by
    dsimp only [X]
    rw [vecNormSq_append, vecNormSq_smul, sq_sqrt hP.le]
  have hXI : Integrable (fun ω => vecNormSq (X ω)) μ :=
    ((base.S_sq_int.const_mul P).add hXdI).congr (ae_of_all _ fun ω => (hXS ω).symm)
  have hXPower : (∫ ω, vecNormSq (X ω) ∂μ) / ((k + r : ℕ) : ℝ) ≤ P := by
    simp_rw [hXS]
    rw [integral_add (base.S_sq_int.const_mul P) hXdI, integral_const_mul, base.source_energy]
    have hBound := integral_mono hXdI (integrable_const _)
      (show ∀ ω, vecNormSq (Xd ω) ≤ (r : ℝ) * P from fun ω => hPower (enc (base.S ω)))
    rw [integral_const, probReal_univ, one_smul] at hBound
    refine (div_le_iff₀ (Nat.cast_pos.mpr (by omega : 0 < k + r))).mpr ?_
    push_cast
    linarith only [hBound]
  have hNoise (j : Fin K) := base.source_splitNoiseLaw j
  let ν (j : Fin K) := (awgnNoise k 1).prod (awgnNoise k (N j))
  let Left (j : Fin K) (ω : base.Ω) := (base.S ω, gaussianRefinementPrefix (base.Z j ω))
  let L (ω : base.Ω) := vecNormSq (base.S ω - h (X ω + base.Z 0 ω))
  have hLeft (j : Fin K) : MeasurePreserving (Left j) μ (ν j) :=
    (measurePreserving_fst (μ := ν j) (ν := awgnNoise r (N j))).comp (hNoise j)
  have hAnalog (j : Fin K) (ω : base.Ω) :
      a j (X ω + base.Z j ω) = (sqrt P / (P + N j)) •
        (sqrt P • base.S ω + gaussianRefinementPrefix (base.Z j ω)) := by
    funext i
    simp [a, X, gaussianRefinementPrefix]
  have hWeak (j : Fin K) :
      Integrable (fun ω => vecNormSq (base.S ω - a j (X ω + base.Z j ω))) μ ∧
      (∫ ω, vecNormSq (base.S ω - a j (X ω + base.Z j ω)) ∂μ) =
        (k : ℝ) * (N j / (P + N j)) := by
    obtain ⟨hInt, hEq⟩ := gaussianUncoded_risk k hP (hN j)
    simp_rw [hAnalog j]
    exact ⟨(hLeft j).integrable_comp_of_integrable hInt,
      (integral_comp_measurePreserving (hLeft j) hInt).trans hEq⟩
  let W (z : (Fin k → ℝ) × (Fin k → ℝ)) := (sqrt P)⁻¹ • (sqrt P • z.1 + z.2)
  let R (z : Fin M × ((Fin k → ℝ) × (Fin k → ℝ))) := dec (z.1, W z.2)
  have hW : Measurable W :=
    (measurable_const_smul (sqrt P)⁻¹).comp
      (((measurable_const_smul (sqrt P)).comp measurable_fst).add measurable_snd)
  have hR : Measurable R := hDec.comp (measurable_fst.prodMk (hW.comp measurable_snd))
  have hRcap (m : Fin M) (z : (Fin k → ℝ) × (Fin k → ℝ)) : vecNormSq (R (m, z)) ≤ (k : ℝ) * B^2 := by
    unfold vecNormSq
    calc
      _ ≤ ∑ _ : Fin k, B^2 := Finset.sum_le_sum fun i _ => by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hCap m (W z) i) 2
      _ = _ := by simp [nsmul_eq_mul]
  have hSE : Integrable (fun z : (Fin k → ℝ) × (Fin k → ℝ) => vecNormSq z.1) (ν 0) :=
    (measurePreserving_fst (μ := awgnNoise k 1) (ν := awgnNoise k (N 0))).integrable_comp_of_integrable
      (integrable_finsetSum _ fun i _ => Bridge.integrable_sq_coord_awgnNoise 1 i)
  obtain ⟨hLI, hRisk⟩ := gaussianRefinement_distortion_le (ν 0) C (N 0) hε
    (by positivity : 0 ≤ (k : ℝ) * B^2) hMax Prod.fst measurable_fst hSE
    (enc ∘ Prod.fst) (hEnc.comp measurable_fst) R hR hRcap
  have hLC : L = (fun z : ((Fin k → ℝ) × (Fin k → ℝ)) × (Fin r → ℝ) =>
      vecNormSq (z.1.1 - R (C.decoder (C.encoder (enc z.1.1) + z.2), z.1))) ∘
        (fun ω => (Left 0 ω, gaussianRefinementSuffix (base.Z 0 ω))) := by
    funext ω
    have hPre : gaussianRefinementPrefix (X ω + base.Z 0 ω) =
        sqrt P • base.S ω + gaussianRefinementPrefix (base.Z 0 ω) := by
      funext i
      simp [X, gaussianRefinementPrefix]
    have hPost : gaussianRefinementSuffix (X ω + base.Z 0 ω) =
        Xd ω + gaussianRefinementSuffix (base.Z 0 ω) := by
      funext i
      simp [X, gaussianRefinementSuffix]
    simp only [L, h, hPre, hPost, R, W, Left, Xd, Function.comp_apply]
  have hStrongI : Integrable L μ := hLC.symm ▸ (hNoise 0).integrable_comp_of_integrable hLI
  have hDist (j : Fin K) : Integrable (fun ω => vecNormSq (base.S ω - g j (X ω + base.Z j ω))) μ := by
    by_cases hj : j = 0
    · subst j
      simpa only [g, if_pos rfl, L] using hStrongI
    · simpa only [g, if_neg hj] using (hWeak j).1
  let code : JsccCode K P N k (k + r) :=
    { base with
      X := X
      g := g
      X_meas := hX
      g_meas := hg
      X_sq_int := hXI
      power_le := hXPower
      dist_sq_int := hDist
      indep_Z := fun j => ((base.indep_Z j).comp measurable_fst measurable_id).comp
        (measurable_id.prodMk hEncodeSource) measurable_id }
  refine ⟨code, ?_, fun j hj => ?_⟩
  · change (∫ ω, L ω ∂μ) / (k : ℝ) ≤ _
    have hPush : (∫ ω, L ω ∂μ) =
        ∫ z : ((Fin k → ℝ) × (Fin k → ℝ)) × (Fin r → ℝ),
          vecNormSq (z.1.1 - R (C.decoder (C.encoder (enc z.1.1) + z.2), z.1))
            ∂((ν 0).prod (awgnNoise r (N 0))) := by
      rw [hLC]
      exact integral_comp_measurePreserving (hNoise 0) hLI
    rw [hPush]
    have hSInt : (∫ z, vecNormSq (z.1 : Fin k → ℝ) ∂ν 0) = (k : ℝ) := by
      rw [← integral_comp_measurePreserving (hLeft 0) hSE]
      exact base.source_energy
    rw [hSInt] at hRisk
    have hk₀ : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    let nominal := ∫ z : (Fin k → ℝ) × (Fin k → ℝ), vecNormSq
      (z.1 - dec (enc z.1, (sqrt P)⁻¹ • (sqrt P • z.1 + z.2))) ∂ν 0
    let actual := ∫ z : ((Fin k → ℝ) × (Fin k → ℝ)) × (Fin r → ℝ),
      vecNormSq (z.1.1 - R (C.decoder (C.encoder (enc z.1.1) + z.2), z.1))
        ∂((ν 0).prod (awgnNoise r (N 0)))
    change actual ≤ nominal + ε * (2 * (k : ℝ) + 2 * ((k : ℝ) * B ^ 2)) at hRisk
    have hNBound : nominal ≤ D * (k : ℝ) := (div_le_iff₀ hk₀).mp hNom
    change actual / (k : ℝ) ≤ D + 2 * ε * (1 + B ^ 2)
    apply (div_le_iff₀ hk₀).mpr
    nlinarith only [hRisk, hNBound]
  · change (∫ ω, vecNormSq (base.S ω - g j (X ω + base.Z j ω)) ∂μ) / (k : ℝ) = _
    dsimp only [g]
    rw [if_neg hj, (hWeak j).2, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hk.ne')]

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
