import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.RealHalfNormalReference
import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.RealConverseAssembly
import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.RealTypicality
import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.SmallMagnitudeTails
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory ProbabilityTheory Matrix Set Filter Asymptotics Function InnerProductSpace
open scoped ENNReal Topology InnerProductSpace RealInnerProductSpace

namespace InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse

/-- Selection of the distortion and likelihood parameters for every rate
strictly below the real square-design threshold. -/
theorem real_converse_parameters (R : ℝ) (hR₀ : 0 ≤ R)
    (hR₁ : R < 1 - 1 / (2 * Real.log 2)) :
    let Δ := Real.log 2 - 1/2 - R * Real.log 2
    let η := Δ / 3
    0 < η ∧ η < 1/4 ∧
      ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1/2 ∧ binaryEntropyNats ρ ≤ η := by
  intro Δ η
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl' : Real.log 2 < 1 := by
    linarith [Real.log_lt_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num) (by norm_num)]
  have hΔ : 0 < Δ := by
    have h := mul_lt_mul_of_pos_right hR₁ hl
    have hrewrite : (1 - 1 / (2 * Real.log 2)) * Real.log 2 = Real.log 2 - 1/2 := by
      field_simp
    rw [hrewrite] at h
    dsimp [Δ]
    linarith
  have hη₀ : 0 < η := div_pos hΔ (by norm_num)
  have hη₁ : η < 1/4 := by
    have hp := mul_nonneg hR₀ hl.le
    dsimp [η, Δ]
    linarith
  have hzero : binaryEntropyNats 0 = 0 := by simp [binaryEntropyNats]
  have hcont : Continuous binaryEntropyNats := by
    have h : Continuous (fun ρ : ℝ => 1 - ρ) := continuous_const.sub continuous_id
    change Continuous (fun ρ : ℝ => -ρ * Real.log ρ - (1-ρ) * Real.log (1-ρ))
    simp_rw [neg_mul]
    exact Real.continuous_mul_log.neg.sub (Real.continuous_mul_log.comp h)
  obtain ⟨δ, hδ, hsmall⟩ := Metric.continuousAt_iff.mp hcont.continuousAt η hη₀
  let ρ := min (δ / 2) (1/4)
  have hρ₀ : 0 < ρ := lt_min (by positivity) (by norm_num)
  have hρ₁ : ρ < 1/2 := (min_le_right _ _).trans_lt (by norm_num)
  have hρδ : ρ < δ := (min_le_left _ _).trans_lt (by linarith)
  have he := hsmall (show dist ρ 0 < δ by simpa [Real.dist_eq, abs_of_pos hρ₀] using hρδ)
  rw [hzero, Real.dist_eq, sub_zero] at he
  exact ⟨hη₀, hη₁, ρ, hρ₀, hρ₁, (le_abs_self _).trans he.le⟩

/-- Explicit list size penalty with the manuscript's unrestricted message
alphabet up to the rate cutoff, for all finite dimensions. -/
theorem real_converse_rate_penalty {d M : ℕ} {R ρ : ℝ}
    (hM : (M : ℝ) ≤ (2 : ℝ) ^ (R * (d : ℝ)))
    (hρ : binaryEntropyNats ρ ≤ (Real.log 2 - 1/2 - R * Real.log 2) / 3) :
    let η := (Real.log 2 - 1/2 - R * Real.log 2) / 3
    Real.exp (-(d : ℝ) * (Real.log 2 - 1/2 - η)) *
      (2 * M * Real.exp (d * binaryEntropyNats ρ)) ≤ 2 * Real.exp (-η * d) := by
  intro η
  have hd : 0 ≤ (d : ℝ) := by positivity
  have hM' : (M : ℝ) ≤ Real.exp (R * (d : ℝ) * Real.log 2) := by
    simpa only [Real.rpow_def_of_pos (show (0 : ℝ) < 2 by norm_num), mul_comm (Real.log 2)] using hM
  calc
    _ ≤ Real.exp (-(d : ℝ) * (Real.log 2 - 1/2 - η)) *
        (2 * Real.exp (R * d * Real.log 2) * Real.exp (d * binaryEntropyNats ρ)) := by gcongr
    _ = 2 * Real.exp (-(d : ℝ) * (Real.log 2 - 1/2 - η) +
        (R * d * Real.log 2) + d * binaryEntropyNats ρ) := by
      rw [Real.exp_add, Real.exp_add]
      ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      have hh := mul_le_mul_of_nonneg_left hρ hd
      simp [η]
      nlinarith

/-- Conditional decoding bound at a fixed invertible square design, with the original
finite message alphabet and the manuscript's distortion-to-Hamming conversion. -/
theorem real_square_fixed_design_converse {d M : ℕ} (hd : 0 < d)
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.det ≠ 0)
    (encode : (Fin d → ℝ) → Fin M)
    (decode : (Fin d → ℝ) → Fin M → (Fin d → ℝ))
    (hdec : Measurable (fun a j i => signBit ((A *ᵥ decode a j) i)))
    {ρ C₀ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1/2) (hC₀ : 0 < C₀)
    (hOp : ∀ v : Fin d → ℝ, realEnergy (A *ᵥ v) ≤ C₀^2 * (d : ℝ) * realEnergy v)
    (η : ℝ) :
    let μ := stdRealGaussianVec d
    let folded (x : Fin d → ℝ) := realMagnitudeSign (A *ᵥ x)
    let good := realFoldedLikelihoodEvent A η
    let small := {x : Fin d → ℝ | ((Finset.univ.filter (fun i : Fin d =>
      |(A *ᵥ x) i| < (ρ / 8) * Real.sqrt d)).card : ℝ) ≤ ρ * d / 2}
    let success := {x : Fin d → ℝ | ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      realEnergy (decode (folded x).1 (encode x) - σ • x) ≤
        (ρ * (ρ/8)^2 / (2*C₀^2)) * d}
    μ success ≤ μ smallᶜ + (μ.map folded) goodᶜ +
      ENNReal.ofReal (Real.exp (-(d : ℝ) * (Real.log 2 - 1/2 - η)) *
        (2 * M * Real.exp (d * binaryEntropyNats ρ))) := by
  classical
  intro μ folded good small success
  let decSigns := fun a j i => signBit ((A *ᵥ decode a j) i)
  let r := ⌊ρ * (d : ℝ)⌋₊
  let T := {p : (Fin d → ℝ) × (Fin d → Fin 2) | p.2 ∈ realDecoderList (decSigns p.1) r}
  have hr : (r : ℝ) ≤ ρ * d := Nat.floor_le (by positivity)
  have hfolded : Measurable folded := measurable_realMagnitudeSign.comp
    (Matrix.toLin' A).continuous_of_finiteDimensional.measurable
  have hq : IsProbabilityMeasure (realHalfNormalReference d) :=
    isProbabilityMeasure_realHalfNormalReference hd
  have hBound := real_square_converse_likelihood_ratio (μ.map folded) (realHalfNormalReference d)
    decSigns hdec (good := good) (success := T) (measurableSet_realFoldedLikelihoodEvent A η) hρ₀ hρ₁ hr
    (real_folded_likelihood_measure_domination hd A hA η) (fun p hp => hp.2)
  have hT : MeasurableSet T := by
    let S := {p : (Fin M → Fin d → Fin 2) × (Fin d → Fin 2) | p.2 ∈ realDecoderList p.1 r}
    have hm : Measurable (fun p : (Fin d → ℝ) × (Fin d → Fin 2) => (decSigns p.1,p.2)) :=
      (hdec.comp measurable_fst).prodMk measurable_snd
    exact (Set.toFinite S).measurableSet.preimage hm
  let Z := {x : Fin d → ℝ | ∀ i, (A *ᵥ x) i ≠ 0}
  have hZ : μ Zᶜ = 0 := ae_iff.mp (ae_stdRealGaussianVec_image_nonzero A hA)
  have hsub : success ⊆ Zᶜ ∪ (smallᶜ ∪ folded ⁻¹' T) := by
    intro x hx
    by_cases hzero : x ∈ Z
    · by_cases hs : x ∈ small
      · right
        right
        classical
        obtain ⟨f, hf⟩ := real_square_sign_hamming hd A x (decode (folded x).1 (encode x))
          hρ₀ hC₀ hOp hs hzero hx
        have hdist : hammingDistVec (decSigns (folded x).1 (encode x))
            (fun i => if f then 1 - (folded x).2 i else (folded x).2 i) ≤ r := by
          exact (Nat.le_floor_iff (by positivity)).mpr hf
        change (folded x).2 ∈ realDecoderList (decSigns (folded x).1) r
        unfold realDecoderList
        apply Finset.mem_biUnion.mpr
        refine ⟨encode x, Finset.mem_univ _, ?_⟩
        change (folded x).2 ∈ Known.hammingBall (decSigns (folded x).1 (encode x)) r ∪
          Known.hammingBall (fun i => 1 - decSigns (folded x).1 (encode x) i) r
        cases f
        · exact Finset.mem_union_left _ (by
            rw [Known.mem_hammingBall]
            simpa only [Bool.false_eq_true, ite_false] using hdist)
        · apply Finset.mem_union_right
          rw [Known.mem_hammingBall]
          let b := decSigns (folded x).1 (encode x)
          let s := (folded x).2
          have he (k l : Fin 2) : (1 - k : Fin 2) ≠ l ↔ k ≠ (1 - l : Fin 2) := by decide +revert
          have heq : hammingDistVec (fun i => 1 - b i) s =
              hammingDistVec b (fun i => 1 - s i) := by
            unfold hammingDistVec
            congr 1
            ext i
            simp only [Finset.mem_filter, he]
          exact heq.le.trans (by simpa only [ite_true] using hdist)
      · exact Or.inr (Or.inl hs)
    · exact Or.inl hzero
  calc
    _ ≤ μ (Zᶜ ∪ (smallᶜ ∪ folded ⁻¹' T)) := measure_mono hsub
    _ ≤ μ Zᶜ + μ (smallᶜ ∪ folded ⁻¹' T) := measure_union_le _ _
    _ ≤ μ smallᶜ + (μ.map folded) T := by
      rw [hZ, zero_add, Measure.map_apply hfolded hT]
      exact measure_union_le _ _
    _ ≤ _ := by rw [add_assoc]; exact add_le_add_right hBound _

/-- Restricting the independent sensing rows to an injectively selected set
has exactly the product law on the selected rows. -/
theorem measurePreserving_iid_rows_restrict {m d : ℕ} {F : Type*}
    [MeasurableSpace F] (μ : Measure F) [IsProbabilityMeasure μ]
    (e : Fin m ↪ Fin d) :
    MeasurePreserving (fun (A : Fin d → F) i => A (e i))
      (Measure.pi (fun _ : Fin d => μ)) (Measure.pi (fun _ : Fin m => μ)) := by
  classical
  let f (A : Fin d → F) (i : Fin m) := A (e i)
  have hf : Measurable f := Measurable.of_eval fun i => measurable_pi_apply (e i)
  refine ⟨hf, (Measure.pi_eq fun s hs => ?_).symm⟩
  let S := Function.extend e s (fun _ => Set.univ)
  have hp : f ⁻¹' Set.univ.pi s = Set.univ.pi S := by
    ext A
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · intro h i
      by_cases he : ∃ j : Fin m, e j = i
      · obtain ⟨j, rfl⟩ := he
        rw [show S (e j) = s j from e.injective.extend_apply _ _ j]
        exact h j
      · rw [show S i = Set.univ from Function.extend_apply' _ _ _ he]
        exact Set.mem_univ _
    · intro h i
      have H := h (e i)
      rw [show S (e i) = s i from e.injective.extend_apply _ _ i] at H
      exact H
  rw [Measure.map_apply hf (MeasurableSet.univ_pi hs), hp, Measure.pi_pi]
  have hS (i : Fin d) : μ (S i) = Function.extend e (fun j => μ (s j)) (fun _ => 1) i := by
    by_cases he : ∃ j : Fin m, e j = i
    · obtain ⟨j, rfl⟩ := he
      rw [show S (e j) = s j from e.injective.extend_apply _ _ j, e.injective.extend_apply]
    · rw [show S i = Set.univ from Function.extend_apply' _ _ _ he, Function.extend_apply' _ _ _ he,
        measure_univ]
  simp_rw [hS]
  exact Finset.prod_extend_one_of_injective _ e.injective (fun _ => Finset.mem_univ _)

/-- The success probability of the padded square design equals that of its
first rows whenever the encoding and reconstruction ignore the added rows. -/
theorem iid_square_padding_preserves_success {m d : ℕ} {F X : Type*}
    [MeasurableSpace F] [MeasurableSpace X] (μ : Measure F) (ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hm : m ≤ d) (S : Set ((Fin m → F) × X)) (hS : MeasurableSet S) :
    ((Measure.pi (fun _ : Fin d => μ)).prod ν)
      ((fun (p : (Fin d → F) × X) => (fun i => p.1 (Fin.castLE hm i), p.2)) ⁻¹' S) =
      ((Measure.pi (fun _ : Fin m => μ)).prod ν) S := by
  let e : Fin m ↪ Fin d := ⟨Fin.castLE hm, Fin.castLE_injective _⟩
  have h := (measurePreserving_iid_rows_restrict μ e).prod (MeasurePreserving.id ν)
  exact h.measure_preimage hS.nullMeasurableSet

/-- At each fixed nonzero signal, the normalized sensing energy has the
chi-square law of the number of rows. -/
theorem real_fixed_signal_sensing_energy_law {m d : ℕ} (hm : 1 ≤ m)
    (x : EuclideanSpace ℝ (Fin d)) (hx : x ≠ 0) :
    (Measure.pi (fun _ : Fin m => stdGaussian (EuclideanSpace ℝ (Fin d)))).map
      (fun a => ‖realSensingMap a x‖^2 / ‖x‖^2) = gammaMeasure ((m : ℝ) / 2) (1 / 2) := by
  let E := EuclideanSpace ℝ (Fin d)
  let Y := EuclideanSpace ℝ (Fin m)
  let τ : Measure E := stdGaussian E
  let ν := Measure.pi (fun _ : Fin m => τ)
  let v := ‖x‖⁻¹ • x
  let r (a : E) := ⟪v, a⟫_ℝ
  let g (a : Fin m → E) (i : Fin m) := r (a i)
  let j : (Fin m → ℝ) → Y := WithLp.toLp 2
  let W (y : Y) : ℝ := ‖y‖^2
  have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hv : ‖v‖ = 1 := by
    change ‖‖x‖⁻¹ • x‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hxp.le), inv_mul_cancel₀ hxp.ne']
  have hr : Measurable r := (innerSL ℝ v).continuous.measurable
  have hτ : τ.map r = gaussianReal 0 1 := stdGaussian_map_real_inner_unit hv
  have hg : Measurable g := Measurable.of_eval fun i => hr.comp (measurable_pi_apply i)
  have hgmap : ν.map g = Measure.pi (fun _ : Fin m => gaussianReal 0 1) :=
    (measurePreserving_pi (fun _ : Fin m => τ) (fun _ => gaussianReal 0 1)
      (fun _ => ⟨hr, hτ⟩)).map_eq
  have hj : Measurable j := by change Measurable (WithLp.toLp 2 : (Fin m → ℝ) → Y); fun_prop
  have hjf : (ν.map g).map j = stdGaussian Y := hgmap ▸ map_pi_eq_stdGaussian
  have hw : Measurable W := continuous_id.norm.measurable.pow_const 2
  have he (a : Fin m → E) : (realSensingMap a) v = j (g a) := by
    apply PiLp.ext
    intro i
    change ⟪a i, v⟫_ℝ = ⟪v, a i⟫_ℝ
    exact real_inner_comm _ _
  have hp (a : Fin m → E) : ‖realSensingMap a x‖^2 / ‖x‖^2 = W (j (g a)) := by
    rw [← he]
    change _ = ‖realSensingMap a (‖x‖⁻¹ • x)‖^2
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hxp.le)]
    ring
  have hh : (fun a : Fin m → E => ‖realSensingMap a x‖^2 / ‖x‖^2) = W ∘ (j ∘ g) :=
    funext hp
  rw [hh]
  change ν.map (W ∘ (j ∘ g)) = _
  rw [← Measure.map_map hw (hj.comp hg), ← Measure.map_map hj hg, hjf]
  simpa [Y, W] using stdGaussian_map_norm_sq (E := Y) (by simpa [Y] using hm)

/-- Relative concentration of raw sensing energy for the actual Gaussian signal and design. -/
theorem real_sensing_energy_difference_tail {d : ℕ} (hd : 1 ≤ d) {η : ℝ}
    (hη : 0 < η) (hη' : η ≤ 2) :
    let E := EuclideanSpace ℝ (Fin d)
    let μ := stdGaussian E
    let ν := Measure.pi (fun _ : Fin d => stdGaussian E)
    (μ.prod ν) {p : E × (Fin d → E) |
      η * (d : ℝ) < |‖realSensingMap p.2 p.1‖^2 / (d : ℝ) - ‖p.1‖^2|} ≤
      ENNReal.ofReal (Real.exp (-((d : ℝ) / 2) * (1 - Real.log 2))) +
        ENNReal.ofReal (2 * Real.exp (-((d : ℝ) * (η/2)^2 / 8))) := by
  intro E μ ν
  let S := {p : E × (Fin d → E) |
    η * (d : ℝ) < |‖realSensingMap p.2 p.1‖^2 / (d : ℝ) - ‖p.1‖^2|}
  let B := {x : E | 2 * (d : ℝ) < ‖x‖^2}
  have hdR : (0 : ℝ) < d := by positivity
  have hS : MeasurableSet S := by
    have hf : Measurable (fun p : E × (Fin d → E) => realSensingMap p.2 p.1) := by
      dsimp [E, realSensingMap]
      fun_prop
    exact measurableSet_lt measurable_const (continuous_abs.measurable.comp ((hf.norm.pow_const 2 |>.div_const _).sub
      (measurable_fst.norm.pow_const 2)))
  have hB : MeasurableSet B := measurableSet_lt measurable_const (measurable_id.norm.pow_const 2)
  have hν (x : E) (hx : x ∉ B) :
      ν (Prod.mk x ⁻¹' S) ≤ ENNReal.ofReal (2 * Real.exp (-((d : ℝ) * (η/2)^2 / 8))) := by
    by_cases hzero : x = 0
    · subst x
      have he : Prod.mk (0 : E) ⁻¹' S = ∅ := by
        ext a
        simp [S, not_lt_of_ge (mul_nonneg hη.le hdR.le)]
      simp [he]
    have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hzero
    let f (a : Fin d → E) := ‖realSensingMap a x‖^2 / ‖x‖^2
    let T : Set ℝ := {y | (η/2) * d < |y - d|}
    have hf : Measurable f := by dsimp [f,E,realSensingMap]; fun_prop
    have hT : MeasurableSet T :=
      measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_id.sub_const _))
    have hsub : Prod.mk x ⁻¹' S ⊆ f ⁻¹' T := by
      intro a ha
      change η * (d : ℝ) < |‖realSensingMap a x‖^2 / (d : ℝ) - ‖x‖^2| at ha
      change (η/2) * (d : ℝ) < |f a - d|
      have heq : ‖realSensingMap a x‖^2 / (d : ℝ) - ‖x‖^2 =
          (‖x‖^2 / (d : ℝ)) * (f a - d) := by
        dsimp [f]
        field_simp
      rw [heq, abs_mul, abs_of_nonneg (by positivity)] at ha
      have hxB : ‖x‖^2 ≤ 2 * (d : ℝ) := le_of_not_gt hx
      have hr : ‖x‖^2 / (d : ℝ) ≤ 2 := (div_le_iff₀ hdR).mpr hxB
      linarith only [ha, mul_le_mul_of_nonneg_right hr (abs_nonneg (f a - d))]
    refine (measure_mono hsub).trans ?_
    rw [← Measure.map_apply hf hT, real_fixed_signal_sensing_energy_law hd x hzero]
    exact chiSq_two_sided_tail_le hd (by linarith) (by linarith)
  have hμ : μ B ≤ ENNReal.ofReal (Real.exp (-((d : ℝ) / 2) * (1 - Real.log 2))) := by
    have H := chiSq_upper_tail_le hd (t := 1) (by norm_num)
    have hnorm : (stdGaussian E).map (fun y : E => ‖y‖^2) =
        gammaMeasure ((d : ℝ) / 2) (1 / 2) := by
      simpa [E] using stdGaussian_map_norm_sq (E := E) (by simpa [E] using hd)
    rw [← hnorm, Measure.map_apply (by fun_prop) measurableSet_Ici] at H
    have hs : B ⊆ (fun y : E => ‖y‖^2) ⁻¹' Ici ((1 + 1) * (d : ℝ)) := by
      intro y hy
      change 2 * (d : ℝ) < ‖y‖^2 at hy
      simpa only [one_add_one_eq_two, Set.mem_preimage, Set.mem_Ici] using hy.le
    exact (measure_mono hs).trans (by simpa only [one_add_one_eq_two] using H)
  exact (product_event_le_bad_add_conditional μ ν hS hB hν).trans (add_le_add_left hμ _)

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns : Name := `InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf name && info.isTheorem then
      for dependency in ← collectAxioms name do
        unless allowed.contains dependency do
          throwError "{name} depends on disallowed axiom {dependency}"

end InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse
