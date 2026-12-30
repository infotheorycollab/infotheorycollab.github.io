import InfoTheory.PaperProofs.GaussianIcWeakGainSumrateSupport.DensityDivergence

/-!
# Entropy inequalities for Gaussian-smoothed laws

Submodularity (data processing), the correlated interference-genie inequality, scaling,
degradedness and Gaussian maximum entropy, for arbitrary finite-second-moment inputs.
-/

noncomputable section
set_option linter.unusedSectionVars false
namespace InfoTheory.PaperProofs.GaussianIcWeakGainSumrate

open MeasureTheory ProbabilityTheory Real InfoTheory.Bridge InformationTheory
open scoped ENNReal NNReal

variable {n : ℕ} {μ ν μ₁ μ₂ : Measure (Vec n)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]

lemma out_int {t : ℝ} (ht : 0 < t) (h : Integrable sqn μ) :
    ∫ y, log (dens μ t y) ∂(out μ t) = -H μ t := by rw [H, neg_neg]

lemma klDiv_prod_same {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (R : Measure β)
    [IsProbabilityMeasure R] : klDiv (P.prod R) (Q.prod R) = klDiv P Q := by
  rw [← Measure.compProd_const, ← Measure.compProd_const, klDiv_compProd_left]

/-- `h(X₁+X₂+√t Z) + h(√t Z) ≤ h(X₁+√t Z) + h(X₂+√t Z)`. -/
theorem H_submodular {t : ℝ} (ht : 0 < t) (h₁ : Integrable sqn μ₁) (h₂ : Integrable sqn μ₂) :
    H (μ₁ ∗ μ₂) t + h0 n t ≤ H μ₁ t + H μ₂ t := by
  let g : (Vec n × Vec n) × Vec n → Vec n × Vec n := fun p => (p.1.1, p.1.2 + p.2)
  have hg : Measurable g := by fun_prop
  have gP : ((jl μ₁ (awgnNoise n t)).prod μ₂).map g = jl μ₁ (out μ₂ t) := by
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [lintegral_map hf hg, lintegral_prod _ (by fun_prop), jl, lintegral_map (by fun_prop)
      (by fun_prop), lintegral_prod _ (by fun_prop), jl, lintegral_map hf (by fun_prop),
      lintegral_prod _ (by fun_prop)]
    refine lintegral_congr fun x => ?_
    rw [out, Measure.conv_comm, Measure.lintegral_conv (by fun_prop)]
    simp [g, add_assoc]
  have gQ : ((μ₁.prod (out μ₁ t)).prod μ₂).map g = μ₁.prod (out μ₁ t ∗ μ₂) := by
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [lintegral_map hf hg, lintegral_prod _ (by fun_prop), lintegral_prod _ (by fun_prop),
      lintegral_prod _ (by fun_prop)]
    refine lintegral_congr fun x => ?_
    rw [Measure.lintegral_conv (by fun_prop)]
  have oc : out μ₁ t ∗ μ₂ = μ₁ ∗ out μ₂ t := by
    rw [Measure.conv_comm, conv_out, conv_out, Measure.conv_comm μ₂]
  have a := mi_noise ht h₁
  have b := mi_out ht h₁ h₂
  have k := klDiv_map_le ((jl μ₁ (awgnNoise n t)).prod μ₂) ((μ₁.prod (out μ₁ t)).prod μ₂) hg
  rw [gP, gQ, klDiv_prod_same, oc] at k
  have := ENNReal.toReal_mono a.1 k
  rw [a.2, b.2] at this
  linarith

lemma noise_scale (c : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (awgnNoise n t).map (fun z => c • z) = awgnNoise n (c ^ 2 * t) := by
  have h := Measure.pi_map_pi (μ := fun _ : Fin n => gaussianReal 0 t.toNNReal)
    (f := fun _ x => c * x) (fun _ => by fun_prop)
  unfold awgnNoise
  have e : (gaussianReal 0 t.toNNReal).map (fun x => c * x) =
      gaussianReal 0 (c ^ 2 * t).toNNReal := by
    rw [gaussianReal_map_const_mul, mul_zero]
    congr 1
    ext
    simp [Real.coe_toNNReal _ ht, Real.coe_toNNReal _ (mul_nonneg (sq_nonneg c) ht)]
  simp_rw [e] at h
  rw [← h]
  rfl

lemma noise_out_scale {d e : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e) (k : ℝ) :
    ((awgnNoise n d).prod (out μ e)).map (fun p => p.2 + k • p.1) = out μ (e + k ^ 2 * d) := by
  rw [← out_noise he (by positivity), ← noise_scale k hd]
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf (by fun_prop), lintegral_prod_symm _ (by fun_prop),
    Measure.lintegral_conv hf]
  refine lintegral_congr fun x => ?_
  rw [lintegral_map (by fun_prop) (by fun_prop)]

/-- Correlated interference-genie inequality.  With `T = X₂ + √e Z'`, `Δ = √d Z''`, the output
`X₁ + T + (1-c)Δ` is jointly observed with `T - cΔ`. -/
theorem H_genie {d e : ℝ} (hd : 0 < d) (he : 0 < e) (c : ℝ)
    (h₁ : Integrable sqn μ₁) (h₂ : Integrable sqn μ₂) :
    H (μ₁ ∗ μ₂) (e + (1 - c) ^ 2 * d) - H μ₂ (e + (1 - c) ^ 2 * d) ≤
      H μ₁ d - h0 n d + (H μ₂ (e + c ^ 2 * d) - H μ₂ e) := by
  set s := e + c ^ 2 * d with hs
  set t := e + (1 - c) ^ 2 * d with ht
  have s0 : 0 < s := by positivity
  have t0 : 0 < t := by positivity
  let B := μ₁.prod ((awgnNoise n d).prod (out μ₂ e))
  let Φ : Vec n × Vec n × Vec n → Vec n × Vec n × Vec n :=
    fun p => (p.1, p.1 + p.2.1, p.2.2 + (-c) • p.2.1)
  have hΦ : Measurable Φ := by fun_prop
  let P := B.map Φ
  let Q := μ₁.prod ((out μ₁ d).prod (out μ₂ s))
  have dm := (measurable_dens (μ := μ₂) e)
  have dP : HasDens (μ₁.prod (volume.prod volume)) P
      fun p => gd d (p.2.1 - p.1) * dens μ₂ e (p.2.2 + c • (p.2.1 - p.1)) := by
    refine ⟨by fun_prop, fun p => mul_pos (gd_pos hd _) (dens_pos he h₂ _), ?_⟩
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [lintegral_map hf hΦ, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf,
      lintegral_prod _ (by fun_prop), lintegral_prod _ (by fun_prop)]
    refine lintegral_congr fun x => ?_
    rw [lintegral_prod _ (by fun_prop), lintegral_prod _ (by fun_prop), noise_eq hd,
      lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop),
      ← lintegral_add_left_eq_self _ (-x)]
    refine lintegral_congr fun y => ?_
    simp only [Pi.mul_apply]
    rw [out_eq he, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop),
      ← lintegral_const_mul _ (by fun_prop), ← lintegral_add_right_eq_self _ (c • (y - x))]
    refine lintegral_congr fun w => ?_
    simp only [Pi.mul_apply, Φ]
    rw [ENNReal.ofReal_mul (gd_pos hd _).le, mul_assoc, neg_add_eq_sub, add_sub_cancel, neg_smul,
      add_neg_cancel_right]
  have dQ : HasDens (μ₁.prod (volume.prod volume)) Q
      fun p => dens μ₁ d p.2.1 * dens μ₂ s p.2.2 := by
    refine ⟨by fun_prop, fun p => mul_pos (dens_pos hd h₁ _) (dens_pos s0 h₂ _), ?_⟩
    change μ₁.prod ((out μ₁ d).prod (out μ₂ s)) = _
    rw [out_eq hd, out_eq s0, prod_withDensity (by fun_prop) (by fun_prop),
      prod_withDensity_right (by fun_prop)]
    congr 1
    funext p
    rw [ENNReal.ofReal_mul (dens_pos hd h₁ _).le]
  let g : Vec n × Vec n × Vec n → Vec n × Vec n := fun p => (p.1, p.2.1 + p.2.2)
  have hg : Measurable g := by fun_prop
  have gP : P.map g = jl μ₁ (out μ₂ t) := by
    rw [Measure.map_map hg hΦ, ht, ← noise_out_scale hd.le he.le (1 - c)]
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [lintegral_map hf (hg.comp hΦ), lintegral_prod _ (by fun_prop), jl,
      lintegral_map hf (by fun_prop), lintegral_prod _ (by fun_prop)]
    refine lintegral_congr fun x => ?_
    rw [lintegral_map (by fun_prop) (by fun_prop)]
    refine lintegral_congr fun w => ?_
    simp only [Function.comp, g, Φ]
    congr 2
    rw [sub_smul, one_smul, neg_smul]; abel
  have gQ : Q.map g = μ₁.prod (out μ₁ d ∗ out μ₂ s) := by
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [lintegral_map hf hg, lintegral_prod _ (by fun_prop), lintegral_prod _ (by fun_prop)]
    refine lintegral_congr fun x => ?_
    rw [Measure.lintegral_conv (by fun_prop), lintegral_prod _ (by fun_prop)]
  -- marginals
  have m1 : P.map (fun p => p.2.1 - p.1) = awgnNoise n d := by
    rw [Measure.map_map (by fun_prop) hΦ]
    have : (fun p : Vec n × Vec n × Vec n => p.2.1 - p.1) ∘ Φ = Prod.fst ∘ Prod.snd := by
      funext p; simp [Φ]
    rw [this, ← Measure.map_map (by fun_prop) (by fun_prop), measurePreserving_snd.map_eq,
      measurePreserving_fst.map_eq]
  have m2 : P.map (fun p => p.2.2 + c • (p.2.1 - p.1)) = out μ₂ e := by
    rw [Measure.map_map (by fun_prop) hΦ]
    have : (fun p : Vec n × Vec n × Vec n => p.2.2 + c • (p.2.1 - p.1)) ∘ Φ =
        Prod.snd ∘ Prod.snd := by
      funext p; simp [Φ]
    rw [this, ← Measure.map_map (by fun_prop) (by fun_prop), measurePreserving_snd.map_eq,
      measurePreserving_snd.map_eq]
  have m3 : P.map (fun p => p.2.1) = out μ₁ d := by
    rw [Measure.map_map (by fun_prop) hΦ]
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    change _ = ∫⁻ a, f a ∂(μ₁ ∗ awgnNoise n d)
    rw [lintegral_map hf (by fun_prop), lintegral_prod _ (by fun_prop),
      Measure.lintegral_conv hf]
    refine lintegral_congr fun x => ?_
    rw [lintegral_prod _ (by fun_prop)]
    simp [Φ]
  have m4 : P.map (fun p => p.2.2) = out μ₂ s := by
    rw [Measure.map_map (by fun_prop) hΦ, hs]
    have : (fun p : Vec n × Vec n × Vec n => p.2.2) ∘ Φ =
        (fun p : Vec n × Vec n => p.2 + (-c) • p.1) ∘ Prod.snd := rfl
    rw [this, ← Measure.map_map (by fun_prop) (by fun_prop), measurePreserving_snd.map_eq,
      noise_out_scale hd.le he.le, neg_sq]
  have i1 := push_integrable (P := P) (by fun_prop) m1 (gd_nice hd).meas.log
    ((gd_nice hd).integrable (noise_sqn d))
  have i2 := push_integrable (P := P) (by fun_prop) m2 (dens_nice he h₂).meas.log
    ((dens_nice he h₂).integrable (out_sqn h₂ e))
  have i3 := push_integrable (P := P) (by fun_prop) m3 (dens_nice hd h₁).meas.log
    ((dens_nice hd h₁).integrable (out_sqn h₁ d))
  have i4 := push_integrable (P := P) (by fun_prop) m4 (dens_nice s0 h₂).meas.log
    ((dens_nice s0 h₂).integrable (out_sqn h₂ s))
  have ep : (fun p : Vec n × Vec n × Vec n => log (gd d (p.2.1 - p.1) *
      dens μ₂ e (p.2.2 + c • (p.2.1 - p.1)))) = fun p => log (gd d (p.2.1 - p.1)) +
      log (dens μ₂ e (p.2.2 + c • (p.2.1 - p.1))) := by
    funext p; exact log_mul (gd_pos hd _).ne' (dens_pos he h₂ _).ne'
  have eq : (fun p : Vec n × Vec n × Vec n => log (dens μ₁ d p.2.1 * dens μ₂ s p.2.2)) =
      fun p => log (dens μ₁ d p.2.1) + log (dens μ₂ s p.2.2) := by
    funext p; exact log_mul (dens_pos hd h₁ _).ne' (dens_pos s0 h₂ _).ne'
  have k1 := kl_dens dP dQ (by rw [ep]; exact i1.add i2) (by rw [eq]; exact i3.add i4)
  rw [ep, eq, integral_add i1 i2, integral_add i3 i4,
    push_integral (P := P) (by fun_prop) m1 (gd_nice hd).meas.log,
    push_integral (P := P) (by fun_prop) m2 (dens_nice he h₂).meas.log,
    push_integral (P := P) (by fun_prop) m3 (dens_nice hd h₁).meas.log,
    push_integral (P := P) (by fun_prop) m4 (dens_nice s0 h₂).meas.log,
    noise_entropy hd, out_int he h₂, out_int hd h₁, out_int s0 h₂] at k1
  have h₁₂ := conv_sqn h₁ h₂
  have ds : 0 < d + s := by positivity
  have oR : out μ₁ d ∗ out μ₂ s = out (μ₁ ∗ μ₂) (d + s) := out_conv_out hd.le s0.le
  have k2 := mi_general (out_dens t0 h₂) (dens_nice t0 h₂) (out_sqn h₂ t) h₁
    (R := out (μ₁ ∗ μ₂) (d + s)) (out_dens ds h₁₂) (dens_nice ds h₁₂)
  have k3 := gibbs (out_dens t0 h₁₂) (out_dens ds h₁₂)
    ((dens_nice t0 h₁₂).integrable (out_sqn h₁₂ t)) ((dens_nice ds h₁₂).integrable (out_sqn h₁₂ t))
  have k := klDiv_map_le P Q hg
  rw [gP, gQ, oR] at k
  have := ENNReal.toReal_mono k1.1 k
  rw [k1.2, k2.2, conv_out, out_int t0 h₂] at this
  rw [out_int t0 h₁₂] at k3
  linarith

end InfoTheory.PaperProofs.GaussianIcWeakGainSumrate
end
