import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianCompressionCoefficientLimit
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianCompressionRhs

/-! The upper-semicontinuous Gronwall integrand under a fixed-path parameter limit. -/

noncomputable section

open Filter MeasureTheory Set Real
open scoped ENNReal Topology

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- A fixed admissible path under varying bandwidth and distortions has a
pointwise upper bound for the limit superior of the exact right integrand. -/
theorem compressionRhsIntegrand_limsup_le {c w : ℝ} {p : ℝ × ℝ × ℝ}
    {pSeq : ℕ → ℝ × ℝ × ℝ} {T : ℝ} {TSeq : ℕ → ℝ}
    (hc₀ : 0 < c) (hc₁ : c < 1) (hw : 0 < w)
    (hP : Tendsto pSeq atTop (𝓝 p))
    (hDomain : insert p (range pSeq) ⊆ varianceExtremaDomain)
    (hT : Tendsto TSeq atTop (𝓝 T)) (hT₀ : 0 ≤ T)
    (sub : AdmissibleSubsolution p.1 c p.2.2 p.2.1 w)
    (v : ∀ n, AdmissibleSubsolution (pSeq n).1 c (pSeq n).2.2 (pSeq n).2.1 w)
    (hPath : ∀ n, (v n).u = sub.u) {s : ℝ} (hs : s ∈ Ioc 0 w) :
    limsup (fun n => ENNReal.ofReal (compressionRhsIntegrand (v n) (TSeq n) s)) atTop ≤
      ENNReal.ofReal (compressionRhsIntegrand sub T s) := by
  let J := Ioc s w
  let μ := (volume : Measure ℝ).restrict J
  have hp : p ∈ varianceExtremaDomain := hDomain (mem_insert _ _)
  have hpn (n : ℕ) : pSeq n ∈ varianceExtremaDomain := hDomain (Or.inr ⟨n, rfl⟩)
  have hLam := sub.lam_integrable_actual hp.1 hp.2.1 hc₀ hc₁ hw
  have hLamN (n : ℕ) := (v n).lam_integrable_actual (hpn n).1 (hpn n).2.1 hc₀ hc₁ hw
  have hJ : J ⊆ Ioc 0 w := Ioc_subset_Ioc_left hs.1.le
  have hLs : Integrable sub.lam μ := hLam.mono_set hJ
  have hLsn (n : ℕ) : Integrable (v n).lam μ := (hLamN n).mono_set hJ
  have hNonneg {r : ℝ × ℝ × ℝ} (hr : r ∈ varianceExtremaDomain)
      (u : AdmissibleSubsolution r.1 c r.2.2 r.2.1 w) : 0 ≤ᵐ[μ] u.lam := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := s) (b := w))]
      with a ha
    exact (lambdaPsi0_supergradient hr.1 hr.2.1 hc₀ hc₁ (hJ ha).1.le (u.u_gt_d a (hJ ha))).1
  have hLower : ∀ᵐ a ∂μ, (sub.lam a : EReal) ≤
      liminf (fun n => ((v n).lam a : EReal)) atTop := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := s) (b := w))]
      with a ha
    exact sub.lam_liminf_ge_of_same_path hc₀ hc₁ hP hDomain v hPath (hJ ha)
  have hWeight := limsup_ofReal_exp_neg_integral_le hLsn hLs
    (fun n => hNonneg (hpn n) (v n)) (hNonneg hp sub) hLower
  have hExp := sub.W_ratio_eq_exp_neg_integral hLam ⟨hs.1.le, hs.2⟩
  have hExpN (n : ℕ) := (v n).W_ratio_eq_exp_neg_integral (hLamN n) ⟨hs.1.le, hs.2⟩
  change limsup (fun n => ENNReal.ofReal (exp (-(∫ a in J, (v n).lam a)))) atTop ≤
    ENNReal.ofReal (exp (-(∫ a in J, sub.lam a))) at hWeight
  dsimp only [J] at hWeight
  simp_rw [← hExpN, ← hExp] at hWeight
  have hPow := Monotone.map_limsup_of_continuousAt (F := atTop)
    (show Monotone (fun x : ℝ≥0∞ => x ^ (2 : ℕ)) from fun _ _ hxy => pow_le_pow_left' hxy 2)
    (fun n => ENNReal.ofReal ((v n).W s / (v n).W w)) (ENNReal.continuous_pow 2).continuousAt
  have hRatioNonneg {r : ℝ × ℝ × ℝ} (path : AdmissibleSubsolution r.1 c r.2.2 r.2.1 w) :
      0 ≤ path.W s / path.W w := div_nonneg (exp_pos _).le (exp_pos _).le
  have hWeightSq :
      limsup (fun n => ENNReal.ofReal (((v n).W s / (v n).W w) ^ 2)) atTop ≤
        ENNReal.ofReal ((sub.W s / sub.W w) ^ 2) := by
    simp_rw [fun n => ENNReal.ofReal_pow (hRatioNonneg (v n)) 2,
      ENNReal.ofReal_pow (hRatioNonneg sub) 2]
    have hPowEq : (limsup (fun n => ENNReal.ofReal ((v n).W s / (v n).W w)) atTop) ^ 2 =
        limsup (fun n => (ENNReal.ofReal ((v n).W s / (v n).W w)) ^ 2) atTop := hPow
    rw [← hPowEq]
    exact pow_le_pow_left' hWeight 2
  have hPos : 0 < (1 + s * (1 - c)) / (1 + s) :=
    div_pos (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hs.1.le (sub_nonneg.mpr hc₁.le)))
      (add_pos_of_pos_of_nonneg zero_lt_one hs.1.le)
  have hFst : Tendsto (fun n => (pSeq n).1) atTop (𝓝 p.1) :=
    continuous_fst.continuousAt.tendsto.comp hP
  have hD : Tendsto (fun n => dFn (pSeq n).1 c s) atTop (𝓝 (dFn p.1 c s)) := by
    simp_rw [dFn_eq_ratio_rpow hc₁ hs.1.le]
    exact (Real.continuousAt_const_rpow hPos.ne').tendsto.comp hFst
  have hFrac : Tendsto (fun n => (1 / (1 + s)) * (1 - dFn (pSeq n).1 c s / (1 + TSeq n)))
      atTop (𝓝 ((1 / (1 + s)) * (1 - dFn p.1 c s / (1 + T)))) :=
    (tendsto_const_nhds.sub (hD.div (tendsto_const_nhds.add hT) (by positivity))).const_mul _
  simpa only [compressionRhsIntegrand, mul_assoc] using
    limsup_ofReal_mul_of_tendsto (fun _ => sq_nonneg _) (sq_nonneg _) hWeightSq hFrac

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
