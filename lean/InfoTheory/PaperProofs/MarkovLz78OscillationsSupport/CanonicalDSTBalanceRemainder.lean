import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.CanonicalDSTBalanceStrip
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.ComplexBalanceTaylor
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.ComplexBalanceStripThreshold

/-! The actual complex fixed point gives the Taylor expansion of the
redundancy balance objective and a uniform `ω⁻²` remainder. -/

noncomputable section

open Complex Set

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- The linear coefficient vector at the common mark mean. -/
def canonicalBalanceEll {s : ℕ} (M : PosMarkov s) (j : Fin s) : ℝ :=
  Real.log (canonicalMarkMean M j) + M.entropyRate * M.fundCol j

/-- The part of the leading approximation carrying the nonzero harmonics. -/
def canonicalBalanceLinear {s : ℕ} (M : PosMarkov s) (d : ℝ) (z : ℂ) : ℂ :=
  ∑ i, (canonicalMarkMean M i : ℂ) * (canonicalDepthStrip M d i
    (z + Complex.log (canonicalMarkMean M i : ℂ)) +
      ∑ j, canonicalMarkStrip M d i j (z + Complex.log (canonicalMarkMean M i : ℂ)) * (canonicalBalanceEll M j : ℂ))

/-- The constant term of the balance expansion. -/
def canonicalBalanceBase {s : ℕ} (M : PosMarkov s) : ℝ :=
  M.entropyRate * canonicalDepthMean M + ∑ i, canonicalMarkMean M i * canonicalBalanceEll M i

/-- The full objective on the complex strip minus its constant and
linear approximation. -/
def canonicalBalanceRemainder {s : ℕ} (M : PosMarkov s) (d : ℝ)
    (q : ℂ → Fin s → ℂ) (z : ℂ) : ℂ :=
  (∑ i, q z i * (Complex.log (q z i) + ((M.entropyRate * M.fundCol i : ℝ) : ℂ) +
    canonicalDepthStrip M d i (z + Complex.log (q z i)))) -
      ((∑ i, canonicalMarkMean M i * canonicalBalanceEll M i : ℝ) : ℂ) - canonicalBalanceLinear M d z

private theorem norm_canonicalBalanceEll_le {s : ℕ} (M : PosMarkov s) (hJ : JansonScalarRenewalInput)
    {e : ℝ} (he : 0 < e) (heM : e ≤ M.eps) {d : ℝ} (hd : M.IsLattice d) (j : Fin s) :
    let A := -Real.log e
    let D := (1 + A / e) / e
    ‖(canonicalBalanceEll M j : ℂ)‖ ≤ A + A * D := by
  intro A D
  obtain ⟨ht, hfloor⟩ := canonicalMarkMean_isProbVec_and_ge_eps M hJ hd
  have ht₁ : canonicalMarkMean M j ≤ 1 := (Finset.single_le_sum (fun i _ => ht.1 i) (Finset.mem_univ j)).trans_eq ht.2
  have ht₀ : 0 < canonicalMarkMean M j := M.eps_pos.trans_le (hfloor j)
  have hh := M.entropyRate_bounds he heM
  have hA : 0 ≤ A := he.le.trans (hh.1.trans hh.2)
  rw [Complex.norm_real, Real.norm_eq_abs, canonicalBalanceEll]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_of_nonpos (Real.log_nonpos (ht.1 j) ht₁)]
    exact neg_le_neg (Real.log_le_log he (heM.trans (hfloor j)))
  · rw [abs_mul, abs_of_pos M.entropyRate_pos]
    exact mul_le_mul hh.2 (M.abs_fundCol_le he heM j) (abs_nonneg _) hA

private theorem balanceRemainder_scale (s : ℕ) {ω C A e : ℝ} (hω : 1 ≤ ω)
    (hC : 0 ≤ C) (hA : 0 ≤ A) (he : 0 < e) :
    let B := C / (ω * Real.sqrt ω)
    let L := C / Real.sqrt ω
    let r := (s : ℝ) * 2 * B
    let U := (s : ℝ) * 2 * C
    (s : ℝ) * ((e / 2)⁻¹ * r ^ 2 + r * (A * B)) + (A * L) * (e / 2)⁻¹ * r ≤
      ((s : ℝ) * ((e / 2)⁻¹ * U ^ 2 + U * (A * C)) + A * C * (e / 2)⁻¹ * U) / ω ^ 2 := by
  intro B L r U
  have hω' : 0 < ω := zero_lt_one.trans_le hω
  have hSqrt : 0 < Real.sqrt ω := Real.sqrt_pos.mpr hω'
  have hSqrt₁ : 1 ≤ Real.sqrt ω := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hω
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  have hr : 0 ≤ r := by dsimp only [r, B]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hE : 0 ≤ (e / 2)⁻¹ := by positivity
  have hBoundB : B ≤ C / ω := by
    dsimp only [B]
    exact div_le_div_of_nonneg_left hC hω'
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hSqrt₁ hω'.le)
  have hBoundR : r ≤ U / ω := calc
    _ ≤ (s : ℝ) * 2 * (C / ω) := mul_le_mul_of_nonneg_left hBoundB (by positivity)
    _ = _ := by dsimp only [U]; ring
  have hSq : r ^ 2 ≤ U ^ 2 / ω ^ 2 := by rw [← div_pow]; exact pow_le_pow_left₀ hr hBoundR _
  have hProd : r * (A * B) ≤ U * (A * C) / ω ^ 2 := by
    refine (mul_le_mul hBoundR (mul_le_mul_of_nonneg_left hBoundB hA) (mul_nonneg hA hB) (by positivity)).trans_eq ?_
    ring
  have hArg : (A * L) * (e / 2)⁻¹ * r = A * C * (e / 2)⁻¹ * U / ω ^ 2 := calc
    _ = (A * C * (e / 2)⁻¹ * U) / (ω * Real.sqrt ω * Real.sqrt ω) := by
      dsimp only [L, r, B, U]
      field_simp [hω'.ne', hSqrt.ne', (half_pos he).ne']
    _ = _ := by rw [mul_assoc ω, Real.mul_self_sqrt hω'.le, pow_two]
  rw [hArg]
  refine (add_le_add (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hSq hE) hProd)
    (Nat.cast_nonneg _)) le_rfl).trans_eq ?_
  ring

/-- A uniform large-frequency threshold gives a periodic analytic
remainder that agrees with the actual balance profile minus its leading
approximation and is bounded by a constant times `ω⁻²`. -/
theorem exists_canonicalBalanceRemainder {s : ℕ} {e : ℝ} (he : 0 < e) (he₁ : e ≤ 1) :
    ∃ Ω C₀ : ℝ, 2 ≤ Ω ∧ 0 ≤ C₀ ∧
      ∀ (M : PosMarkov s), e ≤ M.eps → ∀ (hJ : JansonScalarRenewalInput) {d : ℝ},
      ∀ hd : M.IsLattice d, Ω ≤ 2 * Real.pi / d →
      let ω := 2 * Real.pi / d
      ∃ E : ℂ → ℂ,
        DifferentiableOn ℂ E (balanceOpenStrip ω) ∧
        (∀ z ∈ balanceClosedStrip ω, E (z + (d : ℂ)) = E z) ∧
        (∀ z ∈ balanceClosedStrip ω, ‖E z‖ ≤ C₀ / ω ^ 2) ∧
        (∀ x : ℝ, E (x : ℂ) =
          (renewalBalanceProfile M (canonicalPoissonDSTData M) (markovRenewalInput_of_scalar hJ) x : ℂ) -
            (canonicalBalanceBase M : ℂ) - canonicalBalanceLinear M d (x : ℂ)) := by
  let C := dstStripSeriesBound s e
  let logB := -Real.log e
  let ellB := logB + logB * ((1 + logB / e) / e)
  let W := 1 + (s : ℝ) * ellB
  let U := (s : ℝ) * 2 * C
  let C₀ := (s : ℝ) * ((e / 2)⁻¹ * U ^ 2 + U * (W * C)) + W * C * (e / 2)⁻¹ * U
  have hC : 0 ≤ C := dstStripSeriesBound_nonneg s he
  have hLogB : 0 ≤ logB := neg_nonneg.mpr (Real.log_nonpos he.le he₁)
  have hEllB : 0 ≤ ellB := by dsimp only [ellB]; positivity
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  have he₂ : 0 < e / 2 := by positivity
  obtain ⟨Ω, hΩ, hBounds⟩ := exists_complexBalanceStrip_threshold s he he₁ hC
  refine ⟨Ω, C₀, hΩ, by dsimp only [C₀, U]; positivity, ?_⟩
  intro M heM hJ d hd hFreq ω
  let t := canonicalMarkMean M
  let tC : Fin s → ℂ := fun i => (t i : ℂ)
  let H := canonicalDepthStrip M d
  let R : Fin s → ℂ → Fin s → ℂ := fun i z j => canonicalMarkStrip M d i j z
  let ell := fun i => (canonicalBalanceEll M i : ℂ)
  let K (i : Fin s) (z : ℂ) := H i z + ∑ j, R i z j * ell j
  let B := C / (ω * Real.sqrt ω)
  let L := C / Real.sqrt ω
  let r := (s : ℝ) * 2 * B
  have hω₂ : 2 ≤ ω := hΩ.trans hFreq
  have hω : 1 ≤ ω := (by norm_num : (1 : ℝ) ≤ 2).trans hω₂
  obtain ⟨hr, hr₁, hrε, hrShift, hB, hL, hContract⟩ := hBounds ω hFreq
  obtain ⟨q, hq, hFix, hPer, hMass, hReal, hCont, hDiff⟩ :=
    exists_canonicalDSTBalanceStrip M hJ he heM hd hω₂ hr₁ hrε hrShift hContract
  obtain ⟨hDepth, hMark⟩ := canonicalDSTStrip_bounds M he heM d hω
  obtain ⟨htProb, htFloor⟩ := canonicalMarkMean_isProbVec_and_ge_eps M hJ hd
  have ht (j : Fin s) : e ≤ t j := heM.trans (htFloor j)
  have hEll (j : Fin s) : ‖ell j‖ ≤ ellB := norm_canonicalBalanceEll_le M hJ he heM hd j
  have hQ (z : ℂ) (hz : z ∈ balanceClosedStrip ω) (i : Fin s) : ‖q z i - tC i‖ ≤ r :=
    (norm_le_pi_norm (q z - tC) i).trans (hq z hz)
  have hQre (z : ℂ) (hz : z ∈ balanceClosedStrip ω) (i : Fin s) : e / 2 ≤ (q z i).re := by
    have h := (Complex.abs_re_le_norm (q z i - tC i)).trans (hQ z hz i)
    simp only [tC, Complex.sub_re, Complex.ofReal_re] at h
    linarith only [neg_le_abs ((q z i).re - t i), h, hrε, ht i]
  let Z₀ (z : ℂ) (i : Fin s) := z + Complex.log (q z i)
  let Z₁ (z : ℂ) (i : Fin s) := z + Complex.log (tC i)
  have hZ₀ (z : ℂ) (hz : z ∈ balanceClosedStrip ω) (i : Fin s) : Z₀ z i ∈ kernelOpenStrip ω :=
    complexBalanceArgument_mem_kernelOpenStrip he₂ hrShift hz (by linarith [ht i]) (hQre z hz i) (hQ z hz i)
  have hZ₁ (z : ℂ) (hz : z ∈ balanceClosedStrip ω) (i : Fin s) : Z₁ z i ∈ kernelOpenStrip ω := by
    have hHalf : e / 2 ≤ t i := by linarith only [ht i, he]
    apply complexBalanceArgument_mem_kernelOpenStrip (t := t i) (q := tC i) he₂ hrShift hz hHalf
    · simpa only [tC, Complex.ofReal_re] using hHalf
    · simpa only [tC, sub_self, norm_zero] using hr
  have hK (i : Fin s) (z : ℂ) (hz : z ∈ kernelClosedStrip ω) : ‖K i z‖ ≤ W * B := by
    change ‖H i z + ∑ j, R i z j * ell j‖ ≤ _
    have hSum : ‖∑ j, R i z j * ell j‖ ≤ (s : ℝ) * (B * ellB) := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ : Fin s => B * ellB) fun j _ => ?_).trans_eq ?_)
      · rw [norm_mul]
        exact mul_le_mul ((hMark i j).norm_le z hz) (hEll j) (norm_nonneg _) hB
      · simp
    exact ((norm_add_le _ _).trans (add_le_add ((hDepth i).norm_le z hz) hSum)).trans_eq
      (by dsimp only [W]; ring)
  have hKdiff (i : Fin s) (x y : ℂ) (hx : x ∈ kernelOpenStrip ω) (hy : y ∈ kernelOpenStrip ω) :
      ‖K i x - K i y‖ ≤ W * L * ‖x - y‖ := by
    have hExp : K i x - K i y = (H i x - H i y) + ∑ j, (R i x j - R i y j) * ell j := by
      dsimp only [K]
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      abel
    rw [hExp]
    have hSum : ‖∑ j, (R i x j - R i y j) * ell j‖ ≤ (s : ℝ) * ((L * ‖x - y‖) * ellB) := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ : Fin s => (L * ‖x - y‖) * ellB) fun j _ => ?_).trans_eq ?_)
      · rw [norm_mul]
        exact mul_le_mul ((hMark i j).lip x y hx hy) (hEll j) (norm_nonneg _) (mul_nonneg hL (norm_nonneg _))
      · simp
    exact ((norm_add_le _ _).trans (add_le_add ((hDepth i).lip x y hx hy) hSum)).trans_eq
      (by dsimp only [W]; ring)
  let E := canonicalBalanceRemainder M d q
  have htPos (i : Fin s) : 0 < t i := he.trans_le (ht i)
  have hEllDef (i : Fin s) : Complex.log (t i : ℂ) + ((M.entropyRate * M.fundCol i : ℝ) : ℂ) = ell i := by
    simp only [ell, canonicalBalanceEll, ← Complex.ofReal_log (htPos i).le, ← Complex.ofReal_add, t]
  have hNorm (z : ℂ) (hz : z ∈ balanceClosedStrip ω) : ‖E z‖ ≤ C₀ / ω ^ 2 := by
    have hErr := norm_complexBalance_taylor_error_le (B := W * B) (L := W * L)
      he hr hrε (mul_nonneg hW hL) t ht htProb.2
      (q z) (fun i => ((M.entropyRate * M.fundCol i : ℝ) : ℂ)) (hQ z hz) (hMass z hz) H R z (hFix z hz)
    simp only [hEllDef] at hErr
    have hK₀ (i : Fin s) : ‖K i (Z₀ z i)‖ ≤ W * B :=
      hK i (Z₀ z i) (show |(Z₀ z i).im| < Real.pi / 2 - 1 / ω from hZ₀ z hz i).le
    have hK₁ (i : Fin s) : ‖K i (Z₀ z i) - K i (Z₁ z i)‖ ≤
        W * L * ‖Complex.log (q z i) - Complex.log (t i : ℂ)‖ := by
      simpa only [Z₀, Z₁, tC, add_sub_add_left_eq_sub] using hKdiff i _ _ (hZ₀ z hz i) (hZ₁ z hz i)
    have h := hErr hK₀ hK₁
    have hE : ‖E z‖ ≤ (s : ℝ) * ((e / 2)⁻¹ * r ^ 2 + r * (W * B)) + (W * L) * (e / 2)⁻¹ * r := by
      simpa only [E, canonicalBalanceRemainder, canonicalBalanceLinear, ← Complex.ofReal_mul,
        ← Complex.ofReal_sum, t, H, R, ell, tC] using h
    exact hE.trans (balanceRemainder_scale s hω hC hW he)
  have hHol : DifferentiableOn ℂ E (balanceOpenStrip ω) := by
    let S := balanceOpenStrip ω
    have hSC : S ⊆ balanceClosedStrip ω := fun z hz => (show |z.im| < Real.pi / 2 - 2 / ω from hz).le
    have hqD (i : Fin s) : DifferentiableOn ℂ (fun z => q z i) S := differentiableOn_pi.mp hDiff i
    have hLogD (i : Fin s) : DifferentiableOn ℂ (fun z => Complex.log (q z i)) S :=
      (hqD i).clog (fun z hz => Or.inl (he₂.trans_le (hQre z (hSC hz) i)))
    have hZ₀D (i : Fin s) : DifferentiableOn ℂ (fun z => Z₀ z i) S := differentiableOn_id.add (hLogD i)
    have hZ₁D (i : Fin s) : DifferentiableOn ℂ (fun z => Z₁ z i) S := differentiableOn_id.add_const _
    have hFullD : DifferentiableOn ℂ (fun z => ∑ i, q z i * (Complex.log (q z i) +
        ((M.entropyRate * M.fundCol i : ℝ) : ℂ) + H i (Z₀ z i))) S :=
      DifferentiableOn.fun_sum fun i _ => (hqD i).mul (((hLogD i).add_const _).add
        ((hDepth i).diff.comp (hZ₀D i) fun z hz => hZ₀ z (hSC hz) i))
    have hLinD : DifferentiableOn ℂ (canonicalBalanceLinear M d) S := by
      refine DifferentiableOn.fun_sum fun i _ => DifferentiableOn.const_mul ?_ _
      exact ((hDepth i).diff.comp (hZ₁D i) fun z hz => hZ₁ z (hSC hz) i).add
        (DifferentiableOn.fun_sum fun j _ => ((hMark i j).diff.comp (hZ₁D i) fun z hz =>
          hZ₁ z (hSC hz) i).mul_const _)
    exact (hFullD.sub_const _).sub hLinD
  have hEPer (z : ℂ) (hz : z ∈ balanceClosedStrip ω) : E (z + (d : ℂ)) = E z := by
    have hShift (y : ℂ) : z + (d : ℂ) + y = z + y + (d : ℂ) := by ring
    have hDepthPeriod (i : Fin s) (w : ℂ) : canonicalDepthStrip M d i (w + (d : ℂ)) =
        canonicalDepthStrip M d i w :=
      kernelStripSeries_periodic hd.1 (canonicalDepthAmplitude M d i) w
    have hMarkPeriod (i j : Fin s) (w : ℂ) : canonicalMarkStrip M d i j (w + (d : ℂ)) =
        canonicalMarkStrip M d i j w :=
      kernelStripSeries_periodic hd.1 (canonicalMarkAmplitude M d i j) w
    simp only [E, canonicalBalanceRemainder, canonicalBalanceLinear, hPer z hz, hShift,
      hDepthPeriod, hMarkPeriod]
  refine ⟨E, hHol, hEPer, hNorm, fun x => ?_⟩
  let D := canonicalPoissonDSTData M
  let hT := (renewal_profiles_from_janson M D (markovRenewalInput_of_scalar hJ)).2.1
  let qR := M.balanceFixedPoint hT x
  have hqp (i : Fin s) : 0 < qR i := M.balanceFixedPoint_pos hT x i
  have hqSum : (∑ i, qR i) = 1 := (M.balanceFixedPoint_isProbVec hT x).2
  have hTerm (i : Fin s) : q (x : ℂ) i * (Complex.log (q (x : ℂ) i) + ((M.entropyRate * M.fundCol i : ℝ) : ℂ) +
      H i ((x : ℂ) + Complex.log (q (x : ℂ) i))) =
      ((qR i * (Real.log (qR i) + M.entropyRate * renewalProfileA M D i (x + Real.log (qR i))) -
        qR i * (M.entropyRate * canonicalDepthMean M) : ℝ) : ℂ) := by
    have hReal' : q (x : ℂ) i = (qR i : ℂ) := congrFun (hReal x) i
    rw [hReal', ← Complex.ofReal_log (hqp i).le, ← Complex.ofReal_add x (Real.log (qR i))]
    have hDepthEq := canonicalDepthStrip_eq_real M hJ hd hω i (x + Real.log (qR i))
    rw [show H i = canonicalDepthStrip M d i from rfl, hDepthEq]
    push_cast
    ring
  have hFull : (∑ i, q (x : ℂ) i * (Complex.log (q (x : ℂ) i) +
      ((M.entropyRate * M.fundCol i : ℝ) : ℂ) + H i ((x : ℂ) + Complex.log (q (x : ℂ) i)))) =
    ((renewalBalanceProfile M D (markovRenewalInput_of_scalar hJ) x - M.entropyRate * canonicalDepthMean M : ℝ) : ℂ) := by
    simp only [hTerm, ← Complex.ofReal_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, hqSum, one_mul]
    rfl
  change (∑ i, q (x : ℂ) i * (Complex.log (q (x : ℂ) i) +
      ((M.entropyRate * M.fundCol i : ℝ) : ℂ) + H i ((x : ℂ) + Complex.log (q (x : ℂ) i)))) -
      ((∑ i, canonicalMarkMean M i * canonicalBalanceEll M i : ℝ) : ℂ) -
      canonicalBalanceLinear M d (x : ℂ) =
    (renewalBalanceProfile M D (markovRenewalInput_of_scalar hJ) x : ℂ) -
      (canonicalBalanceBase M : ℂ) - canonicalBalanceLinear M d (x : ℂ)
  rw [hFull, ← Complex.ofReal_sub, ← Complex.ofReal_sub]
  apply congrArg (fun v : ℝ => (v : ℂ) - canonicalBalanceLinear M d (x : ℂ))
  unfold canonicalBalanceBase
  ring

end InfoTheory.PaperProofs.MarkovLz78Oscillations
