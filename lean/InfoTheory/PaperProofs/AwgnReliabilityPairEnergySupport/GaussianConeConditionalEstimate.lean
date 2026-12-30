import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.GaussianShellLocalEstimate

/-! Uniform cap thresholds for the entire saddle rectangle. -/

noncomputable section

open MeasureTheory Set

namespace InfoTheory.PaperProofs.AwgnReliabilityPairEnergy

/-- A uniform Lipschitz coefficient for the squared threshold on a
compact range of shell coordinates. -/
def gaussianShellThresholdVariation (P δ : ℝ) : ℝ :=
  let b := Real.sqrt P
  let β := Real.sqrt (1 + P / 4) + 1
  (b ^ 2 + 4 * b) / δ + (2 * b ^ 2) * (β ^ 2 + 4 * β) / δ ^ 2

theorem gaussianShellThresholdVariation_nonneg {P δ : ℝ} (hP : 0 < P) (hδ : 0 < δ) :
    0 ≤ gaussianShellThresholdVariation P δ := by
  unfold gaussianShellThresholdVariation
  positivity

/-- The squared cap threshold at the saddle in the anchored shell. -/
theorem gaussian_shell_saddle_threshold_sq {P z : ℝ} (hP : 0 < P)
    (hz : 0 < z) (hz₂ : z < 2) :
    let H := 1 + P / 4 * (z * (2 - z))
    let y₀ := Real.sqrt P * (1 - z / 2)
    let r₀ := Real.sqrt H
    (z * y₀ / (r₀ * Real.sqrt (z * (2 - z)))) ^ 2 =
      (P / 4 * (z * (2 - z))) / H := by
  intro H y₀ r₀
  have hS : 0 < z * (2 - z) := mul_pos hz (sub_pos.mpr hz₂)
  have hH : 0 < H := add_pos_of_pos_of_nonneg one_pos (mul_nonneg (by positivity) hS.le)
  have hr : 0 < r₀ := Real.sqrt_pos.mpr hH
  have hrSq : r₀ ^ 2 = H := Real.sq_sqrt hH.le
  rw [gaussian_shell_cap_threshold_sq hz hz₂ hr, hrSq]
  unfold y₀
  rw [mul_pow, Real.sq_sqrt hP.le]
  field_simp [hH.ne', (sub_pos.mpr hz₂).ne'] <;> ring

/-- Across the full saddle rectangle, every competitor in the shell has
squared cap threshold within a uniform multiple of the mesh size. -/
theorem gaussian_shell_rectangle_threshold_control {n : ℕ} (hn : 1 ≤ n)
    {P δ x z Y ρ : ℝ} (hP : 0 < P) (hδ : 0 < δ)
    (hx₀ : δ ≤ x) (hx₁ : x ≤ 2 - δ) (hz₀ : δ ≤ z) (hz₁ : z ≤ 2 - δ)
    (hxz : |x - z| ≤ 1 / (n : ℝ)) (hY : 0 < Y)
    (hY₀ : Real.sqrt (n : ℝ) * (Real.sqrt P * (1 - z / 2)) - (Real.sqrt (n : ℝ))⁻¹ ≤ Y)
    (hY₁ : Y ≤ Real.sqrt (n : ℝ) * (Real.sqrt P * (1 - z / 2)))
    (hρ₀ : Real.sqrt (n : ℝ) * Real.sqrt (1 + P / 4 * (z * (2 - z))) ≤ ρ)
    (hρ₁ : ρ ≤ Real.sqrt (n : ℝ) * (Real.sqrt (1 + P / 4 * (z * (2 - z))) + 1 / (n : ℝ))) :
    let H := 1 + P / 4 * (z * (2 - z))
    let t := x * Y / (ρ * Real.sqrt (x * (2 - x)))
    0 < t ∧ |t ^ 2 - (P / 4 * (z * (2 - z))) / H| ≤
      gaussianShellThresholdVariation P δ / (n : ℝ) := by
  intro H t
  let b := Real.sqrt P
  let β := Real.sqrt (1 + P / 4) + 1
  let y₀ := b * (1 - z / 2)
  let r₀ := Real.sqrt H
  let s := Real.sqrt (n : ℝ)
  let y := Y / s
  let r := ρ / s
  have hnR : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hs : 0 < s := Real.sqrt_pos.mpr (zero_lt_one.trans_le hnR)
  have hx : 0 < x := hδ.trans_le hx₀
  have hx₂ : x < 2 := by linarith only [hx₁, hδ]
  have hz : 0 < z := hδ.trans_le hz₀
  have hz₂ : z < 2 := by linarith only [hz₁, hδ]
  have hy₀ : 0 ≤ y₀ := mul_nonneg (Real.sqrt_nonneg _) (by linarith only [hz₂])
  have hy₀b : y₀ ≤ b := mul_le_of_le_one_right (Real.sqrt_nonneg _) (by linarith only [hz])
  have hS₀ : 0 ≤ z * (2 - z) := mul_nonneg hz.le (sub_nonneg.mpr hz₂.le)
  have hS₁ : z * (2 - z) ≤ 1 := by nlinarith only [sq_nonneg (z - 1)]
  have hH₀ : 1 ≤ H := le_add_of_nonneg_right (mul_nonneg (by positivity) hS₀)
  have hH₁ : H ≤ 1 + P / 4 := by
    unfold H
    linarith only [mul_le_mul_of_nonneg_left hS₁ (show 0 ≤ P / 4 by positivity)]
  have hr₀ : 1 ≤ r₀ := by simpa only [r₀, Real.sqrt_one] using Real.sqrt_le_sqrt hH₀
  have hr₀β : r₀ ≤ β - 1 := by
    change Real.sqrt H ≤ Real.sqrt (1 + P / 4) + 1 - 1
    rw [add_sub_cancel_right]
    exact Real.sqrt_le_sqrt hH₁
  obtain ⟨hyLo, hyHi, hrLo, hrHi⟩ := gaussian_shell_scaled_rectangle hn hY₀ hY₁ hρ₀ hρ₁
  have hyPos : 0 < y := div_pos hY hs
  have hrOne : 1 ≤ r := hr₀.trans hrLo
  have hrPos : 0 < r := zero_lt_one.trans_le hrOne
  have hyB : y ≤ b := hyHi.trans hy₀b
  have hrB : r ≤ β := by
    have hOne : 1 / (n : ℝ) ≤ 1 := (div_le_one (zero_lt_one.trans_le hnR)).mpr hnR
    change r ≤ r₀ + 1 / (n : ℝ) at hrHi
    linarith only [hrHi, hr₀β, hOne]
  have hyMesh : |y - y₀| ≤ 1 / (n : ℝ) := by
    change y₀ - 1 / (n : ℝ) ≤ y at hyLo
    change y ≤ y₀ at hyHi
    rw [abs_of_nonpos (sub_nonpos.mpr hyHi)]
    linarith only [hyLo]
  have hrMesh : |r - r₀| ≤ 1 / (n : ℝ) := by
    change r₀ ≤ r at hrLo
    change r ≤ r₀ + 1 / (n : ℝ) at hrHi
    rw [abs_of_nonneg (sub_nonneg.mpr hrLo)]
    linarith only [hrHi]
  have ht : t = x * y / (r * Real.sqrt (x * (2 - x))) := by
    have hsY : s * y = Y := by unfold y; field_simp [hs.ne']
    have hsρ : s * r = ρ := by unfold r; field_simp [hs.ne']
    have h := gaussian_shell_cap_threshold_rescale (y := y) hs hrPos hx hx₂
    rwa [hsY, hsρ] at h
  have ht₀ := gaussian_shell_saddle_threshold_sq hP hz hz₂
  change (z * y₀ / (r₀ * Real.sqrt (z * (2 - z)))) ^ 2 =
    (P / 4 * (z * (2 - z))) / H at ht₀
  have hr₀P : 0 < r₀ := zero_lt_one.trans_le hr₀
  refine ⟨?_, ?_⟩
  · rw [ht]
    exact div_pos (mul_pos hx hyPos) (mul_pos hrPos
      (Real.sqrt_pos.mpr (mul_pos hx (sub_pos.mpr hx₂))))
  · rw [ht, ← ht₀, gaussian_shell_cap_threshold_sq hx hx₂ hrPos,
      gaussian_shell_cap_threshold_sq hz hz₂ hr₀P]
    have hBound := gaussian_shell_sq_cap_threshold_stable hδ
      (hδ.le.trans hx₀) hx₁ (hδ.le.trans hz₀) hz₁ hyPos.le hyB hy₀ hy₀b
      hrOne hrB hr₀ (by linarith only [hr₀β]) hxz hyMesh hrMesh
    simpa only [gaussianShellThresholdVariation, b, β, div_eq_mul_inv, one_mul] using hBound


/-- A uniform one-cap probability bound on the saddle rectangle. -/
theorem gaussian_shell_rectangle_cap_lower {n : ℕ} (hn : 6 ≤ n)
    (μ : Measure (Fin n → ℝ)) (u : Fin n → ℝ)
    (hDensity : μ.map (fun w => innerProd w u) = sphereCoordinateDensity n)
    {P δ x z Y ρ C : ℝ} (hP : 0 < P) (hδ : 0 < δ)
    (hx₀ : δ ≤ x) (hx₁ : x ≤ 2 - δ) (hz₀ : δ ≤ z) (hz₁ : z ≤ 2 - δ)
    (hxz : |x - z| ≤ 1 / (n : ℝ)) (hY : 0 < Y)
    (hY₀ : Real.sqrt (n : ℝ) * (Real.sqrt P * (1 - z / 2)) - (Real.sqrt (n : ℝ))⁻¹ ≤ Y)
    (hY₁ : Y ≤ Real.sqrt (n : ℝ) * (Real.sqrt P * (1 - z / 2)))
    (hρ₀ : Real.sqrt (n : ℝ) * Real.sqrt (1 + P / 4 * (z * (2 - z))) ≤ ρ)
    (hρ₁ : ρ ≤ Real.sqrt (n : ℝ) * (Real.sqrt (1 + P / 4 * (z * (2 - z))) + 1 / (n : ℝ)))
    (hC : gaussianShellThresholdVariation P δ ≤ C)
    (hSmall : C / (n : ℝ) ≤ 1 / (2 * (1 + P / 4))) :
    let H := 1 + P / 4 * (z * (2 - z))
    let c := 1 / (2 * (1 + P / 4))
    let t := x * Y / (ρ * Real.sqrt (x * (2 - x)))
    Real.exp (-3 - C / c) / (2 * (n : ℝ)) * (1 / H) ^ (((n : ℝ) - 1) / 2) ≤
      μ.real {w | t ≤ innerProd w u} := by
  intro H c t
  have hn' : 1 ≤ n := by omega
  obtain ⟨ht, hStability⟩ := gaussian_shell_rectangle_threshold_control hn' hP hδ
    hx₀ hx₁ hz₀ hz₁ hxz hY hY₀ hY₁ hρ₀ hρ₁
  change 0 < t at ht
  change |t ^ 2 - (P / 4 * (z * (2 - z))) / H| ≤ _ at hStability
  have hStab := hStability.trans (div_le_div_of_nonneg_right hC (Nat.cast_nonneg n))
  have hC₀ := (gaussianShellThresholdVariation_nonneg hP hδ).trans hC
  have hs₀ : 0 ≤ z * (2 - z) := mul_nonneg (hδ.le.trans hz₀) (by linarith only [hz₁, hδ])
  have hs₁ : z * (2 - z) ≤ 1 := by nlinarith only [sq_nonneg (z - 1)]
  have hH₀ : 0 < H := add_pos_of_pos_of_nonneg one_pos (mul_nonneg (by positivity) hs₀)
  have hH₁ : H ≤ 1 + P / 4 := by
    unfold H
    linarith only [mul_le_mul_of_nonneg_left hs₁ (show 0 ≤ P / 4 by positivity)]
  have hIdeal : (P / 4 * (z * (2 - z))) / H + 1 / H = 1 := by
    rw [← add_div, add_comm (P / 4 * (z * (2 - z))) 1]
    exact div_self hH₀.ne'
  have hBase : c + c ≤ 1 / H := by
    have h := div_le_div_of_nonneg_left zero_le_one hH₀ hH₁
    exact (show c + c = 1 / (1 + P / 4) by
      unfold c
      field_simp [show 1 + P / 4 ≠ 0 by positivity] <;> ring).le.trans h
  have hStep := (abs_le.mp hStab).2
  have hObs : c ≤ 1 - t ^ 2 := by linarith only [hStep, hIdeal, hBase, hSmall]
  have hTarget : 1 / H ≤ 1 - t ^ 2 + C / (n : ℝ) := by linarith only [hStep, hIdeal]
  exact gaussian_shell_cap_probability_stable hn μ hDensity ht
    (show 0 < c by unfold c; positivity) hC₀ (one_div_nonneg.mpr hH₀.le) hObs hTarget


/-- A bound on the lens of two competitors from one shell, using the
worst-shell overlap factor. -/
theorem gaussian_shell_rectangle_lens_upper {n : ℕ} (hn : 6 ≤ n)
    (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    (hUnit : ∀ᵐ w ∂μ, OnUnitSphere w)
    (hDensity : ∀ e : Fin n → ℝ, OnUnitSphere e →
      μ.map (fun w => innerProd w e) = sphereCoordinateDensity n)
    {u v : Fin n → ℝ} (hu : OnUnitSphere u) (hv : OnUnitSphere v)
    {P R F δ x y z Y ρ C τ g : ℝ} (hP : 0 < P) (hR : 0 < R)
    (hF : 0 < F) (hF₁ : F ≤ P / 4) (hδ : 0 < δ) (hτ : 0 < τ)
    (hx₀ : δ ≤ x) (hx₁ : x ≤ 2 - δ) (hy₀ : δ ≤ y) (hy₁ : y ≤ 2 - δ)
    (hz₀ : δ ≤ z) (hz₁ : z ≤ 2 - δ) (hCut : z ≤ 4 * (F + R) / P)
    (hxz : |x - z| ≤ 1 / (n : ℝ)) (hyz : |y - z| ≤ 1 / (n : ℝ)) (hY : 0 < Y)
    (hY₀ : Real.sqrt (n : ℝ) * (Real.sqrt P * (1 - z / 2)) - (Real.sqrt (n : ℝ))⁻¹ ≤ Y)
    (hY₁ : Y ≤ Real.sqrt (n : ℝ) * (Real.sqrt P * (1 - z / 2)))
    (hρ₀ : Real.sqrt (n : ℝ) * Real.sqrt (1 + P / 4 * (z * (2 - z))) ≤ ρ)
    (hρ₁ : ρ ≤ Real.sqrt (n : ℝ) * (Real.sqrt (1 + P / 4 * (z * (2 - z))) + 1 / (n : ℝ)))
    (hCcap : gaussianShellThresholdVariation P δ ≤ C)
    (hCmid : 1 / δ ^ 2 + 1 / δ ^ 5 ≤ C)
    (hCsmall : C / (n : ℝ) ≤ (P / 4 * δ ^ 2 / (1 + P / 4)) / 4)
    (hDsmall : C / (n : ℝ) ≤ (4 * F / P) / 4)
    (hPair : g ≤ 1 - 4 * F / P)
    (hTrans : innerProd u v = (g - (1 - x) * (1 - y)) /
      (Real.sqrt (x * (2 - x)) * Real.sqrt (y * (2 - y)))) :
    let H := 1 + P / 4 * (z * (2 - z))
    let a₀ := P / 4 * δ ^ 2 / (1 + P / 4)
    let lam := max (1 - muP F R P) ((1 + P / 4) * τ)
    let tx := x * Y / (ρ * Real.sqrt (x * (2 - x)))
    let ty := y * Y / (ρ * Real.sqrt (y * (2 - y)))
    μ.real {w | tx ≤ innerProd w u ∧ ty ≤ innerProd w v} ≤
      Real.exp ((2 * C / (a₀ / 4) ^ 2) / τ) / Real.sqrt (a₀ / 2) *
        (lam * (1 / H)) ^ (((n : ℝ) - 1) / 2) := by
  intro H a₀ lam tx ty
  let s := z * (2 - z)
  let d := 4 * F / P
  let a := P / 4 * s / H
  let b₀ := (2 * s - d) / (2 * s)
  let b := max b₀ (a₀ / 4)
  let t := min tx ty
  let ε := C / (n : ℝ)
  have hn' : 1 ≤ n := by omega
  have hn₀ : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hC : 0 ≤ C := (gaussianShellThresholdVariation_nonneg hP hδ).trans hCcap
  have hε : 0 ≤ ε := div_nonneg hC hn₀
  have hd : 0 < d := by unfold d; positivity
  have hS : 0 < s := mul_pos (hδ.trans_le hz₀) (by linarith only [hδ, hz₁])
  have hS₁ : s ≤ 1 := by unfold s; nlinarith only [sq_nonneg (z - 1)]
  obtain ⟨hH₀, hH₁, hA₀, hA₁⟩ := gaussian_shell_saddle_squared_bounds hP hδ hz₀ hz₁
  change 1 ≤ H at hH₀
  change H ≤ 1 + P / 4 at hH₁
  change a₀ ≤ a at hA₀
  change a ≤ 1 - 1 / (1 + P / 4) at hA₁
  have hAhi : a ≤ 1 := hA₁.trans (sub_le_self _ (by positivity))
  have ha₀ : 0 < a₀ := by unfold a₀; positivity
  have ha₀₁ := hA₀.trans hAhi
  obtain ⟨hTx, hTxErr⟩ := gaussian_shell_rectangle_threshold_control hn' hP hδ
    hx₀ hx₁ hz₀ hz₁ hxz hY hY₀ hY₁ hρ₀ hρ₁
  obtain ⟨hTy, hTyErr⟩ := gaussian_shell_rectangle_threshold_control hn' hP hδ
    hy₀ hy₁ hz₀ hz₁ hyz hY hY₀ hY₁ hρ₀ hρ₁
  change 0 < tx at hTx
  change 0 < ty at hTy
  change |tx ^ 2 - a| ≤ _ at hTxErr
  change |ty ^ 2 - a| ≤ _ at hTyErr
  have hT : 0 < t := lt_min hTx hTy
  have hTErr : |t ^ 2 - a| ≤ ε := by
    have h := div_le_div_of_nonneg_right hCcap hn₀
    by_cases hxy : tx ≤ ty
    · simpa only [t, min_eq_left hxy] using hTxErr.trans h
    · simpa only [t, min_eq_right (le_of_not_ge hxy)] using hTyErr.trans h
  have hTlo : a - ε ≤ t ^ 2 := by linarith only [(abs_le.mp hTErr).1]
  have hMid : 1 + innerProd u v ≤ 2 * (b + ε) := by
    have hd₁ : d ≤ 1 := by
      unfold d
      apply (div_le_one hP).mpr
      linarith only [hF₁]
    have hRel := gaussian_shell_midpoint_upper hδ (one_div_nonneg.mpr hn₀) hd.le hd₁
      hx₀ hx₁ hy₀ hy₁ hz₀ hz₁ hxz hyz hPair
    rw [← hTrans] at hRel
    change (1 + innerProd u v) / 2 ≤ b₀ + (1 / δ ^ 2 + 1 / δ ^ 5) * (1 / (n : ℝ)) at hRel
    have hEps : (1 / δ ^ 2 + 1 / δ ^ 5) * (1 / (n : ℝ)) ≤ ε := by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right hCmid hn₀
    have hb₀ : b₀ ≤ b := le_max_left _ _
    linarith only [hRel, hEps, hb₀]
  have hMidhi : b + ε < 1 := by
    have hB₀ : b₀ ≤ 1 - d / 2 := by
      have hEq : b₀ = 1 - d / (2 * s) := by
        unfold b₀
        field_simp [hS.ne'] <;> ring
      rw [hEq]
      exact sub_le_sub_left
        (div_le_div_of_nonneg_left hd.le (by positivity) (by linarith only [hS₁])) _
    change max b₀ (a₀ / 4) + ε < 1
    rcases le_total b₀ (a₀ / 4) with h | h
    · rw [max_eq_right h]
      linarith only [hCsmall, ha₀₁]
    · rw [max_eq_left h]
      linarith only [hB₀, hDsmall, hd]
  have hReg : τ ≤ lam * (1 / H) := by
    rw [mul_one_div]
    apply (le_div_iff₀ (zero_lt_one.trans_le hH₀)).mpr
    have h := mul_le_mul_of_nonneg_left hH₁ hτ.le
    rw [mul_comm τ (1 + P / 4)] at h
    exact h.trans (le_max_right _ _)
  have hIdeal : max (1 - a / b) τ ≤ lam * (1 / H) := by
    by_cases hb : a₀ / 4 ≤ b₀
    · have hbPos : 0 < b₀ := (by positivity : 0 < a₀ / 4).trans_le hb
      have hDen : 0 < 2 * s - d := by
        simpa only [zero_mul] using (lt_div_iff₀ (by positivity : 0 < 2 * s)).mp hbPos
      have hSmax := gaussian_shell_sine_sq_le_sMax hP (hδ.le.trans hz₀) hCut
      have h := gaussian_shell_ideal_lens_base_le hP hR hF.le hF₁ hS hS₁ hSmax hτ hDen
      change max (1 - (P / 4 * s * (1 / H)) / b₀) τ ≤ lam * (1 / H) at h
      have ha : P / 4 * s * (1 / H) = a := by unfold a; ring
      rw [ha] at h
      simpa only [b, max_eq_left hb] using h
    · have hb₁ : b₀ ≤ a₀ / 4 := (lt_of_not_ge hb).le
      have hbEq : b = a₀ / 4 := max_eq_right hb₁
      have hNeg : 1 - a / b ≤ 0 := by
        rw [hbEq, sub_nonpos]
        exact (le_div_iff₀ (by positivity : 0 < a₀ / 4)).mpr (by linarith only [hA₀, ha₀])
      exact max_le (hNeg.trans (hτ.le.trans hReg)) hReg
  have hLens := gaussian_shell_lens_probability_of_ideal_midpoint hn μ hUnit hDensity hu hv
    hT ha₀ hA₀ hAhi hτ hC hCsmall hTlo hMid hMidhi hIdeal
  have hContain :
      {w | tx ≤ innerProd w u ∧ ty ≤ innerProd w v} ⊆ {w | t ≤ innerProd w u ∧ t ≤ innerProd w v} :=
    fun _ hw => ⟨(min_le_left _ _).trans hw.1, (min_le_right _ _).trans hw.2⟩
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hContain)).trans hLens

end InfoTheory.PaperProofs.AwgnReliabilityPairEnergy
