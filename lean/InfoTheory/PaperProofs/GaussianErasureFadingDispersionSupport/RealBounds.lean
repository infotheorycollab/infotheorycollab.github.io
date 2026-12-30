import InfoTheory.PaperProofs.GaussianErasureFadingDispersionSupport.NormalCdf

/-! # Deterministic inequalities for the uniform converse

The quantities are sums over the small coordinates of one codeword: `D` is the unused energy,
`J` the number of large coordinates, `d` the fourth-moment mismatch and `G` the mean sixth power.
-/

namespace InfoTheory.PaperProofs.GaussianErasureFadingDispersion.Fading

private lemma margin_ident (z a4 K1 K2 D G d w u : ℝ) (hw : w ≠ 0) (hu : u ≠ 0) :
    z * ((a4 * u ^ 32 * d + K2 * D + 4 * K1 * u ^ 16 * (1 + G)) / (u ^ 16 * w)) =
      z * a4 / w * (u ^ 16 * d) + z * K2 / w / u ^ 16 * D + z * (4 * K1) / w * (1 + G) := by
  field_simp

set_option maxHeartbeats 4000000 in
/-- The tilts pay for every codeword-dependent change of the mean and of the variance. -/
lemma margin {u β P A a4 a2 V E2 V0 K1 lam ρ3 L z0 K2 D J Δ G C m v θ cap cst vJ : ℝ}
    (hu : 1 ≤ u) (hβ : 0 < β) (hP : 0 < P) (ha4 : 0 ≤ a4) (hV0 : 0 < V0)
    (hV : V0 ≤ V) (hV1 : V ≤ E2 + 1) (hK1 : 0 ≤ K1) (hG : 0 ≤ G)
    (hJ : 0 ≤ J) (hJD : J * u ^ 4 ≤ D) (hvJ0 : 0 ≤ vJ) (hvJ : vJ ≤ J * E2) (hE2 : 0 ≤ E2)
    (hK2 : K2 = E2 + 1 + |a2| * (P + 1) + 3 * P ^ 2 * a4 + E2)
    (hA : A = |z0| * a4 / √V0 + 1) (hlam0 : 0 ≤ lam)
    (hlam : 4 * K1 + |z0| * (4 * K1) / √V0 + L ≤ lam * (ρ3 / 2))
    (hθ : θ * Δ = A / u ^ 16 * |Δ|) (hθ' : |θ| = A / u ^ 16)
    (hcap : β * P + 3 * P ^ 2 * A + cap ≤ β / 2 * u ^ 4) (hK2u : |z0| * K2 / √V0 ≤ β / 2 * u ^ 16)
    (hm : m + cst ≤ u ^ 32 * C + β * (J * P - D) - θ * (u ^ 32 * Δ + J * (3 * P ^ 2)) -
      lam * (ρ3 / 2) * G + 4 * K1 * (1 + G) + K1 * (1 + lam) + 1 + J * cap)
    (hv0 : 0 ≤ v)
    (hv : |v - (u ^ 32 * V - J * V + a2 * (J * P - D) + a4 * (u ^ 32 * Δ + J * (3 * P ^ 2)) + vJ)|
      ≤ 4 * K1 * u ^ 16 * (1 + G)) :
    |v - u ^ 32 * V| ≤ a4 * u ^ 32 * |Δ| + K2 * D + 4 * K1 * u ^ 16 * (1 + G) ∧
    z0 * √v + u ^ 16 * |Δ| + L * G ≤ u ^ 32 * C + √(u ^ 32 * V) * z0 +
      (6 * K1 + K1 * lam + 1 + |z0| * (4 * K1) / √V0) - cst - m := by
  have hu0 : 0 < u := by linarith
  have hu4 : 1 ≤ u ^ 4 := one_le_pow₀ hu
  have hJD' : J ≤ D := (le_mul_of_one_le_right hJ hu4).trans hJD
  have hD : 0 ≤ D := hJ.trans hJD'
  have hVpos : 0 < V := hV0.trans_le hV
  have hs0 : 0 < √V0 := Real.sqrt_pos.2 hV0
  have hΔ := abs_nonneg Δ
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have key : |v - u ^ 32 * V| ≤ a4 * u ^ 32 * |Δ| + K2 * D + 4 * K1 * u ^ 16 * (1 + G) := by
    have h1 : |(-(J * V) + a2 * (J * P - D) + a4 * (u ^ 32 * Δ + J * (3 * P ^ 2)) + vJ)| ≤
        a4 * u ^ 32 * |Δ| + K2 * D := by
      have b1 : |a2 * (J * P - D)| ≤ |a2| * (P + 1) * D := by
        rw [abs_mul, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [abs_le]; constructor <;> nlinarith [mul_nonneg hJ hP.le]
      have b2 : |a4 * (u ^ 32 * Δ)| = a4 * u ^ 32 * |Δ| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha4, abs_of_nonneg (by positivity : 0 ≤ u ^ 32)]; ring
      have b3 : 0 ≤ J * V := by positivity
      have b4 : J * V ≤ (E2 + 1) * D := by
        calc J * V ≤ D * (E2 + 1) := mul_le_mul hJD' hV1 hVpos.le hD
          _ = _ := by ring
      have b5 : 0 ≤ a4 * (J * (3 * P ^ 2)) := by positivity
      have b6 : a4 * (J * (3 * P ^ 2)) ≤ 3 * P ^ 2 * a4 * D := by
        calc _ = 3 * P ^ 2 * a4 * J := by ring
          _ ≤ _ := by gcongr
      have b7 : J * E2 ≤ E2 * D := by rw [mul_comm]; gcongr
      have c1 := abs_le.1 b1
      have c2 := abs_le.1 b2.le
      have c3 : 0 ≤ E2 * D := by positivity
      have c4 : K2 * D = (E2 + 1) * D + |a2| * (P + 1) * D + 3 * P ^ 2 * a4 * D + E2 * D := by
        rw [hK2]; ring
      have c5 : 0 ≤ 3 * P ^ 2 * a4 * D := by positivity
      have c6 : 0 ≤ (E2 + 1) * D := by positivity
      rw [c4, abs_le]
      constructor <;> linarith
    have h2 : v - u ^ 32 * V = (v - (u ^ 32 * V - J * V + a2 * (J * P - D) +
        a4 * (u ^ 32 * Δ + J * (3 * P ^ 2)) + vJ)) + (-(J * V) + a2 * (J * P - D) +
        a4 * (u ^ 32 * Δ + J * (3 * P ^ 2)) + vJ) := by ring
    rw [h2]
    exact (abs_add_le _ _).trans (by linarith)
  refine ⟨key, ?_⟩
  -- replacing the standard deviation
  have hroot : |z0| * |√v - √(u ^ 32 * V)| ≤ |z0| * a4 / √V0 * (u ^ 16 * |Δ|) +
      β / 2 * D + |z0| * (4 * K1) / √V0 * (1 + G) := by
    have hr : √(u ^ 32 * V) = u ^ 16 * √V := by
      rw [Real.sqrt_mul (by positivity), show u ^ 32 = (u ^ 16) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    have hr2 : u ^ 16 * √V0 ≤ √(u ^ 32 * V) := by rw [hr]; gcongr
    have hr0 : 0 < u ^ 16 * √V0 := by positivity
    have h1 : |√v - √(u ^ 32 * V)| ≤ |v - u ^ 32 * V| / (u ^ 16 * √V0) := by
      rw [le_div_iff₀ hr0]
      calc _ ≤ |√v - √(u ^ 32 * V)| * (√v + √(u ^ 32 * V)) := by
            gcongr
            linarith [Real.sqrt_nonneg v]
        _ = |v - u ^ 32 * V| := by
            rw [← abs_of_nonneg (by positivity : 0 ≤ √v + √(u ^ 32 * V)), ← abs_mul]
            congr 1
            have e1 := Real.mul_self_sqrt hv0
            have e2 := Real.mul_self_sqrt (by positivity : 0 ≤ u ^ 32 * V)
            nlinarith
    calc _ ≤ |z0| * ((a4 * u ^ 32 * |Δ| + K2 * D + 4 * K1 * u ^ 16 * (1 + G)) /
          (u ^ 16 * √V0)) := by gcongr; exact h1.trans (by gcongr)
      _ = |z0| * a4 / √V0 * (u ^ 16 * |Δ|) + |z0| * K2 / √V0 / u ^ 16 * D +
          |z0| * (4 * K1) / √V0 * (1 + G) := margin_ident _ _ _ _ _ _ _ _ _ hs0.ne' hu0.ne'
      _ ≤ _ := by
          have h2 : |z0| * K2 / √V0 / u ^ 16 ≤ β / 2 := by
            rw [div_le_iff₀ (by positivity : 0 < u ^ 16)]; exact hK2u
          have h3 := mul_le_mul_of_nonneg_right h2 hD
          linarith
  have hz : z0 * √v ≤ √(u ^ 32 * V) * z0 + |z0| * |√v - √(u ^ 32 * V)| := by
    have := le_abs_self (z0 * (√v - √(u ^ 32 * V)))
    rw [abs_mul] at this; linarith
  -- large coordinates
  have hu16 : 1 ≤ u ^ 16 := one_le_pow₀ hu
  have hJcap : J * (β * P + 3 * P ^ 2 * (A / u ^ 16) + cap) ≤ β / 2 * D := by
    have h1 : A / u ^ 16 ≤ A := div_le_self hA0 hu16
    calc _ ≤ J * (β / 2 * u ^ 4) := by
          gcongr
          have : 3 * P ^ 2 * (A / u ^ 16) ≤ 3 * P ^ 2 * A := by gcongr
          linarith
      _ = β / 2 * (J * u ^ 4) := by ring
      _ ≤ _ := by gcongr
  have hθ1 : A * (u ^ 16 * |Δ|) = θ * (u ^ 32 * Δ) := by
    have : θ * (u ^ 32 * Δ) = u ^ 32 * (θ * Δ) := by ring
    rw [this, hθ]; field_simp
  have hθ2 : -(θ * (J * (3 * P ^ 2))) ≤ J * (3 * P ^ 2 * (A / u ^ 16)) := by
    have h1 : -θ ≤ A / u ^ 16 := by rw [← hθ']; exact neg_le_abs _
    calc _ = (-θ) * (J * (3 * P ^ 2)) := by ring
      _ ≤ A / u ^ 16 * (J * (3 * P ^ 2)) := by gcongr
      _ = _ := by ring
  have hAexp : A * (u ^ 16 * |Δ|) = |z0| * a4 / √V0 * (u ^ 16 * |Δ|) + u ^ 16 * |Δ| := by
    rw [hA]; ring
  have hlG := mul_le_mul_of_nonneg_right hlam hG
  nlinarith

/-- Combination of the margin with a Berry--Esseen error. -/
lemma tail_from_margin {p z0 r t d G σ K0 L Cs B q F : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hΦ : ∀ e, 0 ≤ e → Phi z0 + p * min e 1 ≤ Phi (z0 + e)) (hr : 1 ≤ r) (ht : 0 ≤ t) (hd : 0 ≤ d)
    (hG : 1 ≤ G) (hσ : 0 < σ) (hK0 : 0 ≤ K0) (hL : K0 + p ≤ p * L) (hCs : 1 ≤ Cs)
    (hσ1 : σ ≤ Cs * (r * (1 + d))) (hG2 : K0 * G ≤ p / 2 * σ)
    (hB : z0 * σ + (t + r * d + L * G) ≤ B) (hF : Phi (B / σ) - K0 * G / σ ≤ F)
    (hq : q = min 1 ((1 + t) / r)) :
    Phi z0 + p / (2 * Cs) * q ≤ F := by
  have hr0 : 0 < r := by linarith
  have hL0 : 0 ≤ L := by
    by_contra h; push Not at h
    have := mul_neg_of_pos_of_neg hp0 h; linarith
  set N := t + r * d + L * G with hN
  have hN0 : 0 ≤ N := by positivity
  have h1 : z0 + N / σ ≤ B / σ := by
    rw [le_div_iff₀ hσ]
    have : (z0 + N / σ) * σ = z0 * σ + N := by field_simp
    linarith
  have h2 := hΦ (N / σ) (by positivity)
  have h3 : Phi (z0 + N / σ) ≤ Phi (B / σ) := Phi_mono h1
  have hq1 : q ≤ 1 := hq ▸ min_le_left _ _
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  have hqr : q * r ≤ 1 + t := by
    have : q ≤ (1 + t) / r := hq ▸ min_le_right _ _
    rwa [le_div_iff₀ hr0] at this
  suffices h : p / (2 * Cs) * q ≤ p * min (N / σ) 1 - K0 * G / σ by linarith
  rcases le_total (N / σ) 1 with h4 | h4
  · rw [min_eq_left h4]
    have h5 : p * (N / σ) - K0 * G / σ = (p * N - K0 * G) / σ := by ring
    rw [h5, le_div_iff₀ hσ]
    have h6 : p * (1 + t + r * d) ≤ p * N - K0 * G := by
      have := mul_le_mul_of_nonneg_right hL (by linarith : 0 ≤ G)
      rw [hN]; nlinarith
    refine le_trans ?_ h6
    calc p / (2 * Cs) * q * σ ≤ p / (2 * Cs) * q * (Cs * (r * (1 + d))) := by gcongr
      _ = p * (q * r * (1 + d) / 2) := by field_simp
      _ ≤ _ := by
          gcongr
          have : q * r * d ≤ r * d := by
            have := mul_le_mul_of_nonneg_right hq1 (by positivity : 0 ≤ r * d); nlinarith
          nlinarith [mul_nonneg hr0.le hd]
  · rw [min_eq_right h4]
    have h5 : K0 * G / σ ≤ p / 2 := by rw [div_le_iff₀ hσ]; exact hG2
    have h6 : p / (2 * Cs) * q ≤ p / 2 := by
      calc _ ≤ p / (2 * 1) * 1 := by gcongr
        _ = _ := by ring
    linarith

end InfoTheory.PaperProofs.GaussianErasureFadingDispersion.Fading
