import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessInteriorWeights
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Uniform scalar choices for the spatial Taylor expansion. -/

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-- A fixed small multiplier of the cube-root scale gives uniformly small
relative displacement coefficients on the retained spatial window. -/
theorem fractionalSpatialTaylor_cutoff {t d C q L L₀ α Ω : ℝ}
    (ht : 0 < t) (hd : 0 < d) (hC : 0 < C) (hq : 0 ≤ q) (hL : 0 ≤ L)
    (hL₀ : 0 < L₀) (hα : 0 < α) (hαq : α ≤ q * Real.sqrt d / (L₀ * Real.sqrt C))
    (hLmax : L ≤ L₀ * α * t) (hΩ : Ω ^ 2 ≤ C * t) :
    L * Ω / Real.sqrt (d * t ^ 3) ≤ q := by
  have hden : 0 < Real.sqrt (d * t ^ 3) := by positivity
  rw [div_le_iff₀ hden]
  have hαsq : (L₀ * α) ^ 2 * C ≤ q ^ 2 * d := by
    have h := (le_div_iff₀ (mul_pos hL₀ (Real.sqrt_pos.mpr hC))).mp hαq
    have h' : L₀ * α * Real.sqrt C ≤ q * Real.sqrt d := by linarith only [h]
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ L₀ * α * Real.sqrt C) h' 2
    simpa only [mul_pow, Real.sq_sqrt hC.le, Real.sq_sqrt hd.le] using hsq
  have hsq := mul_le_mul (pow_le_pow_left₀ hL hLmax 2) hΩ (sq_nonneg Ω) (sq_nonneg _)
  have hαB := mul_le_mul_of_nonneg_right hαsq (show 0 ≤ t ^ 3 by positivity)
  have heq : (L₀ * α * t) ^ 2 * (C * t) = ((L₀ * α) ^ 2 * C) * t ^ 3 := by ring
  rw [← mul_pow, heq] at hsq
  have hn := hsq.trans hαB
  rw [mul_assoc, ← Real.sq_sqrt (show 0 ≤ d * t ^ 3 by positivity), ← mul_pow] at hn
  exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) hn

/-- Every fixed linear loss in Taylor order is dominated by the spatial
Gaussian tail when the peak is the cube of the order scale. -/
theorem fractionalSpatialTaylor_far_scale {A α scale t : ℝ} {k : ℕ}
    (hA : 0 ≤ A) (hscale : 0 < scale) (ht : 1 ≤ t) (hk : (k : ℝ) ≤ α * t)
    (hfar : (A * α + 2) / scale ≤ t) :
    A * (k : ℝ) + 2 ≤ scale * t ^ 3 := by
  have ht₀ := zero_le_one.trans ht
  have h₁ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hscale).mp hfar) ht₀
  have h₂ := mul_le_mul_of_nonneg_left hk hA
  have h₃ := mul_le_mul_of_nonneg_left ht (show 0 ≤ scale * t ^ 2 by positivity)
  nlinarith only [h₁, h₂, h₃, ht]

theorem fractionalSpatialTaylor_near_scale {a p W L : ℝ} {k : ℕ}
    (ha : 0 < a) (hp : 0 < p) (hk : 1 ≤ k)
    (hW : W ≤ (p / a) * (k : ℝ)) (hL : 4 * (k : ℝ) ≤ L) :
    let K := p / a + 1
    let δ := Real.exp (-(1 + 2 * K)) / 2
    0 ≤ K ∧ 0 ≤ δ ∧ δ ≤ 1 / 4 ∧ 2 * δ ≤ Real.exp (-(1 + 2 * K)) ∧
      2 * Real.exp (W - K * L) ≤ 1 := by
  intro K δ
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have he (x : ℝ) (hx : 1 ≤ x) : Real.exp (-x) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num)
      (by linarith only [Real.add_one_le_exp x, hx])
  have hδq : δ ≤ 1 / 4 := by
    have h := he (1 + 2 * K) (by linarith only [hK])
    dsimp only [δ]
    linarith only [h]
  have hnear : W - K * L ≤ -1 := by
    have hh := mul_le_mul_of_nonneg_left hL hK
    have hx := mul_le_mul_of_nonneg_right (show 0 ≤ p / a by positivity) (Nat.cast_nonneg (α := ℝ) k)
    have hkr : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
    dsimp only [K] at hh ⊢
    nlinarith only [hh, hW, hkr, hx]
  have hnear' := (Real.exp_le_exp.mpr hnear).trans (he 1 le_rfl)
  exact ⟨hK, hδ.le, hδq, by dsimp [δ]; ring_nf; exact le_rfl, by linarith only [hnear']⟩

theorem fractionalSpatialTaylor_scale {a p d C α : ℝ}
    (ha : 0 < a) (hp : 0 < p) (hd : 0 < d) (hC : 0 < C) (hα : 0 < α) :
    let q := (1 / 1000 : ℝ)
    let D := (12 / 5 : ℝ) ^ 2
    let L₀ := 4 + 5 * D / (8 * a)
    α ≤ q * Real.sqrt d / (L₀ * Real.sqrt C) →
    ∃ T ≥ 1, ∀ {t θ Ω : ℝ}, T ≤ t → a ≤ θ → Ω ^ 2 ≤ C * t →
      let B := t ^ 3
      let k := Nat.floor (α * t)
      let L := (4 + 5 * D / (8 * θ)) * (k : ℝ)
      let N := Nat.floor (L / 2)
      let R := 1 + 2 / Real.sqrt d
      let W := (k : ℝ) * (p / θ)
      let U := 2 * W + (k : ℝ) * (|Real.log ((d / 4) / p)| + (D / 4) / θ)
      let K := p / a + 1
      let δ := Real.exp (-(1 + 2 * K)) / 2
      0 ≤ K ∧ 0 ≤ δ ∧ δ ≤ 1 / 4 ∧ 2 * δ ≤ Real.exp (-(1 + 2 * K)) ∧
      (2 : ℝ) * N ≤ L ∧ L ≤ 2 * ((N + 1 : ℕ) : ℝ) ∧ 2 * Real.exp (W - K * L) ≤ 1 ∧
      U + 2 ≤ δ ^ 2 * (d * B) / 2 ∧
      W + ((3 / 2 : ℝ) + Real.log (max 1 (2 * R))) * L + 2 ≤ δ ^ 2 * (d * B) / 2 ∧
      L * Ω / Real.sqrt (d * B) ≤ q ∧ Real.exp 1 * (q / (1 - q) ^ 2) ≤ 1 / 100 := by
  intro q D L₀ hαq
  let K := p / a + 1
  let δ := Real.exp (-(1 + 2 * K)) / 2
  let R := 1 + 2 / Real.sqrt d
  let H := |Real.log ((d / 4) / p)|
  let J := (3 / 2 : ℝ) + Real.log (max 1 (2 * R))
  let U₀ := 2 * (p / a) + (H + (D / 4) / a)
  let A := max U₀ (p / a + J * L₀)
  let scale := δ ^ 2 * d / 2
  have hscale : 0 < scale := by dsimp [scale, δ]; positivity
  have hL₀ : 0 < L₀ := by dsimp [L₀, D]; positivity
  have hJ : 0 ≤ J := by dsimp only [J]; linarith only [Real.log_nonneg (le_max_left 1 (2 * R))]
  have hU₀ : 0 ≤ U₀ := by dsimp [U₀, H, D]; positivity
  have hA : 0 ≤ A := hU₀.trans (le_max_left _ _)
  let T := max (max 1 (1 / α)) ((A * α + 2) / scale)
  have hT : 1 ≤ T := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨T, hT, fun {t θ Ω} ht hθ hΩ => ?_⟩
  intro B k L N R' W U K' δ'
  have ht₁ : 1 ≤ t := hT.trans ht
  have ht₀ : 0 < t := zero_lt_one.trans_le ht₁
  have hθ₀ := ha.trans_le hθ
  have hk : (k : ℝ) ≤ α * t := Nat.floor_le (by positivity)
  have hk₁ : 1 ≤ k := by
    have htα : 1 / α ≤ t := ((le_max_right _ _).trans (le_max_left _ _)).trans ht
    apply Nat.le_floor
    simpa only [Nat.cast_one, mul_comm α t] using (div_le_iff₀ hα).mp htα
  have hL₁ : 4 * (k : ℝ) ≤ L :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by unfold D; positivity)) (Nat.cast_nonneg _)
  have hL : 0 ≤ L := by linarith only [hL₁, Nat.cast_nonneg (α := ℝ) k]
  have hLmax : L ≤ L₀ * (k : ℝ) := by
    dsimp only [L, L₀]
    have hh := div_le_div_of_nonneg_left (by positivity : 0 ≤ 5 * D)
      (show 0 < 8 * a by positivity) (mul_le_mul_of_nonneg_left hθ (by norm_num : (0 : ℝ) ≤ 8))
    exact mul_le_mul_of_nonneg_right (by linarith only [hh]) (Nat.cast_nonneg _)
  have hW : W ≤ (p / a) * (k : ℝ) := by
    dsimp only [W]
    rw [mul_comm (k : ℝ) (p / θ)]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hp.le ha hθ) (Nat.cast_nonneg _)
  have hU : U ≤ U₀ * (k : ℝ) := by
    have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ D / 4) ha hθ
    have hu := mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg (α := ℝ) k)
    change 2 * W + (k : ℝ) * (H + (D / 4) / θ) ≤ (2 * (p / a) + (H + (D / 4) / a)) * k
    nlinarith only [hu, hW]
  have hfar : A * (k : ℝ) + 2 ≤ scale * B :=
    fractionalSpatialTaylor_far_scale hA hscale ht₁ hk ((le_max_right _ _).trans ht)
  obtain ⟨hK, hδ, hδq, hδexp, hnear⟩ := fractionalSpatialTaylor_near_scale ha hp hk₁ hW hL₁
  have hqL : L * Ω / Real.sqrt (d * B) ≤ q :=
    fractionalSpatialTaylor_cutoff ht₀ hd hC (by dsimp [q]; positivity) hL hL₀ hα hαq
      (hLmax.trans ((mul_le_mul_of_nonneg_left hk hL₀.le).trans_eq (by ring))) hΩ
  have hN₁ : 2 * (N : ℝ) ≤ L := by
    have h := Nat.floor_le (show 0 ≤ L / 2 by positivity)
    change (N : ℝ) ≤ L / 2 at h
    linarith only [h]
  have hN₂ : L ≤ 2 * ((N + 1 : ℕ) : ℝ) := by
    have h := Nat.lt_floor_add_one (L / 2)
    change L / 2 < (N : ℝ) + 1 at h
    push_cast
    linarith only [h]
  have hfar₁ : U + 2 ≤ scale * B := by
    have h := mul_le_mul_of_nonneg_right (le_max_left U₀ (p / a + J * L₀)) (Nat.cast_nonneg (α := ℝ) k)
    linarith only [hU, h, hfar]
  have hfar₂ : W + J * L + 2 ≤ scale * B := by
    have h := mul_le_mul_of_nonneg_left hLmax hJ
    have h' := mul_le_mul_of_nonneg_right (le_max_right U₀ (p / a + J * L₀))
      (Nat.cast_nonneg (α := ℝ) k)
    linarith only [hW, h, h', hfar]
  have hscaleB : scale * B = δ ^ 2 * (d * B) / 2 := by dsimp only [scale]; ring
  rw [hscaleB] at hfar₁ hfar₂
  refine ⟨hK, hδ, hδq, hδexp, hN₁, hN₂, hnear, hfar₁, hfar₂, hqL, ?_⟩
  dsimp only [q]
  norm_num
  linarith only [Real.exp_one_lt_d9]

run_cmd do
  for result in #[``fractionalSpatialTaylor_cutoff, ``fractionalSpatialTaylor_far_scale,
      ``fractionalSpatialTaylor_near_scale, ``fractionalSpatialTaylor_scale] do
    let extra := (← Lean.collectAxioms result).filter
      (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
