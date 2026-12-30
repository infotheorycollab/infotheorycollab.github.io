import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.BernsteinLPParameters
import Mathlib.Tactic

/-! # Mesh evaluation with the branches resolved by the manuscript hypotheses -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

/-- At the stated inputs the mesh rule uses these first-stage rational values. -/
structure BernsteinMeshScales where
  eta : ℚ
  alpha : ℚ
  degreeTarget : ℚ

def straightLineMeshScales (k l : ℕ) (A M ε : ℚ) : BernsteinMeshScales :=
  let d : ℚ := ((k - 1) + (l - 1) : ℕ)
  let eta : ℚ := ε ^ 2 / (1024 * ((k + l : ℕ) : ℚ) * (A + 8) ^ 2)
  let alpha := ε / (16 * (d + 1))
  let rho := eta / (4 * (d + 1) ^ 2)
  let B0 := M * (46 : ℚ) ^ 3 * rho ^ (-3 : ℤ)
  let tau := alpha / (2 * d)
  ⟨eta, alpha, (3 * B0 * (d + 1) / tau) ^ 2⟩

def straightLineMeshTargets (k l : ℕ) (M alpha degree : ℚ) : ℚ × ℚ :=
  let d : ℚ := ((k - 1) + (l - 1) : ℕ)
  let common := 32 * (M + 1)
  (common * degree ^ 3 * d ^ 3 / alpha, common * degree ^ 2 * d ^ 2 / alpha)

/-- The only non-arithmetic operations are the three ceilings. -/
def straightLineBernsteinMeshes (k l : ℕ) (A M ε : ℚ) : RationalBernsteinMeshes :=
  let scales := straightLineMeshScales k l A M ε
  let n := Nat.ceil scales.degreeTarget
  let targets := straightLineMeshTargets k l M scales.alpha n
  ⟨scales.eta, n, Nat.ceil targets.1, Nat.ceil targets.2⟩

set_option maxHeartbeats 600000 in
/-- On the paper's inputs, the two minima choose their rational fractions,
the degree and direction floors are automatic, and the cubic grid term dominates. -/
theorem straightLineBernsteinMeshes_eq {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (hd : 1 ≤ (k - 1) + (l - 1)) {A M ε : ℚ}
    (hA : 0 ≤ A) (hM : 1 ≤ M) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    straightLineBernsteinMeshes k l A M ε = rationalBernsteinMeshes k l A M ε := by
  let d : ℚ := ((k - 1) + (l - 1) : ℕ)
  let Kl : ℚ := ((k + l : ℕ) : ℚ)
  let E := 1024 * Kl * (A + 8) ^ 2
  let eta := ε ^ 2 / E
  let alpha := ε / (16 * (d + 1))
  let rho := eta / (4 * (d + 1) ^ 2)
  let B0 := M * (46 : ℚ) ^ 3 * rho ^ (-3 : ℤ)
  let tau := alpha / (2 * d)
  let z := 3 * B0 * (d + 1) / tau
  let n := Nat.ceil (z ^ 2)
  let C := 32 * (M + 1)
  let v₁ := C * (n : ℚ) * d / ε
  let v₂ := 1 / (2 * eta)
  let v₃ := C * (n : ℚ) ^ 3 * d ^ 3 / alpha
  let w := C * (n : ℚ) ^ 2 * d ^ 2 / alpha
  have hdQ : 1 ≤ d := by
    change (1 : ℚ) ≤ (((k - 1) + (l - 1) : ℕ) : ℚ)
    exact_mod_cast hd
  have hdPos : 0 < d := zero_lt_one.trans_le hdQ
  have hKl : 1 ≤ Kl := by
    change (1 : ℚ) ≤ ((k + l : ℕ) : ℚ)
    exact_mod_cast (show 1 ≤ k + l by omega)
  have hAplus : 1 ≤ A + 8 := by linarith
  have hAsq : 1 ≤ (A + 8) ^ 2 := one_le_pow₀ hAplus
  have hE : 4 ≤ E := by
    calc
      (4 : ℚ) ≤ 1024 := by norm_num
      _ ≤ 1024 * Kl := le_mul_of_one_le_right (by norm_num) hKl
      _ ≤ E := le_mul_of_one_le_right (by positivity) hAsq
  have hEpos : 0 < E := by linarith
  have hηpos : 0 < eta := div_pos (sq_pos_of_pos hε) hEpos
  have hεsq : ε ^ 2 ≤ 1 := by
    calc
      ε ^ 2 = ε * ε := pow_two _
      _ ≤ 1 * 1 := mul_le_mul hε1 hε1 hε.le (by norm_num)
      _ = 1 := by norm_num
  have hηsmall : eta ≤ 1 / 4 := (div_le_iff₀ hEpos).2 (hεsq.trans (by linarith))
  have hηone : eta ≤ 1 := hηsmall.trans (by norm_num)
  have hαpos : 0 < alpha := by dsimp [alpha]; positivity
  have hαsixteen : alpha ≤ ε / 16 :=
    div_le_div_of_nonneg_left hε.le (by norm_num) (by linarith only [hdQ])
  have hαε : alpha ≤ ε := hαsixteen.trans (div_le_self hε.le (by norm_num))
  have hαone : alpha ≤ 1 := hαε.trans hε1
  have hτpos : 0 < tau := by dsimp [tau]; positivity
  have hτsmall : tau ≤ ε / 16 :=
    (div_le_self hαpos.le (by linarith only [hdQ])).trans hαsixteen
  have hτone : tau ≤ 1 := hτsmall.trans ((div_le_self hε.le (by norm_num)).trans hε1)
  have hρpos : 0 < rho := by dsimp [rho]; positivity
  have hρden : 1 ≤ 4 * (d + 1) ^ 2 := by
    have hD : 1 ≤ (d + 1) ^ 2 := one_le_pow₀ (by linarith only [hdQ])
    exact (show (1 : ℚ) ≤ 4 by norm_num).trans (le_mul_of_one_le_right (by norm_num) hD)
  have hρη : rho ≤ eta := div_le_self hηpos.le hρden
  have hInvη : 4 ≤ eta⁻¹ := by
    have h := one_div_le_one_div_of_le hηpos hηsmall
    norm_num [one_div] at h ⊢
    exact h
  have hInvρ : eta⁻¹ ≤ rho⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le hρpos hρη
  have hInvρone : 1 ≤ rho⁻¹ := (show (1 : ℚ) ≤ 4 by norm_num).trans (hInvη.trans hInvρ)
  have hM46 : 1 ≤ M * (46 : ℚ) ^ 3 := hM.trans (le_mul_of_one_le_right (by linarith) (by norm_num))
  have hB0 : eta⁻¹ ≤ B0 := by
    calc
      eta⁻¹ ≤ rho⁻¹ := hInvρ
      _ = rho⁻¹ ^ (1 : ℕ) := (pow_one _).symm
      _ ≤ rho⁻¹ ^ (3 : ℕ) := pow_le_pow_right₀ hInvρone (by decide)
      _ ≤ M * (46 : ℚ) ^ 3 * rho⁻¹ ^ (3 : ℕ) := le_mul_of_one_le_left (by positivity) hM46
      _ = B0 := by simp [B0, zpow_neg, inv_pow]
  have hB0nonneg : 0 ≤ B0 := (show (0 : ℚ) ≤ 4 by norm_num).trans (hInvη.trans hB0)
  have hz : B0 ≤ z := by
    change B0 ≤ 3 * B0 * (d + 1) / tau
    rw [le_div_iff₀ hτpos]
    calc
      B0 * tau ≤ B0 := mul_le_of_le_one_right hB0nonneg hτone
      _ ≤ 3 * B0 := le_mul_of_one_le_left hB0nonneg (by norm_num)
      _ ≤ 3 * B0 * (d + 1) := le_mul_of_one_le_right (by positivity) (by linarith only [hdQ])
  have hZone : 1 ≤ z := (show (1 : ℚ) ≤ 4 by norm_num).trans (hInvη.trans (hB0.trans hz))
  have hzSq : z ≤ z ^ 2 := by
    calc
      z = z ^ (1 : ℕ) := (pow_one _).symm
      _ ≤ z ^ (2 : ℕ) := pow_le_pow_right₀ hZone (by decide)
  have hnEta : eta⁻¹ ≤ (n : ℚ) := hB0.trans (hz.trans (hzSq.trans (Nat.le_ceil (z ^ 2))))
  have hnTwo : (2 : ℚ) ≤ (n : ℚ) := (show (2 : ℚ) ≤ 4 by norm_num).trans (hInvη.trans hnEta)
  have hn : 2 ≤ n := by exact_mod_cast hnTwo
  have hnPos : (0 : ℚ) < n := by linarith
  have hC : 1 ≤ C := by dsimp [C]; linarith
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hnCube : (n : ℚ) ≤ (n : ℚ) ^ 3 := by
    calc
      (n : ℚ) = (n : ℚ) ^ (1 : ℕ) := (pow_one _).symm
      _ ≤ (n : ℚ) ^ (3 : ℕ) := pow_le_pow_right₀ (by linarith) (by decide)
  have hdCube : d ≤ d ^ 3 := by
    calc
      d = d ^ (1 : ℕ) := (pow_one _).symm
      _ ≤ d ^ (3 : ℕ) := pow_le_pow_right₀ hdQ (by decide)
  have hNumerators : C * (n : ℚ) * d ≤ C * (n : ℚ) ^ 3 * d ^ 3 := by gcongr
  have hv₁ : v₁ ≤ v₃ := by
    exact (div_le_div_of_nonneg_right hNumerators hε.le).trans
      (div_le_div_of_nonneg_left (by positivity) hαpos hαε)
  have hv₂ : v₂ ≤ v₃ := by
    calc
      v₂ ≤ eta⁻¹ := by
        change 1 / (2 * eta) ≤ eta⁻¹
        simpa only [one_div] using one_div_le_one_div_of_le hηpos (by linarith only [hηpos] : eta ≤ 2 * eta)
      _ ≤ (n : ℚ) := hnEta
      _ ≤ C * (n : ℚ) * d := ((le_mul_of_one_le_left hnPos.le hC).trans
        (le_mul_of_one_le_right (by positivity) hdQ))
      _ ≤ C * (n : ℚ) ^ 3 * d ^ 3 := hNumerators
      _ ≤ v₃ := (le_div_iff₀ hαpos).2 (mul_le_of_le_one_right (by positivity) hαone)
  have hN : 1 ≤ Nat.ceil v₃ := Nat.ceil_pos.2 (by dsimp [v₃]; positivity)
  have hJ : 1 ≤ Nat.ceil w := Nat.ceil_pos.2 (by dsimp [w]; positivity)
  have hN₁ : Nat.ceil v₁ ≤ Nat.ceil v₃ := Nat.ceil_mono hv₁
  have hN₂ : Nat.ceil v₂ ≤ Nat.ceil v₃ := Nat.ceil_mono hv₂
  have hDegree : max 2 (Nat.ceil (z ^ 2)) = n := max_eq_right hn
  have hSize : max 1 (max (Nat.ceil v₁) (max (Nat.ceil v₂) (Nat.ceil v₃))) = Nat.ceil v₃ := by
    rw [max_eq_right hN₂, max_eq_right hN₁, max_eq_right hN]
  unfold straightLineBernsteinMeshes straightLineMeshScales straightLineMeshTargets rationalBernsteinMeshes
  dsimp only
  change (⟨eta, n, Nat.ceil v₃, Nat.ceil w⟩ : RationalBernsteinMeshes) = _
  rw [show min (1 / 4) eta = eta from min_eq_right hηsmall]
  rw [show min (ε / 16) (alpha / (2 * d)) = tau from min_eq_right hτsmall]
  rw [hDegree, hSize, max_eq_right hJ]

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
