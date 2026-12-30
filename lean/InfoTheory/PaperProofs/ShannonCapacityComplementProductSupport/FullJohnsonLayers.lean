import InfoTheory.PaperProofs.ShannonCapacityComplementProductSupport.ExplicitGaps
import InfoTheory.PaperProofs.ShannonCapacityComplementProductSupport.JohnsonRelabel
import Lean.Util.CollectAxioms

/-! The sharp growing-characteristic and fixed-field Johnson sequences in Theorem 3. -/

namespace InfoTheory.PaperProofs.ShannonCapacityComplementProduct

open InfoTheory InfoTheory.Known Filter
open scoped BigOperators Matrix Topology

/-- The number of vertices of the full layer with modulus `p`, subset size
`p² - 1`, and ground-set size `p^p`. -/
def fullJohnsonLayerSize (p : ℕ) : ℕ := Nat.choose (p ^ p) (p ^ 2 - 1)

/-- The stated ground-set size is exactly the integer power. -/
theorem ceil_exp_mul_log_eq_pow (p : ℕ) (hp : 0 < p) :
    ⌈Real.exp ((p : ℝ) * Real.log (p : ℝ))⌉₊ = p ^ p := by
  rw [Real.exp_nat_mul, Real.exp_log (Nat.cast_pos.mpr hp), ← Nat.cast_pow, Nat.ceil_natCast]

private theorem fullLayerThetaThreshold (p : ℕ) (hp : 24 ≤ p) :
    64 * (p ^ 2 - 1) ^ 9 ≤ p ^ p := by
  have h6 : 64 ≤ p ^ 6 :=
    (by decide : 64 ≤ 2 ^ 6).trans (Nat.pow_le_pow_left (by omega : 2 ≤ p) 6)
  calc
    64 * (p ^ 2 - 1) ^ 9 ≤ 64 * (p ^ 2) ^ 9 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
    _ = 64 * p ^ 18 := by rw [← pow_mul]
    _ ≤ p ^ 6 * p ^ 18 := Nat.mul_le_mul_right _ h6
    _ = p ^ 24 := by rw [← pow_add]
    _ ≤ p ^ p := Nat.pow_le_pow_right (by omega) hp

private theorem fullLayerLogLower (p : ℕ) (hp : 24 ≤ p) :
    ((p ^ 2 - 1 : ℕ) : ℝ) * ((p : ℝ) - 2) * Real.log (p : ℝ) ≤
      Real.log (fullJohnsonLayerSize p : ℝ) := by
  let k := p ^ 2 - 1
  let r := p ^ p
  have hp2 : p ≤ p ^ 2 := Nat.le_self_pow (by decide) p
  have hk : 1 ≤ k := by dsimp only [k]; omega
  have hkr : k ≤ r := (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hkpos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hrpos : 0 < (r : ℝ) := Nat.cast_pos.mpr (hk.trans hkr)
  have hlog := Real.log_le_log (pow_pos (div_pos hrpos hkpos) _)
    (pow_div_le_choose r k hk hkr)
  rw [Real.log_pow, Real.log_div hrpos.ne' hkpos.ne'] at hlog
  have hlogr : Real.log (r : ℝ) = (p : ℝ) * Real.log (p : ℝ) := by
    rw [show r = p ^ p from rfl, Nat.cast_pow, Real.log_pow]
  have hlogk : Real.log (k : ℝ) ≤ 2 * Real.log (p : ℝ) := by
    calc
      Real.log (k : ℝ) ≤ Real.log ((p : ℝ) ^ 2) := Real.log_le_log hkpos (by
        exact_mod_cast (Nat.sub_le (p ^ 2) 1))
      _ = _ := by rw [Real.log_pow]; norm_num
  calc
    (k : ℝ) * ((p : ℝ) - 2) * Real.log (p : ℝ)
        = (k : ℝ) * ((p : ℝ) * Real.log (p : ℝ) - 2 * Real.log (p : ℝ)) := by ring
    _ ≤ (k : ℝ) * (Real.log (r : ℝ) - Real.log (k : ℝ)) :=
      mul_le_mul_of_nonneg_left (by rw [hlogr]; linarith only [hlogk]) hkpos.le
    _ ≤ Real.log (fullJohnsonLayerSize p : ℝ) := hlog

private theorem fullLayerScale (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop,
      3 * (p : ℝ) ^ 2 * Real.log (p : ℝ) + 2 * (p : ℝ) ^ 2 ≤
        ((3 : ℝ) ^ ((2 : ℝ) / 3) + ε) * T3 (fullJohnsonLayerSize p) := by
  let x : ℕ → ℝ := fun p => (1 - 1 / (p : ℝ) ^ 2) * (1 - 2 / (p : ℝ))
  let y : ℕ → ℝ := fun p => 3 * (1 - 1 / Real.log (p : ℝ))
  let C : ℝ := (3 : ℝ) ^ ((2 : ℝ) / 3) + ε
  have hC : 0 ≤ C := by positivity
  have hP : Tendsto (fun p : ℕ => (p : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hP2 : Tendsto (fun p : ℕ => (p : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hP
  have hLogP : Tendsto (fun p : ℕ => Real.log (p : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hP
  have hX : Tendsto x atTop (𝓝 1) := by
    simpa [x] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (hP2.const_div_atTop 1)).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).sub (hP.const_div_atTop 2))
  have hY : Tendsto y atTop (𝓝 3) := by
    simpa [y] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (hLogP.const_div_atTop 1)).const_mul (3 : ℝ)
  have hL : Tendsto (fun p : ℕ => 3 + 2 / Real.log (p : ℝ)) atTop (𝓝 3) := by
    simpa using (tendsto_const_nhds (x := (3 : ℝ))).add (hLogP.const_div_atTop 2)
  have hR : Tendsto (fun p => C * (x p ^ ((2 : ℝ) / 3) * y p ^ ((1 : ℝ) / 3)))
      atTop (𝓝 (C * (3 : ℝ) ^ ((1 : ℝ) / 3))) := by
    have hx := hX.rpow_const (p := (2 : ℝ) / 3) (Or.inl (by norm_num : (1 : ℝ) ≠ 0))
    have hy := hY.rpow_const (p := (1 : ℝ) / 3) (Or.inl (by norm_num : (3 : ℝ) ≠ 0))
    simpa only [Real.one_rpow, one_mul] using ((hx.mul hy).const_mul C)
  have hLimPos : 0 < C * (3 : ℝ) ^ ((1 : ℝ) / 3) - 3 := by
    have hEq : (3 : ℝ) ^ ((2 : ℝ) / 3) * (3 : ℝ) ^ ((1 : ℝ) / 3) = 3 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
      norm_num
    dsimp only [C]
    nlinarith only [hEq, mul_pos hε (by positivity : 0 < (3 : ℝ) ^ ((1 : ℝ) / 3))]
  filter_upwards [(hR.sub hL).eventually (lt_mem_nhds hLimPos), eventually_ge_atTop 24]
    with p hlim hp
  have hpR : (24 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hpPos : (0 : ℝ) < p := by linarith
  have hL1 : 1 ≤ Real.log (p : ℝ) := by
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (p : ℝ) := Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hLogPos : 0 < Real.log (p : ℝ) := zero_lt_one.trans_le hL1
  have hInv2 : 1 / (p : ℝ) ^ 2 ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (pow_pos hpPos _) (by norm_num)]
    have hsq : (2 : ℝ) ^ 2 ≤ (p : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith only [hpR]) 2
    nlinarith only [hsq]
  have hInv : 2 / (p : ℝ) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ hpPos (by norm_num)]
    linarith only [hpR]
  have hXhalf : (1 : ℝ) / 2 ≤ x p := by
    calc
      (1 : ℝ) / 2 ≤ (3 / 4 : ℝ) * (3 / 4 : ℝ) := by norm_num
      _ ≤ x p := mul_le_mul (by linarith only [hInv2]) (by linarith only [hInv])
        (by norm_num) (by linarith only [hInv2])
  have hXnn : 0 ≤ x p := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hXhalf
  have hYnn : 0 ≤ y p := by
    have hInvLog : 1 / Real.log (p : ℝ) ≤ 1 := (div_le_one hLogPos).mpr hL1
    dsimp only [y]
    linarith only [hInvLog]
  let S : ℝ := Real.log (fullJohnsonLayerSize p : ℝ)
  have hS : x p * ((p : ℝ) ^ 3 * Real.log (p : ℝ)) ≤ S := by
    have hxEq : x p * ((p : ℝ) ^ 3 * Real.log (p : ℝ)) =
        ((p ^ 2 - 1 : ℕ) : ℝ) * ((p : ℝ) - 2) * Real.log (p : ℝ) := by
      dsimp only [x]
      rw [Nat.cast_sub (by nlinarith : 1 ≤ p ^ 2), Nat.cast_pow, Nat.cast_one]
      field_simp [hpPos.ne'] <;> ring
    rw [hxEq]
    exact fullLayerLogLower p hp
  have hSmin : (p : ℝ) ^ 3 / 2 ≤ S := by
    calc
      (p : ℝ) ^ 3 / 2 = (1 / 2 : ℝ) * ((p : ℝ) ^ 3 * 1) := by ring
      _ ≤ x p * ((p : ℝ) ^ 3 * Real.log (p : ℝ)) :=
        mul_le_mul hXhalf (mul_le_mul_of_nonneg_left hL1 (by positivity)) (by positivity) hXnn
      _ ≤ S := hS
  have hLogS : y p * Real.log (p : ℝ) ≤ Real.log S := by
    have hLogS0 := Real.log_le_log (by positivity : 0 < (p : ℝ) ^ 3 / 2) hSmin
    rw [Real.log_div (by positivity) (by norm_num), Real.log_pow] at hLogS0
    have hyEq : y p * Real.log (p : ℝ) = 3 * Real.log (p : ℝ) - 3 := by
      dsimp only [y]
      field_simp [hLogPos.ne'] <;> ring
    rw [hyEq]
    have hLogTwo := Real.log_two_lt_d9
    norm_num only [Nat.cast_ofNat] at hLogS0
    linarith only [hLogS0, hLogTwo]
  have hScalePow : ((p : ℝ) ^ 3 * Real.log (p : ℝ)) ^ ((2 : ℝ) / 3) *
        (Real.log (p : ℝ)) ^ ((1 : ℝ) / 3) = (p : ℝ) ^ 2 * Real.log (p : ℝ) := by
    rw [Real.mul_rpow (by positivity) hLogPos.le, ← Real.rpow_natCast (p : ℝ) 3,
      ← Real.rpow_mul hpPos.le, mul_assoc, ← Real.rpow_add hLogPos]
    norm_num
  have hPowS := Real.rpow_le_rpow (mul_nonneg hXnn (by positivity)) hS
    (by norm_num : (0 : ℝ) ≤ 2 / 3)
  have hPowLog := Real.rpow_le_rpow (mul_nonneg hYnn hLogPos.le) hLogS
    (by norm_num : (0 : ℝ) ≤ 1 / 3)
  rw [Real.mul_rpow hXnn (by positivity)] at hPowS
  rw [Real.mul_rpow hYnn hLogPos.le] at hPowLog
  have hBound : (x p ^ ((2 : ℝ) / 3) * y p ^ ((1 : ℝ) / 3)) *
        ((p : ℝ) ^ 2 * Real.log (p : ℝ)) ≤ T3 (fullJohnsonLayerSize p) := by
    unfold T3
    rw [← hScalePow]
    calc
      _ = (x p ^ ((2 : ℝ) / 3) * ((p : ℝ) ^ 3 * Real.log (p : ℝ)) ^ ((2 : ℝ) / 3)) *
          (y p ^ ((1 : ℝ) / 3) * (Real.log (p : ℝ)) ^ ((1 : ℝ) / 3)) := by ring
      _ ≤ _ := mul_le_mul hPowS hPowLog (by positivity)
        (Real.rpow_nonneg ((by positivity : 0 ≤ (p : ℝ) ^ 3 / 2).trans hSmin) _)
  have hLimLe : 3 + 2 / Real.log (p : ℝ) ≤
      C * (x p ^ ((2 : ℝ) / 3) * y p ^ ((1 : ℝ) / 3)) := by
    have h : 0 < C * (x p ^ ((2 : ℝ) / 3) * y p ^ ((1 : ℝ) / 3)) -
        (3 + 2 / Real.log (p : ℝ)) := hlim
    linarith only [h]
  calc
    3 * (p : ℝ) ^ 2 * Real.log (p : ℝ) + 2 * (p : ℝ) ^ 2 =
        (3 + 2 / Real.log (p : ℝ)) * ((p : ℝ) ^ 2 * Real.log (p : ℝ)) := by
          field_simp [hLogPos.ne'] <;> ring
    _ ≤ (C * (x p ^ ((2 : ℝ) / 3) * y p ^ ((1 : ℝ) / 3))) *
        ((p : ℝ) ^ 2 * Real.log (p : ℝ)) :=
      mul_le_mul_of_nonneg_right hLimLe (by positivity)
    _ = C * ((x p ^ ((2 : ℝ) / 3) * y p ^ ((1 : ℝ) / 3)) *
        ((p : ℝ) ^ 2 * Real.log (p : ℝ))) := mul_assoc _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hBound hC


private theorem fullLayerSize_ge_modulus (p : ℕ) (hp : 24 ≤ p) : p ≤ fullJohnsonLayerSize p := by
  have hp2 : p ≤ p ^ 2 := Nat.le_self_pow (by decide) p
  have hk : 1 ≤ p ^ 2 - 1 := by omega
  have hLogPos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  have hkR : (1 : ℝ) ≤ ((p ^ 2 - 1 : ℕ) : ℝ) := by exact_mod_cast hk
  have hpR : (24 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hLog : Real.log (p : ℝ) ≤ Real.log (fullJohnsonLayerSize p : ℝ) := by
    calc
      Real.log (p : ℝ) = 1 * Real.log (p : ℝ) := (one_mul _).symm
      _ ≤ (((p ^ 2 - 1 : ℕ) : ℝ) * ((p : ℝ) - 2)) * Real.log (p : ℝ) :=
        mul_le_mul_of_nonneg_right
          (one_le_mul_of_one_le_of_one_le hkR (by linarith)) hLogPos.le
      _ ≤ _ := fullLayerLogLower p hp
  have hkr : p ^ 2 - 1 ≤ p ^ p :=
    (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hNpos : 0 < (fullJohnsonLayerSize p : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkr)
  have h := Real.exp_le_exp.mpr hLog
  rw [Real.exp_log (by positivity), Real.exp_log hNpos] at h
  exact_mod_cast h

/-- For the stated full layers, the scalar minrank bound from the binomial
certificate and the exact theta estimate yield the sharp hybrid exponent. -/
theorem full_layer_hybrid_product (hJSDP : JohnsonSchemeSDP) :
    ∀ ε : ℝ, 0 < ε → ∃ p₀ : ℕ, ∀ (p : ℕ), p₀ ≤ p →
      ∀ (F : Type) [Field F],
        let r := p ^ p
        let k := p ^ 2 - 1
        let G := modIntGraph r k p
        minrank F G ≤ Nat.choose r (p - 1) →
        lovaszTheta Gᶜ * (minrank F G : ℝ) ≤
          Real.exp (((3 : ℝ) ^ ((2 : ℝ) / 3) + ε) * T3 (fullJohnsonLayerSize p)) := by
  intro ε hε
  obtain ⟨p₀, hP⟩ := eventually_atTop.1 ((fullLayerScale ε hε).and (eventually_ge_atTop 24))
  refine ⟨p₀, ?_⟩
  intro p hp F _ r k G hRank
  obtain ⟨hScale, hp24⟩ := hP p hp
  let m := p - 1
  have hmp : m + 1 = p := by dsimp only [m]; omega
  have hmpR : (m : ℝ) + 1 = p := by exact_mod_cast hmp
  have hm : 1 ≤ m := by dsimp only [m]; omega
  have hEq : (m + 1) * p - 1 = k := by rw [hmp]; dsimp only [k]; rw [pow_two]
  have hr64 : 64 * k ^ 9 ≤ r := fullLayerThetaThreshold p hp24
  have hr64R : 64 * (k : ℝ) ^ 9 ≤ (r : ℝ) := by exact_mod_cast hr64
  have hpPos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hrPos : (0 : ℝ) < r := by dsimp only [r]; positivity
  have hmLe : (m : ℝ) ≤ p := by exact_mod_cast Nat.sub_le p 1
  have hmNN : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hLogP : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  have hLogR : Real.log (r : ℝ) = (p : ℝ) * Real.log (p : ℝ) := by
    dsimp only [r]
    rw [Nat.cast_pow, Real.log_pow]
  have hr' : 64 * ((m + 1) * p - 1) ^ 9 ≤ r := by rw [hEq]; exact hr64
  obtain ⟨_, _, _, _, _, hUpper⟩ :=
    exact_lovasz_theta_modIntGraph hJSDP r p m (by omega) hm hr'
  change lovaszTheta (modIntGraph r ((m + 1) * p - 1) p)ᶜ ≤
    (1 + 32 * (((m + 1) * p - 1 : ℕ) : ℝ) ^ 9 / (r : ℝ)) *
      ckp m p * (r : ℝ) ^ m at hUpper
  rw [hEq] at hUpper
  have hFactor : 1 + 32 * (k : ℝ) ^ 9 / (r : ℝ) ≤ 2 := by
    have h : 32 * (k : ℝ) ^ 9 / (r : ℝ) ≤ 1 := (div_le_one hrPos).mpr
      (by nlinarith only [hr64R, pow_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) 9])
    linarith only [h]
  have hCkp : ckp m p ≤ Real.exp ((m : ℝ) * p) * (p : ℝ) ^ (m * (p - 1)) := by
    simpa only [hmpR] using ckp_le_exp_mul_pow m p hm (by omega)
  have hCkpNN : 0 ≤ ckp m p := by
    unfold ckp
    exact div_nonneg (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
      (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
  let M := 2 * (Real.exp ((m : ℝ) * p) * (p : ℝ) ^ (m * (p - 1))) * (r : ℝ) ^ m
  have hM : 0 < M := by dsimp only [M]; positivity
  have hTheta : lovaszTheta Gᶜ ≤ M := by
    refine hUpper.trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul hFactor hCkp hCkpNN (by norm_num))
      (by positivity)
  have hRankR : (minrank F G : ℝ) ≤ (r : ℝ) ^ m := by
    exact_mod_cast hRank.trans (choose_le_pow_self r m)
  have hLogM : Real.log (M * (r : ℝ) ^ m) =
      Real.log 2 + (m : ℝ) * p + (m : ℝ) * (m : ℝ) * Real.log (p : ℝ) +
        2 * (m : ℝ) * p * Real.log (p : ℝ) := by
    dsimp only [M]
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
    simp only [Real.log_exp, Real.log_pow, hLogR]
    push_cast
    change _ = Real.log 2 + (m : ℝ) * p + (m : ℝ) * (m : ℝ) * Real.log (p : ℝ) +
      2 * (m : ℝ) * p * Real.log (p : ℝ)
    ring
  have hBoundLog : Real.log (M * (r : ℝ) ^ m) ≤
      3 * (p : ℝ) ^ 2 * Real.log (p : ℝ) + 2 * (p : ℝ) ^ 2 := by
    have hmSq : (m : ℝ) * m ≤ (p : ℝ) ^ 2 := by nlinarith only [hmLe, hmNN, hpPos]
    have hmP : (m : ℝ) * p ≤ (p : ℝ) ^ 2 := by nlinarith only [hmLe, hpPos]
    have h1 := mul_le_mul_of_nonneg_right hmSq hLogP.le
    have h2 := mul_le_mul_of_nonneg_right hmP hLogP.le
    have hLogTwo := Real.log_two_lt_d9
    have hpR : (24 : ℝ) ≤ p := by exact_mod_cast hp24
    linarith only [hLogM, h1, h2, hmP, hLogTwo,
      show (1 : ℝ) ≤ (p : ℝ) ^ 2 by nlinarith only [hpR]]
  calc
    lovaszTheta Gᶜ * (minrank F G : ℝ) ≤ M * (r : ℝ) ^ m :=
      mul_le_mul hTheta hRankR (Nat.cast_nonneg _) hM.le
    _ = Real.exp (Real.log (M * (r : ℝ) ^ m)) :=
      (Real.exp_log (mul_pos hM (pow_pos hrPos _))).symm
    _ ≤ _ := Real.exp_le_exp.mpr (hBoundLog.trans hScale)

private theorem fullLayer_prime_power_minrank_le (hHA : HaemersAlonBounds)
    (ℓ a : ℕ) [Fact (Nat.Prime ℓ)] (ha : 1 ≤ a) (hq : 24 ≤ ℓ ^ a) :
    let q := ℓ ^ a
    minrank (ZMod ℓ) (modIntGraph (q ^ q) (q ^ 2 - 1) q) ≤ Nat.choose (q ^ q) (q - 1) := by
  intro q
  have hq2 : q ≤ q ^ 2 := Nat.le_self_pow (by decide) q
  have hk1 : 1 ≤ q ^ 2 - 1 := by omega
  have hk9 : q ^ 2 - 1 ≤ (q ^ 2 - 1) ^ 9 := Nat.le_self_pow (by decide) _
  have hr2k : 2 * (q ^ 2 - 1) ≤ q ^ q := by
    have h := fullLayerThetaThreshold q hq
    omega
  have hk : (q - 1 + 1) * q - 1 = q ^ 2 - 1 := by
    rw [Nat.sub_add_cancel (by omega), pow_two]
  have hr' : 2 * ((q - 1 + 1) * ℓ ^ a - 1) ≤ q ^ q := by
    change 2 * ((q - 1 + 1) * q - 1) ≤ q ^ q
    rw [hk]
    exact hr2k
  have h := prime_power_modInt_minrank_le hHA ℓ a (q - 1) (q ^ q) ha hr'
  change minrank (ZMod ℓ)
    (modIntGraph (q ^ q) ((q - 1 + 1) * q - 1) q) ≤ Nat.choose (q ^ q) (q - 1) at h
  rwa [hk] at h

/-- Theorem 3(a) on the exact full-layer sequence printed in the manuscript. -/
theorem explicit_gap_full_johnson_sequence
    (hJSDP : JohnsonSchemeSDP) (hHA : HaemersAlonBounds)
    (hLovasz : LovaszComplementBounds) :
    ∀ ε : ℝ, 0 < ε → ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact (Nat.Prime p)], p₀ ≤ p →
      let r := ⌈Real.exp ((p : ℝ) * Real.log (p : ℝ))⌉₊
      let k := p ^ 2 - 1
      let N := Nat.choose r k
      let G := modIntGraph r k p
      let d := ((3 : ℝ) ^ ((2 : ℝ) / 3) + ε) * T3 N
      2 * k ≤ r ∧
      (∀ U V : JohnsonVertex r k, ∃ e : G ≃g G, e U = V) ∧
      lovaszTheta G * lovaszTheta Gᶜ = (N : ℝ) ∧
      lovaszTheta Gᶜ * shannonCapacity G ≤ lovaszTheta Gᶜ * (minrank (ZMod p) G : ℝ) ∧
      lovaszTheta Gᶜ * (minrank (ZMod p) G : ℝ) ≤ Real.exp d ∧
      (N : ℝ) * Real.exp (-d) ≤ lovaszTheta G / (minrank (ZMod p) G : ℝ) ∧
      lovaszTheta G / (minrank (ZMod p) G : ℝ) ≤ lovaszTheta G / shannonCapacity G := by
  intro ε hε
  obtain ⟨p₀, hProd⟩ := full_layer_hybrid_product hJSDP ε hε
  refine ⟨max p₀ 24, ?_⟩
  intro p _ hp
  have hp24 : 24 ≤ p := (le_max_right _ _).trans hp
  rw [ceil_exp_mul_log_eq_pow p (by omega)]
  dsimp only
  have hTheta := fullLayerThetaThreshold p hp24
  have hkPow : p ^ 2 - 1 ≤ (p ^ 2 - 1) ^ 9 := Nat.le_self_pow (by decide) _
  have hr : 2 * (p ^ 2 - 1) ≤ p ^ p := by omega
  have hMinRank : minrank (ZMod p) (modIntGraph (p ^ p) (p ^ 2 - 1) p) ≤
      Nat.choose (p ^ p) (p - 1) := by
    let bound (q : ℕ) : Prop :=
      minrank (ZMod p) (modIntGraph (q ^ q) (q ^ 2 - 1) q) ≤ Nat.choose (q ^ q) (q - 1)
    have h : bound (p ^ 1) := fullLayer_prime_power_minrank_le hHA p 1 (by decide)
      (by simpa only [pow_one] using hp24)
    exact (congrArg bound (pow_one p)).mp h
  haveI : Nonempty (JohnsonVertex (p ^ p) (p ^ 2 - 1)) :=
    Fintype.card_pos_iff.mp (by rw [card_johnsonVertex]; exact Nat.choose_pos (by omega))
  let G := modIntGraph (p ^ p) (p ^ 2 - 1) p
  have hBound := hProd p ((le_max_left _ _).trans hp) (ZMod p) hMinRank
  have hRatios := theta_ratios_of_product_le hLovasz hHA _ _ hBound
  rw [card_johnsonVertex] at hRatios
  have hCap : lovaszTheta Gᶜ * shannonCapacity G ≤ lovaszTheta Gᶜ * (minrank (ZMod p) G : ℝ) :=
    mul_le_mul_of_nonneg_left (hHA.shannon_le_minrank (ZMod p) G)
      ((Nat.cast_nonneg _).trans (indepNumber_le_lovaszTheta Gᶜ))
  exact ⟨hr, johnsonGraph_vertex_transitive _ _ _, hLovasz.johnson_vt _ _ _,
    hCap, hBound, hRatios⟩

/-- A sharp unbounded sequence at every fixed prime field, including the
binary sequence in Theorem 3(b). -/
theorem explicit_gap_fixed_field_sharp_subsequence
    (hJSDP : JohnsonSchemeSDP) (hHA : HaemersAlonBounds)
    (hLovasz : LovaszComplementBounds) (ℓ : ℕ) [Fact (Nat.Prime ℓ)] :
    ∀ ε : ℝ, 0 < ε → ∃ a₀ : ℕ, 1 ≤ a₀ ∧ ∀ a : ℕ, a₀ ≤ a →
      let q := ℓ ^ a
      let N := fullJohnsonLayerSize q
      let G := modIntGraph (q ^ q) (q ^ 2 - 1) q
      a ≤ N ∧
      lovaszTheta Gᶜ * (minrank (ZMod ℓ) G : ℝ) ≤
        Real.exp (((3 : ℝ) ^ ((2 : ℝ) / 3) + ε) * T3 N) ∧
      (N : ℝ) * Real.exp (-(((3 : ℝ) ^ ((2 : ℝ) / 3) + ε) * T3 N)) ≤
        lovaszTheta G / (minrank (ZMod ℓ) G : ℝ) := by
  intro ε hε
  obtain ⟨p₀, hProd⟩ := full_layer_hybrid_product hJSDP ε hε
  refine ⟨max p₀ 24, (by decide : 1 ≤ 24).trans (le_max_right _ _), fun a ha => ?_⟩
  have ha24 : 24 ≤ a := (le_max_right p₀ 24).trans ha
  let q := ℓ ^ a
  have hℓ : 2 ≤ ℓ := (Fact.out : Nat.Prime ℓ).two_le
  have haq : a ≤ q := (Nat.lt_two_pow_self (n := a)).le.trans (Nat.pow_le_pow_left hℓ a)
  have hq24 : 24 ≤ q := ha24.trans haq
  have hq₀ : p₀ ≤ q := ((le_max_left p₀ 24).trans ha).trans haq
  have hN : a ≤ fullJohnsonLayerSize q := haq.trans (fullLayerSize_ge_modulus q hq24)
  have hMinRank := fullLayer_prime_power_minrank_le hHA ℓ a (by omega) hq24
  have hBound := hProd q hq₀ (ZMod ℓ) hMinRank
  have hkPow : q ^ 2 - 1 ≤ (q ^ 2 - 1) ^ 9 := Nat.le_self_pow (by decide) _
  have hr64 := fullLayerThetaThreshold q hq24
  have hCardPos : 0 < Nat.choose (q ^ q) (q ^ 2 - 1) := Nat.choose_pos (by omega)
  have : Nonempty (JohnsonVertex (q ^ q) (q ^ 2 - 1)) :=
    Fintype.card_pos_iff.mp (by rwa [card_johnsonVertex])
  have hrRatio := (theta_ratios_of_product_le hLovasz hHA _ _ hBound).1
  rw [card_johnsonVertex] at hrRatio
  exact ⟨hN, hBound, hrRatio⟩

end InfoTheory.PaperProofs.ShannonCapacityComplementProduct

open Lean InfoTheory.PaperProofs.ShannonCapacityComplementProduct in
run_cmd do
  for decl in [``ceil_exp_mul_log_eq_pow, ``explicit_gap_full_johnson_sequence,
      ``explicit_gap_fixed_field_sharp_subsequence] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
