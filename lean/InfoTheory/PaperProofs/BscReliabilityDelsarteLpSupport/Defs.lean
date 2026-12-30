import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Finset.Card
import Mathlib.Order.LiminfLimsup

/-!
# Core Definitions for `bsc-reliability-delsarte-lp`

Base-2 entropy and divergence functions, BSC/BISO/BEC channel parameters,
indexed binary codebooks, Bhattacharyya pair energy `S_z(C)`, Krawtchouk
polynomials, Delsarte linear program optima `S_D(n, M, z)` and `D(n, d)`,
and asymptotic reliability / energy exponents.
-/

noncomputable section

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Real Finset Filter Topology

/-! ### Base-2 Logarithm, Binary Entropy, and Relative Entropy -/

/-- Base-2 logarithm. -/
def log2 (x : ℝ) : ℝ := Real.log x / Real.log 2

lemma log2_pos_log2 : 0 < Real.log 2 := Real.log_pos one_lt_two

lemma log2_one : log2 1 = 0 := by simp [log2]

lemma log2_two : log2 2 = 1 := by
  simp [log2, div_self log2_pos_log2.ne']

lemma log2_mul {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    log2 (x * y) = log2 x + log2 y := by
  simp only [log2, Real.log_mul hx hy, add_div]

lemma log2_div {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    log2 (x / y) = log2 x - log2 y := by
  simp only [log2, Real.log_div hx hy, sub_div]

lemma log2_rpow {x : ℝ} (hx : 0 < x) (y : ℝ) :
    log2 (x ^ y) = y * log2 x := by
  simp only [log2, Real.log_rpow hx, mul_div_assoc]

lemma log2_pow (x : ℝ) (n : ℕ) : log2 (x ^ n) = n * log2 x := by
  simp only [log2, Real.log_pow, mul_div_assoc]

lemma log2_inv (x : ℝ) : log2 x⁻¹ = -log2 x := by
  simp only [log2, Real.log_inv, neg_div]

lemma log2_le_log2 {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : log2 x ≤ log2 y :=
  div_le_div_of_nonneg_right (Real.log_le_log hx hxy) log2_pos_log2.le

lemma log2_lt_log2 {x y : ℝ} (hx : 0 < x) (hxy : x < y) : log2 x < log2 y :=
  div_lt_div_of_pos_right (Real.log_lt_log hx hxy) log2_pos_log2

/-- Base-2 binary entropy `h₂(x) = -x log₂ x - (1 - x) log₂ (1 - x)`. -/
def h2 (x : ℝ) : ℝ := Real.binEntropy x / Real.log 2

lemma h2_eq (x : ℝ) : h2 x = -x * log2 x - (1 - x) * log2 (1 - x) := by
  simp only [h2, Real.binEntropy, log2, Real.log_inv]
  ring

lemma h2_zero : h2 0 = 0 := by simp [h2, Real.binEntropy]

lemma h2_one : h2 1 = 0 := by simp [h2, Real.binEntropy]

lemma h2_half : h2 (1 / 2) = 1 := by
  rw [h2_eq]
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by ring
  rw [h1, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, log2_inv, log2_two]
  ring

lemma h2_symm (x : ℝ) : h2 (1 - x) = h2 x := by
  simp only [h2, Real.binEntropy, sub_sub_cancel]
  ring

lemma h2_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ h2 x := by
  exact div_nonneg (Real.binEntropy_nonneg hx0 hx1) log2_pos_log2.le

lemma h2_le_one (x : ℝ) : h2 x ≤ 1 := by
  rw [h2, div_le_one log2_pos_log2]
  exact Real.binEntropy_le_log_two

lemma continuous_h2 : Continuous h2 := by
  have heq : h2 = fun x => (-(x * Real.log x) - (1 - x) * Real.log (1 - x)) / Real.log 2 := by
    ext x; simp only [h2, Real.binEntropy, Real.log_inv]; ring
  rw [heq]
  have h1 : Continuous (fun x : ℝ => x * Real.log x) := Real.continuous_mul_log
  have h2' : Continuous (fun x : ℝ => (1 - x) * Real.log (1 - x)) :=
    Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
  exact ((h1.neg).sub h2').div_const (Real.log 2)

lemma hasDerivAt_h2 {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt h2 (log2 ((1 - x) / x)) x := by
  have h1 : HasDerivAt Real.binEntropy (Real.log ((1 - x) / x)) x := by
    have := Real.hasDerivAt_binEntropy hx0.ne' hx1.ne
    rwa [← Real.log_div (sub_pos.mpr hx1).ne' hx0.ne'] at this
  exact h1.div_const (Real.log 2)

lemma h2_strictMonoOn : StrictMonoOn h2 (Set.Icc 0 (1 / 2)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / 2))
  · exact continuous_h2.continuousOn
  · intro x hx
    rw [interior_Icc] at hx
    have hx0 : 0 < x := hx.1
    have hx1 : x < 1 := by linarith [hx.2]
    rw [(hasDerivAt_h2 hx0 hx1).deriv]
    have hgt : 1 < (1 - x) / x := by
      rw [one_lt_div hx0]; linarith [hx.2]
    exact div_pos (Real.log_pos hgt) log2_pos_log2

lemma h2_strictAntiOn : StrictAntiOn h2 (Set.Icc (1 / 2) 1) := by
  intro x hx y hy hxy
  have h1 : 1 - y < 1 - x := by linarith
  have hy' : 1 - y ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hx' : 1 - x ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  rw [← h2_symm x, ← h2_symm y]
  exact h2_strictMonoOn hy' hx' h1

/-- Base-2 binary relative entropy `D₂(x ‖ y)`. -/
def D2 (x y : ℝ) : ℝ :=
  x * log2 (x / y) + (1 - x) * log2 ((1 - x) / (1 - y))

lemma h2_add_D2 {x d : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hd0 : 0 < d) (hd1 : d < 1) :
    h2 x + D2 x d = h2 d + (x - d) * log2 ((1 - d) / d) := by
  rw [h2_eq x, h2_eq d, D2,
    log2_div hx0.ne' hd0.ne',
    log2_div (sub_pos.mpr hx1).ne' (sub_pos.mpr hd1).ne',
    log2_div (sub_pos.mpr hd1).ne' hd0.ne']
  ring

/-! ### Channel Parameters and Energy-Entropy Functional -/

/-- BSC Bhattacharyya parameter `z(p) = 2 √(p(1 - p))`. -/
def zBSC (p : ℝ) : ℝ := 2 * Real.sqrt (p * (1 - p))

lemma zBSC_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 0 < zBSC p := by
  unfold zBSC
  positivity

lemma zBSC_lt_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) : zBSC p < 1 := by
  unfold zBSC
  have h : p * (1 - p) < 1 / 4 := by nlinarith
  have hs : Real.sqrt (p * (1 - p)) < 1 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    nlinarith
  linarith

/-- Negative log-affinity `b = -log₂ z`. -/
def bParam (z : ℝ) : ℝ := -log2 z

lemma bParam_pos {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) : 0 < bParam z := by
  unfold bParam
  have := log2_lt_log2 hz0 hz1
  rw [log2_one] at this
  linarith

/-- Cutoff rate `a_z = 1 - log₂(1 + z)`. -/
def aParam (z : ℝ) : ℝ := 1 - log2 (1 + z)

lemma aParam_pos {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) : 0 < aParam z := by
  unfold aParam
  have := log2_lt_log2 (by linarith : 0 < 1 + z) (by linarith : 1 + z < 2)
  rw [log2_two] at this
  linarith

/-- Tilting distance `q = z / (1 + z)`. -/
def qParam (z : ℝ) : ℝ := z / (1 + z)

lemma qParam_pos {z : ℝ} (hz0 : 0 < z) : 0 < qParam z := by
  unfold qParam; positivity

lemma qParam_lt_half {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) : qParam z < 1 / 2 := by
  unfold qParam
  rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
  linarith

/-- Energy-entropy functional `G_z(δ) = b δ + 1 - h₂(δ)`. -/
def Gz (z δ : ℝ) : ℝ := bParam z * δ + 1 - h2 δ

lemma Gz_at_q {z : ℝ} (hz0 : 0 < z) : Gz z (qParam z) = aParam z := by
  unfold Gz bParam aParam qParam
  rw [h2_eq]
  have h1z : 0 < 1 + z := by linarith
  have h1q : 1 - z / (1 + z) = 1 / (1 + z) := by field_simp; ring
  rw [h1q, log2_div hz0.ne' h1z.ne', log2_div one_ne_zero h1z.ne', log2_one]
  field_simp
  ring

lemma hasDerivAt_Gz {z δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    HasDerivAt (Gz z) (bParam z - log2 ((1 - δ) / δ)) δ := by
  have h1 : HasDerivAt (fun x => bParam z * x + 1) (bParam z) δ := by
    simpa using (hasDerivAt_id δ).const_mul (bParam z) |>.add_const 1
  exact h1.sub (hasDerivAt_h2 hδ0 hδ1)

lemma Gz_deriv_eq_zero_iff {z δ : ℝ} (hz0 : 0 < z) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    bParam z - log2 ((1 - δ) / δ) = 0 ↔ δ = qParam z := by
  unfold bParam qParam
  have h1z : 0 < 1 + z := by linarith
  have h1δ : 0 < 1 - δ := by linarith
  constructor
  · intro h
    have hlog : Real.log ((1 - δ) / δ) = Real.log z⁻¹ := by
      have : log2 ((1 - δ) / δ) = log2 z⁻¹ := by rw [log2_inv]; linarith
      unfold log2 at this
      exact (div_left_inj₀ log2_pos_log2.ne').mp this
    have heq : (1 - δ) / δ = z⁻¹ :=
      Real.log_injOn_pos (Set.mem_Ioi.mpr (div_pos h1δ hδ0)) (Set.mem_Ioi.mpr (inv_pos.mpr hz0)) hlog
    rw [div_eq_iff hδ0.ne', inv_eq_one_div, one_div_mul_eq_div, eq_div_iff hz0.ne'] at heq
    rw [eq_div_iff h1z.ne']
    linarith
  · intro h
    subst h
    have h1 : (1 - z / (1 + z)) / (z / (1 + z)) = z⁻¹ := by
      field_simp; ring
    rw [h1, log2_inv]
    ring

lemma Gz_deriv_pos_iff {z δ : ℝ} (hz0 : 0 < z) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < bParam z - log2 ((1 - δ) / δ) ↔ qParam z < δ := by
  unfold bParam qParam
  have h1z : 0 < 1 + z := by linarith
  have h1δ : 0 < 1 - δ := by linarith
  have hiff : 0 < -log2 z - log2 ((1 - δ) / δ) ↔ log2 ((1 - δ) / δ) < log2 z⁻¹ := by
    rw [log2_inv]; constructor <;> intro h <;> linarith
  rw [hiff]
  constructor
  · intro h
    have hlt : (1 - δ) / δ < z⁻¹ := by
      by_contra hge
      push Not at hge
      exact not_le.mpr h (log2_le_log2 (inv_pos.mpr hz0) hge)
    rw [div_lt_iff₀ hδ0, inv_eq_one_div, one_div_mul_eq_div, lt_div_iff₀ hz0] at hlt
    rw [div_lt_iff₀ h1z]
    linarith
  · intro h
    rw [div_lt_iff₀ h1z] at h
    have hlt : (1 - δ) / δ < z⁻¹ := by
      rw [div_lt_iff₀ hδ0, inv_eq_one_div, one_div_mul_eq_div, lt_div_iff₀ hz0]
      linarith
    exact log2_lt_log2 (div_pos h1δ hδ0) hlt

lemma Gz_strictMonoOn_right {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    StrictMonoOn (Gz z) (Set.Icc (qParam z) (1 / 2)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc (qParam z) (1 / 2))
  · exact ((continuous_const.mul continuous_id).add continuous_const |>.sub
      continuous_h2).continuousOn
  · intro δ hδ
    rw [interior_Icc] at hδ
    have hδ0 : 0 < δ := lt_trans (qParam_pos hz0) hδ.1
    have hδ1 : δ < 1 := by linarith [hδ.2]
    rw [(hasDerivAt_Gz hδ0 hδ1).deriv]
    exact (Gz_deriv_pos_iff hz0 hδ0 hδ1).mpr hδ.1

lemma Gz_strictAntiOn_left {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    StrictAntiOn (Gz z) (Set.Icc 0 (qParam z)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc 0 (qParam z))
  · exact ((continuous_const.mul continuous_id).add continuous_const |>.sub
      continuous_h2).continuousOn
  · intro δ hδ
    rw [interior_Icc] at hδ
    have hδ0 : 0 < δ := hδ.1
    have hδ1 : δ < 1 := lt_trans hδ.2 (lt_trans (qParam_lt_half hz0 hz1) (by norm_num))
    rw [(hasDerivAt_Gz hδ0 hδ1).deriv]
    have hnot : ¬ (qParam z < δ) := not_lt.mpr hδ.2.le
    have hne : bParam z - log2 ((1 - δ) / δ) ≠ 0 := by
      intro heq
      have := (Gz_deriv_eq_zero_iff hz0 hδ0 hδ1).mp heq
      linarith [hδ.2]
    have hle : bParam z - log2 ((1 - δ) / δ) ≤ 0 := by
      by_contra hgt
      push Not at hgt
      exact hnot ((Gz_deriv_pos_iff hz0 hδ0 hδ1).mp hgt)
    exact lt_of_le_of_ne hle hne

lemma Gz_ge_aParam {z δ : ℝ} (hz0 : 0 < z) (hz1 : z < 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) :
    aParam z ≤ Gz z δ := by
  rw [← Gz_at_q hz0]
  rcases le_total δ (qParam z) with hle | hge
  · rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · exact (Gz_strictAntiOn_left hz0 hz1 ⟨hδ0, hle⟩ ⟨(qParam_pos hz0).le, le_rfl⟩ hlt).le
  · rcases eq_or_lt_of_le hge with rfl | hlt
    · exact le_rfl
    · exact (Gz_strictMonoOn_right hz0 hz1 ⟨le_rfl, (qParam_lt_half hz0 hz1).le⟩ ⟨hge, hδ1⟩ hlt).le

lemma Gz_gt_aParam_of_ne {z δ : ℝ} (hz0 : 0 < z) (hz1 : z < 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) (hne : δ ≠ qParam z) :
    aParam z < Gz z δ := by
  rw [← Gz_at_q hz0]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact Gz_strictAntiOn_left hz0 hz1 ⟨hδ0, hlt.le⟩ ⟨(qParam_pos hz0).le, le_rfl⟩ hlt
  · exact Gz_strictMonoOn_right hz0 hz1 ⟨le_rfl, (qParam_lt_half hz0 hz1).le⟩ ⟨hgt.le, hδ1⟩ hgt

/-- Threshold rates `R_x = 1 - h₂(q)`, `τ₁`, `R₁(z) = h₂(τ₁)`. -/
def Rx (z : ℝ) : ℝ := 1 - h2 (qParam z)

def tau1 (z : ℝ) : ℝ := (1 - Real.sqrt z) ^ 2 / (2 * (1 + z))

def R1 (z : ℝ) : ℝ := h2 (tau1 z)

lemma tau1_eq_mrrw1_arg {z : ℝ} (hz0 : 0 < z) :
    tau1 z = 1 / 2 - Real.sqrt (qParam z * (1 - qParam z)) := by
  unfold tau1 qParam
  have h1z : 0 < 1 + z := by linarith
  have hq : z / (1 + z) * (1 - z / (1 + z)) = z / (1 + z) ^ 2 := by
    field_simp; ring
  rw [hq, Real.sqrt_div hz0.le, Real.sqrt_sq h1z.le]
  have hsq : Real.sqrt z ^ 2 = z := Real.sq_sqrt hz0.le
  field_simp
  nlinarith [hsq]

/-- First MRRW rate bound `MRRW1(δ) = h₂(1/2 - √(δ(1-δ)))`. -/
def MRRW1 (δ : ℝ) : ℝ := h2 (1 / 2 - Real.sqrt (δ * (1 - δ)))

lemma R1_eq_MRRW1_q {z : ℝ} (hz0 : 0 < z) : R1 z = MRRW1 (qParam z) := by
  unfold R1 MRRW1
  rw [tau1_eq_mrrw1_arg hz0]

/-- Critical rate of BSC(p): `R_crit(p) = 1 - h₂(√p / (√p + √(1-p)))`. -/
def RcritBSC (p : ℝ) : ℝ := 1 - h2 (Real.sqrt p / (Real.sqrt p + Real.sqrt (1 - p)))

/-- Inverse hyperbolic functions (explicit logarithmic definitions). -/
def arcosh (x : ℝ) : ℝ := Real.log (x + Real.sqrt (x ^ 2 - 1))
def arsinh (x : ℝ) : ℝ := Real.log (x + Real.sqrt (x ^ 2 + 1))
def artanh (x : ℝ) : ℝ := (1 / 2) * Real.log ((1 + x) / (1 - x))

/-- BSC triple-overlap exponent `κ_BSC(z)` via `v = arcosh(1/z)`. -/
def kappaBSC_v (v : ℝ) : ℝ :=
  1 / 2 + (3 / 2) * (Real.log (Real.cosh (v / 3)) / Real.log (Real.cosh v))

def kappaBSC (z : ℝ) : ℝ :=
  kappaBSC_v (arcosh (1 / z))

/-- `r_S(δ) = (1 - h₂(δ) + MRRW1(δ)) / 2` (Samorodnitsky 2001). -/
def rSamorodnitsky (δ : ℝ) : ℝ := (1 - h2 δ + MRRW1 δ) / 2

/-! ### Binary-Input Discrete Memoryless Channels (DMCs) and BISO Channels -/

/-- A finite-output binary-input discrete memoryless channel `W : Bool → Y`. -/
structure BinaryDMC (Y : Type*) [Fintype Y] where
  P0 : Y → ℝ
  P1 : Y → ℝ
  P0_nonneg : ∀ y, 0 ≤ P0 y
  P1_nonneg : ∀ y, 0 ≤ P1 y
  P0_sum : ∑ y, P0 y = 1
  P1_sum : ∑ y, P1 y = 1

namespace BinaryDMC

variable {Y : Type*} [Fintype Y] (W : BinaryDMC Y)

/-- Transition probability `W(y | x)`. -/
def trans (x : Bool) (y : Y) : ℝ := if x then W.P1 y else W.P0 y

/-- Bhattacharyya coefficient `z(W) = ∑_y √(P₀(y) P₁(y))`. -/
def zCoeff : ℝ := ∑ y, Real.sqrt (W.P0 y * W.P1 y)

/-- Tilted moment `A_s(W) = ∑_y P₀(y)^{1-s} P₁(y)^s`. -/
def momentA (s : ℝ) : ℝ := ∑ y, (W.P0 y) ^ (1 - s) * (W.P1 y) ^ s

/-- Triple-overlap parameter `a_W` and exponent `κ_W = 2 - 3 a_W`. -/
def aW : ℝ := -log2 (max (W.momentA (1 / 3)) (W.momentA (2 / 3))) / (2 * bParam W.zCoeff)

def kappaW : ℝ := 2 - 3 * W.aW

/-- Channel is BISO if there is an output involution swapping `P0` and `P1`. -/
def IsBISO : Prop := ∃ σ : Equiv.Perm Y, (∀ y, σ (σ y) = y) ∧ (∀ y, W.P0 (σ y) = W.P1 y)

/-- `n`-letter product likelihood `W^n(y | x)`. -/
def prodTrans {n : ℕ} (x : Fin n → Bool) (y : Fin n → Y) : ℝ :=
  ∏ t : Fin n, W.trans (x t) (y t)

/-- Gallager `E₀(ρ, W)` for uniform input. -/
def E0 (ρ : ℝ) : ℝ :=
  -log2 (∑ y, ((1 / 2) * (W.P0 y) ^ (1 / (1 + ρ)) + (1 / 2) * (W.P1 y) ^ (1 / (1 + ρ))) ^ (1 + ρ))

/-- Critical rate `t_W = E₀'(1, W)`. -/
def tW : ℝ := deriv W.E0 1

end BinaryDMC

/-! ### Indexed Binary Codebooks, Bhattacharyya Energy, and ML Error -/

/-- An indexed binary codebook of length `n` and size `M` (repeats allowed). -/
abbrev Codebook (n M : ℕ) := Fin M → (Fin n → Bool)

/-- Hamming distance between two binary words of length `n`. -/
def hammingDist {n : ℕ} (x y : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun t : Fin n => x t ≠ y t).card

/-- Hamming weight of a binary word of length `n`. -/
def hammingWeight {n : ℕ} (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun t : Fin n => x t = true).card

/-- Number of unordered pairs `{u, v}` in `C` at Hamming distance `i`. -/
def pairCount {n M : ℕ} (C : Codebook n M) (i : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin M × Fin M)).filter
    fun p => p.1 < p.2 ∧ hammingDist (C p.1) (C p.2) = i).card

/-- Normalized pair-distance Bhattacharyya energy `S_z(C)`. -/
def Sz {n M : ℕ} (z : ℝ) (C : Codebook n M) : ℝ :=
  (1 / (M : ℝ)) * ∑ p ∈ (Finset.univ : Finset (Fin M × Fin M)).filter (fun p => p.1 < p.2),
    z ^ hammingDist (C p.1) (C p.2)

/-- Maximum size `A₂(n, d)` of a binary code of length `n` and minimum distance `≥ d`. -/
def A2 (n d : ℕ) : ℕ :=
  sSup { M : ℕ | ∃ C : Codebook n M, ∀ i j : Fin M, i ≠ j → d ≤ hammingDist (C i) (C j) }

/-- Average ML decoding error probability `P_e(W, C)` for equiprobable messages. -/
def Pe {Y : Type*} [Fintype Y] (W : BinaryDMC Y) {n M : ℕ} (C : Codebook n M) : ℝ :=
  if hM : M = 0 then 0 else
  (1 / (M : ℝ)) * ∑ y : Fin n → Y,
    ((∑ i : Fin M, W.prodTrans (C i) y) -
      (Finset.univ.image (fun i : Fin M => W.prodTrans (C i) y)).sup'
        (Finset.image_nonempty.mpr (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hM))))
        id)

/-- Minimum ML error probability `P_e^*(W, n, M)`. -/
def PeStar {Y : Type*} [Fintype Y] (W : BinaryDMC Y) (n M : ℕ) : ℝ :=
  sInf (Set.range (fun C : Codebook n M => Pe W C))

/-- Minimum Bhattacharyya energy over all indexed codebooks of size `M`. -/
def SzStar (z : ℝ) (n M : ℕ) : ℝ :=
  sInf (Set.range (fun C : Codebook n M => Sz z C))

/-! ### Krawtchouk Polynomials and Delsarte Linear Program -/

/-- Real falling binomial coefficient `x * (x - 1) * ... * (x - k + 1) / k!`. -/
def realChoose (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => realChoose x k * (x - k) / (k + 1)

/-- Binary Krawtchouk polynomial `K_j(x)` of degree `j` for blocklength `n`. -/
def krawtchouk (n j : ℕ) (x : ℝ) : ℝ :=
  ∑ r ∈ Finset.range (j + 1), (-1 : ℝ) ^ r * realChoose x r * realChoose ((n : ℝ) - x) (j - r)

/-- Normalized Krawtchouk evaluation `P_j(t_i) = K_j(i) / C(n, j)`. -/
def krawtchoukNorm (n j : ℕ) (i : ℕ) : ℝ :=
  krawtchouk n j (i : ℝ) / (Nat.choose n j : ℝ)

/-- Binomial weight `ν_i = 2^{-n} C(n, i)`. -/
def binomWeight (n i : ℕ) : ℝ := (Nat.choose n i : ℝ) / (2 : ℝ) ^ n

/-- Delsarte-feasible distance spectrum `A : Fin (n + 1) → ℝ` of mass `M`. -/
structure DelsarteFeasible (n : ℕ) (M : ℝ) (A : Fin (n + 1) → ℝ) : Prop where
  A0_eq_one : A 0 = 1
  nonneg : ∀ i, 0 ≤ A i
  mass_eq : ∑ i, A i = M
  krawtchouk_nonneg : ∀ j : Fin (n + 1), 0 ≤ ∑ i, A i * krawtchoukNorm n j.1 i.1

/-- Delsarte energy of a spectrum `A`. -/
def delsarteEnergy {n : ℕ} (z : ℝ) (A : Fin (n + 1) → ℝ) : ℝ :=
  (1 / 2) * ∑ i ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun i => 0 < i.1),
    A i * z ^ i.1

/-- Delsarte energy LP optimum `S_D(n, M, z)`. -/
def SD (n : ℕ) (M z : ℝ) : ℝ :=
  sInf { e : ℝ | ∃ A : Fin (n + 1) → ℝ, DelsarteFeasible n M A ∧ e = delsarteEnergy z A }

/-- Hard-distance Delsarte LP optimum `D(n, d)`. -/
def D_LP (n d : ℕ) : ℝ :=
  sSup { M : ℝ | ∃ A : Fin (n + 1) → ℝ,
    DelsarteFeasible n M A ∧ (∀ i : Fin (n + 1), 0 < i.1 → i.1 < d → A i = 0) }

/-! ### Asymptotic Exponents -/

/-- `M_n(R) = ⌈2^{nR}⌉`. -/
def Mn (n : ℕ) (R : ℝ) : ℕ := Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))

def E_minus {Y : Type*} [Fintype Y] (W : BinaryDMC Y) (R : ℝ) : ℝ :=
  liminf (fun n : ℕ => -(1 / (n : ℝ)) * log2 (PeStar W n (Mn n R))) atTop

def E_plus {Y : Type*} [Fintype Y] (W : BinaryDMC Y) (R : ℝ) : ℝ :=
  limsup (fun n : ℕ => -(1 / (n : ℝ)) * log2 (PeStar W n (Mn n R))) atTop

def F_minus (z R : ℝ) : ℝ :=
  liminf (fun n : ℕ => -(1 / (n : ℝ)) * log2 (SzStar z n (Mn n R))) atTop

def F_plus (z R : ℝ) : ℝ :=
  limsup (fun n : ℕ => -(1 / (n : ℝ)) * log2 (SzStar z n (Mn n R))) atTop

def FD_minus (z R : ℝ) : ℝ :=
  liminf (fun n : ℕ => -(1 / (n : ℝ)) * log2 (SD n (Mn n R : ℝ) z)) atTop

def FD_plus (z R : ℝ) : ℝ :=
  limsup (fun n : ℕ => -(1 / (n : ℝ)) * log2 (SD n (Mn n R : ℝ) z)) atTop

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp
