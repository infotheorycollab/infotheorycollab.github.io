import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Finset.Card
import Mathlib.Order.LiminfLimsup

/-!
# Core Definitions for `compound-bsc-z-reliability`

Defines all channel parameters, binary entropy in nats, Z-channel and BSC kernels,
Gallager functions `E_0`, `A(ρ)`, fixed-composition exponents `E_r`, `E_sp`, `E_rc`, `S`, `G`,
deterministic block codes, average/maximal error probabilities, limiting reliability exponents
`E_±`, `E_{Z,±}`, and pairwise Bhattacharyya energy `F_z`, `F_±`.
-/

noncomputable section

namespace InfoTheory.PaperProofs.CompoundBscZReliability

open Real Finset Filter Topology

/-! ### Binary Entropy in Nats and Parameter Definitions -/

/-- Binary entropy in nats: `h(v) = -v ln v - (1 - v) ln(1 - v)` with `0 ln 0 = 0`. -/
def h (v : ℝ) : ℝ := Real.binEntropy v

lemma h_eq (v : ℝ) : h v = -v * Real.log v - (1 - v) * Real.log (1 - v) := by
  simp only [h, Real.binEntropy, Real.log_inv]
  ring

lemma h_zero : h 0 = 0 := by simp [h, Real.binEntropy]
lemma h_one : h 1 = 0 := by simp [h, Real.binEntropy]

lemma h_half : h (1 / 2) = Real.log 2 := by
  rw [h_eq]
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by ring
  rw [h1, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
  ring

lemma h_symm (v : ℝ) : h (1 - v) = h v := by
  simp only [h, Real.binEntropy, sub_sub_cancel]
  ring

lemma h_nonneg {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) : 0 ≤ h v :=
  Real.binEntropy_nonneg hv0 hv1

lemma h_le_log_two (v : ℝ) : h v ≤ Real.log 2 :=
  Real.binEntropy_le_log_two

lemma continuous_h : Continuous h := by
  have heq : h = fun x => -(x * Real.log x) - (1 - x) * Real.log (1 - x) := by
    ext x; rw [h_eq]; ring
  rw [heq]
  exact (Real.continuous_mul_log.neg).sub
    (Real.continuous_mul_log.comp (continuous_const.sub continuous_id))

lemma hasDerivAt_h {v : ℝ} (hv0 : 0 < v) (hv1 : v < 1) :
    HasDerivAt h (Real.log ((1 - v) / v)) v := by
  have := Real.hasDerivAt_binEntropy hv0.ne' hv1.ne
  rwa [← Real.log_div (sub_pos.mpr hv1).ne' hv0.ne'] at this

/-- Matched BSC crossover `p_* = (1 - √(1 - b)) / 2`. -/
def pStar (b : ℝ) : ℝ := (1 - Real.sqrt (1 - b)) / 2

/-- Row Bhattacharyya coefficient `z = √b`. -/
def zParam (b : ℝ) : ℝ := Real.sqrt b

/-- Negative log affinity `d = -ln z`. -/
def dParam (b : ℝ) : ℝ := -Real.log (zParam b)

/-- `T = 2d = -ln b`. -/
def TParam (b : ℝ) : ℝ := 2 * dParam b

/-- `x = (1 - z) / (1 + z)`. -/
def xParam (b : ℝ) : ℝ := (1 - zParam b) / (1 + zParam b)

/-- `q = z / (1 + z)`. -/
def qParam (b : ℝ) : ℝ := zParam b / (1 + zParam b)

/-- `τ(v) = 1/2 - √(v(1 - v))`. -/
def tau (v : ℝ) : ℝ := 1 / 2 - Real.sqrt (v * (1 - v))

/-- Cutoff intercept `a = ln(1 + x) = ln(2 / (1 + z))`. -/
def aParam (b : ℝ) : ℝ := Real.log (1 + xParam b)

/-- Low-rate threshold `r = h(τ(q))`. -/
def rRate (b : ℝ) : ℝ := h (tau (qParam b))

/-- Matched BSC critical rate `t_B = ln 2 - h((1 - √x) / 2)`. -/
def tB (b : ℝ) : ℝ := Real.log 2 - h ((1 - Real.sqrt (xParam b)) / 2)

/-- Z-channel critical rate `t_Z = ln 2 - ((1 + z) / 2) h(q)`. -/
def tZ (b : ℝ) : ℝ := Real.log 2 - ((1 + zParam b) / 2) * h (qParam b)

/-! ### Basic Parameter Identities -/

lemma zParam_pos {b : ℝ} (hb0 : 0 < b) : 0 < zParam b :=
  Real.sqrt_pos.mpr hb0

lemma zParam_lt_one {b : ℝ} (hb1 : b < 1) : zParam b < 1 := by
  unfold zParam
  rw [Real.sqrt_lt' one_pos]
  linarith

lemma zParam_sq {b : ℝ} (hb0 : 0 ≤ b) : (zParam b) ^ 2 = b :=
  Real.sq_sqrt hb0

lemma pStar_pos {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) : 0 < pStar b := by
  unfold pStar
  have h1 : Real.sqrt (1 - b) < 1 := by
    rw [Real.sqrt_lt' one_pos]; linarith
  linarith

lemma pStar_lt_half {b : ℝ} (hb1 : b < 1) : pStar b < 1 / 2 := by
  unfold pStar
  have h1 : 0 < Real.sqrt (1 - b) := Real.sqrt_pos.mpr (by linarith)
  linarith

lemma four_mul_pStar_mul_one_sub {b : ℝ} (hb1 : b ≤ 1) :
    4 * pStar b * (1 - pStar b) = b := by
  unfold pStar
  have hsq : (Real.sqrt (1 - b)) ^ 2 = 1 - b := Real.sq_sqrt (by linarith)
  nlinarith

lemma two_sqrt_pStar_eq_z {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    2 * Real.sqrt (pStar b * (1 - pStar b)) = zParam b := by
  have h1 : pStar b * (1 - pStar b) = b / 4 := by
    linarith [four_mul_pStar_mul_one_sub hb1]
  rw [h1, Real.sqrt_div hb0, show Real.sqrt 4 = 2 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  unfold zParam
  ring

lemma TParam_eq_neg_log {b : ℝ} (hb0 : 0 < b) : TParam b = -Real.log b := by
  unfold TParam dParam zParam
  rw [Real.log_sqrt hb0.le]
  ring

lemma dParam_pos {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) : 0 < dParam b := by
  unfold dParam
  have := Real.log_neg (zParam_pos hb0) (zParam_lt_one hb1)
  linarith

lemma xParam_pos {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) : 0 < xParam b := by
  unfold xParam
  have hz0 := zParam_pos hb0
  have hz1 := zParam_lt_one hb1
  positivity

lemma xParam_lt_one {b : ℝ} (hb0 : 0 < b) : xParam b < 1 := by
  unfold xParam
  have hz0 := zParam_pos hb0
  rw [div_lt_one (by linarith)]
  linarith

lemma one_add_xParam {b : ℝ} (hb0 : 0 < b) :
    1 + xParam b = 2 / (1 + zParam b) := by
  unfold xParam
  have h1z : 1 + zParam b ≠ 0 := by linarith [zParam_pos hb0]
  field_simp
  ring

lemma aParam_eq_log_two_div {b : ℝ} (hb0 : 0 < b) :
    aParam b = Real.log (2 / (1 + zParam b)) := by
  rw [aParam, one_add_xParam hb0]

lemma qParam_pos {b : ℝ} (hb0 : 0 < b) : 0 < qParam b := by
  unfold qParam
  have hz0 := zParam_pos hb0
  positivity

lemma qParam_lt_half {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) : qParam b < 1 / 2 := by
  unfold qParam
  have hz0 := zParam_pos hb0
  have hz1 := zParam_lt_one hb1
  rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
  linarith

/-! ### Binary Channels, Input Laws, and Gallager Functions -/

/-- Input distribution `P = (1 - w, w)` on `Fin 2`. -/
def inputProb (w : ℝ) (i : Fin 2) : ℝ :=
  if i = 0 then 1 - w else w

/-- Z-channel `Z_b`: preserves `0`, maps `1 ↦ 0` with probability `b`. -/
def zChannel (b : ℝ) (i y : Fin 2) : ℝ :=
  if i = 0 then (if y = 0 then 1 else 0)
  else (if y = 0 then b else 1 - b)

/-- Binary symmetric channel `B_p` with crossover probability `p`. -/
def bscChannel (p : ℝ) (i y : Fin 2) : ℝ :=
  if i = y then 1 - p else p

/-- Relative entropy `D(P ‖ Q)` on `Fin 2` in nats (with `0 ln(0/q) = 0`). -/
def klDiv (P Q : Fin 2 → ℝ) : ℝ :=
  ∑ y : Fin 2, if P y = 0 then 0 else P y * Real.log (P y / Q y)

/-- Support condition for an auxiliary channel `V` relative to `W`. -/
def SupportedOn (V W : Fin 2 → Fin 2 → ℝ) : Prop :=
  (∀ i y, 0 ≤ V i y) ∧ (∀ i, ∑ y : Fin 2, V i y = 1) ∧ (∀ i y, W i y = 0 → V i y = 0)

/-- Conditional divergence `D_P(V ‖ W) = ∑_i P_i D(V_i ‖ W_i)`, ignoring inactive rows. -/
def D_P (w : ℝ) (V W : Fin 2 → Fin 2 → ℝ) : ℝ :=
  ∑ i : Fin 2, if inputProb w i = 0 then 0 else inputProb w i * klDiv (V i) (W i)

/-- Output distribution `(PV)(y) = ∑_i P_i V_i(y)`. -/
def outDist (w : ℝ) (V : Fin 2 → Fin 2 → ℝ) (y : Fin 2) : ℝ :=
  ∑ i : Fin 2, inputProb w i * V i y

/-- Mutual information `I_P(w, V) = ∑_i P_i D(V_i ‖ PV)`, ignoring inactive rows. -/
def I_P (w : ℝ) (V : Fin 2 → Fin 2 → ℝ) : ℝ :=
  ∑ i : Fin 2, if inputProb w i = 0 then 0 else inputProb w i * klDiv (V i) (outDist w V)

/-- Fixed-composition random-coding exponent `E_r(R, w, W)`. -/
def E_r (R w : ℝ) (W : Fin 2 → Fin 2 → ℝ) : ℝ :=
  sInf {val : ℝ | ∃ V, SupportedOn V W ∧ val = D_P w V W + max (I_P w V - R) 0}

/-- Fixed-composition sphere-packing exponent `E_sp(R, w, W)`. -/
def E_sp (R w : ℝ) (W : Fin 2 → Fin 2 → ℝ) : ℝ :=
  sInf {val : ℝ | ∃ V, SupportedOn V W ∧ I_P w V ≤ R ∧ val = D_P w V W}

/-- Compound random-coding exponent `E_rc(R) = max_w min_{W ∈ {Z_b, B_p}} E_r(R, w, W)`. -/
def E_rc (b p R : ℝ) : ℝ :=
  sSup {val : ℝ | ∃ w ∈ Set.Icc (0 : ℝ) 1,
    val = min (E_r R w (zChannel b)) (E_r R w (bscChannel p))}

/-- Compound sphere-packing exponent `S(R) = max_w min_{W ∈ {Z_b, B_p}} E_sp(R, w, W)`. -/
def S_bound (b p R : ℝ) : ℝ :=
  sSup {val : ℝ | ∃ w ∈ Set.Icc (0 : ℝ) 1,
    val = min (E_sp R w (zChannel b)) (E_sp R w (bscChannel p))}

/-- Fixed-composition dual objective `G(w, ρ; W) = min_V (D_P + ρ I_P)`. -/
def G_func (w ρ : ℝ) (W : Fin 2 → Fin 2 → ℝ) : ℝ :=
  sInf {val : ℝ | ∃ V, SupportedOn V W ∧ val = D_P w V W + ρ * I_P w V}

/-- Gallager function `E_0(w, ρ; W) = -ln ∑_y (∑_i P_i W_i(y)^{1/(1+ρ)})^{1+ρ}`. -/
def E0 (w ρ : ℝ) (W : Fin 2 → Fin 2 → ℝ) : ℝ :=
  -Real.log (∑ y : Fin 2, (∑ i : Fin 2, inputProb w i * (W i y) ^ (1 / (1 + ρ))) ^ (1 + ρ))

/-- Optimized Z-channel Gallager function `A(ρ) = max_{w ∈ [0,1]} E_0(w, ρ; Z_b)`. -/
def A_func (b ρ : ℝ) : ℝ :=
  sSup {val : ℝ | ∃ w ∈ Set.Icc (0 : ℝ) 1, val = E0 w ρ (zChannel b)}

/-- Z-channel mutual information `I(w, Z_b) = h((1 - b) w) - w h(b)`. -/
def I_Z (b w : ℝ) : ℝ := h ((1 - b) * w) - w * h b

/-- Z-channel capacity `C_Z = max_{w ∈ [0,1]} I(w, Z_b)`. -/
def C_Z (b : ℝ) : ℝ :=
  sSup {val : ℝ | ∃ w ∈ Set.Icc (0 : ℝ) 1, val = I_Z b w}

/-! ### Deterministic Block Codes and Operational Reliability Exponents -/

/-- Exact message count `M_n(R) = ⌈e^{n R}⌉`. -/
def M_n (n : ℕ) (R : ℝ) : ℕ := Nat.ceil (Real.exp ((n : ℝ) * R))

/-- Memoryless block channel transition probability `W^n(y | x)`. -/
def chanProb (n : ℕ) (W : Fin 2 → Fin 2 → ℝ) (x y : Fin n → Fin 2) : ℝ :=
  ∏ k : Fin n, W (x k) (y k)

/-- Deterministic block code of length `n` and `M` messages. -/
structure DetCode (n M : ℕ) where
  enc : Fin M → (Fin n → Fin 2)
  dec : (Fin n → Fin 2) → Fin M

/-- Conditional error probability of message `m` under channel `W`. -/
def condErr {n M : ℕ} (W : Fin 2 → Fin 2 → ℝ) (C : DetCode n M) (m : Fin M) : ℝ :=
  ∑ y : Fin n → Fin 2, if C.dec y ≠ m then chanProb n W (C.enc m) y else 0

/-- Average error probability of `C` under channel `W`. -/
def avgErr {n M : ℕ} (W : Fin 2 → Fin 2 → ℝ) (C : DetCode n M) : ℝ :=
  (M : ℝ)⁻¹ * ∑ m : Fin M, condErr W C m

/-- Maximal error probability of `C` under channel `W`. -/
def maxErr {n M : ℕ} (W : Fin 2 → Fin 2 → ℝ) (C : DetCode n M) : ℝ :=
  sSup (Set.range (condErr W C))

/-- Minimum worst-state average error `P_n(R)` over deterministic codes of size `M_n(R)`. -/
def P_n (b p : ℝ) (n : ℕ) (R : ℝ) : ℝ :=
  sInf {e : ℝ | ∃ C : DetCode n (M_n n R),
    e = max (avgErr (zChannel b) C) (avgErr (bscChannel p) C)}

/-- Minimum single-state Z-channel average error `P_{Z,n}(R)`. -/
def P_Zn (b : ℝ) (n : ℕ) (R : ℝ) : ℝ :=
  sInf {e : ℝ | ∃ C : DetCode n (M_n n R), e = avgErr (zChannel b) C}

/-- Lower compound reliability exponent `E_-(R) = liminf -n⁻¹ ln P_n(R)`. -/
def E_minus (b p R : ℝ) : ℝ :=
  Filter.liminf (fun n : ℕ => -(1 / (n : ℝ)) * Real.log (P_n b p n R)) Filter.atTop

/-- Upper compound reliability exponent `E_+(R) = limsup -n⁻¹ ln P_n(R)`. -/
def E_plus (b p R : ℝ) : ℝ :=
  Filter.limsup (fun n : ℕ => -(1 / (n : ℝ)) * Real.log (P_n b p n R)) Filter.atTop

/-- Lower single-state Z-channel reliability exponent `E_{Z,-}(R)`. -/
def E_Z_minus (b R : ℝ) : ℝ :=
  Filter.liminf (fun n : ℕ => -(1 / (n : ℝ)) * Real.log (P_Zn b n R)) Filter.atTop

/-- Upper single-state Z-channel reliability exponent `E_{Z,+}(R)`. -/
def E_Z_plus (b R : ℝ) : ℝ :=
  Filter.limsup (fun n : ℕ => -(1 / (n : ℝ)) * Real.log (P_Zn b n R)) Filter.atTop

/-! ### Indexed Binary Codes and Pairwise Bhattacharyya Energy -/

/-- Hamming distance between binary words of length `n`. -/
def hammingDist {n : ℕ} (u v : Fin n → Fin 2) : ℕ :=
  (Finset.univ.filter (fun k => u k ≠ v k)).card

/-- Hamming weight (number of `1`s) of a binary word of length `n`. -/
def hammingWeight {n : ℕ} (u : Fin n → Fin 2) : ℕ :=
  (Finset.univ.filter (fun k => u k = 1)).card

/-- Pairwise Bhattacharyya energy `F_z(C) = N⁻¹ ∑_{i < j} z^{d_H(c_i, c_j)}`. -/
def F_z (z : ℝ) {n N : ℕ} (C : Fin N → (Fin n → Fin 2)) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
    z ^ (hammingDist (C i) (C j))

/-- Minimum pairwise Bhattacharyya energy at length `n` and size `N`. -/
def F_min (n N : ℕ) (z : ℝ) : ℝ :=
  sInf {e : ℝ | ∃ C : Fin N → (Fin n → Fin 2), e = F_z z C}

/-- Lower energy exponent `F_-(R, z) = liminf -n⁻¹ ln min_C F_z(C)`. -/
def F_minus (R z : ℝ) : ℝ :=
  Filter.liminf (fun n : ℕ => -(1 / (n : ℝ)) * Real.log (F_min n (M_n n R) z)) Filter.atTop

/-- Upper energy exponent `F_+(R, z) = limsup -n⁻¹ ln min_C F_z(C)`. -/
def F_plus (R z : ℝ) : ℝ :=
  Filter.limsup (fun n : ℕ => -(1 / (n : ℝ)) * Real.log (F_min n (M_n n R) z)) Filter.atTop

/-! ### Cleaner-State Universal Constant-Weight Codes -/

/-- Constant-weight predicate: all codewords have Hamming weight `k`. -/
def IsConstantWeight {n M : ℕ} (C : DetCode n M) (k : ℕ) : Prop :=
  ∀ m : Fin M, hammingWeight (C.enc m) = k

/-- Worst maximal error over the entire cleaner family `{Z_c : 0 ≤ c ≤ b} ∪ {B_v : 0 ≤ v ≤ p}`. -/
def cleanerFamilyMaxErr (b p : ℝ) {n M : ℕ} (C : DetCode n M) : ℝ :=
  max (sSup {e : ℝ | ∃ c ∈ Set.Icc (0 : ℝ) b, e = maxErr (zChannel c) C})
      (sSup {e : ℝ | ∃ v ∈ Set.Icc (0 : ℝ) p, e = maxErr (bscChannel v) C})

end InfoTheory.PaperProofs.CompoundBscZReliability
