import InfoTheory.Problems.DmInterferenceChannelCapacity
import InfoTheory.Solutions.DmInterferenceChannelCapacitySupport.OneUseDivergence
import InfoTheory.Core.Entropy

/-!
# The Rotating Z-Interference Channel `W^{(K)}` and Lemma 1 (`lem:one-use`)

Defines the strictly positive `(2, 4, 4, 5)` rotating Z-interference channel `W^{(K)}`
(eq. (3) of the paper), proves strict positivity, the exact user-2 point-to-point
capacity `C = g(2d) / 8` (in nats), the mutual-information identity (eq. (4)), and
Lemma 1 (`lem:one-use`, one-use quartic divergence gap wired to arbitrary priors `P` on `E`,
planar rotations `R_{tθ}`, and channel pushforwards `PB`, `PA_t`).
-/

open InfoTheory InfoTheory.Problems.DmInterferenceChannelCapacity
open InfoTheory.Solutions.DmInterferenceChannelCapacitySupport
open scoped BigOperators

namespace InfoTheory.PaperProofs.DmInterferenceChannelBounds

/-- The four-element signed coordinate-axis alphabet `E = {e₁, -e₁, e₂, -e₂}`. -/
abbrev AxisSym := Bool × Bool

/-- Embedding of `AxisSym` into `ℝ × ℝ` matching `OneUseDivergence.axisOffset`:
    `(false, true) ↦ (1, 0)`, `(false, false) ↦ (-1, 0)`,
    `(true, true) ↦ (0, 1)`, `(true, false) ↦ (0, -1)`. -/
def vecE : AxisSym → ℝ × ℝ
  | (false, true) => (1, 0)
  | (false, false) => (-1, 0)
  | (true, true) => (0, 1)
  | (true, false) => (0, -1)

/-- Euclidean inner product on `ℝ × ℝ`. -/
def dot2 (u v : ℝ × ℝ) : ℝ := u.1 * v.1 + u.2 * v.2

/-- Squared Euclidean norm on `ℝ × ℝ`. -/
def normSq2 (v : ℝ × ℝ) : ℝ := v.1 ^ 2 + v.2 ^ 2

/-- Planar rotation by angle `φ` (in radians). -/
noncomputable def rot2 (φ : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (v.1 * Real.cos φ - v.2 * Real.sin φ, v.1 * Real.sin φ + v.2 * Real.cos φ)

theorem vecE_normSq (s : AxisSym) : normSq2 (vecE s) = 1 := by
  rcases s with ⟨a, b⟩; cases a <;> cases b <;> norm_num [vecE, normSq2]

theorem vecE_l1 (s : AxisSym) : |(vecE s).1| + |(vecE s).2| = 1 := by
  rcases s with ⟨a, b⟩; cases a <;> cases b <;> norm_num [vecE]

theorem rot2_zero (v : ℝ × ℝ) : rot2 0 v = v := by
  ext <;> simp [rot2]

theorem rot2_add (φ₁ φ₂ : ℝ) (v : ℝ × ℝ) : rot2 φ₁ (rot2 φ₂ v) = rot2 (φ₁ + φ₂) v := by
  ext <;> simp only [rot2, Real.cos_add, Real.sin_add] <;> ring

theorem rot2_normSq (φ : ℝ) (v : ℝ × ℝ) : normSq2 (rot2 φ v) = normSq2 v := by
  unfold normSq2 rot2
  have h := Real.sin_sq_add_cos_sq φ
  nlinarith [sq_nonneg v.1, sq_nonneg v.2]

theorem dot2_rot2_adj (φ : ℝ) (u v : ℝ × ℝ) :
    dot2 u (rot2 φ v) = dot2 (rot2 (-φ) u) v := by
  simp only [dot2, rot2, Real.cos_neg, Real.sin_neg]
  ring

theorem abs_fst_le_one_of_normSq2_le_one {v : ℝ × ℝ} (hv : normSq2 v ≤ 1) : |v.1| ≤ 1 := by
  unfold normSq2 at hv
  rw [← sq_le_one_iff_abs_le_one]
  linarith [sq_nonneg v.2]

theorem abs_snd_le_one_of_normSq2_le_one {v : ℝ × ℝ} (hv : normSq2 v ≤ 1) : |v.2| ≤ 1 := by
  unfold normSq2 at hv
  rw [← sq_le_one_iff_abs_le_one]
  linarith [sq_nonneg v.1]

theorem dot2_vecE_le_norm (y : AxisSym) (v : ℝ × ℝ) (hv : normSq2 v ≤ 1) :
    |dot2 (vecE y) v| ≤ 1 := by
  have h1 : |v.1| ≤ 1 := abs_fst_le_one_of_normSq2_le_one hv
  have h2 : |v.2| ≤ 1 := abs_snd_le_one_of_normSq2_le_one hv
  rcases y with ⟨a, b⟩
  cases a <;> cases b <;> simp [vecE, dot2, h1, h2]

/-! ### 1. Channel parameters and definitions -/

/-- Parameter `d = θ = 1 / (100 K²)`. -/
noncomputable def paramD (K : ℕ) : ℝ := 1 / (100 * (K : ℝ) ^ 2)

/-- Parameter `ρ = √(1 - θ²) = √(1 - d²)`. -/
noncomputable def paramRho (K : ℕ) : ℝ := Real.sqrt (1 - (paramD K) ^ 2)

theorem paramD_pos {K : ℕ} (hK : 2 ≤ K) : 0 < paramD K := by
  unfold paramD
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  positivity

theorem paramD_le {K : ℕ} (hK : 2 ≤ K) : paramD K ≤ 1 / 400 := by
  unfold paramD
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hsq : (400 : ℝ) ≤ 100 * (K : ℝ) ^ 2 := by nlinarith
  exact one_div_le_one_div_of_le (by norm_num) hsq

theorem two_paramD_lt_one {K : ℕ} (hK : 2 ≤ K) : 2 * paramD K < 1 := by
  linarith [paramD_le hK]

theorem paramD_sq_le_half {K : ℕ} (hK : 2 ≤ K) : (paramD K) ^ 2 ≤ 1 / 2 := by
  have h1 := paramD_pos hK
  have h2 := paramD_le hK
  nlinarith

theorem paramRho_sq {K : ℕ} (hK : 2 ≤ K) : (paramRho K) ^ 2 = 1 - (paramD K) ^ 2 := by
  unfold paramRho
  exact Real.sq_sqrt (by linarith [paramD_sq_le_half hK])

theorem paramRho_pos {K : ℕ} (hK : 2 ≤ K) : 0 < paramRho K := by
  unfold paramRho
  exact Real.sqrt_pos.mpr (by linarith [paramD_sq_le_half hK])

theorem paramRho_le_one {K : ℕ} (hK : 2 ≤ K) : paramRho K ≤ 1 := by
  unfold paramRho
  exact Real.sqrt_le_one.mpr (by linarith [sq_nonneg (paramD K)])

theorem abs_two_d_mul_lt_one {K : ℕ} (hK : 2 ≤ K) {c : ℝ} (hc : |c| ≤ 1) :
    |2 * paramD K * c| < 1 := by
  rw [abs_mul, abs_of_pos (mul_pos two_pos (paramD_pos hK))]
  have := two_paramD_lt_one hK
  nlinarith [paramD_pos hK]

theorem abs_d_rho_mul_lt_one {K : ℕ} (hK : 2 ≤ K) {c : ℝ} (hc : |c| ≤ 1) :
    |paramD K * paramRho K * c| < 1 := by
  rw [abs_mul, abs_of_pos (mul_pos (paramD_pos hK) (paramRho_pos hK))]
  have hd := paramD_le hK
  have hr := paramRho_le_one hK
  have hdp := paramD_pos hK
  have hrp := paramRho_pos hK
  have hc0 : 0 ≤ |c| := abs_nonneg c
  have h1 : paramD K * paramRho K ≤ 1 / 400 := by nlinarith
  nlinarith

/-- Uniform distribution `u` on `E = AxisSym`. -/
noncomputable def unifE : ProbDist AxisSym :=
  axisLaw 0 0 (by norm_num) (by norm_num)

/-- Reference output distribution `v = (3/4) δ_* + (1/4) u` on `Option AxisSym`. -/
noncomputable def refV : ProbDist (Option AxisSym) :=
  erasedAxisLaw 0 0 (by norm_num) (by norm_num)

theorem unifE_pmf (y : AxisSym) : unifE.pmf y = 1 / 4 := by
  rcases y with ⟨a, b⟩
  cases a <;> cases b
  · change (1 + -(0 : ℝ)) / 4 = 1 / 4; norm_num
  · change (1 + (0 : ℝ)) / 4 = 1 / 4; norm_num
  · change (1 + -(0 : ℝ)) / 4 = 1 / 4; norm_num
  · change (1 + (0 : ℝ)) / 4 = 1 / 4; norm_num

theorem refV_pmf_none : refV.pmf none = 3 / 4 := rfl

theorem refV_pmf_some (z : AxisSym) : refV.pmf (some z) = 1 / 16 := by
  change unifE.pmf z / 4 = 1 / 16
  rw [unifE_pmf z]
  norm_num

/-- Angle `t * θ` for `t : Bool` (`false ↦ 0`, `true ↦ paramD K`). -/
noncomputable def rotAngle (K : ℕ) (t : Bool) : ℝ :=
  if t then paramD K else 0

/-- Receiver-1 transition law `A_t(· | s) = L_{dρ}(R_{tθ} s)`. -/
noncomputable def channelA (K : ℕ) (hK : 2 ≤ K) (t : Bool) (s : AxisSym) : ProbDist AxisSym :=
  let v := rot2 (rotAngle K t) (vecE s)
  have hv : normSq2 v ≤ 1 := by rw [rot2_normSq, vecE_normSq]
  axisLaw (paramD K * paramRho K * v.1) (paramD K * paramRho K * v.2)
    (abs_d_rho_mul_lt_one hK (abs_fst_le_one_of_normSq2_le_one hv))
    (abs_d_rho_mul_lt_one hK (abs_snd_le_one_of_normSq2_le_one hv))

/-- Receiver-2 transition law `B(· | s) = (3/4) δ_* + (1/4) L_{2d}(s)`. -/
noncomputable def channelB (K : ℕ) (hK : 2 ≤ K) (s : AxisSym) : ProbDist (Option AxisSym) :=
  let v := vecE s
  have hv : normSq2 v ≤ 1 := (vecE_normSq s).le
  erasedAxisLaw (2 * paramD K * v.1) (2 * paramD K * v.2)
    (abs_two_d_mul_lt_one hK (abs_fst_le_one_of_normSq2_le_one hv))
    (abs_two_d_mul_lt_one hK (abs_snd_le_one_of_normSq2_le_one hv))

/-- The `(2, 4, 4, 5)` rotating Z-interference channel `W^{(K)}` (eq. (3)). -/
noncomputable def rotatingZChannel (K : ℕ) (hK : 2 ≤ K) :
    InterferenceChannel Bool AxisSym AxisSym (Option AxisSym) where
  trans := fun ts yz => (channelA K hK ts.1 ts.2).pmf yz.1 * (channelB K hK ts.2).pmf yz.2
  nonneg := fun ts yz => mul_nonneg ((channelA K hK ts.1 ts.2).nonneg yz.1)
    ((channelB K hK ts.2).nonneg yz.2)
  sum_one := fun ts => by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, (channelB K hK ts.2).sum_one, mul_one,
      (channelA K hK ts.1 ts.2).sum_one]

theorem channelA_pos {K : ℕ} (hK : 2 ≤ K) (t : Bool) (s y : AxisSym) :
    0 < (channelA K hK t s).pmf y := by
  unfold channelA; exact axisLaw_pos _ _ y

theorem channelB_pos {K : ℕ} (hK : 2 ≤ K) (s : AxisSym) (z : Option AxisSym) :
    0 < (channelB K hK s).pmf z := by
  unfold channelB; exact erasedAxisLaw_pos _ _ z

/-- Every transition probability of `W^{(K)}` is strictly positive. -/
theorem rotatingZChannel_pos {K : ℕ} (hK : 2 ≤ K) (ts : Bool × AxisSym)
    (yz : AxisSym × Option AxisSym) :
    0 < (rotatingZChannel K hK).trans ts yz :=
  mul_pos (channelA_pos hK ts.1 ts.2 yz.1) (channelB_pos hK ts.2 yz.2)

/-- Explicit formula `axisLaw (a * m.1) (a * m.2) _ _ y = (1 + a * dot2 (vecE y) m) / 4`. -/
theorem axisLaw_pmf_eq_dot {a : ℝ} {m : ℝ × ℝ}
    (hx : |a * m.1| < 1) (hy : |a * m.2| < 1) (y : AxisSym) :
    (axisLaw (a * m.1) (a * m.2) hx hy).pmf y = (1 + a * dot2 (vecE y) m) / 4 := by
  rcases y with ⟨p, q⟩
  cases p <;> cases q
  · change (1 + -(a * m.1)) / 4 = _; simp [vecE, dot2]
  · change (1 + a * m.1) / 4 = _; simp [vecE, dot2]
  · change (1 + -(a * m.2)) / 4 = _; simp [vecE, dot2]
  · change (1 + a * m.2) / 4 = _; simp [vecE, dot2]

theorem channelA_pmf {K : ℕ} (hK : 2 ≤ K) (t : Bool) (s y : AxisSym) :
    (channelA K hK t s).pmf y =
      (1 + paramD K * paramRho K * dot2 (vecE y) (rot2 (rotAngle K t) (vecE s))) / 4 := by
  unfold channelA
  exact axisLaw_pmf_eq_dot _ _ y

theorem channelB_pmf_none {K : ℕ} (hK : 2 ≤ K) (s : AxisSym) :
    (channelB K hK s).pmf none = 3 / 4 := rfl

theorem channelB_pmf_some {K : ℕ} (hK : 2 ≤ K) (s z : AxisSym) :
    (channelB K hK s).pmf (some z) = (1 + 2 * paramD K * dot2 (vecE z) (vecE s)) / 16 := by
  change (axisLaw _ _ _ _).pmf z / 4 = _
  rw [axisLaw_pmf_eq_dot]
  ring

/-! ### 2. User-2 point-to-point capacity `C = g(2d)/8` -/

/-- User-2 capacity `C = g(2d) / 8` in nats. -/
noncomputable def capNats (K : ℕ) : ℝ := symmetricLogTerm (2 * paramD K) / 8

/-- User-2 capacity `C / ln 2` in bits. -/
noncomputable def capBits (K : ℕ) : ℝ := capNats K / Real.log 2

theorem capNats_pos {K : ℕ} (hK : 2 ≤ K) : 0 < capNats K := by
  unfold capNats
  have h1 := (symmetricLogTerm_bounds (show |2 * paramD K| < 1 by
    rw [abs_of_pos (mul_pos two_pos (paramD_pos hK))]; exact two_paramD_lt_one hK)).1
  have hd := paramD_pos hK
  nlinarith [sq_nonneg ((2 * paramD K) ^ 2)]

theorem capBits_pos {K : ℕ} (hK : 2 ≤ K) : 0 < capBits K :=
  div_pos (capNats_pos hK) (Real.log_pos (by norm_num))

theorem symmetricLogTerm_zero : symmetricLogTerm 0 = 0 := by
  simp [symmetricLogTerm]

theorem symmetricLogTerm_neg (x : ℝ) : symmetricLogTerm (-x) = symmetricLogTerm x := by
  unfold symmetricLogTerm
  rw [show 1 + -x = 1 - x by ring, sub_neg_eq_add, add_comm]

/-- By symmetry, `D(B(· | s) ‖ v) = C` (in nats) is independent of `s ∈ E`. -/
theorem channelB_kl_nats {K : ℕ} (hK : 2 ≤ K) (s : AxisSym) :
    klDivergence (channelB K hK s) refV * Real.log 2 = capNats K := by
  unfold channelB refV capNats
  rw [erasedAxisLaw_kl_nats]
  rcases s with ⟨a, b⟩
  cases a <;> cases b <;>
    simp [vecE, symmetricLogTerm_zero, symmetricLogTerm_neg]

theorem channelB_kl_bits {K : ℕ} (hK : 2 ≤ K) (s : AxisSym) :
    klDivergence (channelB K hK s) refV = capBits K := by
  unfold capBits
  rw [← channelB_kl_nats hK s, mul_div_cancel_right₀ _ (Real.log_pos (by norm_num)).ne']

/-! ### 3. Prior mean, channel pushforwards, and Lemma 1 (`lem:one-use`) -/

/-- Mean vector `m = E_P[S] ∈ ℝ²` of a single-use prior `P` on `E`. -/
def priorMean (P : ProbDist AxisSym) : ℝ × ℝ :=
  (∑ s : AxisSym, P.pmf s * (vecE s).1, ∑ s : AxisSym, P.pmf s * (vecE s).2)

theorem priorMean_l1_le_one (P : ProbDist AxisSym) :
    |(priorMean P).1| + |(priorMean P).2| ≤ 1 := by
  have h1 : |(priorMean P).1| ≤ ∑ s : AxisSym, P.pmf s * |(vecE s).1| := by
    dsimp only [priorMean]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun s _ => by rw [abs_mul, abs_of_nonneg (P.nonneg s)]
  have h2 : |(priorMean P).2| ≤ ∑ s : AxisSym, P.pmf s * |(vecE s).2| := by
    dsimp only [priorMean]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun s _ => by rw [abs_mul, abs_of_nonneg (P.nonneg s)]
  calc |(priorMean P).1| + |(priorMean P).2|
      ≤ ∑ s : AxisSym, P.pmf s * |(vecE s).1| + ∑ s : AxisSym, P.pmf s * |(vecE s).2| :=
        add_le_add h1 h2
    _ = ∑ s : AxisSym, P.pmf s * (|(vecE s).1| + |(vecE s).2|) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun s _ => by ring
    _ = ∑ s : AxisSym, P.pmf s := by simp_rw [vecE_l1, mul_one]
    _ = 1 := P.sum_one

theorem priorMean_normSq_le_one (P : ProbDist AxisSym) : normSq2 (priorMean P) ≤ 1 := by
  have h := priorMean_l1_le_one P
  have h1 : 0 ≤ |(priorMean P).1| := abs_nonneg _
  have h2 : 0 ≤ |(priorMean P).2| := abs_nonneg _
  unfold normSq2
  nlinarith [sq_abs (priorMean P).1, sq_abs (priorMean P).2]

/-- Single-use output distribution `P A_t` on `E`. -/
noncomputable def pushA (K : ℕ) (hK : 2 ≤ K) (t : Bool) (P : ProbDist AxisSym) :
    ProbDist AxisSym where
  pmf := fun y => ∑ s : AxisSym, P.pmf s * (channelA K hK t s).pmf y
  nonneg := fun y => Finset.sum_nonneg fun s _ =>
    mul_nonneg (P.nonneg s) ((channelA K hK t s).nonneg y)
  sum_one := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, (channelA K hK t _).sum_one, mul_one, P.sum_one]

/-- Single-use output distribution `P B` on `Option E`. -/
noncomputable def pushB (K : ℕ) (hK : 2 ≤ K) (P : ProbDist AxisSym) :
    ProbDist (Option AxisSym) where
  pmf := fun z => ∑ s : AxisSym, P.pmf s * (channelB K hK s).pmf z
  nonneg := fun z => Finset.sum_nonneg fun s _ =>
    mul_nonneg (P.nonneg s) ((channelB K hK s).nonneg z)
  sum_one := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, (channelB K hK _).sum_one, mul_one, P.sum_one]

private theorem probDist_ext' {α : Type*} [Fintype α] {P Q : ProbDist α}
    (h : ∀ a, P.pmf a = Q.pmf a) : P = Q := by
  cases P; cases Q; congr; funext a; exact h a

theorem pushB_eq_erasedAxisLaw {K : ℕ} (hK : 2 ≤ K) (P : ProbDist AxisSym) :
    let m := priorMean P
    have hm1 : |m.1| ≤ 1 := by linarith [priorMean_l1_le_one P, abs_nonneg m.2]
    have hm2 : |m.2| ≤ 1 := by linarith [priorMean_l1_le_one P, abs_nonneg m.1]
    pushB K hK P = erasedAxisLaw (2 * paramD K * m.1) (2 * paramD K * m.2)
      (abs_two_d_mul_lt_one hK hm1) (abs_two_d_mul_lt_one hK hm2) := by
  intro m hm1 hm2
  refine probDist_ext' fun z => ?_
  cases z with
  | none =>
    simp [pushB, channelB_pmf_none, erasedAxisLaw, ← Finset.sum_mul, P.sum_one]
  | some z =>
    change ∑ s : AxisSym, P.pmf s * (channelB K hK s).pmf (some z) =
      (axisLaw _ _ _ _).pmf z / 4
    simp_rw [channelB_pmf_some, axisLaw_pmf_eq_dot]
    have hdot : ∑ s : AxisSym, P.pmf s * dot2 (vecE z) (vecE s) = dot2 (vecE z) m := by
      simp only [dot2, m, priorMean, mul_add, Finset.sum_add_distrib]
      congr 1 <;> [rw [Finset.mul_sum]; rw [Finset.mul_sum]] <;>
        refine Finset.sum_congr rfl fun s _ => by ring
    calc ∑ s : AxisSym, P.pmf s * ((1 + 2 * paramD K * dot2 (vecE z) (vecE s)) / 16)
        = ((∑ s : AxisSym, P.pmf s) +
            2 * paramD K * (∑ s : AxisSym, P.pmf s * dot2 (vecE z) (vecE s))) / 16 := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
          refine Finset.sum_congr rfl fun s _ => by ring
      _ = (1 + 2 * paramD K * dot2 (vecE z) m) / 4 / 4 := by
          rw [P.sum_one, hdot]; ring

theorem pushA_eq_axisLaw {K : ℕ} (hK : 2 ≤ K) (t : Bool) (P : ProbDist AxisSym) :
    let m := rot2 (rotAngle K t) (priorMean P)
    have hm : normSq2 m ≤ 1 := by rw [rot2_normSq]; exact priorMean_normSq_le_one P
    pushA K hK t P = axisLaw (paramD K * paramRho K * m.1) (paramD K * paramRho K * m.2)
      (abs_d_rho_mul_lt_one hK (abs_fst_le_one_of_normSq2_le_one hm))
      (abs_d_rho_mul_lt_one hK (abs_snd_le_one_of_normSq2_le_one hm)) := by
  intro m hm
  refine probDist_ext' fun y => ?_
  change ∑ s : AxisSym, P.pmf s * (channelA K hK t s).pmf y = _
  simp_rw [channelA_pmf, axisLaw_pmf_eq_dot]
  have hdot : ∑ s : AxisSym, P.pmf s * dot2 (vecE y) (rot2 (rotAngle K t) (vecE s)) =
      dot2 (vecE y) m := by
    have hlin : ∀ s : AxisSym,
        dot2 (vecE y) (rot2 (rotAngle K t) (vecE s)) =
          dot2 (rot2 (-rotAngle K t) (vecE y)) (vecE s) := fun s => dot2_rot2_adj _ _ _
    simp_rw [hlin]
    rw [dot2_rot2_adj]
    simp only [dot2, priorMean, mul_add, Finset.sum_add_distrib]
    congr 1 <;> [rw [Finset.mul_sum]; rw [Finset.mul_sum]] <;>
      refine Finset.sum_congr rfl fun s _ => by ring
  calc ∑ s : AxisSym, P.pmf s * ((1 + paramD K * paramRho K *
          dot2 (vecE y) (rot2 (rotAngle K t) (vecE s))) / 4)
      = ((∑ s : AxisSym, P.pmf s) + paramD K * paramRho K *
          (∑ s : AxisSym, P.pmf s * dot2 (vecE y) (rot2 (rotAngle K t) (vecE s)))) / 4 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun s _ => by ring
    _ = (1 + paramD K * paramRho K * dot2 (vecE y) m) / 4 := by
        rw [P.sum_one, hdot]

/-- **Lemma 1 (`lem:one-use`)**: One-use quartic divergence gap for the rotating
    Z-interference channel `W^{(K)}`.
    Part 1: Two-sided quartic bounds on `g(x)` for `|x| < 1`.
    Part 2: For every single-use prior `P` on `E` with mean `m = E_P[S]` and every `t ∈ {0, 1}`,
      `D(P B ‖ v) - D(P A_t ‖ u) ≥ (d² θ² / 4) ‖m‖₂²` (in nats). -/
theorem lem_one_use_g_bounds {x : ℝ} (h : |x| < 1) :
    x ^ 2 / 2 + x ^ 4 / 12 ≤ symmetricLogTerm x ∧
    symmetricLogTerm x ≤ x ^ 2 / 2 + x ^ 4 / (12 * (1 - x ^ 2)) :=
  symmetricLogTerm_bounds h

theorem lem_one_use {K : ℕ} (hK : 2 ≤ K) (P : ProbDist AxisSym) (t : Bool) :
    (paramD K) ^ 2 * (paramD K) ^ 2 / 4 * normSq2 (priorMean P) ≤
      (klDivergence (pushB K hK P) refV - klDivergence (pushA K hK t P) unifE) * Real.log 2 := by
  let m := priorMean P
  let mt := rot2 (rotAngle K t) m
  have hm_norm : normSq2 m ≤ 1 := priorMean_normSq_le_one P
  have hmt_norm : normSq2 mt ≤ 1 := by rw [rot2_normSq]; exact hm_norm
  have hm1 : |m.1| ≤ 1 := abs_fst_le_one_of_normSq2_le_one hm_norm
  have hm2 : |m.2| ≤ 1 := abs_snd_le_one_of_normSq2_le_one hm_norm
  have hmt1 : |mt.1| ≤ 1 := abs_fst_le_one_of_normSq2_le_one hmt_norm
  have hmt2 : |mt.2| ≤ 1 := abs_snd_le_one_of_normSq2_le_one hmt_norm
  have hB_eq := pushB_eq_erasedAxisLaw hK P
  have hA_eq := pushA_eq_axisLaw hK t P
  rw [hB_eq, hA_eq]
  have hu2 : (paramD K * paramRho K * mt.1) ^ 2 ≤ 1 / 2 := by
    have hd2 := paramD_sq_le_half hK
    have hr2 : (paramRho K) ^ 2 ≤ 1 := by rw [paramRho_sq hK]; linarith [sq_nonneg (paramD K)]
    have hmt1_sq : mt.1 ^ 2 ≤ 1 := by unfold normSq2 at hmt_norm; linarith [sq_nonneg mt.2]
    have h1 : (paramD K * paramRho K) ^ 2 ≤ 1 / 2 := by
      have : (paramD K * paramRho K) ^ 2 = (paramD K) ^ 2 * (paramRho K) ^ 2 := by ring
      nlinarith [sq_nonneg (paramD K), sq_nonneg (paramRho K)]
    have : (paramD K * paramRho K * mt.1) ^ 2 = (paramD K * paramRho K) ^ 2 * mt.1 ^ 2 := by ring
    nlinarith [sq_nonneg (paramD K * paramRho K), sq_nonneg mt.1]
  have hv2 : (paramD K * paramRho K * mt.2) ^ 2 ≤ 1 / 2 := by
    have hd2 := paramD_sq_le_half hK
    have hr2 : (paramRho K) ^ 2 ≤ 1 := by rw [paramRho_sq hK]; linarith [sq_nonneg (paramD K)]
    have hmt2_sq : mt.2 ^ 2 ≤ 1 := by unfold normSq2 at hmt_norm; linarith [sq_nonneg mt.1]
    have h1 : (paramD K * paramRho K) ^ 2 ≤ 1 / 2 := by
      have : (paramD K * paramRho K) ^ 2 = (paramD K) ^ 2 * (paramRho K) ^ 2 := by ring
      nlinarith [sq_nonneg (paramD K), sq_nonneg (paramRho K)]
    have : (paramD K * paramRho K * mt.2) ^ 2 = (paramD K * paramRho K) ^ 2 * mt.2 ^ 2 := by ring
    nlinarith [sq_nonneg (paramD K * paramRho K), sq_nonneg mt.2]
  have hρ : (paramRho K) ^ 2 ≤ 1 := by rw [paramRho_sq hK]; linarith [sq_nonneg (paramD K)]
  have hrot : (paramD K * paramRho K * mt.1) ^ 2 + (paramD K * paramRho K * mt.2) ^ 2 =
      (paramRho K) ^ 2 * ((2 * paramD K * m.1) ^ 2 + (2 * paramD K * m.2) ^ 2) / 4 := by
    have hns : mt.1 ^ 2 + mt.2 ^ 2 = m.1 ^ 2 + m.2 ^ 2 := rot2_normSq (rotAngle K t) m
    have h1 : (paramD K * paramRho K * mt.1) ^ 2 + (paramD K * paramRho K * mt.2) ^ 2 =
        (paramD K) ^ 2 * (paramRho K) ^ 2 * (mt.1 ^ 2 + mt.2 ^ 2) := by ring
    rw [h1, hns]; ring
  have hgap := oneUseDivergence_gap
    (abs_two_d_mul_lt_one hK hm1) (abs_two_d_mul_lt_one hK hm2)
    (abs_d_rho_mul_lt_one hK hmt1) (abs_d_rho_mul_lt_one hK hmt2)
    hu2 hv2 hρ hrot
  have hlhs : (1 - (paramRho K) ^ 2) * ((2 * paramD K * m.1) ^ 2 + (2 * paramD K * m.2) ^ 2) / 16 =
      (paramD K) ^ 2 * (paramD K) ^ 2 / 4 * normSq2 m := by
    rw [paramRho_sq hK]
    unfold normSq2
    ring
  rw [hlhs] at hgap
  exact hgap

/-! ### 4. Product-channel mutual information identity (eq. (4)) -/

/-- `k`-fold product reference distribution `v^{⊗ k}` on `Fin k → Option E`. -/
noncomputable def refVPow (k : ℕ) : ProbDist (Fin k → Option AxisSym) where
  pmf := fun z => ∏ i : Fin k, refV.pmf (z i)
  nonneg := fun z => Finset.prod_nonneg fun i _ => refV.nonneg (z i)
  sum_one := by rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun _ _ => refV.sum_one

/-- `k`-fold uniform reference distribution `u^{⊗ k}` on `Fin k → E`. -/
noncomputable def unifEPow (k : ℕ) : ProbDist (Fin k → AxisSym) where
  pmf := fun y => ∏ i : Fin k, unifE.pmf (y i)
  nonneg := fun y => Finset.prod_nonneg fun i _ => unifE.nonneg (y i)
  sum_one := by rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun _ _ => unifE.sum_one

/-- `k`-fold channel `B^{⊗ k}` as a `DMC`. -/
noncomputable def channelBPow (K : ℕ) (hK : 2 ≤ K) (k : ℕ) :
    DMC (Fin k → AxisSym) (Fin k → Option AxisSym) where
  trans := fun s z => ∏ i : Fin k, (channelB K hK (s i)).pmf (z i)
  nonneg := fun s z => Finset.prod_nonneg fun i _ => (channelB K hK (s i)).nonneg (z i)
  sum_one := fun s => by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun i _ => (channelB K hK (s i)).sum_one

/-- `k`-fold channel `⨂_i A_{t_i}` as a `DMC`. -/
noncomputable def channelAPow (K : ℕ) (hK : 2 ≤ K) (k : ℕ) (t : Fin k → Bool) :
    DMC (Fin k → AxisSym) (Fin k → AxisSym) where
  trans := fun s y => ∏ i : Fin k, (channelA K hK (t i) (s i)).pmf (y i)
  nonneg := fun s y => Finset.prod_nonneg fun i _ => (channelA K hK (t i) (s i)).nonneg (y i)
  sum_one := fun s => by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun i _ => (channelA K hK (t i) (s i)).sum_one

/-- Pushforward `P B^{⊗ k}` on `Fin k → Option E`. -/
noncomputable def pushBPow (K : ℕ) (hK : 2 ≤ K) (k : ℕ) (P : ProbDist (Fin k → AxisSym)) :
    ProbDist (Fin k → Option AxisSym) :=
  ((channelBPow K hK k).joint P).snd

/-- Pushforward `P ⨂_i A_{t_i}` on `Fin k → E`. -/
noncomputable def pushAPow (K : ℕ) (hK : 2 ≤ K) (k : ℕ) (t : Fin k → Bool)
    (P : ProbDist (Fin k → AxisSym)) : ProbDist (Fin k → AxisSym) :=
  ((channelAPow K hK k t).joint P).snd

theorem refVPow_pos (k : ℕ) (z : Fin k → Option AxisSym) : 0 < (refVPow k).pmf z := by
  dsimp only [refVPow]
  exact Finset.prod_pos fun i _ => by unfold refV; exact erasedAxisLaw_pos (by norm_num) (by norm_num) (z i)

theorem unifEPow_pos (k : ℕ) (y : Fin k → AxisSym) : 0 < (unifEPow k).pmf y := by
  dsimp only [unifEPow]
  exact Finset.prod_pos fun i _ => by unfold unifE; exact axisLaw_pos (by norm_num) (by norm_num) (y i)

theorem channelBPow_pos {K : ℕ} (hK : 2 ≤ K) (k : ℕ) (s : Fin k → AxisSym)
    (z : Fin k → Option AxisSym) : 0 < (channelBPow K hK k).trans s z := by
  dsimp only [channelBPow]
  exact Finset.prod_pos fun i _ => channelB_pos hK (s i) (z i)

theorem channelAPow_pos {K : ℕ} (hK : 2 ≤ K) (k : ℕ) (t : Fin k → Bool)
    (s y : Fin k → AxisSym) : 0 < (channelAPow K hK k t).trans s y := by
  dsimp only [channelAPow]
  exact Finset.prod_pos fun i _ => channelA_pos hK (t i) (s i) (y i)

/-- KL divergence of a product channel row `B^{⊗ k}(· | s)` from `v^{⊗ k}` equals `k * C` (in bits). -/
theorem channelBPow_kl_bits {K : ℕ} (hK : 2 ≤ K) (k : ℕ) (s : Fin k → AxisSym) :
    klDivergence
      (ProbDist.mk ((channelBPow K hK k).trans s) ((channelBPow K hK k).nonneg s)
        ((channelBPow K hK k).sum_one s))
      (refVPow k) = (k : ℝ) * capBits K := by
  unfold klDivergence
  have hterm : ∀ z : Fin k → Option AxisSym,
      (if (channelBPow K hK k).trans s z ≤ 0 then 0 else
        (channelBPow K hK k).trans s z *
          log2 ((channelBPow K hK k).trans s z / (refVPow k).pmf z)) =
      ∑ i : Fin k, (∏ j : Fin k, (channelB K hK (s j)).pmf (z j)) *
        log2 ((channelB K hK (s i)).pmf (z i) / refV.pmf (z i)) := by
    intro z
    rw [ite_eq_right (not_le.mpr (channelBPow_pos hK k s z))]
    dsimp only [channelBPow, refVPow]
    rw [← Finset.prod_div_distrib, log2,
      Real.log_prod fun i _ => div_ne_zero (channelB_pos hK (s i) (z i)).ne'
        (by unfold refV; exact (erasedAxisLaw_pos (by norm_num) (by norm_num) (z i)).ne'),
      Finset.sum_div, Finset.mul_sum]
    rfl
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hsite : ∀ i : Fin k,
      (∑ z : Fin k → Option AxisSym,
        (∏ j : Fin k, (channelB K hK (s j)).pmf (z j)) *
          log2 ((channelB K hK (s i)).pmf (z i) / refV.pmf (z i))) = capBits K := by
    intro i
    rw [← channelB_kl_bits hK (s i)]
    unfold klDivergence
    have hsplit : ∀ z : Fin k → Option AxisSym,
        (∏ j : Fin k, (channelB K hK (s j)).pmf (z j)) *
          log2 ((channelB K hK (s i)).pmf (z i) / refV.pmf (z i)) =
        ∏ j : Fin k,
          if j = i then
            (channelB K hK (s j)).pmf (z j) *
              log2 ((channelB K hK (s j)).pmf (z j) / refV.pmf (z j))
          else (channelB K hK (s j)).pmf (z j) := by
      intro z
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      simp only [↓reduceIte]
      have hrest : ∏ j ∈ Finset.univ.erase i,
          (if j = i then (channelB K hK (s j)).pmf (z j) *
            log2 ((channelB K hK (s j)).pmf (z j) / refV.pmf (z j))
          else (channelB K hK (s j)).pmf (z j)) =
          ∏ j ∈ Finset.univ.erase i, (channelB K hK (s j)).pmf (z j) := by
        refine Finset.prod_congr rfl fun j hj => by rw [ite_eq_right (Finset.ne_of_mem_erase hj)]
      rw [hrest]; ring
    simp_rw [hsplit]
    rw [← Fintype.prod_sum (fun j x =>
      if j = i then (channelB K hK (s j)).pmf x * log2 ((channelB K hK (s j)).pmf x / refV.pmf x)
      else (channelB K hK (s j)).pmf x), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have hrest : ∏ j ∈ Finset.univ.erase i,
        ∑ x : Option AxisSym,
          (if j = i then (channelB K hK (s j)).pmf x *
            log2 ((channelB K hK (s j)).pmf x / refV.pmf x)
          else (channelB K hK (s j)).pmf x) = 1 := by
      refine Finset.prod_eq_one fun j hj => ?_
      simp_rw [ite_eq_right (Finset.ne_of_mem_erase hj)]
      exact (channelB K hK (s j)).sum_one
    rw [hrest, mul_one]
    simp only [↓reduceIte]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [ite_eq_right (not_le.mpr (channelB_pos hK (s i) x))]
  simp_rw [hsite]
  simp

/-- **Equation (4)**: `I(S^k; Z^k) = k * C - D(P B^{⊗ k} ‖ v^{⊗ k})` (in bits). -/
theorem mi_B_eq {K : ℕ} (hK : 2 ≤ K) (k : ℕ) (P : ProbDist (Fin k → AxisSym)) :
    mutualInfo ((channelBPow K hK k).joint P) =
      (k : ℝ) * capBits K - klDivergence (pushBPow K hK k P) (refVPow k) := by
  have hpos_marg : ∀ z, 0 < (pushBPow K hK k P).pmf z := by
    intro z
    have hsum : ∑ s : Fin k → AxisSym, P.pmf s = 1 := P.sum_one
    have hex : ∃ s, 0 < P.pmf s := by
      by_contra hall
      push_neg at hall
      have : ∑ s, P.pmf s ≤ 0 := Finset.sum_nonpos fun s _ => hall s
      linarith
    obtain ⟨s₀, hs₀⟩ := hex
    calc 0 < P.pmf s₀ * (channelBPow K hK k).trans s₀ z :=
          mul_pos hs₀ (channelBPow_pos hK k s₀ z)
      _ ≤ ∑ s, P.pmf s * (channelBPow K hK k).trans s z :=
          Finset.single_le_sum (fun s _ => mul_nonneg (P.nonneg s)
            ((channelBPow K hK k).nonneg s z)) (Finset.mem_univ s₀)
  -- Expand I(S^k; Z^k) + D(P_Z ‖ v^{⊗ k}) = ∑_s P(s) D(B^{⊗ k}(·|s) ‖ v^{⊗ k}) = k * C.
  have hkey : mutualInfo ((channelBPow K hK k).joint P) +
      klDivergence (pushBPow K hK k P) (refVPow k) =
      ∑ s : Fin k → AxisSym, P.pmf s *
        klDivergence
          (ProbDist.mk ((channelBPow K hK k).trans s) ((channelBPow K hK k).nonneg s)
            ((channelBPow K hK k).sum_one s))
          (refVPow k) := by
    have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have hkl_push : klDivergence (pushBPow K hK k P) (refVPow k) =
        ∑ z : Fin k → Option AxisSym,
          (∑ s, P.pmf s * (channelBPow K hK k).trans s z) *
            log2 ((∑ s, P.pmf s * (channelBPow K hK k).trans s z) / (refVPow k).pmf z) := by
      unfold klDivergence
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [ite_eq_right (not_le.mpr (hpos_marg z))]
      rfl
    rw [hkl_push]
    unfold mutualInfo shannonEntropy klDivergence
    dsimp only [DMC.joint, ProbDist.fst, ProbDist.snd]
    -- Rewrite H(S) - H(S, Z) = ∑_s ∑_z P(s) W(z|s) log₂ W(z|s).
    have hH_S : (∑ s : Fin k → AxisSym,
        negPLogP (∑ z : Fin k → Option AxisSym, P.pmf s * (channelBPow K hK k).trans s z)) =
        ∑ s : Fin k → AxisSym, negPLogP (P.pmf s) := by
      refine Finset.sum_congr rfl fun s _ => by
        rw [← Finset.mul_sum, (channelBPow K hK k).sum_one, mul_one]
    rw [hH_S, Fintype.sum_prod_type]
    have hSZ : (∑ s : Fin k → AxisSym, ∑ z : Fin k → Option AxisSym,
        negPLogP (P.pmf s * (channelBPow K hK k).trans s z)) =
        (∑ s, negPLogP (P.pmf s)) -
        ∑ s, ∑ z, P.pmf s * (channelBPow K hK k).trans s z *
          log2 ((channelBPow K hK k).trans s z) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hs : P.pmf s = 0
      · simp [hs, negPLogP]
      · have hs_pos : 0 < P.pmf s := lt_of_le_of_ne (P.nonneg s) (Ne.symm hs)
        have hterm : ∀ z, negPLogP (P.pmf s * (channelBPow K hK k).trans s z) =
            (channelBPow K hK k).trans s z * negPLogP (P.pmf s) -
            P.pmf s * (channelBPow K hK k).trans s z *
              log2 ((channelBPow K hK k).trans s z) := by
          intro z
          have hw_pos := channelBPow_pos hK k s z
          unfold negPLogP log2
          rw [ite_eq_right (not_le.mpr (mul_pos hs_pos hw_pos)),
              ite_eq_right (not_le.mpr hs_pos), Real.log_mul hs_pos.ne' hw_pos.ne']
          ring
        simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul,
          (channelBPow K hK k).sum_one, one_mul]
    rw [hSZ]
    have hZ_sum :
        (∑ z : Fin k → Option AxisSym,
          negPLogP (∑ s, P.pmf s * (channelBPow K hK k).trans s z)) +
        (∑ z : Fin k → Option AxisSym,
          (∑ s, P.pmf s * (channelBPow K hK k).trans s z) *
            log2 ((∑ s, P.pmf s * (channelBPow K hK k).trans s z) / (refVPow k).pmf z)) =
        -(∑ s, ∑ z, P.pmf s * (channelBPow K hK k).trans s z * log2 ((refVPow k).pmf z)) := by
      rw [← Finset.sum_add_distrib, Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hmz_pos : 0 < ∑ s, P.pmf s * (channelBPow K hK k).trans s z := hpos_marg z
      have hvz_pos : 0 < (refVPow k).pmf z := refVPow_pos k z
      unfold negPLogP log2
      rw [ite_eq_right (not_le.mpr hmz_pos),
          Real.log_div hmz_pos.ne' hvz_pos.ne', ← Finset.sum_mul]
      ring
    have hrhs : (∑ s : Fin k → AxisSym, P.pmf s *
        ∑ z : Fin k → Option AxisSym,
          if (channelBPow K hK k).trans s z ≤ 0 then 0 else
            (channelBPow K hK k).trans s z *
              log2 ((channelBPow K hK k).trans s z / (refVPow k).pmf z)) =
        (∑ s, ∑ z, P.pmf s * (channelBPow K hK k).trans s z *
          log2 ((channelBPow K hK k).trans s z)) -
        (∑ s, ∑ z, P.pmf s * (channelBPow K hK k).trans s z *
          log2 ((refVPow k).pmf z)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hw_pos := channelBPow_pos hK k s z
      have hv_pos := refVPow_pos k z
      rw [ite_eq_right (not_le.mpr hw_pos)]
      unfold log2
      rw [Real.log_div hw_pos.ne' hv_pos.ne']
      ring
    rw [hrhs]
    linarith [hZ_sum]
  simp_rw [channelBPow_kl_bits hK k] at hkey
  rw [← Finset.sum_mul, P.sum_one, one_mul] at hkey
  linarith

end InfoTheory.PaperProofs.DmInterferenceChannelBounds
