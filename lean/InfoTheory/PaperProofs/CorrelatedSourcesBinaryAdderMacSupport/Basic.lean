import InfoTheory.Bridge.CoverThomas
import InfoTheory.Bridge.Coding
import InfoTheory.Problems.CorrelatedSourcesOverMac
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Basic Definitions and Numerical Constants for DSBS over the Binary Adder MAC

Core definitions for the doubly symmetric binary source `DSBS((1-r)/2)`, the noiseless
binary adder MAC `W_BAC`, the normalized output alphabet `{-√2, 0, √2}`, the reference
binomial law `ν`, sign-mean entropy `b(z) = h₂((1-z)/2)`, channel envelopes `F(s)` and `G(t)`,
and explicit numerical bounds on `ln 2`, `L = 1 / ln 2`, `π`, `exp(-4)`, and Appendix A constants.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Problems.CorrelatedSourcesOverMac

namespace InfoTheory.PaperProofs.CorrelatedSourcesBinaryAdderMac

/-! ### 1. Fundamental Mathematical Constants -/

/-- `L := 1 / ln 2`. -/
noncomputable def L_const : ℝ := 1 / Real.log 2

/-- Mixing weight `w := ln 2 / 2 = 1 / (2 L)`. -/
noncomputable def w_mix : ℝ := Real.log 2 / 2

/-- Aligned quadratic coefficient `A := (3 L - 1) / 6`. -/
noncomputable def A_mix : ℝ := (3 * L_const - 1) / 6

/-- Single-letter quadratic gap constant `c* := (3 L - 1) / 64 = (3 - ln 2) / (64 ln 2)`. -/
noncomputable def cStar : ℝ := (3 * L_const - 1) / 64

/-- Target achievable ratio `x₀(r) := 3 / (4 - r)`. -/
noncomputable def x0 (r : ℝ) : ℝ := 3 / (4 - r)

/-- Lattice rigidity constant `κ_lat := π² / (1 - e⁻⁴)`. -/
noncomputable def kappaLat : ℝ := Real.pi ^ 2 / (1 - Real.exp (-4))

lemma log2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

lemma log_two_bounds : (0.6931471803 : ℝ) < Real.log 2 ∧ Real.log 2 < (0.6931471808 : ℝ) :=
  ⟨Real.log_two_gt_d9, Real.log_two_lt_d9⟩

lemma L_const_pos : 0 < L_const := by
  unfold L_const; exact div_pos one_pos log2_pos

lemma L_const_bounds : (1.44269504 : ℝ) < L_const ∧ L_const < (1.44269505 : ℝ) := by
  unfold L_const
  obtain ⟨hlo, hhi⟩ := log_two_bounds
  constructor
  · rw [lt_div_iff₀ log2_pos]; linarith
  · rw [div_lt_iff₀ log2_pos]; linarith

lemma w_mix_eq_inv_two_L : w_mix = 1 / (2 * L_const) := by
  unfold w_mix L_const
  have h : Real.log 2 ≠ 0 := ne_of_gt log2_pos
  field_simp [h]

lemma w_mix_bounds : (0.346573 : ℝ) < w_mix ∧ w_mix < (0.346574 : ℝ) := by
  unfold w_mix
  obtain ⟨hlo, hhi⟩ := log_two_bounds
  constructor <;> linarith

lemma A_mix_bounds : (0.554680 : ℝ) < A_mix ∧ A_mix < (0.554681 : ℝ) := by
  unfold A_mix
  obtain ⟨hlo, hhi⟩ := L_const_bounds
  constructor <;> linarith

lemma A_mix_pos : 0 < A_mix := by linarith [A_mix_bounds.1]

lemma A_mix_eq_combo : A_mix = (1 - w_mix) * (L_const / 2) + w_mix * (L_const / 6) := by
  unfold A_mix w_mix L_const
  have h : Real.log 2 ≠ 0 := ne_of_gt log2_pos
  field_simp [h]; ring

lemma cStar_eq_alt : cStar = (3 - Real.log 2) / (64 * Real.log 2) := by
  unfold cStar L_const
  have h : Real.log 2 ≠ 0 := ne_of_gt log2_pos
  field_simp [h]

lemma cStar_bounds : (0.052001 : ℝ) < cStar ∧ cStar < (0.052002 : ℝ) := by
  unfold cStar
  obtain ⟨hlo, hhi⟩ := L_const_bounds
  constructor <;> linarith

lemma cStar_pos : 0 < cStar := by linarith [cStar_bounds.1]

lemma exp_neg_four_lt : Real.exp (-4) < (0.018316 : ℝ) := by
  have he : (2.71828 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he4 : (2.71828 : ℝ) ^ 4 < Real.exp 4 := by
    have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h4]
    exact pow_lt_pow_left₀ he (by norm_num) (by norm_num)
  have hpos : (0 : ℝ) < Real.exp 4 := Real.exp_pos 4
  rw [Real.exp_neg]
  rw [inv_lt_comm₀ hpos (by norm_num : (0 : ℝ) < 0.018316)]
  linarith [show (54.597 : ℝ) < (2.71828 : ℝ) ^ 4 by norm_num]

lemma one_sub_exp_neg_four_pos : 0 < 1 - Real.exp (-4) := by
  linarith [exp_neg_four_lt]

lemma kappaLat_pos : 0 < kappaLat := by
  unfold kappaLat
  exact div_pos (sq_pos_of_pos Real.pi_pos) one_sub_exp_neg_four_pos

lemma kappaLat_lt : kappaLat < (10.054 : ℝ) := by
  unfold kappaLat
  have hpi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hpi2 : Real.pi ^ 2 < (3.1416 : ℝ) ^ 2 := by
    nlinarith [Real.pi_pos]
  have hden : (0.981684 : ℝ) < 1 - Real.exp (-4) := by linarith [exp_neg_four_lt]
  rw [div_lt_iff₀ one_sub_exp_neg_four_pos]
  nlinarith

lemma kappaLat_lt_ten_one : kappaLat < (10.1 : ℝ) := by linarith [kappaLat_lt]

/-! ### 2. Sign Coordinates, Binary Adder MAC, DSBS, and Reference Measure -/

/-- Sign map `Bool → {-1, +1}` with `true ↦ +1`, `false ↦ -1`. -/
def sign (x : Bool) : ℝ := if x then 1 else -1

@[simp] lemma sign_true : sign true = 1 := rfl
@[simp] lemma sign_false : sign false = -1 := rfl

lemma sign_sq (x : Bool) : (sign x) ^ 2 = 1 := by cases x <;> norm_num
lemma abs_sign (x : Bool) : |sign x| = 1 := by cases x <;> norm_num
lemma sign_mul_sign (x y : Bool) : sign x * sign y = if x = y then 1 else -1 := by
  cases x <;> cases y <;> norm_num
lemma sign_neg_bool (x : Bool) : sign (!x) = -sign x := by cases x <;> norm_num

/-- Adder map `Bool × Bool → Fin 3` (`(false, false) ↦ 0`, mixed `↦ 1`, `(true, true) ↦ 2`). -/
def addFin3 (x₁ x₂ : Bool) : Fin 3 :=
  match x₁, x₂ with
  | false, false => 0
  | false, true => 1
  | true, false => 1
  | true, true => 2

/-- Normalized output coordinate `Y(y) ∈ {-√2, 0, √2}` corresponding to `Fin 3`. -/
noncomputable def yVal : Fin 3 → ℝ
  | ⟨0, _⟩ => -Real.sqrt 2
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => Real.sqrt 2

lemma yVal_addFin3 (x₁ x₂ : Bool) :
    yVal (addFin3 x₁ x₂) = (sign x₁ + sign x₂) / Real.sqrt 2 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  cases x₁ <;> cases x₂ <;> simp [addFin3, yVal, sign] <;> field_simp [hne] <;> linarith

lemma yVal_sq_addFin3 (x₁ x₂ : Bool) :
    (yVal (addFin3 x₁ x₂)) ^ 2 = 1 + sign x₁ * sign x₂ := by
  rw [yVal_addFin3, div_pow, Real.sq_sqrt (by norm_num)]
  cases x₁ <;> cases x₂ <;> norm_num

/-- Noiseless binary adder MAC `W_BAC` on `Bool × Bool → Fin 3`. -/
def bac : MACChannel Bool Bool (Fin 3) where
  trans := fun x y => if y = addFin3 x.1 x.2 then 1 else 0
  nonneg := fun x y => by split_ifs <;> norm_num
  sum_one := fun x => by simp

/-- Doubly symmetric binary source `DSBS((1-r)/2)` on `Bool × Bool` for `r ∈ [-1, 1]`. -/
noncomputable def dsbs (r : ℝ) (hr0 : -1 ≤ r) (hr1 : r ≤ 1) : ProbDist (Bool × Bool) where
  pmf := fun uv => (1 + r * sign uv.1 * sign uv.2) / 4
  nonneg := fun uv => by
    cases uv with | mk u v =>
    cases u <;> cases v <;> simp [sign] <;> linarith
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp [sign]
    ring

/-- Reference binomial distribution `ν` on `Fin 3` (`ν(0) = 1/4, ν(1) = 1/2, ν(2) = 1/4`). -/
noncomputable def nu : ProbDist (Fin 3) where
  pmf := fun y =>
    match y with
    | ⟨0, _⟩ => 1 / 4
    | ⟨1, _⟩ => 1 / 2
    | ⟨2, _⟩ => 1 / 4
  nonneg := fun y => by fin_cases y <;> norm_num
  sum_one := by simp [Fin.sum_univ_three]; norm_num

lemma nu_pos (y : Fin 3) : 0 < nu.pmf y := by fin_cases y <;> norm_num [nu]

lemma absCont_nu (P : ProbDist (Fin 3)) : AbsCont P nu := fun y hy =>
  absurd hy (ne_of_gt (nu_pos y))

/-! ### 3. Sign-Mean Binary Entropy and Channel Envelopes -/

/-- Sign-mean binary entropy `b(z) := h₂((1 - z) / 2)`. -/
noncomputable def bEnt (z : ℝ) : ℝ := binaryEntropy ((1 - z) / 2)

/-- Unconditional channel entropy envelope `F(s) := b(s) + (1 + s) / 2`. -/
noncomputable def F_env (s : ℝ) : ℝ := bEnt s + (1 + s) / 2

/-- Conditional independent-input entropy envelope `G(t) := 2 b(√t) - (1 - t) / 2`. -/
noncomputable def G_env (t : ℝ) : ℝ := 2 * bEnt (Real.sqrt t) - (1 - t) / 2

/-- Source joint entropy `H(r) := 1 + b(r)`. -/
noncomputable def H_dsbs (r : ℝ) : ℝ := 1 + bEnt r

/-- Symmetric Wyner conditional entropy `K(r) := 2 b(√r)`. -/
noncomputable def K_dsbs (r : ℝ) : ℝ := 2 * bEnt (Real.sqrt r)

lemma bEnt_even (z : ℝ) : bEnt (-z) = bEnt z := by
  unfold bEnt binaryEntropy
  have h1 : (1 - -z) / 2 = 1 - (1 - z) / 2 := by ring
  rw [h1, sub_sub_cancel, add_comm]

lemma bEnt_zero : bEnt 0 = 1 := by
  unfold bEnt binaryEntropy negPLogP log2
  norm_num
  have hlog : Real.log 2 ≠ 0 := ne_of_gt log2_pos
  have hhalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
  rw [hhalf]
  field_simp [hlog]
  ring

lemma bEnt_one : bEnt 1 = 0 := by
  unfold bEnt binaryEntropy negPLogP log2
  norm_num

lemma bEnt_neg_one : bEnt (-1) = 0 := by
  rw [bEnt_even, bEnt_one]

lemma x0_identity (r : ℝ) (hr : r ≠ 4) : x0 r * (2 - r / 2) = 3 / 2 := by
  unfold x0
  have hne : 4 - r ≠ 0 := by intro h; apply hr; linarith
  field_simp [hne]; ring

lemma x0_bounds_small {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 5) :
    3 / 4 ≤ x0 r ∧ x0 r ≤ 15 / 19 := by
  unfold x0
  have hpos : 0 < 4 - r := by linarith
  constructor
  · rw [le_div_iff₀ hpos]; linarith
  · rw [div_le_iff₀ hpos]; linarith

/-! ### 4. Expectation and Product-Distribution Helpers -/

/-- Expectation of a real-valued function under a finite `ProbDist`. -/
def expect {α : Type*} [Fintype α] (P : ProbDist α) (f : α → ℝ) : ℝ :=
  ∑ a : α, P.pmf a * f a

lemma expect_const {α : Type*} [Fintype α] (P : ProbDist α) (c : ℝ) :
    expect P (fun _ => c) = c := by
  unfold expect
  rw [← Finset.sum_mul, P.sum_one, one_mul]

lemma expect_add {α : Type*} [Fintype α] (P : ProbDist α) (f g : α → ℝ) :
    expect P (fun a => f a + g a) = expect P f + expect P g := by
  unfold expect
  simp_rw [mul_add, Finset.sum_add_distrib]

lemma expect_sub {α : Type*} [Fintype α] (P : ProbDist α) (f g : α → ℝ) :
    expect P (fun a => f a - g a) = expect P f - expect P g := by
  unfold expect
  simp_rw [mul_sub, Finset.sum_sub_distrib]

lemma expect_smul {α : Type*} [Fintype α] (P : ProbDist α) (c : ℝ) (f : α → ℝ) :
    expect P (fun a => c * f a) = c * expect P f := by
  unfold expect
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => by ring

lemma expect_nonneg {α : Type*} [Fintype α] (P : ProbDist α) {f : α → ℝ}
    (hf : ∀ a, 0 ≤ f a) : 0 ≤ expect P f :=
  Finset.sum_nonneg fun a _ => mul_nonneg (P.nonneg a) (hf a)

lemma expect_mono {α : Type*} [Fintype α] (P : ProbDist α) {f g : α → ℝ}
    (hfg : ∀ a, f a ≤ g a) : expect P f ≤ expect P g :=
  Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hfg a) (P.nonneg a)

lemma expect_map {α β : Type*} [Fintype α] [Fintype β] (P : ProbDist α)
    (φ : α → β) (g : β → ℝ) :
    expect (P.map φ) g = expect P (fun a => g (φ a)) := by
  classical
  unfold expect ProbDist.map
  dsimp only
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (φ a)]
  · simp
  · intro b _ hne; simp [hne.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma expect_sq_ge_sq_expect {α : Type*} [Fintype α] (P : ProbDist α) (f : α → ℝ) :
    (expect P f) ^ 2 ≤ expect P (fun a => (f a) ^ 2) := by
  set μ := expect P f
  have h0 : 0 ≤ expect P (fun a => (f a - μ) ^ 2) :=
    expect_nonneg P (fun a => sq_nonneg _)
  have hexp : expect P (fun a => (f a - μ) ^ 2) =
      expect P (fun a => (f a) ^ 2) - μ ^ 2 := by
    have h1 : (fun a => (f a - μ) ^ 2) =
        fun a => (f a) ^ 2 - (2 * μ) * f a + μ ^ 2 := by
      funext a; ring
    rw [h1, expect_add, expect_sub, expect_smul, expect_const]
    ring
  linarith

lemma shannonEntropy_nu : shannonEntropy nu = 3 / 2 := by
  unfold shannonEntropy nu negPLogP log2
  rw [Fin.sum_univ_three]
  norm_num
  have hlog : Real.log 2 ≠ 0 := ne_of_gt log2_pos
  have h4 : Real.log (1 / 4 : ℝ) = -2 * Real.log 2 := by
    rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    ring
  have h2 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
  rw [h4, h2]
  field_simp [hlog]
  ring

lemma shannonEntropy_dsbs {r : ℝ} (hr0 : -1 ≤ r) (hr1 : r ≤ 1) :
    shannonEntropy (dsbs r hr0 hr1) = H_dsbs r := by
  unfold shannonEntropy dsbs H_dsbs bEnt binaryEntropy negPLogP log2
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, sign_true, sign_false]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt log2_pos
  have h1 : (1 + r * 1 * 1) / 4 = ((1 + r) / 2) / 2 := by ring
  have h2 : (1 + r * 1 * -1) / 4 = ((1 - r) / 2) / 2 := by ring
  have h3 : (1 + r * -1 * 1) / 4 = ((1 - r) / 2) / 2 := by ring
  have h4 : (1 + r * -1 * -1) / 4 = ((1 + r) / 2) / 2 := by ring
  have h5 : 1 - (1 - r) / 2 = (1 + r) / 2 := by ring
  simp only [h1, h2, h3, h4, h5]
  have helper : ∀ q : ℝ, 0 ≤ q →
      (if q / 2 ≤ 0 then (0 : ℝ) else -(q / 2) * (Real.log (q / 2) / Real.log 2)) =
        (if q ≤ 0 then 0 else -q * (Real.log q / Real.log 2)) / 2 + q / 2 := by
    intro q hq
    rcases eq_or_lt_of_le hq with rfl | hqpos
    · simp
    · have hq2 : ¬ q / 2 ≤ 0 := by linarith
      have hq1 : ¬ q ≤ 0 := by linarith
      simp only [hq2, hq1, ↓reduceIte]
      rw [Real.log_div (ne_of_gt hqpos) (by norm_num : (2 : ℝ) ≠ 0)]
      field_simp [hlog]
      ring
  rw [helper ((1 + r) / 2) (by linarith), helper ((1 - r) / 2) (by linarith)]
  ring

/-! ### 5. Explicit Constants from Appendix A -/

noncomputable def r0_const : ℝ := 1 / 20
noncomputable def xCap_const : ℝ := 4 / 5
noncomputable def K_mix_const : ℝ := A_mix * xCap_const + (1 + xCap_const / 10) * r0_const
noncomputable def K_x_const : ℝ := K_mix_const / (2 - r0_const / 2)
noncomputable def K_s2_0_const : ℝ := (K_mix_const + 2 * r0_const) / A_mix
noncomputable def K_s_lo_const : ℝ := 2 * (xCap_const * (L_const / 2 + L_const / 9 * r0_const ^ 2) + 3 * r0_const)
noncomputable def K_s_hi_const : ℝ := (xCap_const * (L_const / 6 + 2 * L_const / 15 * r0_const) + 3 * r0_const) / (L_const - 1 / 2)
noncomputable def K_s_const : ℝ := max K_s_lo_const K_s_hi_const
noncomputable def K_KL_const : ℝ := K_s_hi_const / 2 + 3 * r0_const + xCap_const * (L_const / 2 + L_const / 9 * r0_const ^ 2)
noncomputable def K_TV_const : ℝ := (Real.log 2 / 2) * K_KL_const
noncomputable def K_d_lo_const : ℝ := K_s_const + 4 * K_TV_const + 1
noncomputable def K_BM_const : ℝ := Real.sqrt (2 * (44 * K_TV_const + 1 / 4))
noncomputable def K_B_const : ℝ := K_d_lo_const + 2 * K_BM_const
noncomputable def K_e_const : ℝ := 4 * (r0_const / 4 + K_B_const + 44 * K_TV_const * r0_const + 8 * Real.sqrt K_TV_const)
noncomputable def K_D_const : ℝ := kappaLat * K_e_const
noncomputable def K_d2_const : ℝ := 6 * K_B_const + 18 * K_D_const + 4 * K_BM_const
noncomputable def K_abs_const : ℝ := 2 * (4 * K_TV_const + 1) + K_s_const + 2 * K_BM_const

lemma K_mix_le : K_mix_const ≤ 0.4978 := by
  unfold K_mix_const xCap_const r0_const
  linarith [A_mix_bounds.2]

lemma K_s_lo_le : K_s_lo_const ≤ 1.4548 := by
  unfold K_s_lo_const xCap_const r0_const
  linarith [L_const_bounds.2]

lemma K_s_hi_le : K_s_hi_const ≤ 0.3714 := by
  unfold K_s_hi_const xCap_const r0_const
  have hden : 0 < L_const - 1 / 2 := by linarith [L_const_bounds.1]
  rw [div_le_iff₀ hden]
  linarith [L_const_bounds.1, L_const_bounds.2]

lemma K_s_le : K_s_const ≤ 1.4548 :=
  max_le K_s_lo_le (by linarith [K_s_hi_le])

lemma K_KL_le : K_KL_const ≤ 0.9131 := by
  unfold K_KL_const xCap_const r0_const
  linarith [K_s_hi_le, L_const_bounds.2]

lemma K_KL_pos : 0 < K_KL_const := by
  unfold K_KL_const K_s_hi_const xCap_const r0_const
  have hden : 0 < L_const - 1 / 2 := by linarith [L_const_bounds.1]
  have h1 : 0 < (4 / 5 * (L_const / 6 + 2 * L_const / 15 * (1 / 20)) + 3 * (1 / 20)) / (L_const - 1 / 2) :=
    div_pos (by linarith [L_const_bounds.1]) hden
  linarith [L_const_bounds.1]

lemma K_TV_pos : 0 < K_TV_const := by
  unfold K_TV_const; exact mul_pos (by linarith [log2_pos]) K_KL_pos

lemma K_TV_le : K_TV_const ≤ 0.3165 := by
  unfold K_TV_const
  nlinarith [log_two_bounds.2, K_KL_le, K_KL_pos]

lemma K_d_lo_le : K_d_lo_const ≤ 3.7208 := by
  unfold K_d_lo_const
  linarith [K_s_le, K_TV_le]

lemma K_BM_le : K_BM_const ≤ 5.3247 := by
  unfold K_BM_const
  rw [Real.sqrt_le_iff]
  constructor
  · norm_num
  · nlinarith [K_TV_le]

lemma K_B_le : K_B_const ≤ 14.3702 := by
  unfold K_B_const
  linarith [K_d_lo_le, K_BM_le]

lemma sqrt_K_TV_le : Real.sqrt K_TV_const ≤ 0.5626 := by
  rw [Real.sqrt_le_iff]
  constructor
  · norm_num
  · linarith [K_TV_le]

lemma K_e_le : K_e_const ≤ 78.32 := by
  unfold K_e_const r0_const
  linarith [K_B_le, K_TV_le, sqrt_K_TV_le]

lemma K_e_pos : 0 < K_e_const := by
  unfold K_e_const K_B_const K_d_lo_const K_s_const K_s_lo_const r0_const xCap_const
  have hBM : 0 ≤ K_BM_const := Real.sqrt_nonneg _
  have hsq : 0 ≤ Real.sqrt K_TV_const := Real.sqrt_nonneg _
  have hslo : 0 < 2 * (4 / 5 * (L_const / 2 + L_const / 9 * (1 / 20) ^ 2) + 3 * (1 / 20)) := by
    linarith [L_const_bounds.1]
  have hs : 0 < max (2 * (4 / 5 * (L_const / 2 + L_const / 9 * (1 / 20) ^ 2) + 3 * (1 / 20))) K_s_hi_const :=
    lt_of_lt_of_le hslo (le_max_left _ _)
  linarith [K_TV_pos]

lemma K_D_le : K_D_const ≤ 787.43 := by
  unfold K_D_const
  nlinarith [kappaLat_lt, K_e_le, K_e_pos]

lemma K_bad_bound : 4 * K_B_const + 16 * K_D_const ≤ 13000 := by
  linarith [K_B_le, K_D_le]

lemma K_err_bound : K_B_const + K_D_const + K_BM_const ≤ 850 := by
  linarith [K_B_le, K_D_le, K_BM_le]

lemma K_d2_le : K_d2_const ≤ 14281.3 := by
  unfold K_d2_const
  linarith [K_B_le, K_D_le, K_BM_le]

lemma K_abs_le : K_abs_const ≤ 16.6362 := by
  unfold K_abs_const
  linarith [K_TV_le, K_s_le, K_BM_le]

lemma K_s2_final_bound : K_d2_const + 2 * K_abs_const ≤ 14400 := by
  linarith [K_d2_le, K_abs_le]

lemma C_final_bound :
    (A_mix * (K_d2_const + 2 * K_abs_const) + 1 + xCap_const / 10) / (2 - r0_const / 2) ≤ 4200 := by
  unfold xCap_const r0_const
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2 - 1 / 20 / 2)]
  have h1 : A_mix * (K_d2_const + 2 * K_abs_const) ≤ 0.554681 * 14400 := by
    have hnn : 0 ≤ K_d2_const + 2 * K_abs_const := by
      have : 0 ≤ K_d2_const := by
        unfold K_d2_const K_B_const K_d_lo_const K_D_const
        have hBM : 0 ≤ K_BM_const := Real.sqrt_nonneg _
        have hslo : 0 ≤ K_s_const := le_trans (by unfold K_s_lo_const xCap_const r0_const; linarith [L_const_bounds.1]) (le_max_left _ _)
        have hKD : 0 ≤ kappaLat * K_e_const := mul_nonneg (le_of_lt kappaLat_pos) (le_of_lt K_e_pos)
        linarith [K_TV_pos]
      have h2 : 0 ≤ K_abs_const := by
        unfold K_abs_const
        have hBM : 0 ≤ K_BM_const := Real.sqrt_nonneg _
        have hslo : 0 ≤ K_s_const := le_trans (by unfold K_s_lo_const xCap_const r0_const; linarith [L_const_bounds.1]) (le_max_left _ _)
        linarith [K_TV_pos]
      linarith
    nlinarith [A_mix_bounds.2, A_mix_pos, K_s2_final_bound]
  linarith

end InfoTheory.PaperProofs.CorrelatedSourcesBinaryAdderMac
