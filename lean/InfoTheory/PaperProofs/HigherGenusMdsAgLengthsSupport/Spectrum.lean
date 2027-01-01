module
public import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.Fourier
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
namespace InfoTheory.PaperProofs.HigherGenusMdsAgLengths
noncomputable section
open Finset
open scoped Classical

def threshold (g n k : ℕ) (r : ℝ) : ℝ :=
  ((g:ℝ)+5) * n * Real.log (r^2) / (min k (n-k):ℕ)

def weilFactor (g : ℕ) : ℝ := 2*(g:ℝ)-2

def tailFactor (g : ℕ) : ℝ := 2^(2*g) * (3+2*(g:ℝ))

def loss (g : ℕ) : ℝ :=
  (g-1:ℕ) * (2*(g:ℝ)) + tailFactor g * weilFactor g^(g-1)

variable {g k n : ℕ} {r : ℝ}

/-- Data supplied by the divisor criterion and the Hasse–Weil and Artin–Weil
theorems. The evaluation family e corresponds to the initial base point.
We use only the special case of theta avoidance for sums of g-1 rational points. -/
structure CodeData {ι G : Type*} [Fintype ι] [Group G] [Fintype G]
    (e : ι → G →* Circle) (r : ℝ) (g k : ℕ) extends TraceData e r g where
  start : ι
  original : ∀ i, eval start 0 (points i) = e i
  target : G →* Circle
  avoid : Avoids e (eval start 0) target k (g-1)
  dimension : 0 < k
  codimension : k < Fintype.card ι
  lower : r^2+1-2*g*r ≤ size 0
  jacobian : (Fintype.card G:ℝ) ≤ (r+1)^(2*g)
  character : ∀ x : G, x ≠ 1 → ‖charSum (eval start 0) x‖ ≤ weilFactor g * r

variable {ι G : Type*} [Fintype ι] [Group G] [Fintype G] {e : ι → G →* Circle}

lemma threshold_nonneg (hr : 1 ≤ r) (g n k : ℕ) : 0 ≤ threshold g n k r := by
  have hlog := Real.log_nonneg (one_le_pow₀ hr (n := 2))
  unfold threshold
  positivity

omit [Fintype G] in
lemma coeff_tail (hr : 0 < r) (hk : 0 < k) (hkn : k < Fintype.card ι)
    (x : G) (hx : threshold g (Fintype.card ι) k r < deficit e x) :
    ‖coeff e k x‖ ≤ ((Fintype.card ι:ℝ)+1) / r^(g+5) := by
  let n := Fintype.card ι
  let h := min k (n-k)
  have hh : 0 < (h:ℝ) := by exact_mod_cast lt_min hk (Nat.sub_pos_of_lt hkn)
  have hn : 0 < (n:ℝ) := by exact_mod_cast lt_trans hk hkn
  refine (subset_decay (fun i => (e i x : ℂ)) (fun i => Circle.norm_coe _) rfl hk hkn).trans ?_
  rw [div_eq_mul_inv _ (r^(g+5)), ← Real.exp_log (pow_pos hr (g+5)), ← Real.exp_neg,
    Real.log_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  change -deficit e x * (h:ℝ) / (2*n) ≤ _
  change ((g:ℝ)+5) * n * Real.log (r^2) / (h:ℝ) < deficit e x at hx
  rw [div_lt_iff₀ hh, Real.log_pow] at hx
  rw [div_le_iff₀ (by positivity : 0 < 2*(n:ℝ))]
  push_cast at *
  linarith

lemma tail_estimate (hg : 2 ≤ g) (hr : 1 ≤ r) {J N : ℝ}
    (hJ : 0 ≤ J) (hu : J ≤ (r+1)^(2*g)) (hN : N ≤ r^2+1+2*g*r) :
    J * ((N+1)/r^(g+5)) ≤ tailFactor g * r^(g-1) / r := by
  have hpos : 0 < r := by linarith
  have h1 : J ≤ 2^(2*g)*r^(2*g) := by
    rw [← mul_pow]
    exact hu.trans (pow_le_pow_left₀ (by positivity) (by linarith) _)
  have h2 : N+1 ≤ (3+2*(g:ℝ))*r^2 := by
    nlinarith [mul_le_mul_of_nonneg_left (show r ≤ r^2 by nlinarith) (Nat.cast_nonneg (α := ℝ) g)]
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hpos]
  refine (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left h2 hJ).trans
    (mul_le_mul_of_nonneg_right h1 (by positivity))) hpos.le).trans ?_
  have hpow : r^(2*g) * r^2 * r ≤ r^(g-1) * r^(g+5) := by
    rw [← pow_add, ← pow_succ, ← pow_add]
    exact pow_le_pow_right₀ hr (by omega)
  have h := mul_le_mul_of_nonneg_left hpow (show 0 ≤ tailFactor g by unfold tailFactor; positivity)
  unfold tailFactor at *
  linarith

lemma point_power (_hg : 2 ≤ g) (hr : 1 ≤ r) (hrg : 2*(g:ℝ) ≤ r) {N : ℝ}
    (hN : r^2+1-2*g*r ≤ N) :
    (1 - (g-1:ℕ)*(2*(g:ℝ))/r) * r^(g-1) * r^(g-1) ≤ N^(g-1) := by
  have hpos : 0 < r := by linarith
  have hn : 0 ≤ 1 + (-(2*(g:ℝ))/r) := by
    rw [neg_div, ← sub_eq_add_neg, sub_nonneg, div_le_iff₀ hpos]
    linarith
  have h := one_add_mul_le_pow (show -2 ≤ -(2*(g:ℝ))/r by linarith) (g-1)
  rw [← mul_div_assoc, mul_neg, neg_div, ← sub_eq_add_neg] at h
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h
    (pow_nonneg hpos.le _)) (pow_nonneg hpos.le _)).trans ?_
  rw [← mul_pow, ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [add_mul, div_mul_cancel₀ _ hpos.ne']
  linarith

/-- Lemma 3 with a concrete loss independent of the curve. -/
theorem spectrum_lower (D : CodeData e r g k) (hg : 2 ≤ g) (hr : 1 ≤ r) (hrg : 2*(g:ℝ) ≤ r) :
    (1-loss g/r)*r^(g-1) / weilFactor g^(g-1) ≤
      (near e (threshold g (Fintype.card ι) k r)).card := by
  have hr' : 0 < r := by linarith
  have hc : 0 < weilFactor g := by
    unfold weilFactor
    have : (2:ℝ) ≤ g := by exact_mod_cast hg
    linarith
  have htop : (Fintype.card ι:ℝ) ≤ r^2+1+2*g*r := by
    have he := Fintype.card_le_of_injective _ D.points.injective
    rw [Fintype.card_fin] at he
    exact (Nat.cast_le.mpr he).trans (by simpa using D.weil 0)
  have ht := tail_estimate hg hr (Nat.cast_nonneg _) D.jacobian htop
  have hb := spectrum_count D.avoid D.codimension.le (mul_pos hc hr').le
    (threshold_nonneg hr g (Fintype.card ι) k)
    (show 0 ≤ ((Fintype.card ι:ℝ)+1)/r^(g+5) by positivity)
    D.character (coeff_tail hr' D.dimension D.codimension)
  rw [Fintype.card_fin, mul_pow, ← mul_assoc] at hb
  have h := le_of_mul_le_mul_right ((point_power hg hr hrg D.lower).trans hb)
    (pow_pos hr' _)
  rw [div_le_iff₀ (pow_pos hc _)]
  have ht' := mul_le_mul_of_nonneg_right ht (pow_nonneg hc.le (g-1))
  unfold loss
  rw [add_div, ← sub_sub, sub_mul, div_mul_eq_mul_div, mul_right_comm (tailFactor g)]
  rw [div_mul_eq_mul_div] at ht'
  linarith

end
end InfoTheory.PaperProofs.HigherGenusMdsAgLengths
