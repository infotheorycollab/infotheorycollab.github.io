import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.ClassicalInputBlocks
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.FourthOrderEnvBlocks
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Theorem 2 Fourth-Order Limit & Complete Separation Assembly

Completes **Theorem 2 (`thm:fourth-order`)** of `depolarizing-side-channel-positivity`:
1. Exact improper integrals `∫_0^∞ (c + t)^{-(k+2)} dt = (c^{k+1} (k+1))⁻¹`, `∫_0^∞ R2_closed = 0`,
   and `∫_0^∞ R4_closed = cE_off_coeff p β`.
2. Dominated-convergence proof of the non-orthogonal block fourth-order limit:
   `(J_Eoff_int p ε β - 4 (a + b) ψ(ε²)) / ε⁴ → cE_off_coeff p β` as `ε → 0⁺`.
3. Full fourth-order limit `deltaJ p ε ε β / ε⁴ → Q2 p β² + Q1 p β + Q0 p` (`thm_fourth_order_limit`).
4. Explicit 4-Kraus complementary degradation `D_p^c = Ψ_{p,q} ∘ D_q^c` and depolarizing
   relative-entropy monotonicity (`depolR_relEnt_mono`) for `0 ≤ p ≤ q < 3/4`.
5. Theorem 2(3): a binary equiprobable Holevo witness with both input states classical in the Pauli X basis,
   valid for each `0 ≤ p ≤ q < 3/4` with `q > 0`, `Q₂(q) < 0`, and `g(q) < 0`.
-/

open scoped BigOperators Matrix ComplexOrder Kronecker
open Filter Topology MeasureTheory intervalIntegral

namespace InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

open InfoTheory InfoTheory.PaperProofs.RegularizedReeAdditivityBounds

noncomputable section

/-! ### Section 1: Improper Integrals of `(c + t)^{-(k+2)}`, `R2_closed`, `R4_closed`, and `ψ(ε²)` -/

lemma integrableOn_Ioi_inv_pow {c : ℝ} (hc : 0 < c) (k : ℕ) :
    IntegrableOn (fun t : ℝ => ((c + t) ^ (k + 2))⁻¹) (Set.Ioi 0) := by
  have hdom := (integrableOn_Ioi_inv_mul hc hc).const_mul (c⁻¹ ^ k)
  refine hdom.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine ContinuousOn.inv₀ ((continuousOn_const.add continuousOn_id).pow (k + 2)) fun t ht => ?_
    exact pow_ne_zero (k + 2) (ne_of_gt (add_pos hc (Set.mem_Ioi.mp ht)))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := Set.mem_Ioi.mp ht
    have hct : 0 < c + t := by linarith
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg hct.le _))]
    have hpow : c ^ k * ((c + t) * (c + t)) ≤ (c + t) ^ (k + 2) := by
      have h1 : c ^ k ≤ (c + t) ^ k := pow_le_pow_left₀ hc.le (by linarith) k
      have h2 : (c + t) ^ (k + 2) = (c + t) ^ k * ((c + t) * (c + t)) := by ring
      rw [h2]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
    calc ((c + t) ^ (k + 2))⁻¹ ≤ (c ^ k * ((c + t) * (c + t)))⁻¹ := inv_anti₀ (by positivity) hpow
      _ = c⁻¹ ^ k * ((c + t) * (c + t))⁻¹ := by rw [mul_inv, inv_pow]

lemma integral_Ioi_inv_pow {c : ℝ} (hc : 0 < c) (k : ℕ) :
    ∫ t in Set.Ioi (0 : ℝ), ((c + t) ^ (k + 2))⁻¹ = (c ^ (k + 1) * (k + 1 : ℝ))⁻¹ := by
  have hcont : ContinuousOn (fun t : ℝ => ((c + t) ^ (k + 2))⁻¹) (Set.Ici 0) :=
    ContinuousOn.inv₀ ((continuousOn_const.add continuousOn_id).pow (k + 2)) fun t ht =>
      pow_ne_zero (k + 2) (ne_of_gt (add_pos_of_pos_of_nonneg hc (Set.mem_Ici.mp ht)))
  have hbound : ∀ R : ℝ, 0 ≤ R →
      ∫ t in (0 : ℝ)..R, ((c + t) ^ (k + 2))⁻¹ =
        (c ^ (k + 1) * (k + 1 : ℝ))⁻¹ - ((c + R) ^ (k + 1) * (k + 1 : ℝ))⁻¹ := by
    intro R hR
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) R,
        HasDerivAt (fun x : ℝ => -((c + x) ^ (k + 1) * (k + 1 : ℝ))⁻¹) (((c + t) ^ (k + 2))⁻¹) t := by
      intro t ht
      rw [Set.uIcc_of_le hR] at ht
      have hpos : 0 < c + t := by linarith [ht.1]
      have hlin : HasDerivAt (fun x : ℝ => c + x) 1 t := by simpa using (hasDerivAt_id t).const_add c
      have hpow : HasDerivAt (fun x : ℝ => (c + x) ^ (k + 1)) ((k + 1 : ℝ) * (c + t) ^ k) t := by
        have h := hlin.pow (k + 1)
        simpa [Nat.cast_add, Nat.cast_one] using (show HasDerivAt (fun x : ℝ => (c + x) ^ (k + 1)) _ t from h)
      have hmul := hpow.mul_const (k + 1 : ℝ)
      have hinv := (hmul.inv (mul_ne_zero (pow_ne_zero _ hpos.ne') (by positivity))).neg
      convert hinv using 1
      have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
      have hct : c + t ≠ 0 := hpos.ne'
      field_simp [hk1, hct]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((hcont.mono (by rw [Set.uIcc_of_le hR]; exact fun t ht => ht.1)).intervalIntegrable)]
    simp only [add_zero]; ring
  have htend : Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, ((c + t) ^ (k + 2))⁻¹)
      atTop (𝓝 (c ^ (k + 1) * (k + 1 : ℝ))⁻¹) := by
    refine Tendsto.congr' (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR; exact (hbound R hR).symm) ?_
    have hadd : Tendsto (fun R : ℝ => c + R) atTop atTop := tendsto_atTop_add_const_left atTop c tendsto_id
    have hpow : Tendsto (fun R : ℝ => (c + R) ^ (k + 1)) atTop atTop :=
      (tendsto_pow_atTop (Nat.succ_ne_zero k)).comp hadd
    have hmul : Tendsto (fun R : ℝ => (c + R) ^ (k + 1) * (k + 1 : ℝ)) atTop atTop :=
      hpow.atTop_mul_const (by positivity)
    simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hmul)
  exact tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_Ioi_inv_pow hc k) tendsto_id) htend

/-- Exact `ε²` coefficient `R2(t)` of `J_Eoff_integrand - 2a²/(A²-a²ε²/4) - 2b²/(B²-b²ε²/4)`. -/
def R2_closed (a b t : ℝ) : ℝ :=
  let A := a / 2 + t
  let B := b / 2 + t
  (4 * a * b / (a - b)) * (a * (A ^ 2)⁻¹ - (a ^ 2 / 2) * (A ^ 3)⁻¹ - b * (B ^ 2)⁻¹ + (b ^ 2 / 2) * (B ^ 3)⁻¹)

lemma integrableOn_Ioi_R2_closed {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (R2_closed a b) (Set.Ioi 0) := by
  have ha2 : 0 < a / 2 := by linarith
  have hb2 : 0 < b / 2 := by linarith
  unfold R2_closed
  exact (((((integrableOn_Ioi_inv_pow ha2 0).const_mul a).sub
    ((integrableOn_Ioi_inv_pow ha2 1).const_mul (a ^ 2 / 2))).sub
    ((integrableOn_Ioi_inv_pow hb2 0).const_mul b)).add
    ((integrableOn_Ioi_inv_pow hb2 1).const_mul (b ^ 2 / 2))).const_mul _

lemma integral_Ioi_R2_closed {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    ∫ t in Set.Ioi (0 : ℝ), R2_closed a b t = 0 := by
  have ha2 : 0 < a / 2 := by linarith
  have hb2 : 0 < b / 2 := by linarith
  have h1 : IntegrableOn (fun t : ℝ => a * ((a / 2 + t) ^ 2)⁻¹) (Set.Ioi 0) :=
    (integrableOn_Ioi_inv_pow ha2 0).const_mul a
  have h2 : IntegrableOn (fun t : ℝ => a ^ 2 / 2 * ((a / 2 + t) ^ 3)⁻¹) (Set.Ioi 0) :=
    (integrableOn_Ioi_inv_pow ha2 1).const_mul (a ^ 2 / 2)
  have h3 : IntegrableOn (fun t : ℝ => b * ((b / 2 + t) ^ 2)⁻¹) (Set.Ioi 0) :=
    (integrableOn_Ioi_inv_pow hb2 0).const_mul b
  have h4 : IntegrableOn (fun t : ℝ => b ^ 2 / 2 * ((b / 2 + t) ^ 3)⁻¹) (Set.Ioi 0) :=
    (integrableOn_Ioi_inv_pow hb2 1).const_mul (b ^ 2 / 2)
  have h12 : IntegrableOn (fun t : ℝ => a * ((a / 2 + t) ^ 2)⁻¹ - a ^ 2 / 2 * ((a / 2 + t) ^ 3)⁻¹) (Set.Ioi 0) :=
    h1.sub h2
  have h123 : IntegrableOn (fun t : ℝ => a * ((a / 2 + t) ^ 2)⁻¹ - a ^ 2 / 2 * ((a / 2 + t) ^ 3)⁻¹ -
      b * ((b / 2 + t) ^ 2)⁻¹) (Set.Ioi 0) := h12.sub h3
  have hrew : (fun t : ℝ => R2_closed a b t) = (fun t : ℝ =>
      (4 * a * b / (a - b)) * (a * ((a / 2 + t) ^ 2)⁻¹ - (a ^ 2 / 2) * ((a / 2 + t) ^ 3)⁻¹ -
        b * ((b / 2 + t) ^ 2)⁻¹ + (b ^ 2 / 2) * ((b / 2 + t) ^ 3)⁻¹)) := rfl
  rw [hrew, MeasureTheory.integral_const_mul, MeasureTheory.integral_add h123 h4,
    MeasureTheory.integral_sub h12 h3, MeasureTheory.integral_sub h1 h2,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    show ∫ t in Set.Ioi (0 : ℝ), ((a / 2 + t) ^ 2)⁻¹ = ((a / 2) ^ 1 * (1 : ℝ))⁻¹ by
      simpa using integral_Ioi_inv_pow ha2 0,
    show ∫ t in Set.Ioi (0 : ℝ), ((a / 2 + t) ^ 3)⁻¹ = ((a / 2) ^ 2 * (2 : ℝ))⁻¹ by
      rw [show (3 : ℕ) = 1 + 2 from rfl, integral_Ioi_inv_pow ha2 1]; norm_num,
    show ∫ t in Set.Ioi (0 : ℝ), ((b / 2 + t) ^ 2)⁻¹ = ((b / 2) ^ 1 * (1 : ℝ))⁻¹ by
      simpa using integral_Ioi_inv_pow hb2 0,
    show ∫ t in Set.Ioi (0 : ℝ), ((b / 2 + t) ^ 3)⁻¹ = ((b / 2) ^ 2 * (2 : ℝ))⁻¹ by
      rw [show (3 : ℕ) = 1 + 2 from rfl, integral_Ioi_inv_pow hb2 1]; norm_num]
  have hη : a - b ≠ 0 := sub_ne_zero.mpr hab
  field_simp [ha.ne', hb.ne', hη]; ring

/-- Half of the rational part of `R4_closed` (for `X = A` or `X = B`). -/
def R4_half (x y β X : ℝ) : ℝ :=
  let e := x - y
  let s := x + y
  (8 * x ^ 2 * y * s / e ^ 2 * β - 2 * x ^ 2 * y * (2 * x ^ 3 + 7 * x ^ 2 * y + 6 * x * y ^ 2 + y ^ 3) / e ^ 4) * (X ^ 2)⁻¹ +
  (-2 * x ^ 3 * y * (x ^ 3 + 2 * x ^ 2 * y - 4 * x * y ^ 2 + y ^ 3) / e ^ 4) * (X ^ 3)⁻¹ +
  (-(1 / 2 : ℝ) * x ^ 4 * y ^ 2 / e ^ 2) * (X ^ 4)⁻¹ +
  (-x ^ 5 * y / e) * (X ^ 5)⁻¹

/-- Exact `ε⁴` coefficient `R4(t)` whose integral over `(0, ∞)` is `cE_off_coeff p β`. -/
def R4_closed (a b β t : ℝ) : ℝ :=
  let A := a / 2 + t
  let B := b / 2 + t
  4 * a * b * (β - (a + b) ^ 2 / (a - b) ^ 2) ^ 2 * (A * B)⁻¹ +
    R4_half a b β A + R4_half b a β B

lemma integral_Ioi_R4_half {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) (β : ℝ) :
    ∫ t in Set.Ioi (0 : ℝ), R4_half x y β (x / 2 + t) =
      (16 * x * y * (x + y) / (x - y) ^ 2) * β -
      4 * x * y * (2 * x ^ 3 + 7 * x ^ 2 * y + 6 * x * y ^ 2 + y ^ 3) / (x - y) ^ 4 -
      4 * x * y * (x ^ 3 + 2 * x ^ 2 * y - 4 * x * y ^ 2 + y ^ 3) / (x - y) ^ 4 -
      (4 / 3 : ℝ) * x * y ^ 2 / (x - y) ^ 2 -
      4 * x * y / (x - y) := by
  have hx2 : 0 < x / 2 := by linarith
  have h0 : IntegrableOn (fun t : ℝ =>
      (8 * x ^ 2 * y * (x + y) / (x - y) ^ 2 * β -
        2 * x ^ 2 * y * (2 * x ^ 3 + 7 * x ^ 2 * y + 6 * x * y ^ 2 + y ^ 3) / (x - y) ^ 4) *
        ((x / 2 + t) ^ 2)⁻¹) (Set.Ioi 0) :=
    (integrableOn_Ioi_inv_pow hx2 0).const_mul _
  have h1 : IntegrableOn (fun t : ℝ =>
      (-2 * x ^ 3 * y * (x ^ 3 + 2 * x ^ 2 * y - 4 * x * y ^ 2 + y ^ 3) / (x - y) ^ 4) *
        ((x / 2 + t) ^ 3)⁻¹) (Set.Ioi 0) :=
    (integrableOn_Ioi_inv_pow hx2 1).const_mul _
  have h2 : IntegrableOn (fun t : ℝ =>
      (-(1 / 2 : ℝ) * x ^ 4 * y ^ 2 / (x - y) ^ 2) * ((x / 2 + t) ^ 4)⁻¹) (Set.Ioi 0) :=
    (integrableOn_Ioi_inv_pow hx2 2).const_mul _
  have h3 : IntegrableOn (fun t : ℝ =>
      (-x ^ 5 * y / (x - y)) * ((x / 2 + t) ^ 5)⁻¹) (Set.Ioi 0) :=
    (integrableOn_Ioi_inv_pow hx2 3).const_mul _
  have h01 : IntegrableOn (fun t : ℝ =>
      (8 * x ^ 2 * y * (x + y) / (x - y) ^ 2 * β -
        2 * x ^ 2 * y * (2 * x ^ 3 + 7 * x ^ 2 * y + 6 * x * y ^ 2 + y ^ 3) / (x - y) ^ 4) * ((x / 2 + t) ^ 2)⁻¹ +
      (-2 * x ^ 3 * y * (x ^ 3 + 2 * x ^ 2 * y - 4 * x * y ^ 2 + y ^ 3) / (x - y) ^ 4) * ((x / 2 + t) ^ 3)⁻¹) (Set.Ioi 0) :=
    h0.add h1
  have h012 : IntegrableOn (fun t : ℝ =>
      (8 * x ^ 2 * y * (x + y) / (x - y) ^ 2 * β -
        2 * x ^ 2 * y * (2 * x ^ 3 + 7 * x ^ 2 * y + 6 * x * y ^ 2 + y ^ 3) / (x - y) ^ 4) * ((x / 2 + t) ^ 2)⁻¹ +
      (-2 * x ^ 3 * y * (x ^ 3 + 2 * x ^ 2 * y - 4 * x * y ^ 2 + y ^ 3) / (x - y) ^ 4) * ((x / 2 + t) ^ 3)⁻¹ +
      (-(1 / 2 : ℝ) * x ^ 4 * y ^ 2 / (x - y) ^ 2) * ((x / 2 + t) ^ 4)⁻¹) (Set.Ioi 0) :=
    h01.add h2
  have hrew : (fun t : ℝ => R4_half x y β (x / 2 + t)) = (fun t : ℝ =>
      (8 * x ^ 2 * y * (x + y) / (x - y) ^ 2 * β -
        2 * x ^ 2 * y * (2 * x ^ 3 + 7 * x ^ 2 * y + 6 * x * y ^ 2 + y ^ 3) / (x - y) ^ 4) * ((x / 2 + t) ^ 2)⁻¹ +
      (-2 * x ^ 3 * y * (x ^ 3 + 2 * x ^ 2 * y - 4 * x * y ^ 2 + y ^ 3) / (x - y) ^ 4) * ((x / 2 + t) ^ 3)⁻¹ +
      (-(1 / 2 : ℝ) * x ^ 4 * y ^ 2 / (x - y) ^ 2) * ((x / 2 + t) ^ 4)⁻¹ +
      (-x ^ 5 * y / (x - y)) * ((x / 2 + t) ^ 5)⁻¹) := rfl
  rw [hrew, MeasureTheory.integral_add h012 h3,
    MeasureTheory.integral_add h01 h2, MeasureTheory.integral_add h0 h1,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    show ∫ t in Set.Ioi (0 : ℝ), ((x / 2 + t) ^ 2)⁻¹ = ((x / 2) ^ 1 * (1 : ℝ))⁻¹ by
      simpa using integral_Ioi_inv_pow hx2 0,
    show ∫ t in Set.Ioi (0 : ℝ), ((x / 2 + t) ^ 3)⁻¹ = ((x / 2) ^ 2 * (2 : ℝ))⁻¹ by
      rw [show (3 : ℕ) = 1 + 2 from rfl, integral_Ioi_inv_pow hx2 1]; norm_num,
    show ∫ t in Set.Ioi (0 : ℝ), ((x / 2 + t) ^ 4)⁻¹ = ((x / 2) ^ 3 * (3 : ℝ))⁻¹ by
      rw [show (4 : ℕ) = 2 + 2 from rfl, integral_Ioi_inv_pow hx2 2]; norm_num,
    show ∫ t in Set.Ioi (0 : ℝ), ((x / 2 + t) ^ 5)⁻¹ = ((x / 2) ^ 4 * (4 : ℝ))⁻¹ by
      rw [show (5 : ℕ) = 3 + 2 from rfl, integral_Ioi_inv_pow hx2 3]; norm_num]
  have he : x - y ≠ 0 := sub_ne_zero.mpr hxy
  field_simp [hx.ne', he]; ring

lemma integrableOn_Ioi_R4_half {x : ℝ} (hx : 0 < x) (y β : ℝ) :
    IntegrableOn (fun t => R4_half x y β (x / 2 + t)) (Set.Ioi 0) := by
  have hx2 : 0 < x / 2 := by linarith
  unfold R4_half
  exact ((((integrableOn_Ioi_inv_pow hx2 0).const_mul _).add
    ((integrableOn_Ioi_inv_pow hx2 1).const_mul _)).add
    ((integrableOn_Ioi_inv_pow hx2 2).const_mul _)).add
    ((integrableOn_Ioi_inv_pow hx2 3).const_mul _)

lemma integral_Ioi_R4_closed {p : ℝ} (hp0 : 0 < p) (hp : p < 3 / 4) (β : ℝ) :
    ∫ t in Set.Ioi (0 : ℝ), R4_closed (depolA p) (depolB p) β t = cE_off_coeff p β := by
  set a := depolA p
  set b := depolB p
  have ha : 0 < a := by unfold a depolA; linarith
  have hb : 0 < b := by unfold b depolB; linarith
  have hab : a ≠ b := by unfold a b depolA depolB; linarith
  have hba : b ≠ a := hab.symm
  have ha2 : 0 < a / 2 := by linarith
  have hb2 : 0 < b / 2 := by linarith
  have h1 : IntegrableOn (fun t : ℝ =>
      4 * a * b * (β - (a + b) ^ 2 / (a - b) ^ 2) ^ 2 * ((a / 2 + t) * (b / 2 + t))⁻¹) (Set.Ioi 0) :=
    (integrableOn_Ioi_inv_mul ha2 hb2).const_mul (4 * a * b * (β - (a + b) ^ 2 / (a - b) ^ 2) ^ 2)
  have h2 := integrableOn_Ioi_R4_half ha b β
  have h3 := integrableOn_Ioi_R4_half hb a β
  have h12 : IntegrableOn (fun t : ℝ =>
      4 * a * b * (β - (a + b) ^ 2 / (a - b) ^ 2) ^ 2 * ((a / 2 + t) * (b / 2 + t))⁻¹ +
      R4_half a b β (a / 2 + t)) (Set.Ioi 0) := h1.add h2
  have hrew : (fun t : ℝ => R4_closed a b β t) = (fun t : ℝ =>
      4 * a * b * (β - (a + b) ^ 2 / (a - b) ^ 2) ^ 2 * ((a / 2 + t) * (b / 2 + t))⁻¹ +
      R4_half a b β (a / 2 + t) + R4_half b a β (b / 2 + t)) := rfl
  rw [hrew, MeasureTheory.integral_add h12 h3, MeasureTheory.integral_add h1 h2,
    MeasureTheory.integral_const_mul, integral_Ioi_inv_mul_eq_inv_logMean ha2 hb2,
    integral_Ioi_R4_half ha hb hab β, integral_Ioi_R4_half hb ha hba β]
  have hL : logMean (a / 2) (b / 2) = (1 / 2 : ℝ) * logMean a b := by
    have := logMean_mul_left (c := 1 / 2) (by norm_num) ha hb
    simpa [div_eq_mul_inv, mul_comm] using this
  have hη : a - b = depolEta p := by unfold a b depolA depolB depolEta; ring
  have hs : a + b = depolS p := by unfold a b depolA depolB depolS; ring
  have hLpos : 0 < logMean a b := logMean_pos ha hb
  rw [hL]
  unfold cE_off_coeff logMeanStar
  rw [show depolA p = a from rfl, show depolB p = b from rfl, ← hη, ← hs]
  have he : a - b ≠ 0 := sub_ne_zero.mpr hab
  have he' : b - a ≠ 0 := sub_ne_zero.mpr hba
  field_simp [hLpos.ne', he, he']
  ring

lemma psiFn_eq_integral_Ioi {c ε : ℝ} (hc : 0 < c) (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    4 * c * psiFn (ε ^ 2) = ∫ t in Set.Ioi (0 : ℝ), 2 * c ^ 2 / ((c / 2 + t) ^ 2 - c ^ 2 * ε ^ 2 / 4) := by
  have hp1 : 0 < c * (1 + ε) / 2 := by nlinarith
  have hp2 : 0 < c * (1 - ε) / 2 := by nlinarith
  have hcongr : Set.EqOn (fun t : ℝ => 2 * c ^ 2 / ((c / 2 + t) ^ 2 - c ^ 2 * ε ^ 2 / 4))
      (fun t : ℝ => (2 * c ^ 2) * ((c * (1 + ε) / 2 + t) * (c * (1 - ε) / 2 + t))⁻¹) (Set.Ioi 0) := by
    intro t _
    dsimp only; rw [div_eq_mul_inv]; congr 2; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, MeasureTheory.integral_const_mul,
    integral_Ioi_inv_mul_eq_inv_logMean hp1 hp2, logMean_eq_div_psiFn hp1 hp2]
  have hsum : c * (1 + ε) / 2 + c * (1 - ε) / 2 = c := by ring
  have hdiff : (c * (1 + ε) / 2 - c * (1 - ε) / 2) / (c * (1 + ε) / 2 + c * (1 - ε) / 2) = ε := by
    field_simp [hc.ne']; ring
  rw [hdiff, hsum]; field_simp [hc.ne']; ring

/-! ### Section 2: Dominated Convergence for `J_Eoff_int` Fourth-Order Limit -/

/-- Pure polynomial numerator `P(a, b, β, u, t)` of
`J_Eoff_integrand - 2a²/(A² - a²u/4) - 2b²/(B² - b²u/4) - u R2_closed`
over the common denominator `D1D2 * (A² - a²u/4) * (B² - b²u/4) * A³ * B³`. -/
private def parNumU (a b β u t : ℝ) : ℝ :=
  (2 * b ^ 2 * t ^ 2 + 2 * a * b ^ 2 * t + 2 * a ^ 2 * t ^ 2 + 2 * a ^ 2 * b * t + a ^ 2 * b ^ 2) +
  (4 * a * b * t ^ 2 - 2 * a * b ^ 2 * t - 2 * a ^ 2 * b * t - 3 * a ^ 2 * b ^ 2) * u +
  (4 * a * b * β ^ 2 * t ^ 2 - 4 * a * b ^ 2 * β * t + 2 * a * b ^ 2 * β ^ 2 * t -
    4 * a ^ 2 * b * β * t + 2 * a ^ 2 * b * β ^ 2 * t + 2 * a ^ 2 * b ^ 2 + a ^ 2 * b ^ 2 * β ^ 2) * u ^ 2

private lemma parNum_eq_parNumU (a b β ε t : ℝ) :
    parNum a b β ε t = parNumU a b β (ε ^ 2) t := by
  unfold parNumU parNum; ring

private def offDiffNum (a b β u t : ℝ) : ℝ :=
  let A := a / 2 + t
  let B := b / 2 + t
  let D1D2 := (A * B - a * b * u / 2) ^ 2 - ((a - b) / 2) ^ 2 * u * t ^ 2
  parNumU a b β u t * (A ^ 2 - a ^ 2 * u / 4) * (B ^ 2 - b ^ 2 * u / 4) * A ^ 3 * B ^ 3 -
  2 * a ^ 2 * D1D2 * (B ^ 2 - b ^ 2 * u / 4) * A ^ 3 * B ^ 3 -
  2 * b ^ 2 * D1D2 * (A ^ 2 - a ^ 2 * u / 4) * A ^ 3 * B ^ 3 -
  u * (4 * a * b / (a - b)) * (a * A * B ^ 3 - (a ^ 2 / 2) * B ^ 3 - b * B * A ^ 3 + (b ^ 2 / 2) * A ^ 3) *
    D1D2 * (A ^ 2 - a ^ 2 * u / 4) * (B ^ 2 - b ^ 2 * u / 4)

/-- Quotient `offDiffNum / u²` as a polynomial of degree 3 in `u` (via exact interpolation at `u = ±1, ±2`). -/
private def offDiffQuot (a b β u t : ℝ) : ℝ :=
  let A := a / 2 + t
  let B := b / 2 + t
  let c2 := R4_closed a b β t * (A ^ 7 * B ^ 7)
  let p1 := offDiffNum a b β 1 t
  let pm := offDiffNum a b β (-1) t
  let p2 := offDiffNum a b β 2 t
  let pm2 := offDiffNum a b β (-2) t
  let c4 := (p1 + pm) / 2 - c2
  let c5 := ((p2 - pm2) / 16 - (p1 - pm) / 2) / 3
  let c3 := (p1 - pm) / 2 - c5
  c2 + c3 * u + c4 * u ^ 2 + c5 * u ^ 3

/-- Cleared-denominator polynomial `(a - b) ^ 4 * R4_closed a b β t * (A^7 * B^7)`. -/
private def R4_poly (a b β t : ℝ) : ℝ :=
  let A := a / 2 + t
  let B := b / 2 + t
  let e := a - b
  4 * a * b * (β * e ^ 2 - (a + b) ^ 2) ^ 2 * (A ^ 6 * B ^ 6) +
  ((8 * a ^ 2 * b * (a + b) * e ^ 2 * β - 2 * a ^ 2 * b * (2 * a ^ 3 + 7 * a ^ 2 * b + 6 * a * b ^ 2 + b ^ 3)) * (A ^ 5 * B ^ 7) +
   (-2 * a ^ 3 * b * (a ^ 3 + 2 * a ^ 2 * b - 4 * a * b ^ 2 + b ^ 3)) * (A ^ 4 * B ^ 7) +
   (-(1 / 2 : ℝ) * a ^ 4 * b ^ 2 * e ^ 2) * (A ^ 3 * B ^ 7) +
   (-a ^ 5 * b * e ^ 3) * (A ^ 2 * B ^ 7)) +
  ((8 * b ^ 2 * a * (b + a) * e ^ 2 * β - 2 * b ^ 2 * a * (2 * b ^ 3 + 7 * b ^ 2 * a + 6 * b * a ^ 2 + a ^ 3)) * (A ^ 7 * B ^ 5) +
   (-2 * b ^ 3 * a * (b ^ 3 + 2 * b ^ 2 * a - 4 * b * a ^ 2 + a ^ 3)) * (A ^ 7 * B ^ 4) +
   (-(1 / 2 : ℝ) * b ^ 4 * a ^ 2 * e ^ 2) * (A ^ 7 * B ^ 3) +
   (b ^ 5 * a * e ^ 3) * (A ^ 7 * B ^ 2))

private lemma R4_half_mul_eq_div {x y : ℝ} (hxy : x ≠ y) (β X Y : ℝ) (hX : X ≠ 0) :
    R4_half x y β X * (X ^ 7 * Y ^ 7) =
      ((8 * x ^ 2 * y * (x + y) * (x - y) ^ 2 * β -
        2 * x ^ 2 * y * (2 * x ^ 3 + 7 * x ^ 2 * y + 6 * x * y ^ 2 + y ^ 3)) * (X ^ 5 * Y ^ 7) +
       (-2 * x ^ 3 * y * (x ^ 3 + 2 * x ^ 2 * y - 4 * x * y ^ 2 + y ^ 3)) * (X ^ 4 * Y ^ 7) +
       (-(1 / 2 : ℝ) * x ^ 4 * y ^ 2 * (x - y) ^ 2) * (X ^ 3 * Y ^ 7) +
       (-x ^ 5 * y * (x - y) ^ 3) * (X ^ 2 * Y ^ 7)) / (x - y) ^ 4 := by
  have he : x - y ≠ 0 := sub_ne_zero.mpr hxy
  unfold R4_half; dsimp only
  field_simp [he, hX]

private lemma R4_closed_mul_eq_div {a b : ℝ} (hab : a ≠ b) (β t : ℝ)
    (hA : a / 2 + t ≠ 0) (hB : b / 2 + t ≠ 0) :
    R4_closed a b β t * ((a / 2 + t) ^ 7 * (b / 2 + t) ^ 7) = R4_poly a b β t / (a - b) ^ 4 := by
  have he : a - b ≠ 0 := sub_ne_zero.mpr hab
  have h1 := R4_half_mul_eq_div hab β (a / 2 + t) (b / 2 + t) hA
  have h2 := R4_half_mul_eq_div hab.symm β (b / 2 + t) (a / 2 + t) hB
  have h2' : R4_half b a β (b / 2 + t) * ((a / 2 + t) ^ 7 * (b / 2 + t) ^ 7) =
      ((8 * b ^ 2 * a * (b + a) * (a - b) ^ 2 * β -
        2 * b ^ 2 * a * (2 * b ^ 3 + 7 * b ^ 2 * a + 6 * b * a ^ 2 + a ^ 3)) * ((a / 2 + t) ^ 7 * (b / 2 + t) ^ 5) +
       (-2 * b ^ 3 * a * (b ^ 3 + 2 * b ^ 2 * a - 4 * b * a ^ 2 + a ^ 3)) * ((a / 2 + t) ^ 7 * (b / 2 + t) ^ 4) +
       (-(1 / 2 : ℝ) * b ^ 4 * a ^ 2 * (a - b) ^ 2) * ((a / 2 + t) ^ 7 * (b / 2 + t) ^ 3) +
       (b ^ 5 * a * (a - b) ^ 3) * ((a / 2 + t) ^ 7 * (b / 2 + t) ^ 2)) / (a - b) ^ 4 := by
    rw [mul_comm ((a / 2 + t) ^ 7), h2]
    have hpow4 : (b - a) ^ 4 = (a - b) ^ 4 := by ring
    have hpow2 : (b - a) ^ 2 = (a - b) ^ 2 := by ring
    have hpow3 : (b - a) ^ 3 = -(a - b) ^ 3 := by ring
    rw [hpow4, hpow2, hpow3]; congr 1; ring
  have h0 : 4 * a * b * (β - (a + b) ^ 2 / (a - b) ^ 2) ^ 2 * ((a / 2 + t) * (b / 2 + t))⁻¹ *
      ((a / 2 + t) ^ 7 * (b / 2 + t) ^ 7) =
      (4 * a * b * (β * (a - b) ^ 2 - (a + b) ^ 2) ^ 2 * ((a / 2 + t) ^ 6 * (b / 2 + t) ^ 6)) / (a - b) ^ 4 := by
    field_simp [he, hA, hB]
  unfold R4_closed R4_poly; dsimp only
  rw [add_mul, add_mul, h0, h1, h2', ← add_div, ← add_div]

private def offDiffNumCleared (a b β u t : ℝ) : ℝ :=
  let A := a / 2 + t
  let B := b / 2 + t
  let e := a - b
  let D1D2 := (A * B - a * b * u / 2) ^ 2 - (e / 2) ^ 2 * u * t ^ 2
  e ^ 4 * (parNumU a b β u t * (A ^ 2 - a ^ 2 * u / 4) * (B ^ 2 - b ^ 2 * u / 4) * A ^ 3 * B ^ 3 -
    2 * a ^ 2 * D1D2 * (B ^ 2 - b ^ 2 * u / 4) * A ^ 3 * B ^ 3 -
    2 * b ^ 2 * D1D2 * (A ^ 2 - a ^ 2 * u / 4) * A ^ 3 * B ^ 3) -
  u * (4 * a * b * e ^ 3) * (a * A * B ^ 3 - (a ^ 2 / 2) * B ^ 3 - b * B * A ^ 3 + (b ^ 2 / 2) * A ^ 3) *
    D1D2 * (A ^ 2 - a ^ 2 * u / 4) * (B ^ 2 - b ^ 2 * u / 4)

private lemma offDiffNum_mul_e4 {a b : ℝ} (hab : a ≠ b) (β u t : ℝ) :
    (a - b) ^ 4 * offDiffNum a b β u t = offDiffNumCleared a b β u t := by
  have he : a - b ≠ 0 := sub_ne_zero.mpr hab
  unfold offDiffNum offDiffNumCleared; dsimp only
  field_simp [he]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma offDiffNum_eq_u_sq_mul_quot {a b : ℝ} (hab : a ≠ b) (β u t : ℝ)
    (hA : a / 2 + t ≠ 0) (hB : b / 2 + t ≠ 0) :
    offDiffNum a b β u t = u ^ 2 * offDiffQuot a b β u t := by
  have he : a - b ≠ 0 := sub_ne_zero.mpr hab
  have he4 : (a - b) ^ 4 ≠ 0 := pow_ne_zero 4 he
  refine mul_left_cancel₀ he4 ?_
  rw [offDiffNum_mul_e4 hab β u t]
  have hrhs : (a - b) ^ 4 * (u ^ 2 * offDiffQuot a b β u t) =
      u ^ 2 * (let c2 := R4_poly a b β t
        let p1 := offDiffNumCleared a b β 1 t
        let pm := offDiffNumCleared a b β (-1) t
        let p2 := offDiffNumCleared a b β 2 t
        let pm2 := offDiffNumCleared a b β (-2) t
        let c4 := (p1 + pm) / 2 - c2
        let c5 := ((p2 - pm2) / 16 - (p1 - pm) / 2) / 3
        let c3 := (p1 - pm) / 2 - c5
        c2 + c3 * u + c4 * u ^ 2 + c5 * u ^ 3) := by
    unfold offDiffQuot; dsimp only
    rw [R4_closed_mul_eq_div hab β t hA hB,
      ← offDiffNum_mul_e4 hab β 1 t, ← offDiffNum_mul_e4 hab β (-1) t,
      ← offDiffNum_mul_e4 hab β 2 t, ← offDiffNum_mul_e4 hab β (-2) t]
    have hdiv : (a - b) ^ 4 * (R4_poly a b β t / (a - b) ^ 4) = R4_poly a b β t := mul_div_cancel₀ _ he4
    linear_combination (u ^ 2 - u ^ 4) * hdiv
  rw [hrhs]
  unfold offDiffNumCleared R4_poly parNumU; dsimp only
  ring

/-- Degree-`d` polynomial growth bound on `[0, ∞)`: `|f t| ≤ C * (1 + t)^d`. -/
private def PolyBd (d : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → |f t| ≤ C * (1 + t) ^ d

private lemma polyBd_const (c : ℝ) : PolyBd 0 (fun _ => c) :=
  ⟨|c|, abs_nonneg c, fun _ _ => by simp⟩

private lemma polyBd_id : PolyBd 1 (fun t => t) :=
  ⟨1, zero_le_one, fun t ht => by rw [abs_of_nonneg ht, one_mul, pow_one]; linarith⟩

private lemma polyBd_mono {d1 d2 : ℕ} {f : ℝ → ℝ} (h : d1 ≤ d2) (hf : PolyBd d1 f) : PolyBd d2 f := by
  rcases hf with ⟨C, hC, hbd⟩
  exact ⟨C, hC, fun t ht => (hbd t ht).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by linarith) h) hC)⟩

private lemma polyBd_add {d : ℕ} {f g : ℝ → ℝ} (hf : PolyBd d f) (hg : PolyBd d g) :
    PolyBd d (fun t => f t + g t) := by
  rcases hf with ⟨C1, hC1, h1⟩; rcases hg with ⟨C2, hC2, h2⟩
  refine ⟨C1 + C2, by linarith, fun t ht => ?_⟩
  calc |f t + g t| ≤ |f t| + |g t| := abs_add_le _ _
    _ ≤ C1 * (1 + t) ^ d + C2 * (1 + t) ^ d := add_le_add (h1 t ht) (h2 t ht)
    _ = (C1 + C2) * (1 + t) ^ d := by ring

private lemma polyBd_sub {d : ℕ} {f g : ℝ → ℝ} (hf : PolyBd d f) (hg : PolyBd d g) :
    PolyBd d (fun t => f t - g t) := by
  rcases hf with ⟨C1, hC1, h1⟩; rcases hg with ⟨C2, hC2, h2⟩
  refine ⟨C1 + C2, by linarith, fun t ht => ?_⟩
  calc |f t - g t| ≤ |f t| + |g t| := abs_sub _ _
    _ ≤ C1 * (1 + t) ^ d + C2 * (1 + t) ^ d := add_le_add (h1 t ht) (h2 t ht)
    _ = (C1 + C2) * (1 + t) ^ d := by ring

private lemma polyBd_mul {d1 d2 : ℕ} {f g : ℝ → ℝ} (hf : PolyBd d1 f) (hg : PolyBd d2 g) :
    PolyBd (d1 + d2) (fun t => f t * g t) := by
  rcases hf with ⟨C1, hC1, h1⟩; rcases hg with ⟨C2, hC2, h2⟩
  refine ⟨C1 * C2, mul_nonneg hC1 hC2, fun t ht => ?_⟩
  calc |f t * g t| = |f t| * |g t| := abs_mul _ _
    _ ≤ (C1 * (1 + t) ^ d1) * (C2 * (1 + t) ^ d2) :=
      mul_le_mul (h1 t ht) (h2 t ht) (abs_nonneg _) (mul_nonneg hC1 (by positivity))
    _ = (C1 * C2) * (1 + t) ^ (d1 + d2) := by rw [pow_add]; ring

private lemma polyBd_const_mul {d : ℕ} (c : ℝ) {f : ℝ → ℝ} (hf : PolyBd d f) :
    PolyBd d (fun t => c * f t) := by
  simpa using polyBd_mul (polyBd_const c) hf

private lemma polyBd_mul_const {d : ℕ} {f : ℝ → ℝ} (hf : PolyBd d f) (c : ℝ) :
    PolyBd d (fun t => f t * c) := by
  simpa using polyBd_mul hf (polyBd_const c)

private lemma polyBd_div_const {d : ℕ} {f : ℝ → ℝ} (hf : PolyBd d f) (c : ℝ) :
    PolyBd d (fun t => f t / c) := by
  simpa [div_eq_mul_inv] using polyBd_mul_const hf c⁻¹

private lemma polyBd_pow {d : ℕ} {f : ℝ → ℝ} (hf : PolyBd d f) :
    ∀ k : ℕ, PolyBd (d * k) (fun t => (f t) ^ k)
  | 0 => by simpa using polyBd_const 1
  | k + 1 => by
    have h := polyBd_mul (polyBd_pow hf k) hf
    simpa [Nat.mul_succ, pow_succ] using h

private lemma polyBd_linear (c : ℝ) : PolyBd 1 (fun t => c + t) :=
  polyBd_add (polyBd_mono (Nat.zero_le 1) (polyBd_const c)) polyBd_id

private lemma polyBd_parNum (a b β e : ℝ) : PolyBd 2 (fun t => parNum a b β e t) := by
  unfold parNum; dsimp only
  have h1 := polyBd_linear (b * (1 - e) / 2)
  have h2 := polyBd_linear (a * (1 + e) / 2)
  have h3 := polyBd_linear (a * (1 - e) / 2)
  have h4 := polyBd_linear (b * (1 + e) / 2)
  have hc1 : ∀ c : ℝ, PolyBd 1 (fun _ => c) := fun c => polyBd_mono (Nat.zero_le 1) (polyBd_const c)
  have hp00 : PolyBd 2 (fun t =>
      ((e + β * e ^ 2) * (b * (1 - e) / 2 + t) + b * (-e / 2)) *
      ((e + β * e ^ 2) * (a * (1 - e) / 2 + t) + a * (-e / 2)) * (a * b)) :=
    polyBd_mul_const (polyBd_mul (polyBd_add (polyBd_const_mul _ h1) (hc1 _))
      (polyBd_add (polyBd_const_mul _ h3) (hc1 _))) _
  have hp01 : PolyBd 2 (fun t =>
      ((e + β * e ^ 2) * (-e / 2) * (a * b) + b * (a * (1 + e) / 2 + t)) *
      (b * (a * (1 - e) / 2 + t) + (e - β * e ^ 2) * (-e / 2) * (a * b))) :=
    polyBd_mul (polyBd_add (hc1 _) (polyBd_const_mul _ h2))
      (polyBd_add (polyBd_const_mul _ h3) (hc1 _))
  have hp10 : PolyBd 2 (fun t =>
      (a * (b * (1 - e) / 2 + t) + (e - β * e ^ 2) * (-e / 2) * (a * b)) *
      ((e + β * e ^ 2) * (-e / 2) * (a * b) + a * (b * (1 + e) / 2 + t))) :=
    polyBd_mul (polyBd_add (polyBd_const_mul _ h1) (hc1 _))
      (polyBd_add (hc1 _) (polyBd_const_mul _ h4))
  have hp11 : PolyBd 2 (fun t =>
      (a * (-e / 2) + (e - β * e ^ 2) * (a * (1 + e) / 2 + t)) *
      (b * (-e / 2) + (e - β * e ^ 2) * (b * (1 + e) / 2 + t)) * (a * b)) :=
    polyBd_mul_const (polyBd_mul (polyBd_add (hc1 _) (polyBd_const_mul _ h2))
      (polyBd_add (hc1 _) (polyBd_const_mul _ h4))) _
  exact polyBd_const_mul 2 (polyBd_add (polyBd_add (polyBd_add hp00 hp01) hp10) hp11)

private lemma polyBd_parNumU (a b β u : ℝ) : PolyBd 2 (fun t => parNumU a b β u t) := by
  unfold parNumU
  have hc : ∀ c : ℝ, PolyBd 2 (fun _ => c) := fun c => polyBd_mono (Nat.zero_le 2) (polyBd_const c)
  have ht1 : ∀ c : ℝ, PolyBd 2 (fun t => c * t) := fun c =>
    polyBd_mono (by norm_num : 1 ≤ 2) (polyBd_const_mul c polyBd_id)
  have ht2 : ∀ c : ℝ, PolyBd 2 (fun t => c * t ^ 2) := fun c =>
    polyBd_const_mul c (polyBd_pow polyBd_id 2)
  exact polyBd_add (polyBd_add
    (polyBd_add (polyBd_add (polyBd_add (polyBd_add (ht2 _) (ht1 _)) (ht2 _)) (ht1 _)) (hc _))
    (polyBd_mul_const (polyBd_sub (polyBd_sub (polyBd_sub (ht2 _) (ht1 _)) (ht1 _)) (hc _)) u))
    (polyBd_mul_const (polyBd_add (polyBd_add (polyBd_add (polyBd_sub (polyBd_add (polyBd_sub (ht2 _) (ht1 _)) (ht1 _)) (ht1 _)) (ht1 _)) (hc _)) (hc _)) (u ^ 2))

private lemma polyBd_offDiffNum (a b β u : ℝ) : PolyBd 12 (fun t => offDiffNum a b β u t) := by
  unfold offDiffNum; dsimp only
  have hA := polyBd_linear (a / 2)
  have hB := polyBd_linear (b / 2)
  have hA2 : PolyBd 2 (fun t => (a / 2 + t) ^ 2 - a ^ 2 * u / 4) :=
    polyBd_sub (polyBd_pow hA 2) (polyBd_mono (Nat.zero_le 2) (polyBd_const _))
  have hB2 : PolyBd 2 (fun t => (b / 2 + t) ^ 2 - b ^ 2 * u / 4) :=
    polyBd_sub (polyBd_pow hB 2) (polyBd_mono (Nat.zero_le 2) (polyBd_const _))
  have hA3 : PolyBd 3 (fun t => (a / 2 + t) ^ 3) := polyBd_pow hA 3
  have hB3 : PolyBd 3 (fun t => (b / 2 + t) ^ 3) := polyBd_pow hB 3
  have hAB : PolyBd 2 (fun t => (a / 2 + t) * (b / 2 + t) - a * b * u / 2) :=
    polyBd_sub (polyBd_mul hA hB) (polyBd_mono (Nat.zero_le 2) (polyBd_const _))
  have hD : PolyBd 4 (fun t => ((a / 2 + t) * (b / 2 + t) - a * b * u / 2) ^ 2 -
      ((a - b) / 2) ^ 2 * u * t ^ 2) :=
    polyBd_sub (polyBd_pow hAB 2) (polyBd_mono (by norm_num) (polyBd_const_mul _ (polyBd_pow polyBd_id 2)))
  have ht1 : PolyBd 12 (fun t => parNumU a b β u t * ((a / 2 + t) ^ 2 - a ^ 2 * u / 4) *
      ((b / 2 + t) ^ 2 - b ^ 2 * u / 4) * (a / 2 + t) ^ 3 * (b / 2 + t) ^ 3) :=
    polyBd_mul (polyBd_mul (polyBd_mul (polyBd_mul (polyBd_parNumU a b β u) hA2) hB2) hA3) hB3
  have ht2 : PolyBd 12 (fun t => 2 * a ^ 2 * (((a / 2 + t) * (b / 2 + t) - a * b * u / 2) ^ 2 -
      ((a - b) / 2) ^ 2 * u * t ^ 2) * ((b / 2 + t) ^ 2 - b ^ 2 * u / 4) * (a / 2 + t) ^ 3 * (b / 2 + t) ^ 3) :=
    polyBd_mul (polyBd_mul (polyBd_mul (polyBd_const_mul _ hD) hB2) hA3) hB3
  have ht3 : PolyBd 12 (fun t => 2 * b ^ 2 * (((a / 2 + t) * (b / 2 + t) - a * b * u / 2) ^ 2 -
      ((a - b) / 2) ^ 2 * u * t ^ 2) * ((a / 2 + t) ^ 2 - a ^ 2 * u / 4) * (a / 2 + t) ^ 3 * (b / 2 + t) ^ 3) :=
    polyBd_mul (polyBd_mul (polyBd_mul (polyBd_const_mul _ hD) hA2) hA3) hB3
  have hmid : PolyBd 4 (fun t => a * (a / 2 + t) * (b / 2 + t) ^ 3 - a ^ 2 / 2 * (b / 2 + t) ^ 3 -
      b * (b / 2 + t) * (a / 2 + t) ^ 3 + b ^ 2 / 2 * (a / 2 + t) ^ 3) :=
    polyBd_add (polyBd_sub (polyBd_sub (polyBd_mul (polyBd_const_mul _ hA) hB3)
      (polyBd_mono (by norm_num) (polyBd_const_mul _ hB3)))
      (polyBd_mul (polyBd_const_mul _ hB) hA3))
      (polyBd_mono (by norm_num) (polyBd_const_mul _ hA3))
  have ht4 : PolyBd 12 (fun t => u * (4 * a * b / (a - b)) *
      (a * (a / 2 + t) * (b / 2 + t) ^ 3 - a ^ 2 / 2 * (b / 2 + t) ^ 3 -
        b * (b / 2 + t) * (a / 2 + t) ^ 3 + b ^ 2 / 2 * (a / 2 + t) ^ 3) *
      (((a / 2 + t) * (b / 2 + t) - a * b * u / 2) ^ 2 - ((a - b) / 2) ^ 2 * u * t ^ 2) *
      ((a / 2 + t) ^ 2 - a ^ 2 * u / 4) * ((b / 2 + t) ^ 2 - b ^ 2 * u / 4)) :=
    polyBd_mul (polyBd_mul (polyBd_mul (polyBd_const_mul _ hmid) hD) hA2) hB2
  exact polyBd_sub (polyBd_sub (polyBd_sub ht1 ht2) ht3) ht4

private lemma polyBd_c2 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (β : ℝ) :
    PolyBd 12 (fun t => R4_closed a b β t * ((a / 2 + t) ^ 7 * (b / 2 + t) ^ 7)) := by
  have hA := polyBd_linear (a / 2)
  have hB := polyBd_linear (b / 2)
  have hrew : ∀ t : ℝ, 0 ≤ t → R4_closed a b β t * ((a / 2 + t) ^ 7 * (b / 2 + t) ^ 7) =
      4 * a * b * (β - (a + b) ^ 2 / (a - b) ^ 2) ^ 2 * ((a / 2 + t) ^ 6 * (b / 2 + t) ^ 6) +
      ((8 * a ^ 2 * b * (a + b) / (a - b) ^ 2 * β -
        2 * a ^ 2 * b * (2 * a ^ 3 + 7 * a ^ 2 * b + 6 * a * b ^ 2 + b ^ 3) / (a - b) ^ 4) *
          ((a / 2 + t) ^ 5 * (b / 2 + t) ^ 7) +
       (-2 * a ^ 3 * b * (a ^ 3 + 2 * a ^ 2 * b - 4 * a * b ^ 2 + b ^ 3) / (a - b) ^ 4) *
          ((a / 2 + t) ^ 4 * (b / 2 + t) ^ 7) +
       (-(1 / 2 : ℝ) * a ^ 4 * b ^ 2 / (a - b) ^ 2) * ((a / 2 + t) ^ 3 * (b / 2 + t) ^ 7) +
       (-a ^ 5 * b / (a - b)) * ((a / 2 + t) ^ 2 * (b / 2 + t) ^ 7)) +
      ((8 * b ^ 2 * a * (b + a) / (b - a) ^ 2 * β -
        2 * b ^ 2 * a * (2 * b ^ 3 + 7 * b ^ 2 * a + 6 * b * a ^ 2 + a ^ 3) / (b - a) ^ 4) *
          ((a / 2 + t) ^ 7 * (b / 2 + t) ^ 5) +
       (-2 * b ^ 3 * a * (b ^ 3 + 2 * b ^ 2 * a - 4 * b * a ^ 2 + a ^ 3) / (b - a) ^ 4) *
          ((a / 2 + t) ^ 7 * (b / 2 + t) ^ 4) +
       (-(1 / 2 : ℝ) * b ^ 4 * a ^ 2 / (b - a) ^ 2) * ((a / 2 + t) ^ 7 * (b / 2 + t) ^ 3) +
       (-b ^ 5 * a / (b - a)) * ((a / 2 + t) ^ 7 * (b / 2 + t) ^ 2)) := by
    intro t ht
    have hApos : a / 2 + t ≠ 0 := by linarith
    have hBpos : b / 2 + t ≠ 0 := by linarith
    unfold R4_closed R4_half; dsimp only
    field_simp [hApos, hBpos]
  have hterm : ∀ (j k : ℕ), j + k ≤ 12 → PolyBd 12 (fun t => (a / 2 + t) ^ j * (b / 2 + t) ^ k) :=
    fun j k hjk => polyBd_mono (by omega : 1 * j + 1 * k ≤ 12) (polyBd_mul (polyBd_pow hA j) (polyBd_pow hB k))
  have hbd : PolyBd 12 (fun t =>
      4 * a * b * (β - (a + b) ^ 2 / (a - b) ^ 2) ^ 2 * ((a / 2 + t) ^ 6 * (b / 2 + t) ^ 6) +
      ((8 * a ^ 2 * b * (a + b) / (a - b) ^ 2 * β -
        2 * a ^ 2 * b * (2 * a ^ 3 + 7 * a ^ 2 * b + 6 * a * b ^ 2 + b ^ 3) / (a - b) ^ 4) *
          ((a / 2 + t) ^ 5 * (b / 2 + t) ^ 7) +
       (-2 * a ^ 3 * b * (a ^ 3 + 2 * a ^ 2 * b - 4 * a * b ^ 2 + b ^ 3) / (a - b) ^ 4) *
          ((a / 2 + t) ^ 4 * (b / 2 + t) ^ 7) +
       (-(1 / 2 : ℝ) * a ^ 4 * b ^ 2 / (a - b) ^ 2) * ((a / 2 + t) ^ 3 * (b / 2 + t) ^ 7) +
       (-a ^ 5 * b / (a - b)) * ((a / 2 + t) ^ 2 * (b / 2 + t) ^ 7)) +
      ((8 * b ^ 2 * a * (b + a) / (b - a) ^ 2 * β -
        2 * b ^ 2 * a * (2 * b ^ 3 + 7 * b ^ 2 * a + 6 * b * a ^ 2 + a ^ 3) / (b - a) ^ 4) *
          ((a / 2 + t) ^ 7 * (b / 2 + t) ^ 5) +
       (-2 * b ^ 3 * a * (b ^ 3 + 2 * b ^ 2 * a - 4 * b * a ^ 2 + a ^ 3) / (b - a) ^ 4) *
          ((a / 2 + t) ^ 7 * (b / 2 + t) ^ 4) +
       (-(1 / 2 : ℝ) * b ^ 4 * a ^ 2 / (b - a) ^ 2) * ((a / 2 + t) ^ 7 * (b / 2 + t) ^ 3) +
       (-b ^ 5 * a / (b - a)) * ((a / 2 + t) ^ 7 * (b / 2 + t) ^ 2))) :=
    polyBd_add (polyBd_add
      (polyBd_const_mul _ (hterm 6 6 (by norm_num)))
      (polyBd_add (polyBd_add (polyBd_add
        (polyBd_const_mul _ (hterm 5 7 (by norm_num)))
        (polyBd_const_mul _ (hterm 4 7 (by norm_num))))
        (polyBd_const_mul _ (hterm 3 7 (by norm_num))))
        (polyBd_const_mul _ (hterm 2 7 (by norm_num)))))
      (polyBd_add (polyBd_add (polyBd_add
        (polyBd_const_mul _ (hterm 7 5 (by norm_num)))
        (polyBd_const_mul _ (hterm 7 4 (by norm_num))))
        (polyBd_const_mul _ (hterm 7 3 (by norm_num))))
        (polyBd_const_mul _ (hterm 7 2 (by norm_num))))
  rcases hbd with ⟨C, hC, h⟩
  exact ⟨C, hC, fun t ht => by dsimp only; rw [hrew t ht]; exact h t ht⟩

set_option maxHeartbeats 800000 in
private lemma exists_offDiffQuot_bound {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (β : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t u : ℝ), 0 ≤ t → 0 ≤ u → u ≤ 1 / 4 →
      |offDiffQuot a b β u t| ≤ C * (1 + t) ^ 12 := by
  have hc2 := polyBd_c2 ha hb β
  have hp1 := polyBd_offDiffNum a b β 1
  have hpm := polyBd_offDiffNum a b β (-1)
  have hp2 := polyBd_offDiffNum a b β 2
  have hpm2 := polyBd_offDiffNum a b β (-2)
  have hc4 := polyBd_sub (polyBd_div_const (polyBd_add hp1 hpm) 2) hc2
  have hc5 := polyBd_div_const (polyBd_sub (polyBd_div_const (polyBd_sub hp2 hpm2) 16)
    (polyBd_div_const (polyBd_sub hp1 hpm) 2)) 3
  have hc3 := polyBd_sub (polyBd_div_const (polyBd_sub hp1 hpm) 2) hc5
  rcases hc2 with ⟨C2, hC2, h2⟩
  rcases hc3 with ⟨C3, hC3, h3⟩
  rcases hc4 with ⟨C4, hC4, h4⟩
  rcases hc5 with ⟨C5, hC5, h5⟩
  refine ⟨C2 + C3 + C4 + C5, by linarith, fun t u ht hu0 hu1 => ?_⟩
  unfold offDiffQuot; dsimp only
  have hu_le : |u| ≤ 1 := by rw [abs_of_nonneg hu0]; linarith
  have hu2_le : |u ^ 2| ≤ 1 := by rw [abs_of_nonneg (sq_nonneg u)]; nlinarith
  have hu3_le : |u ^ 3| ≤ 1 := by
    rw [abs_of_nonneg (pow_nonneg hu0 3)]
    calc u ^ 3 = u * u ^ 2 := by ring
      _ ≤ 1 * 1 := mul_le_mul (by linarith) (by nlinarith) (sq_nonneg u) zero_le_one
      _ = 1 := one_mul 1
  set v2 := R4_closed a b β t * ((a / 2 + t) ^ 7 * (b / 2 + t) ^ 7)
  set v5 := ((offDiffNum a b β 2 t - offDiffNum a b β (-2) t) / 16 -
    (offDiffNum a b β 1 t - offDiffNum a b β (-1) t) / 2) / 3
  set v3 := (offDiffNum a b β 1 t - offDiffNum a b β (-1) t) / 2 - v5
  set v4 := (offDiffNum a b β 1 t + offDiffNum a b β (-1) t) / 2 - v2
  calc |v2 + v3 * u + v4 * u ^ 2 + v5 * u ^ 3|
      ≤ |v2 + v3 * u + v4 * u ^ 2| + |v5 * u ^ 3| := abs_add_le _ _
    _ ≤ |v2 + v3 * u| + |v4 * u ^ 2| + |v5 * u ^ 3| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ |v2| + |v3 * u| + |v4 * u ^ 2| + |v5 * u ^ 3| := add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
    _ = |v2| + |v3| * |u| + |v4| * |u ^ 2| + |v5| * |u ^ 3| := by
        rw [abs_mul v3 u, abs_mul v4 (u ^ 2), abs_mul v5 (u ^ 3)]
    _ ≤ C2 * (1 + t) ^ 12 + C3 * (1 + t) ^ 12 * 1 + C4 * (1 + t) ^ 12 * 1 + C5 * (1 + t) ^ 12 * 1 := by
        have h3' := mul_le_mul (h3 t ht) hu_le (abs_nonneg _) (mul_nonneg hC3 (by positivity))
        have h4' := mul_le_mul (h4 t ht) hu2_le (abs_nonneg _) (mul_nonneg hC4 (by positivity))
        have h5' := mul_le_mul (h5 t ht) hu3_le (abs_nonneg _) (mul_nonneg hC5 (by positivity))
        linarith [h2 t ht]
    _ = (C2 + C3 + C4 + C5) * (1 + t) ^ 12 := by ring

private def offDiffDen (a b u t : ℝ) : ℝ :=
  let A := a / 2 + t
  let B := b / 2 + t
  let D1D2 := (A * B - a * b * u / 2) ^ 2 - ((a - b) / 2) ^ 2 * u * t ^ 2
  D1D2 * (A ^ 2 - a ^ 2 * u / 4) * (B ^ 2 - b ^ 2 * u / 4) * A ^ 3 * B ^ 3

private lemma offDiffDen_eq_parDet (a b ε t : ℝ) :
    offDiffDen a b (ε ^ 2) t =
      parDet1 a b ε t * parDet2 a b ε t *
        ((a / 2 + t) ^ 2 - a ^ 2 * ε ^ 2 / 4) *
        ((b / 2 + t) ^ 2 - b ^ 2 * ε ^ 2 / 4) *
        (a / 2 + t) ^ 3 * (b / 2 + t) ^ 3 := by
  unfold offDiffDen parDet1 parDet2; dsimp only; ring

private lemma parDet1_ge_const_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {ε t : ℝ} (hεlo : -(1 / 2 : ℝ) ≤ ε) (hεhi : ε ≤ 1 / 2) (ht : 0 ≤ t) :
    let m := min a b
    let c0 := min (1 / 8 * m ^ 2) (min (m / 4) 1)
    c0 * (1 + t) ^ 2 ≤ parDet1 a b ε t := by
  dsimp only
  set m := min a b
  set c0 := min (1 / 8 * m ^ 2) (min (m / 4) 1)
  have hm0 : 0 < m := lt_min ha hb
  have hma : m ≤ a := min_le_left a b
  have hmb : m ≤ b := min_le_right a b
  have hε2 : ε ^ 2 ≤ 1 / 4 := by nlinarith
  have hc0_1 : c0 ≤ 1 / 8 * m ^ 2 := min_le_left _ _
  have hc0_2 : c0 ≤ m / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hc0_3 : c0 ≤ 1 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hexp : parDet1 a b ε t =
      a * b * (1 - 2 * ε ^ 2) / 4 + ((a * (1 + ε) + b * (1 - ε)) / 2) * t + t ^ 2 := by
    unfold parDet1; ring
  rw [hexp]
  have hconst : c0 ≤ a * b * (1 - 2 * ε ^ 2) / 4 := by
    have hab : m ^ 2 ≤ a * b := by nlinarith
    nlinarith
  have hlin : 2 * c0 * t ≤ ((a * (1 + ε) + b * (1 - ε)) / 2) * t := by
    have hcoeff : 2 * c0 ≤ (a * (1 + ε) + b * (1 - ε)) / 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right hcoeff ht
  have hquad : c0 * t ^ 2 ≤ t ^ 2 := by nlinarith [sq_nonneg t]
  nlinarith

private lemma offDiffDen_ge_const_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ c : ℝ, 0 < c ∧ ∀ (ε t : ℝ), -(1 / 2 : ℝ) ≤ ε → ε ≤ 1 / 2 → 0 ≤ t →
      c * (1 + t) ^ 14 ≤ offDiffDen a b (ε ^ 2) t := by
  set m := min a b
  have hm0 : 0 < m := lt_min ha hb
  set c0 := min (1 / 8 * m ^ 2) (min (m / 4) 1)
  set c1 := min (m / 2) 1
  have hc0_pos : 0 < c0 := lt_min (by positivity) (lt_min (by positivity) one_pos)
  have hc1_pos : 0 < c1 := lt_min (by positivity) one_pos
  refine ⟨c0 ^ 4 * c1 ^ 6, by positivity, fun ε t hεlo hεhi ht => ?_⟩
  rw [offDiffDen_eq_parDet]
  have hd1 : c0 * (1 + t) ^ 2 ≤ parDet1 a b ε t := parDet1_ge_const_mul ha hb hεlo hεhi ht
  have hd2 : c0 * (1 + t) ^ 2 ≤ parDet2 a b ε t := by
    have heq : parDet2 a b ε t = parDet1 b a ε t := by unfold parDet1 parDet2; ring
    rw [heq]
    have hmin : min b a = m := min_comm b a
    have h := parDet1_ge_const_mul hb ha hεlo hεhi ht
    simpa only [hmin] using h
  have hA2 : c0 * (1 + t) ^ 2 ≤ (a / 2 + t) ^ 2 - a ^ 2 * ε ^ 2 / 4 := by
    have hε2 : ε ^ 2 ≤ 1 / 4 := by nlinarith
    have hma : m ≤ a := min_le_left a b
    have hc0_1 : c0 ≤ 1 / 8 * m ^ 2 := min_le_left _ _
    have hc0_2 : c0 ≤ m / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hc0_3 : c0 ≤ 1 := le_trans (min_le_right _ _) (min_le_right _ _)
    have hm2 : m ^ 2 ≤ a ^ 2 := by nlinarith
    have h1 : c0 ≤ a ^ 2 * (1 - ε ^ 2) / 4 := by nlinarith
    have h2 : 2 * c0 * t ≤ a * t := by nlinarith
    have h3 : c0 * t ^ 2 ≤ t ^ 2 := by nlinarith [sq_nonneg t]
    nlinarith
  have hB2 : c0 * (1 + t) ^ 2 ≤ (b / 2 + t) ^ 2 - b ^ 2 * ε ^ 2 / 4 := by
    have hε2 : ε ^ 2 ≤ 1 / 4 := by nlinarith
    have hmb : m ≤ b := min_le_right a b
    have hc0_1 : c0 ≤ 1 / 8 * m ^ 2 := min_le_left _ _
    have hc0_2 : c0 ≤ m / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hc0_3 : c0 ≤ 1 := le_trans (min_le_right _ _) (min_le_right _ _)
    have hm2 : m ^ 2 ≤ b ^ 2 := by nlinarith
    have h1 : c0 ≤ b ^ 2 * (1 - ε ^ 2) / 4 := by nlinarith
    have h2 : 2 * c0 * t ≤ b * t := by nlinarith
    have h3 : c0 * t ^ 2 ≤ t ^ 2 := by nlinarith [sq_nonneg t]
    nlinarith
  have hA : c1 * (1 + t) ≤ a / 2 + t := by
    have hma : m ≤ a := min_le_left a b
    have hc1_1 : c1 ≤ m / 2 := min_le_left _ _
    have hc1_2 : c1 ≤ 1 := min_le_right _ _
    nlinarith
  have hB : c1 * (1 + t) ≤ b / 2 + t := by
    have hmb : m ≤ b := min_le_right a b
    have hc1_1 : c1 ≤ m / 2 := min_le_left _ _
    have hc1_2 : c1 ≤ 1 := min_le_right _ _
    nlinarith
  have hA3 : (c1 * (1 + t)) ^ 3 ≤ (a / 2 + t) ^ 3 := pow_le_pow_left₀ (by positivity) hA 3
  have hB3 : (c1 * (1 + t)) ^ 3 ≤ (b / 2 + t) ^ 3 := pow_le_pow_left₀ (by positivity) hB 3
  have hp1 : (c0 * (1 + t) ^ 2) * (c0 * (1 + t) ^ 2) ≤ parDet1 a b ε t * parDet2 a b ε t :=
    mul_le_mul hd1 hd2 (by positivity) (le_trans (by positivity) hd1)
  have hp2 : ((c0 * (1 + t) ^ 2) * (c0 * (1 + t) ^ 2)) * (c0 * (1 + t) ^ 2) ≤
      (parDet1 a b ε t * parDet2 a b ε t) * ((a / 2 + t) ^ 2 - a ^ 2 * ε ^ 2 / 4) :=
    mul_le_mul hp1 hA2 (by positivity) (le_trans (by positivity) hp1)
  have hp3 : (((c0 * (1 + t) ^ 2) * (c0 * (1 + t) ^ 2)) * (c0 * (1 + t) ^ 2)) * (c0 * (1 + t) ^ 2) ≤
      ((parDet1 a b ε t * parDet2 a b ε t) * ((a / 2 + t) ^ 2 - a ^ 2 * ε ^ 2 / 4)) *
        ((b / 2 + t) ^ 2 - b ^ 2 * ε ^ 2 / 4) :=
    mul_le_mul hp2 hB2 (by positivity) (le_trans (by positivity) hp2)
  have hp4 : ((((c0 * (1 + t) ^ 2) * (c0 * (1 + t) ^ 2)) * (c0 * (1 + t) ^ 2)) * (c0 * (1 + t) ^ 2)) *
      (c1 * (1 + t)) ^ 3 ≤
      (((parDet1 a b ε t * parDet2 a b ε t) * ((a / 2 + t) ^ 2 - a ^ 2 * ε ^ 2 / 4)) *
        ((b / 2 + t) ^ 2 - b ^ 2 * ε ^ 2 / 4)) * (a / 2 + t) ^ 3 :=
    mul_le_mul hp3 hA3 (by positivity) (le_trans (by positivity) hp3)
  have hp5 := mul_le_mul hp4 hB3 (by positivity) (le_trans (by positivity) hp4)
  calc c0 ^ 4 * c1 ^ 6 * (1 + t) ^ 14
      = ((((c0 * (1 + t) ^ 2) * (c0 * (1 + t) ^ 2)) * (c0 * (1 + t) ^ 2)) * (c0 * (1 + t) ^ 2)) *
          (c1 * (1 + t)) ^ 3 * (c1 * (1 + t)) ^ 3 := by ring
    _ ≤ _ := hp5

private lemma continuousOn_offDiffQuot_t {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (β u : ℝ) :
    ContinuousOn (fun t : ℝ => offDiffQuot a b β u t) (Set.Ioi 0) := by
  have hA : ContinuousOn (fun t : ℝ => a / 2 + t) (Set.Ioi 0) := continuousOn_const.add continuousOn_id
  have hB : ContinuousOn (fun t : ℝ => b / 2 + t) (Set.Ioi 0) := continuousOn_const.add continuousOn_id
  have hAne : ∀ t ∈ Set.Ioi (0 : ℝ), a / 2 + t ≠ 0 := fun t ht => ne_of_gt (by linarith [Set.mem_Ioi.mp ht])
  have hBne : ∀ t ∈ Set.Ioi (0 : ℝ), b / 2 + t ≠ 0 := fun t ht => ne_of_gt (by linarith [Set.mem_Ioi.mp ht])
  have hR4h : ∀ (x y : ℝ) (hx : 0 < x), ContinuousOn (fun t : ℝ => R4_half x y β (x / 2 + t)) (Set.Ioi 0) := by
    intro x y hx
    have hX : ContinuousOn (fun t : ℝ => x / 2 + t) (Set.Ioi 0) := continuousOn_const.add continuousOn_id
    have hXne : ∀ t ∈ Set.Ioi (0 : ℝ), x / 2 + t ≠ 0 := fun t ht => ne_of_gt (by linarith [Set.mem_Ioi.mp ht])
    unfold R4_half
    exact (((continuousOn_const.mul ((hX.pow 2).inv₀ fun t ht => pow_ne_zero 2 (hXne t ht))).add
      (continuousOn_const.mul ((hX.pow 3).inv₀ fun t ht => pow_ne_zero 3 (hXne t ht)))).add
      (continuousOn_const.mul ((hX.pow 4).inv₀ fun t ht => pow_ne_zero 4 (hXne t ht)))).add
      (continuousOn_const.mul ((hX.pow 5).inv₀ fun t ht => pow_ne_zero 5 (hXne t ht)))
  have hR4 : ContinuousOn (fun t : ℝ => R4_closed a b β t) (Set.Ioi 0) := by
    unfold R4_closed
    exact ((continuousOn_const.mul ((hA.mul hB).inv₀ fun t ht => mul_ne_zero (hAne t ht) (hBne t ht))).add
      (hR4h a b ha)).add (hR4h b a hb)
  have hP : ∀ v : ℝ, ContinuousOn (fun t : ℝ => offDiffNum a b β v t) (Set.Ioi 0) := fun v => by
    have hpar : ContinuousOn (fun t : ℝ => parNumU a b β v t) (Set.Ioi 0) := by
      unfold parNumU
      exact (((((continuousOn_const.mul (continuousOn_id.pow 2)).add (continuousOn_const.mul continuousOn_id)).add
        (continuousOn_const.mul (continuousOn_id.pow 2))).add (continuousOn_const.mul continuousOn_id)).add
        continuousOn_const).add ((((continuousOn_const.mul (continuousOn_id.pow 2)).sub
          (continuousOn_const.mul continuousOn_id)).sub (continuousOn_const.mul continuousOn_id)).sub
          continuousOn_const |>.mul continuousOn_const) |>.add
        (((((((continuousOn_const.mul (continuousOn_id.pow 2)).sub (continuousOn_const.mul continuousOn_id)).add
          (continuousOn_const.mul continuousOn_id)).sub (continuousOn_const.mul continuousOn_id)).add
          (continuousOn_const.mul continuousOn_id)).add continuousOn_const).add continuousOn_const |>.mul continuousOn_const)
    have hD : ContinuousOn (fun t : ℝ => ((a / 2 + t) * (b / 2 + t) - a * b * v / 2) ^ 2 -
        ((a - b) / 2) ^ 2 * v * t ^ 2) (Set.Ioi 0) :=
      (((hA.mul hB).sub continuousOn_const).pow 2).sub (continuousOn_const.mul (continuousOn_id.pow 2))
    have hA2 : ContinuousOn (fun t : ℝ => (a / 2 + t) ^ 2 - a ^ 2 * v / 4) (Set.Ioi 0) :=
      (hA.pow 2).sub continuousOn_const
    have hB2 : ContinuousOn (fun t : ℝ => (b / 2 + t) ^ 2 - b ^ 2 * v / 4) (Set.Ioi 0) :=
      (hB.pow 2).sub continuousOn_const
    have hL : ContinuousOn (fun t : ℝ => a * (a / 2 + t) * (b / 2 + t) ^ 3 - a ^ 2 / 2 * (b / 2 + t) ^ 3 -
        b * (b / 2 + t) * (a / 2 + t) ^ 3 + b ^ 2 / 2 * (a / 2 + t) ^ 3) (Set.Ioi 0) :=
      ((((continuousOn_const.mul hA).mul (hB.pow 3)).sub (continuousOn_const.mul (hB.pow 3))).sub
        ((continuousOn_const.mul hB).mul (hA.pow 3))).add (continuousOn_const.mul (hA.pow 3))
    unfold offDiffNum; dsimp only
    exact (((((hpar.mul hA2).mul hB2).mul (hA.pow 3)).mul (hB.pow 3)).sub
      ((((continuousOn_const.mul hD).mul hB2).mul (hA.pow 3)).mul (hB.pow 3))).sub
      ((((continuousOn_const.mul hD).mul hA2).mul (hA.pow 3)).mul (hB.pow 3)) |>.sub
      ((((continuousOn_const.mul hL).mul hD).mul hA2).mul hB2)
  unfold offDiffQuot; dsimp only
  have hc2 : ContinuousOn (fun t : ℝ => R4_closed a b β t * ((a / 2 + t) ^ 7 * (b / 2 + t) ^ 7)) (Set.Ioi 0) :=
    hR4.mul ((hA.pow 7).mul (hB.pow 7))
  have hc5 : ContinuousOn (fun t : ℝ => ((offDiffNum a b β 2 t - offDiffNum a b β (-2) t) / 16 -
      (offDiffNum a b β 1 t - offDiffNum a b β (-1) t) / 2) / 3) (Set.Ioi 0) :=
    ((((hP 2).sub (hP (-2))).div_const 16).sub (((hP 1).sub (hP (-1))).div_const 2)).div_const 3
  have hc3 : ContinuousOn (fun t : ℝ => (offDiffNum a b β 1 t - offDiffNum a b β (-1) t) / 2 -
      ((offDiffNum a b β 2 t - offDiffNum a b β (-2) t) / 16 -
      (offDiffNum a b β 1 t - offDiffNum a b β (-1) t) / 2) / 3) (Set.Ioi 0) :=
    (((hP 1).sub (hP (-1))).div_const 2).sub hc5
  have hc4 : ContinuousOn (fun t : ℝ => (offDiffNum a b β 1 t + offDiffNum a b β (-1) t) / 2 -
      R4_closed a b β t * ((a / 2 + t) ^ 7 * (b / 2 + t) ^ 7)) (Set.Ioi 0) :=
    (((hP 1).add (hP (-1))).div_const 2).sub hc2
  exact ((hc2.add (hc3.mul continuousOn_const)).add (hc4.mul continuousOn_const)).add (hc5.mul continuousOn_const)

private lemma continuousOn_offDiffDen_t (a b u : ℝ) :
    ContinuousOn (fun t : ℝ => offDiffDen a b u t) (Set.Ioi 0) := by
  have hA : ContinuousOn (fun t : ℝ => a / 2 + t) (Set.Ioi 0) := continuousOn_const.add continuousOn_id
  have hB : ContinuousOn (fun t : ℝ => b / 2 + t) (Set.Ioi 0) := continuousOn_const.add continuousOn_id
  have hD : ContinuousOn (fun t : ℝ => ((a / 2 + t) * (b / 2 + t) - a * b * u / 2) ^ 2 -
      ((a - b) / 2) ^ 2 * u * t ^ 2) (Set.Ioi 0) :=
    (((hA.mul hB).sub continuousOn_const).pow 2).sub (continuousOn_const.mul (continuousOn_id.pow 2))
  unfold offDiffDen; dsimp only
  exact (((hD.mul ((hA.pow 2).sub continuousOn_const)).mul ((hB.pow 2).sub continuousOn_const)).mul
    (hA.pow 3)).mul (hB.pow 3)

set_option maxHeartbeats 800000 in
/-- **Fourth-order limit of the non-orthogonal environment block `J_Eoff_int`**:
`(J_Eoff_int p ε β - 4 * depolS p * psiFn (ε ^ 2)) / ε ^ 4 → cE_off_coeff p β` as `ε → 0⁺`. -/
theorem tendsto_JEoff_int_sub_4s_psiFn {p : ℝ} (hp0 : 0 < p) (hp34 : p < 3 / 4) (β : ℝ) :
    Tendsto (fun ε : ℝ => (J_Eoff_int p ε β - 4 * depolS p * psiFn (ε ^ 2)) / ε ^ 4)
      (𝓝[>] 0) (𝓝 (cE_off_coeff p β)) := by
  set a := depolA p
  set b := depolB p
  have ha : 0 < a := by unfold a depolA; linarith
  have hb : 0 < b := by unfold b depolB; linarith
  have hab : a ≠ b := by unfold a b depolA depolB; linarith
  obtain ⟨C, hC, hQbd⟩ := exists_offDiffQuot_bound ha hb β
  obtain ⟨cDen, hcDen, hDen⟩ := offDiffDen_ge_const_mul ha hb
  let F : ℝ → ℝ → ℝ := fun ε t => offDiffQuot a b β (ε ^ 2) t / offDiffDen a b (ε ^ 2) t
  let bound : ℝ → ℝ := fun t => (C / cDen) * ((1 + t) ^ 2)⁻¹
  have hbound_int : IntegrableOn bound (Set.Ioi 0) :=
    (integrableOn_Ioi_inv_pow (c := 1) one_pos 0).const_mul (C / cDen)
  have hF_meas : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (F ε) (volume.restrict (Set.Ioi 0)) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with ε hε
    have hq := continuousOn_offDiffQuot_t ha hb β (ε ^ 2)
    have hd := continuousOn_offDiffDen_t a b (ε ^ 2)
    have hcont : ContinuousOn (F ε) (Set.Ioi 0) :=
      hq.div hd fun t ht => ne_of_gt (lt_of_lt_of_le
        (mul_pos hcDen (pow_pos (by linarith [Set.mem_Ioi.mp ht]) 14))
        (hDen ε t (by linarith [hε.1]) hε.2.le (le_of_lt ht)))
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have hF_bd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)), ‖F ε t‖ ≤ bound t := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with ε hε
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := le_of_lt ht
    have hu0 : 0 ≤ ε ^ 2 := sq_nonneg ε
    have hu1 : ε ^ 2 ≤ 1 / 4 := by nlinarith [hε.1, hε.2]
    have hD_pos : 0 < offDiffDen a b (ε ^ 2) t :=
      lt_of_lt_of_le (by positivity) (hDen ε t (by linarith [hε.1]) hε.2.le ht0)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hD_pos]
    have h1 := hQbd t (ε ^ 2) ht0 hu0 hu1
    have h2 := hDen ε t (by linarith [hε.1]) hε.2.le ht0
    have h3 : C * (1 + t) ^ 12 / offDiffDen a b (ε ^ 2) t ≤
        C * (1 + t) ^ 12 / (cDen * (1 + t) ^ 14) := by
      rcases eq_or_lt_of_le hC with rfl | hCp
      · simp
      · exact div_le_div_of_nonneg_left (by positivity) (by positivity) h2
    calc |offDiffQuot a b β (ε ^ 2) t| / offDiffDen a b (ε ^ 2) t
        ≤ C * (1 + t) ^ 12 / offDiffDen a b (ε ^ 2) t := div_le_div_of_nonneg_right h1 hD_pos.le
      _ ≤ C * (1 + t) ^ 12 / (cDen * (1 + t) ^ 14) := h3
      _ = bound t := by
          unfold bound
          have h1t : (1 + t) ≠ 0 := by linarith
          field_simp [hcDen.ne', h1t]
  have hF_lim : ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)), Tendsto (fun ε => F ε t) (𝓝[>] 0) (𝓝 (R4_closed a b β t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hAt : 0 < a / 2 + t := by linarith [Set.mem_Ioi.mp ht]
    have hBt : 0 < b / 2 + t := by linarith [Set.mem_Ioi.mp ht]
    have hD0 : offDiffDen a b 0 t = (a / 2 + t) ^ 7 * (b / 2 + t) ^ 7 := by
      unfold offDiffDen; dsimp only; ring
    have hQ0 : offDiffQuot a b β 0 t = R4_closed a b β t * ((a / 2 + t) ^ 7 * (b / 2 + t) ^ 7) := by
      unfold offDiffQuot; dsimp only; ring
    have hval : F 0 t = R4_closed a b β t := by
      dsimp only [F]; rw [show (0 : ℝ) ^ 2 = 0 by norm_num, hQ0, hD0]
      exact mul_div_cancel_right₀ _ (by positivity)
    have hcont : ContinuousAt (fun ε => F ε t) 0 := by
      have hsq : ContinuousAt (fun ε : ℝ => ε ^ 2) 0 := continuousAt_id.pow 2
      have hnum : ContinuousAt (fun ε : ℝ => offDiffQuot a b β (ε ^ 2) t) 0 := by
        have hpoly : ∀ k2 k3 k4 k5 : ℝ,
            ContinuousAt (fun ε : ℝ => k2 + k3 * (ε ^ 2) + k4 * (ε ^ 2) ^ 2 + k5 * (ε ^ 2) ^ 3) 0 :=
          fun k2 k3 k4 k5 =>
            (((continuousAt_const.add (continuousAt_const.mul hsq)).add
              (continuousAt_const.mul (hsq.pow 2))).add (continuousAt_const.mul (hsq.pow 3)))
        let c2 := R4_closed a b β t * ((a / 2 + t) ^ 7 * (b / 2 + t) ^ 7)
        let p1 := offDiffNum a b β 1 t
        let pm := offDiffNum a b β (-1) t
        let p2 := offDiffNum a b β 2 t
        let pm2 := offDiffNum a b β (-2) t
        let c4 := (p1 + pm) / 2 - c2
        let c5 := ((p2 - pm2) / 16 - (p1 - pm) / 2) / 3
        let c3 := (p1 - pm) / 2 - c5
        have hEq : (fun ε : ℝ => offDiffQuot a b β (ε ^ 2) t) =
            fun ε : ℝ => c2 + c3 * (ε ^ 2) + c4 * (ε ^ 2) ^ 2 + c5 * (ε ^ 2) ^ 3 := by
          funext ε; unfold offDiffQuot; rfl
        rw [hEq]
        exact hpoly c2 c3 c4 c5
      have hden : ContinuousAt (fun ε : ℝ => offDiffDen a b (ε ^ 2) t) 0 := by
        have hD : ContinuousAt (fun ε : ℝ => ((a / 2 + t) * (b / 2 + t) - a * b * (ε ^ 2) / 2) ^ 2 -
            ((a - b) / 2) ^ 2 * (ε ^ 2) * t ^ 2) 0 :=
          ((continuousAt_const.sub ((continuousAt_const.mul hsq).div_const 2)).pow 2).sub
            ((continuousAt_const.mul hsq).mul continuousAt_const)
        have hEq : (fun ε : ℝ => offDiffDen a b (ε ^ 2) t) =
            fun ε : ℝ =>
              (((a / 2 + t) * (b / 2 + t) - a * b * (ε ^ 2) / 2) ^ 2 -
                ((a - b) / 2) ^ 2 * (ε ^ 2) * t ^ 2) *
              ((a / 2 + t) ^ 2 - a ^ 2 * (ε ^ 2) / 4) *
              ((b / 2 + t) ^ 2 - b ^ 2 * (ε ^ 2) / 4) *
              (a / 2 + t) ^ 3 * (b / 2 + t) ^ 3 := by
          funext ε; unfold offDiffDen; rfl
        rw [hEq]
        exact (((hD.mul (continuousAt_const.sub ((continuousAt_const.mul hsq).div_const 4))).mul
          (continuousAt_const.sub ((continuousAt_const.mul hsq).div_const 4))).mul
          continuousAt_const).mul continuousAt_const
      exact hnum.div hden (by rw [show (0 : ℝ) ^ 2 = 0 by norm_num, hD0]; positivity)
    rw [← hval]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hlim_int : Tendsto (fun ε => ∫ t in Set.Ioi (0 : ℝ), F ε t) (𝓝[>] 0)
      (𝓝 (∫ t in Set.Ioi (0 : ℝ), R4_closed a b β t)) :=
    MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound hF_meas hF_bd hbound_int hF_lim
  rw [integral_Ioi_R4_closed hp0 hp34 β] at hlim_int
  refine hlim_int.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with ε hε
  have hε0 : 0 < ε := hε.1
  have hε1 : ε < 1 := by linarith [hε.2]
  have hε_ne : ε ≠ 0 := hε0.ne'
  have hψa := psiFn_eq_integral_Ioi ha hε0.le hε1
  have hψb := psiFn_eq_integral_Ioi hb hε0.le hε1
  have hR2 := integral_Ioi_R2_closed ha hb hab
  have hIa : IntegrableOn (fun t : ℝ => 2 * a ^ 2 / ((a / 2 + t) ^ 2 - a ^ 2 * ε ^ 2 / 4)) (Set.Ioi 0) := by
    have hcongr : Set.EqOn (fun t : ℝ => 2 * a ^ 2 / ((a / 2 + t) ^ 2 - a ^ 2 * ε ^ 2 / 4))
        (fun t : ℝ => (2 * a ^ 2) * ((a * (1 + ε) / 2 + t) * (a * (1 - ε) / 2 + t))⁻¹) (Set.Ioi 0) :=
      fun t _ => by dsimp only; rw [div_eq_mul_inv]; congr 2; ring
    have ha1 : 0 < a * (1 + ε) / 2 := div_pos (mul_pos ha (by linarith)) two_pos
    have ha2 : 0 < a * (1 - ε) / 2 := div_pos (mul_pos ha (by linarith)) two_pos
    exact MeasureTheory.IntegrableOn.congr_fun
      ((integrableOn_Ioi_inv_mul ha1 ha2).const_mul (2 * a ^ 2)) hcongr.symm measurableSet_Ioi
  have hIb : IntegrableOn (fun t : ℝ => 2 * b ^ 2 / ((b / 2 + t) ^ 2 - b ^ 2 * ε ^ 2 / 4)) (Set.Ioi 0) := by
    have hcongr : Set.EqOn (fun t : ℝ => 2 * b ^ 2 / ((b / 2 + t) ^ 2 - b ^ 2 * ε ^ 2 / 4))
        (fun t : ℝ => (2 * b ^ 2) * ((b * (1 + ε) / 2 + t) * (b * (1 - ε) / 2 + t))⁻¹) (Set.Ioi 0) :=
      fun t _ => by dsimp only; rw [div_eq_mul_inv]; congr 2; ring
    have hb1 : 0 < b * (1 + ε) / 2 := div_pos (mul_pos hb (by linarith)) two_pos
    have hb2 : 0 < b * (1 - ε) / 2 := div_pos (mul_pos hb (by linarith)) two_pos
    exact MeasureTheory.IntegrableOn.congr_fun
      ((integrableOn_Ioi_inv_mul hb1 hb2).const_mul (2 * b ^ 2)) hcongr.symm measurableSet_Ioi
  have hIR2 : IntegrableOn (fun t : ℝ => ε ^ 2 * R2_closed a b t) (Set.Ioi 0) :=
    (integrableOn_Ioi_R2_closed ha hb).const_mul (ε ^ 2)
  have hIF : IntegrableOn (F ε) (Set.Ioi 0) := by
    have hm : AEStronglyMeasurable (F ε) (volume.restrict (Set.Ioi 0)) := by
      have hq := continuousOn_offDiffQuot_t ha hb β (ε ^ 2)
      have hd := continuousOn_offDiffDen_t a b (ε ^ 2)
      have hcont : ContinuousOn (F ε) (Set.Ioi 0) :=
        hq.div hd fun t ht => ne_of_gt (lt_of_lt_of_le
          (mul_pos hcDen (pow_pos (by linarith [Set.mem_Ioi.mp ht]) 14))
          (hDen ε t (by linarith) hε.2.le (le_of_lt ht)))
      exact hcont.aestronglyMeasurable measurableSet_Ioi
    refine hbound_int.mono' hm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := le_of_lt ht
    have hD_pos : 0 < offDiffDen a b (ε ^ 2) t :=
      lt_of_lt_of_le (mul_pos hcDen (pow_pos (by linarith) 14)) (hDen ε t (by linarith) hε.2.le ht0)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hD_pos]
    have h1 := hQbd t (ε ^ 2) ht0 (sq_nonneg ε) (by nlinarith [hε.1, hε.2])
    have h2 := hDen ε t (by linarith) hε.2.le ht0
    have h3 : C * (1 + t) ^ 12 / offDiffDen a b (ε ^ 2) t ≤ C * (1 + t) ^ 12 / (cDen * (1 + t) ^ 14) := by
      rcases eq_or_lt_of_le hC with rfl | hCp
      · simp
      · exact div_le_div_of_nonneg_left (by positivity) (by positivity) h2
    calc |offDiffQuot a b β (ε ^ 2) t| / offDiffDen a b (ε ^ 2) t
        ≤ C * (1 + t) ^ 12 / offDiffDen a b (ε ^ 2) t := div_le_div_of_nonneg_right h1 hD_pos.le
      _ ≤ C * (1 + t) ^ 12 / (cDen * (1 + t) ^ 14) := h3
      _ = bound t := by
          unfold bound; have h1t : (1 + t) ≠ 0 := by linarith
          field_simp [hcDen.ne', h1t]
  have hpt : Set.EqOn (fun t : ℝ => J_Eoff_integrand (depolA p) (depolB p) β ε t)
      (fun t : ℝ => 2 * a ^ 2 / ((a / 2 + t) ^ 2 - a ^ 2 * ε ^ 2 / 4) +
        2 * b ^ 2 / ((b / 2 + t) ^ 2 - b ^ 2 * ε ^ 2 / 4) +
        ε ^ 2 * R2_closed a b t + ε ^ 4 * F ε t) (Set.Ioi 0) := by
    intro t ht
    have ht0 : 0 ≤ t := le_of_lt ht
    have hApos : (a / 2 + t) ≠ 0 := ne_of_gt (by linarith [Set.mem_Ioi.mp ht])
    have hBpos : (b / 2 + t) ≠ 0 := ne_of_gt (by linarith [Set.mem_Ioi.mp ht])
    have hA2pos : (a / 2 + t) ^ 2 - a ^ 2 * ε ^ 2 / 4 ≠ 0 := by
      have : 0 < (a / 2 + t) ^ 2 - a ^ 2 * ε ^ 2 / 4 := by
        have h1 : (a / 2 + t) ^ 2 - a ^ 2 * ε ^ 2 / 4 = (a * (1 + ε) / 2 + t) * (a * (1 - ε) / 2 + t) := by ring
        rw [h1]; exact mul_pos (by nlinarith [Set.mem_Ioi.mp ht]) (by nlinarith [Set.mem_Ioi.mp ht])
      exact this.ne'
    have hB2pos : (b / 2 + t) ^ 2 - b ^ 2 * ε ^ 2 / 4 ≠ 0 := by
      have : 0 < (b / 2 + t) ^ 2 - b ^ 2 * ε ^ 2 / 4 := by
        have h1 : (b / 2 + t) ^ 2 - b ^ 2 * ε ^ 2 / 4 = (b * (1 + ε) / 2 + t) * (b * (1 - ε) / 2 + t) := by ring
        rw [h1]; exact mul_pos (by nlinarith [Set.mem_Ioi.mp ht]) (by nlinarith [Set.mem_Ioi.mp ht])
      exact this.ne'
    have hd1 : parDet1 a b ε t ≠ 0 := (parDet1_pos ha hb hε0.le hε.2.le ht0).ne'
    have hd2 : parDet2 a b ε t ≠ 0 := (parDet2_pos ha hb hε0.le hε.2.le ht0).ne'
    have hhe : a - b ≠ 0 := sub_ne_zero.mpr hab
    dsimp only [F]
    rw [show depolA p = a from rfl, show depolB p = b from rfl,
      J_Eoff_integrand_eq ha hb hε0.le hε.2.le ht0 β]
    have hquot : ε ^ 4 * offDiffQuot a b β (ε ^ 2) t = offDiffNum a b β (ε ^ 2) t := by
      rw [offDiffNum_eq_u_sq_mul_quot hab β (ε ^ 2) t hApos hBpos]; ring
    rw [show ε ^ 4 * (offDiffQuot a b β (ε ^ 2) t / offDiffDen a b (ε ^ 2) t) =
        offDiffNum a b β (ε ^ 2) t / offDiffDen a b (ε ^ 2) t by rw [← mul_div_assoc, hquot]]
    rw [parNum_eq_parNumU, offDiffDen_eq_parDet]
    unfold offDiffNum R2_closed; dsimp only
    have hDD : (parDet1 a b ε t * parDet2 a b ε t) =
        ((a / 2 + t) * (b / 2 + t) - a * b * ε ^ 2 / 2) ^ 2 - ((a - b) / 2) ^ 2 * ε ^ 2 * t ^ 2 := by
      unfold parDet1 parDet2; ring
    rw [← hDD]
    have hD_ne : parDet1 a b ε t * parDet2 a b ε t ≠ 0 := mul_ne_zero hd1 hd2
    have hfrac : ∀ (P D A2 B2 A B c : ℝ), D ≠ 0 → A2 ≠ 0 → B2 ≠ 0 → A ≠ 0 → B ≠ 0 →
        P / D =
          2 * a ^ 2 / A2 + 2 * b ^ 2 / B2 +
          ε ^ 2 * (c * (a * (A ^ 2)⁻¹ - a ^ 2 / 2 * (A ^ 3)⁻¹ -
            b * (B ^ 2)⁻¹ + b ^ 2 / 2 * (B ^ 3)⁻¹)) +
          (P * A2 * B2 * A ^ 3 * B ^ 3 - 2 * a ^ 2 * D * B2 * A ^ 3 * B ^ 3 -
            2 * b ^ 2 * D * A2 * A ^ 3 * B ^ 3 -
            ε ^ 2 * c *
              (a * A * B ^ 3 - (a ^ 2 / 2) * B ^ 3 - b * B * A ^ 3 + (b ^ 2 / 2) * A ^ 3) *
              D * A2 * B2) /
          (D * A2 * B2 * A ^ 3 * B ^ 3) := by
      intro P D A2 B2 A B c hD hA2 hB2 hA hB
      field_simp [hD, hA2, hB2, hA, hB]
      ring
    exact hfrac (parNumU a b β (ε ^ 2) t) (parDet1 a b ε t * parDet2 a b ε t)
      ((a / 2 + t) ^ 2 - a ^ 2 * ε ^ 2 / 4) ((b / 2 + t) ^ 2 - b ^ 2 * ε ^ 2 / 4)
      (a / 2 + t) (b / 2 + t) (4 * a * b / (a - b)) hD_ne hA2pos hB2pos hApos hBpos
  have hsum_int : J_Eoff_int p ε β =
      4 * a * psiFn (ε ^ 2) + 4 * b * psiFn (ε ^ 2) + ε ^ 4 * ∫ t in Set.Ioi (0 : ℝ), F ε t := by
    unfold J_Eoff_int
    rw [setIntegral_congr_fun measurableSet_Ioi hpt]
    have hIab : IntegrableOn (fun t : ℝ => 2 * a ^ 2 / ((a / 2 + t) ^ 2 - a ^ 2 * ε ^ 2 / 4) +
        2 * b ^ 2 / ((b / 2 + t) ^ 2 - b ^ 2 * ε ^ 2 / 4)) (Set.Ioi 0) := hIa.add hIb
    have hIabR : IntegrableOn (fun t : ℝ => 2 * a ^ 2 / ((a / 2 + t) ^ 2 - a ^ 2 * ε ^ 2 / 4) +
        2 * b ^ 2 / ((b / 2 + t) ^ 2 - b ^ 2 * ε ^ 2 / 4) + ε ^ 2 * R2_closed a b t) (Set.Ioi 0) :=
      hIab.add hIR2
    rw [MeasureTheory.integral_add hIabR (hIF.const_mul (ε ^ 4)),
      MeasureTheory.integral_add hIab hIR2,
      MeasureTheory.integral_add hIa hIb,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      ← hψa, ← hψb, hR2, mul_zero, add_zero]
  have hs_eq : a + b = depolS p := by unfold a b depolA depolB depolS; ring
  rw [hsum_int, ← hs_eq]
  have hε4_ne : ε ^ 4 ≠ 0 := pow_ne_zero 4 hε_ne
  field_simp [hε4_ne]; ring

/-! ### Section 3: Theorem 2(1)–(3) — Fourth-Order Limit, Strict Positivity, and Order Failure -/

/-- **Theorem 2, Part 1 (Exact fourth-order limit)**:
For `p ∈ (0, 3/4)` and any `β : ℝ`,
`ΔJ(ε, ε; β) / ε^4 → Q_2(p) β^2 + Q_1(p) β + Q_0(p)` as `ε → 0⁺`. -/
theorem thm_fourth_order_limit {p : ℝ} (hp0 : 0 < p) (hp34 : p < 3 / 4) (β : ℝ) :
    Tendsto (fun ε : ℝ => deltaJ p ε ε β / ε ^ 4)
      (𝓝[>] 0) (𝓝 (Q2 p * β ^ 2 + Q1 p * β + Q0 p)) := by
  have hB := tendsto_JB_closed_sub_four_psiFn hp34 β
  have hEo := tendsto_JEorth_closed_sub_8b_psiFn p β
  have hEoff := tendsto_JEoff_int_sub_4s_psiFn hp0 hp34 β
  have hcomb := (hB.sub hEo).sub hEoff
  rw [fourth_order_coeff_eq hp34 β] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with ε hε
  have hε0 : 0 < ε := hε.1
  have hε1 : ε < 1 / 2 := hε.2
  have hr_lt : Real.sqrt (ε ^ 2 + depolEta p ^ 2 * ε ^ 2) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    have hη1 : depolEta p ^ 2 ≤ 1 := by unfold depolEta; nlinarith
    nlinarith [sq_nonneg ε]
  have hJB := bkm_depolR_eq_JB_closed hp34 hε0 hr_lt β
  have hJE := bkm_depolCompR_eq_JEorth_add_JEoff hp0 hp34 hε0 hε1 β
  unfold deltaJ
  rw [hJB, hJE]
  have h4 : 8 * depolB p + 4 * depolS p = 4 := by unfold depolB depolS; ring
  have hε4 : ε ^ 4 ≠ 0 := pow_ne_zero 4 hε0.ne'
  field_simp [hε4]
  linear_combination (psiFn (ε ^ 2)) * h4

/-- **Theorem 2, Part 2 (Strict positivity of `ΔJ` whenever `Q_2(p) < 0` and `g(p) < 0`)**:
There exist `β : ℝ` and arbitrarily small `ε ∈ (0, 1/2)` such that
`bkmMetric (depolCompRApply p (sigmaEps ε ε)) (depolCompRApply p (X_Eps ε ε β)) <
 bkmMetric (depolRApply p (sigmaEps ε ε)) (depolRApply p (X_Eps ε ε β))`. -/
theorem thm_fourth_order_pos {p : ℝ} (hp0 : 0 < p) (hp34 : p < 3 / 4)
    (hQ2 : Q2 p < 0) (hg : discriminantG p < 0) :
    ∃ β : ℝ, ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧
      0 < deltaJ p ε ε β := by
  set β := -Q1 p / (2 * Q2 p)
  have hpos := (max_quadratic_pos_of_discriminant_neg hQ2 hg).2
  have hlim := thm_fourth_order_limit hp0 hp34 β
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < deltaJ p ε ε β / ε ^ 4 :=
    hlim.eventually (Ioi_mem_nhds hpos)
  have hev' := hev.and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))
  rcases hev'.exists with ⟨ε, hdiv, hε0, hε1⟩
  refine ⟨β, ε, hε0, hε1, ?_⟩
  have hε4 : 0 < ε ^ 4 := pow_pos hε0 4
  exact (div_pos_iff_of_pos_right hε4).mp hdiv

/-! ### Section 4: Exact 4-Kraus Complementary Degradation and Order Failure (Theorem 2, Part 3) -/

/-- Pauli XOR index on `Fin 4` (group law of `ℤ/2 × ℤ/2`). -/
private def pauliXor (i j : Fin 4) : Fin 4 :=
  match i.val, j.val with
  | 0, _ => j
  | _, 0 => i
  | 1, 1 => 0 | 1, 2 => 3 | 1, 3 => 2
  | 2, 1 => 3 | 2, 2 => 0 | 2, 3 => 1
  | 3, 1 => 2 | 3, 2 => 1 | 3, 3 => 0
  | _, _ => 0

/-- Phase `χ(i, j)` such that `P_i * P_j = χ(i, j) • P_{pauliXor i j}`. -/
private def pauliPhase (i j : Fin 4) : ℂ :=
  match i.val, j.val with
  | 0, _ => 1 | _, 0 => 1
  | 1, 1 => 1 | 1, 2 => Complex.I | 1, 3 => -Complex.I
  | 2, 1 => -Complex.I | 2, 2 => 1 | 2, 3 => Complex.I
  | 3, 1 => Complex.I | 3, 2 => -Complex.I | 3, 3 => 1
  | _, _ => 1

/-- Pauli matrix indexed by `Fin 4`: `0 ↦ I, 1 ↦ X, 2 ↦ Y, 3 ↦ Z`. -/
private def pauli4 : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => pauliI | 1 => pauliX | 2 => pauliY | 3 => pauliZ

private def dWeight (p : ℝ) (i : Fin 4) : ℝ :=
  if i = 0 then depolA p else depolB p

/-- Exact Kraus operators `M_i ∈ M_4(ℂ)` degrading `D_q^c` to `D_p^c` for `0 ≤ p ≤ q < 3/4`. -/
def degradCompKraus (p q : ℝ) (i : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  let r := (q - p) / (1 - 4 * p / 3)
  Matrix.of fun j k =>
    if pauliXor i j = k then
      ((Real.sqrt (dWeight r i * dWeight p j / dWeight q k) : ℝ) : ℂ) * pauliPhase i j
    else 0

set_option maxHeartbeats 400000 in
private lemma dWeight_conv {p q : ℝ} (hp34 : p < 3 / 4) (k : Fin 4) :
    let r := (q - p) / (1 - 4 * p / 3)
    ∑ i : Fin 4, ∑ j : Fin 4,
      (if pauliXor i j = k then dWeight r i * dWeight p j else 0) = dWeight q k := by
  dsimp only
  have hden : 3 - p * 4 ≠ 0 := by linarith
  fin_cases k <;>
    simp [Fin.sum_univ_four, pauliXor, dWeight, depolA, depolB] <;>
    field_simp [hden] <;> ring

/-- Trace preservation `∑_i M_iᴴ M_i = 1` for `degradCompKraus`. -/
lemma degradCompKraus_tp {p q : ℝ} (hp0 : 0 ≤ p) (hpq : p ≤ q) (hq0 : 0 < q) (hq34 : q < 3 / 4) :
    ∑ i : Fin 4, (degradCompKraus p q i)ᴴ * degradCompKraus p q i = 1 := by
  set r := (q - p) / (1 - 4 * p / 3)
  have hr0 : 0 ≤ r := div_nonneg (by linarith) (by linarith)
  have hr34 : r < 3 / 4 := by unfold r; rw [div_lt_iff₀ (by linarith)]; linarith
  have hw_r : ∀ i : Fin 4, 0 ≤ dWeight r i := fun i => by
    fin_cases i <;> simp [dWeight, depolA, depolB] <;> linarith
  have hw_p : ∀ j : Fin 4, 0 ≤ dWeight p j := fun j => by
    fin_cases j <;> simp [dWeight, depolA, depolB] <;> linarith
  have hw_q : ∀ k : Fin 4, 0 < dWeight q k := fun k => by
    fin_cases k <;> simp [dWeight, depolA, depolB] <;> linarith
  have hphase : ∀ i j : Fin 4, star (pauliPhase i j) * pauliPhase i j = 1 := fun i j => by
    fin_cases i <;> fin_cases j <;> simp [pauliPhase, Complex.star_def, Complex.I_sq]
  ext k l
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, degradCompKraus,
    Matrix.of_apply, Matrix.one_apply]
  by_cases hkl : k = l
  · subst hkl
    simp only [↓reduceIte]
    have hterm : ∀ i j : Fin 4,
        star (if pauliXor i j = k then
          ((Real.sqrt (dWeight r i * dWeight p j / dWeight q k) : ℝ) : ℂ) *
            pauliPhase i j else 0) *
        (if pauliXor i j = k then
          ((Real.sqrt (dWeight r i * dWeight p j / dWeight q k) : ℝ) : ℂ) *
            pauliPhase i j else 0) =
        (((if pauliXor i j = k then dWeight r i * dWeight p j else 0) /
          dWeight q k : ℝ) : ℂ) := fun i j => by
      by_cases h : pauliXor i j = k
      · simp only [h, ↓reduceIte, star_mul, Complex.star_def, Complex.conj_ofReal]
        have hnn : 0 ≤ dWeight r i * dWeight p j / dWeight q k :=
          div_nonneg (mul_nonneg (hw_r i) (hw_p j)) (hw_q k).le
        set sq : ℂ := ((Real.sqrt (dWeight r i * dWeight p j / dWeight q k) : ℝ) : ℂ)
        have hsq : sq * sq = ((dWeight r i * dWeight p j / dWeight q k : ℝ) : ℂ) := by
          dsimp only [sq]; rw [← Complex.ofReal_mul, Real.mul_self_sqrt hnn]
        have hre : (starRingEnd ℂ) (pauliPhase i j) * sq * (sq * pauliPhase i j) =
            (sq * sq) * (star (pauliPhase i j) * pauliPhase i j) := by
          simp only [Complex.star_def]; ring
        rw [hre, hsq, hphase i j, mul_one]
      · simp [h]
    refine (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hterm i j).trans ?_
    have hcast : (∑ i : Fin 4, ∑ j : Fin 4,
        (((if pauliXor i j = k then dWeight r i * dWeight p j else 0) / dWeight q k : ℝ) : ℂ)) =
        (((∑ i : Fin 4, ∑ j : Fin 4,
          (if pauliXor i j = k then dWeight r i * dWeight p j else 0)) / dWeight q k : ℝ) : ℂ) := by
      push_cast
      simp only [Finset.sum_div]
    rw [hcast, dWeight_conv (by linarith) k, div_self (hw_q k).ne', Complex.ofReal_one]
  · simp only [hkl, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases h : pauliXor i j = k
    · have h' : pauliXor i j ≠ l := by rw [h]; exact hkl
      rw [if_pos h, if_neg h', mul_zero]
    · rw [if_neg h, star_zero, zero_mul]

private lemma pauli4_mul_eq (i j : Fin 4) :
    pauli4 i * pauli4 j = pauliPhase i j • pauli4 (pauliXor i j) := by
  fin_cases i <;> fin_cases j <;>
    (ext a b; fin_cases a <;> fin_cases b <;>
      simp [pauli4, pauliXor, pauliPhase, pauliI, pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two,
        Complex.I_sq])

private lemma pauli4_hermitian (i : Fin 4) : (pauli4 i)ᴴ = pauli4 i := by
  fin_cases i <;>
    (ext a b; fin_cases a <;> fin_cases b <;>
      simp [pauli4, pauliI, pauliX, pauliY, pauliZ, Matrix.conjTranspose_apply])

private lemma depolKraus_eq_pauli4 (p : ℝ) (i : Fin 4) :
    depolKraus p i = ((Real.sqrt (dWeight p i) : ℝ) : ℂ) • pauli4 i := by
  fin_cases i <;> simp [depolKraus, dWeight, pauli4, depolA, depolB]

/-- Exact complementary degradation:
`∑_i (I₂ ⊗ M_i) (id_R ⊗ D_q^c)(M) (I₂ ⊗ M_i)ᴴ = (id_R ⊗ D_p^c)(M)` for `0 ≤ p ≤ q < 3/4`, `q > 0`. -/
lemma degradCompKraus_apply {p q : ℝ} (hp0 : 0 ≤ p) (hpq : p ≤ q) (hq0 : 0 < q) (hq34 : q < 3 / 4)
    (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    ∑ i : Fin 4, ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ degradCompKraus p q i) *
        depolCompRApply q M *
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ degradCompKraus p q i)ᴴ =
      depolCompRApply p M := by
  set r := (q - p) / (1 - 4 * p / 3)
  have hr0 : 0 ≤ r := div_nonneg (by linarith) (by linarith)
  have hr34 : r < 3 / 4 := by unfold r; rw [div_lt_iff₀ (by linarith)]; linarith
  have hw_r : ∀ i : Fin 4, 0 ≤ dWeight r i := fun i => by
    fin_cases i <;> simp [dWeight, depolA, depolB] <;> linarith
  have hw_p : ∀ j : Fin 4, 0 ≤ dWeight p j := fun j => by
    fin_cases j <;> simp [dWeight, depolA, depolB] <;> linarith
  have hw_q : ∀ k : Fin 4, 0 < dWeight q k := fun k => by
    fin_cases k <;> simp [dWeight, depolA, depolB] <;> linarith
  have hsum_r : ∑ i : Fin 4, dWeight r i = 1 := by
    simp [Fin.sum_univ_four, dWeight, depolA, depolB]; ring
  ext ⟨r1, j1⟩ ⟨r2, j2⟩
  -- Each `(I₂ ⊗ M_i)` acts only on the second index, picking `k1 = pauliXor i j1` and `k2 = pauliXor i j2`.
  have hmul : ∀ i : Fin 4,
      (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ degradCompKraus p q i) * depolCompRApply q M *
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ degradCompKraus p q i)ᴴ) (r1, j1) (r2, j2) =
      degradCompKraus p q i j1 (pauliXor i j1) *
        depolCompRApply q M (r1, pauliXor i j1) (r2, pauliXor i j2) *
        star (degradCompKraus p q i j2 (pauliXor i j2)) := fun i => by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply]
    rw [Finset.sum_eq_single (r2, pauliXor i j2)]
    · simp only [↓reduceIte, one_mul, star_mul, star_one, mul_one]
      rw [Finset.sum_eq_single (r1, pauliXor i j1)]
      · simp only [↓reduceIte, one_mul]
      · rintro ⟨r', k'⟩ _ hk'
        by_cases hr' : r1 = r'
        · subst hr'
          have hk : pauliXor i j1 ≠ k' := fun h => hk' (Prod.ext rfl h.symm)
          simp [degradCompKraus, hk]
        · simp [hr']
      · intro h; exact absurd (Finset.mem_univ _) h
    · rintro ⟨r', k'⟩ _ hk'
      by_cases hr' : r2 = r'
      · subst hr'
        have hk : pauliXor i j2 ≠ k' := fun h => hk' (Prod.ext rfl h.symm)
        simp [degradCompKraus, hk]
      · simp [hr']
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [Matrix.sum_apply]
  simp_rw [hmul]
  have hblock : ∀ i : Fin 4,
      degradCompKraus p q i j1 (pauliXor i j1) *
        depolCompRApply q M (r1, pauliXor i j1) (r2, pauliXor i j2) *
        star (degradCompKraus p q i j2 (pauliXor i j2)) =
      (dWeight r i : ℂ) * depolCompRApply p M (r1, j1) (r2, j2) := fun i => by
    set k1 := pauliXor i j1
    set k2 := pauliXor i j2
    have hcoeff :
        ((Real.sqrt (dWeight r i * dWeight p j1 / dWeight q k1) : ℝ) : ℂ) *
        ((Real.sqrt (dWeight q k1) : ℝ) : ℂ) *
        ((Real.sqrt (dWeight q k2) : ℝ) : ℂ) *
        ((Real.sqrt (dWeight r i * dWeight p j2 / dWeight q k2) : ℝ) : ℂ) =
        (dWeight r i : ℂ) *
        ((Real.sqrt (dWeight p j1) : ℝ) : ℂ) *
        ((Real.sqrt (dWeight p j2) : ℝ) : ℂ) := by
      have h1 : Real.sqrt (dWeight r i * dWeight p j1 / dWeight q k1) *
          Real.sqrt (dWeight q k1) =
          Real.sqrt (dWeight r i) * Real.sqrt (dWeight p j1) := by
        rw [← Real.sqrt_mul (div_nonneg (mul_nonneg (hw_r i) (hw_p j1)) (hw_q k1).le),
          div_mul_cancel₀ _ (hw_q k1).ne', Real.sqrt_mul (hw_r i)]
      have h2 : Real.sqrt (dWeight q k2) *
          Real.sqrt (dWeight r i * dWeight p j2 / dWeight q k2) =
          Real.sqrt (dWeight r i) * Real.sqrt (dWeight p j2) := by
        rw [mul_comm, ← Real.sqrt_mul (div_nonneg (mul_nonneg (hw_r i) (hw_p j2)) (hw_q k2).le),
          div_mul_cancel₀ _ (hw_q k2).ne', Real.sqrt_mul (hw_r i)]
      have h3 : Real.sqrt (dWeight r i) * Real.sqrt (dWeight r i) = dWeight r i :=
        Real.mul_self_sqrt (hw_r i)
      norm_cast
      calc _ = (Real.sqrt (dWeight r i * dWeight p j1 / dWeight q k1) * Real.sqrt (dWeight q k1)) *
            (Real.sqrt (dWeight q k2) * Real.sqrt (dWeight r i * dWeight p j2 / dWeight q k2)) := by ring
        _ = (Real.sqrt (dWeight r i) * Real.sqrt (dWeight p j1)) *
            (Real.sqrt (dWeight r i) * Real.sqrt (dWeight p j2)) := by rw [h1, h2]
        _ = (Real.sqrt (dWeight r i) * Real.sqrt (dWeight r i)) *
            Real.sqrt (dWeight p j1) * Real.sqrt (dWeight p j2) := by ring
        _ = _ := by rw [h3]
    let Mblk : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun a b => M (r1, a) (r2, b)
    have htr :
        (pauliPhase i j1 * star (pauliPhase i j2)) * (pauli4 k1 * Mblk * (pauli4 k2)ᴴ).trace =
          (pauli4 j1 * Mblk * (pauli4 j2)ᴴ).trace := by
      have h1 : pauliPhase i j1 • pauli4 k1 = pauli4 i * pauli4 j1 := (pauli4_mul_eq i j1).symm
      have h2 : star (pauliPhase i j2) • (pauli4 k2)ᴴ = (pauli4 j2)ᴴ * (pauli4 i)ᴴ := by
        have := congrArg Matrix.conjTranspose (pauli4_mul_eq i j2).symm
        simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul] using this
      have hsq : (pauli4 i)ᴴ * pauli4 i = 1 := by
        rw [pauli4_hermitian]
        have hmul_i := pauli4_mul_eq i i
        have hx : pauliXor i i = 0 := by fin_cases i <;> rfl
        have hp : pauliPhase i i = 1 := by fin_cases i <;> rfl
        rw [hx, hp, one_smul] at hmul_i
        rw [hmul_i]; ext a b; fin_cases a <;> fin_cases b <;> simp [pauli4, pauliI]
      calc (pauliPhase i j1 * star (pauliPhase i j2)) * (pauli4 k1 * Mblk * (pauli4 k2)ᴴ).trace
          = ((pauliPhase i j1 • pauli4 k1) * Mblk * (star (pauliPhase i j2) • (pauli4 k2)ᴴ)).trace := by
            simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; ring
        _ = ((pauli4 i * pauli4 j1) * Mblk * ((pauli4 j2)ᴴ * (pauli4 i)ᴴ)).trace := by rw [h1, h2]
        _ = (pauli4 i * (pauli4 j1 * Mblk * (pauli4 j2)ᴴ * (pauli4 i)ᴴ)).trace := by
            simp only [Matrix.mul_assoc]
        _ = ((pauli4 j1 * Mblk * (pauli4 j2)ᴴ * (pauli4 i)ᴴ) * pauli4 i).trace := Matrix.trace_mul_comm _ _
        _ = (pauli4 j1 * Mblk * (pauli4 j2)ᴴ * ((pauli4 i)ᴴ * pauli4 i)).trace := by
            simp only [Matrix.mul_assoc]
        _ = (pauli4 j1 * Mblk * (pauli4 j2)ᴴ).trace := by rw [hsq, Matrix.mul_one]
    have hcomp_eq : ∀ (x : ℝ) (e1 e2 : Fin 4),
        depolCompRApply x M (r1, e1) (r2, e2) =
          ((Real.sqrt (dWeight x e1) : ℝ) : ℂ) * ((Real.sqrt (dWeight x e2) : ℝ) : ℂ) *
            (pauli4 e1 * Mblk * (pauli4 e2)ᴴ).trace := fun x e1 e2 => by
      simp only [depolCompRApply, Matrix.of_apply, depolKraus_eq_pauli4, Matrix.trace, Matrix.diag,
        Matrix.mul_apply, Matrix.smul_apply, Matrix.conjTranspose_smul, Matrix.conjTranspose_apply,
        smul_eq_mul, Complex.star_def, map_mul, Complex.conj_ofReal, Mblk, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
    rw [hcomp_eq q k1 k2, hcomp_eq p j1 j2]
    have hd1 : degradCompKraus p q i j1 k1 =
        ((Real.sqrt (dWeight r i * dWeight p j1 / dWeight q k1) : ℝ) : ℂ) * pauliPhase i j1 := by
      simp [degradCompKraus, r, k1]
    have hd2 : star (degradCompKraus p q i j2 k2) =
        ((Real.sqrt (dWeight r i * dWeight p j2 / dWeight q k2) : ℝ) : ℂ) * star (pauliPhase i j2) := by
      simp [degradCompKraus, r, k2, star_mul, Complex.star_def, Complex.conj_ofReal, mul_comm]
    rw [hd1, hd2]
    calc (((Real.sqrt (dWeight r i * dWeight p j1 / dWeight q k1) : ℝ) : ℂ) * pauliPhase i j1) *
          (((Real.sqrt (dWeight q k1) : ℝ) : ℂ) * ((Real.sqrt (dWeight q k2) : ℝ) : ℂ) *
            (pauli4 k1 * Mblk * (pauli4 k2)ᴴ).trace) *
          (((Real.sqrt (dWeight r i * dWeight p j2 / dWeight q k2) : ℝ) : ℂ) * star (pauliPhase i j2))
        = (((Real.sqrt (dWeight r i * dWeight p j1 / dWeight q k1) : ℝ) : ℂ) *
            ((Real.sqrt (dWeight q k1) : ℝ) : ℂ) *
            ((Real.sqrt (dWeight q k2) : ℝ) : ℂ) *
            ((Real.sqrt (dWeight r i * dWeight p j2 / dWeight q k2) : ℝ) : ℂ)) *
          ((pauliPhase i j1 * star (pauliPhase i j2)) * (pauli4 k1 * Mblk * (pauli4 k2)ᴴ).trace) := by ring
      _ = _ := by rw [hcoeff, htr]; ring
  simp_rw [hblock, ← Finset.sum_mul, ← Complex.ofReal_sum, hsum_r, Complex.ofReal_one, one_mul]

/-- Auxiliary helper: `PosSemidef` of a `Finset` sum. -/
lemma posSemidef_finset_sum {I α : Type*} [Fintype I] [DecidableEq I] (s : Finset α)
    {f : α → Matrix I I ℂ} (hf : ∀ i ∈ s, (f i).PosSemidef) :
    (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- `depolCompRApply p` preserves positive semidefiniteness (via Stinespring `V * ρ * Vᴴ`). -/
lemma depolCompRApply_posSemidef (p : ℝ) {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hρ : ρ.PosSemidef) : (depolCompRApply p ρ).PosSemidef := by
  let S : Fin 2 → Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 2) ℂ := fun b =>
    Matrix.of fun ⟨r, e⟩ ⟨r', a⟩ => if r = r' then depolKraus p e b a else 0
  have hS_eq : depolCompRApply p ρ = ∑ b : Fin 2, S b * ρ * (S b)ᴴ := by
    ext ⟨r1, e1⟩ ⟨r2, e2⟩
    simp only [depolCompRApply, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, S, Fintype.sum_prod_type]
    have h1 : ∀ b : Fin 2,
        ∑ x : Fin 2, ∑ y : Fin 2,
          (∑ x' : Fin 2, ∑ y' : Fin 2, (if r1 = x' then depolKraus p e1 b y' else 0) * ρ (x', y') (x, y)) *
            star (if r2 = x then depolKraus p e2 b y else 0) =
        ∑ y : Fin 2, ∑ y' : Fin 2, depolKraus p e1 b y' * ρ (r1, y') (r2, y) * star (depolKraus p e2 b y) := by
      intro b
      rw [Finset.sum_eq_single r2]
      · simp only [↓reduceIte]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_eq_single r1]
        · simp only [↓reduceIte, Finset.sum_mul]
        · intro x' _ hx'; simp [Ne.symm hx']
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x _ hx; simp [Ne.symm hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [h1]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
  rw [hS_eq]
  exact posSemidef_finset_sum Finset.univ fun b _ => hρ.mul_mul_conjTranspose_same (S b)

/-- Kraus-sum representation of `depolRApply p` for `0 ≤ p ≤ 1`. -/
lemma depolRApply_eq_kraus_sum {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    depolRApply p M = ∑ i : Fin 4,
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ depolKraus p i) * M *
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ depolKraus p i)ᴴ := by
  have ha0 : 0 ≤ depolA p := by unfold depolA; linarith
  have hb0 : 0 ≤ depolB p := by unfold depolB; linarith
  have hsqA : (Real.sqrt (depolA p) : ℂ) ^ 2 = (depolA p : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt ha0]
  have hsqB : (Real.sqrt (depolB p) : ℂ) ^ 2 = (depolB p : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hb0]
  ext ⟨r1, b1⟩ ⟨r2, b2⟩
  fin_cases r1 <;> fin_cases b1 <;> fin_cases r2 <;> fin_cases b2 <;>
    simp [depolRApply, depolKraus, pauliI, pauliX, pauliY, pauliZ, Matrix.sum_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four, Complex.conj_ofReal,
      Complex.conj_I] <;>
    (try ring_nf) <;> (try simp [Complex.I_sq, hsqA, hsqB]) <;>
    (try (unfold depolA depolB depolEta; push_cast; ring))

/-- Kraus-sum trace preservation for `depolKraus p`. -/
private lemma depolKraus_tp {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ i : Fin 4, (depolKraus p i)ᴴ * depolKraus p i = 1 := by
  have ha0 : 0 ≤ depolA p := by unfold depolA; linarith
  have hb0 : 0 ≤ depolB p := by unfold depolB; linarith
  have hsqA : (Real.sqrt (depolA p) : ℂ) ^ 2 = (depolA p : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt ha0]
  have hsqB : (Real.sqrt (depolB p) : ℂ) ^ 2 = (depolB p : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hb0]
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [Fin.sum_univ_four, depolKraus, Matrix.mul_apply, Matrix.conjTranspose_apply,
      pauliI, pauliX, pauliY, pauliZ, Fin.sum_univ_two, Complex.conj_ofReal, Complex.conj_I] <;>
    (try ring_nf) <;> (try simp [Complex.I_sq, hsqA, hsqB]) <;>
    (try (unfold depolA depolB; push_cast; ring))

/-- Monotonicity of the two-qubit relative entropy difference along `0 ≤ p ≤ q < 3/4`:
`D(id ⊗ D_q(ρ) ‖ id ⊗ D_q(σ)) - D(id ⊗ D_q^c(ρ) ‖ id ⊗ D_q^c(σ)) ≤
 D(id ⊗ D_p(ρ) ‖ id ⊗ D_p(σ)) - D(id ⊗ D_p^c(ρ) ‖ id ⊗ D_p^c(σ))`. -/
theorem depolR_relEnt_mono {p q : ℝ} (hp0 : 0 ≤ p) (hpq : p ≤ q) (hq34 : q < 3 / 4)
    {ρ σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hsuppB : suppIncluded (depolRApply p ρ) (depolRApply p σ))
    (hsuppE : suppIncluded (depolCompRApply q ρ) (depolCompRApply q σ)) :
    qRelEnt (depolRApply q ρ) (depolRApply q σ) -
      qRelEnt (depolCompRApply q ρ) (depolCompRApply q σ) ≤
    qRelEnt (depolRApply p ρ) (depolRApply p σ) -
      qRelEnt (depolCompRApply p ρ) (depolCompRApply p σ) := by
  rcases eq_or_lt_of_le hpq with rfl | hlt
  · exact le_rfl
  have hq0 : 0 < q := lt_of_le_of_lt hp0 hlt
  set r := (q - p) / (1 - 4 * p / 3)
  have hr0 : 0 ≤ r := div_nonneg (by linarith) (by linarith)
  have hr1 : r ≤ 1 := by
    have : r < 3 / 4 := by rw [div_lt_iff₀ (by linarith)]; linarith
    linarith
  let KB : Fin 4 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    fun i => (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ depolKraus r i
  have hKB_tp : ∑ i : Fin 4, (KB i)ᴴ * KB i = 1 := by
    have hdep := depolKraus_tp hr0 hr1
    ext ⟨r1, b1⟩ ⟨r2, b2⟩
    have h1 : ∀ i : Fin 4, ((KB i)ᴴ * KB i) (r1, b1) (r2, b2) =
        (1 : Matrix (Fin 2) (Fin 2) ℂ) r1 r2 * ((depolKraus r i)ᴴ * depolKraus r i) b1 b2 := fun i => by
      have hmul : (KB i)ᴴ * KB i = (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ ((depolKraus r i)ᴴ * depolKraus r i) := by
        dsimp only [KB]
        rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
      rw [hmul, Matrix.kroneckerMap_apply]
    simp only [Matrix.sum_apply, h1, ← Finset.mul_sum]
    have hdep' := congrFun (congrFun hdep b1) b2
    simp only [Matrix.sum_apply] at hdep'
    rw [hdep']
    by_cases hr : r1 = r2 <;> by_cases hb : b1 = b2 <;> simp [Matrix.one_apply, Prod.ext_iff, hr, hb]
  have hKB_apply : ∀ M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      ∑ i : Fin 4, KB i * depolRApply p M * (KB i)ᴴ = depolRApply q M := fun M => by
    rw [← depolRApply_eq_kraus_sum hr0 hr1 (depolRApply p M)]
    have hden1 : 1 - 4 * p / 3 ≠ 0 := by linarith
    have hr_eq : r * (1 - 4 * p / 3) = q - p := div_mul_cancel₀ (q - p) hden1
    have h1 : depolEta r * depolEta p = depolEta q := by
      unfold depolEta; linear_combination -(4 / 3 : ℝ) * hr_eq
    have h2 : depolEta r * (2 * p / 3) + (2 * r / 3) * (depolEta p + 2 * (2 * p / 3)) = 2 * q / 3 := by
      unfold depolEta; linear_combination (2 / 3 : ℝ) * hr_eq
    ext ⟨r1, b1⟩ ⟨r2, b2⟩
    fin_cases b1 <;> fin_cases b2 <;>
      simp [depolRApply]
    · have h1C := congrArg (fun x : ℝ => (x : ℂ)) h1
      have h2C := congrArg (fun x : ℝ => (x : ℂ)) h2
      push_cast at h1C h2C
      linear_combination M (r1, 0) (r2, 0) * h1C + (M (r1, 0) (r2, 0) + M (r1, 1) (r2, 1)) * h2C
    · have h1C := congrArg (fun x : ℝ => (x : ℂ)) h1
      push_cast at h1C
      linear_combination M (r1, 0) (r2, 1) * h1C
    · have h1C := congrArg (fun x : ℝ => (x : ℂ)) h1
      push_cast at h1C
      linear_combination M (r1, 1) (r2, 0) * h1C
    · have h1C := congrArg (fun x : ℝ => (x : ℂ)) h1
      have h2C := congrArg (fun x : ℝ => (x : ℂ)) h2
      push_cast at h1C h2C
      linear_combination M (r1, 1) (r2, 1) * h1C + (M (r1, 0) (r2, 0) + M (r1, 1) (r2, 1)) * h2C
  have hB_psd_ρ : (depolRApply p ρ).PosSemidef := by
    rw [depolRApply_eq_kraus_sum hp0 (by linarith)]
    exact posSemidef_finset_sum Finset.univ fun i _ => hρ.mul_mul_conjTranspose_same _
  have hB_psd_σ : (depolRApply p σ).PosSemidef := by
    rw [depolRApply_eq_kraus_sum hp0 (by linarith)]
    exact posSemidef_finset_sum Finset.univ fun i _ => hσ.mul_mul_conjTranspose_same _
  have hB_dpi : qRelEnt (depolRApply q ρ) (depolRApply q σ) ≤
      qRelEnt (depolRApply p ρ) (depolRApply p σ) := by
    rw [← hKB_apply ρ, ← hKB_apply σ]
    exact qRelEnt_kraus_le (by norm_num : 0 < 4) KB hKB_tp hB_psd_ρ hB_psd_σ hsuppB
  let KE : Fin 4 → Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ :=
    fun i => (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ degradCompKraus p q i
  have hKE_tp : ∑ i : Fin 4, (KE i)ᴴ * KE i = 1 := by
    have hdeg := degradCompKraus_tp hp0 hpq hq0 hq34
    ext ⟨r1, e1⟩ ⟨r2, e2⟩
    have h1 : ∀ i : Fin 4, ((KE i)ᴴ * KE i) (r1, e1) (r2, e2) =
        (1 : Matrix (Fin 2) (Fin 2) ℂ) r1 r2 * ((degradCompKraus p q i)ᴴ * degradCompKraus p q i) e1 e2 := fun i => by
      have hmul : (KE i)ᴴ * KE i = (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ ((degradCompKraus p q i)ᴴ * degradCompKraus p q i) := by
        dsimp only [KE]
        rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
      rw [hmul, Matrix.kroneckerMap_apply]
    simp only [Matrix.sum_apply, h1, ← Finset.mul_sum]
    have hdeg' := congrFun (congrFun hdeg e1) e2
    simp only [Matrix.sum_apply] at hdeg'
    rw [hdeg']
    by_cases hr : r1 = r2 <;> by_cases he : e1 = e2 <;> simp [Matrix.one_apply, Prod.ext_iff, hr, he]
  have hE_psd_ρ : (depolCompRApply q ρ).PosSemidef := depolCompRApply_posSemidef q hρ
  have hE_psd_σ : (depolCompRApply q σ).PosSemidef := depolCompRApply_posSemidef q hσ
  have hE_dpi : qRelEnt (depolCompRApply p ρ) (depolCompRApply p σ) ≤
      qRelEnt (depolCompRApply q ρ) (depolCompRApply q σ) := by
    rw [← degradCompKraus_apply hp0 hpq hq0 hq34 ρ, ← degradCompKraus_apply hp0 hpq hq0 hq34 σ]
    exact qRelEnt_kraus_le (by norm_num : 0 < 4) KE hKE_tp hE_psd_ρ hE_psd_σ hsuppE
  linarith

/-- Positive quadratic-form lower bound for any strictly positive matrix on a nonempty index type. -/
private lemma exists_quad_lower_bound {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {σ : Matrix I I ℂ} (hσ : IsStrictlyPos σ) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : I → ℂ, c * ∑ i : I, ‖v i‖ ^ 2 ≤ (star v ⬝ᵥ σ.mulVec v).re := by
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty hσ.isHermitian.eigenvalues
  have hm_pos : 0 < m := by
    rw [Finset.lt_inf'_iff]
    intro i _; exact hσ.eigenvalues_pos i
  have hm_le : ∀ k : I, m ≤ hσ.isHermitian.eigenvalues k := fun k =>
    Finset.inf'_le _ (Finset.mem_univ k)
  refine ⟨m, hm_pos, fun v => ?_⟩
  by_cases hv : v = 0
  · subst hv; simp
  · have hnorm_pos : 0 < ∑ i : I, ‖v i‖ ^ 2 := by
      have ⟨i0, hi0⟩ := Function.ne_iff.mp hv
      exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hi0) 2)
        (Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i0))
    set r : ℝ := Real.sqrt (∑ i : I, ‖v i‖ ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hnorm_pos
    let u : I → ℂ := fun i => ((r⁻¹ : ℝ) : ℂ) * v i
    have hu_norm : (star u ⬝ᵥ u).re = 1 := by
      have h1 : (star u ⬝ᵥ u).re = r⁻¹ ^ 2 * ∑ i : I, ‖v i‖ ^ 2 := by
        simp only [dotProduct, u, Pi.star_apply, star_mul', Complex.star_def, Complex.conj_ofReal,
          Complex.re_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hm : ((r⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) (v i) * (((r⁻¹ : ℝ) : ℂ) * v i) =
            ((r⁻¹ ^ 2 : ℝ) : ℂ) * (v i * (starRingEnd ℂ) (v i)) := by push_cast; ring
        rw [hm, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      rw [h1, inv_pow, Real.sq_sqrt hnorm_pos.le, inv_mul_cancel₀ hnorm_pos.ne']
    have hq_u := isStrictlyPos_quad_lower_bound hσ hm_le u hu_norm
    have hq_scale : (star u ⬝ᵥ σ.mulVec u).re = r⁻¹ ^ 2 * (star v ⬝ᵥ σ.mulVec v).re := by
      have hmul : σ.mulVec u = ((r⁻¹ : ℝ) : ℂ) • σ.mulVec v := by
        ext i; simp only [Matrix.mulVec, dotProduct, u, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hstar : star u = ((r⁻¹ : ℝ) : ℂ) • star v := by
        ext i; simp [u, Complex.star_def, Complex.conj_ofReal]
      rw [hstar, hmul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
        ← Complex.ofReal_mul, Complex.re_ofReal_mul, sq]
    rw [hq_scale] at hq_u
    have hmul := mul_le_mul_of_nonneg_left hq_u (le_of_lt hnorm_pos)
    have hcancel : (∑ i : I, ‖v i‖ ^ 2) * (r⁻¹ ^ 2 * (star v ⬝ᵥ σ.mulVec v).re) = (star v ⬝ᵥ σ.mulVec v).re := by
      rw [inv_pow, Real.sq_sqrt hnorm_pos.le, ← mul_assoc, mul_inv_cancel₀ hnorm_pos.ne', one_mul]
    linarith

/-- For `σ ≻ 0` and Hermitian `X`, `σ + t • X ≻ 0` for all sufficiently small `t ∈ ℝ`. -/
lemma eventually_isStrictlyPos_add_smul {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {σ X : Matrix I I ℂ} (hσ : IsStrictlyPos σ) (hXH : X.IsHermitian) :
    ∀ᶠ t : ℝ in 𝓝 0, IsStrictlyPos (σ + (t : ℂ) • X) := by
  obtain ⟨c, hc_pos, hc_ge⟩ := exists_quad_lower_bound hσ
  set M : ℝ := ∑ i : I, ∑ j : I, ‖X i j‖
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hX_bd : ∀ v : I → ℂ, |(star v ⬝ᵥ X.mulVec v).re| ≤ M * ∑ i : I, ‖v i‖ ^ 2 := fun v => by
    have h1 : |(star v ⬝ᵥ X.mulVec v).re| ≤ ‖star v ⬝ᵥ X.mulVec v‖ := Complex.abs_re_le_norm _
    have h2 : ‖star v ⬝ᵥ X.mulVec v‖ ≤ ∑ i : I, ∑ j : I, ‖X i j‖ * (‖v i‖ * ‖v j‖) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun j _ => ?_))
      rw [norm_mul, norm_mul, norm_star]; linarith
    have h3 : ∑ i : I, ∑ j : I, ‖X i j‖ * (‖v i‖ * ‖v j‖) ≤ M * ∑ i : I, ‖v i‖ ^ 2 := by
      have hterm : ∀ i j : I, ‖v i‖ * ‖v j‖ ≤ ∑ k : I, ‖v k‖ ^ 2 := fun i j => by
        have hsq : 2 * (‖v i‖ * ‖v j‖) ≤ ‖v i‖ ^ 2 + ‖v j‖ ^ 2 := by nlinarith [sq_nonneg (‖v i‖ - ‖v j‖)]
        have hi : ‖v i‖ ^ 2 ≤ ∑ k : I, ‖v k‖ ^ 2 :=
          Finset.single_le_sum (f := fun k => ‖v k‖ ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ i)
        have hj : ‖v j‖ ^ 2 ≤ ∑ k : I, ‖v k‖ ^ 2 :=
          Finset.single_le_sum (f := fun k => ‖v k‖ ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ j)
        linarith
      calc ∑ i : I, ∑ j : I, ‖X i j‖ * (‖v i‖ * ‖v j‖)
          ≤ ∑ i : I, ∑ j : I, ‖X i j‖ * (∑ k : I, ‖v k‖ ^ 2) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (hterm i j) (norm_nonneg _)
        _ = M * ∑ k : I, ‖v k‖ ^ 2 := by
            simp only [M, Finset.sum_mul]
    exact h1.trans (h2.trans h3)
  set δ : ℝ := c / (2 * (M + 1))
  have hδ_pos : 0 < δ := div_pos hc_pos (by linarith)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_pos] with t ht
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
  have hH : (σ + (t : ℂ) • X).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Complex.star_def, Complex.conj_ofReal, hσ.isHermitian.eq, hXH.eq]
  have hq_ge : ∀ v : I → ℂ, (c / 2) * ∑ i : I, ‖v i‖ ^ 2 ≤ (star v ⬝ᵥ (σ + (t : ℂ) • X).mulVec v).re := by
    intro v
    rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      Complex.add_re, Complex.re_ofReal_mul]
    have h1 := hc_ge v
    have h2 : -(M * ∑ i : I, ‖v i‖ ^ 2) ≤ (star v ⬝ᵥ X.mulVec v).re ∧
        (star v ⬝ᵥ X.mulVec v).re ≤ M * ∑ i : I, ‖v i‖ ^ 2 := abs_le.mp (hX_bd v)
    have h3 : |t| * M ≤ c / 2 := by
      have hlt : |t| * (M + 1) < c / 2 := by
        have := (lt_div_iff₀ (show (0 : ℝ) < 2 * (M + 1) by linarith)).mp ht
        linarith
      nlinarith [abs_nonneg t]
    have h4 : -((c / 2) * ∑ i : I, ‖v i‖ ^ 2) ≤ t * (star v ⬝ᵥ X.mulVec v).re := by
      have habs : |t * (star v ⬝ᵥ X.mulVec v).re| ≤ (c / 2) * ∑ i : I, ‖v i‖ ^ 2 := by
        rw [abs_mul]
        calc |t| * |(star v ⬝ᵥ X.mulVec v).re|
            ≤ |t| * (M * ∑ i : I, ‖v i‖ ^ 2) := mul_le_mul_of_nonneg_left (hX_bd v) (abs_nonneg t)
          _ = (|t| * M) * ∑ i : I, ‖v i‖ ^ 2 := by ring
          _ ≤ (c / 2) * ∑ i : I, ‖v i‖ ^ 2 :=
            mul_le_mul_of_nonneg_right h3 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      exact (abs_le.mp habs).1
    linarith
  have hpsd : (σ + (t : ℂ) • X).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hH, fun v => ?_⟩
    rw [Complex.le_def]
    refine ⟨by rw [Complex.zero_re]; exact le_trans (mul_nonneg (by linarith)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (hq_ge v), ?_⟩
    rw [Complex.zero_im]
    have hst : star (star v ⬝ᵥ (σ + (t : ℂ) • X).mulVec v) = star v ⬝ᵥ (σ + (t : ℂ) • X).mulVec v := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hij : star ((σ + (t : ℂ) • X) j i) = (σ + (t : ℂ) • X) i j := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH.eq i) j
      rw [hij]; ring
    have him := congrArg Complex.im hst
    simp only [Complex.star_def, Complex.conj_im] at him
    linarith
  refine isStrictlyPos_of_posSemidef_quad_pos hpsd fun v hv => ?_
  have ⟨i0, hi0⟩ : ∃ i0 : I, v i0 ≠ 0 := Function.ne_iff.mp hv
  have hsum_pos : 0 < ∑ i : I, ‖v i‖ ^ 2 :=
    lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hi0) 2)
      (Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i0))
  exact lt_of_lt_of_le (mul_pos (by linarith) hsum_pos) (hq_ge v)

/-- Second-order expansion of natural-log relative entropy `D(σ + t X ‖ σ) / t² → (1/2) J_BKM(X ‖ σ)`. -/
lemma tendsto_relEntNat_div_sq {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {σ X : Matrix I I ℂ} (hσ : IsStrictlyPos σ) (hσtr : σ.trace = 1)
    (hXH : X.IsHermitian) (hXtr : X.trace = 0) :
    Tendsto (fun t : ℝ => relEntNat (σ + (t : ℂ) • X) σ / t ^ 2)
      (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) * bkmMetric X σ)) := by
  obtain ⟨t0, ht0_pos, ht0_sp⟩ : ∃ t0 : ℝ, 0 < t0 ∧ IsStrictlyPos (σ + (t0 : ℂ) • X) := by
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, IsStrictlyPos (σ + (t : ℂ) • X) :=
      (eventually_isStrictlyPos_add_smul hσ hXH).filter_mono nhdsWithin_le_nhds
    rcases (hev.and self_mem_nhdsWithin).exists with ⟨t0, hsp, ht0⟩
    exact ⟨t0, ht0, hsp⟩
  let ρ0 : Matrix I I ℂ := σ + (t0 : ℂ) • X
  have hcont : ContinuousOn (fun u : ℝ => bkmMetric X (((1 - u : ℝ) : ℂ) • σ + (u : ℂ) • ρ0))
      (Set.Icc 0 1) :=
    bkmMetric_continuousOn_segment ht0_sp hσ hXH
  have hseg : ∀ u : ℝ, ((1 - u : ℝ) : ℂ) • σ + (u : ℂ) • ρ0 = σ + ((u * t0 : ℝ) : ℂ) • X := fun u => by
    dsimp only [ρ0]; rw [smul_add, smul_smul, ← add_assoc, ← add_smul, ← Complex.ofReal_add]
    simp only [sub_add_cancel, Complex.ofReal_one, one_smul, Complex.ofReal_mul]
  rw [Metric.tendsto_nhds]
  intro η hη
  have hcont0 := hcont.continuousWithinAt (Set.left_mem_Icc.mpr zero_le_one)
  rw [Metric.continuousWithinAt_iff] at hcont0
  obtain ⟨δ, hδ_pos, hδ⟩ := hcont0 η hη
  filter_upwards [Ioo_mem_nhdsGT (lt_min ht0_pos (mul_pos hδ_pos ht0_pos))] with t ht
  have ht_pos : 0 < t := ht.1
  have ht_lt_t0 : t < t0 := lt_of_lt_of_le ht.2 (min_le_left _ _)
  have ht_lt_δt0 : t < δ * t0 := lt_of_lt_of_le ht.2 (min_le_right _ _)
  have hu_le : t / t0 ≤ 1 := (div_le_one ht0_pos).mpr ht_lt_t0.le
  have hρt_sp : IsStrictlyPos (σ + (t : ℂ) • X) := by
    have heq : σ + (t : ℂ) • X = ((1 - t / t0 : ℝ) : ℂ) • σ + ((t / t0 : ℝ) : ℂ) • ρ0 := by
      rw [hseg (t / t0), div_mul_cancel₀ t ht0_pos.ne']
    rw [heq, add_comm]
    have h1 : 0 < 1 - t / t0 := by linarith [(div_lt_one ht0_pos).mpr ht_lt_t0]
    have h2 : 0 ≤ t / t0 := div_nonneg ht_pos.le ht0_pos.le
    exact isStrictlyPos_add_psd_left
      (ht0_sp.posSemidef.smul (Complex.le_def.mpr ⟨by simp [h2], by simp⟩))
      (isStrictlyPos_smul hσ h1)
  have hρt_tr : (σ + (t : ℂ) • X).trace = 1 := by
    rw [Matrix.trace_add, Matrix.trace_smul, hσtr, hXtr, smul_zero, add_zero]
  rw [relEntNat_eq_bkm_integral hρt_sp hσ hρt_tr hσtr]
  have hint_eq : ∫ s in (0 : ℝ)..1, (1 - s) * bkmMetric ((σ + (t : ℂ) • X) - σ)
        (((1 - s : ℝ) : ℂ) • σ + (s : ℂ) • (σ + (t : ℂ) • X)) =
      t ^ 2 * ∫ s in (0 : ℝ)..1, (1 - s) * bkmMetric X (σ + ((s * t : ℝ) : ℂ) • X) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    have hsub : (σ + (t : ℂ) • X) - σ = (t : ℂ) • X := add_sub_cancel_left σ _
    have hmix : ((1 - s : ℝ) : ℂ) • σ + (s : ℂ) • (σ + (t : ℂ) • X) = σ + ((s * t : ℝ) : ℂ) • X := by
      rw [smul_add, smul_smul, ← add_assoc, ← add_smul, ← Complex.ofReal_add]
      simp only [sub_add_cancel, Complex.ofReal_one, one_smul, Complex.ofReal_mul]
    rw [hsub, hmix, bkmMetric_smul_left]; ring
  rw [hint_eq, mul_div_cancel_left₀ _ (pow_ne_zero 2 ht_pos.ne')]
  have h1s_int : ∫ s in (0 : ℝ)..1, (1 - s : ℝ) = 1 / 2 := by
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ => x - x ^ 2 / 2) (1 - s) s := fun s _ => by
      have h1 : HasDerivAt (fun x : ℝ => x) 1 s := hasDerivAt_id s
      have h2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) s s := by
        have h := ((hasDerivAt_id s).pow 2).div_const 2
        exact h.congr_deriv (by simp)
      exact h1.sub h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuousOn_const.sub continuousOn_id).intervalIntegrable)]
    norm_num
  have hconst_int : (1 / 2 : ℝ) * bkmMetric X σ = ∫ s in (0 : ℝ)..1, (1 - s) * bkmMetric X σ := by
    rw [intervalIntegral.integral_mul_const, h1s_int]
  rw [Real.dist_eq, hconst_int]
  have hcont_s : ContinuousOn (fun s : ℝ => (1 - s) * bkmMetric X (σ + ((s * t : ℝ) : ℂ) • X)) (Set.Icc 0 1) := by
    have hg : ContinuousOn (fun s : ℝ => s * (t / t0)) (Set.Icc 0 1) :=
      continuousOn_id.mul continuousOn_const
    have hmaps : Set.MapsTo (fun s : ℝ => s * (t / t0)) (Set.Icc 0 1) (Set.Icc 0 1) := fun s hs =>
      ⟨mul_nonneg hs.1 (div_nonneg ht_pos.le ht0_pos.le),
        by nlinarith [hs.1, hs.2, div_nonneg ht_pos.le ht0_pos.le, hu_le]⟩
    have hcomp := hcont.comp hg hmaps
    have hcomp' : ContinuousOn (fun s : ℝ => bkmMetric X (σ + ((s * t : ℝ) : ℂ) • X)) (Set.Icc 0 1) :=
      hcomp.congr fun s _ => by dsimp only [Function.comp_apply]; rw [hseg, mul_assoc, div_mul_cancel₀ t ht0_pos.ne']
    exact (continuousOn_const.sub continuousOn_id).mul hcomp'
  have hconst_intable : IntervalIntegrable (fun s : ℝ => (1 - s) * bkmMetric X σ) volume 0 1 :=
    ((continuousOn_const.sub continuousOn_id).mul continuousOn_const).intervalIntegrable_of_Icc zero_le_one
  have hsub_int : (∫ s in (0 : ℝ)..1, (1 - s) * bkmMetric X (σ + ((s * t : ℝ) : ℂ) • X)) -
      (∫ s in (0 : ℝ)..1, (1 - s) * bkmMetric X σ) =
      ∫ s in (0 : ℝ)..1, ((1 - s) * bkmMetric X (σ + ((s * t : ℝ) : ℂ) • X) - (1 - s) * bkmMetric X σ) :=
    (intervalIntegral.integral_sub (hcont_s.intervalIntegrable_of_Icc zero_le_one) hconst_intable).symm
  rw [hsub_int]
  have hle : |∫ s in (0 : ℝ)..1, ((1 - s) * bkmMetric X (σ + ((s * t : ℝ) : ℂ) • X) - (1 - s) * bkmMetric X σ)| ≤
      ∫ s in (0 : ℝ)..1, (1 - s) * η := by
    calc |∫ s in (0 : ℝ)..1, ((1 - s) * bkmMetric X (σ + ((s * t : ℝ) : ℂ) • X) - (1 - s) * bkmMetric X σ)|
        ≤ ∫ s in (0 : ℝ)..1, |(1 - s) * bkmMetric X (σ + ((s * t : ℝ) : ℂ) • X) - (1 - s) * bkmMetric X σ| :=
          intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ s in (0 : ℝ)..1, (1 - s) * η := by
          refine intervalIntegral.integral_mono_on zero_le_one
            ((hcont_s.sub ((continuousOn_const.sub continuousOn_id).mul continuousOn_const)).abs.intervalIntegrable_of_Icc zero_le_one)
            (((continuousOn_const.sub continuousOn_id).mul continuousOn_const).intervalIntegrable_of_Icc zero_le_one)
            fun s hs => ?_
          rw [← mul_sub, abs_mul, abs_of_nonneg (by linarith [hs.2])]
          have hu_mem : s * (t / t0) ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨mul_nonneg hs.1 (div_nonneg ht_pos.le ht0_pos.le),
              by nlinarith [hs.1, hs.2, div_nonneg ht_pos.le ht0_pos.le, hu_le]⟩
          have hu_dist : dist (s * (t / t0)) 0 < δ := by
            rw [Real.dist_eq, sub_zero, abs_of_nonneg hu_mem.1]
            have : t / t0 < δ := (div_lt_iff₀ ht0_pos).mpr ht_lt_δt0
            nlinarith [hs.1, hs.2, div_nonneg ht_pos.le ht0_pos.le]
          have hdiff := hδ hu_mem hu_dist
          rw [hseg, mul_assoc, div_mul_cancel₀ t ht0_pos.ne', hseg 0, zero_mul, Complex.ofReal_zero, zero_smul, add_zero] at hdiff
          exact mul_le_mul_of_nonneg_left (le_of_lt (by simpa [Real.dist_eq] using hdiff)) (by linarith [hs.2])
  have hint_η : ∫ s in (0 : ℝ)..1, (1 - s) * η = (1 / 2 : ℝ) * η := by
    rw [intervalIntegral.integral_mul_const, h1s_int]
  linarith

/-- Second-order expansion of base-2 relative entropy `qRelEnt (σ + t X) σ / t² → (1 / (2 log 2)) J_BKM(X ‖ σ)`. -/
lemma tendsto_qRelEnt_div_sq {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {σ X : Matrix I I ℂ} (hσ : IsStrictlyPos σ) (hσtr : σ.trace = 1)
    (hXH : X.IsHermitian) (hXtr : X.trace = 0) :
    Tendsto (fun t : ℝ => qRelEnt (σ + (t : ℂ) • X) σ / t ^ 2)
      (𝓝[>] 0) (𝓝 ((1 / (2 * Real.log 2) : ℝ) * bkmMetric X σ)) := by
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h := (tendsto_relEntNat_div_sq hσ hσtr hXH hXtr).const_mul (Real.log 2)⁻¹
  have hlim : (Real.log 2)⁻¹ * ((1 / 2 : ℝ) * bkmMetric X σ) =
      (1 / (2 * Real.log 2) : ℝ) * bkmMetric X σ := by
    field_simp [hlog.ne']
  rw [hlim] at h
  refine h.congr' (by
    filter_upwards with t
    simp only [relEntNat]; field_simp [hlog.ne'])

lemma isStrictlyPos_suppIncluded {I : Type*} [Fintype I] [DecidableEq I]
    {σ : Matrix I I ℂ} (hσ : IsStrictlyPos σ) (ρ : Matrix I I ℂ) :
    suppIncluded ρ σ := fun v hv => by
  by_cases hv0 : v = 0
  · subst hv0; simp
  · exfalso
    have hpos := isStrictlyPos_quad_pos hσ hv0
    rw [hv, dotProduct_zero, Complex.zero_re] at hpos
    linarith

lemma sigmaEps_trace (ez ex : ℝ) : (sigmaEps ez ex).trace = 1 := by
  simp [sigmaEps, Matrix.trace, Matrix.diag, pauliI, pauliZ, pauliX, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

lemma X_Eps_trace (ez ex β : ℝ) : (X_Eps ez ex β).trace = 0 := by
  simp [X_Eps, Matrix.trace, Matrix.diag, pauliI, pauliZ, pauliX, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two]

lemma X_Eps_isHermitian (ez ex β : ℝ) : (X_Eps ez ex β).IsHermitian := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
    simp [X_Eps, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, pauliI, pauliZ, pauliX] <;> ring

lemma isStrictlyPos_sigmaEps {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    IsStrictlyPos (sigmaEps ε ε) := by
  have hH : (sigmaEps ε ε).IsHermitian := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
      simp [sigmaEps, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, pauliI, pauliZ, pauliX] <;> ring
  have hq : ∀ v : Fin 2 × Fin 2 → ℂ, (star v ⬝ᵥ (sigmaEps ε ε).mulVec v).re =
      (1 / 4) * ((1 + ε) * (‖v (0, 0)‖ ^ 2 + ‖v (0, 1)‖ ^ 2) +
                 (1 - ε) * (‖v (1, 0)‖ ^ 2 + ‖v (1, 1)‖ ^ 2) +
                 2 * ε * (star (v (0, 0)) * v (1, 1)).re +
                 2 * ε * (star (v (0, 1)) * v (1, 0)).re) := by
    intro v
    have hnorm : ∀ z : ℂ, (star z).re * z.re - (star z).im * z.im = ‖z‖ ^ 2 := fun z => by
      have h : (star z * z).re = ‖z‖ ^ 2 := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      simpa [Complex.mul_re] using h
    have hsym : ∀ z w : ℂ, (star w).re * z.re - (star w).im * z.im =
        (star z).re * w.re - (star z).im * w.im := fun z w => by
      have h : (star w * z).re = (star z * w).re := by
        have hs : star (star z * w) = star w * z := by rw [star_mul', star_star, mul_comm]
        rw [← hs, Complex.star_def, Complex.conj_re]
      simpa [Complex.mul_re] using h
    simp only [sigmaEps, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
      Pi.star_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.kroneckerMap_apply, smul_eq_mul,
      pauliI, pauliZ, pauliX, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, mul_neg]
    simp only [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im,
      Complex.one_re, Complex.one_im, zero_mul, mul_zero, sub_zero, add_zero, neg_zero]
    linear_combination (1 / 4 + ε / 4) * hnorm (v (0, 0)) + (1 / 4 + ε / 4) * hnorm (v (0, 1)) +
      (1 / 4 - ε / 4) * hnorm (v (1, 0)) + (1 / 4 - ε / 4) * hnorm (v (1, 1)) +
      (ε / 4) * hsym (v (0, 0)) (v (1, 1)) + (ε / 4) * hsym (v (0, 1)) (v (1, 0))
  have hge : ∀ v : Fin 2 × Fin 2 → ℂ, ((1 - 2 * ε) / 4) *
      (‖v (0, 0)‖ ^ 2 + ‖v (0, 1)‖ ^ 2 + ‖v (1, 0)‖ ^ 2 + ‖v (1, 1)‖ ^ 2) ≤
      (star v ⬝ᵥ (sigmaEps ε ε).mulVec v).re := by
    intro v; rw [hq v]
    have hcs1 : -(‖v (0, 0)‖ * ‖v (1, 1)‖) ≤ (star (v (0, 0)) * v (1, 1)).re :=
      (abs_le.mp ((Complex.abs_re_le_norm _).trans (by rw [norm_mul, norm_star]))).1
    have hcs2 : -(‖v (0, 1)‖ * ‖v (1, 0)‖) ≤ (star (v (0, 1)) * v (1, 0)).re :=
      (abs_le.mp ((Complex.abs_re_le_norm _).trans (by rw [norm_mul, norm_star]))).1
    nlinarith [sq_nonneg (‖v (0, 0)‖ - ‖v (1, 1)‖), sq_nonneg (‖v (0, 1)‖ - ‖v (1, 0)‖),
      sq_nonneg ‖v (0, 0)‖, sq_nonneg ‖v (0, 1)‖, sq_nonneg ‖v (1, 0)‖, sq_nonneg ‖v (1, 1)‖]
  have hpsd : (sigmaEps ε ε).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hH, fun v => ?_⟩
    rw [Complex.le_def]
    refine ⟨by rw [Complex.zero_re]; exact le_trans (mul_nonneg (by linarith) (by positivity)) (hge v), ?_⟩
    rw [Complex.zero_im]
    have hst : star (star v ⬝ᵥ (sigmaEps ε ε).mulVec v) = star v ⬝ᵥ (sigmaEps ε ε).mulVec v := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hij : star (sigmaEps ε ε j i) = sigmaEps ε ε i j := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH.eq i) j
      rw [hij]; ring
    have him := congrArg Complex.im hst
    simp only [Complex.star_def, Complex.conj_im] at him
    linarith
  refine isStrictlyPos_of_posSemidef_quad_pos hpsd fun v hv => ?_
  have hpos : 0 < ‖v (0, 0)‖ ^ 2 + ‖v (0, 1)‖ ^ 2 + ‖v (1, 0)‖ ^ 2 + ‖v (1, 1)‖ ^ 2 := by
    by_contra hle; push Not at hle
    have h00 : v (0, 0) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖v (0, 0)‖, sq_nonneg ‖v (0, 1)‖, sq_nonneg ‖v (1, 0)‖, sq_nonneg ‖v (1, 1)‖]))
    have h01 : v (0, 1) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖v (0, 0)‖, sq_nonneg ‖v (0, 1)‖, sq_nonneg ‖v (1, 0)‖, sq_nonneg ‖v (1, 1)‖]))
    have h10 : v (1, 0) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖v (0, 0)‖, sq_nonneg ‖v (0, 1)‖, sq_nonneg ‖v (1, 0)‖, sq_nonneg ‖v (1, 1)‖]))
    have h11 : v (1, 1) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖v (0, 0)‖, sq_nonneg ‖v (0, 1)‖, sq_nonneg ‖v (1, 0)‖, sq_nonneg ‖v (1, 1)‖]))
    apply hv; ext ⟨a, b⟩; fin_cases a <;> fin_cases b
    · exact h00
    · exact h01
    · exact h10
    · exact h11
  exact lt_of_lt_of_le (mul_pos (by linarith) hpos) (hge v)

lemma depolRApply_isStrictlyPos {p : ℝ} (hp0 : 0 ≤ p) (hp34 : p < 3 / 4)
    {σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hσ : IsStrictlyPos σ) :
    IsStrictlyPos (depolRApply p σ) := by
  have ha : 0 < depolA p := by unfold depolA; linarith
  rw [depolRApply_eq_kraus_sum hp0 (by linarith)]
  have hpsd : (∑ i : Fin 4, ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ depolKraus p i) * σ *
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ depolKraus p i)ᴴ).PosSemidef :=
    posSemidef_finset_sum Finset.univ fun i _ => hσ.posSemidef.mul_mul_conjTranspose_same _
  refine isStrictlyPos_of_posSemidef_quad_pos hpsd fun v hv => ?_
  have hsum : (star v ⬝ᵥ (∑ i : Fin 4, ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ depolKraus p i) * σ *
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ depolKraus p i)ᴴ).mulVec v).re =
      ∑ i : Fin 4, (star v ⬝ᵥ (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ depolKraus p i) * σ *
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ depolKraus p i)ᴴ).mulVec v).re := by
    simp only [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
  rw [hsum]
  have hnn : ∀ i : Fin 4, 0 ≤ (star v ⬝ᵥ (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ depolKraus p i) * σ *
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ depolKraus p i)ᴴ).mulVec v).re := fun i =>
    (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp
      (hσ.posSemidef.mul_mul_conjTranspose_same _)).2 v)).1
  have h0 : 0 < (star v ⬝ᵥ (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ depolKraus p 0) * σ *
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ depolKraus p 0)ᴴ).mulVec v).re := by
    have hk0 : (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ depolKraus p 0 =
        ((Real.sqrt (depolA p) : ℝ) : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩
      fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
        simp [depolKraus, pauliI, Matrix.kroneckerMap_apply]
    rw [hk0, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, smul_smul, Complex.star_def, Complex.conj_ofReal,
      ← Complex.ofReal_mul, Real.mul_self_sqrt ha.le, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul, Complex.re_ofReal_mul]
    exact mul_pos ha (isStrictlyPos_quad_pos hσ hv)
  have hge := Finset.single_le_sum (f := fun i : Fin 4 =>
      (star v ⬝ᵥ (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ depolKraus p i) * σ *
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ depolKraus p i)ᴴ).mulVec v).re)
    (fun i _ => hnn i) (Finset.mem_univ (0 : Fin 4))
  linarith

lemma depolRApply_isHermitian (p : ℝ) {X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hX : X.IsHermitian) : (depolRApply p X).IsHermitian := by
  ext ⟨r1, b1⟩ ⟨r2, b2⟩
  have h : ∀ i j, star (X j i) = X i j := fun i j => by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hX.eq i) j
  by_cases hb : b1 = b2
  · subst hb
    simp [depolRApply, Matrix.conjTranspose_apply, h, Complex.star_def, Complex.conj_ofReal]
  · simp [depolRApply, Matrix.conjTranspose_apply, hb, Ne.symm hb, h, Complex.star_def, Complex.conj_ofReal]

lemma depolCompRApply_isHermitian (p : ℝ) {X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hX : X.IsHermitian) : (depolCompRApply p X).IsHermitian := by
  ext ⟨r1, e1⟩ ⟨r2, e2⟩
  simp only [depolCompRApply, Matrix.conjTranspose_apply, Matrix.of_apply, star_sum, star_mul', star_star]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ => ?_
  have hXij : star (X (r2, a2) (r1, a1)) = X (r1, a1) (r2, a2) := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hX.eq (r1, a1)) (r2, a2)
  rw [hXij]; ring

lemma depolRApply_add (p : ℝ) (A B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    depolRApply p (A + B) = depolRApply p A + depolRApply p B := by
  ext ⟨r1, b1⟩ ⟨r2, b2⟩
  by_cases hb : b1 = b2 <;> simp [depolRApply, hb] <;> ring

lemma depolRApply_smul (p : ℝ) (c : ℂ) (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    depolRApply p (c • A) = c • depolRApply p A := by
  ext ⟨r1, b1⟩ ⟨r2, b2⟩
  by_cases hb : b1 = b2 <;> simp [depolRApply, hb] <;> ring

lemma depolCompRApply_add (p : ℝ) (A B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    depolCompRApply p (A + B) = depolCompRApply p A + depolCompRApply p B := by
  ext ⟨r1, e1⟩ ⟨r2, e2⟩
  simp only [depolCompRApply, Matrix.add_apply, Matrix.of_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a1 _ =>
    Finset.sum_congr rfl fun a2 _ => by ring

lemma depolCompRApply_smul (p : ℝ) (c : ℂ) (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    depolCompRApply p (c • A) = c • depolCompRApply p A := by
  ext ⟨r1, e1⟩ ⟨r2, e2⟩
  simp only [depolCompRApply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a1 _ =>
    Finset.sum_congr rfl fun a2 _ => by ring

lemma depolRApply_trace {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : (depolRApply p M).trace = M.trace := by
  have _ := hp0; have _ := hp1
  simp only [Matrix.trace, Matrix.diag, depolRApply, Matrix.of_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, ↓reduceIte, depolEta]
  push_cast; ring

lemma depolCompRApply_trace {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : (depolCompRApply p M).trace = M.trace := by
  have hdep := depolKraus_tp hp0 hp1
  have hsum : (depolCompRApply p M).trace =
      ∑ r : Fin 2, ∑ e : Fin 4,
        (depolKraus p e * Matrix.of (fun a b => M (r, a) (r, b)) * (depolKraus p e)ᴴ).trace := by
    simp only [Matrix.trace, Matrix.diag, depolCompRApply, Matrix.of_apply, Matrix.mul_apply,
      Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun e _ =>
      Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
  rw [hsum]
  have hM : ∀ r : Fin 2,
      ∑ e : Fin 4, (depolKraus p e * Matrix.of (fun a b => M (r, a) (r, b)) * (depolKraus p e)ᴴ).trace =
      (Matrix.of (fun a b => M (r, a) (r, b))).trace := fun r => by
    calc ∑ e : Fin 4, (depolKraus p e * Matrix.of (fun a b => M (r, a) (r, b)) * (depolKraus p e)ᴴ).trace
        = ∑ e : Fin 4, ((depolKraus p e)ᴴ * depolKraus p e * Matrix.of (fun a b => M (r, a) (r, b))).trace := by
          refine Finset.sum_congr rfl fun e _ => ?_; rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
      _ = ((∑ e : Fin 4, (depolKraus p e)ᴴ * depolKraus p e) * Matrix.of (fun a b => M (r, a) (r, b))).trace := by
          rw [Finset.sum_mul, Matrix.trace_sum]
      _ = (Matrix.of (fun a b => M (r, a) (r, b))).trace := by rw [hdep, Matrix.one_mul]
  simp_rw [hM]
  simp only [Matrix.trace, Matrix.diag, Matrix.of_apply, Fintype.sum_prod_type]

set_option maxHeartbeats 800000 in
lemma depolCompRApply_isStrictlyPos_sigmaEps {p ε : ℝ} (hp0 : 0 < p) (hp34 : p < 3 / 4)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    IsStrictlyPos (depolCompRApply p (sigmaEps ε ε)) := by
  have ha : 0 < depolA p := by unfold depolA; linarith
  have hb : 0 < depolB p := by unfold depolB; linarith
  have hpsd := depolCompRApply_posSemidef p (isStrictlyPos_sigmaEps hε0 hε1).posSemidef
  refine isStrictlyPos_of_posSemidef_quad_pos hpsd fun v hv => ?_
  -- Use `depolCompRApply p σ ≥ depolCompRApply p (c • I_4) = c • diag(a, b, b, b)`!
  obtain ⟨c, hc_pos, hc_ge⟩ := exists_quad_lower_bound (isStrictlyPos_sigmaEps hε0 hε1)
  have hsub_psd : (sigmaEps ε ε - (c : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    have hH : (sigmaEps ε ε - (c : ℂ) • 1).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal,
        (isStrictlyPos_sigmaEps hε0 hε1).isHermitian.eq]
    refine ⟨hH, fun u => ?_⟩
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
      Matrix.one_mulVec, smul_eq_mul, Complex.le_def]
    have hnorm : (star u ⬝ᵥ u).re = ∑ i, ‖u i‖ ^ 2 := by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have hnorm_im : (star u ⬝ᵥ u).im = 0 := by
      simp only [dotProduct, Pi.star_apply, Complex.im_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_im]
    refine ⟨?_, ?_⟩
    · rw [Complex.zero_re, Complex.sub_re, Complex.re_ofReal_mul, hnorm]
      linarith [hc_ge u]
    · rw [Complex.zero_im, Complex.sub_im, Complex.im_ofReal_mul, hnorm_im, mul_zero, sub_zero]
      have hst := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (isStrictlyPos_sigmaEps hε0 hε1).posSemidef).2 u
      exact (Complex.le_def.mp hst).2
  have hE_sub : (depolCompRApply p (sigmaEps ε ε) - (c : ℂ) • depolCompRApply p 1).PosSemidef := by
    have heq : depolCompRApply p (sigmaEps ε ε - (c : ℂ) • 1) =
        depolCompRApply p (sigmaEps ε ε) - (c : ℂ) • depolCompRApply p 1 := by
      rw [sub_eq_add_neg, depolCompRApply_add, ← neg_smul, depolCompRApply_smul, neg_smul, ← sub_eq_add_neg]
    rw [← heq]; exact depolCompRApply_posSemidef p hsub_psd
  have hE1 : depolCompRApply p (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) =
      Matrix.diagonal (fun x : Fin 2 × Fin 4 => ((2 * dWeight p x.2 : ℝ) : ℂ)) := by
    have hsqA : (Real.sqrt (depolA p) : ℂ) ^ 2 = (depolA p : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt ha.le]
    have hsqB : (Real.sqrt (depolB p) : ℂ) ^ 2 = (depolB p : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hb.le]
    ext ⟨r1, e1⟩ ⟨r2, e2⟩
    fin_cases r1 <;> fin_cases e1 <;> fin_cases r2 <;> fin_cases e2 <;>
      simp [depolCompRApply, depolKraus, dWeight, pauliI, pauliX, pauliY, pauliZ,
        Matrix.conjTranspose_apply, Fin.sum_univ_two] <;>
      (try ring_nf) <;> (try simp [Complex.I_sq, hsqA, hsqB]) <;> (try ring)
  have hE1_pos : IsStrictlyPos (depolCompRApply p 1) := by
    rw [hE1]
    have hH : (Matrix.diagonal (fun x : Fin 2 × Fin 4 => ((2 * dWeight p x.2 : ℝ) : ℂ))).IsHermitian := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [Matrix.conjTranspose_apply]
      · simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ (Ne.symm hij)]
    have hq : ∀ u : Fin 2 × Fin 4 → ℂ,
        (star u ⬝ᵥ (Matrix.diagonal (fun x : Fin 2 × Fin 4 => ((2 * dWeight p x.2 : ℝ) : ℂ))).mulVec u).re =
          ∑ x : Fin 2 × Fin 4, 2 * dWeight p x.2 * ‖u x‖ ^ 2 := fun u => by
      simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mul_left_comm, Complex.re_ofReal_mul, Complex.star_def, mul_comm (starRingEnd ℂ (u x)) (u x),
        Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have hw_pos : ∀ e : Fin 4, 0 < dWeight p e := fun e => by fin_cases e <;> simp [dWeight, ha, hb]
    have hpsd1 : (Matrix.diagonal (fun x : Fin 2 × Fin 4 => ((2 * dWeight p x.2 : ℝ) : ℂ))).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨hH, fun u => ?_⟩
      rw [Complex.le_def]
      refine ⟨?_, ?_⟩
      · rw [Complex.zero_re, hq u]
        exact Finset.sum_nonneg fun x _ => mul_nonneg (mul_nonneg (by norm_num) (hw_pos x.2).le) (sq_nonneg _)
      · rw [Complex.zero_im]
        simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.im_sum]
        refine (Finset.sum_eq_zero fun x _ => ?_).symm
        rw [mul_left_comm, Complex.im_ofReal_mul, Complex.star_def, mul_comm (starRingEnd ℂ (u x)) (u x),
          Complex.mul_conj, Complex.ofReal_im, mul_zero]
    refine isStrictlyPos_of_posSemidef_quad_pos hpsd1 fun u hu => ?_
    rw [hq u]
    have ⟨x0, hx0⟩ : ∃ x0 : Fin 2 × Fin 4, u x0 ≠ 0 := Function.ne_iff.mp hu
    have hterm : 0 < 2 * dWeight p x0.2 * ‖u x0‖ ^ 2 :=
      mul_pos (by linarith [hw_pos x0.2]) (pow_pos (norm_pos_iff.mpr hx0) 2)
    have hle := Finset.single_le_sum (f := fun x : Fin 2 × Fin 4 => 2 * dWeight p x.2 * ‖u x‖ ^ 2)
      (fun x _ => mul_nonneg (mul_nonneg (by norm_num) (hw_pos x.2).le) (sq_nonneg _))
      (Finset.mem_univ x0)
    linarith
  have hge := (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hE_sub).2 v)).1
  rw [Complex.zero_re, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul] at hge
  linarith [mul_pos hc_pos (isStrictlyPos_quad_pos hE1_pos hv)]

/-- Positive and negative perturbations in the fourth-order direction are
density matrices with a strict relative-entropy advantage. -/
private theorem exists_fourth_order_signed_witness {p q : ℝ}
    (hp0 : 0 ≤ p) (hpq : p ≤ q) (hq0 : 0 < q) (hq34 : q < 3 / 4)
    (hQ2 : Q2 q < 0) (hg : discriminantG q < 0) :
    ∃ ε β t : ℝ,
      let σ := sigmaEps ε ε
      let X := X_Eps ε ε β
      IsDensityMatrix σ ∧ ∀ j : Fin 2,
        let ρ := σ + (t : ℂ) • (if j = 0 then X else -X)
        IsDensityMatrix ρ ∧
          qRelEnt (depolCompRApply p ρ) (depolCompRApply p σ) <
            qRelEnt (depolRApply p ρ) (depolRApply p σ) := by
  obtain ⟨β, ε, hε0, hε1, hΔpos⟩ := thm_fourth_order_pos hq0 hq34 hQ2 hg
  set σ := sigmaEps ε ε
  set X := X_Eps ε ε β
  have hσ_pos : IsStrictlyPos σ := isStrictlyPos_sigmaEps hε0 hε1
  have hσ_tr : σ.trace = 1 := sigmaEps_trace ε ε
  have hBσ : IsStrictlyPos (depolRApply q σ) := depolRApply_isStrictlyPos hq0.le hq34 hσ_pos
  have hEσ : IsStrictlyPos (depolCompRApply q σ) := depolCompRApply_isStrictlyPos_sigmaEps hq0 hq34 hε0 hε1
  have hBσ_tr : (depolRApply q σ).trace = 1 :=
    (depolRApply_trace hq0.le (by linarith) σ).trans hσ_tr
  have hEσ_tr : (depolCompRApply q σ).trace = 1 :=
    (depolCompRApply_trace hq0.le (by linarith) σ).trans hσ_tr
  have hBp_pos : IsStrictlyPos (depolRApply p σ) :=
    depolRApply_isStrictlyPos hp0 (hpq.trans_lt hq34) hσ_pos
  have hSide (Y : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
      (hY_H : Y.IsHermitian) (hY_tr : Y.trace = 0)
      (hGap : 0 < bkmMetric (depolRApply q Y) (depolRApply q σ) -
          bkmMetric (depolCompRApply q Y) (depolCompRApply q σ)) :
      ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        let ρ := σ + (t : ℂ) • Y
        IsDensityMatrix ρ ∧
          qRelEnt (depolCompRApply p ρ) (depolCompRApply p σ) <
            qRelEnt (depolRApply p ρ) (depolRApply p σ) := by
    have hBY_tr : (depolRApply q Y).trace = 0 :=
      (depolRApply_trace hq0.le (by linarith) Y).trans hY_tr
    have hEY_tr : (depolCompRApply q Y).trace = 0 :=
      (depolCompRApply_trace hq0.le (by linarith) Y).trans hY_tr
    have hB_lim := tendsto_qRelEnt_div_sq hBσ hBσ_tr (depolRApply_isHermitian q hY_H) hBY_tr
    have hE_lim := tendsto_qRelEnt_div_sq hEσ hEσ_tr (depolCompRApply_isHermitian q hY_H) hEY_tr
    have hdiff_lim : Tendsto (fun t : ℝ =>
        (qRelEnt (depolRApply q σ + (t : ℂ) • depolRApply q Y) (depolRApply q σ) -
         qRelEnt (depolCompRApply q σ + (t : ℂ) • depolCompRApply q Y) (depolCompRApply q σ)) / t ^ 2)
        (𝓝[>] 0) (𝓝 ((1 / (2 * Real.log 2) : ℝ) *
          (bkmMetric (depolRApply q Y) (depolRApply q σ) -
            bkmMetric (depolCompRApply q Y) (depolCompRApply q σ)))) := by
      simpa only [sub_div, ← mul_sub] using hB_lim.sub hE_lim
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hev_pos := hdiff_lim.eventually (Ioi_mem_nhds (mul_pos (by positivity) hGap))
    have hev_σ : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), IsStrictlyPos (σ + (t : ℂ) • Y) :=
      (eventually_isStrictlyPos_add_smul hσ_pos hY_H).filter_mono nhdsWithin_le_nhds
    filter_upwards [hev_pos, hev_σ, self_mem_nhdsWithin] with t hdiv hρ_pos ht
    let ρ := σ + (t : ℂ) • Y
    have hρ_dm : IsDensityMatrix ρ :=
      ⟨hρ_pos.posSemidef, by simp [ρ, Matrix.trace_add, Matrix.trace_smul, hσ_tr, hY_tr]⟩
    have hGapq : 0 < qRelEnt (depolRApply q ρ) (depolRApply q σ) -
        qRelEnt (depolCompRApply q ρ) (depolCompRApply q σ) := by
      simp only [ρ, depolRApply_add, depolRApply_smul, depolCompRApply_add, depolCompRApply_smul]
      exact (div_pos_iff_of_pos_right (pow_pos (show 0 < t from ht) 2)).mp hdiv
    have hmono := depolR_relEnt_mono hp0 hpq hq34 hρ_pos.posSemidef hσ_pos.posSemidef
      (isStrictlyPos_suppIncluded hBp_pos _) (isStrictlyPos_suppIncluded hEσ _)
    exact ⟨hρ_dm, sub_pos.mp (hGapq.trans_le hmono)⟩
  have hX_H : X.IsHermitian := X_Eps_isHermitian ε ε β
  have hX_tr : X.trace = 0 := X_Eps_trace ε ε β
  have hGap : 0 < bkmMetric (depolRApply q X) (depolRApply q σ) -
      bkmMetric (depolCompRApply q X) (depolCompRApply q σ) := hΔpos
  have hBXneg : depolRApply q (-X) = -depolRApply q X := by
    rw [← neg_one_smul ℂ X, depolRApply_smul, neg_one_smul]
  have hEXneg : depolCompRApply q (-X) = -depolCompRApply q X := by
    rw [← neg_one_smul ℂ X, depolCompRApply_smul, neg_one_smul]
  have hBmetric : bkmMetric (-depolRApply q X) (depolRApply q σ) =
      bkmMetric (depolRApply q X) (depolRApply q σ) := by
    simpa using bkmMetric_smul_left (-1 : ℝ) (depolRApply q X) (depolRApply q σ)
  have hEmetric : bkmMetric (-depolCompRApply q X) (depolCompRApply q σ) =
      bkmMetric (depolCompRApply q X) (depolCompRApply q σ) := by
    simpa using bkmMetric_smul_left (-1 : ℝ) (depolCompRApply q X) (depolCompRApply q σ)
  have hGapNeg : 0 < bkmMetric (depolRApply q (-X)) (depolRApply q σ) -
      bkmMetric (depolCompRApply q (-X)) (depolCompRApply q σ) := by
    rwa [hBXneg, hEXneg, hBmetric, hEmetric]
  have hPlus := hSide X hX_H hX_tr hGap
  have hMinus := hSide (-X) hX_H.neg (by simp [Matrix.trace_neg, hX_tr]) hGapNeg
  obtain ⟨t, htPlus, htMinus⟩ := (hPlus.and hMinus).exists
  refine ⟨ε, β, t, ⟨hσ_pos.posSemidef, hσ_tr⟩, ?_⟩
  intro j
  fin_cases j
  · exact htPlus
  · exact htMinus

/-- **Theorem 2, Part 3 (classical-input relative-entropy witness).** Both
states are density matrices with positive blocks in the same input X basis. -/
theorem thm_fourth_order_classical_pair {p q : ℝ} (hp0 : 0 ≤ p) (hpq : p ≤ q) (hq0 : 0 < q)
    (hq34 : q < 3 / 4) (hQ2 : Q2 q < 0) (hg : discriminantG q < 0) :
    ∃ ρ σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      IsDensityMatrix ρ ∧ IsDensityMatrix σ ∧ IsClassicalOnQubitInput ρ ∧ IsClassicalOnQubitInput σ ∧
      qRelEnt (depolCompRApply p ρ) (depolCompRApply p σ) <
        qRelEnt (depolRApply p ρ) (depolRApply p σ) := by
  obtain ⟨ε, β, t, hσ, hρ⟩ := exists_fourth_order_signed_witness hp0 hpq hq0 hq34 hQ2 hg
  have hρ0 := (hρ 0).1
  have hgap := (hρ 0).2
  refine ⟨_, _, hρ0, hσ, ?_, ?_, hgap⟩
  · exact sigmaEps_add_smul_X_Eps_isClassicalOnQubitInput ε ε β t hρ0.1
  · simpa using sigmaEps_add_smul_X_Eps_isClassicalOnQubitInput ε ε β 0 (by simpa using hσ.1)

/-- **Theorem 2, Part 3 (failure of 2-assisted less-noisy order below a witness
parameter).** The pair has a strict receiver relative-entropy advantage. -/
theorem thm_fourth_order_not_lessNoisy {p q : ℝ} (hp0 : 0 ≤ p) (hpq : p ≤ q) (hq0 : 0 < q)
    (hq34 : q < 3 / 4) (hQ2 : Q2 q < 0) (hg : discriminantG q < 0) :
    ∃ ρ σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      IsDensityMatrix ρ ∧ IsDensityMatrix σ ∧
      qRelEnt (depolCompRApply p ρ) (depolCompRApply p σ) <
        qRelEnt (depolRApply p ρ) (depolRApply p σ) := by
  obtain ⟨ρ, σ, hρ, hσ, _, _, hgap⟩ := thm_fourth_order_classical_pair hp0 hpq hq0 hq34 hQ2 hg
  exact ⟨ρ, σ, hρ, hσ, hgap⟩

/-- **Theorem 2, Part 3 (operational classical-input witness).** An equiprobable
ensemble of separable states classical on the input has a strict receiver
Holevo advantage, also at the endpoint `p = 0`. -/
theorem thm_fourth_order_classical_ensemble {p q : ℝ} (hp0 : 0 ≤ p) (hpq : p ≤ q) (hq0 : 0 < q)
    (hq34 : q < 3 / 4) (hQ2 : Q2 q < 0) (hg : discriminantG q < 0) :
    ∃ ρ : Fin 2 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      (∀ j, IsDensityMatrix (ρ j) ∧ IsClassicalOnQubitInput (ρ j)) ∧
      holevoNat (fun _ => (1 / 2 : ℝ)) (fun j => depolCompRApply p (ρ j)) <
        holevoNat (fun _ => (1 / 2 : ℝ)) (fun j => depolRApply p (ρ j)) := by
  obtain ⟨ε, β, t, hσ, hWitness⟩ := exists_fourth_order_signed_witness hp0 hpq hq0 hq34 hQ2 hg
  let σ := sigmaEps ε ε
  let X := X_Eps ε ε β
  let ρ : Fin 2 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    fun j => σ + (t : ℂ) • (if j = 0 then X else -X)
  refine ⟨ρ, ?_, ?_⟩
  · intro j
    have hρ : IsDensityMatrix (ρ j) := (hWitness j).1
    refine ⟨hρ, ?_⟩
    fin_cases j
    · exact sigmaEps_add_smul_X_Eps_isClassicalOnQubitInput ε ε β t hρ.1
    · have hρneg : ρ 1 = sigmaEps ε ε + ((-t : ℝ) : ℂ) • X_Eps ε ε β := by
        simp [ρ, σ, X, smul_neg, neg_smul]
      change IsDensityMatrix (ρ 1) at hρ
      change IsClassicalOnQubitInput (ρ 1)
      rw [hρneg] at hρ ⊢
      exact sigmaEps_add_smul_X_Eps_isClassicalOnQubitInput ε ε β (-t) hρ.1
  · have hAvg : ((1 / 2 : ℝ) : ℂ) • ρ 0 + ((1 / 2 : ℝ) : ℂ) • ρ 1 = σ := by
      change ((1 / 2 : ℝ) : ℂ) • (σ + (t : ℂ) • X) +
        ((1 / 2 : ℝ) : ℂ) • (σ + (t : ℂ) • (-X)) = σ
      module
    have hB : (∑ j : Fin 2, ((1 / 2 : ℝ) : ℂ) • depolRApply p (ρ j)) = depolRApply p σ := by
      rw [Fin.sum_univ_two, ← depolRApply_smul, ← depolRApply_smul, ← depolRApply_add, hAvg]
    have hE : (∑ j : Fin 2, ((1 / 2 : ℝ) : ℂ) • depolCompRApply p (ρ j)) =
        depolCompRApply p σ := by
      rw [Fin.sum_univ_two, ← depolCompRApply_smul, ← depolCompRApply_smul, ← depolCompRApply_add, hAvg]
    unfold holevoNat
    rw [hE, hB]
    have hTerm (j : Fin 2) : (1 / 2 : ℝ) * relEntNat (depolCompRApply p (ρ j)) (depolCompRApply p σ) <
        (1 / 2 : ℝ) * relEntNat (depolRApply p (ρ j)) (depolRApply p σ) :=
      mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (hWitness j).2 (Real.log_pos one_lt_two)) (by norm_num)
    simpa only [Fin.sum_univ_two] using add_lt_add (hTerm 0) (hTerm 1)

/-- Certified specialization of Theorem 2, Part 3 to the certified interval `[0, pStarLo]`:
for every `p ∈ [0, 0.2355448120816156]`, `id_R ⊗ D_p^c` is NOT less noisy than `id_R ⊗ D_p`. -/
theorem thm_fourth_order_not_lessNoisy_pStarLo {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ pStarLo) :
    ∃ ρ σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      IsDensityMatrix ρ ∧ IsDensityMatrix σ ∧
      qRelEnt (depolCompRApply p ρ) (depolCompRApply p σ) <
        qRelEnt (depolRApply p ρ) (depolRApply p σ) := by
  have hpLn_lt : pLn < pStarLo := by
    have hhi_mem : pLnHi ∈ Set.Ioc (0 : ℝ) (1 / 4) := ⟨by unfold pLnHi; norm_num, by unfold pLnHi; norm_num⟩
    have hlt_hi : pLn < pLnHi := by
      by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with heq | hgt
      · have h1 := unassistedF_pLn
        rw [← heq] at h1
        linarith [unassistedF_pLnHi_neg]
      · have := unassistedF_strictAntiOn hhi_mem pLn_mem hgt
        linarith [unassistedF_pLn, unassistedF_pLnHi_neg]
    have h2 : pLnHi < pStarLo := by unfold pLnHi pStarLo; norm_num
    linarith
  exact thm_fourth_order_not_lessNoisy hp0 hp (by unfold pStarLo; norm_num) (by unfold pStarLo; norm_num)
    (Q2_neg_of_gt_pLn hpLn_lt (by unfold pStarLo; norm_num))
    discriminantG_pStarLo_neg

run_cmd do
  for result in #[``thm_fourth_order_classical_pair, ``thm_fourth_order_classical_ensemble] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end

end InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
