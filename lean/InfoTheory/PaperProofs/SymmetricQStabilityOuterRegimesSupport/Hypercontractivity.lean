import InfoTheory.PaperProofs.SymmetricQStabilityOuterRegimesSupport.Defs
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Bonami–Beckner Hypercontractivity on the Boolean Cube

Proves the two-point Bonami–Beckner inequality for `p ∈ (1, 2]`, tensorization by induction on
dimension `n` via Minkowski's inequality (`‖T_τ f‖_2 ≤ ‖f‖_p` for `|τ| ≤ √(p - 1)`), and
duality (`‖T_τ f‖_q ≤ ‖f‖_2` for `q ≥ 2` and `|τ| ≤ 1 / √(q - 1)`).
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.SymmetricQStabilityOuterRegimes

noncomputable section

/-- `L^2` norm squared equals `E[f^2]`. -/
lemma lpNorm_two_sq {n : ℕ} (f : BoolCube n → ℝ) :
    (lpNorm 2 f) ^ 2 = expect (fun x => (f x) ^ 2) := by
  unfold lpNorm
  have hnonneg : 0 ≤ expect (fun x => |f x| ^ (2 : ℝ)) :=
    expect_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnonneg]
  norm_num

lemma lpNorm_two_eq_sqrt {n : ℕ} (f : BoolCube n → ℝ) :
    lpNorm 2 f = Real.sqrt (expect (fun x => (f x) ^ 2)) := by
  rw [← lpNorm_two_sq, Real.sqrt_sq (lpNorm_nonneg 2 f)]

/-- Cauchy–Schwarz on `BoolCube n`: `|E[f g]| ≤ ‖f‖_2 ‖g‖_2`. -/
lemma abs_expect_mul_le_lpNorm_two {n : ℕ} (f g : BoolCube n → ℝ) :
    |expect (fun x => f x * g x)| ≤ lpNorm 2 f * lpNorm 2 g := by
  rw [lpNorm_two_eq_sqrt, lpNorm_two_eq_sqrt]
  calc
    |expect (fun x => f x * g x)|
      ≤ expect (fun x => |f x * g x|) := abs_expect_le _
    _ = (2 ^ n : ℝ)⁻¹ * ∑ x : BoolCube n, |f x| * |g x| := by
        unfold expect; congr 1; refine Finset.sum_congr rfl fun x _ => abs_mul _ _
    _ ≤ (2 ^ n : ℝ)⁻¹ * (Real.sqrt (∑ x : BoolCube n, |f x| ^ 2) *
          Real.sqrt (∑ x : BoolCube n, |g x| ^ 2)) :=
        mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) (by positivity)
    _ = Real.sqrt (expect (fun x => (f x) ^ 2)) * Real.sqrt (expect (fun x => (g x) ^ 2)) := by
        unfold expect
        have h2 : (0 : ℝ) ≤ (2 ^ n : ℝ)⁻¹ := by positivity
        rw [Real.sqrt_mul h2, Real.sqrt_mul h2]
        simp_rw [sq_abs]
        have hsq : Real.sqrt (2 ^ n : ℝ)⁻¹ * Real.sqrt (2 ^ n : ℝ)⁻¹ = (2 ^ n : ℝ)⁻¹ :=
          Real.mul_self_sqrt h2
        calc
          (2 ^ n : ℝ)⁻¹ * (Real.sqrt (∑ x, (f x) ^ 2) * Real.sqrt (∑ x, (g x) ^ 2))
            = (Real.sqrt (2 ^ n : ℝ)⁻¹ * Real.sqrt (2 ^ n : ℝ)⁻¹) *
                (Real.sqrt (∑ x, (f x) ^ 2) * Real.sqrt (∑ x, (g x) ^ 2)) := by rw [hsq]
          _ = Real.sqrt (2 ^ n : ℝ)⁻¹ * Real.sqrt (∑ x, (f x) ^ 2) *
                (Real.sqrt (2 ^ n : ℝ)⁻¹ * Real.sqrt (∑ x, (g x) ^ 2)) := by ring

/-- Hölder's inequality on `BoolCube n` for conjugate exponents `1/p + 1/q = 1`. -/
lemma expect_mul_le_lpNorm_mul_lpNorm {n : ℕ} {p q : ℝ} (hpq : p.HolderConjugate q)
    (f g : BoolCube n → ℝ) :
    expect (fun x => |f x * g x|) ≤ lpNorm p f * lpNorm q g := by
  unfold expect lpNorm
  have h2 : (0 : ℝ) ≤ (2 ^ n : ℝ)⁻¹ := by positivity
  have hholder := Real.inner_le_Lp_mul_Lq (Finset.univ : Finset (BoolCube n))
    (fun x => |f x|) (fun x => |g x|) hpq
  simp only [abs_abs] at hholder
  have h1 : (2 ^ n : ℝ)⁻¹ = ((2 ^ n : ℝ)⁻¹) ^ (1 / p) * ((2 ^ n : ℝ)⁻¹) ^ (1 / q) := by
    rw [← Real.rpow_add (by positivity : (0 : ℝ) < (2 ^ n : ℝ)⁻¹), one_div, one_div,
      hpq.inv_add_inv_eq_one, Real.rpow_one]
  calc
    (2 ^ n : ℝ)⁻¹ * ∑ x : BoolCube n, |f x * g x|
      = (2 ^ n : ℝ)⁻¹ * ∑ x : BoolCube n, |f x| * |g x| := by
        congr 1; refine Finset.sum_congr rfl fun x _ => abs_mul _ _
    _ ≤ (2 ^ n : ℝ)⁻¹ * ((∑ x : BoolCube n, |f x| ^ p) ^ (1 / p) *
          (∑ x : BoolCube n, |g x| ^ q) ^ (1 / q)) :=
        mul_le_mul_of_nonneg_left hholder h2
    _ = (((2 ^ n : ℝ)⁻¹) ^ (1 / p) * (∑ x : BoolCube n, |f x| ^ p) ^ (1 / p)) *
        (((2 ^ n : ℝ)⁻¹) ^ (1 / q) * (∑ x : BoolCube n, |g x| ^ q) ^ (1 / q)) := by
        conv_lhs => rw [h1]
        ring
    _ = ((2 ^ n : ℝ)⁻¹ * ∑ x : BoolCube n, |f x| ^ p) ^ (1 / p) *
        ((2 ^ n : ℝ)⁻¹ * ∑ x : BoolCube n, |g x| ^ q) ^ (1 / q) := by
        rw [Real.mul_rpow h2 (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _),
            Real.mul_rpow h2 (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)]

/-- Two-coordinate `ℓ^r` Minkowski inequality (`r ≥ 1`) for finite sums of nonnegative pairs. -/
private lemma minkowski_two_finset {ι : Type*} (s : Finset ι) {r : ℝ} (hr : 1 ≤ r)
    (u v : ι → ℝ) (hu : ∀ i ∈ s, 0 ≤ u i) (hv : ∀ i ∈ s, 0 ≤ v i) :
    ((∑ i ∈ s, u i) ^ r + (∑ i ∈ s, v i) ^ r) ^ (1 / r) ≤
      ∑ i ∈ s, (u i ^ r + v i ^ r) ^ (1 / r) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hr0 : r ≠ 0 := by linarith
    simp [Real.zero_rpow hr0, Real.zero_rpow (inv_ne_zero hr0)]
  | insert a s ha ih =>
    have hua : 0 ≤ u a := hu a (Finset.mem_insert_self a s)
    have hva : 0 ≤ v a := hv a (Finset.mem_insert_self a s)
    have hus : ∀ i ∈ s, 0 ≤ u i := fun i hi => hu i (Finset.mem_insert_of_mem hi)
    have hvs : ∀ i ∈ s, 0 ≤ v i := fun i hi => hv i (Finset.mem_insert_of_mem hi)
    have hsum_u : 0 ≤ ∑ i ∈ s, u i := Finset.sum_nonneg hus
    have hsum_v : 0 ≤ ∑ i ∈ s, v i := Finset.sum_nonneg hvs
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    have h2 := Real.Lp_add_le (Finset.univ : Finset Bool)
      (fun b => if b then u a else v a)
      (fun b => if b then ∑ i ∈ s, u i else ∑ i ∈ s, v i) hr
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true] at h2
    rw [abs_of_nonneg (add_nonneg hua hsum_u), abs_of_nonneg (add_nonneg hva hsum_v),
        abs_of_nonneg hua, abs_of_nonneg hva, abs_of_nonneg hsum_u, abs_of_nonneg hsum_v] at h2
    linarith [ih hus hvs]

/-- Core 1D inequality for two-point Bonami–Beckner (`p ∈ (1, 2]`, `x ∈ [0, 1]`):
    `(1 + (p - 1) x^2)^(p / 2) ≤ ((1 + x)^p + (1 - x)^p) / 2`. -/
private lemma two_point_bonami_beckner_unit {p x : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (1 + (p - 1) * x ^ 2) ^ (p / 2) ≤ ((1 + x) ^ p + (1 - x) ^ p) / 2 := by
  have hstep1 : (1 + (p - 1) * x ^ 2) ^ (p / 2) ≤ 1 + p * (p - 1) / 2 * x ^ 2 := by
    have ham := Real.geom_mean_le_arith_mean2_weighted
      (show (0 : ℝ) ≤ p / 2 by linarith)
      (show (0 : ℝ) ≤ 1 - p / 2 by linarith)
      (show (0 : ℝ) ≤ 1 + (p - 1) * x ^ 2 by nlinarith [sq_nonneg x])
      (show (0 : ℝ) ≤ 1 by norm_num)
      (by ring)
    rw [Real.one_rpow, mul_one] at ham
    linarith
  have hstep2 : 1 + p * (p - 1) / 2 * x ^ 2 ≤ ((1 + x) ^ p + (1 - x) ^ p) / 2 := by
    let g : ℝ → ℝ := fun t => ((1 + t) ^ p + (1 - t) ^ p) / 2 - (1 + p * (p - 1) / 2 * t ^ 2)
    let g' : ℝ → ℝ := fun t => (p / 2) * ((1 + t) ^ (p - 1) - (1 - t) ^ (p - 1)) - p * (p - 1) * t
    have hg_cont : ContinuousOn g (Set.Icc 0 1) := by
      have hc1 : ContinuousOn (fun t : ℝ => (1 + t) ^ p) (Set.Icc 0 1) :=
        (continuous_const.add continuous_id).continuousOn.rpow_const fun t _ => Or.inr (by linarith)
      have hc2 : ContinuousOn (fun t : ℝ => (1 - t) ^ p) (Set.Icc 0 1) :=
        (continuous_const.sub continuous_id).continuousOn.rpow_const fun t _ => Or.inr (by linarith)
      exact ((hc1.add hc2).div_const 2).sub
        (continuousOn_const.add (continuousOn_const.mul (continuousOn_pow 2)))
    have hg_deriv : ∀ t ∈ Set.Ico (0 : ℝ) 1, HasDerivAt g (g' t) t := by
      intro t ht
      have h1 : HasDerivAt (fun s => (1 + s) ^ p) (p * (1 + t) ^ (p - 1)) t := by
        simpa [one_mul] using ((hasDerivAt_id t).const_add 1).rpow_const (p := p)
          (Or.inl (ne_of_gt (by change 0 < 1 + t; linarith [ht.1])))
      have h2 : HasDerivAt (fun s => (1 - s) ^ p) (-(p * (1 - t) ^ (p - 1))) t := by
        simpa [neg_one_mul, mul_assoc] using ((hasDerivAt_id t).const_sub 1).rpow_const (p := p)
          (Or.inl (ne_of_gt (by change 0 < 1 - t; linarith [ht.2])))
      have h3 : HasDerivAt (fun s => 1 + p * (p - 1) / 2 * s ^ 2)
          (0 + p * (p - 1) / 2 * (2 * t ^ 1)) t :=
        (hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_pow 2 t).const_mul (p * (p - 1) / 2))
      convert ((h1.add h2).div_const 2).sub h3 using 1
      dsimp [g']; ring
    have hg'_deriv : ∀ t ∈ Set.Ico (0 : ℝ) 1,
        HasDerivAt g' ((p * (p - 1) / 2) * ((1 + t) ^ (p - 2) + (1 - t) ^ (p - 2) - 2)) t := by
      intro t ht
      have h1 : HasDerivAt (fun s => (1 + s) ^ (p - 1)) ((p - 1) * (1 + t) ^ (p - 1 - 1)) t := by
        simpa [one_mul] using ((hasDerivAt_id t).const_add 1).rpow_const (p := p - 1)
          (Or.inl (ne_of_gt (by change 0 < 1 + t; linarith [ht.1])))
      have h2 : HasDerivAt (fun s => (1 - s) ^ (p - 1)) ((1 - p) * (1 - t) ^ (p - 1 - 1)) t := by
        simpa [neg_one_mul, mul_assoc] using ((hasDerivAt_id t).const_sub 1).rpow_const (p := p - 1)
          (Or.inl (ne_of_gt (by change 0 < 1 - t; linarith [ht.2])))
      have h3 : HasDerivAt (fun s => p * (p - 1) * s) (p * (p - 1) * 1) t :=
        (hasDerivAt_id t).const_mul (p * (p - 1))
      convert ((h1.sub h2).const_mul (p / 2)).sub h3 using 1
      ring_nf
    have hg'_nonneg : ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 ≤ g' t := by
      intro t ht
      have hmono : MonotoneOn g' (Set.Icc 0 t) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        · exact fun s hs => (hg'_deriv s ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩).continuousAt.continuousWithinAt
        · intro s hs
          rw [interior_Icc] at hs
          exact (hg'_deriv s ⟨le_of_lt hs.1, lt_trans hs.2 ht.2⟩).differentiableAt.differentiableWithinAt
        · intro s hs
          rw [interior_Icc] at hs
          have hs' : s ∈ Set.Ico (0 : ℝ) 1 := ⟨le_of_lt hs.1, lt_trans hs.2 ht.2⟩
          rw [(hg'_deriv s hs').deriv]
          have hpos1 : 0 < 1 + s := by linarith [hs.1]
          have hpos2 : 0 < 1 - s := by linarith [hs'.2]
          have hu : 0 ≤ (1 + s) ^ (p - 2) := (Real.rpow_pos_of_pos hpos1 _).le
          have hv : 0 ≤ (1 - s) ^ (p - 2) := (Real.rpow_pos_of_pos hpos2 _).le
          have ham : 2 * Real.sqrt ((1 + s) ^ (p - 2) * (1 - s) ^ (p - 2)) ≤
              (1 + s) ^ (p - 2) + (1 - s) ^ (p - 2) := by
            have hsq := sq_nonneg (Real.sqrt ((1 + s) ^ (p - 2)) - Real.sqrt ((1 - s) ^ (p - 2)))
            rw [Real.sqrt_mul hu]
            nlinarith [Real.sq_sqrt hu, Real.sq_sqrt hv]
          have hprod : (1 + s) ^ (p - 2) * (1 - s) ^ (p - 2) = (1 - s ^ 2) ^ (p - 2) := by
            rw [← Real.mul_rpow hpos1.le hpos2.le]
            congr 1; ring
          have hge1 : 1 ≤ (1 - s ^ 2) ^ (p - 2) := by
            have hlt1 : 1 - s ^ 2 ≤ 1 := by nlinarith [sq_nonneg s]
            have hgt0 : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs'.2]
            exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hgt0 hlt1 (by linarith)
          have hsqrt : 1 ≤ Real.sqrt ((1 + s) ^ (p - 2) * (1 - s) ^ (p - 2)) := by
            rw [hprod]
            exact Real.one_le_sqrt.mpr hge1
          have hcoeff : 0 ≤ p * (p - 1) / 2 := by nlinarith
          nlinarith
      have h0 := hmono (Set.left_mem_Icc.mpr ht.1) (Set.right_mem_Icc.mpr ht.1) ht.1
      have hg0 : g' 0 = 0 := by simp [g']
      linarith
    have hg_mono : MonotoneOn g (Set.Icc 0 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hg_cont
      · intro t ht
        rw [interior_Icc] at ht
        exact (hg_deriv t ⟨le_of_lt ht.1, ht.2⟩).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hg_deriv t ⟨le_of_lt ht.1, ht.2⟩).deriv]
        exact hg'_nonneg t ⟨le_of_lt ht.1, ht.2⟩
    have hgx := hg_mono (Set.left_mem_Icc.mpr (by norm_num)) ⟨hx0, hx1⟩ hx0
    have hg0 : g 0 = 0 := by simp [g]
    dsimp [g] at hgx hg0
    linarith
  exact le_trans hstep1 hstep2

/-- Two-point Bonami–Beckner inequality for all `a, b : ℝ`, `p ∈ (1, 2]`, `|τ| ≤ √(p - 1)`. -/
lemma two_point_bonami_beckner {p τ : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hτ : |τ| ≤ Real.sqrt (p - 1)) (a b : ℝ) :
    (a ^ 2 + τ ^ 2 * b ^ 2) ^ (p / 2) ≤ (|a + b| ^ p + |a - b| ^ p) / 2 := by
  have hτ2 : τ ^ 2 ≤ p - 1 := by
    have h1 : τ ^ 2 = |τ| ^ 2 := (sq_abs τ).symm
    rw [h1]
    calc |τ| ^ 2 ≤ (Real.sqrt (p - 1)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hτ 2
      _ = p - 1 := Real.sq_sqrt (by linarith)
  have hmono : (a ^ 2 + τ ^ 2 * b ^ 2) ^ (p / 2) ≤ (a ^ 2 + (p - 1) * b ^ 2) ^ (p / 2) :=
    Real.rpow_le_rpow (by positivity) (by nlinarith [sq_nonneg b]) (by linarith)
  refine le_trans hmono ?_
  -- Reduce to `|b| ≤ |a|` by symmetry
  suffices hmain : ∀ u v : ℝ, |v| ≤ |u| →
      (u ^ 2 + (p - 1) * v ^ 2) ^ (p / 2) ≤ (|u + v| ^ p + |u - v| ^ p) / 2 by
    rcases le_total |b| |a| with hba | hab
    · exact hmain a b hba
    · have hswap : a ^ 2 + (p - 1) * b ^ 2 ≤ b ^ 2 + (p - 1) * a ^ 2 := by
        have hsq : a ^ 2 ≤ b ^ 2 := by rw [← sq_abs a, ← sq_abs b]; exact pow_le_pow_left₀ (abs_nonneg _) hab 2
        nlinarith
      calc
        (a ^ 2 + (p - 1) * b ^ 2) ^ (p / 2)
          ≤ (b ^ 2 + (p - 1) * a ^ 2) ^ (p / 2) :=
            Real.rpow_le_rpow (by nlinarith [sq_nonneg a, sq_nonneg b]) hswap (by linarith)
        _ ≤ (|b + a| ^ p + |b - a| ^ p) / 2 := hmain b a hab
        _ = (|a + b| ^ p + |a - b| ^ p) / 2 := by rw [add_comm b a, abs_sub_comm b a]
  intro u v hvu
  by_cases hu : u = 0
  · subst hu
    have hv : v = 0 := abs_eq_zero.mp (le_antisymm (by simpa using hvu) (abs_nonneg v))
    subst hv
    simp [Real.zero_rpow (by linarith : p / 2 ≠ 0), Real.zero_rpow (by linarith : p ≠ 0)]
  · have hu_pos : 0 < |u| := abs_pos.mpr hu
    let x := |v| / |u|
    have hx0 : 0 ≤ x := div_nonneg (abs_nonneg v) hu_pos.le
    have hx1 : x ≤ 1 := (div_le_one hu_pos).mpr hvu
    have hunit := two_point_bonami_beckner_unit hp1 hp2 hx0 hx1
    have hscale := mul_le_mul_of_nonneg_left hunit (Real.rpow_nonneg hu_pos.le p)
    have hlhs : |u| ^ p * (1 + (p - 1) * x ^ 2) ^ (p / 2) = (u ^ 2 + (p - 1) * v ^ 2) ^ (p / 2) := by
      have hu2 : |u| ^ p = (|u| ^ 2) ^ (p / 2) := by
        rw [← Real.rpow_natCast |u| 2, ← Real.rpow_mul hu_pos.le]
        congr 1; ring
      rw [hu2, ← Real.mul_rpow (sq_nonneg |u|) (by nlinarith [sq_nonneg x])]
      congr 1
      dsimp [x]
      have hne : |u| ≠ 0 := hu_pos.ne'
      field_simp [hne]
      rw [sq_abs, sq_abs]
    have hrhs : |u| ^ p * (((1 + x) ^ p + (1 - x) ^ p) / 2) =
        (|u + v| ^ p + |u - v| ^ p) / 2 := by
      have hmul : |u| ^ p * ((1 + x) ^ p + (1 - x) ^ p) =
          (|u| + |v|) ^ p + (|u| - |v|) ^ p := by
        rw [mul_add, ← Real.mul_rpow hu_pos.le (by linarith),
            ← Real.mul_rpow hu_pos.le (by linarith)]
        dsimp [x]
        have hne : |u| ≠ 0 := hu_pos.ne'
        have h1 : |u| * (1 + |v| / |u|) = |u| + |v| := by field_simp [hne]
        have h2 : |u| * (1 - |v| / |u|) = |u| - |v| := by field_simp [hne]
        rw [h1, h2]
      have hpair : (|u| + |v|) ^ p + (|u| - |v|) ^ p = |u + v| ^ p + |u - v| ^ p := by
        rcases le_or_gt 0 u with hu' | hu' <;> rcases le_or_gt 0 v with hv' | hv'
        · rw [abs_of_nonneg hu', abs_of_nonneg hv'] at hvu ⊢
          rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        · rw [abs_of_nonneg hu', abs_of_neg hv'] at hvu ⊢
          rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
            sub_neg_eq_add, ← sub_eq_add_neg, add_comm]
        · rw [abs_of_neg hu', abs_of_nonneg hv'] at hvu ⊢
          have h1 : |u + v| = -u - v := by rw [abs_of_nonpos (by linarith)]; ring
          have h2 : |u - v| = -u + v := by rw [abs_of_nonpos (by linarith)]; ring
          rw [h1, h2, add_comm]
        · rw [abs_of_neg hu', abs_of_neg hv'] at hvu ⊢
          have h1 : |u + v| = -u + -v := by rw [abs_of_nonpos (by linarith)]; ring
          have h2 : |u - v| = -u - -v := by rw [abs_of_nonpos (by linarith)]; ring
          rw [h1, h2]
      calc
        |u| ^ p * (((1 + x) ^ p + (1 - x) ^ p) / 2)
          = (|u| ^ p * ((1 + x) ^ p + (1 - x) ^ p)) / 2 := by ring
        _ = ((|u| + |v|) ^ p + (|u| - |v|) ^ p) / 2 := by rw [hmul]
        _ = (|u + v| ^ p + |u - v| ^ p) / 2 := by rw [hpair]
    linarith

/-- Splitting `expect` on `BoolCube (n + 1)` into first coordinate and tail. -/
private lemma expect_succ {n : ℕ} (f : BoolCube (n + 1) → ℝ) :
    expect f = (expect (fun y : BoolCube n => f (Fin.cons true y)) +
                expect (fun y : BoolCube n => f (Fin.cons false y))) / 2 := by
  unfold expect
  let e : Bool × BoolCube n ≃ BoolCube (n + 1) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun x => (x 0, fun i => x i.succ)
      left_inv := fun ⟨b, y⟩ => by
        ext
        · simp
        · simp
      right_inv := fun x => by
        funext i
        refine Fin.cases ?_ ?_ i <;> simp }
  rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type, Fintype.sum_bool]
  dsimp [e]
  rw [pow_succ, mul_inv]
  ring

/-- Factorization of `noiseOp` on `BoolCube (n + 1)` along the first coordinate. -/
private lemma noiseOp_succ {n : ℕ} (τ : ℝ) (f : BoolCube (n + 1) → ℝ)
    (b : Bool) (y : BoolCube n) :
    noiseOp τ f (Fin.cons b y) =
      noiseOp τ (fun z => (f (Fin.cons true z) + f (Fin.cons false z)) / 2 +
        bitSign b * τ * ((f (Fin.cons true z) - f (Fin.cons false z)) / 2)) y := by
  unfold noiseOp
  rw [expect_succ]
  have hprod : ∀ (c : Bool) (z : BoolCube n),
      (∏ i : Fin (n + 1), (1 + τ * bitSign ((Fin.cons b y : BoolCube (n + 1)) i) *
          bitSign ((Fin.cons c z : BoolCube (n + 1)) i))) =
        (1 + τ * bitSign b * bitSign c) *
          (∏ i : Fin n, (1 + τ * bitSign (y i) * bitSign (z i))) := by
    intro c z
    rw [Fin.prod_univ_succ]
    simp
  simp_rw [hprod]
  rw [← expect_add, div_eq_mul_inv, ← expect_mul_right]
  congr 1; funext z
  cases b <;> simp [bitSign] <;> ring

/-- **Bonami–Beckner hypercontractivity (`L^p → L^2`)**: for `1 < p ≤ 2` and `|τ| ≤ √(p - 1)`,
    `‖T_τ f‖_2 ≤ ‖f‖_p`. -/
theorem noiseOp_l2_le_lp {n : ℕ} {p τ : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hτ : |τ| ≤ Real.sqrt (p - 1)) (f : BoolCube n → ℝ) :
    lpNorm 2 (noiseOp τ f) ≤ lpNorm p f := by
  induction n with
  | zero =>
    have hconst : ∀ x : BoolCube 0, noiseOp τ f x = f x := by
      intro x
      unfold noiseOp expect
      simp only [pow_zero, inv_one, one_mul, Finset.univ_unique, Finset.sum_singleton,
        Finset.univ_eq_empty, Finset.prod_empty]
      congr 1
      exact Subsingleton.elim _ x
    rw [show noiseOp τ f = f from funext hconst]
    unfold lpNorm expect
    simp only [pow_zero, inv_one, one_mul, Finset.univ_unique, Finset.sum_singleton]
    have hp0 : p ≠ 0 := by linarith
    rw [← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (abs_nonneg _)]
    rw [mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), mul_one_div_cancel hp0]
  | succ n ih =>
    -- Define the 1-coordinate noise slice g_b(z) = a(z) + bitSign b * τ * d(z)
    let a : BoolCube n → ℝ := fun z => (f (Fin.cons true z) + f (Fin.cons false z)) / 2
    let d : BoolCube n → ℝ := fun z => (f (Fin.cons true z) - f (Fin.cons false z)) / 2
    let gT : BoolCube n → ℝ := fun z => a z + τ * d z
    let gF : BoolCube n → ℝ := fun z => a z - τ * d z
    have hstep_sq : expect (fun x : BoolCube (n + 1) => (noiseOp τ f x) ^ 2) =
        (expect (fun y => (noiseOp τ gT y) ^ 2) + expect (fun y => (noiseOp τ gF y) ^ 2)) / 2 := by
      rw [expect_succ]
      congr 2
      · congr 1; funext y; rw [noiseOp_succ]; simp [gT, a, d]
      · congr 1; funext y; rw [noiseOp_succ]; congr 1; congr 1; funext z; simp [gF, a, d]; ring
    have hihT : expect (fun y => (noiseOp τ gT y) ^ 2) ≤ (lpNorm p gT) ^ 2 := by
      rw [← lpNorm_two_sq]; exact pow_le_pow_left₀ (lpNorm_nonneg 2 _) (ih gT) 2
    have hihF : expect (fun y => (noiseOp τ gF y) ^ 2) ≤ (lpNorm p gF) ^ 2 := by
      rw [← lpNorm_two_sq]; exact pow_le_pow_left₀ (lpNorm_nonneg 2 _) (ih gF) 2
    -- Apply Minkowski for r = 2 / p ≥ 1
    let r : ℝ := 2 / p
    have hr : 1 ≤ r := (one_le_div (by linarith)).mpr hp2
    have hr_pos : 0 < r := by positivity
    have hlp_pow : ∀ h : BoolCube n → ℝ, (lpNorm p h) ^ 2 = (expect (fun z => |h z| ^ p)) ^ r := by
      intro h
      unfold lpNorm
      rw [← Real.rpow_natCast, ← Real.rpow_mul (expect_nonneg fun z => Real.rpow_nonneg (abs_nonneg _) _)]
      congr 1; dsimp [r]; ring
    have hmink : ((expect (fun z => |gT z| ^ p)) ^ r + (expect (fun z => |gF z| ^ p)) ^ r) ^ (1 / r) ≤
        expect (fun z => ((|gT z| ^ p) ^ r + (|gF z| ^ p) ^ r) ^ (1 / r)) := by
      unfold expect
      have h2pos : (0 : ℝ) < (2 ^ n : ℝ)⁻¹ := by positivity
      have h2r : (((2 ^ n : ℝ)⁻¹ * ∑ z, |gT z| ^ p) ^ r + ((2 ^ n : ℝ)⁻¹ * ∑ z, |gF z| ^ p) ^ r) ^ (1 / r) =
          (2 ^ n : ℝ)⁻¹ * ((∑ z, |gT z| ^ p) ^ r + (∑ z, |gF z| ^ p) ^ r) ^ (1 / r) := by
        rw [Real.mul_rpow h2pos.le (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _),
            Real.mul_rpow h2pos.le (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _),
            ← mul_add, Real.mul_rpow (Real.rpow_nonneg h2pos.le r)
              (add_nonneg (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) _)
                (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) _)),
            ← Real.rpow_mul h2pos.le, mul_one_div_cancel hr_pos.ne', Real.rpow_one]
      rw [h2r]
      exact mul_le_mul_of_nonneg_left
        (minkowski_two_finset Finset.univ hr (fun z => |gT z| ^ p) (fun z => |gF z| ^ p)
          (fun z _ => Real.rpow_nonneg (abs_nonneg _) _)
          (fun z _ => Real.rpow_nonneg (abs_nonneg _) _))
        h2pos.le
    -- Simplify each summand and apply the two-point inequality
    have hpoint : ∀ z : BoolCube n,
        (((|gT z| ^ p) ^ r + (|gF z| ^ p) ^ r) / 2) ^ (1 / r) ≤
          (|f (Fin.cons true z)| ^ p + |f (Fin.cons false z)| ^ p) / 2 := by
      intro z
      have hp1r : 1 / r = p / 2 := by dsimp [r]; field_simp
      have hT : (|gT z| ^ p) ^ r = (gT z) ^ 2 := by
        rw [← Real.rpow_mul (abs_nonneg _)]
        have hpr : p * r = ((2 : ℕ) : ℝ) := by dsimp [r]; field_simp
        rw [hpr, Real.rpow_natCast, sq_abs]
      have hF : (|gF z| ^ p) ^ r = (gF z) ^ 2 := by
        rw [← Real.rpow_mul (abs_nonneg _)]
        have hpr : p * r = ((2 : ℕ) : ℝ) := by dsimp [r]; field_simp
        rw [hpr, Real.rpow_natCast, sq_abs]
      have havg : ((gT z) ^ 2 + (gF z) ^ 2) / 2 = (a z) ^ 2 + τ ^ 2 * (d z) ^ 2 := by
        dsimp [gT, gF]; ring
      rw [hT, hF, havg, hp1r]
      have h2pt := two_point_bonami_beckner hp1 hp2 hτ (a z) (d z)
      have hab1 : a z + d z = f (Fin.cons true z) := by dsimp [a, d]; ring
      have hab2 : a z - d z = f (Fin.cons false z) := by dsimp [a, d]; ring
      rwa [hab1, hab2] at h2pt
    -- Combine
    have hnonneg_sum : 0 ≤ (expect (fun z => |gT z| ^ p)) ^ r + (expect (fun z => |gF z| ^ p)) ^ r :=
      add_nonneg (Real.rpow_nonneg (expect_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) _)
        (Real.rpow_nonneg (expect_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) _)
    have hcombined : (expect (fun x : BoolCube (n + 1) => (noiseOp τ f x) ^ 2)) ^ (1 / r) ≤
        expect (fun x : BoolCube (n + 1) => |f x| ^ p) := by
      calc
        (expect (fun x : BoolCube (n + 1) => (noiseOp τ f x) ^ 2)) ^ (1 / r)
          ≤ (((expect (fun z => |gT z| ^ p)) ^ r + (expect (fun z => |gF z| ^ p)) ^ r) / 2) ^ (1 / r) := by
            rw [hstep_sq]
            refine Real.rpow_le_rpow
              (div_nonneg (add_nonneg (expect_nonneg fun _ => sq_nonneg _)
                (expect_nonneg fun _ => sq_nonneg _)) (by norm_num)) ?_ (by positivity)
            rw [← hlp_pow gT, ← hlp_pow gF]
            linarith [hihT, hihF]
        _ = ((expect (fun z => |gT z| ^ p)) ^ r + (expect (fun z => |gF z| ^ p)) ^ r) ^ (1 / r) /
              (2 : ℝ) ^ (1 / r) :=
            Real.div_rpow hnonneg_sum (by norm_num) (1 / r)
        _ ≤ expect (fun z => ((|gT z| ^ p) ^ r + (|gF z| ^ p) ^ r) ^ (1 / r)) / (2 : ℝ) ^ (1 / r) :=
            div_le_div_of_nonneg_right hmink (Real.rpow_nonneg (by norm_num) _)
        _ = expect (fun z => (((|gT z| ^ p) ^ r + (|gF z| ^ p) ^ r) / 2) ^ (1 / r)) := by
            rw [div_eq_mul_inv, ← expect_mul_right]
            congr 1; funext z
            rw [Real.div_rpow
              (add_nonneg (Real.rpow_nonneg (Real.rpow_nonneg (abs_nonneg _) _) _)
                (Real.rpow_nonneg (Real.rpow_nonneg (abs_nonneg _) _) _)) (by norm_num) (1 / r),
              ← div_eq_mul_inv]
        _ ≤ expect (fun z => (|f (Fin.cons true z)| ^ p + |f (Fin.cons false z)| ^ p) / 2) :=
            expect_mono hpoint
        _ = expect (fun x : BoolCube (n + 1) => |f x| ^ p) := by
            rw [expect_succ, ← expect_add, div_eq_mul_inv, ← expect_mul_right]
            simp only [div_eq_mul_inv]
    -- Take p-th root of both sides
    have hfinal := Real.rpow_le_rpow
      (Real.rpow_nonneg (expect_nonneg fun x => sq_nonneg _) _)
      hcombined (show (0 : ℝ) ≤ 1 / p by positivity)
    rw [← Real.rpow_mul (expect_nonneg fun x => sq_nonneg _)] at hfinal
    have hexp : 1 / r * (1 / p) = 1 / 2 := by dsimp [r]; field_simp
    rw [hexp] at hfinal
    calc
      lpNorm 2 (noiseOp τ f)
        = (expect (fun x => (noiseOp τ f x) ^ 2)) ^ (1 / 2 : ℝ) := by
          unfold lpNorm
          congr 1; congr 1; funext x
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
      _ ≤ lpNorm p f := hfinal

/-- **Bonami–Beckner hypercontractivity (`L^2 → L^q`)**: for `q ≥ 2` and `|τ| ≤ 1 / √(q - 1)`,
    `‖T_τ f‖_q ≤ ‖f‖_2`. -/
theorem noiseOp_lq_le_l2 {n : ℕ} {q τ : ℝ} (hq : 2 ≤ q)
    (hτ : |τ| ≤ 1 / Real.sqrt (q - 1)) (f : BoolCube n → ℝ) :
    lpNorm q (noiseOp τ f) ≤ lpNorm 2 f := by
  let g := noiseOp τ f
  by_cases hg0 : expect (fun x => |g x| ^ q) = 0
  · unfold lpNorm
    change (expect (fun x => |g x| ^ q)) ^ (1 / q) ≤ _
    rw [hg0, Real.zero_rpow (by positivity : (1 / q : ℝ) ≠ 0)]
    exact lpNorm_nonneg 2 f
  · have hg_pos : 0 < expect (fun x => |g x| ^ q) :=
      lt_of_le_of_ne (expect_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _) (Ne.symm hg0)
    let p : ℝ := q / (q - 1)
    have hp1 : 1 < p := by
      dsimp [p]; rw [one_lt_div (by linarith)]; linarith
    have hp2 : p ≤ 2 := by
      dsimp [p]; rw [div_le_iff₀ (by linarith)]; linarith
    have hp_sub : p - 1 = 1 / (q - 1) := by
      dsimp [p]; field_simp [show q - 1 ≠ 0 by linarith]; ring
    have hτp : |τ| ≤ Real.sqrt (p - 1) := by
      rw [hp_sub, Real.sqrt_div (by norm_num), Real.sqrt_one]
      exact hτ
    -- Dual witness h(x) = sgn(g(x)) * |g(x)|^(q - 1)
    let h : BoolCube n → ℝ := fun x => (if 0 ≤ g x then 1 else -1) * |g x| ^ (q - 1)
    have hgh : ∀ x, g x * h x = |g x| ^ q := by
      intro x
      dsimp [h]
      have hsign : g x * (if 0 ≤ g x then (1 : ℝ) else -1) = |g x| := by
        split_ifs with hx
        · rw [mul_one, abs_of_nonneg hx]
        · rw [mul_neg_one, abs_of_neg (not_le.mp hx)]
      calc
        g x * ((if 0 ≤ g x then (1 : ℝ) else -1) * |g x| ^ (q - 1))
          = |g x| * |g x| ^ (q - 1) := by rw [← mul_assoc, hsign]
        _ = |g x| ^ (1 : ℝ) * |g x| ^ (q - 1) := by rw [Real.rpow_one]
        _ = |g x| ^ q := by
            by_cases hgx : g x = 0
            · simp [hgx, Real.zero_rpow (by linarith : q ≠ 0)]
            · rw [← Real.rpow_add (abs_pos.mpr hgx)]; ring_nf
    have hhp : ∀ x, |h x| ^ p = |g x| ^ q := by
      intro x
      dsimp [h]
      rw [abs_mul]
      have h1 : |if 0 ≤ g x then (1 : ℝ) else -1| = 1 := by split_ifs <;> norm_num
      rw [h1, one_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
          ← Real.rpow_mul (abs_nonneg _)]
      have hqp : (q - 1) * p = q := by dsimp [p]; field_simp [show q - 1 ≠ 0 by linarith]
      rw [hqp]
    have hdual : expect (fun x => |g x| ^ q) ≤ lpNorm 2 f * lpNorm p h := by
      calc
        expect (fun x => |g x| ^ q)
          = expect (fun x => g x * h x) := by congr 1; funext x; exact (hgh x).symm
        _ = expect (fun x => f x * noiseOp τ h x) := (noiseOp_selfAdjoint τ f h).symm
        _ ≤ |expect (fun x => f x * noiseOp τ h x)| := le_abs_self _
        _ ≤ lpNorm 2 f * lpNorm 2 (noiseOp τ h) := abs_expect_mul_le_lpNorm_two f _
        _ ≤ lpNorm 2 f * lpNorm p h :=
            mul_le_mul_of_nonneg_left (noiseOp_l2_le_lp hp1 hp2 hτp h) (lpNorm_nonneg 2 f)
    have hlph : lpNorm p h = (expect (fun x => |g x| ^ q)) ^ (1 / p) := by
      unfold lpNorm; congr 1; congr 1; funext x; exact hhp x
    rw [hlph] at hdual
    have hinv : 1 - 1 / p = 1 / q := by
      dsimp [p]; field_simp [show q ≠ 0 by linarith, show q - 1 ≠ 0 by linarith]; ring
    have hdiv := div_le_div_of_nonneg_right hdual (Real.rpow_pos_of_pos hg_pos (1 / p)).le
    rw [mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hg_pos (1 / p)).ne'] at hdiv
    have hlhs : expect (fun x => |g x| ^ q) / expect (fun x => |g x| ^ q) ^ (1 / p) =
        lpNorm q g := by
      unfold lpNorm
      have h1 : expect (fun x => |g x| ^ q) / expect (fun x => |g x| ^ q) ^ (1 / p) =
          expect (fun x => |g x| ^ q) ^ (1 : ℝ) / expect (fun x => |g x| ^ q) ^ (1 / p) := by
        rw [Real.rpow_one]
      rw [h1, ← Real.rpow_sub hg_pos, hinv]
    rwa [← hlhs]

/-- Monotonicity of `L^p` norms on `BoolCube n`: `‖f‖_p ≤ ‖f‖_q` for `0 < p ≤ q`. -/
lemma lpNorm_mono {n : ℕ} {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (f : BoolCube n → ℝ) :
    lpNorm p f ≤ lpNorm q f := by
  rcases eq_or_lt_of_le hpq with rfl | hlt
  · exact le_rfl
  · let r := q / p
    have hr1 : 1 < r := (one_lt_div hp).mpr hlt
    have hrconj : r.HolderConjugate (r / (r - 1)) := Real.holderConjugate_iff.mpr ⟨hr1, by
      field_simp [show r ≠ 0 by linarith, show r - 1 ≠ 0 by linarith]; ring⟩
    have hhold := expect_mul_le_lpNorm_mul_lpNorm hrconj (fun x => |f x| ^ p) (fun _ => (1 : ℝ))
    have hlhs : expect (fun x => |(|f x| ^ p) * 1|) = expect (fun x => |f x| ^ p) := by
      congr 1; funext x; rw [mul_one, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    have hrhs1 : lpNorm r (fun x => |f x| ^ p) = (expect (fun x => |f x| ^ q)) ^ (1 / r) := by
      unfold lpNorm
      congr 1; congr 1; funext x
      rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), ← Real.rpow_mul (abs_nonneg _)]
      have hpr : p * r = q := by dsimp [r]; field_simp [hp.ne']
      rw [hpr]
    have hrhs2 : lpNorm (r / (r - 1)) (fun _ : BoolCube n => (1 : ℝ)) = 1 := by
      unfold lpNorm; simp [expect_const]
    rw [hlhs, hrhs1, hrhs2, mul_one] at hhold
    have hpow := Real.rpow_le_rpow (expect_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _)
      hhold (show (0 : ℝ) ≤ 1 / p by positivity)
    rw [← Real.rpow_mul (expect_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _)] at hpow
    have hexp : 1 / r * (1 / p) = 1 / q := by dsimp [r]; field_simp [hp.ne', (lt_trans hp hlt).ne']
    rw [hexp] at hpow
    exact hpow

end

end InfoTheory.PaperProofs.SymmetricQStabilityOuterRegimes
