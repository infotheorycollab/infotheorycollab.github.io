import InfoTheory.PaperProofs.BinaryDuplicationCapacityRegularitySupport.Density
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.PSeries

/-! # Exact capacity below the threshold, for every alphabet size -/

open scoped BigOperators ENNReal
open Finset Filter Topology MeasureTheory

namespace InfoTheory.PaperProofs.BinaryDuplicationCapacityRegularity

open InfoTheory.Problems.BinaryDuplicationChannel

variable {p : ℝ}

lemma ebfun_le (h0 : 0 < p) (h1 : p < 1) (s : ℕ) : Real.exp (bfun p s) ≤ 1 := by
  obtain ⟨μ, H⟩ := dualData h0 h1
  exact Real.exp_le_one_iff.2 (H.nonpos s)

/-- Partial sums of `e^{b_p}` diverge. -/
lemma partial_diverge (h0 : 0 < p) (h1 : p < 1) (A : ℝ) :
    ∃ N : ℕ, A < ∑ s ∈ range N, Real.exp (bfun p (s + 1)) := by
  obtain ⟨μ, H⟩ := dualData h0 h1
  have hq : 0 < 1 - p := by linarith
  set C := 2 * Real.pi * Real.exp 1 * (p / (1 - p) ^ 2 + 1 / 12) + 1 with hC
  have hC1 : 1 ≤ C := by
    have : 0 ≤ 2 * Real.pi * Real.exp 1 * (p / (1 - p) ^ 2 + 1 / 12) := by positivity
    linarith
  have hC0 : 0 < C := by linarith
  have hlow : ∀ s : ℕ, C⁻¹ * (1 / ((s + 1 : ℕ) : ℝ)) ≤ Real.exp (bfun p (s + 1)) := by
    intro s
    have hs : (1 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) s]
    have hs0 : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := by linarith
    refine le_trans ?_ (Real.exp_le_exp.2 (H.lower h0 h1 s))
    set X := 2 * Real.pi * Real.exp 1 * (((s + 1 : ℕ) : ℝ) * p / (1 - p) ^ 2 + 1 / 12) with hX
    have hX0 : 0 < X := by positivity
    have hXC : X ≤ C * ((s + 1 : ℕ) : ℝ) := by
      have e : C * ((s + 1 : ℕ) : ℝ) - X = 2 * Real.pi * Real.exp 1 * (1 / 12) *
          (((s + 1 : ℕ) : ℝ) - 1) + ((s + 1 : ℕ) : ℝ) := by rw [hC, hX]; ring
      have : 0 ≤ 2 * Real.pi * Real.exp 1 * (1 / 12) * (((s + 1 : ℕ) : ℝ) - 1) :=
        mul_nonneg (by positivity) (by linarith)
      linarith
    have hCs : 1 ≤ C * ((s + 1 : ℕ) : ℝ) := by nlinarith
    rw [← Real.log_le_iff_le_exp (by positivity), one_div, ← mul_inv, Real.log_inv, neg_le_neg_iff]
    have h2 := Real.log_le_log hX0 hXC
    have h3 := Real.log_nonneg hCs
    linarith
  have hd := (Real.tendsto_sum_range_one_div_nat_succ_atTop).const_mul_atTop (inv_pos.2 hC0)
  obtain ⟨N, hN⟩ := (hd.eventually (eventually_gt_atTop A)).exists
  refine ⟨N, hN.trans_le ?_⟩
  rw [mul_sum]
  exact sum_le_sum fun s _ => by have := hlow s; push_cast at this ⊢; exact this

/-- The normalizing series. -/
noncomputable def Zf (p x : ℝ) : ℝ := ∑' s : ℕ, Real.exp (bfun p (s + 1)) * x ^ (s + 1)

lemma Zf_summable (h0 : 0 < p) (h1 : p < 1) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Summable fun s : ℕ => Real.exp (bfun p (s + 1)) * x ^ (s + 1) := by
  refine Summable.of_nonneg_of_le (fun s => by positivity) (fun s => ?_)
    ((summable_nat_add_iff 1).2 (summable_geometric_of_lt_one hx0 hx1))
  have := mul_le_mul_of_nonneg_right (ebfun_le h0 h1 (s + 1)) (pow_nonneg hx0 (s + 1))
  linarith

lemma Zf_strictMono (h0 : 0 < p) (h1 : p < 1) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y < 1) :
    Zf p x < Zf p y := by
  refine Summable.tsum_lt_tsum (i := 0) (fun s => ?_) ?_ (Zf_summable h0 h1 hx (hxy.trans hy))
    (Zf_summable h0 h1 (hx.trans hxy.le) hy)
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy.le _) (Real.exp_pos _).le
  · simpa using mul_lt_mul_of_pos_left hxy (Real.exp_pos (bfun p 1))

lemma Zf_continuousOn (h0 : 0 < p) (h1 : p < 1) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ContinuousOn (Zf p) (Set.Icc 0 x) := by
  refine continuousOn_tsum (u := fun s : ℕ => x ^ (s + 1)) (fun s => by fun_prop)
    ((summable_nat_add_iff 1).2 (summable_geometric_of_lt_one hx0 hx1)) fun s y hy => ?_
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg hy.1 _))]
  have h2 := mul_le_mul (ebfun_le h0 h1 (s + 1)) (pow_le_pow_left₀ hy.1 hy.2 (s + 1))
    (pow_nonneg hy.1 _) zero_le_one
  linarith

/-- **Existence and uniqueness of the root `ρ`**, for weight `e^κ` (`κ = log(m-1)`). -/
theorem exists_unique_root (h0 : 0 < p) (h1 : p < 1) (κ : ℝ) :
    ∃! ρ : ℝ, (0 < ρ ∧ ρ < 1) ∧ HasSum (Qd (bfun p) (Real.exp κ) ρ) 1 := by
  have hQ : ∀ {x : ℝ}, 0 ≤ x → x < 1 →
      (HasSum (Qd (bfun p) (Real.exp κ) x) 1 ↔ Zf p x = Real.exp (-κ)) := by
    intro x hx0 hx1
    have h2 := (Zf_summable h0 h1 hx0 hx1).hasSum.mul_left (Real.exp κ)
    have h3 : (fun s => Real.exp κ * (Real.exp (bfun p (s + 1)) * x ^ (s + 1))) =
        Qd (bfun p) (Real.exp κ) x := by funext s; unfold Qd; ring
    rw [h3] at h2
    have h4 : Real.exp κ * Real.exp (-κ) = 1 := by rw [← Real.exp_add]; simp
    constructor
    · intro h
      have := h2.unique h
      apply mul_left_cancel₀ (Real.exp_pos κ).ne'
      rw [h4]; exact this
    · intro h
      have h5 : Real.exp κ * Zf p x = 1 := by rw [h, h4]
      exact h5 ▸ h2
  obtain ⟨N, hN⟩ := partial_diverge h0 h1 (Real.exp (-κ))
  have hc : Continuous fun x : ℝ => ∑ s ∈ range N, Real.exp (bfun p (s + 1)) * x ^ (s + 1) := by
    fun_prop
  have hev : ∀ᶠ x in 𝓝[<] (1 : ℝ), Real.exp (-κ) <
      ∑ s ∈ range N, Real.exp (bfun p (s + 1)) * x ^ (s + 1) :=
    (hc.tendsto 1).mono_left nhdsWithin_le_nhds |>.eventually (lt_mem_nhds (by simpa using hN))
  obtain ⟨x₁, hx₁, hx₁0, hx₁1⟩ := (hev.and (Ioo_mem_nhdsLT (zero_lt_one' ℝ))).exists
  have hbig : Real.exp (-κ) < Zf p x₁ := hx₁.trans_le
    ((Zf_summable h0 h1 hx₁0.le hx₁1).sum_le_tsum _ fun s _ => by positivity)
  have hz0 : Zf p 0 = 0 := by simp [Zf]
  obtain ⟨ρ, hρ, hρe⟩ := intermediate_value_Icc hx₁0.le (Zf_continuousOn h0 h1 hx₁0.le hx₁1)
    (show Real.exp (-κ) ∈ Set.Icc (Zf p 0) (Zf p x₁) from ⟨by rw [hz0]; positivity, hbig.le⟩)
  have hρ1 : ρ < 1 := hρ.2.trans_lt hx₁1
  have hρ0 : 0 < ρ := by
    rcases hρ.1.eq_or_lt with h | h
    · rw [← h, hz0] at hρe; exact absurd hρe (Real.exp_pos _).ne
    · exact h
  refine ⟨ρ, ⟨⟨hρ0, hρ1⟩, (hQ hρ0.le hρ1).2 hρe⟩, ?_⟩
  rintro y ⟨⟨y0, y1⟩, hy⟩
  have hy' := (hQ y0.le y1).1 hy
  rcases lt_trichotomy y ρ with h | h | h
  · have := Zf_strictMono h0 h1 y0.le h hρ1; linarith
  · exact h
  · have := Zf_strictMono h0 h1 hρ0.le h y1; linarith

/-- **Exact capacity.**  If the normalizing root satisfies `ρ ≥ 2p` then the capacity equals
`-log ρ / (1 - p)`, and the unique optimal input law has full support. -/
theorem exact_capacity (h0 : 0 < p) (h1 : p < 1) {κ ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hQ : HasSum (Qd (bfun p) (Real.exp κ) ρ) 1) (h2 : 2 * p ≤ ρ) :
    cap κ p = -Real.log ρ / (1 - p) ∧
      ∃ P : PosIntDist, IsOpt κ p P ∧ (∀ r, 0 < P.pmf r) ∧
        (∀ s, out p P s = Qd (bfun p) (Real.exp κ) ρ s) ∧ ∀ P', IsOpt κ p P' → P' = P := by
  obtain ⟨μ, H⟩ := dualData h0 h1
  have hq : 0 < 1 - p := by linarith
  have hB : ∀ r, 0 < Bin p μ (Real.exp κ) ρ r := by
    intro r
    have h3 := H.shifted_pos h0 hρ1 h2 r
    have e : ∫ x, ρ * x * ((ρ * x - p) / (1 - p)) ^ r ∂μ =
        ρ / (1 - p) ^ r * ∫ x, x * (ρ * x - p) ^ r ∂μ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [div_pow]; ring
    unfold Bin
    rw [e]; positivity
  obtain ⟨hc, P, hP, hopt⟩ := H.exact_of_nonneg h0 h1 hρ0 hρ1 hQ fun r => (hB r).le
  refine ⟨hc, P, hopt, fun r => by rw [hP]; exact hB r, fun s => ?_, fun P' hP' =>
    opt_unique h0 h1 hP' hopt⟩
  unfold out; rw [hP]; exact H.Bin_out h1 _ ρ s

/-! ### The threshold -/

/-- `Ψ(p) = Σ_s e^{b_p(s)} (2p)^s`. -/
noncomputable def Psi (p : ℝ) : ℝ := Zf p (2 * p)

/-- The root dominates `2p` iff `Ψ(p) ≤ e^{-κ}`. -/
lemma root_ge_iff (h0 : 0 < p) (h1 : p < 1 / 2) {κ ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hQ : HasSum (Qd (bfun p) (Real.exp κ) ρ) 1) : 2 * p ≤ ρ ↔ Psi p ≤ Real.exp (-κ) := by
  have h1' : p < 1 := by linarith
  have hz : Zf p ρ = Real.exp (-κ) := by
    have h2 := (Zf_summable h0 h1' hρ0.le hρ1).hasSum.mul_left (Real.exp κ)
    have h3 : (fun s => Real.exp κ * (Real.exp (bfun p (s + 1)) * ρ ^ (s + 1))) =
        Qd (bfun p) (Real.exp κ) ρ := by funext s; unfold Qd; ring
    rw [h3] at h2
    have := h2.unique hQ
    apply mul_left_cancel₀ (Real.exp_pos κ).ne'
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]; exact this
  rw [← hz]
  constructor
  · intro h
    rcases h.eq_or_lt with h | h
    · rw [Psi, h]
    · exact (Zf_strictMono h0 h1' (by linarith) h hρ1).le
  · intro h
    by_contra hlt
    push_neg at hlt
    exact absurd h (not_le.2 (Zf_strictMono h0 h1' hρ0.le hlt (by linarith)))

/-- Numerator derivative in `p`. -/
lemma Nn_hasDeriv {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (h0 : 0 < p) (h1 : p < 1) (s : ℕ) :
    HasDerivAt (fun p => Nn p (s + 1) t)
      (((s + 1 : ℕ) : ℝ) * t * ((1 + p * t)⁻¹ ^ (s + 2) - (1 - t) ^ s * (1 - p * t)⁻¹ ^ (s + 2))) p := by
  obtain ⟨t0, t1⟩ := ht
  have a : 1 + p * t ≠ 0 := by positivity
  have b : 1 - p * t ≠ 0 := by nlinarith
  have ha : HasDerivAt (fun p => ((1 + p * t) ^ (s + 1))⁻¹)
      (-(((s + 1 : ℕ) : ℝ) * t * (1 + p * t)⁻¹ ^ (s + 2))) p := by
    have := ((((hasDerivAt_id' p).mul_const t).const_add 1).fun_pow (s + 1)).fun_inv
      (pow_ne_zero _ a)
    refine this.congr_deriv ?_
    rw [Nat.add_sub_cancel, inv_pow]; field_simp; ring
  have hb : HasDerivAt (fun p => ((1 - p * t) ^ (s + 1))⁻¹)
      (((s + 1 : ℕ) : ℝ) * t * (1 - p * t)⁻¹ ^ (s + 2)) p := by
    have := ((((hasDerivAt_id' p).mul_const t).const_sub 1).fun_pow (s + 1)).fun_inv
      (pow_ne_zero _ b)
    refine this.congr_deriv ?_
    rw [Nat.add_sub_cancel, inv_pow]; field_simp; ring
  have := (ha.const_sub 1).fun_add ((hb.const_sub 1).const_mul ((1 - t) ^ s))
  unfold Nn
  rw [Nat.add_sub_cancel]
  exact this.congr_deriv (by ring)

set_option maxHeartbeats 1600000 in
/-- Key pointwise monotonicity: `N_{s}(p) + 2 s p den` is nondecreasing on `(0,1/2]`. -/
lemma Nn_mono {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) {p₁ p₂ : ℝ} (h0 : 0 < p₁) (h12 : p₁ ≤ p₂)
    (h2 : p₂ ≤ 1 / 2) (s : ℕ) :
    -(2 * (p₂ - p₁) * ((s + 1 : ℕ) : ℝ) * (-(t * Real.log (1 - t)))) ≤
      Nn p₂ (s + 1) t - Nn p₁ (s + 1) t := by
  set d := -(t * Real.log (1 - t)) with hd
  have ht' := ht
  obtain ⟨t0, t1⟩ := ht
  have hlog : t ^ 2 / (1 - t / 2) ≤ d := by
    have h3 := Lf_upper (x := 1 - t) (by linarith) (by linarith)
    have h4 := Real.log_neg (by linarith : 0 < 1 - t) (by linarith)
    rw [sub_sub_cancel, Lf] at h3
    have h5 : 1 ≤ ((1 - t) / t + 1 / 2) * (-Real.log (1 - t)) := by
      have := mul_le_mul_of_nonneg_right h3 (by linarith : 0 ≤ -Real.log (1 - t))
      rwa [inv_mul_cancel₀ (by linarith)] at this
    have h6 : (1 - t) / t + 1 / 2 = (1 - t / 2) / t := by field_simp; ring
    rw [h6, div_mul_eq_mul_div, le_div_iff₀ t0] at h5
    rw [div_le_iff₀ (by linarith), hd]; nlinarith
  have hmono : MonotoneOn (fun p => Nn p (s + 1) t + 2 * ((s + 1 : ℕ) : ℝ) * d * p)
      (Set.Icc p₁ p₂) := by
    have hder : ∀ p ∈ Set.Icc p₁ p₂, HasDerivAt
        (fun p => Nn p (s + 1) t + 2 * ((s + 1 : ℕ) : ℝ) * d * p)
        (((s + 1 : ℕ) : ℝ) * t * ((1 + p * t)⁻¹ ^ (s + 2) - (1 - t) ^ s * (1 - p * t)⁻¹ ^ (s + 2)) +
          2 * ((s + 1 : ℕ) : ℝ) * d * 1) p := fun p hp =>
      (Nn_hasDeriv ht' (h0.trans_le hp.1) (by linarith [hp.2]) s).fun_add
        ((hasDerivAt_id' p).const_mul _)
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun p hp => (hder p hp).continuousAt.continuousWithinAt)
      (fun p hp => (hder p (interior_subset hp)).differentiableAt.differentiableWithinAt)
      fun p hp => ?_
    rw [(hder p (interior_subset hp)).deriv]
    have hp := interior_subset hp
    have p0 : 0 < p := h0.trans_le hp.1
    have p2 : p ≤ 1 / 2 := hp.2.trans h2
    have a : 0 < 1 + p * t := by positivity
    have b : 0 < 1 - p * t := by nlinarith
    set y := (1 + p * t)⁻¹ with hy
    set v := (1 - p * t)⁻¹ with hv
    have hy0 : 0 < y := inv_pos.2 a
    have hv0 : 0 < v := inv_pos.2 b
    have hy1 : y ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [mul_pos p0 t0])
    have hyv : y ≤ v := inv_anti₀ b (by nlinarith [mul_pos p0 t0])
    have hz : (1 - t) * v ≤ y := by
      rw [hv, hy, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ b a]
      nlinarith [mul_pos t0 (mul_pos p0 t0), mul_nonneg t0.le (by linarith : 0 ≤ 1 - 2 * p)]
    have hz0 : 0 ≤ (1 - t) * v := mul_nonneg (by linarith) hv0.le
    have e : (1 - t) ^ s * v ^ (s + 2) = ((1 - t) * v) ^ s * v ^ 2 := by rw [mul_pow]; ring
    have k1 : ((1 - t) * v) ^ s * v ^ 2 ≤ y ^ s * v ^ 2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz0 hz s) (by positivity)
    have k2 : y ^ s * (v ^ 2 - y ^ 2) ≤ v ^ 2 - y ^ 2 := by
      have : 0 ≤ v ^ 2 - y ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_right (pow_le_one₀ hy0.le hy1 (n := s)) this
      linarith
    have k3 : t * (v ^ 2 - y ^ 2) ≤ 2 * d := by
      have e1 : v ^ 2 - y ^ 2 = 4 * (p * t) / ((1 - (p * t) ^ 2) ^ 2) := by
        have : (1 - (p * t) ^ 2) = (1 - p * t) * (1 + p * t) := by ring
        rw [this, hv, hy]; field_simp; ring
      set x := t / 2 with hx
      have x0 : 0 < x := by positivity
      have x1 : x < 1 / 2 := by rw [hx]; linarith
      have hptx : p * t ≤ x := by rw [hx]; nlinarith
      have hpt0 : 0 < p * t := by positivity
      have l1 : 0 < 1 - x ^ 2 := by nlinarith
      have l2 : (1 - x ^ 2) ^ 2 ≤ (1 - (p * t) ^ 2) ^ 2 := by
        apply pow_le_pow_left₀ l1.le; nlinarith
      have l3 : 1 - x ≤ (1 - x ^ 2) ^ 2 := by
        have : (1 - x ^ 2) ^ 2 - (1 - x) = (1 - x) * (x * (1 - x - x ^ 2)) := by ring
        have : 0 ≤ (1 - x) * (x * (1 - x - x ^ 2)) :=
          mul_nonneg (by linarith) (mul_nonneg x0.le (by nlinarith))
        linarith
      have l4 : 0 < 1 - x := by linarith
      calc t * (v ^ 2 - y ^ 2) = 4 * (p * t) * t / ((1 - (p * t) ^ 2) ^ 2) := by rw [e1]; ring
        _ ≤ 4 * x * t / (1 - x) := by
            apply div_le_div₀ (by positivity) (by nlinarith) l4 (l3.trans l2)
        _ = 2 * (t ^ 2 / (1 - x)) := by rw [hx]; ring
        _ ≤ 2 * d := by linarith
    have k4 : 0 ≤ ((s + 1 : ℕ) : ℝ) * (t * (y ^ (s + 2) - (1 - t) ^ s * v ^ (s + 2)) + 2 * d) := by
      apply mul_nonneg (Nat.cast_nonneg _)
      have k5 : -(v ^ 2 - y ^ 2) ≤ y ^ (s + 2) - (1 - t) ^ s * v ^ (s + 2) := by
        rw [e, pow_add y s 2]; linarith
      have := mul_le_mul_of_nonneg_left k5 t0.le
      linarith
    linarith
  have := hmono (Set.left_mem_Icc.2 h12) (Set.right_mem_Icc.2 h12) h12
  simp only at this
  linarith

/-- `log p - h(p)` grows faster than `2p` on `(0,1/2]`. -/
lemma log_sub_entropy {p₁ p₂ : ℝ} (h0 : 0 < p₁) (h12 : p₁ < p₂) (h2 : p₂ ≤ 1 / 2) :
    2 * (p₂ - p₁) < (Real.log p₂ - Real.binEntropy p₂) - (Real.log p₁ - Real.binEntropy p₁) := by
  have hder : ∀ p ∈ Set.Icc p₁ p₂, HasDerivAt
      (fun p => Real.log p - Real.binEntropy p - 2 * p)
      (p⁻¹ - (Real.log (1 - p) - Real.log p) - 2 * 1) p := fun p hp => by
    have p0 : 0 < p := h0.trans_le hp.1
    exact ((Real.hasDerivAt_log p0.ne').fun_sub
      (Real.hasDerivAt_binEntropy p0.ne' (by linarith [hp.2]))).fun_sub
        ((hasDerivAt_id' p).const_mul 2)
  have hm : StrictMonoOn (fun p => Real.log p - Real.binEntropy p - 2 * p) (Set.Icc p₁ p₂) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun p hp => (hder p hp).continuousAt.continuousWithinAt) fun p hp => ?_
    rw [interior_Icc] at hp
    rw [(hder p ⟨hp.1.le, hp.2.le⟩).deriv]
    have p0 : 0 < p := h0.trans hp.1
    have p2 : p < 1 / 2 := hp.2.trans_le h2
    have h3 := Real.log_lt_sub_one_of_pos (x := (1 - p) / p) (div_pos (by linarith) p0) (by
      rw [Ne, div_eq_one_iff_eq p0.ne']; linarith)
    rw [Real.log_div (by linarith) p0.ne'] at h3
    have h4 : (1 - p) / p = p⁻¹ - 1 := by field_simp
    rw [h4] at h3; linarith
  have := hm (Set.left_mem_Icc.2 h12.le) (Set.right_mem_Icc.2 h12.le) h12
  simp only at this; linarith

/-- Each summand of `Ψ` is strictly increasing on `(0,1/2]`. -/
lemma Psi_term_lt {p₁ p₂ : ℝ} (h0 : 0 < p₁) (h12 : p₁ < p₂) (h2 : p₂ ≤ 1 / 2) (s : ℕ) :
    Real.exp (bfun p₁ (s + 1)) * (2 * p₁) ^ (s + 1) <
      Real.exp (bfun p₂ (s + 1)) * (2 * p₂) ^ (s + 1) := by
  have hp2 : 0 < p₂ := h0.trans h12
  have hg : -(2 * (p₂ - p₁) * ((s + 1 : ℕ) : ℝ)) ≤ gfun p₂ (s + 1) - gfun p₁ (s + 1) := by
    have i1 := Nn_int h0 (by linarith) (s + 1)
    have i2 := Nn_int hp2 (by linarith) (s + 1)
    unfold gfun
    rw [← integral_sub i2 i1]
    have : -(2 * (p₂ - p₁) * ((s + 1 : ℕ) : ℝ)) =
        ∫ _t in Set.Ioo (0 : ℝ) 1, -(2 * (p₂ - p₁) * ((s + 1 : ℕ) : ℝ)) := by simp
    rw [this]
    refine setIntegral_mono_on (integrable_const _) (i2.sub i1) measurableSet_Ioo fun t ht => ?_
    have hd := den_pos ht
    rw [← sub_div, le_div_iff₀ hd]
    have := Nn_mono ht h0 h12.le h2 s
    linarith
  have hl := log_sub_entropy h0 h12 h2
  have e : ∀ {p : ℝ}, 0 < p → Real.exp (bfun p (s + 1)) * (2 * p) ^ (s + 1) =
      Real.exp (gfun p (s + 1) + ((s + 1 : ℕ) : ℝ) * (Real.log p - Real.binEntropy p +
        Real.log 2)) := by
    intro p hp
    have : (2 * p) ^ (s + 1) = Real.exp (((s + 1 : ℕ) : ℝ) * (Real.log 2 + Real.log p)) := by
      rw [← Real.log_mul (by norm_num) hp.ne', Real.exp_nat_mul, Real.exp_log (by positivity)]
    rw [this, ← Real.exp_add]; congr 1; unfold bfun; ring
  rw [e h0, e hp2, Real.exp_lt_exp]
  have hs : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := by positivity
  nlinarith [mul_lt_mul_of_pos_left hl hs]

/-- **`Ψ` is strictly increasing on `(0,1/2)`.** -/
theorem Psi_strictMono {p₁ p₂ : ℝ} (h0 : 0 < p₁) (h12 : p₁ < p₂) (h2 : p₂ < 1 / 2) :
    Psi p₁ < Psi p₂ :=
  Summable.tsum_lt_tsum (i := 0) (fun s => (Psi_term_lt h0 h12 h2.le s).le)
    (Psi_term_lt h0 h12 h2.le 0)
    (Zf_summable h0 (by linarith) (by linarith) (by linarith))
    (Zf_summable (h0.trans h12) (by linarith) (by linarith) (by linarith))

lemma gfun_continuousOn {a b : ℝ} (ha : 0 < a) (hb : b < 1) (s : ℕ) :
    ContinuousOn (fun p => gfun p s) (Set.Icc a b) := by
  unfold gfun
  refine continuousOn_of_dominated (bound := fun _ => 5 / (1 - b) * (s : ℝ) ^ 2)
    (fun p _ => (Nn_meas p s).aestronglyMeasurable) (fun p hp => ?_) (integrable_const _) ?_
  · refine (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun t ht => ?_)
    refine (Nn_div_bound (ha.trans_le hp.1) (hp.2.trans_lt hb) ht s).trans ?_
    have : 0 < 1 - b := by linarith
    have : 1 - b ≤ 1 - p := by linarith [hp.2]
    gcongr
  · refine (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun t ht => ?_)
    apply ContinuousOn.div_const
    unfold Nn
    have h1 : ∀ p ∈ Set.Icc a b, (1 + p * t) ^ s ≠ 0 := fun p hp => by
      have := ha.trans_le hp.1; have := ht.1; positivity
    have h2 : ∀ p ∈ Set.Icc a b, (1 - p * t) ^ s ≠ 0 := fun p hp => by
      have := ha.trans_le hp.1; have := hp.2
      exact pow_ne_zero _ (by nlinarith [ht.1, ht.2])
    have c1 : ContinuousOn (fun p : ℝ => (1 + p * t) ^ s) (Set.Icc a b) := by fun_prop
    have c2 : ContinuousOn (fun p : ℝ => (1 - p * t) ^ s) (Set.Icc a b) := by fun_prop
    exact (continuousOn_const.sub (c1.inv₀ h1)).add
      (continuousOn_const.mul (continuousOn_const.sub (c2.inv₀ h2)))

lemma term_continuousOn {a b : ℝ} (ha : 0 < a) (hb : b < 1) (s : ℕ) :
    ContinuousOn (fun p => Real.exp (bfun p (s + 1)) * (2 * p) ^ (s + 1)) (Set.Icc a b) := by
  have h1 := gfun_continuousOn ha hb (s + 1)
  have h2 : ContinuousOn (fun p => bfun p (s + 1)) (Set.Icc a b) := by
    unfold bfun
    exact h1.sub (continuousOn_const.mul Real.binEntropy_continuous.continuousOn)
  exact (Real.continuous_exp.comp_continuousOn h2).mul (by fun_prop)

/-- **The threshold.** For every `κ` there is a unique `p⋆ ∈ (0,1/2)` with `Ψ(p⋆) = e^{-κ}`, and
for `p ∈ (0,1/2)` one has `Ψ(p) ≤ e^{-κ}` iff `p ≤ p⋆`. -/
theorem exists_threshold (κ : ℝ) : ∃ ps : ℝ, 0 < ps ∧ ps < 1 / 2 ∧ Psi ps = Real.exp (-κ) ∧
    ∀ p, 0 < p → p < 1 / 2 → (Psi p ≤ Real.exp (-κ) ↔ p ≤ ps) := by
  set E := Real.exp (-κ) with hE
  have hE0 : 0 < E := Real.exp_pos _
  -- small p
  set a := E / (4 * (1 + E)) with ha
  have ha0 : 0 < a := by positivity
  have ha1 : a < 1 / 4 := by rw [ha, div_lt_iff₀ (by positivity)]; linarith
  have hPa : Psi a < E := by
    have hs := (hasSum_geometric_of_lt_one (r := 2 * a) (by linarith) (by linarith)).mul_left (2 * a)
    have h2 : Psi a ≤ 2 * a * (1 - 2 * a)⁻¹ := by
      rw [← hs.tsum_eq]
      refine Summable.tsum_le_tsum (fun s => ?_)
        (Zf_summable ha0 (by linarith) (by linarith) (by linarith)) hs.summable
      have := mul_le_mul_of_nonneg_right (ebfun_le ha0 (by linarith) (s + 1))
        (pow_nonneg (by linarith : 0 ≤ 2 * a) (s + 1))
      rw [one_mul] at this
      exact this.trans (le_of_eq (by ring))
    refine h2.trans_lt ?_
    rw [← div_eq_mul_inv, div_lt_iff₀ (by linarith)]
    have : a * (4 * (1 + E)) = E := by rw [ha]; field_simp
    nlinarith
  -- p near 1/2
  obtain ⟨N, hN⟩ := partial_diverge (p := 1 / 2) (by norm_num) (by norm_num) E
  have hc : ContinuousOn (fun p => ∑ s ∈ range N, Real.exp (bfun p (s + 1)) * (2 * p) ^ (s + 1))
      (Set.Icc a (1 / 2)) := continuousOn_finsetSum _ fun s _ => term_continuousOn ha0 (by norm_num) s
  have hev : ∀ᶠ p in 𝓝[Set.Icc a (1 / 2)] (1 / 2 : ℝ),
      E < ∑ s ∈ range N, Real.exp (bfun p (s + 1)) * (2 * p) ^ (s + 1) :=
    (hc (1 / 2) (Set.right_mem_Icc.2 (by linarith))).eventually (lt_mem_nhds (by
      norm_num at hN ⊢; exact hN))
  have hev2 : ∀ᶠ p in 𝓝[<] (1 / 2 : ℝ),
      E < ∑ s ∈ range N, Real.exp (bfun p (s + 1)) * (2 * p) ^ (s + 1) := by
    have : 𝓝[<] (1 / 2 : ℝ) ≤ 𝓝[Set.Icc a (1 / 2)] (1 / 2 : ℝ) := by
      rw [← nhdsWithin_Ioo_eq_nhdsLT (by linarith : a < 1 / 2)]
      exact nhdsWithin_mono _ Set.Ioo_subset_Icc_self
    exact this hev
  obtain ⟨b, hb, hb1, hb2⟩ := (hev2.and (Ioo_mem_nhdsLT (by linarith : a < 1 / 2))).exists
  have hb0 : 0 < b := ha0.trans hb1
  have hPb : E < Psi b := hb.trans_le
    ((Zf_summable hb0 (by linarith) (by linarith) (by linarith)).sum_le_tsum _
      fun s _ => mul_nonneg (Real.exp_pos _).le (pow_nonneg (by linarith) _))
  have hcont : ContinuousOn Psi (Set.Icc a b) := by
    refine continuousOn_tsum (u := fun s : ℕ => (2 * b) ^ (s + 1))
      (fun s => term_continuousOn ha0 (by linarith) s)
      ((summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (by linarith) (by linarith)))
      fun s y hy => ?_
    have y0 : 0 < y := ha0.trans_le hy.1
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg (by linarith) _))]
    have h2 := mul_le_mul (ebfun_le y0 (by linarith [hy.2]) (s + 1))
      (pow_le_pow_left₀ (by linarith) (by linarith [hy.2] : 2 * y ≤ 2 * b) (s + 1))
      (pow_nonneg (by linarith) _) zero_le_one
    linarith
  obtain ⟨ps, hps, hpse⟩ := intermediate_value_Icc hb1.le hcont ⟨hPa.le, hPb.le⟩
  have hps0 : 0 < ps := ha0.trans_le hps.1
  have hps1 : ps < 1 / 2 := hps.2.trans_lt hb2
  refine ⟨ps, hps0, hps1, hpse, fun p hp0 hp1 => ?_⟩
  rw [← hpse]
  constructor
  · intro h
    by_contra hlt
    push_neg at hlt
    exact absurd h (not_le.2 (Psi_strictMono hps0 hlt hp1))
  · intro h
    rcases h.eq_or_lt with rfl | h
    · exact le_rfl
    · exact (Psi_strictMono hp0 h hps1).le

end InfoTheory.PaperProofs.BinaryDuplicationCapacityRegularity
