import InfoTheory.PaperProofs.BinaryDuplicationCapacityRegularitySupport.Omit

/-! # The exponential family `Z(ρ)⁻¹ e^{b_p(s)} ρ^s`

Which members are channel outputs, the capacity at a fixed output mean, and the value of the
one-parameter analytical upper bound built from the family. -/

open scoped BigOperators ENNReal
open Finset Filter Topology MeasureTheory

namespace InfoTheory.PaperProofs.BinaryDuplicationCapacityRegularity

open InfoTheory.Problems.BinaryDuplicationChannel

variable {p : ℝ}

/-- First moment series. -/
noncomputable def Nf (p x : ℝ) : ℝ :=
  ∑' s : ℕ, ((s + 1 : ℕ) : ℝ) * (Real.exp (bfun p (s + 1)) * x ^ (s + 1))

/-- The family member with parameter `ρ`. -/
noncomputable def Yl (p ρ : ℝ) (s : ℕ) : ℝ := (Zf p ρ)⁻¹ * Real.exp (bfun p (s + 1)) * ρ ^ (s + 1)

/-- Its mean. -/
noncomputable def nu (p ρ : ℝ) : ℝ := Nf p ρ / Zf p ρ

lemma succ_geom_summable {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Summable fun s : ℕ => ((s + 1 : ℕ) : ℝ) * x ^ (s + 1) := by
  refine ((summable_succ_pow_mul_geom 1 hx0 hx1).mul_left x).congr fun s => ?_
  push_cast; ring

lemma Nf_summable (h0 : 0 < p) (h1 : p < 1) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Summable fun s : ℕ => ((s + 1 : ℕ) : ℝ) * (Real.exp (bfun p (s + 1)) * x ^ (s + 1)) := by
  refine Summable.of_nonneg_of_le (fun s => by positivity) (fun s => ?_)
    (succ_geom_summable hx0 hx1)
  have := mul_le_mul_of_nonneg_right (ebfun_le h0 h1 (s + 1)) (pow_nonneg hx0.le (s + 1))
  rw [one_mul] at this
  exact mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)

lemma Zf_pos (h0 : 0 < p) (h1 : p < 1) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : 0 < Zf p x :=
  (Zf_summable h0 h1 hx0.le hx1).tsum_pos (fun s => by positivity) 0 (by positivity)

lemma Yl_pos (h0 : 0 < p) (h1 : p < 1) {ρ : ℝ} (hx0 : 0 < ρ) (hx1 : ρ < 1) (s : ℕ) :
    0 < Yl p ρ s := by
  have := Zf_pos h0 h1 hx0 hx1
  unfold Yl; positivity

lemma Yl_hasSum (h0 : 0 < p) (h1 : p < 1) {ρ : ℝ} (hx0 : 0 < ρ) (hx1 : ρ < 1) :
    HasSum (Yl p ρ) 1 := by
  have h := (Zf_summable h0 h1 hx0.le hx1).hasSum.mul_left (Zf p ρ)⁻¹
  rw [show ∑' s : ℕ, Real.exp (bfun p (s + 1)) * ρ ^ (s + 1) = Zf p ρ from rfl,
    inv_mul_cancel₀ (Zf_pos h0 h1 hx0 hx1).ne'] at h
  exact h.congr_fun fun s => by unfold Yl; ring

lemma Yl_mean (h0 : 0 < p) (h1 : p < 1) {ρ : ℝ} (hx0 : 0 < ρ) (hx1 : ρ < 1) :
    HasSum (fun s : ℕ => ((s + 1 : ℕ) : ℝ) * Yl p ρ s) (nu p ρ) := by
  have h := (Nf_summable h0 h1 hx0 hx1).hasSum.mul_left (Zf p ρ)⁻¹
  rw [show (Zf p ρ)⁻¹ * ∑' s : ℕ, ((s + 1 : ℕ) : ℝ) * (Real.exp (bfun p (s + 1)) * ρ ^ (s + 1)) =
    nu p ρ by unfold nu Nf; ring] at h
  exact h.congr_fun fun s => by unfold Yl; ring

lemma Yl_log (h0 : 0 < p) (h1 : p < 1) {ρ : ℝ} (hx0 : 0 < ρ) (hx1 : ρ < 1) (s : ℕ) :
    Real.log (Yl p ρ s) =
      -Real.log (Zf p ρ) + bfun p (s + 1) + ((s + 1 : ℕ) : ℝ) * Real.log ρ := by
  have := Zf_pos h0 h1 hx0 hx1
  unfold Yl
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_exp, Real.log_inv, Real.log_pow]

/-- `Yl` is `Qd` with weight `e^κ`, `κ = -log Z`. -/
lemma Yl_eq_Qd (h0 : 0 < p) (h1 : p < 1) {ρ : ℝ} (hx0 : 0 < ρ) (hx1 : ρ < 1) :
    Yl p ρ = Qd (bfun p) (Real.exp (-Real.log (Zf p ρ))) ρ := by
  funext s
  unfold Yl Qd
  rw [Real.exp_neg, Real.exp_log (Zf_pos h0 h1 hx0 hx1)]

lemma one_lt_nu (h0 : 0 < p) (h1 : p < 1) {ρ : ℝ} (hx0 : 0 < ρ) (hx1 : ρ < 1) : 1 < nu p ρ := by
  refine hasSum_lt (i := 1) (fun s => ?_) ?_ (Yl_hasSum h0 h1 hx0 hx1) (Yl_mean h0 h1 hx0 hx1)
  · have : (1 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le s)
    nlinarith [Yl_pos h0 h1 hx0 hx1 s]
  · have := Yl_pos h0 h1 hx0 hx1 1
    push_cast; linarith

/-- **Gibbs inequality inside the family**: at output mean `ν(ρ)` the parameter `ρ` is the best. -/
theorem family_gibbs (h0 : 0 < p) (h1 : p < 1) {ρ ρ' : ℝ} (a0 : 0 < ρ) (a1 : ρ < 1) (b0 : 0 < ρ')
    (b1 : ρ' < 1) :
    Real.log (Zf p ρ) - nu p ρ * Real.log ρ ≤ Real.log (Zf p ρ') - nu p ρ * Real.log ρ' := by
  have hL : HasSum (fun s => Yl p ρ s * (Real.log (Yl p ρ' s) - Real.log (Yl p ρ s)))
      (Real.log (Zf p ρ) - Real.log (Zf p ρ') + nu p ρ * (Real.log ρ' - Real.log ρ)) := by
    have := ((Yl_hasSum h0 h1 a0 a1).mul_right (Real.log (Zf p ρ) - Real.log (Zf p ρ'))).add
      ((Yl_mean h0 h1 a0 a1).mul_right (Real.log ρ' - Real.log ρ))
    rw [one_mul] at this
    refine this.congr_fun fun s => ?_
    rw [Yl_log h0 h1 a0 a1, Yl_log h0 h1 b0 b1]; ring
  have hR := (Yl_hasSum h0 h1 b0 b1).sub (Yl_hasSum h0 h1 a0 a1)
  have := hasSum_le (fun s => ?_) hL hR
  · linarith
  · have y := Yl_pos h0 h1 a0 a1 s
    have y' := Yl_pos h0 h1 b0 b1 s
    have h := Real.log_le_sub_one_of_pos (div_pos y' y)
    rw [Real.log_div y'.ne' y.ne'] at h
    have h3 : Yl p ρ s * (Yl p ρ' s / Yl p ρ s) = Yl p ρ' s := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left h y.le]

/-- Averaged divergence to a family member. -/
lemma avgD_Yl (h0 : 0 < p) (h1 : p < 1) {ρ : ℝ} (a0 : 0 < ρ) (a1 : ρ < 1) (P : PosIntDist) :
    avgD p P (Yl p ρ) = ENNReal.ofReal
        (Real.log (Zf p ρ) - meanRunLen P / (1 - p) * Real.log ρ) ∧
      0 ≤ Real.log (Zf p ρ) - meanRunLen P / (1 - p) * Real.log ρ := by
  obtain ⟨μ, H⟩ := dualData h0 h1
  have hrow := H.row_div h0 h1 (κ := -Real.log (Zf p ρ)) a0
    (by rw [← Yl_eq_Qd h0 h1 a0 a1]; exact Yl_hasSum h0 h1 a0 a1)
  rw [← Yl_eq_Qd h0 h1 a0 a1] at hrow
  have hs : HasSum (fun r : ℕ => P.pmf r * (-Real.log ρ / (1 - p) * ((r + 1 : ℕ) : ℝ) -
      -Real.log (Zf p ρ))) (Real.log (Zf p ρ) - meanRunLen P / (1 - p) * Real.log ρ) := by
    have := ((mean_hasSum P).mul_left (-Real.log ρ / (1 - p))).sub
      ((P_hasSum P).mul_right (-Real.log (Zf p ρ)))
    convert this using 1
    · funext r; ring
    · ring
  refine ⟨?_, hs.nonneg fun r => mul_nonneg (P.nonneg r) (hrow r).2⟩
  rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
    (fun r => mul_nonneg (P.nonneg r) (hrow r).2) hs.summable]
  refine tsum_congr fun r => ?_
  rw [(hrow r).1, ENNReal.ofReal_mul (P.nonneg r)]

/-- The family upper bound at a given input mean. -/
theorem family_bound (h0 : 0 < p) (h1 : p < 1) {ρ : ℝ} (a0 : 0 < ρ) (a1 : ρ < 1) (P : PosIntDist) :
    (info p P).toReal ≤ Real.log (Zf p ρ) - meanRunLen P / (1 - p) * Real.log ρ := by
  obtain ⟨e, hn⟩ := avgD_Yl h0 h1 a0 a1 P
  have := info_le_avgD h0 h1 P (fun s => (Yl_pos h0 h1 a0 a1 s).le)
  rw [e] at this
  exact ENNReal.toReal_le_of_le_ofReal hn this

/-- Equality in the family bound forces the output law. -/
lemma family_bound_eq (h0 : 0 < p) (h1 : p < 1) {ρ : ℝ} (a0 : 0 < ρ) (a1 : ρ < 1) (P : PosIntDist)
    (h : Real.log (Zf p ρ) - meanRunLen P / (1 - p) * Real.log ρ ≤ (info p P).toReal) :
    out p P = Yl p ρ := by
  obtain ⟨e, hn⟩ := avgD_Yl h0 h1 a0 a1 P
  have hY : ∀ s, 0 ≤ Yl p ρ s := fun s => (Yl_pos h0 h1 a0 a1 s).le
  have g := golden h0 h1 P hY
  have hi := info_ne_top h0 h1 P
  have h2 : avgD p P (Yl p ρ) ≤ info p P := by
    rw [e]; exact ENNReal.ofReal_le_of_le_toReal h
  have h3 : info p P + D (out p P) (Yl p ρ) ≤ info p P + 0 := by rw [← g, add_zero]; exact h2
  exact eq_of_D_eq_zero (out_nonneg h0 h1 P) hY
    (le_antisymm ((ENNReal.add_le_add_iff_left hi).1 h3) zero_le')

lemma out_mean (h0 : 0 < p) (h1 : p < 1) (P : PosIntDist) :
    HasSum (fun s : ℕ => ((s + 1 : ℕ) : ℝ) * out p P s) (meanRunLen P / (1 - p)) := by
  have := mix_hasSum h0 h1 P (f := fun s : ℕ => ((s + 1 : ℕ) : ℝ)) (fun s => Nat.cast_nonneg _)
    (W_mean h0 h1) (m := meanRunLen P / (1 - p)) (by
      refine ((mean_hasSum P).div_const (1 - p)).congr_fun fun r => by ring)
  exact this.congr_fun fun s => by ring

/-- **Which members of the family are channel outputs.** -/
theorem family_output_iff (h0 : 0 < p) (h1 : p < 1) {ρ : ℝ} (a0 : 0 < ρ) (a1 : ρ < 1) :
    (∃ P : PosIntDist, ∀ s, out p P s = Yl p ρ s) ↔ 2 * p ≤ ρ := by
  have hsum : HasSum (Qd (bfun p) (Real.exp (-Real.log (Zf p ρ))) ρ) 1 := by
    rw [← Yl_eq_Qd h0 h1 a0 a1]; exact Yl_hasSum h0 h1 a0 a1
  constructor
  · rintro ⟨P, hP⟩
    by_contra hlt
    push_neg at hlt
    obtain ⟨μ, H⟩ := dualData h0 h1
    obtain ⟨r, hr⟩ := Bin_neg h0 h1 H (Real.exp_pos (-Real.log (Zf p ρ))) a0 hlt
    have : P.pmf = Bin p μ (Real.exp (-Real.log (Zf p ρ))) ρ := tri_inj h1 fun s => by
      rw [H.Bin_out h1, ← Yl_eq_Qd h0 h1 a0 a1]; exact hP s
    rw [← this] at hr
    exact absurd (P.nonneg r) (not_le.2 hr)
  · intro h2
    obtain ⟨-, P, -, -, hout, -⟩ := exact_capacity h0 h1 a0 a1 hsum h2
    exact ⟨P, fun s => by rw [hout s, Yl_eq_Qd h0 h1 a0 a1]⟩

/-- **Capacity at a fixed mean, exact regime.**  For `ρ ≥ 2p` there is an input law with full
support, output law `Yl p ρ` and output mean `ν(ρ)`, whose information is `log Z(ρ) - ν(ρ) log ρ`,
and no input law with the same mean does better. -/
theorem fixed_mean_exact (h0 : 0 < p) (h1 : p < 1) {ρ : ℝ} (a1 : ρ < 1) (h2 : 2 * p ≤ ρ) :
    ∃ P : PosIntDist, (∀ r, 0 < P.pmf r) ∧ (∀ s, out p P s = Yl p ρ s) ∧
      meanRunLen P / (1 - p) = nu p ρ ∧
      (info p P).toReal = Real.log (Zf p ρ) - nu p ρ * Real.log ρ ∧
      ∀ P' : PosIntDist, meanRunLen P' = meanRunLen P →
        (info p P').toReal ≤ (info p P).toReal := by
  have a0 : 0 < ρ := by linarith
  have hsum : HasSum (Qd (bfun p) (Real.exp (-Real.log (Zf p ρ))) ρ) 1 := by
    rw [← Yl_eq_Qd h0 h1 a0 a1]; exact Yl_hasSum h0 h1 a0 a1
  obtain ⟨-, P, -, hpos, hout, -⟩ := exact_capacity h0 h1 a0 a1 hsum h2
  have hout' : out p P = Yl p ρ := funext fun s => by rw [hout s, Yl_eq_Qd h0 h1 a0 a1]
  have hm : meanRunLen P / (1 - p) = nu p ρ := by
    have := out_mean h0 h1 P
    rw [hout'] at this
    exact this.unique (Yl_mean h0 h1 a0 a1)
  obtain ⟨e, hn⟩ := avgD_Yl h0 h1 a0 a1 P
  have hi : (info p P).toReal = Real.log (Zf p ρ) - nu p ρ * Real.log ρ := by
    rw [← info_self h0 h1 P, hout', e, ENNReal.toReal_ofReal hn, hm]
  refine ⟨P, hpos, fun s => congrFun hout' s, hm, hi, fun P' hP' => ?_⟩
  rw [hi, ← hm, ← hP']
  exact family_bound h0 h1 a0 a1 P'

/-! ### The range of the mean -/

lemma Nf_continuousOn (h0 : 0 < p) (h1 : p < 1) {a x : ℝ} (ha : 0 < a) (hx0 : 0 < x) (hx1 : x < 1) :
    ContinuousOn (Nf p) (Set.Icc a x) := by
  refine continuousOn_tsum (u := fun s : ℕ => ((s + 1 : ℕ) : ℝ) * x ^ (s + 1))
    (fun s => by fun_prop) (succ_geom_summable hx0 hx1) fun s y hy => ?_
  have hy0 : 0 < y := ha.trans_le hy.1
  rw [Real.norm_of_nonneg (by positivity)]
  have h2 := mul_le_mul (ebfun_le h0 h1 (s + 1)) (pow_le_pow_left₀ hy0.le hy.2 (s + 1))
    (pow_nonneg hy0.le _) zero_le_one
  rw [one_mul] at h2
  exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)

/-- The mean takes every value above `ν(a)` at a parameter in `[a, 1)`. -/
lemma nu_surj_from (h0 : 0 < p) (h1 : p < 1) {a t : ℝ} (a0 : 0 < a) (a1 : a < 1)
    (ht : nu p a ≤ t) : ∃ ρ, a ≤ ρ ∧ ρ < 1 ∧ nu p ρ = t := by
  -- a parameter with mean at least `t`
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * t)
  obtain ⟨N, hN⟩ := partial_diverge h0 h1 (2 * (K : ℝ))
  have hc : Continuous fun x : ℝ => ∑ s ∈ range N, Real.exp (bfun p (s + 1)) * x ^ (s + 1) := by
    fun_prop
  have hev : ∀ᶠ x in 𝓝[<] (1 : ℝ), 2 * (K : ℝ) <
      ∑ s ∈ range N, Real.exp (bfun p (s + 1)) * x ^ (s + 1) :=
    (hc.tendsto 1).mono_left nhdsWithin_le_nhds |>.eventually (lt_mem_nhds (by simpa using hN))
  obtain ⟨x, hx, hxa, hx1⟩ := (hev.and (Ioo_mem_nhdsLT a1)).exists
  have hx0 : 0 < x := a0.trans hxa
  have hZ := Zf_pos h0 h1 hx0 hx1
  have hZK : 2 * (K : ℝ) < Zf p x := hx.trans_le
    ((Zf_summable h0 h1 hx0.le hx1).sum_le_tsum _ fun s _ => by positivity)
  have hbig : t ≤ nu p x := by
    -- `Σ (s+1) w_s ≥ K (Z - K)`
    have hl : (K : ℝ) * (Zf p x - K) ≤ Nf p x := by
      have hfin : HasSum (fun s : ℕ => if s ∈ range K then (K : ℝ) else 0) ((K : ℝ) * K) := by
        have h9 : HasSum (fun s : ℕ => if s ∈ range K then (K : ℝ) else 0)
            (∑ s ∈ range K, if s ∈ range K then (K : ℝ) else 0) :=
          hasSum_sum_of_ne_finset_zero fun s hs => if_neg hs
        rw [sum_congr rfl (fun s hs => if_pos hs)] at h9
        simpa using h9
      have h3 := ((Zf_summable h0 h1 hx0.le hx1).hasSum.mul_left (K : ℝ)).sub hfin
      have h4 := hasSum_le (fun s => ?_) h3 (Nf_summable h0 h1 hx0 hx1).hasSum
      · rw [mul_sub]; exact h4
      · have hw0 : 0 ≤ Real.exp (bfun p (s + 1)) * x ^ (s + 1) := by positivity
        have hw1 : Real.exp (bfun p (s + 1)) * x ^ (s + 1) ≤ 1 := by
          have := mul_le_mul (ebfun_le h0 h1 (s + 1)) (pow_le_one₀ hx0.le hx1.le (n := s + 1))
            (pow_nonneg hx0.le _) zero_le_one
          simpa using this
        by_cases hs : s < K
        · simp only [mem_range, hs, if_true]
          have : (0 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
          have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
          nlinarith [mul_nonneg this hw0, mul_le_mul_of_nonneg_left hw1 hK0]
        · simp only [mem_range, hs, if_false, sub_zero]
          have : (K : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : K ≤ s + 1)
          exact mul_le_mul_of_nonneg_right this hw0
    rw [nu, le_div_iff₀ hZ]
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
    nlinarith
  have hcont : ContinuousOn (nu p) (Set.Icc a x) :=
    (Nf_continuousOn h0 h1 a0 hx0 hx1).div
      ((Zf_continuousOn h0 h1 hx0.le hx1).mono fun y hy => ⟨a0.le.trans hy.1, hy.2⟩)
      fun y hy => (Zf_pos h0 h1 (a0.trans_le hy.1) (hy.2.trans_lt hx1)).ne'
  obtain ⟨ρ, hρ, e⟩ := intermediate_value_Icc hxa.le hcont ⟨ht, hbig⟩
  exact ⟨ρ, hρ.1, hρ.2.trans_lt hx1, e⟩

/-- The mean takes every value above one. -/
lemma nu_surj (h0 : 0 < p) (h1 : p < 1) {t : ℝ} (ht : 1 < t) : ∃ ρ, 0 < ρ ∧ ρ < 1 ∧ nu p ρ = t := by
  -- small parameters have mean close to one
  set E := Real.exp (bfun p 1) with hE
  have hE0 : 0 < E := Real.exp_pos _
  set S := ∑' s : ℕ, ((s + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (s + 1) with hS
  have hSs := succ_geom_summable (x := 1 / 2) (by norm_num) (by norm_num)
  have hS0 : 0 < S := hSs.tsum_pos (fun s => by positivity) 0 (by positivity)
  set a := min (1 / 4) ((t - 1) * E / (8 * S)) with ha
  have a0 : 0 < a := lt_min (by norm_num) (div_pos (mul_pos (by linarith) hE0) (by linarith))
  have a4 : a ≤ 1 / 4 := min_le_left _ _
  have a1 : a < 1 := by linarith
  have aS : 4 * a * S ≤ (t - 1) * E := by
    have h := min_le_right (1 / 4) ((t - 1) * E / (8 * S))
    rw [← ha, le_div_iff₀ (by linarith)] at h
    nlinarith [mul_pos a0 hS0]
  have hZ := Zf_pos h0 h1 a0 a1
  have hZa : E * a ≤ Zf p a := by
    have := (Zf_summable h0 h1 a0.le a1).le_tsum 0 fun s _ => by positivity
    unfold Zf
    simpa [hE] using this
  have hN : Nf p a - Zf p a ≤ 4 * a ^ 2 * S := by
    have h3 := (Nf_summable h0 h1 a0 a1).hasSum.sub (Zf_summable h0 h1 a0.le a1).hasSum
    have h5 := hasSum_le (fun s => ?_) h3 (hSs.hasSum.mul_left (4 * a ^ 2))
    · exact h5
    · rcases s with _ | s
      · have : 0 ≤ 4 * a ^ 2 * (((0 + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (0 + 1)) := by positivity
        simpa using this
      · have hp : a ^ (s + 1 + 1) ≤ 4 * a ^ 2 * (1 / 2 : ℝ) ^ (s + 1 + 1) := by
          have h6 : a ^ s ≤ (1 / 2 : ℝ) ^ s := pow_le_pow_left₀ a0.le (by linarith) s
          have : a ^ (s + 1 + 1) = a ^ 2 * a ^ s := by ring
          rw [this]
          have : 4 * a ^ 2 * (1 / 2 : ℝ) ^ (s + 1 + 1) = a ^ 2 * (1 / 2 : ℝ) ^ s := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_left h6 (by positivity)
        have hw := mul_le_mul_of_nonneg_right (ebfun_le h0 h1 (s + 1 + 1))
          (pow_nonneg a0.le (s + 1 + 1))
        rw [one_mul] at hw
        have hw0 : 0 ≤ Real.exp (bfun p (s + 1 + 1)) * a ^ (s + 1 + 1) := by positivity
        have hn : (0 : ℝ) ≤ ((s + 1 + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        have := mul_le_mul_of_nonneg_left (hw.trans hp) hn
        linarith
  have hsmall : nu p a ≤ t := by
    rw [nu, div_le_iff₀ hZ]
    have h7 := mul_le_mul_of_nonneg_left aS a0.le
    have h8 := mul_le_mul_of_nonneg_left hZa (by linarith : 0 ≤ t - 1)
    nlinarith
  obtain ⟨ρ, b0, b1, e⟩ := nu_surj_from h0 h1 a0 a1 hsmall
  exact ⟨ρ, a0.trans_le b0, b1, e⟩

/-! ### The analytical bound -/

/-- Value of the family bound at the mean of its own member. -/
noncomputable def fval (κ p ρ : ℝ) : ℝ :=
  (κ + (Real.log (Zf p ρ) - nu p ρ * Real.log ρ)) / (nu p ρ * (1 - p))

/-- The one-parameter bound: supremum over family members with admissible mean. -/
noncomputable def famB (κ p : ℝ) : ℝ :=
  sSup {x | ∃ ρ, 0 < ρ ∧ ρ < 1 ∧ 1 / (1 - p) ≤ nu p ρ ∧ x = fval κ p ρ}

/-- The two-parameter bound: supremum over output means, infimum over the family. -/
noncomputable def famSI (κ p : ℝ) : ℝ :=
  sSup {x | ∃ t, 1 / (1 - p) ≤ t ∧ x =
    (κ + sInf {y | ∃ ρ, 0 < ρ ∧ ρ < 1 ∧ y = Real.log (Zf p ρ) - t * Real.log ρ}) / (t * (1 - p))}

lemma inner_inf (h0 : 0 < p) (h1 : p < 1) {ρ : ℝ} (a0 : 0 < ρ) (a1 : ρ < 1) :
    sInf {y | ∃ ρ', 0 < ρ' ∧ ρ' < 1 ∧ y = Real.log (Zf p ρ') - nu p ρ * Real.log ρ'} =
      Real.log (Zf p ρ) - nu p ρ * Real.log ρ :=
  IsLeast.csInf_eq ⟨⟨ρ, a0, a1, rfl⟩, by
    rintro _ ⟨ρ', b0, b1, rfl⟩; exact family_gibbs h0 h1 a0 a1 b0 b1⟩

/-- **The two published forms of the bound coincide.** -/
theorem famSI_eq (h0 : 0 < p) (h1 : p < 1) (κ : ℝ) : famSI κ p = famB κ p := by
  have hq : 0 < 1 - p := by linarith
  unfold famSI famB
  congr 1
  ext x; constructor
  · rintro ⟨t, ht, rfl⟩
    have h2 : 1 < 1 / (1 - p) := by rw [lt_div_iff₀ hq]; linarith
    obtain ⟨ρ, a0, a1, rfl⟩ := nu_surj h0 h1 (h2.trans_le ht)
    exact ⟨ρ, a0, a1, ht, by rw [inner_inf h0 h1 a0 a1, fval]⟩
  · rintro ⟨ρ, a0, a1, ht, rfl⟩
    exact ⟨nu p ρ, ht, by rw [inner_inf h0 h1 a0 a1, fval]⟩

/-- **Value and tightness of the analytical bound.**  `ρ` is the normalizing root for the weight
`e^κ`. -/
theorem famB_spec (h0 : 0 < p) (h1 : p < 1) {κ ρ : ℝ} (hκ : 0 ≤ κ) (a0 : 0 < ρ) (a1 : ρ < 1)
    (hQ : HasSum (Qd (bfun p) (Real.exp κ) ρ) 1) :
    cap κ p ≤ famB κ p ∧ famB κ p ≤ -Real.log ρ / (1 - p) ∧
      (1 / (1 - p) ≤ nu p ρ → famB κ p = -Real.log ρ / (1 - p)) ∧
      (2 * p ≤ ρ → famB κ p = cap κ p) ∧ (ρ < 2 * p → cap κ p < famB κ p) := by
  have hq : 0 < 1 - p := by linarith
  have hZ : Real.log (Zf p ρ) = -κ := by
    have h2 := (Zf_summable h0 h1 a0.le a1).hasSum.mul_left (Real.exp κ)
    have h3 : (fun s => Real.exp κ * (Real.exp (bfun p (s + 1)) * ρ ^ (s + 1))) =
        Qd (bfun p) (Real.exp κ) ρ := by funext s; unfold Qd; ring
    rw [h3] at h2
    have h4 : Real.exp κ * Zf p ρ = 1 := h2.unique hQ
    have h5 : Zf p ρ = Real.exp (-κ) := by
      rw [Real.exp_neg]; exact eq_inv_of_mul_eq_one_right h4
    rw [h5, Real.log_exp]
  have hub : ∀ ρ', 0 < ρ' → ρ' < 1 → fval κ p ρ' ≤ -Real.log ρ / (1 - p) := by
    intro ρ' b0 b1
    have hn : 0 < nu p ρ' := one_pos.trans (one_lt_nu h0 h1 b0 b1)
    have g := family_gibbs h0 h1 b0 b1 a0 a1
    rw [hZ] at g
    rw [fval, div_le_div_iff₀ (mul_pos hn hq) hq]
    nlinarith [mul_le_mul_of_nonneg_right g hq.le]
  have hbdd : BddAbove {x | ∃ ρ, 0 < ρ ∧ ρ < 1 ∧ 1 / (1 - p) ≤ nu p ρ ∧ x = fval κ p ρ} :=
    ⟨_, by rintro _ ⟨ρ', b0, b1, -, rfl⟩; exact hub ρ' b0 b1⟩
  -- every input law is dominated by an admissible member
  have hdom : ∀ P : PosIntDist, ∃ ρ', 0 < ρ' ∧ ρ' < 1 ∧ meanRunLen P / (1 - p) = nu p ρ' ∧
      1 / (1 - p) ≤ nu p ρ' := by
    intro P
    have hm := one_le_mean P
    have h2 : 1 / (1 - p) ≤ meanRunLen P / (1 - p) := div_le_div_of_nonneg_right hm hq.le
    have h3 : 1 < 1 / (1 - p) := by rw [lt_div_iff₀ hq]; linarith
    obtain ⟨ρ', b0, b1, e⟩ := nu_surj h0 h1 (h3.trans_le h2)
    exact ⟨ρ', b0, b1, e.symm, by rw [e]; exact h2⟩
  have hfv : ∀ (P : PosIntDist) ρ', meanRunLen P / (1 - p) = nu p ρ' →
      fval κ p ρ' = (κ + (Real.log (Zf p ρ') - meanRunLen P / (1 - p) * Real.log ρ')) /
        meanRunLen P := by
    intro P ρ' e
    rw [fval, ← e, div_mul_cancel₀ _ hq.ne']
  have hle : cap κ p ≤ famB κ p := by
    refine csSup_le ⟨_, pm 0, rfl⟩ ?_
    rintro _ ⟨P, rfl⟩
    obtain ⟨ρ', b0, b1, e, hf⟩ := hdom P
    refine le_trans ?_ (le_csSup hbdd ⟨ρ', b0, b1, hf, rfl⟩)
    rw [hfv P ρ' e, rate]
    apply div_le_div_of_nonneg_right _ (mean_pos P).le
    linarith [family_bound h0 h1 b0 b1 P]
  have hle2 : famB κ p ≤ -Real.log ρ / (1 - p) := by
    obtain ⟨ρ', b0, b1, -, hf⟩ := hdom (pm 0)
    refine csSup_le ⟨_, ρ', b0, b1, hf, rfl⟩ ?_
    rintro _ ⟨ρ', b0, b1, -, rfl⟩; exact hub ρ' b0 b1
  refine ⟨hle, hle2, fun hf => le_antisymm hle2 ?_, fun h2 => le_antisymm ?_ hle, fun h2 => ?_⟩
  · refine le_trans (le_of_eq ?_) (le_csSup hbdd ⟨ρ, a0, a1, hf, rfl⟩)
    have hn : 0 < nu p ρ := one_pos.trans (one_lt_nu h0 h1 a0 a1)
    rw [fval, hZ]; field_simp; ring
  · rw [(exact_capacity h0 h1 a0 a1 hQ h2).1]; exact hle2
  · obtain ⟨P, hP⟩ := exists_opt h0 h1 (cap_pos h0 h1 hκ)
    obtain ⟨ρ', b0, b1, e, hf⟩ := hdom P
    refine lt_of_lt_of_le ?_ (le_csSup hbdd ⟨ρ', b0, b1, hf, rfl⟩)
    rw [hfv P ρ' e, ← show rate κ p P = cap κ p from hP, rate]
    apply div_lt_div_of_pos_right _ (mean_pos P)
    by_contra hcon
    push_neg at hcon
    have hout := family_bound_eq h0 h1 b0 b1 P (by linarith)
    have h3 := (family_output_iff h0 h1 b0 b1).1 ⟨P, fun s => congrFun hout s⟩
    obtain ⟨P', hpos, hout', -⟩ := fixed_mean_exact h0 h1 b1 h3
    have h4 : P.pmf = P'.pmf := out_injective h1 (hout.trans (funext hout').symm)
    obtain ⟨r, hr⟩ := (infinite_omission h0 h1 hκ a0 a1 hQ h2 hP).nonempty
    have := hpos r
    rw [← h4] at this
    exact this.ne' hr

/-- In the exact regime the normalizing root itself is admissible. -/
lemma root_admissible (h0 : 0 < p) (h1 : p < 1) {ρ : ℝ} (a1 : ρ < 1) (h2 : 2 * p ≤ ρ) :
    1 / (1 - p) ≤ nu p ρ := by
  obtain ⟨P, -, -, hm, -⟩ := fixed_mean_exact h0 h1 a1 h2
  rw [← hm]
  exact div_le_div_of_nonneg_right (one_le_mean P) (by linarith)

end InfoTheory.PaperProofs.BinaryDuplicationCapacityRegularity
