import InfoTheory.PaperProofs.SingleDuplicationStickyCapacitySupport.Phase

/-!
# The Cheraghchi–Ribeiro family `Z(ϱ)⁻¹ e^{-h_s} ϱ^s`

* `family_output_iff`: the member with parameter `ϱ ∈ (0,1)` is a channel output iff
  `ϱ ≥ 2(1+√2)p/(1-p)`.
* `fixed_mean_exact`, `fixed_output_mean`: the capacity at a fixed output mean in that range.
* `famSI_eq`, `famB_spec`: the two published forms of the analytical bound coincide, and the
  bound equals the capacity iff `ρ ≥ 2(1+√2)p/(1-p)`.

The arguments follow the companion development for the geometric sticky channel.
-/

open scoped BigOperators ENNReal
open Finset Filter Topology

namespace InfoTheory.PaperProofs.SingleDuplicationStickyCapacity

open InfoTheory.Problems.BinaryDuplicationChannel
open InfoTheory.PaperProofs.BinaryDuplicationCapacityRegularity (klt kt D klt_nonneg kt_of_pos
  eq_of_D_eq_zero P_hasSum mean_hasSum one_le_mean tonelli pm summable_succ_pow_mul_geom)

variable {p : ℝ}

/-- First moment series. -/
noncomputable def Nf (p x : ℝ) : ℝ :=
  ∑' s : ℕ, ((s + 1 : ℕ) : ℝ) * (Real.exp (bL p (s + 1)) * x ^ (s + 1))

/-- The family member with parameter `ρ` (zero-based output index). -/
noncomputable def Yl (p ρ : ℝ) (s : ℕ) : ℝ := (Zf p ρ)⁻¹ * Real.exp (bL p (s + 1)) * ρ ^ (s + 1)

/-- Its mean. -/
noncomputable def nu (p ρ : ℝ) : ℝ := Nf p ρ / Zf p ρ

lemma succ_geom_summable {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Summable fun s : ℕ => ((s + 1 : ℕ) : ℝ) * x ^ (s + 1) := by
  refine ((summable_succ_pow_mul_geom 1 hx0 hx1).mul_left x).congr fun s => ?_
  push_cast; ring

lemma Nf_summable (h0 : 0 < p) (h1 : p < 1) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Summable fun s : ℕ => ((s + 1 : ℕ) : ℝ) * (Real.exp (bL p (s + 1)) * x ^ (s + 1)) := by
  refine Summable.of_nonneg_of_le (fun s => by positivity) (fun s => ?_)
    (succ_geom_summable hx0 hx1)
  have := mul_le_mul_of_nonneg_right (ebL_le h0 h1 (s + 1)) (pow_nonneg hx0.le (s + 1))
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
  rw [show ∑' s : ℕ, Real.exp (bL p (s + 1)) * ρ ^ (s + 1) = Zf p ρ from rfl,
    inv_mul_cancel₀ (Zf_pos h0 h1 hx0 hx1).ne'] at h
  exact h.congr_fun fun s => by unfold Yl; ring

lemma Yl_mean (h0 : 0 < p) (h1 : p < 1) {ρ : ℝ} (hx0 : 0 < ρ) (hx1 : ρ < 1) :
    HasSum (fun s : ℕ => ((s + 1 : ℕ) : ℝ) * Yl p ρ s) (nu p ρ) := by
  have h := (Nf_summable h0 h1 hx0 hx1).hasSum.mul_left (Zf p ρ)⁻¹
  rw [show (Zf p ρ)⁻¹ * ∑' s : ℕ, ((s + 1 : ℕ) : ℝ) * (Real.exp (bL p (s + 1)) * ρ ^ (s + 1)) =
    nu p ρ by unfold nu Nf; ring] at h
  exact h.congr_fun fun s => by unfold Yl; ring

lemma Yl_log (h0 : 0 < p) (h1 : p < 1) {ρ : ℝ} (hx0 : 0 < ρ) (hx1 : ρ < 1) (s : ℕ) :
    Real.log (Yl p ρ s) =
      -Real.log (Zf p ρ) + bL p (s + 1) + ((s + 1 : ℕ) : ℝ) * Real.log ρ := by
  have := Zf_pos h0 h1 hx0 hx1
  unfold Yl
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_exp, Real.log_inv, Real.log_pow]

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

/-- Row divergences to a family member are affine in the run length. -/
lemma row_div_Yl (h0 : 0 < p) (h1 : p < 1) {ρ : ℝ} (a0 : 0 < ρ) (a1 : ρ < 1) (r : ℕ) :
    D (W p r) (Yl p ρ) =
        ENNReal.ofReal (Real.log (Zf p ρ) - (1 + p) * ((r + 1 : ℕ) : ℝ) * Real.log ρ) ∧
      0 ≤ Real.log (Zf p ρ) - (1 + p) * ((r + 1 : ℕ) : ℝ) * Real.log ρ := by
  have hY0 : ∀ s, 0 < Yl p ρ s := Yl_pos h0 h1 a0 a1
  obtain ⟨h, b1, b2, -⟩ := bL_row h0 h1 r
  have hs : HasSum (fun s => klt (W p r s) (Yl p ρ s))
      (Real.log (Zf p ρ) - (1 + p) * ((r + 1 : ℕ) : ℝ) * Real.log ρ) := by
    have := (((((b1.sub b2).sub ((W_mean (p := p) r).mul_right (Real.log ρ))).add
      ((W_hasSum (p := p) r).mul_right (Real.log (Zf p ρ)))).sub (W_hasSum (p := p) r)).add
      (Yl_hasSum h0 h1 a0 a1))
    convert this using 1
    · funext s
      unfold klt
      rcases (W_nonneg h0 h1 r s).eq_or_lt with hw | hw
      · rw [← hw]; simp
      · rw [Real.log_div hw.ne' (hY0 s).ne', Yl_log h0 h1 a0 a1]; ring
    · ring
  refine ⟨?_, hs.nonneg fun s => klt_nonneg (W_nonneg h0 h1 r s) (hY0 s)⟩
  unfold D
  rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
    (fun s => klt_nonneg (W_nonneg h0 h1 r s) (hY0 s)) hs.summable]
  exact tsum_congr fun s => kt_of_pos (hY0 s)

/-- Averaged divergence to a family member. -/
lemma avgD_Yl (h0 : 0 < p) (h1 : p < 1) {ρ : ℝ} (a0 : 0 < ρ) (a1 : ρ < 1) (P : PosIntDist) :
    avgD p P (Yl p ρ) =
        ENNReal.ofReal (Real.log (Zf p ρ) - (1 + p) * meanRunLen P * Real.log ρ) ∧
      0 ≤ Real.log (Zf p ρ) - (1 + p) * meanRunLen P * Real.log ρ := by
  have hrow := row_div_Yl h0 h1 a0 a1
  have hs : HasSum (fun r : ℕ => P.pmf r *
      (Real.log (Zf p ρ) - (1 + p) * ((r + 1 : ℕ) : ℝ) * Real.log ρ))
      (Real.log (Zf p ρ) - (1 + p) * meanRunLen P * Real.log ρ) := by
    have := ((P_hasSum P).mul_right (Real.log (Zf p ρ))).sub
      ((mean_hasSum P).mul_left ((1 + p) * Real.log ρ))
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
    (info p P).toReal ≤ Real.log (Zf p ρ) - (1 + p) * meanRunLen P * Real.log ρ := by
  obtain ⟨e, hn⟩ := avgD_Yl h0 h1 a0 a1 P
  have := info_le_avgD h0 h1 P (fun s => (Yl_pos h0 h1 a0 a1 s).le)
  rw [e] at this
  exact ENNReal.toReal_le_of_le_ofReal hn this

/-- Equality in the family bound forces the output law. -/
lemma family_bound_eq (h0 : 0 < p) (h1 : p < 1) {ρ : ℝ} (a0 : 0 < ρ) (a1 : ρ < 1) (P : PosIntDist)
    (h : Real.log (Zf p ρ) - (1 + p) * meanRunLen P * Real.log ρ ≤ (info p P).toReal) :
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

/-- Mean of the output law. -/
lemma out_mean (h0 : 0 < p) (h1 : p < 1) (P : PosIntDist) :
    HasSum (fun s : ℕ => ((s + 1 : ℕ) : ℝ) * out p P s) ((1 + p) * meanRunLen P) := by
  have := mix_hasSum h0 h1 P (f := fun s : ℕ => ((s + 1 : ℕ) : ℝ)) (fun s => Nat.cast_nonneg _)
    (W_mean (p := p)) (m := (1 + p) * meanRunLen P) (by
      refine ((mean_hasSum P).mul_left (1 + p)).congr_fun fun r => by ring)
  exact this.congr_fun fun s => by ring

/-! ### Which members are channel outputs -/

/-- The formal inverse is linear. -/
lemma Binv_smul (h1 : p < 1) (c : ℝ) (Q : ℕ → ℝ) :
    Binv p (fun s => c * Q s) = fun s => c * Binv p Q s :=
  (Binv_unique h1 fun s => by
    show ∑ r ∈ range (s + 1), c * Binv p Q r * W p r s = c * Q s
    rw [← Binv_out h1 Q s, mul_sum]
    exact sum_congr rfl fun r _ => by ring).symm

lemma Yl_Binv (h0 : 0 < p) (h1 : p < 1) {ρ : ℝ} :
    Binv p (Yl p ρ) = fun r => (Zf p ρ)⁻¹ * Binv p (Qd p ρ) r := by
  rw [show Yl p ρ = fun s => (Zf p ρ)⁻¹ * Qd p ρ s from funext fun s => by unfold Yl Qd; ring]
  exact Binv_smul h1 _ _

/-- A nonnegative formal inverse of a law with finite mean is an input law. -/
lemma law_of_Binv (h0 : 0 < p) (h1 : p < 1) {Q : ℕ → ℝ} (hQ : HasSum Q 1)
    (hQm : Summable fun s : ℕ => ((s + 1 : ℕ) : ℝ) * Q s) (hB : ∀ r, 0 ≤ Binv p Q r) :
    ∃ P : PosIntDist, P.pmf = Binv p Q ∧ out p P = Q := by
  set B := Binv p Q with hBdef
  have hcol : ∀ s, HasSum (fun r => B r * W p r s) (Q s) := fun s => by
    rw [show Q s = _ from (Binv_out h1 Q s).symm]
    apply hasSum_sum_of_ne_finset_zero
    intro r hr; rw [W_zero (by simpa using hr), mul_zero]
  have hB1 : HasSum B 1 :=
    tonelli (G := fun s r => B r * W p r s)
      (fun s r => mul_nonneg (hB r) (W_nonneg h0 h1 r s)) hcol
      (fun r => by simpa using (W_hasSum (p := p) r).mul_left (B r)) hQ
  have hBm : HasSum (fun r : ℕ => B r * (((r + 1 : ℕ) : ℝ) * (1 + p)))
      (∑' s : ℕ, ((s + 1 : ℕ) : ℝ) * Q s) :=
    tonelli (G := fun s r => ((s + 1 : ℕ) : ℝ) * (B r * W p r s))
      (fun s r => mul_nonneg (by positivity) (mul_nonneg (hB r) (W_nonneg h0 h1 r s)))
      (fun s => (hcol s).mul_left _)
      (fun r => by
        refine ((W_mean (p := p) r).mul_left (B r)).congr_fun fun s => by ring) hQm.hasSum
  let P : PosIntDist := ⟨B, hB, hB1.summable, hB1.tsum_eq, by
    refine (hBm.summable.mul_right (1 + p)⁻¹).congr fun r => ?_
    have : (1 + p) ≠ 0 := by linarith
    field_simp⟩
  exact ⟨P, rfl, funext fun s => Binv_out h1 Q s⟩

/-- **Which members of the family are channel outputs.** -/
theorem family_output_iff (h0 : 0 < p) (h1 : p < 1) {ρ : ℝ} (a0 : 0 < ρ) (a1 : ρ < 1) :
    (∃ P : PosIntDist, out p P = Yl p ρ) ↔ 2 * (1 + Real.sqrt 2) * p / (1 - p) ≤ ρ := by
  have hZ := Zf_pos h0 h1 a0 a1
  have hb0 : 0 ≤ bb p ρ := bb_nonneg h1 h0 a0.le
  constructor
  · rintro ⟨P, hP⟩
    by_contra hlt
    push_neg at hlt
    have hD : Dc (bb p ρ) < 1 := by
      by_contra h
      push_neg at h
      exact absurd ((bb_ge_iff h0 h1 ρ).1 ((Dc_ge_one_iff hb0).1 h)) (not_le.2 hlt)
    obtain ⟨N, hN⟩ := Binv_neg h0 h1 a0 hD
    have hr := hN (2 * N + 1) (by omega) ⟨N + 1, by ring⟩
    have h4 : 0 ≤ (Zf p ρ)⁻¹ * Binv p (Qd p ρ) (2 * N + 1) := by
      have := P.nonneg (2 * N + 1)
      rw [pmf_eq_Binv h1 hP, Yl_Binv h0 h1] at this
      exact this
    have h5 := (mul_nonneg_iff_of_pos_left (inv_pos.2 hZ)).1 h4
    linarith
  · intro hρ
    have hD : 1 ≤ Dc (bb p ρ) := (Dc_ge_one_iff hb0).2 ((bb_ge_iff h0 h1 ρ).2 hρ)
    have hB := Binv_pos h0 h1 a0 hD
    obtain ⟨P, -, hout⟩ := law_of_Binv h0 h1 (Yl_hasSum h0 h1 a0 a1)
      (Yl_mean h0 h1 a0 a1).summable
      (fun r => by rw [Yl_Binv h0 h1]; exact mul_nonneg (inv_nonneg.2 hZ.le) (hB r).le)
    exact ⟨P, hout⟩

lemma rho0_pos (h0 : 0 < p) (h1 : p < 1) : 0 < 2 * (1 + Real.sqrt 2) * p / (1 - p) := by
  have := Real.sqrt_nonneg 2
  exact div_pos (mul_pos (mul_pos two_pos (by linarith)) h0) (by linarith)

/-- **Capacity at a fixed mean, exact range.**  For `ρ ≥ 2(1+√2)p/(1-p)` there is an input law with
full support, output law `Yl p ρ` and output mean `ν(ρ)`, whose information is
`log Z(ρ) - ν(ρ) log ρ`, and no input law with the same mean does better. -/
theorem fixed_mean_exact (h0 : 0 < p) (h1 : p < 1) {ρ : ℝ} (a1 : ρ < 1)
    (hρ : 2 * (1 + Real.sqrt 2) * p / (1 - p) ≤ ρ) :
    ∃ P : PosIntDist, (∀ r, 0 < P.pmf r) ∧ out p P = Yl p ρ ∧
      (1 + p) * meanRunLen P = nu p ρ ∧
      (info p P).toReal = Real.log (Zf p ρ) - nu p ρ * Real.log ρ ∧
      ∀ P' : PosIntDist, meanRunLen P' = meanRunLen P →
        (info p P').toReal ≤ (info p P).toReal := by
  have a0 : 0 < ρ := lt_of_lt_of_le (rho0_pos h0 h1) hρ
  obtain ⟨P, hout⟩ := (family_output_iff h0 h1 a0 a1).2 hρ
  have hb0 : 0 ≤ bb p ρ := bb_nonneg h1 h0 a0.le
  have hD : 1 ≤ Dc (bb p ρ) := (Dc_ge_one_iff hb0).2 ((bb_ge_iff h0 h1 ρ).2 hρ)
  have hpos : ∀ r, 0 < P.pmf r := by
    intro r
    rw [pmf_eq_Binv h1 hout, Yl_Binv h0 h1]
    exact mul_pos (inv_pos.2 (Zf_pos h0 h1 a0 a1)) (Binv_pos h0 h1 a0 hD r)
  have hm : (1 + p) * meanRunLen P = nu p ρ := by
    have := out_mean h0 h1 P
    rw [hout] at this
    exact this.unique (Yl_mean h0 h1 a0 a1)
  obtain ⟨e, hn⟩ := avgD_Yl h0 h1 a0 a1 P
  have hi : (info p P).toReal = Real.log (Zf p ρ) - nu p ρ * Real.log ρ := by
    rw [← info_self h0 h1 P, hout, e, ENNReal.toReal_ofReal hn, ← hm]
  refine ⟨P, hpos, hout, hm, hi, fun P' hP' => ?_⟩
  rw [hi, ← hm, ← hP']
  exact family_bound h0 h1 a0 a1 P'

/-! ### The range of the mean -/

lemma Nf_continuousOn (h0 : 0 < p) (h1 : p < 1) {a x : ℝ} (ha : 0 < a) (hx0 : 0 < x) (hx1 : x < 1) :
    ContinuousOn (Nf p) (Set.Icc a x) := by
  refine continuousOn_tsum (u := fun s : ℕ => ((s + 1 : ℕ) : ℝ) * x ^ (s + 1))
    (fun s => by fun_prop) (succ_geom_summable hx0 hx1) fun s y hy => ?_
  have hy0 : 0 < y := ha.trans_le hy.1
  rw [Real.norm_of_nonneg (by positivity)]
  have h2 := mul_le_mul (ebL_le h0 h1 (s + 1)) (pow_le_pow_left₀ hy0.le hy.2 (s + 1))
    (pow_nonneg hy0.le _) zero_le_one
  rw [one_mul] at h2
  exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)

/-- The mean takes every value above `ν(a)` at a parameter in `[a, 1)`. -/
lemma nu_surj_from (h0 : 0 < p) (h1 : p < 1) {a t : ℝ} (a0 : 0 < a) (a1 : a < 1)
    (ht : nu p a ≤ t) : ∃ ρ, a ≤ ρ ∧ ρ < 1 ∧ nu p ρ = t := by
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * t)
  obtain ⟨N, hN⟩ := partial_diverge h0 h1 (2 * (K : ℝ))
  have hc : Continuous fun x : ℝ => ∑ s ∈ range N, Real.exp (bL p (s + 1)) * x ^ (s + 1) := by
    fun_prop
  have hev : ∀ᶠ x in 𝓝[<] (1 : ℝ), 2 * (K : ℝ) <
      ∑ s ∈ range N, Real.exp (bL p (s + 1)) * x ^ (s + 1) :=
    (hc.tendsto 1).mono_left nhdsWithin_le_nhds |>.eventually (lt_mem_nhds (by simpa using hN))
  obtain ⟨x, hx, hxa, hx1⟩ := (hev.and (Ioo_mem_nhdsLT a1)).exists
  have hx0 : 0 < x := a0.trans hxa
  have hZ := Zf_pos h0 h1 hx0 hx1
  have hZK : 2 * (K : ℝ) < Zf p x := hx.trans_le
    ((Zf_summable h0 h1 hx0.le hx1).sum_le_tsum _ fun s _ => by positivity)
  have hbig : t ≤ nu p x := by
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
      · have hw0 : 0 ≤ Real.exp (bL p (s + 1)) * x ^ (s + 1) := by positivity
        have hw1 : Real.exp (bL p (s + 1)) * x ^ (s + 1) ≤ 1 := by
          have := mul_le_mul (ebL_le h0 h1 (s + 1)) (pow_le_one₀ hx0.le hx1.le (n := s + 1))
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
  set E := Real.exp (bL p 1) with hE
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
        have hw := mul_le_mul_of_nonneg_right (ebL_le h0 h1 (s + 1 + 1))
          (pow_nonneg a0.le (s + 1 + 1))
        rw [one_mul] at hw
        have hw0 : 0 ≤ Real.exp (bL p (s + 1 + 1)) * a ^ (s + 1 + 1) := by positivity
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

/-- **Capacity at a fixed output mean.**  If `ρ₀ = 2(1+√2)p/(1-p) < 1` and `t ≥ ν(ρ₀)`, the maximum
of `I(P)` over input laws with output mean `t` equals `min_{ρ'} (log Z(ρ') - t log ρ')`; it is
attained at a parameter `ρ ≥ ρ₀` by an input law that is positive on every run length. -/
theorem fixed_output_mean (h0 : 0 < p) (h1 : p < 1)
    (hr : 2 * (1 + Real.sqrt 2) * p / (1 - p) < 1) {t : ℝ}
    (ht : nu p (2 * (1 + Real.sqrt 2) * p / (1 - p)) ≤ t) :
    ∃ ρ, 2 * (1 + Real.sqrt 2) * p / (1 - p) ≤ ρ ∧ ρ < 1 ∧ nu p ρ = t ∧
      (∀ ρ', 0 < ρ' → ρ' < 1 →
        Real.log (Zf p ρ) - t * Real.log ρ ≤ Real.log (Zf p ρ') - t * Real.log ρ') ∧
      (∃ P : PosIntDist, (1 + p) * meanRunLen P = t ∧ (∀ r, 0 < P.pmf r) ∧
        out p P = Yl p ρ ∧ (info p P).toReal = Real.log (Zf p ρ) - t * Real.log ρ) ∧
      ∀ P : PosIntDist, (1 + p) * meanRunLen P = t →
        (info p P).toReal ≤ Real.log (Zf p ρ) - t * Real.log ρ := by
  obtain ⟨ρ, a, a1, rfl⟩ := nu_surj_from h0 h1 (rho0_pos h0 h1) hr ht
  have a0 : 0 < ρ := lt_of_lt_of_le (rho0_pos h0 h1) a
  obtain ⟨P, b1, b2, b3, b4, -⟩ := fixed_mean_exact h0 h1 a1 a
  exact ⟨ρ, a, a1, rfl, fun ρ' c0 c1 => family_gibbs h0 h1 a0 a1 c0 c1, ⟨P, b3, b1, b2, b4⟩,
    fun P' hP' => by rw [← hP']; exact family_bound h0 h1 a0 a1 P'⟩

/-! ### The analytical bound in its two published forms -/

/-- Value of the family bound at the mean of its own member (nats per input bit). -/
noncomputable def fval (p ρ : ℝ) : ℝ :=
  (1 + p) * (Real.log (Zf p ρ) - nu p ρ * Real.log ρ) / nu p ρ

/-- The one-parameter bound: supremum over members with output mean at least `1 + p`. -/
noncomputable def famB (p : ℝ) : ℝ :=
  sSup {x | ∃ ρ, 0 < ρ ∧ ρ < 1 ∧ 1 + p ≤ nu p ρ ∧ x = fval p ρ}

/-- The two-parameter bound: supremum over output means `t ≥ 1 + p`, infimum over the family. -/
noncomputable def famSI (p : ℝ) : ℝ :=
  sSup {x | ∃ t, 1 + p ≤ t ∧ x =
    (1 + p) * sInf {y | ∃ ρ, 0 < ρ ∧ ρ < 1 ∧ y = Real.log (Zf p ρ) - t * Real.log ρ} / t}

lemma inner_inf (h0 : 0 < p) (h1 : p < 1) {ρ : ℝ} (a0 : 0 < ρ) (a1 : ρ < 1) :
    sInf {y | ∃ ρ', 0 < ρ' ∧ ρ' < 1 ∧ y = Real.log (Zf p ρ') - nu p ρ * Real.log ρ'} =
      Real.log (Zf p ρ) - nu p ρ * Real.log ρ :=
  IsLeast.csInf_eq ⟨⟨ρ, a0, a1, rfl⟩, by
    rintro _ ⟨ρ', b0, b1, rfl⟩; exact family_gibbs h0 h1 a0 a1 b0 b1⟩

/-- **The two published forms of the bound coincide.** -/
theorem famSI_eq (h0 : 0 < p) (h1 : p < 1) : famSI p = famB p := by
  unfold famSI famB
  congr 1
  ext x; constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨ρ, a0, a1, rfl⟩ := nu_surj h0 h1 (show 1 < t by linarith)
    exact ⟨ρ, a0, a1, ht, by rw [inner_inf h0 h1 a0 a1, fval]⟩
  · rintro ⟨ρ, a0, a1, ht, rfl⟩
    exact ⟨nu p ρ, ht, by rw [inner_inf h0 h1 a0 a1, fval]⟩

/-- **Value and tightness of the analytical bound.**  `ρ` is the normalizing root. -/
theorem famB_spec (h0 : 0 < p) (h1 : p < 1) {ρ : ℝ} (a0 : 0 < ρ) (a1 : ρ < 1)
    (hQ : HasSum (Qd p ρ) 1) :
    cap 0 p ≤ famB p ∧ famB p ≤ Uf p ρ ∧
      (1 + p ≤ nu p ρ → famB p = Uf p ρ) ∧
      (2 * (1 + Real.sqrt 2) * p / (1 - p) ≤ ρ → famB p = cap 0 p) ∧
      (ρ < 2 * (1 + Real.sqrt 2) * p / (1 - p) → cap 0 p < famB p) := by
  have hp1 : 0 < 1 + p := by linarith
  have hZ1 : Zf p ρ = 1 := (Qd_hasSum_iff h0 h1 a0.le a1).1 hQ
  have hZ : Real.log (Zf p ρ) = 0 := by rw [hZ1, Real.log_one]
  have hub : ∀ ρ', 0 < ρ' → ρ' < 1 → fval p ρ' ≤ Uf p ρ := by
    intro ρ' b0 b1
    have hn : 0 < nu p ρ' := one_pos.trans (one_lt_nu h0 h1 b0 b1)
    have g := family_gibbs h0 h1 b0 b1 a0 a1
    rw [hZ] at g
    rw [fval, Uf, div_le_iff₀ hn]
    nlinarith [mul_le_mul_of_nonneg_left g hp1.le]
  have hbdd : BddAbove {x | ∃ ρ, 0 < ρ ∧ ρ < 1 ∧ 1 + p ≤ nu p ρ ∧ x = fval p ρ} :=
    ⟨_, by rintro _ ⟨ρ', b0, b1, -, rfl⟩; exact hub ρ' b0 b1⟩
  have hdom : ∀ P : PosIntDist, ∃ ρ', 0 < ρ' ∧ ρ' < 1 ∧ (1 + p) * meanRunLen P = nu p ρ' ∧
      1 + p ≤ nu p ρ' := by
    intro P
    have hm := one_le_mean P
    have h2 : 1 + p ≤ (1 + p) * meanRunLen P := by nlinarith
    obtain ⟨ρ', b0, b1, e⟩ := nu_surj h0 h1 (show 1 < (1 + p) * meanRunLen P by linarith)
    exact ⟨ρ', b0, b1, e.symm, by rw [e]; exact h2⟩
  have hfv : ∀ (P : PosIntDist) ρ', (1 + p) * meanRunLen P = nu p ρ' →
      fval p ρ' = (Real.log (Zf p ρ') - (1 + p) * meanRunLen P * Real.log ρ') / meanRunLen P := by
    intro P ρ' e
    have hm := mean_pos P
    rw [fval, ← e, div_eq_div_iff (mul_pos hp1 hm).ne' hm.ne']
    ring
  have hle : cap 0 p ≤ famB p := by
    refine csSup_le ⟨_, pm 0, rfl⟩ ?_
    rintro _ ⟨P, rfl⟩
    obtain ⟨ρ', b0, b1, e, hf⟩ := hdom P
    refine le_trans ?_ (le_csSup hbdd ⟨ρ', b0, b1, hf, rfl⟩)
    rw [hfv P ρ' e, rate]
    apply div_le_div_of_nonneg_right _ (mean_pos P).le
    linarith [family_bound h0 h1 b0 b1 P]
  have hle2 : famB p ≤ Uf p ρ := by
    obtain ⟨ρ', b0, b1, -, hf⟩ := hdom (pm 0)
    refine csSup_le ⟨_, ρ', b0, b1, hf, rfl⟩ ?_
    rintro _ ⟨ρ', b0, b1, -, rfl⟩; exact hub ρ' b0 b1
  refine ⟨hle, hle2, fun hf => le_antisymm hle2 ?_, fun h2 => le_antisymm ?_ hle, fun h2 => ?_⟩
  · refine le_trans (le_of_eq ?_) (le_csSup hbdd ⟨ρ, a0, a1, hf, rfl⟩)
    have hn : 0 < nu p ρ := one_pos.trans (one_lt_nu h0 h1 a0 a1)
    rw [fval, hZ, Uf, eq_div_iff hn.ne']
    ring
  · rw [((phase_transition h0 h1 a0 a1 hQ).1 h2).1]; exact hle2
  · obtain ⟨P, hP⟩ := exists_opt h0 h1 (cap_pos h0 h1 (le_refl (0 : ℝ)))
    obtain ⟨ρ', b0, b1, e, hf⟩ := hdom P
    refine lt_of_le_of_ne hle fun hc => ?_
    have h4 : (Real.log (Zf p ρ') - (1 + p) * meanRunLen P * Real.log ρ') / meanRunLen P ≤
        ((info p P).toReal + 0) / meanRunLen P := by
      have : fval p ρ' ≤ famB p := le_csSup hbdd ⟨ρ', b0, b1, hf, rfl⟩
      rw [← hc, ← (show rate 0 p P = cap 0 p from hP), hfv P ρ' e] at this
      exact this
    have hinfo : Real.log (Zf p ρ') - (1 + p) * meanRunLen P * Real.log ρ' ≤ (info p P).toReal := by
      by_contra hcon
      push_neg at hcon
      have := div_lt_div_of_pos_right (show (info p P).toReal + 0 <
        Real.log (Zf p ρ') - (1 + p) * meanRunLen P * Real.log ρ' by linarith) (mean_pos P)
      linarith
    have hout := family_bound_eq h0 h1 b0 b1 P hinfo
    have h3 := (family_output_iff h0 h1 b0 b1).1 ⟨P, hout⟩
    have hb0 : 0 ≤ bb p ρ' := bb_nonneg h1 h0 b0.le
    have hD : 1 ≤ Dc (bb p ρ') := (Dc_ge_one_iff hb0).2 ((bb_ge_iff h0 h1 ρ').2 h3)
    have hpos : ∀ r, 0 < P.pmf r := by
      intro r
      rw [pmf_eq_Binv h1 hout, Yl_Binv h0 h1]
      exact mul_pos (inv_pos.2 (Zf_pos h0 h1 b0 b1)) (Binv_pos h0 h1 b0 hD r)
    have hc0 : 0 ≤ cap 0 p := (cap_pos h0 h1 (le_refl (0 : ℝ))).le
    have key : ∀ r : ℕ, cap 0 p * ((r + 1 : ℕ) : ℝ) - 0 =
        Real.log (Zf p ρ') - (1 + p) * ((r + 1 : ℕ) : ℝ) * Real.log ρ' := by
      intro r
      have k1 := kkt_eq h0 h1 hP (hpos r).ne'
      rw [hout, (row_div_Yl h0 h1 b0 b1 r).1] at k1
      exact ((ENNReal.ofReal_eq_ofReal_iff (row_div_Yl h0 h1 b0 b1 r).2
        (by have : (0 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := Nat.cast_nonneg _; nlinarith)).1 k1).symm
    have e0 := key 0
    have e1 := key 1
    norm_num at e0 e1
    have hlog : Real.log (Zf p ρ') = 0 := by linarith
    have hZ' : Zf p ρ' = 1 := Real.eq_one_of_pos_of_log_eq_zero (Zf_pos h0 h1 b0 b1) hlog
    have := Zf_strictMono h0 h1 a0.le (lt_of_lt_of_le h2 h3) b1
    linarith

/-- In the exact range the normalizing root itself is admissible. -/
lemma root_admissible (h0 : 0 < p) (h1 : p < 1) {ρ : ℝ} (a1 : ρ < 1)
    (h2 : 2 * (1 + Real.sqrt 2) * p / (1 - p) ≤ ρ) : 1 + p ≤ nu p ρ := by
  obtain ⟨P, -, -, hm, -⟩ := fixed_mean_exact h0 h1 a1 h2
  rw [← hm]
  have := one_le_mean P
  nlinarith

end InfoTheory.PaperProofs.SingleDuplicationStickyCapacity
