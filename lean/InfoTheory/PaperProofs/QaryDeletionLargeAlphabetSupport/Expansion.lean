import InfoTheory.PaperProofs.QaryDeletionLargeAlphabetSupport.Converse
import InfoTheory.PaperProofs.QaryDeletionLargeAlphabetSupport.Repetition

/-! The large-alphabet sandwich. -/
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
open MeasureTheory Real ProbabilityTheory Filter
open scoped ENNReal Topology unitInterval NNReal Nat
namespace InfoTheory.PaperProofs.QaryDeletion

theorem nonneg_of_deriv {F F' : ℝ → ℝ} (h : ∀ x, HasDerivAt F (F' x) x) (h0 : F 0 = 0)
    (hp : ∀ x, 0 ≤ x → 0 ≤ F' x) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ F x := by
  have hm : MonotoneOn F (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ => (h y).continuousAt.continuousWithinAt)
      (fun y _ => (h y).differentiableAt.differentiableWithinAt) fun y hy => ?_
    rw [(h y).deriv]
    rw [interior_Ici] at hy
    exact hp y (le_of_lt hy)
  rw [← h0]
  exact hm Set.self_mem_Ici hx hx

theorem expneg_deriv (x : ℝ) : HasDerivAt (fun y => exp (-y)) (-exp (-x)) x := by
  simpa using ((hasDerivAt_id x).neg.exp)

theorem exp_neg_two {x : ℝ} (hx : 0 ≤ x) : exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  have h := nonneg_of_deriv (F := fun y => 1 - y + y ^ 2 / 2 - exp (-y))
    (F' := fun y => y - 1 + exp (-y)) (fun y => by
      refine ((((hasDerivAt_const y (1:ℝ)).sub (hasDerivAt_id y)).add
        (((hasDerivAt_id y).pow 2).div_const 2)).sub (expneg_deriv y)).congr_deriv ?_
      simp; ring) (by simp) (fun y hy => by linarith [add_one_le_exp (-y)]) hx
  linarith

theorem exp_neg_three {x : ℝ} (hx : 0 ≤ x) : 1 - x + x ^ 2 / 2 - x ^ 3 / 6 ≤ exp (-x) := by
  have h := nonneg_of_deriv (F := fun y => exp (-y) - (1 - y + y ^ 2 / 2 - y ^ 3 / 6))
    (F' := fun y => 1 - y + y ^ 2 / 2 - exp (-y)) (fun y => by
      refine ((expneg_deriv y).sub ((((hasDerivAt_const y (1:ℝ)).sub (hasDerivAt_id y)).add
        (((hasDerivAt_id y).pow 2).div_const 2)).sub (((hasDerivAt_id y).pow 3).div_const 6))).congr_deriv ?_
      simp; ring) (by simp) (fun y hy => by linarith [exp_neg_two hy]) hx
  linarith

theorem exp_neg_four {x : ℝ} (hx : 0 ≤ x) :
    exp (-x) ≤ 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 := by
  have h := nonneg_of_deriv (F := fun y => 1 - y + y ^ 2 / 2 - y ^ 3 / 6 + y ^ 4 / 24 - exp (-y))
    (F' := fun y => exp (-y) - (1 - y + y ^ 2 / 2 - y ^ 3 / 6)) (fun y => by
      refine (((((((hasDerivAt_const y (1:ℝ)).sub (hasDerivAt_id y)).add
        (((hasDerivAt_id y).pow 2).div_const 2)).sub (((hasDerivAt_id y).pow 3).div_const 6)).add
        (((hasDerivAt_id y).pow 4).div_const 24))).sub (expneg_deriv y)).congr_deriv ?_
      simp; ring) (by simp) (fun y hy => by linarith [exp_neg_three hy]) hx
  linarith

theorem rdef_lower {x : ℝ} (hx : 0 < x) : x / 2 - x ^ 2 / 6 ≤ rdef x := by
  have h := exp_neg_three hx.le
  have h1 : (1 - exp (-x)) / x ≤ 1 - x / 2 + x ^ 2 / 6 := by
    rw [div_le_iff₀ hx]; nlinarith
  unfold rdef; linarith

theorem rdef_upper {x : ℝ} (hx : 0 < x) : rdef x ≤ x / 2 := by
  have h := exp_neg_two hx.le
  have h1 : 1 - x / 2 ≤ (1 - exp (-x)) / x := by
    rw [le_div_iff₀ hx]; nlinarith
  unfold rdef; linarith

theorem rdef_upper' {x : ℝ} (hx : 0 < x) : rdef x ≤ x / 2 - x ^ 2 / 6 + x ^ 3 / 24 := by
  have h := exp_neg_four hx.le
  have h1 : 1 - x / 2 + x ^ 2 / 6 - x ^ 3 / 24 ≤ (1 - exp (-x)) / x := by
    rw [le_div_iff₀ hx]; nlinarith
  unfold rdef; linarith

theorem rdef_third {x : ℝ} (hx : 1 ≤ x) : 1 / 3 ≤ rdef x := by
  rcases le_total x 2 with h | h
  · have := rdef_lower (by linarith : 0 < x)
    nlinarith
  · unfold rdef
    have h1 : (1 - exp (-x)) / x ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith [exp_pos (-x)]
    linarith

/-- `x r'(x)`. -/
def slope (x : ℝ) : ℝ := (1 - (1 + x) * exp (-x)) / x

theorem rdef_deriv {x : ℝ} (hx : x ≠ 0) : HasDerivAt rdef (slope x / x) x := by
  have h := (hasDerivAt_const x (1:ℝ)).sub
    (((hasDerivAt_const x (1:ℝ)).sub (expneg_deriv x)).div (hasDerivAt_id x) hx)
  have e : slope x / x = 0 - ((0 - -exp (-x)) * id x - (1 - exp (-x)) * 1) / id x ^ 2 := by
    unfold slope; simp only [id]; field_simp; ring
  rw [e]
  exact h

theorem slope_deriv {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt slope ((x ^ 2 * exp (-x) - (1 - (1 + x) * exp (-x))) / x ^ 2) x := by
  have h1 := (hasDerivAt_const x (1:ℝ)).sub
    (((hasDerivAt_const x (1:ℝ)).add (hasDerivAt_id x)).mul (expneg_deriv x))
  have h := h1.div (hasDerivAt_id x) hx
  refine h.congr_deriv ?_
  simp only [id]
  congr 1
  simp
  ring

theorem slope_mono : MonotoneOn slope (Set.Ioc 0 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 1)
    (fun y hy => (slope_deriv hy.1.ne').continuousAt.continuousWithinAt)
    (fun y hy => ?_) fun y hy => ?_
  · rw [interior_Ioc] at hy
    exact (slope_deriv hy.1.ne').differentiableAt.differentiableWithinAt
  · rw [interior_Ioc] at hy
    rw [(slope_deriv hy.1.ne').deriv]
    refine div_nonneg ?_ (sq_nonneg _)
    have h := abs_le.mp (abs_exp_sub_one_sub_id_le (x := y) (by rw [abs_of_pos hy.1]; exact hy.2.le))
    have h2 : exp y * exp (-y) = 1 := by rw [← exp_add]; simp
    have h3 : exp y * exp (-y) ≤ (1 + y + y ^ 2) * exp (-y) :=
      mul_le_mul_of_nonneg_right (by linarith [h.2]) (exp_pos _).le
    nlinarith

/-- Tangent inequality at the stationary point. -/
theorem slope_tangent {s x : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hx : 0 < x) (hx1 : x ≤ 1) :
    slope s * log (x / s) ≤ rdef x - rdef s := by
  let F : ℝ → ℝ := fun y => rdef y - slope s * log y
  have hd (y : ℝ) (hy : y ≠ 0) : HasDerivAt F ((slope y - slope s) / y) y := by
    have h := (rdef_deriv hy).sub ((Real.hasDerivAt_log hy).const_mul (slope s))
    convert h using 1
    field_simp
  have key : F s ≤ F x := by
    rcases le_total s x with h | h
    · have hm : MonotoneOn F (Set.Icc s 1) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc s 1)
          (fun y hy => (hd y (by linarith [hy.1] : (0:ℝ) < y).ne').continuousAt.continuousWithinAt)
          (fun y hy => ?_) fun y hy => ?_ <;> rw [interior_Icc] at hy
        · exact (hd y (by linarith [hy.1] : (0:ℝ) < y).ne').differentiableAt.differentiableWithinAt
        · have hy0 : 0 < y := by linarith [hy.1]
          rw [(hd y hy0.ne').deriv]
          exact div_nonneg (sub_nonneg.mpr
            (slope_mono ⟨hs, hs1⟩ ⟨hy0, hy.2.le⟩ hy.1.le)) hy0.le
      exact hm ⟨le_rfl, hs1⟩ ⟨h, hx1⟩ h
    · have hm : AntitoneOn F (Set.Ioc 0 s) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 s)
          (fun y hy => (hd y hy.1.ne').continuousAt.continuousWithinAt)
          (fun y hy => ?_) fun y hy => ?_ <;> rw [interior_Ioc] at hy
        · exact (hd y hy.1.ne').differentiableAt.differentiableWithinAt
        · rw [(hd y hy.1.ne').deriv]
          exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
            (slope_mono ⟨hy.1, hy.2.le.trans hs1⟩ ⟨hs, hs1⟩ hy.2.le)) hy.1.le
      exact hm ⟨hx, h⟩ ⟨hs, le_rfl⟩ h
  simp only [F] at key
  rw [log_div hx.ne' hs.ne']
  linarith

theorem logB_le {B : ℝ} (hB : 1024 ≤ B) : log B ≤ B / 100 := by
  have h1 : log (B / 1024) ≤ B / 1024 - 1 := log_le_sub_one_of_pos (by positivity)
  rw [log_div (by linarith) (by norm_num)] at h1
  have h2 : log 1024 = 10 * log 2 := by
    rw [show (1024:ℝ) = 2 ^ 10 by norm_num, log_pow]; norm_num
  have := log_two_lt_d9
  linarith

/-- `Z = e^s - 1` for `s` in the stationary window. -/
theorem window {B s : ℝ} (hB : 1024 ≤ B) (h1 : 2 / B ≤ s) (h2 : s ≤ 3 / B) :
    0 < s ∧ s ≤ 1 / 300 ∧ 2 ≤ B * s ∧ B * s ≤ 3 ∧ s ≤ exp s - 1 ∧ exp s - 1 ≤ s + s ^ 2 ∧
      log (exp s - 1) < 0 ∧ -(B / 100) ≤ log (exp s - 1) := by
  have hB0 : 0 < B := by linarith
  have hs : 0 < s := (by positivity : (0:ℝ) < 2 / B).trans_le h1
  have a1 : 2 ≤ B * s := by rw [div_le_iff₀ hB0] at h1; linarith
  have a2 : B * s ≤ 3 := by rw [le_div_iff₀ hB0] at h2; linarith
  have a3 : s ≤ 1 / 300 := by nlinarith
  have a4 : s ≤ exp s - 1 := by linarith [add_one_le_exp s]
  have a5 : exp s - 1 ≤ s + s ^ 2 := by
    have := abs_le.mp (abs_exp_sub_one_sub_id_le (x := s) (by rw [abs_of_pos hs]; linarith))
    linarith [this.2]
  refine ⟨hs, a3, a1, a2, a4, a5, log_neg (by linarith) (by nlinarith), ?_⟩
  have h3 : log (1 / B) ≤ log (exp s - 1) := log_le_log (by positivity) (by
    refine le_trans ?_ (h1.trans a4)
    exact div_le_div_of_nonneg_right (by norm_num) hB0.le)
  rw [one_div, log_inv] at h3
  linarith [logB_le hB]

set_option maxHeartbeats 1000000 in
/-- The exponent is maximized at the stationary point. -/
theorem Phi_le {B s x : ℝ} (hB : 1024 ≤ B) (h1 : 2 / B ≤ s) (h2 : s ≤ 3 / B)
    (heq : (B + log (exp s - 1)) * slope s = 1) (hx : 0 < x) (hxt : x ≤ exp (B / 40)) :
    Phi B s (exp (-(B / 20))) x ≤ B - repLoss B s := by
  obtain ⟨hs, w1, w2, w3, w4, w5, w6, w7⟩ := window hB h1 h2
  have hB0 : 0 < B := by linarith
  set l := log (exp s - 1) with hl
  have hA : 0 < B + l := by linarith
  have hu : 0 < 1 - exp (-s) := by
    rw [sub_pos, exp_lt_one_iff]; linarith
  have hh : hb (1 - exp (-s)) = s - (1 - exp (-s)) * l := by
    have e : exp s - 1 = exp s * (1 - exp (-s)) := by
      rw [mul_sub, ← exp_add]; simp
    have hle : l = s + log (1 - exp (-s)) := by
      rw [hl, e, log_mul (exp_pos _).ne' hu.ne', log_exp]
    rw [hb, negMulLog, negMulLog, hle]
    rw [show 1 - (1 - exp (-s)) = exp (-s) by ring, log_exp]
    ring
  have hf : repLoss B s = 1 - l + (B + l) * rdef s := by
    unfold repLoss
    rw [hh]
    unfold rdef
    field_simp
    ring
  have hlog := log_div hx.ne' hs.ne'
  rw [hf, Phi, log_exp, neg_neg, ← hl]
  have hrx := rdef_nonneg hx
  have hdrop : max (B / 20 + l - exp (-x) / (2 * x)) 0 ≤ B / 20 + l ∨
      max (B / 20 + l - exp (-x) / (2 * x)) 0 = 0 := by
    rcases le_total (B / 20 + l - exp (-x) / (2 * x)) 0 with h | h
    · right; exact max_eq_right h
    · left; rw [max_eq_left h]
      have : 0 ≤ exp (-x) / (2 * x) := by positivity
      linarith
  rcases le_total (B * x) 8 with h8 | h8
  · have hx1 : x ≤ 1 / 128 := by nlinarith
    have hc : B / 20 + l - exp (-x) / (2 * x) ≤ 0 := by
      have e1 : 1 - x ≤ exp (-x) := by linarith [add_one_le_exp (-x)]
      have e2 : B / 20 ≤ exp (-x) / (2 * x) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith
      linarith
    rw [max_eq_right hc]
    have h3 := slope_tangent hs (by linarith) hx (by linarith)
    have h4 := mul_le_mul_of_nonneg_left h3 hA.le
    rw [← mul_assoc, heq, one_mul] at h4
    nlinarith
  · have hrs := mul_le_mul_of_nonneg_left (rdef_upper hs) hA.le
    have hrs2 : (B + l) * rdef s ≤ 3 / 2 := by nlinarith
    have hD : 0 ≤ B / 20 + l := by linarith
    have hm : max (B / 20 + l - exp (-x) / (2 * x)) 0 * rdef x ≤ (B / 20 + l) * rdef x := by
      refine mul_le_mul_of_nonneg_right ?_ hrx
      rcases hdrop with h | h
      · exact h
      · rw [h]; exact hD
    have hls : log (x / s) ≤ log (B * x / 2) := by
      refine log_le_log (by positivity) ?_
      rw [div_le_div_iff₀ hs (by norm_num)]; nlinarith
    suffices H : log (B * x / 2) + 3 / 2 ≤ 19 / 20 * B * rdef x by linarith
    have hl2 := log_two_lt_d9
    rcases le_total x 1 with hx1 | hx1
    · have hr := rdef_lower hx
      rcases le_total (B * x) 64 with h64 | h64
      · have hx2 : x ≤ 1 / 16 := by nlinarith
        have k1 : log (B * x / 8) ≤ B * x / 8 - 1 := log_le_sub_one_of_pos (by positivity)
        have k2 : log (B * x / 2) = log (B * x / 8) + 2 * log 2 := by
          rw [show B * x / 2 = B * x / 8 * 2 ^ 2 by ring, log_mul (by positivity) (by norm_num),
            log_pow]; norm_num
        have k3 : B * x * (47 / 96) ≤ B * rdef x := by nlinarith
        linarith
      · have k1 : log (B * x / 64) ≤ B * x / 64 - 1 := log_le_sub_one_of_pos (by positivity)
        have k2 : log (B * x / 2) = log (B * x / 64) + 5 * log 2 := by
          rw [show B * x / 2 = B * x / 64 * 2 ^ 5 by ring, log_mul (by positivity) (by norm_num),
            log_pow]; norm_num
        have k3 : B * x * (1 / 3) ≤ B * rdef x := by nlinarith
        linarith
    · have hr := rdef_third hx1
      have k1 : log (B * x / 2) ≤ log B + B / 40 := by
        have : log (B * x / 2) ≤ log (B * x) := log_le_log (by positivity) (by
          have : 0 < B * x := by positivity
          linarith)
        rw [log_mul hB0.ne' hx.ne'] at this
        have h5 := log_le_log hx hxt
        rw [log_exp] at h5
        linarith
      have k2 := logB_le hB
      have k3 : B * (1 / 3) ≤ B * rdef x := mul_le_mul_of_nonneg_left hr hB0.le
      linarith

variable {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α] [DiscreteMeasurableSpace α]

theorem pois_id_ent_le {t : ℝ≥0} (ht : 0 < t) :
    ent (poissonMeasure t) (fun k => k) ≤ log (exp 1 * (t + 1)) :=
  ent_nat_le (pois_integrable t) (by exact_mod_cast ht) (pois_mean t).le

/-- Two-sided estimate of `ℓ` around the repetition value. -/
theorem power_sandwich (hB : 1024 ≤ log (Fintype.card α)) {s : ℝ}
    (h1 : 2 / log (Fintype.card α) ≤ s) (h2 : s ≤ 3 / log (Fintype.card α))
    (heq : (log (Fintype.card α) + log (exp s - 1)) * slope s = 1) :
    -hb (1 / Fintype.card α) ≤
        ell α - (log (Fintype.card α) - repLoss (log (Fintype.card α)) s) ∧
      ell α - (log (Fintype.card α) - repLoss (log (Fintype.card α)) s) ≤
        log (exp 1 * ((Fintype.card α : ℝ) ^ (1 / 40 : ℝ) + 1)) /
          (Fintype.card α : ℝ) ^ (1 / 40 : ℝ) +
        ((Fintype.card α : ℝ) ^ (1 / 40 : ℝ) + 1) / ((Fintype.card α : ℝ) ^ (1 / 40 : ℝ)) ^ 2 := by
  have hq0 : (0:ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hq : 2 ≤ Fintype.card α := by
    by_contra h
    have : Fintype.card α = 1 := by have := Fintype.card_pos (α := α); omega
    rw [this] at hB; simp at hB; linarith
  set B := log (Fintype.card α : ℝ) with hBd
  have hs := (window hB h1 h2).1
  classical
  constructor
  · obtain ⟨g1, g2⟩ := repetition_bound (α := α) hq hs
    linarith
  · have et : (Fintype.card α : ℝ) ^ (1 / 40 : ℝ) = exp (B / 40) := by
      rw [rpow_def_of_pos hq0, ← hBd]; congr 1; ring
    rw [et]
    set t := exp (B / 40) with ht
    have ht0 : 0 < t := exp_pos _
    have hw : exp (-(B / 20)) = (t ^ 2)⁻¹ := by
      rw [ht, ← exp_nat_mul, ← exp_neg]; congr 1; push_cast; ring
    have h := converse_of_bound (α := α) hq hs (w := exp (-(B / 20))) (exp_pos _) ht0
      fun y hy hyt => Phi_le hB h1 h2 heq hy hyt
    have hc : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht0.le
    have h3 := pois_id_ent_le (Real.toNNReal_pos.mpr ht0)
    rw [hc] at h3
    obtain ⟨p1, p2⟩ := pois_sq t.toNNReal
    have h4 : ∫ k, Gst (Fintype.card α) (exp (-(B / 20))) k ∂(poissonMeasure t.toNNReal) ≤
        (t + 1) / t := by
      have := integral_mono (Gst_integrable (α := α) hq (exp_pos (-(B / 20)))
        (K := fun k : ℕ => k) p1) (p1.mul_const (exp (-(B / 20)))) fun k => Gst_le hq (exp_pos _) k
      rw [integral_mul_const, p2, hc] at this
      refine this.trans (le_of_eq ?_)
      rw [hw]
      field_simp
    have h5 := div_le_div_of_nonneg_right (add_le_add h3 h4) ht0.le
    have h6 : (log (exp 1 * (t + 1)) + (t + 1) / t) / t =
        log (exp 1 * (t + 1)) / t + (t + 1) / t ^ 2 := by field_simp
    linarith

end InfoTheory.PaperProofs.QaryDeletion
end
