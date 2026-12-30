import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.GVCenter
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.ExpurgatedScale
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.ExpurgatedPrefix
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.ThresholdTransfer
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.ExponentComparison
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.BiasPinsker

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section

theorem shell_unit_log (m k : ℕ) (a d : ℝ) {lo hi : ℝ} (hl : lo ≤ hi) :
    sqrt (shellBound m k a d lo hi 1) =
      exp ((log ((k:ℝ)+2)-m*unitExponent a d hi)/2) := by
  unfold shellBound shellFactor unitExponent gvRate gvSlope
  rw [max_eq_right hl,rpow_one]
  rw [← exp_log (show 0 < (k:ℝ)+2 by positivity)]
  rw [← exp_add,← exp_add,log_exp,← exp_half]
  congr 2
  ring

theorem expurgated_finite {p q d lo hi N : ℝ} (hp : 0 < p ∧ p < 1/2)
    (hq : 0 ≤ q ∧ q < 1/2) (hd : 0 < d ∧ d < 1/2) (hl : lo ≤ hi)
    (hs : 0 < gvSlope d) (hb : gvSlope d < bscB p) {m l k M : ℕ}
    (hK : k+2 = 2*M) (hM : 0 < M)
    (h : pairBudget (log ((k:ℝ)+2)) N m l (gvRate d) (bscB p) (gvSlope d) d lo hi
      (unitExponent (idPlus p q) d hi)) :
    maximalCode p q (m+l) M (exp (-N)) := by
  rw [exp_neg]
  apply expurgated_prefix (lo:=lo) (hi:=hi) (ρ:=1) hp hq hd (by norm_num) (exp_pos N) hK hM
  intro u
  let K := log ((k:ℝ)+2)
  let U := -(m:ℝ)*gvRate d + (wordWeight u-m*d)*gvSlope d
  let V := shellBound m k (idPlus p q) d lo hi 1
  have ht : exp K = (k:ℝ)+2 := exp_log (by positivity)
  have hd' : 0 < d ∧ d < 1 := ⟨hd.1,by linarith [hd.2]⟩
  obtain ⟨h₁,h₂,h₃⟩ := budget_at_weight (w:=wordWeight u) hs hb h
  have H : exp K * (2 * (exp U * clippedEnvelope p d lo hi (exp N) V l u)) ≤ 1/2 := by
    unfold clippedEnvelope distanceWeight
    split
    · rename_i hw
      rw [mul_one]
      exact close_budget (h₁ hw)
    · rename_i hw
      have hx := le_of_not_gt hw
      rw [neg_mul,neg_mul]
      split
      · unfold V
        rw [shell_unit_log _ _ _ _ hl]
        exact far_budget (h₂ hx).1 (h₂ hx).2
      · rename_i ho
        have hy : m*(d+hi) < wordWeight u := lt_of_not_ge fun hy => ho ⟨hx,hy⟩
        simpa only [add_zero,exp_zero] using
          far_budget (T:=0) (h₂ hx).1 (by rw [add_zero]; exact h₃ hy)
  rw [ht] at H
  rw [word_change hd' u]
  have hp' := mul_le_mul_of_nonneg_right H (row_pos (sub_pos.mpr hd'.2) hd'.1 u).le
  unfold U V at hp'
  linarith only [hp']

end
open Lean Elab Command in
run_cmd do
  for result in #[``expurgated_finite,``shell_unit_log] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real Filter
noncomputable section

theorem expurgated_limit {p q d lo hi E α : ℝ} (hp : 0 < p ∧ p < 1/2)
    (hq : 0 ≤ q ∧ q < 1/2) (hd : 0 < d ∧ d < 1/2) (hl : 0 < lo ∧ lo < d)
    (hh : lo ≤ hi) (hα : 0 < α ∧ α < 1) (hR : 0 < gvRate d)
    (hs : 0 < gvSlope d) (hb : gvSlope d < bscB p)
    (hA : 0 < unitExponent (idPlus p q) d hi)
    (h : expurgationSlopes E (gvRate d) (bscB p) (gvSlope d) d lo hi α
      (unitExponent (idPlus p q) d hi)) :
    (∀ᶠ n : ℕ in atTop, maximalCode p q n (rateMessages (gvRate d) n) (exp (-(n:ℝ)*E))) ∧
      E ≤ lowerRate p q (gvRate d) := by
  have hB := hs.trans hb
  have ha := sub_pos.mpr hb
  have ht := hl.1.trans_le hh
  have h₁ := hl.1
  have h₂ := hd.1
  have hu : 0 < gvRate d+bscB p*d-(bscB p-gvSlope d)*lo := by
    linarith only [hR,mul_pos hs h₁,mul_lt_mul_of_pos_left hl.2 hB]
  have hw := eventually_budget hB hA hα (by positivity) hu (by positivity) h
  have hmax : ∀ᶠ n : ℕ in atTop,
      maximalCode p q n (rateMessages (gvRate d) n) (exp (-(n:ℝ)*E)) := by
    filter_upwards [hw,eventually_gt_atTop 0] with n hn hn'
    obtain ⟨hm,hc⟩ := rate_count hR hn'
    let M := rateMessages (gvRate d) n
    obtain ⟨k,hk⟩ : ∃ k : ℕ, k+2 = 2*M := ⟨2*M-2,by unfold M; omega⟩
    have he : (k:ℝ)+2 = 2*(M:ℝ) := by exact_mod_cast hk
    have hK : log ((k:ℝ)+2) ≤ log 4+n*gvRate d := by
      have h' : (k:ℝ)+2 ≤ 4*exp (n*gvRate d) := by unfold M at he; linarith
      have h'' := log_le_log (by positivity) h'
      rwa [log_mul (by norm_num) (exp_pos _).ne',log_exp] at h''
    obtain ⟨m,l,hml,hh'⟩ := hn _ hK
    have hf := expurgated_finite hp hq hd hh hs hb hk (by unfold M; omega) hh'
    rw [hml,← neg_mul] at hf
    exact hf
  refine ⟨hmax,achieve_limit hp hq hR (C:=1) zero_lt_one ?_⟩
  filter_upwards [hmax,eventually_gt_atTop 0] with n hn hn'
  rw [one_mul]
  exact maximal_to_average (lt_of_lt_of_le (by norm_num) (rate_count hR hn').1) hn

end
open Lean Elab Command in
run_cmd do
  let axioms ← Lean.collectAxioms ``expurgated_limit
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do throwError "expurgated_limit depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real Filter Set
noncomputable section

/-- Theorem 6(3). The gain coefficient depends only on p and R. The
quantified maximal-error codes have the asserted exponent at every sufficiently
large blocklength, with the blocklength threshold allowed to depend on q. -/
theorem expurgated_gain {p R : ℝ} (hp : 0 < p ∧ p < 1/2)
    (hR : 0 < R ∧ R < expurgatedRate p) :
    ∃ d ∈ Ioo (shellDistance p) (1/2), gvRate d = R ∧
      (∀ t ∈ Ioo (0:ℝ) (1/2), gvRate t = R → t = d) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ q : ℝ, 0 ≤ q ∧ q < 1/2 →
        (∀ᶠ n : ℕ in atTop, maximalCode p q n (rateMessages R n)
          (exp (-(n:ℝ)*(bscB p*d+c*(1-2*q)^2)))) ∧
        bscB p*d+c*(1-2*q)^2 ≤ lowerRate p q R ∧
        bscB p*d < lowerRate p q R := by
  obtain ⟨d,hd,h,hu⟩ := gv_center hp hR
  refine ⟨d,hd,h,hu,?_⟩
  subst R
  have hd' : 0 < d ∧ d < 1/2 := ⟨(random_parameters hp).1.trans hd.1,hd.2⟩
  obtain ⟨hs,hb⟩ := gv_slope_range hp hd
  have hB := hs.trans hb
  have h₁ := hd'.1
  have h₂ : 0 < 1-d := by linarith [hd'.2]
  have h₃ : 0 < 1-2*p := by linarith [hp.2]
  have hg : 0 < gainCoefficient p d := by unfold gainCoefficient; positivity
  obtain ⟨C,D,hC,hCD,hD,he,hc,hI,ht⟩ :=
    choose_scales hd' hs hb hg (gv_tangent hd')
  refine ⟨C*bscB p/4,by positivity,?_⟩
  intro q hq
  let u := (1-2*q)^2
  have hv : 0 < 1-2*q := by linarith [hq.2]
  have hr : 0 < u ∧ u ≤ 1 := by
    unfold u
    exact ⟨by positivity,by nlinarith [hq.1,hq.2]⟩
  have hA := unit_gain hp hq ⟨hd'.1,by linarith [hd'.2]⟩ (hC.trans hCD) he
  obtain ⟨hα,ha,hl,hl',hh,hS⟩ := scale_slopes hd' hs hb hg hC hCD hD hc hI ht hr hA
  have hA' : 0 < unitExponent (idPlus p q) d (D*u) := by
    have hp' : 0 < gainCoefficient p d*u/2 := by have := hr.1; positivity
    change gainCoefficient p d*u/2 ≤ unitExponent (idPlus p q) d (D*u)-gvRate d at hA
    linarith [hR.1]
  have hL := expurgated_limit hp hq hd' ⟨hl,hl'⟩ hh ⟨hα,by linarith⟩ hR.1 hs hb hA' hS
  rw [show C*bscB p/4*(1-2*q)^2 = C*u*bscB p/4 by unfold u; ring]
  exact ⟨hL.1,hL.2,(lt_add_of_pos_right _ (by positivity)).trans_le hL.2⟩

end
open Lean Elab Command in
run_cmd do
  let axioms ← Lean.collectAxioms ``expurgated_gain
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do throwError "expurgated_gain depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section

open Filter Set
variable {p R d : ℝ}

/-- The GV exponent minus the affine random-coding exponent is a KL cost. -/
theorem random_gap (hp : 0 < p ∧ p < 1/2) (d : ℝ) :
    bscB p*d - (randomIntercept p - gvRate d) = bernCost d (shellDistance p) := by
  have ht := (bsc_factor_range hp).1
  have h₁ : 1-shellDistance p = (1+2*sqrt (p*(1-p)))⁻¹ := by
    unfold shellDistance
    field_simp
    ring
  have h₂ : log (shellDistance p) =
      log (2*sqrt (p*(1-p))) - log (1+2*sqrt (p*(1-p))) :=
    log_div ht.ne' (by positivity)
  unfold bscB randomIntercept gvRate bernCost binEntropy
  rw [h₁,h₂]
  simp only [log_inv]
  ring

/-- Continuity in the echo crossover transfers the expurgated lower
bound to the fair echo. This does not need a known reliability formula. -/
theorem fair_expurgated (hp : 0 < p ∧ p < 1/2) (hR : 0 < R)
    (hg : ∀ q : ℝ, 0 ≤ q ∧ q < 1/2 → bscB p*d < lowerRate p q R) :
    bscB p*d ≤ upperExponent p (1/2) (rateMessages R) := by
  have hm : ∀ᶠ n in atTop, 2 ≤ rateMessages R n :=
    (eventually_gt_atTop 0).mono fun _ hn => (rate_count hR hn).1
  by_contra! hh
  let Δ := bscB p*d - upperExponent p (1/2) (rateMessages R)
  have hΔ : 0 < Δ := sub_pos.mpr hh
  let q := 1/2 - min 1 Δ / 8
  have hq : 1/4 ≤ q ∧ q < 1/2 := by
    unfold q
    constructor <;> linarith [min_le_left (1:ℝ) Δ,lt_min zero_lt_one hΔ]
  have hq₀ : 0 < q ∧ q < 1/2 := ⟨by linarith [hq.1],hq.2⟩
  have hs := (abs_le.mp (uniform_exponent_bound true hp hq _ hm)).2
  change upperExponent p q (rateMessages R) - upperExponent p (1/2) (rateMessages R)
    ≤ 2*(1-2*q) at hs
  have hb : ∀ᶠ n in atTop, 0 ≤ blockExponent p q n (rateMessages R n) ∧
      blockExponent p q n (rateMessages R n) ≤ log 2 - log (p*q) := by
    filter_upwards [hm,eventually_gt_atTop 0] with n h hn
    obtain ⟨hl,ht,hu,_⟩ := block_bounds hp hq₀ hn h
    exact ⟨hl.trans ht,hu⟩
  have ho : lowerRate p q R ≤ upperExponent p q (rateMessages R) :=
    liminf_le_limsup (isBoundedUnder_of_eventually_le (a:=log 2-log (p*q))
      (hb.mono fun _ e => e.2)) (isBoundedUnder_of_eventually_ge (a:=0) (hb.mono fun _ e => e.1))
  have hgap := (hg q ⟨hq₀.1.le,hq₀.2⟩).trans_le ho
  have he : 2*(1-2*q) ≤ Δ/2 := by unfold q; linarith [min_le_right (1:ℝ) Δ]
  have h := hs.trans he
  unfold Δ at h
  linarith only [h,hgap,hh]

theorem random_interval (hp : 0 < p ∧ p < 1/2) (hR : 0 < R)
    (hE : upperExponent p (1/2) (rateMessages R) ≤ randomIntercept p - R) :
    expurgatedRate p ≤ R := by
  by_contra! h
  obtain ⟨d,hd,he,_,_,_,hg⟩ := expurgated_gain hp ⟨hR,h⟩
  have hf := (fair_expurgated (d:=d) hp hR (fun q hq => (hg q hq).2.2)).trans hE
  obtain ⟨h₀,h₁,_⟩ := random_parameters hp
  have hb := bern_pinsker (u:=d) ⟨(h₀.trans hd.1).le,by linarith [hd.2]⟩
    (v:=shellDistance p) ⟨h₀,by linarith⟩
  rw [← random_gap hp,he] at hb
  linarith only [hf,hb,sq_pos_of_pos (sub_pos.mpr hd.1)]

/-- The cited no-feedback comparison alone suffices for the threshold bound.
In particular the rate restriction R ≥ R_ex follows inside the proof. -/
theorem threshold_from_comparison (hp : 0 < p ∧ p < 1/2) (hR : 0 < R)
    (hc : R < criticalRate p)
    (hE : upperExponent p (1/2) (rateMessages R) ≤ randomIntercept p - R) :
    ∃ q ∈ Ioc (0:ℝ) (1/2), identificationInfo p q (shellDistance p) = R-expurgatedRate p ∧
      q ≤ strictThreshold p R ∧ strictThreshold p R ≤ 1/2 ∧
      (R = expurgatedRate p → strictThreshold p R = 1/2) :=
  threshold_transfer hp hR ⟨random_interval hp hR hE,hc⟩ hE

end
open Lean Elab Command in
run_cmd do
  for result in #[``random_gap,``fair_expurgated,``random_interval,``threshold_from_comparison] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
