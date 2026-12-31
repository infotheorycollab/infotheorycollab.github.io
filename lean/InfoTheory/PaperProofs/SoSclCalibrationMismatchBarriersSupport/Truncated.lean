module
public import InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriersSupport.BmsQuantilesDispersion
public import InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriersSupport.IidCdf

/-! Lower truncation for BMS information densities. The conditional
second moment is bounded by centering the clipped score at H, so a rare
component only loses its own binary entropy in the lower bound. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriers.Cdf
open Real MeasureTheory Dispersion Filter

def raw (h p : ℝ) := h + log p / log 2
def clip (b h p : ℝ) := max (raw h p) (-(2*b))

def pair (p : ℝ) (f : ℝ → ℝ) := p*f p + (1-p)*f (1-p)

theorem rare_mass {p s b : ℝ} (hp : 0 ≤ p) (hs : 0 < s) (h : p ≤ s)
    (hb : 4 ≤ b) (he : log s = -2*b*log 2) :
    -p*(log p/log 2) ≤ 2*b*s := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  rcases hp.eq_or_lt with hp|hp
  · rw [← hp]; simp; nlinarith
  have ht := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hs hp)) hp.le
  rw [log_div hs.ne' hp.ne', mul_sub p (s/p), mul_div_cancel₀ _ hp.ne'] at ht
  have hl' : 1 ≤ -log s := by
    rw [he]; nlinarith [log_two_gt_d9]
  have hu := mul_le_mul_of_nonneg_left hl' (sub_nonneg.mpr h)
  rw [← mul_div_assoc,div_le_iff₀ hl]
  rw [he] at ht hu
  linarith only [ht,hu]

theorem same {p s b h : ℝ} (hs : 0 < s) (hsp : s ≤ p) (hh : 0 ≤ h)
    (he : log s = -2*b*log 2) : clip b h p = raw h p := by
  apply max_eq_left
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hd : -2*b ≤ log p / log 2 := (le_div_iff₀ hl).mpr (he.symm.le.trans (log_le_log hs hsp))
  unfold raw
  linarith

theorem pair_raw (h p : ℝ) : pair p (raw h) = h - H p := by
  rw [pair,H,binEntropy_eq_negMulLog_add_negMulLog_one_sub,negMulLog_def,raw,raw]
  ring

theorem mean_pair {p s b h : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1/2)
    (hs : 0 < s) (hsm : s ≤ 1/10) (hb : 4 ≤ b) (hh : 0 ≤ h)
    (he : log s = -2*b*log 2) :
    h-H p ≤ pair p (clip b h) ∧ pair p (clip b h) ≤ h-H p + 2*b*s := by
  rw [← pair_raw, pair, pair, same hs (show s ≤ 1-p by linarith) hh he]
  have h1 : raw h p ≤ clip b h p := le_max_left _ _
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h1 hp]
  by_cases hsp : s ≤ p
  · rw [same hs hsp hh he]
    have hb0 : 0 < b := by linarith
    linarith [show 0 < 2*b*s by positivity]
  have ht := rare_mass hp hs (le_of_not_ge hsp) hb he
  unfold clip
  rcases le_total (raw h p) (-(2*b)) with h0|h0
  · rw [max_eq_right h0]
    unfold raw
    linarith only [ht,mul_nonneg hp hh,mul_nonneg hp (show 0 ≤ b by linarith)]
  rw [max_eq_left h0]
  nlinarith

theorem entropy_tail {p s b : ℝ} (hp : 0 ≤ p) (hs : 0 < s) (h : p ≤ s) (hsm : s ≤ 1/10)
    (hb : 4 ≤ b) (he : log s = -2*b*log 2) : H p ≤ 4*b*s := by
  have h1 : 0 < 1-p := by linarith
  have hl : 0 < log 2 := log_pos (by norm_num)
  have h0 := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (inv_pos.mpr h1)) h1.le
  rw [log_inv, mul_sub, mul_inv_cancel₀ h1.ne'] at h0
  have h2 : -(1-p)*log (1-p)/log 2 ≤ 2*s := by
    rw [div_le_iff₀ hl]
    nlinarith [log_two_gt_d9]
  have ht := rare_mass hp hs h hb he
  rw [H,binEntropy_eq_negMulLog_add_negMulLog_one_sub,negMulLog_def,add_div,mul_div_assoc]
  nlinarith

theorem square_pair {p s b h : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1/2)
    (hs : 0 < s) (hsm : s ≤ 1/10) (hb : 4 ≤ b) (hh : 0 ≤ h)
    (he : log s = -2*b*log 2) :
    h^2 + (1-2*h)*H p - 4*b*s ≤ pair p (fun q => (clip b h q)^2) := by
  have hs' : H p - 4*b*s ≤ pair p (fun q => (clip b h q-h)^2) := by
    by_cases ht : s ≤ p
    · rw [pair,same hs ht hh he,same hs (show s ≤ 1-p by linarith) hh he]
      simp only [raw, add_sub_cancel_left]
      change H p - 4*b*s ≤ second p
      rw [within hp hu]
      rcases hp.eq_or_lt with hp|hp
      · linarith
      nlinarith [dispersion hp hu]
    have hz := entropy_tail hp hs (le_of_not_ge ht) hsm hb he
    apply le_trans (sub_nonpos.mpr hz)
    exact add_nonneg (mul_nonneg hp (sq_nonneg _))
      (mul_nonneg (show 0 ≤ 1-p by linarith) (sq_nonneg _))
  have h0 := mul_le_mul_of_nonneg_left (mean_pair hp hu hs hsm hb hh he).1 hh
  unfold pair at *
  linarith only [hs',h0]


universe u v
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Γ : Type v} [MeasurableSpace Γ] {ν : Measure Γ} [IsProbabilityMeasure ν]

/-- The BSC-mixture representation of the centered information density.
Conditional on q, log posterior equals log q with probability q and
log(1-q) otherwise. The representation is for arbitrary test functions. -/
structure ScoreLaw (μ : Measure Ω) (ν : Measure Γ) (X : Ω → ℝ) (q : Γ → ℝ) (h : ℝ) where
  measurable : Measurable X
  upper : ∀ y, X y ≤ 1
  box : ∀ z, q z ∈ Set.Icc (0:ℝ) (1/2)
  iq : Integrable (fun z => H (q z)) ν
  entropy : (∫ z, H (q z) ∂ν) = h
  transform : ∀ f : ℝ → ℝ, Measurable f → Integrable (fun y => f (X y)) μ →
    Integrable (fun z => pair (q z) (fun p => f (raw h p))) ν ∧
    (∫ y, f (X y) ∂μ) = ∫ z, pair (q z) (fun p => f (raw h p)) ∂ν

variable {X : Ω → ℝ} {q : Γ → ℝ} {h : ℝ} (P : ScoreLaw μ ν X q h)

include P in
theorem moments {s b : ℝ} (hs : 0 < s) (hsm : s ≤ 1/10) (hb : 4 ≤ b)
    (he : log s = -2*b*log 2) (small : 2*b*s ≤ 1)
    (tail : 22*b*s ≤ h*(1-h)) :
    let Y := fun y => max (X y) (-(2*b))
    let a := ∫ y, Y y ∂μ
    0 ≤ a ∧ a ≤ 2*b*s ∧ h*(1-h)/2 ≤ ∫ y, (Y y-a)^2 ∂μ := by
  intro Y a
  have hh : 0 ≤ h := by nlinarith [mul_pos (by linarith : 0 < 22*b) hs]
  have hy : Measurable Y := P.measurable.max measurable_const
  have hy' (y : Ω) : |Y y| ≤ 2*b :=
    abs_le.mpr ⟨le_max_right _ _, max_le ((P.upper y).trans (by linarith)) (by linarith)⟩
  have iy : Integrable Y μ :=
    Integrable.of_bound hy.aestronglyMeasurable (2*b)
      (Eventually.of_forall fun y => by rw [norm_eq_abs]; exact hy' y)
  have iy2 : Integrable (fun y => Y y ^ 2) μ := by
    apply Integrable.of_bound (hy.pow_const _).aestronglyMeasurable ((2*b)^2)
    exact Eventually.of_forall fun y => by
      simpa [norm_eq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hy' y) 2
  have eq := P.transform (fun t => max t (-(2*b))) (measurable_id.max measurable_const) iy
  have eq2 := P.transform (fun t => (max t (-(2*b)))^2)
    ((measurable_id.max measurable_const).pow_const 2) iy2
  have m (z : Γ) := mean_pair (P.box z).1 (P.box z).2 hs hsm hb hh he
  have i0 : Integrable (fun z => h-H (q z)) ν := (integrable_const h).sub P.iq
  have i1 : Integrable (fun z => h-H (q z)+2*b*s) ν := i0.add (integrable_const _)
  have a0 := integral_mono i0 eq.1 (fun z => (m z).1)
  have a1 := integral_mono eq.1 i1 (fun z => (m z).2)
  rw [← eq.2,integral_sub (integrable_const _) P.iq, P.entropy,integral_const,
    probReal_univ,one_smul,sub_self] at a0
  rw [← eq.2,integral_add i0 (integrable_const _), integral_sub (integrable_const _) P.iq,
    P.entropy,integral_const,integral_const,probReal_univ,one_smul,one_smul,sub_self,zero_add] at a1
  change 0 ≤ a at a0
  change a ≤ 2*b*s at a1
  refine ⟨a0,a1,?_⟩
  have i2 : Integrable (fun z => h^2+(1-2*h)*H (q z)) ν :=
    (integrable_const _).add (P.iq.const_mul _)
  have i3 : Integrable (fun z => h^2+(1-2*h)*H (q z)-4*b*s) ν := i2.sub (integrable_const _)
  have e := integral_mono i3 eq2.1 (fun z =>
    square_pair (P.box z).1 (P.box z).2 hs hsm hb hh he)
  rw [← eq2.2,integral_sub i2 (integrable_const _),
    integral_add (integrable_const _) (P.iq.const_mul _),integral_const_mul,P.entropy,
    integral_const,integral_const,probReal_univ,one_smul,one_smul] at e
  change h^2 + (1-2*h)*h - 4*b*s ≤ ∫ y, Y y ^ 2 ∂μ at e
  have ic : Integrable (fun y => Y y ^ 2 - Y y * (2*a)) μ := iy2.sub (iy.mul_const _)
  simp_rw [show ∀ y, (Y y - a)^2 = Y y ^ 2 - Y y*(2*a) + a^2 from fun y => by ring]
  rw [integral_add ic (integrable_const _),integral_sub iy2 (iy.mul_const _),
    integral_mul_const,integral_const,probReal_univ,one_smul]
  change _ ≤ (∫ y, Y y ^ 2 ∂μ) - a*(2*a) + a^2
  have hsq : a^2 ≤ 2*b*s := by nlinarith [a1.trans small]
  linarith

include P in
theorem tail_lower (be : Shevtsova.{u}) {M : ℕ} (hn : 16 ≤ M)
    {δ : ℝ} (hd : 0 < δ) (hl : δ ≤ h*(1-h))
    (tail : 22*(log (M:ℝ)/log 2)/(M:ℝ)^2 ≤ h*(1-h)) (t : ℝ) :
    let b := log (M:ℝ)/log 2
    let Y := fun y => max (X y) (-(2*b))
    let a := ∫ y, Y y ∂μ
    let V := ∫ y, (Y y-a)^2 ∂μ
    a ≤ 2*b/(M:ℝ)^2 ∧ h*(1-h)/2 ≤ V ∧
    Φ ((t-2*b/M)/√((M:ℝ)*V)) - 4*b/√((M:ℝ)*δ) ≤
      (iid μ M).real {ω | (∑ i, X (ω i)) ≤ t} := by
  intro b Y a V
  have hm : (16:ℝ) ≤ M := by exact_mod_cast hn
  have hm' : (0:ℝ) < M := by linarith
  have hp : 0 < log 2 := log_pos (by norm_num)
  have hb : 4 ≤ b := by
    have e := log_le_log (show (0:ℝ) < 2^4 by norm_num)
      (show (2:ℝ)^4 ≤ M by norm_num; exact hn)
    rw [log_pow] at e
    norm_num at e
    exact (le_div_iff₀ hp).mpr e
  let s := 1/(M:ℝ)^2
  have hs : 0 < s := by unfold s; positivity
  have hsm : s ≤ 1/10 := by
    unfold s
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have he : log s = -2*b*log 2 := by
    rw [show s = 1/(M:ℝ)^2 by rfl, log_div one_ne_zero (by positivity), log_one, log_pow,
      mul_assoc, show b * log 2 = log (M:ℝ) from div_mul_cancel₀ _ hp.ne']
    norm_num
  have ht : 22*b*s ≤ h*(1-h) := by
    simpa [s,b,div_eq_mul_inv] using tail
  have small : 2*b*s ≤ 1 := by linarith [sq_nonneg (h-1/2)]
  obtain ⟨h0,h1,h2⟩ := moments P hs hsm hb he small ht
  have ha : a ≤ 2*b/(M:ℝ)^2 := by simpa [s,div_eq_mul_inv] using h1
  exact ⟨ha,h2,truncated be M hn X P.measurable P.upper b δ hb hd t h0 ha
    ((div_le_div_of_nonneg_right hl (by norm_num : (0:ℝ) ≤ 2)).trans h2)⟩

end InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriers.Cdf
