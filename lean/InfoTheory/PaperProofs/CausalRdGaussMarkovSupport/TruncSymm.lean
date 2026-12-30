import InfoTheory.PaperProofs.CausalRdGaussMarkovSupport.TruncGauss

/-!
# The symmetric truncated Gaussian is extremal among truncated Gaussians; the function `H_max`
-/

open MeasureTheory Filter Real intervalIntegral
open scoped Topology

namespace InfoTheory.PaperProofs.CausalRdGaussMarkov
namespace TG

/-- Sign of a one-sided derivative at a one-sided maximum. -/
lemma deriv_nonneg_of_left_max {f : ℝ → ℝ} {d x : ℝ} (hf : HasDerivAt f d x)
    (h : ∀ᶠ y in 𝓝[<] x, f y ≤ f x) : 0 ≤ d := by
  have ht := (hasDerivAt_iff_tendsto_slope.1 hf).mono_left
    (nhdsWithin_mono x (show Set.Iio x ⊆ {x}ᶜ from fun y hy => ne_of_lt hy))
  refine ge_of_tendsto ht ?_
  filter_upwards [h, self_mem_nhdsWithin] with y hy hyx
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (by linarith) (by linarith [show y < x from hyx])

lemma deriv_nonpos_of_right_max {f : ℝ → ℝ} {d x : ℝ} (hf : HasDerivAt f d x)
    (h : ∀ᶠ y in 𝓝[>] x, f y ≤ f x) : d ≤ 0 := by
  have ht := (hasDerivAt_iff_tendsto_slope.1 hf).mono_left
    (nhdsWithin_mono x (show Set.Ioi x ⊆ {x}ᶜ from fun y hy => ne_of_gt hy))
  refine le_of_tendsto ht ?_
  filter_upwards [h, self_mem_nhdsWithin] with y hy hyx
  rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [show x < y from hyx])

/-- Critical points of `F` are symmetric. -/
lemma critical_symm {γ a b : ℝ} (h : a < b)
    (h1 : 1 + mu a b * (b - mu a b) - γ * ((b - mu a b) ^ 2 - va a b) = 0)
    (h2 : 1 - mu a b * (mu a b - a) - γ * ((mu a b - a) ^ 2 - va a b) = 0) : a + b = 0 := by
  have hab : b - a ≠ 0 := (sub_pos.2 h).ne'
  have e1 : mu a b = γ * (a + b - 2 * mu a b) := by
    have : (b - a) * (mu a b - γ * (a + b - 2 * mu a b)) = 0 := by linear_combination h1 - h2
    have := (mul_eq_zero.1 this).resolve_left hab
    linarith
  have e2 : γ * ((mu a b - a) * (b - mu a b) - va a b) = 1 := by
    linear_combination (-1 : ℝ) * h1 + (b - mu a b) * e1
  have e3 : (a + b - 2 * mu a b) - mu a b * ((mu a b - a) * (b - mu a b) - va a b) = 0 := by
    linear_combination (-(a + b - 2 * mu a b)) * e2
      - ((mu a b - a) * (b - mu a b) - va a b) * e1
  rcases lt_trichotomy (a + b) 0 with h0 | h0 | h0
  · have h3 := skew_pos (neg_lt_neg h) (by linarith)
    rw [mu_neg, va_neg] at h3
    exfalso; linarith [show (-b + -a - 2 * -mu a b) - -mu a b * ((-mu a b - -b) * (-a - -mu a b)
      - va a b) = -((a + b - 2 * mu a b) - mu a b * ((mu a b - a) * (b - mu a b) - va a b)) by ring]
  · exact h0
  · exact absurd e3 (skew_pos h h0).ne'

/-- Jensen's inequality on an interval, in tangent form. -/
lemma jensen_exp {a b : ℝ} (h : a < b) {s : ℝ → ℝ} (hs : Continuous s) :
    Z a b * exp ((∫ x in a..b, s x * w x) / Z a b) ≤ ∫ x in a..b, exp (s x) * w x := by
  have hZ := Z_pos h
  have cw := continuous_w
  set M := (∫ x in a..b, s x * w x) / Z a b with hM
  have h1 : ∫ x in a..b, exp M * (w x + (s x * w x - M * w x)) ≤ ∫ x in a..b, exp (s x) * w x := by
    refine integral_mono_on h.le (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun x _ => ?_
    have h2 := add_one_le_exp (s x - M)
    have h3 : exp (s x) = exp M * exp (s x - M) := by rw [← exp_add]; congr 1; ring
    rw [h3]
    have := mul_le_mul_of_nonneg_left h2 (mul_nonneg (exp_pos M).le (w_pos x).le)
    nlinarith
  refine le_trans (le_of_eq ?_) h1
  rw [intervalIntegral.integral_const_mul,
    ilin3 (F := fun x => w x + (s x * w x - M * w x)) (f := w) (g := fun x => s x * w x) (h := w)
      (a := 1) (b := 1) (c := -M) cw (hs.mul cw) cw fun x => by ring]
  change _ = exp M * (1 * Z a b + 1 * _ + -M * Z a b)
  have : (∫ x in a..b, s x * w x) = M * Z a b := by rw [hM]; field_simp
  rw [this]; ring

/-- Width bound. -/
lemma log_Z_le_width {a b : ℝ} (h : a < b) :
    log (Z a b) + (va a b + mu a b ^ 2) / 2 ≤ log (b - a) := by
  have hZ := Z_pos h
  have h1 := jensen_exp h (s := fun x => x ^ 2 / 2) (by fun_prop)
  have e1 : ∫ x in a..b, exp (x ^ 2 / 2) * w x = b - a := by
    have : (fun x => exp (x ^ 2 / 2) * w x) = fun _ => (1 : ℝ) := by
      funext x; unfold w; rw [← exp_add]; convert exp_zero using 2; ring
    rw [this]; simp
  have e2 : (∫ x in a..b, x ^ 2 / 2 * w x) / Z a b = (va a b + mu a b ^ 2) / 2 := by
    have h2 := va_eq h 0
    have : (fun x => x ^ 2 / 2 * w x) = fun x => (1 / 2) * ((x - 0) ^ 2 * w x) := by funext x; ring
    rw [this, intervalIntegral.integral_const_mul, h2]; field_simp; ring
  rw [e1, e2] at h1
  have h3 := log_le_log (by positivity) h1
  rwa [log_mul hZ.ne' (exp_pos _).ne', log_exp] at h3

/-- Tail bound. -/
lemma log_Z_le_tail {a b : ℝ} (ha : 0 < a) (h : a < b) :
    log (Z a b) + mu a b ^ 2 / 2 ≤ 1 - log a := by
  have hZ := Z_pos h
  have h1 := jensen_exp h (s := fun x => x ^ 2 / 2 - a * (x - a)) (by fun_prop)
  have e1 : ∫ x in a..b, exp (x ^ 2 / 2 - a * (x - a)) * w x ≤ 1 / a := by
    have e : (fun x => exp (x ^ 2 / 2 - a * (x - a)) * w x) = fun x => exp (-a * (x - a)) := by
      funext x; unfold w; rw [← exp_add]; congr 1; ring
    have h2 := integral_eq_sub_of_hasDerivAt (f := fun x => -exp (-a * (x - a)) / a)
      (f' := fun x => exp (-a * (x - a))) (a := a) (b := b) (fun x _ => by
        have h := (((hasDerivAt_id x).sub_const a).const_mul (-a)).exp
        refine HasDerivAt.congr_deriv (h.neg.div_const a) ?_
        simp only [id]; field_simp)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [e, h2]
    have := exp_pos (-a * (b - a))
    simp only [sub_self, mul_zero, exp_zero]
    rw [← sub_nonneg]
    have : 1 / a - (-exp (-a * (b - a)) / a - -1 / a) = exp (-a * (b - a)) / a := by ring
    rw [this]; positivity
  have e2 : (∫ x in a..b, (x ^ 2 / 2 - a * (x - a)) * w x) / Z a b
      = (va a b + mu a b ^ 2) / 2 - a * (mu a b - a) := by
    have h2 := va_eq h 0
    have h3 := mu_eq h a
    rw [ilin2 (F := fun x => (x ^ 2 / 2 - a * (x - a)) * w x) (f := fun x => (x - 0) ^ 2 * w x)
      (g := fun x => (x - a) * w x) (a := 1 / 2) (b := -a) (by fun_prop) (by fun_prop)
      fun x => by ring, h2, h3]
    field_simp; ring
  have h3 := log_le_log (by positivity) (h1.trans e1)
  rw [log_mul hZ.ne' (exp_pos _).ne', log_exp, e2, one_div, log_inv] at h3
  have h4 := edge_bound h
  have h5 := va_pos h
  have h6 := (mu_mem h).1
  nlinarith [sq_nonneg (mu a b - a)]

lemma continuous_Z : Continuous fun z : ℝ × ℝ => Z z.1 z.2 := by
  have hc : Continuous fun x => ∫ t in (0 : ℝ)..x, w t :=
    intervalIntegral.continuous_primitive (fun a b => continuous_w.intervalIntegrable a b) 0
  have e : (fun z : ℝ × ℝ => Z z.1 z.2)
      = fun z => (∫ t in (0 : ℝ)..z.2, w t) - ∫ t in (0 : ℝ)..z.1, w t := by
    funext z
    unfold Z
    rw [intervalIntegral.integral_interval_sub_left (continuous_w.intervalIntegrable _ _)
      (continuous_w.intervalIntegrable _ _)]
  rw [e]; exact (hc.comp continuous_snd).sub (hc.comp continuous_fst)

lemma continuousOn_F (γ : ℝ) : ContinuousOn (fun z : ℝ × ℝ => F γ z.1 z.2) {z | z.1 < z.2} := by
  have hZ : ∀ z ∈ {z : ℝ × ℝ | z.1 < z.2}, Z z.1 z.2 ≠ 0 := fun z hz => (Z_pos hz).ne'
  have cZ : ContinuousOn (fun z : ℝ × ℝ => Z z.1 z.2) {z | z.1 < z.2} := continuous_Z.continuousOn
  have cw := continuous_w
  have cm : ContinuousOn (fun z : ℝ × ℝ => mu z.1 z.2) {z | z.1 < z.2} :=
    have h : ContinuousOn (fun z : ℝ × ℝ => w z.1 - w z.2) {z | z.1 < z.2} :=
      ((cw.comp continuous_fst).sub (cw.comp continuous_snd)).continuousOn
    (h.div cZ hZ).congr fun z _ => by unfold mu; rfl
  have cv : ContinuousOn (fun z : ℝ × ℝ => va z.1 z.2) {z | z.1 < z.2} :=
    have h : ContinuousOn (fun z : ℝ × ℝ => z.1 * w z.1 - z.2 * w z.2) {z | z.1 < z.2} :=
      ((continuous_fst.mul (cw.comp continuous_fst)).sub
        (continuous_snd.mul (cw.comp continuous_snd))).continuousOn
    (((continuousOn_const (c := (1 : ℝ))).add (h.div cZ hZ)).sub (cm.pow 2)).congr
      fun z _ => by unfold va; rfl
  exact (((cZ.log hZ).add ((cm.pow 2).div_const 2)).sub
    ((continuousOn_const (c := γ)).mul cv)).congr fun z _ => by unfold F; rfl

section Reduce
attribute [local irreducible] F va mu Z w

lemma F_width {γ F0 a b : ℝ} (hγ : 0 < γ) (h : a < b) (hF : F0 ≤ F γ a b) : a + exp F0 / 2 < b := by
  have h1 := log_Z_le_width h
  have h2 := mul_pos hγ (va_pos h)
  have h5 := va_pos h
  have h3 : F0 ≤ log (b - a) := by unfold F at hF; linarith
  have h4 := (le_log_iff_exp_le (sub_pos.2 h)).1 h3
  have := exp_pos F0
  linarith

lemma F_tail {γ F0 a b : ℝ} (hγ : 0 < γ) (h : a < b) (hF : F0 ≤ F γ a b) : a ≤ exp (1 - F0) := by
  rcases le_or_gt a 0 with ha | ha
  · exact ha.trans (exp_pos _).le
  · have h1 := log_Z_le_tail ha h
    have h2 := mul_pos hγ (va_pos h)
    have h3 : log a ≤ 1 - F0 := by unfold F at hF; linarith
    exact (log_le_iff_le_exp ha).1 h3

/-- The outward derivative is negative at a far outer edge. -/
lemma edge_neg {γ R1 R a : ℝ} (hγ : 0 < γ) (hR1 : 0 ≤ R1) (h : a < R) (ha : a ≤ R1)
    (hR : R1 + 1 + ((R1 + 2 + γ) / γ + 1) ≤ R) :
    1 + mu a R * (R - mu a R) - γ * ((R - mu a R) ^ 2 - va a R) < 0 := by
  have h1 := mu_le h
  have h2 := va_lt_one h
  have h3 : mu a R ≤ R1 + 1 := h1.trans (by have := max_le ha hR1; linarith)
  have hq : 0 ≤ (R1 + 2 + γ) / γ := by positivity
  have hB : (R1 + 2 + γ) / γ + 1 ≤ R - mu a R := by linarith
  generalize R - mu a R = B at *
  generalize mu a R = m at *
  generalize va a R = v at *
  have hB1 : 1 ≤ B := by linarith
  have h4 : R1 + 2 + γ < γ * B := by
    have := mul_le_mul_of_nonneg_left hB hγ.le
    rw [mul_add, mul_div_cancel₀ _ hγ.ne'] at this
    linarith
  have h5 : m * B ≤ (R1 + 1) * B := mul_le_mul_of_nonneg_right h3 (by linarith)
  have h6 : (R1 + 2 + γ) * B < γ * B * B := mul_lt_mul_of_pos_right h4 (by linarith)
  have h8 : γ * v < γ := by nlinarith
  nlinarith

/-- First-order condition for a maximizer in the right endpoint. -/
lemma crit_right {γ η R a b : ℝ} (hη : 0 < η) (hab : a + η < b) (hb1 : -R ≤ b) (hb2 : b ≤ R)
    (haR : -R ≤ a)
    (hedge : b = R → 1 + mu a b * (b - mu a b) - γ * ((b - mu a b) ^ 2 - va a b) < 0)
    (hm : ∀ b', -R ≤ b' → b' ≤ R → a + η ≤ b' → F γ a b' ≤ F γ a b) :
    1 + mu a b * (b - mu a b) - γ * ((b - mu a b) ^ 2 - va a b) = 0 := by
  have hab' : a < b := by linarith
  have hd := hasDerivAt_F γ hab'
  have hq : 0 < w b / Z a b := div_pos (w_pos b) (Z_pos hab')
  have hleft : 0 ≤ w b / Z a b * (1 + mu a b * (b - mu a b) - γ * ((b - mu a b) ^ 2 - va a b)) := by
    refine deriv_nonneg_of_left_max hd ?_
    filter_upwards [Ioo_mem_nhdsLT hab] with y hy
    exact hm y (by linarith [hy.1]) (by linarith [hy.2]) hy.1.le
  have hbR : b < R := by
    rcases lt_or_eq_of_le hb2 with h | h
    · exact h
    · exact absurd hleft (not_le.2 (mul_neg_of_pos_of_neg hq (hedge h)))
  have hright : w b / Z a b * (1 + mu a b * (b - mu a b) - γ * ((b - mu a b) ^ 2 - va a b)) ≤ 0 := by
    refine deriv_nonpos_of_right_max hd ?_
    filter_upwards [Ioo_mem_nhdsGT hbR] with y hy
    exact hm y (by linarith [hy.1]) (by linarith [hy.2]) (by linarith [hy.1])
  exact (mul_eq_zero.1 (le_antisymm hright hleft)).resolve_left hq.ne'

/-- A maximizer on the compact domain exists. -/
lemma exists_max (γ : ℝ) {η R a₀ b₀ : ℝ} (hη : 0 < η) (h1 : -R ≤ a₀) (h2 : a₀ ≤ R) (h3 : -R ≤ b₀)
    (h4 : b₀ ≤ R) (h5 : a₀ + η ≤ b₀) :
    ∃ a b : ℝ, (-R ≤ a ∧ a ≤ R) ∧ (-R ≤ b ∧ b ≤ R) ∧ a + η ≤ b ∧
      ∀ a' b' : ℝ, -R ≤ a' → a' ≤ R → -R ≤ b' → b' ≤ R → a' + η ≤ b' → F γ a' b' ≤ F γ a b := by
  have hKc : IsCompact ((Set.Icc (-R) R ×ˢ Set.Icc (-R) R) ∩ {z : ℝ × ℝ | z.1 + η ≤ z.2}) :=
    (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le (by fun_prop) (by fun_prop))
  have hKs : ((Set.Icc (-R) R ×ˢ Set.Icc (-R) R) ∩ {z : ℝ × ℝ | z.1 + η ≤ z.2})
      ⊆ {z : ℝ × ℝ | z.1 < z.2} := fun z hz => by
    have h : z.1 + η ≤ z.2 := hz.2
    show z.1 < z.2; linarith
  obtain ⟨⟨a, b⟩, hz, hmax⟩ := hKc.exists_isMaxOn ⟨(a₀, b₀), ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, h5⟩
    ((continuousOn_F γ).mono hKs)
  refine ⟨a, b, hz.1.1, hz.1.2, hz.2, fun a' b' g1 g2 g3 g4 g5 => ?_⟩
  have hmem : ((a', b') : ℝ × ℝ) ∈ (Set.Icc (-R) R ×ˢ Set.Icc (-R) R) ∩ {z : ℝ × ℝ | z.1 + η ≤ z.2} :=
    ⟨⟨⟨g1, g2⟩, ⟨g3, g4⟩⟩, g5⟩
  exact isMaxOn_iff.1 hmax _ hmem

/-- **Reduction to symmetric intervals.** Every value of `F γ` is dominated by a value at a symmetric
interval. -/
theorem exists_symm_ge {γ : ℝ} (hγ : 0 < γ) {a₀ b₀ : ℝ} (h₀ : a₀ < b₀) :
    ∃ L, 0 < L ∧ F γ a₀ b₀ ≤ F γ (-L) L := by
  obtain ⟨F0, hF0⟩ : ∃ x, x = F γ a₀ b₀ := ⟨_, rfl⟩
  rw [← hF0]
  obtain ⟨η, hη⟩ : ∃ x, x = exp F0 / 2 := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  obtain ⟨R1, hR1⟩ : ∃ x, x = exp (1 - F0) := ⟨_, rfl⟩
  have hR10 : 0 < R1 := by rw [hR1]; exact exp_pos _
  have width : ∀ {a b : ℝ}, a < b → F0 ≤ F γ a b → a + η < b := fun h hF => by
    rw [hη]; exact F_width hγ h hF
  have tail : ∀ {a b : ℝ}, a < b → F0 ≤ F γ a b → a ≤ R1 := fun h hF => by
    rw [hR1]; exact F_tail hγ h hF
  have hq : 0 ≤ (R1 + 2 + γ) / γ := by positivity
  obtain ⟨R, hR⟩ : ∃ x, x = |a₀| + |b₀| + (R1 + 1 + ((R1 + 2 + γ) / γ + 1)) := ⟨_, rfl⟩
  have ha := abs_le.1 (le_refl |a₀|)
  have hb := abs_le.1 (le_refl |b₀|)
  have ha' := abs_nonneg a₀
  have hb' := abs_nonneg b₀
  obtain ⟨a, b, ⟨ha1, ha2⟩, ⟨hb1, hb2⟩, hab, hmax⟩ := exists_max γ hη0 (R := R)
    (a₀ := a₀) (b₀ := b₀) (by linarith) (by linarith) (by linarith) (by linarith)
    (width h₀ hF0.le).le
  have hFge : F0 ≤ F γ a b := by
    rw [hF0]
    exact hmax a₀ b₀ (by linarith) (by linarith) (by linarith) (by linarith) (width h₀ hF0.le).le
  have hab' : a < b := by linarith
  have edge : ∀ {a : ℝ}, a < R → a ≤ R1 →
      1 + mu a R * (R - mu a R) - γ * ((R - mu a R) ^ 2 - va a R) < 0 := fun h1 h2 =>
    edge_neg hγ hR10.le h1 h2 (by linarith)
  have c1 := crit_right (γ := γ) hη0 (width hab' hFge) hb1 hb2 ha1
    (fun h => by subst h; exact edge hab' (tail hab' hFge))
    (fun b' h1 h2 h3 => hmax a b' ha1 ha2 h1 h2 h3)
  have hFr : F0 ≤ F γ (-b) (-a) := by rw [F_neg]; exact hFge
  have hba : -b < -a := neg_lt_neg hab'
  have c2 := crit_right (γ := γ) hη0 (width hba hFr) (by linarith : -R ≤ -a) (by linarith)
    (by linarith)
    (fun h => by rw [h]; exact edge (h ▸ hba) (tail hba hFr))
    (fun b' h1 h2 h3 => by
      have h4 := F_neg γ (-b') b
      rw [neg_neg] at h4
      rw [F_neg, h4]
      exact hmax (-b') b (by linarith) (by linarith) hb1 hb2 (by linarith))
  rw [mu_neg, va_neg] at c2
  have hs := critical_symm hab' c1 (by linear_combination c2)
  refine ⟨b, by linarith, ?_⟩
  rw [show -b = a by linarith]; exact hFge

end Reduce

/-! ### Symmetric intervals -/

noncomputable def ZL (L : ℝ) : ℝ := Z (-L) L
noncomputable def vL (L : ℝ) : ℝ := va (-L) L
/-- Entropy of the standard Gaussian truncated to `(-L, L)`. -/
noncomputable def hL (L : ℝ) : ℝ := log (ZL L) + vL L / 2

lemma mu_symm (L : ℝ) : mu (-L) L = 0 := by unfold mu; rw [w_neg]; simp

lemma F_symm (γ L : ℝ) : F γ (-L) L = log (ZL L) - γ * vL L := by
  unfold F ZL vL; rw [mu_symm]; ring

lemma ZL_pos {L : ℝ} (h : 0 < L) : 0 < ZL L := Z_pos (by linarith)
lemma vL_pos {L : ℝ} (h : 0 < L) : 0 < vL L := va_pos (by linarith)
lemma vL_lt_one {L : ℝ} (h : 0 < L) : vL L < 1 := va_lt_one (by linarith)

lemma vL_eq (L : ℝ) : vL L = 1 - 2 * L * (w L / ZL L) := by
  unfold vL va ZL; rw [mu_symm, w_neg]; ring

lemma ZL_eq (L : ℝ) : ZL L = 2 * Z 0 L := by
  unfold ZL
  have h1 : Z (-L) L = Z (-L) 0 + Z 0 L :=
    (intervalIntegral.integral_add_adjacent_intervals (continuous_w.intervalIntegrable _ _)
      (continuous_w.intervalIntegrable _ _)).symm
  have h2 : Z (-L) 0 = Z 0 L := by have := Z_neg 0 L; rwa [neg_zero] at this
  rw [h1, h2]; ring

lemma hasDerivAt_ZL (L : ℝ) : HasDerivAt ZL (2 * w L) L := by
  have : ZL = fun L => 2 * Z 0 L := funext ZL_eq
  rw [this]; exact (hasDerivAt_Z 0 L).const_mul 2

lemma hasDerivAt_vL {L : ℝ} (h : 0 < L) :
    HasDerivAt vL (2 * (w L / ZL L) * (L ^ 2 - vL L)) L := by
  have hZ := (ZL_pos h).ne'
  have e : vL = fun L => 1 - 2 * L * (w L / ZL L) := funext vL_eq
  have h1 := ((((hasDerivAt_id L).const_mul 2).mul
    ((hasDerivAt_w L).div (hasDerivAt_ZL L) hZ))).const_sub 1
  rw [e]
  refine HasDerivAt.congr_deriv h1 ?_
  simp only [id, Pi.div_apply]; field_simp; ring

lemma vL_lt_sq {L : ℝ} (h : 0 < L) : vL L < L ^ 2 := by
  have h1 := va_eq (show -L < L by linarith) 0
  have hZ := ZL_pos h
  rw [mu_symm] at h1
  have h2 : 0 < ∫ x in (-L)..L, (L ^ 2 - x ^ 2) * w x := by
    refine intervalIntegral_pos_of_pos_on (Continuous.intervalIntegrable
      (by have := continuous_w; fun_prop) _ _) (fun x hx => mul_pos ?_ (w_pos x)) (by linarith)
    nlinarith [hx.1, hx.2]
  have h3 : ∫ x in (-L)..L, (L ^ 2 - x ^ 2) * w x = ZL L * (L ^ 2 - vL L) := by
    rw [ilin2 (F := fun x => (L ^ 2 - x ^ 2) * w x) (f := w) (g := fun x => (x - 0) ^ 2 * w x)
      (a := L ^ 2) (b := -1) (by fun_prop) (by fun_prop) fun x => by ring, h1]
    unfold ZL vL Z; ring
  rw [h3] at h2
  linarith [(mul_pos_iff_of_pos_left hZ).1 h2]

lemma continuousOn_vL : ContinuousOn vL (Set.Ioi 0) :=
  fun _ hL => (hasDerivAt_vL hL).continuousAt.continuousWithinAt

lemma vL_strictMono : StrictMonoOn vL (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) continuousOn_vL fun L hL => ?_
  rw [interior_Ioi] at hL
  rw [(hasDerivAt_vL hL).deriv]
  exact mul_pos (mul_pos two_pos (div_pos (w_pos L) (ZL_pos hL))) (sub_pos.2 (vL_lt_sq hL))

/-- `L² - v_L` is strictly increasing. -/
lemma gap_strictMono : StrictMonoOn (fun L => L ^ 2 - vL L) (Set.Ioi 0) := by
  have hd : ∀ L ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun L => L ^ 2 - vL L)
      (2 * L - 2 * (w L / ZL L) * (L ^ 2 - vL L)) L := by
    intro L hL
    refine HasDerivAt.congr_deriv ((hasDerivAt_pow 2 L).sub (hasDerivAt_vL hL)) ?_; simp
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun L hL => (hd L hL).continuousAt.continuousWithinAt) fun L hL => ?_
  rw [interior_Ioi] at hL
  have hL0 : (0 : ℝ) < L := hL
  rw [(hd L hL).deriv]
  have h1 := vL_eq L
  have h2 := vL_pos hL0
  have hc : 0 < w L / ZL L := div_pos (w_pos L) (ZL_pos hL0)
  set c := w L / ZL L
  have h3 : 2 * L * c < 1 := by linarith
  have h4 : 0 < c * vL L := mul_pos hc h2
  have h5 : L * (2 * L * c) < L * 1 := mul_lt_mul_of_pos_left h3 hL0
  nlinarith

/-- One-dimensional maximization over symmetric intervals. -/
lemma symm_max {γ L₀ : ℝ} (h0 : 0 < L₀) (hγ : γ * (L₀ ^ 2 - vL L₀) = 1) {L : ℝ} (hL : 0 < L) :
    log (ZL L) - γ * vL L ≤ log (ZL L₀) - γ * vL L₀ := by
  have hγ0 : 0 < γ := by
    have := sub_pos.2 (vL_lt_sq h0)
    by_contra hcon; push_neg at hcon; nlinarith
  set G : ℝ → ℝ := fun L => log (ZL L) - γ * vL L
  have hd : ∀ L, 0 < L → HasDerivAt G (2 * (w L / ZL L) * (1 - γ * (L ^ 2 - vL L))) L := by
    intro L hL
    refine HasDerivAt.congr_deriv
      (((hasDerivAt_ZL L).log (ZL_pos hL).ne').sub ((hasDerivAt_vL hL).const_mul γ)) ?_
    ring
  have hq : ∀ L, 0 < L → 0 < 2 * (w L / ZL L) := fun L hL =>
    mul_pos two_pos (div_pos (w_pos L) (ZL_pos hL))
  rcases le_total L L₀ with h | h
  · have hm : MonotoneOn G (Set.Icc L L₀) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun x hx => (hd x (hL.trans_le hx.1)).continuousAt.continuousWithinAt)
        (fun x hx => (hd x (hL.trans_le (interior_subset hx).1)).differentiableAt.differentiableWithinAt)
        fun x hx => ?_
      have hx' := interior_subset hx
      have hx0 := hL.trans_le hx'.1
      rw [(hd x hx0).deriv]
      have := gap_strictMono.monotoneOn (show x ∈ Set.Ioi (0 : ℝ) from hx0) h0 hx'.2
      refine mul_nonneg (hq x hx0).le ?_
      nlinarith
    exact hm ⟨le_rfl, h⟩ ⟨h, le_rfl⟩ h
  · have hm : AntitoneOn G (Set.Icc L₀ L) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun x hx => (hd x (h0.trans_le hx.1)).continuousAt.continuousWithinAt)
        (fun x hx => (hd x (h0.trans_le (interior_subset hx).1)).differentiableAt.differentiableWithinAt)
        fun x hx => ?_
      have hx' := interior_subset hx
      have hx0 := h0.trans_le hx'.1
      rw [(hd x hx0).deriv]
      have := gap_strictMono.monotoneOn h0 (show x ∈ Set.Ioi (0 : ℝ) from hx0) hx'.1
      refine mul_nonpos_of_nonneg_of_nonpos (hq x hx0).le ?_
      nlinarith
    exact hm ⟨le_rfl, h⟩ ⟨h, le_rfl⟩ h

/-- **Lemma (symmetric maximizer), bounded intervals.** -/
theorem F_le_symm {γ L₀ : ℝ} (h0 : 0 < L₀) (hγ : γ * (L₀ ^ 2 - vL L₀) = 1) {a b : ℝ} (h : a < b) :
    F γ a b ≤ log (ZL L₀) - γ * vL L₀ := by
  have hγ0 : 0 < γ := by
    have := sub_pos.2 (vL_lt_sq h0)
    by_contra hcon; push_neg at hcon; nlinarith
  obtain ⟨L, hL, h1⟩ := exists_symm_ge hγ0 h
  exact h1.trans ((F_symm γ L).le.trans (symm_max h0 hγ hL))

/-! ### `H_max` -/

lemma tendsto_vL_zero : Tendsto vL (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun L : ℝ => L ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have := (continuous_pow 2 (M := ℝ)).tendsto 0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with L hL using (vL_pos hL).le
  · filter_upwards [self_mem_nhdsWithin] with L hL using (vL_lt_sq hL).le

lemma tendsto_ZL : Tendsto ZL atTop (𝓝 (√(2 * π))) := by
  have hi : Integrable w := by
    have := integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)
    refine this.congr (Eventually.of_forall fun x => ?_)
    unfold w; ring_nf
  have h1 := intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id
  have h2 : ∫ x, w x = √(2 * π) := by
    have := integral_gaussian (1 / 2)
    rw [show π / (1 / 2) = 2 * π by ring] at this
    rw [← this]; congr 1; funext x; unfold w; ring_nf
  rw [h2] at h1; exact h1

lemma tendsto_vL_one : Tendsto vL atTop (𝓝 1) := by
  have h1 : Tendsto (fun L : ℝ => L * w L) atTop (𝓝 0) := by
    have h := tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
    · filter_upwards [eventually_ge_atTop 0] with L hL using mul_nonneg hL (w_pos L).le
    · filter_upwards [eventually_ge_atTop 2] with L hL
      rw [pow_one]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      unfold w; exact exp_le_exp.2 (by nlinarith)
  have h2 := ((h1.div tendsto_ZL (by positivity)).const_mul 2).const_sub 1
  simp only [zero_div, mul_zero, sub_zero] at h2
  refine h2.congr fun L => ?_
  rw [vL_eq]; simp only [Pi.div_apply]; ring

lemma exists_L {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) : ∃ L, 0 < L ∧ vL L = δ := by
  obtain ⟨L1, hL1, h2⟩ := ((tendsto_vL_zero.eventually_lt_const h0).and self_mem_nhdsWithin).exists
  obtain ⟨L2, h3, h4⟩ := ((tendsto_vL_one.eventually_const_lt h1).and (eventually_ge_atTop L1)).exists
  have h2' : 0 < L1 := h2
  obtain ⟨L, hL, e⟩ := intermediate_value_Icc h4
    (continuousOn_vL.mono fun x hx => h2'.trans_le hx.1) ⟨hL1.le, h3.le⟩
  exact ⟨L, h2'.trans_le hL.1, e⟩

open Classical in
/-- The half-width `L(δ)` with `v_L = δ`. -/
noncomputable def Lof (δ : ℝ) : ℝ := if h : 0 < δ ∧ δ < 1 then (exists_L h.1 h.2).choose else 1

lemma Lof_spec {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) : 0 < Lof δ ∧ vL (Lof δ) = δ := by
  unfold Lof; rw [dif_pos ⟨h0, h1⟩]; exact (exists_L h0 h1).choose_spec

lemma Lof_vL {L : ℝ} (h : 0 < L) : Lof (vL L) = L := by
  obtain ⟨h1, h2⟩ := Lof_spec (vL_pos h) (vL_lt_one h)
  exact vL_strictMono.injOn h1 h h2

/-- Maximal entropy (nats) of unit-scale semi-log-convex densities with variance `δ`. -/
noncomputable def Hmax (δ : ℝ) : ℝ := if δ < 1 then hL (Lof δ) else log (2 * π * exp 1 * δ) / 2

/-- Slope of the supporting line of `H_max`. -/
noncomputable def Hslope (δ : ℝ) : ℝ := if δ < 1 then 1 / 2 + 1 / (Lof δ ^ 2 - δ) else 1 / (2 * δ)

lemma Hmax_vL {L : ℝ} (h : 0 < L) : Hmax (vL L) = hL L := by
  unfold Hmax; rw [if_pos (vL_lt_one h), Lof_vL h]

lemma two_pi_e_log {δ : ℝ} (h : 0 < δ) :
    log (2 * π * exp 1 * δ) / 2 = log (2 * π) / 2 + 1 / 2 + log δ / 2 := by
  rw [log_mul (by positivity) h.ne', log_mul (by positivity) (exp_pos 1).ne', log_exp]; ring

/-- Strict Gaussian maximum-entropy bound for truncated Gaussians. -/
lemma hL_lt {L : ℝ} (h : 0 < L) : hL L < log (2 * π * exp 1 * vL L) / 2 := by
  have hv := vL_pos h
  have hZ := ZL_pos h
  have hlt : -L < L := by linarith
  set v := vL L with hvdef
  have h1 := jensen_exp hlt (s := fun x => x ^ 2 / 2 - x ^ 2 / (2 * v)) (by fun_prop)
  have e2 : (∫ x in (-L)..L, (x ^ 2 / 2 - x ^ 2 / (2 * v)) * w x) / Z (-L) L = v / 2 - 1 / 2 := by
    have h2 := va_eq hlt 0
    rw [mu_symm] at h2
    have : (fun x => (x ^ 2 / 2 - x ^ 2 / (2 * v)) * w x)
        = fun x => (1 / 2 - 1 / (2 * v)) * ((x - 0) ^ 2 * w x) := by funext x; ring
    rw [this, intervalIntegral.integral_const_mul, h2]
    change (1 / 2 - 1 / (2 * v)) * (ZL L * (v + (0 - 0) ^ 2)) / ZL L = _
    field_simp; ring
  have e1 : ∫ x in (-L)..L, exp (x ^ 2 / 2 - x ^ 2 / (2 * v)) * w x < √(2 * π * v) := by
    have e : (fun x => exp (x ^ 2 / 2 - x ^ 2 / (2 * v)) * w x)
        = fun x => exp (-(1 / (2 * v)) * x ^ 2) := by
      funext x; unfold w; rw [← exp_add]; congr 1; ring
    have hi := integrable_exp_neg_mul_sq (b := 1 / (2 * v)) (by positivity)
    have hg := integral_gaussian (1 / (2 * v))
    rw [show π / (1 / (2 * v)) = 2 * π * v by field_simp] at hg
    rw [e, ← hg, intervalIntegral.integral_of_le hlt.le,
      ← integral_add_compl measurableSet_Ioc hi]
    have : 0 < ∫ x in (Set.Ioc (-L) L)ᶜ, exp (-(1 / (2 * v)) * x ^ 2) := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        (Eventually.of_forall fun x => (exp_pos _).le) hi.integrableOn]
      have hs : Function.support (fun x : ℝ => exp (-(1 / (2 * v)) * x ^ 2)) = Set.univ := by
        ext x; simp [(exp_pos _).ne']
      rw [hs, Set.univ_inter]
      refine lt_of_lt_of_le ?_ (measure_mono (show Set.Ioo L (L + 1) ⊆ (Set.Ioc (-L) L)ᶜ from
        fun x hx => fun h' => by linarith [hx.1, h'.2]))
      simp
    linarith
  have h3 := log_lt_log (mul_pos (show 0 < Z (-L) L from hZ) (exp_pos _)) (h1.trans_lt e1)
  rw [e2, log_mul (show Z (-L) L ≠ 0 from hZ.ne') (exp_pos _).ne', log_exp, log_sqrt (by positivity),
    log_mul (by positivity) hv.ne'] at h3
  rw [two_pi_e_log hv]
  unfold hL
  change log (Z (-L) L) + v / 2 < _
  linarith

/-- **Supporting lines of `H_max`**; this gives concavity. -/
theorem Hmax_le_line {δ₀ δ : ℝ} (h0 : 0 < δ₀) (h : 0 < δ) :
    Hmax δ ≤ Hmax δ₀ + Hslope δ₀ * (δ - δ₀) := by
  have G1 : ∀ {δ}, 0 < δ → log δ ≤ δ - 1 := fun h => log_le_sub_one_of_pos h
  by_cases h0' : δ₀ < 1
  · obtain ⟨hL0, e0⟩ := Lof_spec h0 h0'
    have hgap := sub_pos.2 (vL_lt_sq hL0)
    rw [e0] at hgap
    have hγ : 1 / (Lof δ₀ ^ 2 - δ₀) * (Lof δ₀ ^ 2 - vL (Lof δ₀)) = 1 := by rw [e0]; field_simp
    have E0 : Hmax δ₀ = log (ZL (Lof δ₀)) + δ₀ / 2 := by
      unfold Hmax hL; rw [if_pos h0', e0]
    have ES : Hslope δ₀ = 1 / 2 + 1 / (Lof δ₀ ^ 2 - δ₀) := by unfold Hslope; rw [if_pos h0']
    set γ := 1 / (Lof δ₀ ^ 2 - δ₀) with hγdef
    have hγ0 : 0 < γ := by positivity
    by_cases h' : δ < 1
    · obtain ⟨hLp, e⟩ := Lof_spec h h'
      have h1 := symm_max hL0 hγ hLp
      rw [e, e0] at h1
      have E : Hmax δ = log (ZL (Lof δ)) + δ / 2 := by unfold Hmax hL; rw [if_pos h', e]
      rw [E, E0, ES]; linarith
    · have hlim := (tendsto_ZL.log (by positivity)).sub (tendsto_vL_one.const_mul γ)
      have h1 : log (√(2 * π)) - γ * 1 ≤ log (ZL (Lof δ₀)) - γ * δ₀ := by
        refine le_of_tendsto hlim ?_
        filter_upwards [eventually_gt_atTop 0] with L hL
        have := symm_max hL0 hγ hL
        rwa [e0] at this
      rw [log_sqrt (by positivity)] at h1
      have E : Hmax δ = log (2 * π) / 2 + 1 / 2 + log δ / 2 := by
        unfold Hmax; rw [if_neg h', two_pi_e_log h]
      push_neg at h'
      rw [E, E0, ES]
      nlinarith [G1 h, mul_nonneg hγ0.le (sub_nonneg.2 h')]
  · have ES : Hslope δ₀ = 1 / (2 * δ₀) := by unfold Hslope; rw [if_neg h0']
    have E0 : Hmax δ₀ = log (2 * π) / 2 + 1 / 2 + log δ₀ / 2 := by
      unfold Hmax; rw [if_neg h0', two_pi_e_log h0]
    have h1 := G1 (div_pos h h0)
    rw [log_div h.ne' h0.ne'] at h1
    have hbound : Hmax δ ≤ log (2 * π) / 2 + 1 / 2 + log δ / 2 := by
      by_cases h' : δ < 1
      · obtain ⟨hL, e⟩ := Lof_spec h h'
        have h2 := hL_lt hL
        rw [e, two_pi_e_log h] at h2
        unfold Hmax; rw [if_pos h']; exact h2.le
      · unfold Hmax; rw [if_neg h', two_pi_e_log h]
    rw [ES, E0]
    refine hbound.trans ?_
    have e : 1 / (2 * δ₀) * (δ - δ₀) = (δ / δ₀ - 1) / 2 := by field_simp
    rw [e]; linarith

lemma Hslope_pos {δ : ℝ} (h : 0 < δ) : 0 < Hslope δ := by
  unfold Hslope
  split_ifs with h'
  · obtain ⟨hL, e⟩ := Lof_spec h h'
    have hgap := sub_pos.2 (vL_lt_sq hL)
    rw [e] at hgap; positivity
  · positivity

theorem Hmax_concave : ConcaveOn ℝ (Set.Ioi 0) Hmax := by
  refine ⟨convex_Ioi 0, fun x hx y hy s t hs ht hst => ?_⟩
  have hz : (0 : ℝ) < s • x + t • y := (convex_Ioi (0 : ℝ)) hx hy hs ht hst
  have h1 := Hmax_le_line hz hx
  have h2 := Hmax_le_line hz hy
  have h3 := mul_le_mul_of_nonneg_left h1 hs
  have h4 := mul_le_mul_of_nonneg_left h2 ht
  simp only [smul_eq_mul] at *
  set z := s * x + t * y with hzd
  have e : s * (Hmax z + Hslope z * (x - z)) + t * (Hmax z + Hslope z * (y - z)) = Hmax z := by
    have : s = 1 - t := by linarith
    rw [hzd] at *
    subst this
    ring
  linarith

theorem Hmax_strictMono : StrictMonoOn Hmax (Set.Ioi 0) := by
  intro x hx y hy hxy
  have h1 := Hmax_le_line hy hx
  have := mul_pos (Hslope_pos hy) (sub_pos.2 hxy)
  linarith

/-- `H_max(δ) - δ/2` is nondecreasing on `(0,1)`. -/
theorem Hmax_sub_half_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y < 1) :
    Hmax x - x / 2 ≤ Hmax y - y / 2 := by
  have h1 := Hmax_le_line (hx.trans_le hxy) hx
  obtain ⟨hL, e⟩ := Lof_spec (hx.trans_le hxy) hy
  have hgap := sub_pos.2 (vL_lt_sq hL)
  rw [e] at hgap
  have hs : 1 / 2 ≤ Hslope y := by
    unfold Hslope; rw [if_pos hy]
    have : 0 < 1 / (Lof y ^ 2 - y) := by positivity
    linarith
  nlinarith

/-- `v_max(δ) = e^{2 H_max(δ)} / (2πe)`. -/
noncomputable def vmax (δ : ℝ) : ℝ := exp (2 * Hmax δ) / (2 * π * exp 1)

lemma vmax_pos (δ : ℝ) : 0 < vmax δ := by unfold vmax; positivity

theorem vmax_eq {δ : ℝ} (h : 1 ≤ δ) : vmax δ = δ := by
  unfold vmax Hmax
  rw [if_neg (not_lt.2 h), mul_div_cancel₀ _ two_ne_zero, exp_log (by positivity)]
  field_simp

theorem vmax_lt {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) : vmax δ < δ := by
  obtain ⟨hL, e⟩ := Lof_spec h0 h1
  have h2 := hL_lt hL
  rw [e] at h2
  have h3 : Hmax δ < log (2 * π * exp 1 * δ) / 2 := by unfold Hmax; rwa [if_pos h1]
  unfold vmax
  rw [div_lt_iff₀ (by positivity)]
  calc exp (2 * Hmax δ) < exp (log (2 * π * exp 1 * δ)) := exp_lt_exp.2 (by linarith)
    _ = δ * (2 * π * exp 1) := by rw [exp_log (by positivity)]; ring

end TG
end InfoTheory.PaperProofs.CausalRdGaussMarkov
