import InfoTheory.PaperProofs.PoissonIsiHighPeakConstantSupport.KernelBasics
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# The Perron root of the kernel `(p0 y + p1 x)^{-1/2}`

Existence of a positive continuous eigenfunction by Wielandt's max-min argument and the
Arzelà--Ascoli theorem, uniqueness of the eigenvalue, and the Collatz--Wielandt bounds.
-/

noncomputable section
namespace InfoTheory.PaperProofs.PoissonIsiHighPeakConstant
open MeasureTheory Set Filter Topology BoundedContinuousFunction

/-- `r` is an eigenvalue of the operator with a positive continuous eigenfunction. -/
def IsPerronRoot (p0 p1 r : ℝ) : Prop :=
  0 < r ∧ ∃ psi : ℝ → ℝ, Continuous psi ∧ (∀ y, 0 < psi y) ∧
    ∀ x ∈ Icc (0 : ℝ) 1, Kop p0 p1 psi x = r * psi x

private abbrev I01 : Type := Icc (0 : ℝ) 1

/-- Extension of a function on `[0,1]` to the line, constant outside. -/
private def ex (g : I01 →ᵇ ℝ) : ℝ → ℝ := fun y => g (projIcc 0 1 zero_le_one y)

private lemma ex_cont (g : I01 →ᵇ ℝ) : Continuous (ex g) := g.continuous.comp continuous_projIcc

private lemma ex_apply (g : I01 →ᵇ ℝ) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : ex g y = g ⟨y, hy⟩ := by
  unfold ex; rw [projIcc_of_mem zero_le_one hy]

private lemma ex_bound (g : I01 →ᵇ ℝ) : ∀ y ∈ Icc (0 : ℝ) 1, |ex g y| ≤ ‖g‖ := fun y _ =>
  g.norm_coe_le_norm _

variable {p0 p1 : ℝ}

private lemma Kop_cont (h0 : 0 < p0) (h1 : 0 ≤ p1) {f : ℝ → ℝ} {B : ℝ} (hf : Measurable f)
    (hB : ∀ y ∈ Icc (0 : ℝ) 1, |f y| ≤ B) : Continuous fun x : I01 => Kop p0 p1 f x := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hlim : Tendsto (fun x' : I01 => B * (2 / p0) * Real.sqrt (p1 * |(x' : ℝ) - x|)) (𝓝 x)
      (𝓝 0) := by
    have : Continuous fun x' : I01 => B * (2 / p0) * Real.sqrt (p1 * |(x' : ℝ) - x|) := by
      fun_prop
    simpa using this.tendsto x
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun x' => by rw [Real.dist_eq]; exact Kop_holder h0 h1 hf hB x'.2.1 x.2.1) hlim

/-- The operator on bounded continuous functions on `[0,1]`. -/
private def T (h0 : 0 < p0) (h1 : 0 ≤ p1) (g : I01 →ᵇ ℝ) : I01 →ᵇ ℝ :=
  mkOfCompact ⟨fun x => Kop p0 p1 (ex g) x, Kop_cont h0 h1 (ex_cont g).measurable (ex_bound g)⟩

private lemma T_apply (h0 : 0 < p0) (h1 : 0 ≤ p1) (g : I01 →ᵇ ℝ) (x : I01) :
    T h0 h1 g x = Kop p0 p1 (ex g) x := rfl

/-- A bound on the image of the constant function. -/
private def B1 (p0 p1 : ℝ) : ℝ := 2 / p0 * Real.sqrt (p0 + p1)

private lemma Kop_abs_le (h0 : 0 < p0) (h1 : 0 ≤ p1) {f : ℝ → ℝ} {B : ℝ} (hf : Measurable f)
    (hB : ∀ y ∈ Icc (0 : ℝ) 1, |f y| ≤ B) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |Kop p0 p1 f x| ≤ B * B1 p0 p1 := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 ⟨le_rfl, zero_le_one⟩)
  have hone : Kop p0 p1 (fun _ => 1) x ≤ B1 p0 p1 := by
    rw [Kop_one h0 h1 hx.1]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := Real.sqrt_le_sqrt (show p0 + p1 * x ≤ p0 + p1 by nlinarith [hx.2])
    linarith [Real.sqrt_nonneg (p1 * x)]
  have hc : ∀ c : ℝ, Kop p0 p1 (fun _ => c) x = c * Kop p0 p1 (fun _ => 1) x := fun c => by
    rw [← Kop_const_mul]; simp
  have hup := Kop_mono h0 h1 hx.1 hf hB measurable_const (B' := B)
    (fun _ _ => (abs_of_nonneg hB0).le) fun y hy => (abs_le.mp (hB y hy)).2
  have hlo := Kop_mono h0 h1 hx.1 (measurable_const (a := -B)) (B := B)
    (fun _ _ => by rw [abs_neg, abs_of_nonneg hB0]) hf hB fun y hy => (abs_le.mp (hB y hy)).1
  rw [hc] at hup hlo
  have := mul_le_mul_of_nonneg_left hone hB0
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma T_dist (h0 : 0 < p0) (h1 : 0 ≤ p1) (g h : I01 →ᵇ ℝ) (x : I01) :
    |T h0 h1 g x - T h0 h1 h x| ≤ ‖g - h‖ * B1 p0 p1 := by
  rw [T_apply, T_apply, ← Kop_sub h0 h1 x.2.1 (ex_cont g).measurable (ex_bound g)
    (ex_cont h).measurable (ex_bound h)]
  exact Kop_abs_le h0 h1 ((ex_cont g).sub (ex_cont h)).measurable
    (fun y _ => (g - h).norm_coe_le_norm _) x.2

/-- A nonnegative, nonzero function has a uniformly positive image. -/
private lemma T_pos (h0 : 0 < p0) (h1 : 0 ≤ p1) {g : I01 →ᵇ ℝ} (hg : ∀ x, 0 ≤ g x)
    (hne : ∃ x, 0 < g x) : ∃ e > 0, ∀ x, e ≤ T h0 h1 g x := by
  obtain ⟨x0, hx0⟩ := hne
  have hint : 0 < ∫ y in (0 : ℝ)..1, ex g y :=
    intervalIntegral.integral_pos zero_lt_one (ex_cont g).continuousOn (fun y _ => hg _)
      ⟨x0, x0.2, by rw [ex_apply g x0.2]; exact hx0⟩
  refine ⟨(Real.sqrt (p0 + p1))⁻¹ * ∫ y in (0 : ℝ)..1, ex g y, by positivity, fun x => ?_⟩
  exact Kop_lower h0 h1 (ex_cont g).measurable (ex_bound g) (fun y _ => hg _) x.2

private lemma T_mono (h0 : 0 < p0) (h1 : 0 ≤ p1) {s : ℝ} {g h : I01 →ᵇ ℝ}
    (hgh : ∀ x, s * g x ≤ h x) (x : I01) : s * T h0 h1 g x ≤ T h0 h1 h x := by
  rw [T_apply, T_apply, ← Kop_const_mul]
  refine Kop_mono h0 h1 x.2.1 ((ex_cont g).measurable.const_mul s) (B := |s| * ‖g‖)
    (fun y hy => ?_) (ex_cont h).measurable (ex_bound h) fun y _ => hgh _
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left (ex_bound g y hy) (abs_nonneg s)

/-- Admissible lower growth rates (Wielandt's set), with functions normalized to maximum one. -/
private def rates (h0 : 0 < p0) (h1 : 0 ≤ p1) : Set ℝ :=
  {s | ∃ g : I01 →ᵇ ℝ, (∀ x, 0 ≤ g x) ∧ (∀ x, g x ≤ 1) ∧ (∃ x, g x = 1) ∧
    ∀ x, s * g x ≤ T h0 h1 g x}

private lemma mem_rates (h0 : 0 < p0) (h1 : 0 ≤ p1) {s : ℝ} {g : I01 →ᵇ ℝ} (hg : ∀ x, 0 ≤ g x)
    (hne : ∃ x, 0 < g x) (h : ∀ x, s * g x ≤ T h0 h1 g x) : s ∈ rates h0 h1 := by
  obtain ⟨x1, -, hx1⟩ := isCompact_univ.exists_isMaxOn univ_nonempty g.continuous.continuousOn
  have hmax : ∀ x, g x ≤ g x1 := fun x => hx1 (mem_univ x)
  have hpos : 0 < g x1 := by obtain ⟨x0, hx0⟩ := hne; exact hx0.trans_le (hmax x0)
  refine ⟨(g x1)⁻¹ • g, fun x => ?_, fun x => ?_, ⟨x1, ?_⟩, fun x => ?_⟩
  · exact mul_nonneg (inv_nonneg.mpr hpos.le) (hg x)
  · change (g x1)⁻¹ * g x ≤ 1
    rw [inv_mul_le_iff₀ hpos, mul_one]; exact hmax x
  · exact inv_mul_cancel₀ hpos.ne'
  · have e : T h0 h1 ((g x1)⁻¹ • g) x = (g x1)⁻¹ * T h0 h1 g x := by
      rw [T_apply, T_apply, ← Kop_const_mul]; rfl
    rw [e]
    change s * ((g x1)⁻¹ * g x) ≤ _
    calc _ = (g x1)⁻¹ * (s * g x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (h x) (inv_nonneg.mpr hpos.le)

private lemma isCompact_image (h0 : 0 < p0) (h1 : 0 ≤ p1) :
    IsCompact (closure (T h0 h1 '' {g | ∀ x, |g x| ≤ 1})) := by
  have hn : ∀ g : I01 →ᵇ ℝ, (∀ x, |g x| ≤ 1) → ∀ y ∈ Icc (0 : ℝ) 1, |ex g y| ≤ 1 :=
    fun g hg y _ => hg _
  refine arzela_ascoli (Icc (-(1 * B1 p0 p1)) (1 * B1 p0 p1)) isCompact_Icc _ ?_ ?_
  · rintro _ x ⟨g, hg, rfl⟩
    exact abs_le.mp (Kop_abs_le h0 h1 (ex_cont g).measurable (hn g hg) x.2)
  · refine Metric.equicontinuous_of_continuity_modulus
      (fun d => 1 * (2 / p0) * Real.sqrt (p1 * d)) ?_ _ ?_
    · have : Continuous fun d : ℝ => 1 * (2 / p0) * Real.sqrt (p1 * d) := by fun_prop
      simpa using this.tendsto 0
    · rintro x y ⟨_, g, hg, rfl⟩
      rw [Real.dist_eq, Subtype.dist_eq, Real.dist_eq]
      exact Kop_holder h0 h1 (ex_cont g).measurable (hn g hg) x.2.1 y.2.1

/-- **Existence of the Perron pair.** -/
theorem exists_isPerronRoot (h0 : 0 < p0) (h1 : 0 ≤ p1) : ∃ r, IsPerronRoot p0 p1 r := by
  haveI : Nonempty I01 := ⟨⟨0, le_rfl, zero_le_one⟩⟩
  -- the constant function gives a positive rate
  obtain ⟨c, hc, hcT⟩ := T_pos h0 h1 (g := BoundedContinuousFunction.const I01 (1 : ℝ))
    (fun _ => zero_le_one) ⟨Classical.arbitrary _, zero_lt_one⟩
  have hcS : c ∈ rates h0 h1 := mem_rates h0 h1
    (g := BoundedContinuousFunction.const I01 (1 : ℝ)) (fun _ => zero_le_one)
    ⟨Classical.arbitrary _, zero_lt_one⟩ fun x => by
      change c * 1 ≤ _; rw [mul_one]; exact hcT x
  have habs : ∀ g : I01 →ᵇ ℝ, (∀ x, 0 ≤ g x) → (∀ x, g x ≤ 1) → ∀ x, |g x| ≤ 1 :=
    fun g h h' x => by rw [abs_of_nonneg (h x)]; exact h' x
  have hbdd : BddAbove (rates h0 h1) := by
    refine ⟨1 * B1 p0 p1, ?_⟩
    rintro s ⟨g, hg0, hg1, ⟨x, hx⟩, hs⟩
    have h2 := hs x
    rw [hx, mul_one] at h2
    exact h2.trans ((le_abs_self _).trans (Kop_abs_le h0 h1 (ex_cont g).measurable
      (fun y _ => habs g hg0 hg1 _) x.2))
  set r := sSup (rates h0 h1) with hr
  have hr0 : 0 < r := hc.trans_le (le_csSup hbdd hcS)
  obtain ⟨u, -, hu, huS⟩ := exists_seq_tendsto_sSup ⟨c, hcS⟩ hbdd
  choose g hg0 hg1 hgx hgT using huS
  obtain ⟨w, -, φ, hφ, hw⟩ := (isCompact_image h0 h1).tendsto_subseq
    (x := fun n => T h0 h1 (g n)) fun n => subset_closure ⟨g n, habs _ (hg0 n) (hg1 n), rfl⟩
  have huφ : Tendsto (fun n => u (φ n)) atTop (𝓝 r) := hu.comp hφ.tendsto_atTop
  have hwx : ∀ x, Tendsto (fun n => T h0 h1 (g (φ n)) x) atTop (𝓝 (w x)) := fun x =>
    ((continuous_eval_const x).tendsto w).comp hw
  have hTnn : ∀ n x, 0 ≤ T h0 h1 (g n) x := fun n x => by
    have := T_mono h0 h1 (s := 0) (g := g n) (h := g n) (fun y => by simpa using hg0 n y) x
    simpa using this
  have hw0 : ∀ x, 0 ≤ w x := fun x => ge_of_tendsto' (hwx x) fun n => hTnn _ x
  -- the limit is nonzero
  have hwne : ∃ x, 0 < w x := by
    by_contra hcon
    push Not at hcon
    have hwz : w = 0 := by ext x; exact le_antisymm (hcon x) (hw0 x)
    have hnorm : ∀ n, u n ≤ ‖T h0 h1 (g n)‖ := fun n => by
      obtain ⟨x, hx⟩ := hgx n
      have h2 := hgT n x
      rw [hx, mul_one] at h2
      exact h2.trans ((le_abs_self _).trans ((T h0 h1 (g n)).norm_coe_le_norm x))
    have : r ≤ ‖w‖ := le_of_tendsto_of_tendsto' huφ hw.norm fun n => hnorm _
    rw [hwz, norm_zero] at this
    exact absurd hr0 (not_lt.mpr this)
  -- it satisfies the limiting inequality
  have hTw : ∀ x, Tendsto (fun n => T h0 h1 (T h0 h1 (g (φ n))) x) atTop (𝓝 (T h0 h1 w x)) := by
    intro x
    rw [tendsto_iff_dist_tendsto_zero]
    have h2 : Tendsto (fun n => ‖T h0 h1 (g (φ n)) - w‖ * B1 p0 p1) atTop (𝓝 0) := by
      have := (tendsto_iff_norm_sub_tendsto_zero.mp hw).mul_const (B1 p0 p1)
      simpa using this
    exact squeeze_zero (fun _ => dist_nonneg)
      (fun n => by rw [Real.dist_eq]; exact T_dist h0 h1 _ _ x) h2
  have hineq : ∀ x, r * w x ≤ T h0 h1 w x := fun x =>
    le_of_tendsto_of_tendsto' (huφ.mul (hwx x)) (hTw x) fun n => T_mono h0 h1 (hgT (φ n)) x
  -- and equality holds, otherwise the rate could be increased
  have heq : ∀ x, T h0 h1 w x = r * w x := by
    by_contra hcon
    push Not at hcon
    obtain ⟨x0, hx0⟩ := hcon
    set h : I01 →ᵇ ℝ := T h0 h1 w - r • w with hh
    have hha : ∀ x, h x = T h0 h1 w x - r * w x := fun x => rfl
    obtain ⟨e, he, heT⟩ := T_pos h0 h1 (g := h) (fun x => by rw [hha]; linarith [hineq x])
      ⟨x0, by rw [hha]; exact sub_pos.mpr (lt_of_le_of_ne (hineq x0) (Ne.symm hx0))⟩
    set v := T h0 h1 w with hv
    obtain ⟨e', he', hvT⟩ := T_pos h0 h1 hw0 hwne
    have hv0 : ∀ x, 0 < v x := fun x => he'.trans_le (hvT x)
    have hTh : ∀ x, T h0 h1 h x = T h0 h1 v x - r * v x := by
      intro x
      have e1 : ex h = fun y => ex v y - (fun y => r * ex w y) y := rfl
      rw [T_apply, e1, Kop_sub h0 h1 x.2.1 (ex_cont v).measurable (ex_bound v)
        ((ex_cont w).measurable.const_mul r) (B' := |r| * ‖w‖) (fun y hy => ?_), Kop_const_mul]
      · rfl
      · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (ex_bound w y hy) (abs_nonneg r)
    have hV : 0 < ‖v‖ := (hv0 x0).trans_le ((le_abs_self _).trans (v.norm_coe_le_norm x0))
    have hmem : r + e / ‖v‖ ∈ rates h0 h1 := by
      refine mem_rates h0 h1 (fun x => (hv0 x).le) ⟨x0, hv0 x0⟩ fun x => ?_
      have h2 := heT x
      rw [hTh] at h2
      have h3 : e / ‖v‖ * v x ≤ e := by
        have := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (v.norm_coe_le_norm x))
          (show 0 ≤ e / ‖v‖ by positivity)
        rwa [div_mul_cancel₀ e hV.ne'] at this
      rw [add_mul]; linarith
    have := le_csSup hbdd hmem
    have : 0 < e / ‖v‖ := by positivity
    linarith
  obtain ⟨e, he, heT⟩ := T_pos h0 h1 hw0 hwne
  have hwpos : ∀ x, 0 < w x := fun x => by
    have h2 := heT x
    rw [heq x] at h2
    exact pos_of_mul_pos_right (he.trans_le h2) hr0.le
  refine ⟨r, hr0, ex w, ex_cont w, fun y => hwpos _, fun x hx => ?_⟩
  have h2 := heq ⟨x, hx⟩
  rw [T_apply] at h2
  rw [h2, ex_apply w hx]

/-! ### Collatz--Wielandt bounds -/

private lemma cont_bdd {psi : ℝ → ℝ} (hc : Continuous psi) :
    ∃ B, ∀ y ∈ Icc (0 : ℝ) 1, |psi y| ≤ B := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc.continuousOn (s := Icc 0 1))
  exact ⟨B, hB⟩

/-- **Collatz--Wielandt upper bound**: `K f ≤ s f` on `[0,1]` implies `ρ ≤ s`. -/
theorem perron_le_of_Kop_le (h0 : 0 < p0) (h1 : 0 ≤ p1) {r : ℝ} (hr : IsPerronRoot p0 p1 r)
    {f : ℝ → ℝ} (hf : Measurable f) {a B : ℝ} (ha : 0 < a) (hfa : ∀ y ∈ Icc (0 : ℝ) 1, a ≤ f y)
    (hfB : ∀ y ∈ Icc (0 : ℝ) 1, f y ≤ B) {s : ℝ}
    (hs : ∀ x ∈ Icc (0 : ℝ) 1, Kop p0 p1 f x ≤ s * f x) : r ≤ s := by
  obtain ⟨hr0, psi, hc, hpos, heig⟩ := hr
  obtain ⟨M, hM⟩ := cont_bdd hc
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hM0 : 0 < M := (hpos 0).trans_le ((le_abs_self _).trans (hM 0 h01))
  have hfabs : ∀ y ∈ Icc (0 : ℝ) 1, |f y| ≤ B := fun y hy => by
    rw [abs_of_nonneg (ha.le.trans (hfa y hy))]; exact hfB y hy
  set R := (fun x => f x / psi x) '' Icc (0 : ℝ) 1
  have hlow : ∀ q ∈ R, a / M ≤ q := by
    rintro _ ⟨x, hx, rfl⟩
    exact div_le_div₀ (ha.le.trans (hfa x hx)) (hfa x hx) (hpos x)
      ((le_abs_self _).trans (hM x hx))
  have hne : R.Nonempty := ⟨_, 0, h01, rfl⟩
  have hbd : BddBelow R := ⟨_, hlow⟩
  set c := sInf R
  have hc0 : 0 < c := (div_pos ha hM0).trans_le (le_csInf hne hlow)
  have hcf : ∀ y ∈ Icc (0 : ℝ) 1, c * psi y ≤ f y := fun y hy => by
    have := csInf_le hbd ⟨y, hy, rfl⟩
    exact (le_div_iff₀ (hpos y)).mp this
  have hK : ∀ x ∈ Icc (0 : ℝ) 1, c * r * psi x ≤ s * f x := fun x hx => by
    have h2 := Kop_mono h0 h1 hx.1 (hc.measurable.const_mul c) (B := |c| * M)
      (fun y hy => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM y hy) (abs_nonneg c))
      hf hfabs hcf
    rw [Kop_const_mul, heig x hx] at h2
    rw [mul_assoc]; exact h2.trans (hs x hx)
  have hs0 : 0 < s := by
    have h2 := hK 0 h01
    have h3 : 0 < s * f 0 := lt_of_lt_of_le (by have := hpos 0; positivity) h2
    exact pos_of_mul_pos_left h3 (ha.le.trans (hfa 0 h01))
  have : c * r / s ≤ c := by
    refine le_csInf hne ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [div_le_div_iff₀ hs0 (hpos x)]
    linarith [hK x hx]
  rw [div_le_iff₀ hs0] at this
  exact le_of_mul_le_mul_left this hc0

/-- **Collatz--Wielandt lower bound**: `s f ≤ K f` on `[0,1]` implies `s ≤ ρ`. -/
theorem le_perron_of_le_Kop (h0 : 0 < p0) (h1 : 0 ≤ p1) {r : ℝ} (hr : IsPerronRoot p0 p1 r)
    {f : ℝ → ℝ} (hf : Measurable f) {a B : ℝ} (ha : 0 < a) (hfa : ∀ y ∈ Icc (0 : ℝ) 1, a ≤ f y)
    (hfB : ∀ y ∈ Icc (0 : ℝ) 1, f y ≤ B) {s : ℝ}
    (hs : ∀ x ∈ Icc (0 : ℝ) 1, s * f x ≤ Kop p0 p1 f x) : s ≤ r := by
  obtain ⟨hr0, psi, hc, hpos, heig⟩ := hr
  rcases le_or_gt s 0 with hs0 | hs0
  · exact hs0.trans hr0.le
  obtain ⟨M, hM⟩ := cont_bdd hc
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨x1, hx1, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, h01⟩ (hc.continuousOn (s := Icc 0 1))
  have hfabs : ∀ y ∈ Icc (0 : ℝ) 1, |f y| ≤ B := fun y hy => by
    rw [abs_of_nonneg (ha.le.trans (hfa y hy))]; exact hfB y hy
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hfabs 0 h01)
  set R := (fun x => f x / psi x) '' Icc (0 : ℝ) 1
  have hne : R.Nonempty := ⟨_, 0, h01, rfl⟩
  have hbd : BddAbove R := by
    refine ⟨B / psi x1, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact div_le_div₀ hB0 (hfB x hx) (hpos x1) (hmin hx)
  set c := sSup R
  have hc0 : 0 < c := lt_of_lt_of_le (div_pos (ha.trans_le (hfa 0 h01)) (hpos 0))
    (le_csSup hbd ⟨0, h01, rfl⟩)
  have hcf : ∀ y ∈ Icc (0 : ℝ) 1, f y ≤ c * psi y := fun y hy =>
    (div_le_iff₀ (hpos y)).mp (le_csSup hbd ⟨y, hy, rfl⟩)
  have hK : ∀ x ∈ Icc (0 : ℝ) 1, s * f x ≤ c * r * psi x := fun x hx => by
    have h2 := Kop_mono h0 h1 hx.1 hf hfabs (hc.measurable.const_mul c) (B' := |c| * M)
      (fun y hy => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM y hy) (abs_nonneg c)) hcf
    rw [Kop_const_mul, heig x hx] at h2
    rw [mul_assoc]; exact (hs x hx).trans h2
  have : c ≤ c * r / s := by
    refine csSup_le hne ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [div_le_div_iff₀ (hpos x) hs0]
    linarith [hK x hx]
  rw [le_div_iff₀ hs0] at this
  exact le_of_mul_le_mul_left this hc0

/-- The Perron root is unique. -/
theorem isPerronRoot_unique (h0 : 0 < p0) (h1 : 0 ≤ p1) {r r' : ℝ} (hr : IsPerronRoot p0 p1 r)
    (hr' : IsPerronRoot p0 p1 r') : r = r' := by
  have key : ∀ {a b : ℝ}, IsPerronRoot p0 p1 a → IsPerronRoot p0 p1 b → a ≤ b := by
    intro a b ha hb
    obtain ⟨-, psi, hc, hpos, heig⟩ := hb
    obtain ⟨M, hM⟩ := cont_bdd hc
    obtain ⟨x1, -, hmin⟩ := isCompact_Icc.exists_isMinOn
      ⟨0, ⟨le_rfl, zero_le_one⟩⟩ (hc.continuousOn (s := Icc (0 : ℝ) 1))
    exact perron_le_of_Kop_le h0 h1 ha hc.measurable (hpos x1) (fun y hy => hmin hy)
      (fun y hy => (le_abs_self _).trans (hM y hy)) fun x hx => (heig x hx).le
  exact le_antisymm (key hr hr') (key hr' hr)

/-- The Perron root `ρ(p0, p1)`: the eigenvalue belonging to a positive eigenfunction. -/
def perronRoot (p0 p1 : ℝ) : ℝ := Classical.epsilon (IsPerronRoot p0 p1)

theorem perronRoot_spec (h0 : 0 < p0) (h1 : 0 ≤ p1) : IsPerronRoot p0 p1 (perronRoot p0 p1) :=
  Classical.epsilon_spec (exists_isPerronRoot h0 h1)

theorem perronRoot_eq (h0 : 0 < p0) (h1 : 0 ≤ p1) {r : ℝ} (hr : IsPerronRoot p0 p1 r) :
    perronRoot p0 p1 = r := isPerronRoot_unique h0 h1 (perronRoot_spec h0 h1) hr

end InfoTheory.PaperProofs.PoissonIsiHighPeakConstant
