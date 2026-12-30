import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.AddBinary
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-! # The critical rate of two doubly symmetric binary sources -/

open MeasureTheory ProbabilityTheory InformationTheory Real Finset

noncomputable section

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.GaussianDhtAffineBridge

/-- The binary symmetric channel. -/
def dsb (p : ℝ) (x y : Bool) : ℝ := if x = y then 1 - p else p

/-- The doubly symmetric binary source with crossover probability `p`. -/
def dsbs (p : ℝ) : Measure (Bool × Bool) :=
  pmfLaw fun z => 1 / 2 * if z.1 = z.2 then 1 - p else p

/-- The divergence of two binary laws. -/
def kb (p q : ℝ) : ℝ := p * log (p / q) + (1 - p) * log ((1 - p) / (1 - q))

variable {p q : ℝ}

theorem isChan_dsb (h0 : 0 < p) (h1 : p < 1) : IsChan (dsb p) :=
  ⟨fun x y => by simp only [dsb]; split_ifs <;> linarith, fun x => by cases x <;> simp [dsb]⟩

theorem out_dsb_half (p : ℝ) (y : Bool) : out (dsb p) (fun _ => 1 / 2) y = 1 / 2 := by
  cases y <;> simp [out, dsb] <;> ring

theorem kb_nonneg (p0 : 0 < p) (p1 : p < 1) (q0 : 0 < q) (q1 : q < 1) : 0 ≤ kb p q := by
  have h := rl_sum_le (univ : Finset Bool) (fun b => if b then p else 1 - p)
    (fun b => if b then q else 1 - q) (fun b _ => by cases b <;> simp <;> linarith)
    (fun b _ => by cases b <;> simp <;> linarith) (fun b _ h => by cases b <;> simp at h <;> linarith)
  simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, ↓reduceIte, add_sub_cancel,
    rl_self] at h
  exact h

/-- The exact value for the auxiliary `V = X`. -/
theorem regC_dsb (p0 : 0 < p) (p1 : p < 1) (q0 : 0 < q) (q1 : q < 1) :
    RegC (fun _ => 1 / 2) (dsb p) (dsb q) (kb p q) (binEntropy p) := by
  have hp1 : 0 < 1 - p := by linarith
  have hq1 : 0 < 1 - q := by linarith
  let ρ (u x : Bool) : ℝ := if u = x then 1 / 2 else 0
  have h1 (u : Bool) : 1 / 2 * kb p q ≤ otc (dsb q) (ρ u) (out (dsb p) (ρ u)) := by
    refine le_otc ⟨_, isCoupling_out (fun i o => ((isChan_dsb p0 p1).pos i o).le)
      (isChan_dsb p0 p1).sum fun x => by simp only [ρ]; split_ifs <;> norm_num⟩ fun A hA => ?_
    have hz (y : Bool) : A (!u) y = 0 := by
      have h := hA.row (!u)
      have h2 : ρ u (!u) = 0 := by cases u <;> simp [ρ]
      rw [h2] at h
      exact (sum_eq_zero_iff_of_nonneg fun y _ => hA.nonneg _ y).mp h y (mem_univ y)
    have hy (y : Bool) : A u y = 1 / 2 * dsb p u y := by
      have h := hA.col y
      rw [Fintype.sum_bool] at h
      cases u
      · have := hz y; simp only [Bool.not_false] at this
        rw [this] at h; rw [zero_add] at h; rw [h]; simp [out, ρ]
      · have := hz y; simp only [Bool.not_true] at this
        rw [this] at h; rw [add_zero] at h; rw [h]; simp [out, ρ]
    have hc : cost (dsb q) A (ρ u) = ∑ y, rl (1 / 2 * dsb p u y) (1 / 2 * dsb q u y) := by
      simp only [cost]
      rw [Fintype.sum_eq_single u fun x hx => sum_eq_zero fun y _ => by
        have : x = !u := by cases x <;> cases u <;> simp_all
        rw [this, hz, rl_zero_left]]
      exact sum_congr rfl fun y _ => by rw [hy]; simp [ρ]
    rw [hc]
    simp_rw [rl_smul (show (1 / 2 : ℝ) ≠ 0 by norm_num)]
    rw [← mul_sum]
    refine le_of_eq (congrArg _ ?_)
    cases u <;> simp [dsb, kb, rl]; ring
  refine ⟨kb_nonneg p0 p1 q0 q1, binEntropy_nonneg p0.le p1.le, Bool, inferInstance, ρ,
    fun u x => by simp only [ρ]; split_ifs <;> norm_num, fun x => by cases x <;> simp [ρ], ?_, ?_⟩
  · have := h1 true; have := h1 false
    simp only [hanVal, Fintype.sum_bool]; linarith
  · refine le_of_eq ?_
    have o (u y : Bool) : out (dsb p) (ρ u) y = 1 / 2 * dsb p u y := by
      cases u <;> simp [out, ρ]
    have hm (u : Bool) : mass (ρ u) = 1 / 2 := by cases u <;> simp [mass, ρ]
    have hm' (u : Bool) : mass (fun y => 1 / 2 * dsb p u y) = 1 / 2 := by
      cases u <;> simp [mass, dsb] <;> ring
    have e1 : (fun u => out (dsb p) (ρ u)) = fun u y => 1 / 2 * dsb p u y :=
      funext fun u => funext fun y => o u y
    have e2 : out (dsb p) (fun _ => (1 : ℝ) / 2) = fun _ => 1 / 2 := funext (out_dsb_half p)
    have l2 : log (1 / 2 : ℝ) = -log 2 := by rw [one_div, log_inv]
    rw [e1, e2]
    simp only [info, hm, hm', rl_smul (show (1 / 2 : ℝ) ≠ 0 by norm_num)]
    simp only [Fintype.sum_bool, ρ, dsb, rl, binEntropy]
    simp only [if_true, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, zero_mul]
    rw [log_div p0.ne' (by norm_num), log_div hp1.ne' (by norm_num), l2, log_inv, log_inv,
      show (1 / 2 : ℝ) / (1 / 2 * (1 / 2)) = 2 by norm_num]
    ring

/-- The projection cost is strictly below the divergence unless the input is known. -/
theorem otc_dsb_le (p0 : 0 < p) (p1 : p < 1) (q0 : 0 < q) (q1 : q < 1) (hpq : p ≠ q) :
    ∃ c : ℝ, 0 < c ∧ ∀ μ : Bool → ℝ, (∀ x, 0 ≤ μ x) →
      otc (dsb q) μ (out (dsb p) μ) ≤ mass μ * kb p q - c * min (μ true) (μ false) := by
  have hp1 : 0 < 1 - p := by linarith
  have hq1 : 0 < 1 - q := by linarith
  have cP := isChan_dsb p0 p1
  have cQ := isChan_dsb q0 q1
  let l₁ := log ((1 - p) / (1 - q))
  let l₂ := log (p / q)
  have hΛ : l₁ - l₂ ≠ 0 := by
    rcases hpq.lt_or_gt with h | h
    · have a1 : 0 < l₁ := log_pos ((one_lt_div hq1).mpr (by linarith))
      have a2 : l₂ < 0 := log_neg (div_pos p0 q0) ((div_lt_one q0).mpr h)
      linarith
    · have a1 : l₁ < 0 := log_neg (div_pos hp1 hq1) ((div_lt_one hq1).mpr (by linarith))
      have a2 : 0 < l₂ := log_pos ((one_lt_div q0).mpr h)
      linarith
  let Λ := |l₁ - l₂|
  have hΛ0 : 0 < Λ := abs_pos.mpr hΛ
  obtain ⟨σ, hσ, hσ1⟩ : ∃ σ : ℝ, σ * (l₁ - l₂) = -Λ ∧ σ * σ = 1 := by
    rcases abs_cases (l₁ - l₂) with ⟨h, _⟩ | ⟨h, _⟩
    · exact ⟨-1, by simp only [Λ]; rw [h]; ring, by norm_num⟩
    · exact ⟨1, by simp only [Λ]; rw [h]; ring, by norm_num⟩
  let w := min p (1 - p)
  have hw : 0 < w := lt_min p0 hp1
  let c := min w (w * Λ / 4)
  have hc : 0 < c := lt_min hw (by positivity)
  have hc1 : c ≤ w := min_le_left _ _
  have hc2 : 4 * c ≤ w * Λ := by have : c ≤ w * Λ / 4 := min_le_right _ _; linarith
  refine ⟨c * Λ, mul_pos hc hΛ0, fun μ hμ => ?_⟩
  let ℓ (x y : Bool) : ℝ := log (dsb p x y / dsb q x y)
  rcases (le_min (hμ true) (hμ false)).eq_or_lt with h0 | ha
  · rw [← h0, mul_zero, sub_zero]
    refine (otc_le cQ (isCoupling_out (fun i o => (cP.pos i o).le) cP.sum hμ)).trans (le_of_eq ?_)
    have hrl (x y : Bool) : rl (μ x * dsb p x y) (μ x * dsb q x y) = μ x * rl (dsb p x y) (dsb q x y) := by
      rcases eq_or_ne (μ x) 0 with h | h
      · simp [h]
      · rw [rl_smul h]
    simp only [cost, hrl]
    simp [dsb, kb, rl, mass]; ring
  · set a := min (μ true) (μ false)
    have hμa (x) : a ≤ μ x := by cases x; exacts [min_le_right _ _, min_le_left _ _]
    let t (x y : Bool) : ℝ := (if x = y then 1 else -1) * (σ * (c * a))
    have ht2 (x y) : t x y * t x y = c * a * (c * a) := by
      have : (if x = y then (1 : ℝ) else -1) * (if x = y then 1 else -1) = 1 := by
        split_ifs <;> norm_num
      simp only [t]; linear_combination (σ * σ * (c * a) * (c * a)) * this + (c * a) * (c * a) * hσ1
    have hWw (x y) : w ≤ dsb p x y := by
      simp only [dsb]; split_ifs; exacts [min_le_right _ _, min_le_left _ _]
    have hA0 (x y) : a * w ≤ μ x * dsb p x y :=
      mul_le_mul (hμa x) (hWw x y) hw.le (hμ x)
    have hA0' (x y) : 0 < μ x * dsb p x y := (mul_pos ha hw).trans_le (hA0 x y)
    have hta (x y) : |t x y| ≤ a * w := by
      refine abs_le_of_sq_le_sq ?_ (mul_pos ha hw).le
      rw [pow_two, ht2]
      have : c * a ≤ a * w := by nlinarith
      nlinarith [mul_pos hc ha]
    let A (x y : Bool) : ℝ := μ x * dsb p x y + t x y
    have hA : IsCoupling A μ (out (dsb p) μ) := by
      refine ⟨fun x y => ?_, fun x => ?_, fun y => ?_⟩
      · have := (abs_le.mp (hta x y)).1; have := hA0 x y; simp only [A]; linarith
      · cases x <;> simp [A, t, dsb] <;> ring
      · cases y <;> simp [A, t, dsb, out] <;> ring
    have key (x y) : rl (A x y) (μ x * dsb q x y) ≤
        (μ x * dsb p x y + t x y) * ℓ x y + t x y + c * c * a / w := by
      have hx := hA0' x y
      have hμx : 0 < μ x := ha.trans_le (hμa x)
      have e1 : t x y * t x y / (μ x * dsb p x y) ≤ c * c * a / w := by
        rw [ht2, div_le_div_iff₀ hx hw]
        have := mul_le_mul_of_nonneg_left (hA0 x y) (show 0 ≤ c * c * a by positivity)
        linarith
      rcases (hA.nonneg x y).eq_or_lt with h | h
      · have h' : A x y = 0 := h.symm
        have h'' : μ x * dsb p x y + t x y = 0 := h'
        have e2 : t x y * t x y / (μ x * dsb p x y) = -t x y := by
          rw [div_eq_iff hx.ne']; linear_combination t x y * h''
        rw [h', h'', rl_zero_left, zero_mul]; linarith
      · have e3 : rl (A x y) (μ x * dsb q x y) =
            A x y * log (A x y / (μ x * dsb p x y)) + A x y * ℓ x y := by
          have := cP.pos x y; have := cQ.pos x y
          rw [rl, ← mul_add, ← log_mul (div_pos h hx).ne' (div_pos (cP.pos x y) (cQ.pos x y)).ne']
          congr 2; field_simp
        have e4 := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos h hx)) h.le
        have e5 : A x y * (A x y / (μ x * dsb p x y) - 1) =
            t x y + t x y * t x y / (μ x * dsb p x y) := by
          have gen (m s : ℝ) (hm : m ≠ 0) : (m + s) * ((m + s) / m - 1) = s + s * s / m := by
            field_simp; ring
          exact gen _ _ hx.ne'
        rw [e3]
        change _ ≤ A x y * ℓ x y + _ + _
        linarith
    refine (otc_le cQ hA).trans ?_
    have hs : cost (dsb q) A μ ≤ ∑ x, ∑ y, ((μ x * dsb p x y + t x y) * ℓ x y + t x y +
        c * c * a / w) := sum_le_sum fun x _ => sum_le_sum fun y _ => key x y
    have e6 : ∑ x, ∑ y, ((μ x * dsb p x y + t x y) * ℓ x y + t x y + c * c * a / w) =
        mass μ * kb p q + 2 * (c * a) * (σ * (l₁ - l₂)) + 4 * (c * c * a / w) := by
      simp [t, ℓ, dsb, mass, kb, l₁, l₂]; ring
    have e7 : 4 * (c * c * a / w) ≤ c * a * Λ := by
      rw [← mul_div_assoc, div_le_iff₀ hw]
      have := mul_le_mul_of_nonneg_left hc2 (mul_pos hc ha).le
      linarith
    rw [e6, hσ] at hs
    linarith

theorem kb_pos (p0 : 0 < p) (p1 : p < 1) (q0 : 0 < q) (q1 : q < 1) (hpq : p ≠ q) : 0 < kb p q := by
  obtain ⟨c, hc, h⟩ := otc_dsb_le p0 p1 q0 q1 hpq
  have h1 := h (fun _ => 1 / 2) fun _ => by norm_num
  have h2 := otc_nonneg (isChan_dsb q0 q1) ⟨_, isCoupling_out (fun i o => ((isChan_dsb p0 p1).pos i o).le)
    (isChan_dsb p0 p1).sum (μ := fun _ => 1 / 2) fun _ => by norm_num⟩
  have h3 : mass (fun _ : Bool => (1 : ℝ) / 2) = 1 := by simp [mass]
  rw [h3, min_self] at h1
  linarith

theorem sum_rl_half {f : Bool → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x, rl (f x) (mass f * (1 / 2)) = nent f + mass f * log 2 := by
  have h (x : Bool) : rl (f x) (mass f * (1 / 2)) = rl (f x) (mass f) + f x * log 2 := by
    rcases eq_or_ne (f x) 0 with h | h
    · simp [h]
    · have hm : 0 < mass f := ((hf x).lt_of_ne h.symm).trans_le
        (single_le_sum (fun y _ => hf y) (mem_univ x))
      rw [rl, rl, ← div_div, div_div_eq_mul_div, div_one, log_mul (div_ne_zero h hm.ne') two_ne_zero]
      ring
  simp_rw [h, sum_add_distrib, ← sum_mul]
  rfl

/-- An auxiliary whose exponent is close to the divergence has a rate close to `h(p)`. -/
theorem rate_ge (p0 : 0 < p) (p1 : p < 1) (q0 : 0 < q) (q1 : q < 1) (hpq : p ≠ q) :
    ∃ c : ℝ, 0 < c ∧ ∀ e r L : ℝ, RegC (fun _ => 1 / 2) (dsb p) (dsb q) e r → 0 ≤ L →
      e ≤ kb p q ∧ binEntropy p - L * ((kb p q - e) / c) - log (1 + exp (-L)) ≤ r := by
  obtain ⟨c, hc, hdef⟩ := otc_dsb_le p0 p1 q0 q1 hpq
  have cP := isChan_dsb p0 p1
  refine ⟨c, hc, fun e r L h hL => ?_⟩
  obtain ⟨-, -, U, hU, ρ, h1, h2, h3, h4⟩ := h
  have hm : ∑ u, mass (ρ u) = 1 := by
    simp only [mass]; rw [sum_comm]; simp_rw [h2]; simp
  let a (u : U) : ℝ := min (ρ u true) (ρ u false)
  have ha (u) : 0 ≤ a u := le_min (h1 u _) (h1 u _)
  have hE : e ≤ kb p q - c * ∑ u, a u := by
    refine h3.trans ((sum_le_sum fun u _ => hdef (ρ u) (h1 u)).trans (le_of_eq ?_))
    rw [sum_sub_distrib, ← sum_mul, hm, one_mul, ← mul_sum]
  have hS : ∑ u, a u ≤ (kb p q - e) / c := by rw [le_div_iff₀ hc]; linarith
  have hS0 : 0 ≤ ∑ u, a u := sum_nonneg fun u _ => ha u
  refine ⟨by have := mul_nonneg hc.le hS0; linarith, ?_⟩
  have o0 (u y) : 0 ≤ out (dsb p) (ρ u) y := out_nonneg (fun i o => (cP.pos i o).le) (h1 u) y
  have hrate : info (fun _ : Bool => (1 : ℝ) / 2) ρ -
      info (out (dsb p) fun _ => 1 / 2) (fun u => out (dsb p) (ρ u)) =
      ∑ u, (nent (ρ u) - nent (out (dsb p) (ρ u))) := by
    have e2 : out (dsb p) (fun _ => (1 : ℝ) / 2) = fun _ => 1 / 2 := funext (out_dsb_half p)
    rw [e2]
    simp only [info, ← sum_sub_distrib]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_sub_distrib, sum_rl_half (h1 u), sum_rl_half (o0 u), mass_out cP.sum]
    ring
  rw [hrate] at h4
  have b1 (u : U) : nent (out (dsb p) (ρ u)) ≤ mass (ρ u) * -binEntropy p := by
    have h5 (y : Bool) : rl (out (dsb p) (ρ u) y) (mass (out (dsb p) (ρ u))) ≤
        ∑ x, ρ u x * rl (dsb p x y) 1 := by
      rw [mass_out cP.sum]
      refine (rl_sum_le univ (fun x => ρ u x * dsb p x y) (ρ u)
        (fun x _ => mul_nonneg (h1 u x) (cP.pos x y).le) (fun x _ => h1 u x)
        fun x _ h => by rw [h, zero_mul]).trans (le_of_eq (sum_congr rfl fun x _ => ?_))
      rcases eq_or_ne (ρ u x) 0 with h | h
      · simp [h]
      · conv_lhs => rw [← mul_one (ρ u x), mul_assoc, one_mul]
        rw [rl_smul h]
    refine (sum_le_sum fun y _ => h5 y).trans (le_of_eq ?_)
    simp [dsb, rl, mass, binEntropy, log_inv]; ring
  have b2 (u : U) : -nent (ρ u) ≤ L * a u + mass (ρ u) * log (1 + exp (-L)) := by
    have hZ : 0 < 1 + exp (-L) := by positivity
    have hgen (f g : ℝ) (hf : 0 ≤ f) (hg : 0 ≤ g) (hfg : f + g = mass (ρ u)) :
        -(rl f (mass (ρ u)) + rl g (mass (ρ u))) ≤ L * f + mass (ρ u) * log (1 + exp (-L)) := by
      have h6 := rl_sum_le (univ : Finset Bool) (fun b => if b then f else g)
        (fun b => if b then mass (ρ u) * (exp (-L) / (1 + exp (-L))) else
          mass (ρ u) * (1 / (1 + exp (-L)))) (fun b _ => by cases b <;> simp [hf, hg])
        (fun b _ => by
          have : 0 ≤ mass (ρ u) := by linarith
          cases b <;> simp <;> positivity)
        (fun b _ hb => by
          have hm0 : mass (ρ u) = 0 := by
            cases b
            · simp only [Bool.false_eq_true, ↓reduceIte] at hb
              exact (mul_eq_zero.mp hb).resolve_right (by positivity)
            · simp only [↓reduceIte] at hb
              exact (mul_eq_zero.mp hb).resolve_right (by positivity)
          cases b <;> simp <;> linarith)
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true] at h6
      rw [← mul_add, ← add_div, add_comm (exp (-L)), div_self hZ.ne', mul_one, hfg, rl_self] at h6
      have s1 {f : ℝ} (hf : 0 ≤ f) (hfm : f ≤ mass (ρ u)) {z : ℝ} (hz : 0 < z) :
          rl f (mass (ρ u) * z) = rl f (mass (ρ u)) - f * log z := by
        rcases hf.eq_or_lt with h | h
        · rw [← h]; simp
        · have : 0 < mass (ρ u) := h.trans_le hfm
          rw [rl, rl, ← div_div, log_div (div_pos h this).ne' hz.ne']; ring
      rw [s1 hf (by linarith) (by positivity), s1 hg (by linarith) (by positivity),
        log_div (exp_pos _).ne' hZ.ne', log_exp, log_div one_ne_zero hZ.ne', log_one] at h6
      rw [← hfg]; rw [← hfg] at h6; linarith
    have hms : mass (ρ u) = ρ u true + ρ u false := by simp [mass]
    have hn : nent (ρ u) = rl (ρ u true) (mass (ρ u)) + rl (ρ u false) (mass (ρ u)) := by
      simp [nent]
    rw [hn]
    rcases min_cases (ρ u true) (ρ u false) with ⟨h, _⟩ | ⟨h, _⟩ <;> simp only [a, h]
    · exact hgen _ _ (h1 u _) (h1 u _) hms.symm
    · have := hgen _ _ (h1 u false) (h1 u true) (by rw [hms]; ring)
      linarith
  have b3 : ∑ u, (nent (ρ u) - nent (out (dsb p) (ρ u))) ≥
      ∑ u, (mass (ρ u) * binEntropy p - L * a u - mass (ρ u) * log (1 + exp (-L))) :=
    sum_le_sum fun u _ => by have := b1 u; have := b2 u; linarith
  have b4 : ∑ u, (mass (ρ u) * binEntropy p - L * a u - mass (ρ u) * log (1 + exp (-L))) =
      binEntropy p - L * ∑ u, a u - log (1 + exp (-L)) := by
    rw [sum_sub_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul, hm, ← mul_sum]; ring
  have := mul_le_mul_of_nonneg_left hS hL
  linarith

set_option maxHeartbeats 1000000 in
/-- **The critical rate.** For two independent doubly symmetric binary sources, the first with a
stronger and the second with a weaker alternative, the centralized exponent is reached exactly at
the rates that are at least `h(p₁) + h(p₂) + D(p₂‖q₂)`. -/
theorem critical_rate {p₁ q₁ p₂ q₂ : ℝ} (h1 : 0 < q₁) (h2 : q₁ < p₁) (h3 : p₁ < 1 / 2)
    (h4 : 0 < p₂) (h5 : p₂ < q₂) (h6 : q₂ < 1 / 2) (hHan : HanFinite) (hSha : ShaLowerBound)
    {R : ℝ} (hR : 0 < R) :
    expo (prodSource ![dsbs p₁, dsbs p₂]) (prodSource ![dsbs q₁, dsbs q₂]) R =
        kb p₁ q₁ + kb p₂ q₂ ↔
      binEntropy p₁ + binEntropy p₂ + kb p₂ q₂ ≤ R := by
  let u (_ : Fin 2) (_ : Bool) : ℝ := 1 / 2
  let P : Fin 2 → ℝ := ![p₁, p₂]
  let Q : Fin 2 → ℝ := ![q₁, q₂]
  have hP0 (k) : 0 < P k := by fin_cases k <;> simp [P] <;> linarith
  have hP1 (k) : P k < 1 := by fin_cases k <;> simp [P] <;> linarith
  have hQ0 (k) : 0 < Q k := by fin_cases k <;> simp [Q] <;> linarith
  have hQ1 (k) : Q k < 1 := by fin_cases k <;> simp [Q] <;> linarith
  have hu (k x) : 0 < u k x := by simp [u]
  have hu1 (k) : ∑ x, u k x = 1 := by simp [u]
  have cW (k) : IsChan (dsb (P k)) := isChan_dsb (hP0 k) (hP1 k)
  have cK (k) : IsChan (dsb (Q k)) := isChan_dsb (hQ0 k) (hQ1 k)
  have eP : (![dsbs p₁, dsbs p₂] : Fin 2 → _) = fun k => srcLaw (u k) (dsb (P k)) := by
    funext k; fin_cases k <;> rfl
  have eQ : (![dsbs q₁, dsbs q₂] : Fin 2 → _) = fun k => srcLaw (u k) (dsb (Q k)) := by
    funext k; fin_cases k <;> rfl
  rw [eP, eQ]
  have iP (k) := isProbabilityMeasure_srcLaw (hu k) (hu1 k) (cW k)
  have iQ (k) := isProbabilityMeasure_srcLaw (hu k) (hu1 k) (cK k)
  have hD : ∑ k, ∑ x, u k x * ∑ y, rl (dsb (P k) x y) (dsb (Q k) x y) = kb p₁ q₁ + kb p₂ q₂ := by
    simp [u, P, Q, dsb, rl, kb]; ring
  have hle {E : ℝ} (hE : DetAchievable (prodSource fun k => srcLaw (u k) (dsb (P k)))
      (prodSource fun k => srcLaw (u k) (dsb (Q k))) R E) : E ≤ kb p₁ q₁ + kb p₂ q₂ := by
    rw [← hD]; exact prod_le_div hu hu1 cW cK hR.le hE
  have hbd : BddAbove {E | DetAchievable (prodSource fun k => srcLaw (u k) (dsb (P k)))
      (prodSource fun k => srcLaw (u k) (dsb (Q k))) R E} := ⟨_, fun E hE => hle hE⟩
  have hne : {E | DetAchievable (prodSource fun k => srcLaw (u k) (dsb (P k)))
      (prodSource fun k => srcLaw (u k) (dsb (Q k))) R E}.Nonempty :=
    ⟨0, detAchievable_zero _ _ hR.le⟩
  have k1 := kb_nonneg (p := p₁) (q := q₁) (by linarith) (by linarith) h1 (by linarith)
  have k2 := kb_nonneg (p := p₂) (q := q₂) h4 (by linarith) (by linarith) (by linarith)
  have k3 := kb_pos (p := p₂) (q := q₂) h4 (by linarith) (by linarith) (by linarith) h5.ne
  constructor
  · intro h
    -- the converse
    let t := (1 - 2 * q₂) / (1 - 2 * p₂)
    have hp2 : 0 < 1 - 2 * p₂ := by linarith
    have ht0 : 0 < t := div_pos (by linarith) hp2
    have ht1 : t < 1 := (div_lt_one hp2).mpr (by linarith)
    have ht : t * (1 - 2 * p₂) = 1 - 2 * q₂ := div_mul_cancel₀ _ hp2.ne'
    have hcl : ClassW (u 1) (dsb p₂) (dsb q₂) := by
      refine classW_mix (hu 1) (hu1 1) (cW 1) ht0 ht1 fun x y => ?_
      change _ = _ + _ * out (dsb p₂) (fun _ => 1 / 2) y
      rw [out_dsb_half]
      simp only [dsb]; split_ifs <;> linarith
    obtain ⟨B, hB, S, hS⟩ := hcl
    let 𝒮 : Sys (Fin 2) Bool Bool (fun _ => B) :=
      { p := u, W := fun k => dsb (P k), K := fun k => dsb (Q k), S := fun _ => S
        pT := fun _ _ => 0, K₁ := fun _ _ _ => 0, K₂ := fun _ _ _ => 0
        Ws := {1}, Os := ∅
        p_pos := hu, p_sum := hu1, hW := cW, hK := cK
        disj := disjoint_empty_right _
        hw := fun j hj => by rw [mem_singleton.mp hj]; exact hS
        ho := by simp }
    obtain ⟨c₁, hc₁, r1⟩ := rate_ge (p := p₁) (q := q₁) (by linarith) (by linarith) h1
      (by linarith) h2.ne'
    obtain ⟨c₂, hc₂, r2⟩ := rate_ge (p := p₂) (q := q₂) h4 (by linarith) (by linarith)
      (by linarith) h5.ne
    refine le_of_forall_pos_le_add fun γ hγ => ?_
    let L := 4 / γ
    have hL : 0 < L := by positivity
    have hZ : log (1 + exp (-L)) ≤ γ / 4 := by
      have a1 := log_le_sub_one_of_pos (show 0 < 1 + exp (-L) by positivity)
      have a2 : exp (-L) ≤ γ / 4 := by
        rw [exp_neg, show γ / 4 = L⁻¹ by simp [L]]
        exact inv_anti₀ hL (by have := add_one_le_exp L; linarith)
      linarith
    let ε := γ / (2 * (1 + L / c₁ + L / c₂))
    have hden : 0 < 1 + L / c₁ + L / c₂ := by positivity
    have hε : 0 < ε := by positivity
    have hεe : ε * (1 + L / c₁ + L / c₂) = γ / 2 := by simp only [ε]; field_simp
    -- a block with small loss
    have hblock : ∃ (n M : ℕ) (enc : (Fin n × Fin 2 → Bool) → Fin M → ℝ), 0 < n ∧ Sys.IsEnc enc ∧
        log (Fintype.card (Fin M)) ≤ n * R ∧
        n * (kb p₁ q₁ + kb p₂ q₂ - ε / 2) < (𝒮.block n).blockDiv enc := by
      by_contra hno
      push Not at hno
      obtain ⟨E, hE, hE'⟩ := exists_lt_of_lt_csSup hne (show max 0 (kb p₁ q₁ + kb p₂ q₂ - ε / 2) <
        expo (prodSource fun k => srcLaw (u k) (dsb (P k)))
          (prodSource fun k => srcLaw (u k) (dsb (Q k))) R from by
          rw [h]; exact max_lt (by linarith) (by linarith))
      refine absurd (le_of_blockDiv 𝒮 hR.le (le_max_left 0 (kb p₁ q₁ + kb p₂ q₂ - ε / 2))
        (fun n M enc hn he hM => (hno n M enc hn he hM).trans
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg n))) hE) (not_le.mpr hE')
    obtain ⟨n, M, enc, hn, he, hM, hb⟩ := hblock
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    let D := kb p₁ q₁ + kb p₂ q₂
    have hD0 : 0 ≤ D := add_nonneg k1 k2
    let η := min (1 / 2) (ε / (2 * (D + 1)))
    have hη : 0 < η := lt_min (by norm_num) (by positivity)
    have hη2 : η * D ≤ ε / 2 := by
      calc η * D ≤ ε / (2 * (D + 1)) * D := mul_le_mul_of_nonneg_right (min_le_right _ _) hD0
        _ ≤ ε / 2 := by rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]; nlinarith
    obtain ⟨e, r, x, s1, -, s3, s4, s5, s6⟩ := 𝒮.split_bound hn he hR hM hη
      ((min_le_left _ _).trans_lt (by norm_num))
    have s7 : D - ε ≤ e 0 + e 1 := by
      have a1 : (1 - η) * (n * (D - ε / 2)) ≤ n * ∑ k, e k :=
        (mul_le_mul_of_nonneg_left hb.le (by have := min_le_left (1 / 2) (ε / (2 * (D + 1)));
                                             simp only [η]; linarith)).trans s6
      rw [mul_left_comm] at a1
      have a2 := le_of_mul_le_mul_left a1 hn'
      rw [Fin.sum_univ_two] at a2
      nlinarith
    obtain ⟨t1, t2⟩ := r1 (e 0) (r 0) L (s1 0 (by simp [𝒮])) hL.le
    obtain ⟨t3, t4⟩ := r2 (e 1) (r 1) L (s1 1 (by simp [𝒮])) hL.le
    have s8 := s4 1 (by simp [𝒮])
    have s9 := (s3 0).2
    rw [Fin.sum_univ_two] at s5
    have v1 : L * ((kb p₁ q₁ - e 0) / c₁) ≤ ε * (L / c₁) := by
      rw [mul_div_assoc', mul_div_assoc']
      exact div_le_div_of_nonneg_right (by
        have : kb p₁ q₁ - e 0 ≤ ε := by simp only [D] at s7; linarith
        rw [mul_comm ε]; exact mul_le_mul_of_nonneg_left this hL.le) hc₁.le
    have v2 : L * ((kb p₂ q₂ - e 1) / c₂) ≤ ε * (L / c₂) := by
      rw [mul_div_assoc', mul_div_assoc']
      exact div_le_div_of_nonneg_right (by
        have : kb p₂ q₂ - e 1 ≤ ε := by simp only [D] at s7; linarith
        rw [mul_comm ε]; exact mul_le_mul_of_nonneg_left this hL.le) hc₂.le
    have v3 : kb p₂ q₂ - ε ≤ e 1 := by simp only [D] at s7; linarith
    have v4 : ε + ε * (L / c₁) + ε * (L / c₂) = γ / 2 := by rw [← hεe]; ring
    linarith
  · intro h
    refine le_antisymm (csSup_le hne fun E hE => hle hE) (le_csSup hbd ?_)
    have g1 := regC_dsb (p := p₁) (q := q₁) (by linarith) (by linarith) h1 (by linarith)
    have g2 := regC_dsb (p := p₂) (q := q₂) h4 (by linarith) (by linarith) (by linarith)
    have a1 : DetAchievable (srcLaw (u 0) (dsb (P 0))) (srcLaw (u 0) (dsb (Q 0)))
        (R - (binEntropy p₂ + kb p₂ q₂)) (kb p₁ q₁) := by
      have hb0 : 0 < binEntropy p₁ := binEntropy_pos (by linarith) (by linarith)
      have hq : 0 < 1 - 2 * q₁ := by linarith
      have ht : (1 - 2 * p₁) / (1 - 2 * q₁) * (1 - 2 * q₁) = 1 - 2 * p₁ := div_mul_cancel₀ _ hq.ne'
      refine binaryStronger hHan hSha (hu 0) (hu1 0) (cW 0) (cK 0) (fun y => ?_)
        (t := (1 - 2 * p₁) / (1 - 2 * q₁)) (div_nonneg (by linarith) hq.le)
        ((div_le_one hq).mpr (by linarith)) (fun x y => ?_) g1 (by linarith) (by linarith)
      · exact (out_dsb_half _ y).trans (out_dsb_half _ y).symm
      · change dsb p₁ x y = _ * dsb q₁ x y + _ * out (dsb p₁) (fun _ => 1 / 2) y
        rw [out_dsb_half]
        simp only [dsb]; split_ifs <;> linarith
    have a2 : DetAchievable (srcLaw (u 1) (dsb (P 1))) (srcLaw (u 1) (dsb (Q 1)))
        (binEntropy p₂ + kb p₂ q₂) (kb p₂ q₂) := by
      have hb0 : 0 < binEntropy p₂ := binEntropy_pos (by linarith) (by linarith)
      exact hSha.binning hHan (hu 1) (hu1 1) (cW 1) (cK 1) (r := binEntropy p₂)
        g2 (by linarith) (by linarith)
        (by linarith)
    have a3 := detAchievable_prod (P := fun k => srcLaw (u k) (dsb (P k)))
      (Q := fun k => srcLaw (u k) (dsb (Q k)))
      (x := ![R - (binEntropy p₂ + kb p₂ q₂), binEntropy p₂ + kb p₂ q₂])
      (E := ![kb p₁ q₁, kb p₂ q₂]) fun k => by
        fin_cases k
        · exact a1
        · exact a2
    simpa [Fin.sum_univ_two] using a3

end InfoTheory.PaperProofs.GaussianDhtAffineBridge
