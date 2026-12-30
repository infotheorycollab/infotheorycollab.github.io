import InfoTheory.PaperProofs.UnsourcedRandomAccessTdmaSupport.Phi
import InfoTheory.PaperProofs.UnsourcedRandomAccessTdmaSupport.Kernel

/-! For binary messages the conditional variance of a bounded clean statistic is at most a constant
times the loss of that user. -/

namespace InfoTheory.PaperProofs.UnsourcedRandomAccessTdma
open DeletionSubstitutionLoss
open MeasureTheory ProbabilityTheory Real InnerProductSpace Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

section
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

lemma lintegral_shift (a : F) {f : F → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f (a + z) ∂stdGaussian F = ∫⁻ y, ENNReal.ofReal (lik a y) * f y ∂stdGaussian F := by
  have h := Shift.shifted_eq a
  have h1 : ∫⁻ y, f y ∂Shift.shifted a = ∫⁻ z, f (a + z) ∂stdGaussian F := by
    rw [h, lintegral_map hf (by fun_prop)]
  rw [← h1, Shift.shifted, lintegral_withDensity_eq_lintegral_mul _ _ hf]
  · rfl
  · exact ENNReal.measurable_ofReal.comp (continuous_lik a).measurable

/-- Undo a shift of the output. -/
lemma lintegral_unshift (S a : F) {h : F → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ y, ENNReal.ofReal (lik S y) * h (y - a) ∂stdGaussian F =
      ∫⁻ z, ENNReal.ofReal (lik S z * exp (⟪S - z, a⟫ - ‖a‖ ^ 2 / 2)) * h z ∂stdGaussian F := by
  let f : F → ℝ≥0∞ := fun y => ENNReal.ofReal (lik S y / lik a y) * h (y - a)
  have hf : Measurable f := ((((continuous_lik S).div (continuous_lik a) fun y => (lik_pos a y).ne').measurable).ennreal_ofReal).mul
    (hh.comp (measurable_id.sub_const a))
  have := lintegral_shift a hf
  calc _ = ∫⁻ y, ENNReal.ofReal (lik a y) * f y ∂stdGaussian F := by
        refine lintegral_congr fun y => ?_
        rw [← mul_assoc, ← ENNReal.ofReal_mul (lik_pos a y).le, mul_div_cancel₀ _ (lik_pos a y).ne']
    _ = _ := by
        rw [← this]
        refine lintegral_congr fun z => ?_
        simp only [f, add_sub_cancel_left]
        congr 2
        simp only [lik, ← exp_sub, ← exp_add, inner_add_right, inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm z a]
        congr 1; ring

lemma lik_anti (x v : F) : lik (anti x 0) v = exp (-⟪x, v⟫) * exp (-(‖x‖ ^ 2 / 2)) ∧
    lik (anti x 1) v = exp ⟪x, v⟫ * exp (-(‖x‖ ^ 2 / 2)) := by
  constructor
  · show lik (-x) v = _
    rw [lik, inner_neg_left, norm_neg, ← exp_add]; congr 1
  · show lik x v = _
    rw [lik, ← exp_add]; congr 1

lemma cost_anti (x v : F) : cost (anti x) 0 v = tanh (max 0 ⟪x, v⟫) ∧ cost (anti x) 1 v = tanh (max 0 (-⟪x, v⟫)) := by
  obtain ⟨h0, h1⟩ := lik_anti x v
  set s := ⟪x, v⟫
  set k := exp (-(‖x‖ ^ 2 / 2))
  have hk : 0 < k := exp_pos _
  have hsum : ∑ m, lik (anti x m) v = (exp s + exp (-s)) * k := by rw [Fin.sum_univ_two, h0, h1]; ring
  have hp : 0 < exp s + exp (-s) := by positivity
  have ht : tanh s = (exp s - exp (-s)) / (exp s + exp (-s)) := tanh_eq s
  have ht' : tanh (-s) = (exp (-s) - exp s) / (exp s + exp (-s)) := by rw [tanh_neg, ht, ← neg_div, neg_sub]
  rcases le_total 0 s with hs | hs
  · have hm : maxLik (anti x) v = exp s * k := by
      refine le_antisymm (maxLik_le fun m => ?_) (h1 ▸ le_maxLik _ _ 1)
      fin_cases m
      · show lik (anti x 0) v ≤ _; rw [h0]; gcongr; linarith
      · exact h1.le
    rw [max_eq_right hs, max_eq_left (by linarith), tanh_zero]
    refine ⟨?_, ?_⟩
    · rw [cost, hsum, hm, h0, ← sub_mul, mul_div_mul_right _ _ hk.ne', ht]
    · rw [cost, hm, h1, sub_self, zero_div]
  · have hm : maxLik (anti x) v = exp (-s) * k := by
      refine le_antisymm (maxLik_le fun m => ?_) (h0 ▸ le_maxLik _ _ 0)
      fin_cases m
      · exact h0.le
      · show lik (anti x 1) v ≤ _; rw [h1]; gcongr; linarith
    rw [max_eq_left hs, max_eq_right (by linarith), tanh_zero]
    refine ⟨?_, ?_⟩
    · rw [cost, hm, h0, sub_self, zero_div]
    · rw [cost, hsum, hm, h1, ← sub_mul, mul_div_mul_right _ _ hk.ne', ht']
end

variable {n K : ℕ}

lemma loss_anti {c : Codebooks n K 2} {x : Euc n} (dec : Decoder n K 2) (i : Fin K) (hc : c i = anti x)
    (w : Fin K → Fin 2) (y : Euc n) : loss c dec i w y =
      dec.b y i 1 * tanh (max 0 (-⟪x, y - rest c i w⟫)) + (1 - dec.b y i 1) * tanh (max 0 ⟪x, y - rest c i w⟫) := by
  have h := dec.sum_one y i
  rw [Fin.sum_univ_two] at h
  rw [loss, Fin.sum_univ_two, hc, (cost_anti x _).1, (cost_anti x _).2, ← h]; ring

attribute [local irreducible] ker loss lik

/-- Weighted loss at shift `q` along `x`. -/
noncomputable def slk (c : Codebooks n K 2) (dec : Decoder n K 2) (i : Fin K) (x : Euc n)
    (w : Fin K → Fin 2) (p : Euc n × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (ker (⟪x, p.1 - rest c i w⟫ - p.2) p.2 * loss c dec i w (p.1 - (p.2 / ‖x‖ ^ 2) • x))

lemma slk_eq (c : Codebooks n K 2) (dec : Decoder n K 2) (i : Fin K) (x : Euc n) (w : Fin K → Fin 2) (y : Euc n) (q : ℝ) :
    slk c dec i x w (y, q) = ENNReal.ofReal (ker (⟪x, y - rest c i w⟫ - q) q * loss c dec i w (y - (q / ‖x‖ ^ 2) • x)) := rfl

lemma measurable_slk (c : Codebooks n K 2) (dec : Decoder n K 2) (i : Fin K) (x : Euc n)
    (w : Fin K → Fin 2) : Measurable (slk c dec i x w) := by
  have h1 : Measurable fun p : Euc n × ℝ => (⟪x, p.1 - rest c i w⟫ - p.2, p.2) := by fun_prop
  have h2 : Measurable fun p : Euc n × ℝ => p.1 - (p.2 / ‖x‖ ^ 2) • x := by fun_prop
  have h3 : Measurable fun p : Euc n × ℝ => ker (⟪x, p.1 - rest c i w⟫ - p.2) p.2 := measurable_ker.comp h1
  have h4 : Measurable fun p : Euc n × ℝ => loss c dec i w (p.1 - (p.2 / ‖x‖ ^ 2) • x) :=
    (measurable_loss c dec i w).comp h2
  exact (h3.mul h4).ennreal_ofReal

attribute [local irreducible] slk

/-- The averaged loss of one message vector over all shifts of the output along `x`. -/
noncomputable def shiftLoss (c : Codebooks n K 2) (dec : Decoder n K 2) (i : Fin K) (x : Euc n)
    (w : Fin K → Fin 2) (y : Euc n) : ℝ≥0∞ := ∫⁻ q, slk c dec i x w (y, q)

lemma measurable_section (c : Codebooks n K 2) (dec : Decoder n K 2) (i : Fin K) (x : Euc n)
    (w : Fin K → Fin 2) (y : Euc n) : Measurable fun q => slk c dec i x w (y, q) :=
  (measurable_slk c dec i x w).comp measurable_prodMk_left

lemma measurable_shiftLoss (c : Codebooks n K 2) (dec : Decoder n K 2) (i : Fin K) (x : Euc n)
    (w : Fin K → Fin 2) : Measurable (shiftLoss c dec i x w) :=
  (measurable_slk c dec i x w).lintegral_prod_right'

/-- Two message vectors with different clean values cannot both have small averaged loss. -/
theorem shiftLoss_pair {c : Codebooks n K 2} {x : Euc n} (hx : x ≠ 0) (dec : Decoder n K 2) (i : Fin K)
    (hc : c i = anti x) (w w' : Fin K → Fin 2) (y : Euc n) :
    ENNReal.ofReal (min 1 |⟪x, y - rest c i w⟫ - ⟪x, y - rest c i w'⟫| ^ 2 / 128) ≤
      shiftLoss c dec i x w y + shiftLoss c dec i x w' y := by
  have hx2 : ‖x‖ ^ 2 ≠ 0 := by simpa using hx
  -- the ordered case
  have key : ∀ v v' : Fin K → Fin 2, ⟪x, y - rest c i v⟫ < ⟪x, y - rest c i v'⟫ →
      ENNReal.ofReal (min 1 (⟪x, y - rest c i v'⟫ - ⟪x, y - rest c i v⟫) ^ 2 / 128) ≤
        shiftLoss c dec i x v y + shiftLoss c dec i x v' y := by
    intro v v' hlt
    refine (separation hlt (b := fun q => dec.b (y - (q / ‖x‖ ^ 2) • x) i 1) (fun q => dec.nonneg _ _ _)
      (fun q => dec.le_one _ _ _)).trans (le_of_eq ?_)
    have e : ∀ u q, ⟪x, y - (q / ‖x‖ ^ 2) • x - rest c i u⟫ = ⟪x, y - rest c i u⟫ - q := fun u q => by
      rw [show y - (q / ‖x‖ ^ 2) • x - rest c i u = (y - rest c i u) - (q / ‖x‖ ^ 2) • x by abel,
        inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hx2]
    have hL : ∀ u q, dec.b (y - (q / ‖x‖ ^ 2) • x) i 1 * tanh (max 0 (-(⟪x, y - rest c i u⟫ - q))) +
        (1 - dec.b (y - (q / ‖x‖ ^ 2) • x) i 1) * tanh (max 0 (⟪x, y - rest c i u⟫ - q)) =
        loss c dec i u (y - (q / ‖x‖ ^ 2) • x) := fun u q => by rw [loss_anti dec i hc, e]
    simp_rw [hL]
    unfold shiftLoss
    refine Eq.trans (lintegral_congr fun q => ?_) (lintegral_add_left (measurable_section c dec i x v y) _)
    rw [slk_eq, slk_eq]
    exact ENNReal.ofReal_add (mul_nonneg (ker_nonneg _ _) (loss_nonneg ..)) (mul_nonneg (ker_nonneg _ _) (loss_nonneg ..))
  rcases lt_trichotomy ⟪x, y - rest c i w⟫ ⟪x, y - rest c i w'⟫ with h | h | h
  · rw [abs_of_neg (sub_neg.2 h), neg_sub]; exact key w w' h
  · rw [h]; simp
  · rw [abs_of_pos (sub_pos.2 h), add_comm]; exact key w' w h

/-- Total weight of the shift `q` at clean value `z` for a codeword of energy `e`. -/
noncomputable def wgt (e z q : ℝ) : ℝ≥0∞ := ENNReal.ofReal (ker z q * exp (-(q * z) / e + |q| - q ^ 2 / (2 * e)))

lemma measurable_wgt (e : ℝ) : Measurable fun p : ℝ × ℝ => wgt e p.1 p.2 :=
  (measurable_ker.mul (by fun_prop : Measurable fun p : ℝ × ℝ => exp (-(p.2 * p.1) / e + |p.2| - p.2 ^ 2 / (2 * e)))).ennreal_ofReal

/-- Exponent produced by undoing the shift. -/
lemma shift_exponent {c : Codebooks n K 2} {x : Euc n} (hx : x ≠ 0) (i : Fin K) (hc : c i = anti x)
    (w : Fin K → Fin 2) (q : ℝ) (y : Euc n) :
    ⟪signal c w - y, (q / ‖x‖ ^ 2) • x⟫ - ‖(q / ‖x‖ ^ 2) • x‖ ^ 2 / 2 ≤
      -(q * ⟪x, y - rest c i w⟫) / ‖x‖ ^ 2 + |q| - q ^ 2 / (2 * ‖x‖ ^ 2) := by
  have hx2 : ‖x‖ ^ 2 ≠ 0 := by simpa using hx
  have h1 : signal c w = rest c i w + anti x (w i) := by rw [← hc]; exact signal_eq c i w
  have h2 : ⟪anti x (w i), x⟫ ≤ ‖x‖ ^ 2 ∧ -‖x‖ ^ 2 ≤ ⟪anti x (w i), x⟫ := by
    rcases Fin.exists_fin_two.1 ⟨w i, rfl⟩ with h | h <;> rw [h]
    · show ⟪-x, x⟫ ≤ _ ∧ _ ≤ ⟪-x, x⟫
      rw [inner_neg_left, real_inner_self_eq_norm_sq]; constructor <;> nlinarith [sq_nonneg ‖x‖]
    · show ⟪x, x⟫ ≤ _ ∧ _ ≤ ⟪x, x⟫
      rw [real_inner_self_eq_norm_sq]; constructor <;> nlinarith [sq_nonneg ‖x‖]
  have h3 : ⟪signal c w - y, x⟫ = -⟪x, y - rest c i w⟫ + ⟪anti x (w i), x⟫ := by
    rw [h1, show rest c i w + anti x (w i) - y = -(y - rest c i w) + anti x (w i) by abel, inner_add_left, inner_neg_left, real_inner_comm]
  have h4 : q * ⟪anti x (w i), x⟫ ≤ |q| * ‖x‖ ^ 2 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith [h2.2], h2.1⟩) (abs_nonneg q)
  have h5 : q / ‖x‖ ^ 2 * ⟪anti x (w i), x⟫ ≤ |q| := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; exact h4
  rw [real_inner_smul_right, h3, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_add]
  have h6 : (q / ‖x‖ ^ 2) ^ 2 * ‖x‖ ^ 2 / 2 = q ^ 2 / (2 * ‖x‖ ^ 2) := by field_simp
  have h7 : q / ‖x‖ ^ 2 * -⟪x, y - rest c i w⟫ = -(q * ⟪x, y - rest c i w⟫) / ‖x‖ ^ 2 := by ring
  rw [h6, h7]; linarith

lemma shift_step {c : Codebooks n K 2} {x : Euc n} (hx : x ≠ 0) (dec : Decoder n K 2) (i : Fin K)
    (hc : c i = anti x) (w : Fin K → Fin 2) (q : ℝ) :
    ∫⁻ y, ENNReal.ofReal (lik (signal c w) y) * slk c dec i x w (y, q) ∂stdGaussian (Euc n) ≤
      ∫⁻ y, wgt (‖x‖ ^ 2) ⟪x, y - rest c i w⟫ q * ENNReal.ofReal (lik (signal c w) y * loss c dec i w y) ∂stdGaussian (Euc n) := by
  have hx2 : ‖x‖ ^ 2 ≠ 0 := by simpa using hx
  have hh : Measurable fun y : Euc n => ENNReal.ofReal (ker ⟪x, y - rest c i w⟫ q * loss c dec i w y) := by
    have h0 : Measurable fun y : Euc n => (⟪x, y - rest c i w⟫, q) := by fun_prop
    have h1 : Measurable fun y : Euc n => ker ⟪x, y - rest c i w⟫ q := measurable_ker.comp h0
    exact (h1.mul (measurable_loss c dec i w)).ennreal_ofReal
  have h2 : ∀ y, slk c dec i x w (y, q) = (fun y : Euc n => ENNReal.ofReal (ker ⟪x, y - rest c i w⟫ q * loss c dec i w y))
      (y - (q / ‖x‖ ^ 2) • x) := fun y => by
    have : ⟪x, y - (q / ‖x‖ ^ 2) • x - rest c i w⟫ = ⟪x, y - rest c i w⟫ - q := by
      rw [show y - (q / ‖x‖ ^ 2) • x - rest c i w = (y - rest c i w) - (q / ‖x‖ ^ 2) • x by abel,
        inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hx2]
    rw [slk_eq]; beta_reduce; rw [this]
  rw [lintegral_congr fun y => congrArg _ (h2 y), lintegral_unshift (signal c w) ((q / ‖x‖ ^ 2) • x) hh]
  refine lintegral_mono fun y => ?_
  have hk := ker_nonneg ⟪x, y - rest c i w⟫ q
  have hl := lik_pos (signal c w) y
  have hlo := loss_nonneg c dec i w y
  have he := exp_le_exp.2 (shift_exponent hx i hc w q y)
  beta_reduce
  rw [wgt, ← ENNReal.ofReal_mul (mul_nonneg hl.le (exp_pos _).le), ← ENNReal.ofReal_mul (mul_nonneg hk (exp_pos _).le)]
  refine ENNReal.ofReal_le_ofReal ?_
  have := mul_le_mul_of_nonneg_left he (mul_nonneg hl.le (mul_nonneg hk hlo))
  linarith

attribute [local irreducible] wgt

/-- Averaging over the output turns the shifted loss back into the loss. -/
theorem lintegral_shiftLoss {c : Codebooks n K 2} {x : Euc n} (hx : x ≠ 0) (dec : Decoder n K 2) (i : Fin K)
    (hc : c i = anti x) {C : ℝ} (hC : ∀ z : ℝ, ∫⁻ q, wgt (‖x‖ ^ 2) z q ≤ ENNReal.ofReal C) (w : Fin K → Fin 2) :
    ∫⁻ y, ENNReal.ofReal (lik (signal c w) y) * shiftLoss c dec i x w y ∂stdGaussian (Euc n) ≤
      ENNReal.ofReal C * ∫⁻ y, ENNReal.ofReal (lik (signal c w) y * loss c dec i w y) ∂stdGaussian (Euc n) := by
  have hlm : Measurable fun y => ENNReal.ofReal (lik (signal c w) y) := (continuous_lik _).measurable.ennreal_ofReal
  have hΛ : Measurable fun y => ENNReal.ofReal (lik (signal c w) y * loss c dec i w y) :=
    ((continuous_lik _).measurable.mul (measurable_loss c dec i w)).ennreal_ofReal
  have hW : Measurable fun p : Euc n × ℝ => wgt (‖x‖ ^ 2) ⟪x, p.1 - rest c i w⟫ p.2 := by
    have h0 : Measurable fun p : Euc n × ℝ => (⟪x, p.1 - rest c i w⟫, p.2) := by fun_prop
    exact (measurable_wgt (‖x‖ ^ 2)).comp h0
  have s1 : ∫⁻ y, ENNReal.ofReal (lik (signal c w) y) * shiftLoss c dec i x w y ∂stdGaussian (Euc n) =
      ∫⁻ y, (∫⁻ q, ENNReal.ofReal (lik (signal c w) y) * slk c dec i x w (y, q)) ∂stdGaussian (Euc n) :=
    lintegral_congr fun y => (lintegral_const_mul _ (measurable_section c dec i x w y)).symm
  have s2 := lintegral_lintegral_swap (μ := stdGaussian (Euc n)) (ν := (volume : Measure ℝ))
    (f := fun y q => ENNReal.ofReal (lik (signal c w) y) * slk c dec i x w (y, q))
    ((hlm.comp measurable_fst).mul (measurable_slk c dec i x w)).aemeasurable
  have s3 := lintegral_lintegral_swap (μ := stdGaussian (Euc n)) (ν := (volume : Measure ℝ))
    (f := fun y q => wgt (‖x‖ ^ 2) ⟪x, y - rest c i w⟫ q * ENNReal.ofReal (lik (signal c w) y * loss c dec i w y))
    (hW.mul (hΛ.comp measurable_fst)).aemeasurable
  rw [s1, s2]
  refine (lintegral_mono fun q => shift_step hx dec i hc w q).trans ?_
  rw [← s3, ← lintegral_const_mul _ hΛ]
  refine lintegral_mono fun y => ?_
  have hW1 : Measurable fun q => wgt (‖x‖ ^ 2) ⟪x, y - rest c i w⟫ q :=
    (measurable_wgt (‖x‖ ^ 2)).comp measurable_prodMk_left
  beta_reduce
  rw [lintegral_mul_const _ hW1]
  exact mul_le_mul_left (hC _) _

set_option maxHeartbeats 1000000 in
/-- **Linear per-user bound.** -/
theorem condVar_le_regret {c : Codebooks n K 2} {x : Euc n} (hx : x ≠ 0) (dec : Decoder n K 2) (i : Fin K)
    (hc : c i = anti x) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ z : ℝ, ∫⁻ q, wgt (‖x‖ ^ 2) z q ≤ ENNReal.ofReal C)
    {τ : ℝ → ℝ} {D : ℝ} (hD : 0 ≤ D) (hT : ∀ w, Tame (stat c i x τ w))
    (hτ : ∀ s s', (τ s - τ s') ^ 2 ≤ D * min 1 |s - s'| ^ 2) :
    condVar c (stat c i x τ) ≤ 128 * D * C * regret c dec i := by
  set T := stat c i x τ with hTd
  set γ := stdGaussian (Euc n)
  let N : Euc n → ℝ := fun y => ∑ w, lik (signal c w) y * (T w y - postMean c T y) ^ 2
  have hNt : ∀ w, Integrable (fun y => lik (signal c w) y * (T w y - postMean c T y) ^ 2) γ := fun w =>
    (((hT w).sub (tame_postMean c hT)).pow 2).integrable_lik _
  have hN0 : ∀ y, 0 ≤ N y := fun y => Finset.sum_nonneg fun w _ => mul_nonneg (lik_pos _ _).le (sq_nonneg _)
  -- pointwise
  have hpt : ∀ y, ENNReal.ofReal (N y) ≤ ENNReal.ofReal (128 * D) *
      ∑ w, ENNReal.ofReal (lik (signal c w) y) * shiftLoss c dec i x w y := by
    intro y
    by_cases hfin : ∀ w, shiftLoss c dec i x w y ≠ ∞
    · let g : (Fin K → Fin 2) → ℝ := fun w => (shiftLoss c dec i x w y).toReal
      have hg : ∀ w, shiftLoss c dec i x w y = ENNReal.ofReal (g w) := fun w => (ENNReal.ofReal_toReal (hfin w)).symm
      have hg0 : ∀ w, 0 ≤ g w := fun w => ENNReal.toReal_nonneg
      have hp : ∀ w w', (T w y - T w' y) ^ 2 ≤ 128 * D * (g w + g w') := fun w w' => by
        have h1 := shiftLoss_pair hx dec i hc w w' y
        rw [hg, hg, ← ENNReal.ofReal_add (hg0 _) (hg0 _), ENNReal.ofReal_le_ofReal_iff (add_nonneg (hg0 _) (hg0 _))] at h1
        have h2 := hτ ⟪x, y - rest c i w⟫ ⟪x, y - rest c i w'⟫
        refine h2.trans ?_
        have := mul_le_mul_of_nonneg_left h1 hD
        linarith
      have h3 : N y ≤ 128 * D * ∑ w, lik (signal c w) y * g w := by
        show ∑ w, lik (signal c w) y * (T w y - postMean c T y) ^ 2 ≤ _
        rw [sum_lik_dev_sq]
        have h4 := sum_pairWeight c y g
        have h5 : ∑ w, ∑ w', pairWeight c w w' y * (T w y - T w' y) ^ 2 ≤
            128 * D * ∑ w, ∑ w', pairWeight c w w' y * (g w + g w') := by
          simp_rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun w' _ => ?_
          calc _ ≤ pairWeight c w w' y * (128 * D * (g w + g w')) := mul_le_mul_of_nonneg_left (hp w w') (pairWeight_nonneg ..)
            _ = _ := by ring
        rw [h4] at h5; linarith
      refine (ENNReal.ofReal_le_ofReal h3).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg fun w _ => mul_nonneg (lik_pos _ _).le (hg0 w)]
      congr 1
      exact Finset.sum_congr rfl fun w _ => by rw [ENNReal.ofReal_mul (lik_pos _ _).le, hg w]
    · push Not at hfin
      obtain ⟨w₀, h₀⟩ := hfin
      rcases hD.eq_or_lt with rfl | hD'
      · have hz : ∀ w w', T w y = T w' y := fun w w' => by
          have := hτ ⟪x, y - rest c i w⟫ ⟪x, y - rest c i w'⟫
          rw [zero_mul] at this
          exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _)))
        have : N y = 0 := by
          show ∑ w, lik (signal c w) y * (T w y - postMean c T y) ^ 2 = 0
          rw [sum_lik_dev_sq]; simp [hz _ w₀]
        rw [this]; simp
      · have h1 : ENNReal.ofReal (lik (signal c w₀) y) * shiftLoss c dec i x w₀ y = ∞ := by
          rw [h₀]; exact ENNReal.mul_top (ENNReal.ofReal_pos.2 (lik_pos _ _)).ne'
        have h2 : ∑ w, ENNReal.ofReal (lik (signal c w) y) * shiftLoss c dec i x w y = ∞ :=
          ENNReal.sum_eq_top.2 ⟨w₀, Finset.mem_univ _, h1⟩
        rw [h2, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']; exact le_top
  have hLi : ∀ w, Integrable (fun y => lik (signal c w) y * loss c dec i w y) γ := fun w =>
    integrable_lik_mul _ (measurable_loss c dec i _) (B := 1) fun y => by
      rw [abs_of_nonneg (loss_nonneg ..)]; exact loss_le_one ..
  have hL0 : ∀ w y, 0 ≤ lik (signal c w) y * loss c dec i w y := fun w y => mul_nonneg (lik_pos _ _).le (loss_nonneg ..)
  have hmain : ∫ y, N y ∂γ ≤ 128 * D * C * ∑ w, ∫ y, lik (signal c w) y * loss c dec i w y ∂γ := by
    have hR : 0 ≤ ∑ w, ∫ y, lik (signal c w) y * loss c dec i w y ∂γ :=
      Finset.sum_nonneg fun w _ => integral_nonneg (hL0 w)
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
      ofReal_integral_eq_lintegral_ofReal (integrable_finsetSum _ fun w _ => hNt w) (.of_forall hN0)]
    calc _ ≤ ∫⁻ y, ENNReal.ofReal (128 * D) * ∑ w, ENNReal.ofReal (lik (signal c w) y) * shiftLoss c dec i x w y ∂γ :=
          lintegral_mono hpt
      _ = ENNReal.ofReal (128 * D) * ∑ w, ∫⁻ y, ENNReal.ofReal (lik (signal c w) y) * shiftLoss c dec i x w y ∂γ := by
          have hm : ∀ w, Measurable fun y => ENNReal.ofReal (lik (signal c w) y) * shiftLoss c dec i x w y := fun w =>
            (continuous_lik _).measurable.ennreal_ofReal.mul (measurable_shiftLoss ..)
          rw [lintegral_const_mul _ (Finset.measurable_sum _ fun w _ => hm w), lintegral_finsetSum _ fun w _ => hm w]
      _ ≤ ENNReal.ofReal (128 * D) * ∑ w, ENNReal.ofReal C * ∫⁻ y, ENNReal.ofReal (lik (signal c w) y * loss c dec i w y) ∂γ := by
          gcongr with w _
          exact lintegral_shiftLoss hx dec i hc hC w
      _ = _ := by
          have hS : ENNReal.ofReal (∑ w, ∫ y, lik (signal c w) y * loss c dec i w y ∂γ) =
              ∑ w, ∫⁻ y, ENNReal.ofReal (lik (signal c w) y * loss c dec i w y) ∂γ := by
            rw [ENNReal.ofReal_sum_of_nonneg fun w _ => integral_nonneg (hL0 w)]
            exact Finset.sum_congr rfl fun w _ => ofReal_integral_eq_lintegral_ofReal (hLi w) (.of_forall (hL0 w))
          rw [← Finset.mul_sum, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← hS, ← ENNReal.ofReal_mul (by positivity)]
  unfold condVar regret avg
  rw [← integral_finsetSum _ fun w _ => hNt w, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hmain (by positivity)

end InfoTheory.PaperProofs.UnsourcedRandomAccessTdma
