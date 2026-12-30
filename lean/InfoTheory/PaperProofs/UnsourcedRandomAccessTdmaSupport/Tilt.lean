import InfoTheory.PaperProofs.UnsourcedRandomAccessTdmaSupport.Tame

/-! The tilt identity. A signed combination of the output densities with one codeword removed has
zero sum over the messages, so its correlation with any function of the output vanishes. -/

namespace InfoTheory.PaperProofs.UnsourcedRandomAccessTdma
open MeasureTheory ProbabilityTheory Real InnerProductSpace
open scoped RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

variable {n K M : ℕ} {J : Type} [Fintype J]

/-- The tilted (signed) density: weight `M α(w_j)` on the output density without user `j`. -/
noncomputable def tilt (c : Codebooks n K M) (j : Fin K) (α : Fin M → ℝ) (w : Fin K → Fin M)
    (y : Euc n) : ℝ := M * α (w j) * lik (rest c j w) y

/-- The direction attached to the coefficients `α` in the codebook of user `j`. -/
noncomputable def dir (c : Codebooks n K M) (j : Fin K) (α : Fin M → ℝ) : Euc n :=
  ∑ m, α m • c j m

/-- Zero sum: the tilted density is orthogonal to every function of the output. -/
theorem sum_tilt [NeZero M] (c : Codebooks n K M) (j : Fin K) {α : Fin M → ℝ} (hα : ∑ m, α m = 0)
    (y : Euc n) : avg (fun w => tilt c j α w y) = 0 := by
  rw [avg_resample j]
  simp only [tilt, rest_update, Function.update_self]
  simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hα]
  simp [avg]

lemma tilt_sq_integrand (c : Codebooks n K M) (i j : Fin K) (α β : Fin M → ℝ)
    (w : Fin K → Fin M) (y : Euc n) :
    tilt c i α w y * tilt c j β w y / lik (signal c w) y =
      (M * α (w i)) * (M * β (w j)) * exp ⟪c i (w i), c j (w j)⟫ *
        lik (rest c i w + rest c j w - signal c w) y := by
  have h : lik (rest c i w) y * lik (rest c j w) y / lik (signal c w) y =
      exp ⟪c i (w i), c j (w j)⟫ * lik (rest c i w + rest c j w - signal c w) y := by
    have hi : c i (w i) = signal c w - rest c i w := by rw [signal_eq c i]; abel
    have hj : c j (w j) = signal c w - rest c j w := by rw [signal_eq c j]; abel
    rw [hi, hj]
    simp only [lik, ← exp_add, ← exp_sub]
    congr 1
    simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_sub_left, inner_add_right,
      inner_sub_right]
    rw [real_inner_comm (rest c i w) (rest c j w), real_inner_comm (signal c w) (rest c j w),
      real_inner_comm (signal c w) (rest c i w)]
    ring
  unfold tilt
  rw [show M * α (w i) * lik (rest c i w) y * (M * β (w j) * lik (rest c j w) y) / lik (signal c w) y
    = (M * α (w i)) * (M * β (w j)) * (lik (rest c i w) y * lik (rest c j w) y / lik (signal c w) y) by ring, h]
  ring

/-- Second moments of the tilted densities. -/
theorem integral_tilt_mul (c : Codebooks n K M) (i j : Fin K) (α β : Fin M → ℝ)
    (w : Fin K → Fin M) :
    ∫ y, tilt c i α w y * tilt c j β w y / lik (signal c w) y ∂stdGaussian (Euc n) =
      (M * α (w i)) * (M * β (w j)) * exp ⟪c i (w i), c j (w j)⟫ := by
  simp_rw [tilt_sq_integrand, integral_const_mul, integral_lik, mul_one]

lemma integrable_tilt_mul (c : Codebooks n K M) (i j : Fin K) (α β : Fin M → ℝ)
    (w : Fin K → Fin M) :
    Integrable (fun y => tilt c i α w y * tilt c j β w y / lik (signal c w) y)
      (stdGaussian (Euc n)) := by
  simp_rw [tilt_sq_integrand]
  exact (integrable_lik _).const_mul _

/-- The clean observation of user `i` seen through the direction `f` and a function `τ`. -/
noncomputable def stat (c : Codebooks n K M) (i : Fin K) (f : Euc n) (τ : ℝ → ℝ)
    (w : Fin K → Fin M) (y : Euc n) : ℝ := τ ⟪f, y - rest c i w⟫

/-- Mean of `τ` of a Gaussian linear statistic with offset `t`. -/
noncomputable def smooth (f : Euc n) (τ : ℝ → ℝ) (t : ℝ) : ℝ := ∫ z, τ (⟪f, z⟫ + t) ∂stdGaussian (Euc n)

theorem integral_stat_tilt (c : Codebooks n K M) (i j : Fin K) (f : Euc n) {τ : ℝ → ℝ}
    (hτ : Measurable τ) (β : Fin M → ℝ) (w : Fin K → Fin M) :
    ∫ y, stat c i f τ w y * tilt c j β w y ∂stdGaussian (Euc n) =
      M * β (w j) * smooth f τ (⟪f, c i (w i)⟫ - ⟪f, c j (w j)⟫) := by
  have h := integral_shift' (rest c j w) (g := stat c i f τ w) (by unfold stat; fun_prop)
  unfold tilt
  simp_rw [show ∀ y, stat c i f τ w y * (M * β (w j) * lik (rest c j w) y) =
    M * β (w j) * (lik (rest c j w) y * stat c i f τ w y) from fun y => by ring]
  rw [integral_const_mul, ← h]
  congr 1
  unfold smooth
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  have hr : rest c j w - rest c i w = c i (w i) - c j (w j) := by
    have h1 := signal_eq c i w
    have h2 := signal_eq c j w
    rw [h1] at h2
    rw [sub_eq_sub_iff_add_eq_add, ← h2]; abel
  show τ ⟪f, rest c j w + z - rest c i w⟫ = τ _
  congr 1
  rw [show rest c j w + z - rest c i w = z + (rest c j w - rest c i w) by abel, hr, inner_add_right,
    inner_sub_right]

/-- Same user: the correlation vanishes. -/
theorem avg_stat_tilt_same [NeZero M] (c : Codebooks n K M) (i : Fin K) (f : Euc n) {τ : ℝ → ℝ}
    (hτ : Measurable τ) {β : Fin M → ℝ} (hβ : ∑ m, β m = 0) :
    avg (fun w => ∫ y, stat c i f τ w y * tilt c i β w y ∂stdGaussian (Euc n)) = 0 := by
  simp_rw [integral_stat_tilt c i i f hτ, sub_self]
  rw [avg_resample i]
  simp only [Function.update_self]
  simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hβ]
  simp [avg]

/-- Different users, linear statistic: the correlation is minus the inner product. -/
theorem avg_stat_tilt_ne [NeZero M] (c : Codebooks n K M) {i j : Fin K} (hij : i ≠ j) (f : Euc n)
    {β : Fin M → ℝ} (hβ : ∑ m, β m = 0) :
    avg (fun w => ∫ y, stat c i f id w y * tilt c j β w y ∂stdGaussian (Euc n)) =
      -⟪f, dir c j β⟫ := by
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  have hs : ∀ t, smooth f id t = t := fun t => by
    unfold smooth
    have h1 : ∫ z, ⟪f, z⟫ ∂stdGaussian (Euc n) = 0 := integral_strongDual_stdGaussian (toDual ℝ _ f)
    simp only [id]
    rw [integral_add (Tame.inner f).integrable (integrable_const _), h1]; simp
  simp_rw [integral_stat_tilt c i j f measurable_id, hs]
  rw [avg_resample j, ← avg_const (K := K) (M := M) (-⟪f, dir c j β⟫)]
  congr 1; funext w
  simp only [Function.update_self, Function.update_of_ne hij]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, ← Finset.mul_sum, hβ, dir, inner_sum]
  simp_rw [real_inner_smul_right, mul_assoc]
  rw [← Finset.mul_sum]
  field_simp; ring

/-- Posterior mean of a statistic given the output. -/
noncomputable def postMean (c : Codebooks n K M) (T : (Fin K → Fin M) → Euc n → ℝ) (y : Euc n) : ℝ :=
  (∑ w, lik (signal c w) y * T w y) / ∑ w, lik (signal c w) y

lemma sum_lik_signal_pos [NeZero M] (c : Codebooks n K M) (y : Euc n) :
    0 < ∑ w, lik (signal c w) y := Finset.sum_pos (fun _ _ => lik_pos _ _) Finset.univ_nonempty

lemma tame_postMean [NeZero M] (c : Codebooks n K M) {T : (Fin K → Fin M) → Euc n → ℝ}
    (hT : ∀ w, Tame (T w)) : Tame (postMean c T) := by
  have hl : ∀ w, Measurable fun y => lik (signal c w) y := fun w => (continuous_lik _).measurable
  have habs : Tame fun y => ∑ w, |T w y| := .sum _ fun w _ =>
    ⟨continuous_abs.measurable.comp (hT w).1, by obtain ⟨_, C, k, h⟩ := hT w; exact ⟨C, k, by simpa using h⟩⟩
  refine habs.mono ((Finset.measurable_sum _ fun w _ => (hl w).mul (hT w).1).div
    (Finset.measurable_sum _ fun w _ => hl w)) fun y => ?_
  have hW := sum_lik_signal_pos c y
  rw [postMean, abs_div, abs_of_pos hW, div_le_iff₀ hW]
  calc |∑ w, lik (signal c w) y * T w y| ≤ ∑ w, |T w y| * lik (signal c w) y := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ => ?_)
        rw [abs_mul, abs_of_pos (lik_pos _ _), mul_comm]
    _ ≤ ∑ w, |T w y| * ∑ w, lik (signal c w) y := by
        gcongr with w; exact Finset.single_le_sum (f := fun w => lik (signal c w) y)
          (fun _ _ => (lik_pos _ _).le) (Finset.mem_univ w)
    _ = _ := (Finset.sum_mul _ _ _).symm

/-- Mean conditional variance of a statistic given the output. -/
noncomputable def condVar (c : Codebooks n K M) (T : (Fin K → Fin M) → Euc n → ℝ) : ℝ :=
  avg fun w => ∫ y, lik (signal c w) y * (T w y - postMean c T y) ^ 2 ∂stdGaussian (Euc n)

/-- **Dual bound.** For every matrix `Q`, the correlations between statistics and tilted densities
are controlled by the conditional variances of the statistics. -/
theorem dual_bound [NeZero M] (c : Codebooks n K M) (u : J → Fin K) {β : J → Fin M → ℝ}
    (hβ : ∀ a, ∑ m, β a m = 0) (T : J → (Fin K → Fin M) → Euc n → ℝ) (hT : ∀ a w, Tame (T a w))
    (Q : J → J → ℝ) {s : ℝ} (hs : 0 < s) :
    ∑ a, ∑ b, Q a b * avg (fun w => ∫ y, T a w y * tilt c (u b) (β b) w y ∂stdGaussian (Euc n)) ≤
      s * ∑ a, condVar c (T a) + (1 / s) * ∑ a, avg fun w => ∫ y,
        (∑ b, Q a b * tilt c (u b) (β b) w y) ^ 2 / lik (signal c w) y ∂stdGaussian (Euc n) := by
  set γ := stdGaussian (Euc n)
  have ht : ∀ b w (g : Euc n → ℝ), Tame g → Integrable (fun y => g y * tilt c (u b) (β b) w y) γ := by
    intro b w g hg
    refine ((hg.integrable_lik (rest c (u b) w)).const_mul (M * β b (w (u b)))).congr
      (Filter.Eventually.of_forall fun y => ?_)
    show _ = g y * (_ * _ * _); ring
  have hnull : ∀ a b, avg (fun w => ∫ y, postMean c (T a) y * tilt c (u b) (β b) w y ∂γ) = 0 := by
    intro a b
    unfold avg
    rw [← integral_finsetSum _ fun w _ => ht b w _ (tame_postMean c (hT a)), ← integral_div]
    rw [← integral_zero (Euc n) ℝ (μ := γ)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    have := sum_tilt c (u b) (hβ b) y
    unfold avg at this
    show (∑ w, _) / _ = (0:ℝ)
    rw [← Finset.mul_sum, mul_div_assoc, this, mul_zero]
  have hsqexp : ∀ a w y, (∑ b, Q a b * tilt c (u b) (β b) w y) ^ 2 / lik (signal c w) y =
      ∑ b, ∑ b', Q a b * Q a b' * (tilt c (u b) (β b) w y * tilt c (u b') (β b') w y / lik (signal c w) y) := by
    intro a w y
    rw [sq, Finset.sum_mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun b' _ => by ring
  have hsqint : ∀ a w, Integrable (fun y => (∑ b, Q a b * tilt c (u b) (β b) w y) ^ 2 / lik (signal c w) y) γ := by
    intro a w
    simp_rw [hsqexp]
    exact integrable_finsetSum _ fun b _ => integrable_finsetSum _ fun b' _ =>
      (integrable_tilt_mul c _ _ _ _ w).const_mul _
  have main : ∀ a, ∑ b, Q a b * avg (fun w => ∫ y, T a w y * tilt c (u b) (β b) w y ∂γ) ≤
      s * condVar c (T a) + (1 / s) * avg fun w => ∫ y,
        (∑ b, Q a b * tilt c (u b) (β b) w y) ^ 2 / lik (signal c w) y ∂γ := by
    intro a
    have hD : ∀ w, Tame fun y => T a w y - postMean c (T a) y := fun w =>
      (hT a w).sub (tame_postMean c (hT a))
    have e1 : ∑ b, Q a b * avg (fun w => ∫ y, T a w y * tilt c (u b) (β b) w y ∂γ) =
        avg fun w => ∫ y, (T a w y - postMean c (T a) y) * ∑ b, Q a b * tilt c (u b) (β b) w y ∂γ := by
      have : ∀ b, avg (fun w => ∫ y, T a w y * tilt c (u b) (β b) w y ∂γ) =
          avg fun w => ∫ y, (T a w y - postMean c (T a) y) * tilt c (u b) (β b) w y ∂γ := by
        intro b
        rw [← sub_zero (avg _), ← hnull a b, ← avg_sub]
        congr 1; funext w
        rw [← integral_sub (ht b w _ (hT a w)) (ht b w _ (tame_postMean c (hT a)))]
        exact integral_congr_ae (Filter.Eventually.of_forall fun y => (sub_mul _ _ _).symm)
      simp_rw [this, ← avg_const_mul]
      rw [← avg_sum]
      congr 1; funext w
      simp_rw [← integral_const_mul]
      rw [← integral_finsetSum _ fun b _ => (ht b w _ (hD w)).const_mul _]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      show ∑ b, _ = _ * ∑ b, _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [e1, condVar, ← avg_const_mul, ← avg_const_mul, ← avg_add]
    refine avg_mono fun w => ?_
    have i1 := ((hD w).pow 2).integrable_lik (signal c w)
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (i1.const_mul s) ((hsqint a w).const_mul (1 / s))]
    refine integral_mono ?_ ((i1.const_mul s).add ((hsqint a w).const_mul (1 / s))) fun y => ?_
    · have : (fun y => (T a w y - postMean c (T a) y) * ∑ b, Q a b * tilt c (u b) (β b) w y) =
          fun y => ∑ b, Q a b * ((T a w y - postMean c (T a) y) * tilt c (u b) (β b) w y) := by
        funext y; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
      rw [this]
      exact integrable_finsetSum _ fun b _ => (ht b w _ (hD w)).const_mul _
    · show (T a w y - postMean c (T a) y) * ∑ b, Q a b * tilt c (u b) (β b) w y ≤
        s * (lik (signal c w) y * (T a w y - postMean c (T a) y) ^ 2) +
        1 / s * ((∑ b, Q a b * tilt c (u b) (β b) w y) ^ 2 / lik (signal c w) y)
      have hl := lik_pos (signal c w) y
      generalize T a w y - postMean c (T a) y = p
      generalize ∑ b, Q a b * tilt c (u b) (β b) w y = r
      generalize lik (signal c w) y = L at hl
      have h1 : s * (L * p ^ 2) + 1 / s * (r ^ 2 / L) - p * r =
          ((s * L * p - r / 2) ^ 2 + 3 / 4 * r ^ 2) / (s * L) := by
        field_simp; ring
      have h2 : 0 ≤ ((s * L * p - r / 2) ^ 2 + 3 / 4 * r ^ 2) / (s * L) := by positivity
      linarith
  calc _ ≤ ∑ a, (s * condVar c (T a) + (1 / s) * avg fun w => ∫ y,
        (∑ b, Q a b * tilt c (u b) (β b) w y) ^ 2 / lik (signal c w) y ∂γ) :=
        Finset.sum_le_sum fun a _ => main a
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

/-- Weight of a pair of message vectors under two conditionally independent copies. -/
noncomputable def pairWeight (c : Codebooks n K M) (w w' : Fin K → Fin M) (y : Euc n) : ℝ :=
  lik (signal c w) y * lik (signal c w') y / ∑ v, lik (signal c v) y

/-- Conditional variance as a double sum over two conditionally independent copies. -/
theorem sum_lik_dev_sq [NeZero M] (c : Codebooks n K M) (T : (Fin K → Fin M) → Euc n → ℝ) (y : Euc n) :
    ∑ w, lik (signal c w) y * (T w y - postMean c T y) ^ 2 =
      (∑ w, ∑ w', pairWeight c w w' y * (T w y - T w' y) ^ 2) / 2 := by
  have hW := sum_lik_signal_pos c y
  unfold pairWeight postMean
  set W := ∑ v, lik (signal c v) y with hWd
  set p := fun w => lik (signal c w) y
  set t := fun w => T w y
  set S1 := ∑ w, p w * t w with hS1
  set S2 := ∑ w, p w * t w ^ 2 with hS2
  have lhs : ∑ w, p w * (t w - S1 / W) ^ 2 = S2 - S1 ^ 2 / W := by
    have : ∀ w, p w * (t w - S1 / W) ^ 2 = p w * t w ^ 2 - 2 * (S1 / W) * (p w * t w) + (S1 / W) ^ 2 * p w :=
      fun w => by ring
    simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [← hS1, ← hS2, ← hWd]; field_simp; ring
  have rhs : ∑ w, ∑ w', p w * p w' / W * (t w - t w') ^ 2 = 2 * (S2 - S1 ^ 2 / W) := by
    have : ∀ w w', p w * p w' / W * (t w - t w') ^ 2 =
        (p w * t w ^ 2) * p w' / W - 2 * (p w * t w) * (p w' * t w') / W + p w * (p w' * t w' ^ 2) / W :=
      fun w w' => by ring
    simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum,
      ← Finset.sum_mul, ← Finset.mul_sum]
    rw [← hS1, ← hS2, ← hWd]; field_simp; ring
  show ∑ w, p w * (t w - S1 / W) ^ 2 = (∑ w, ∑ w', p w * p w' / W * (t w - t w') ^ 2) / 2
  rw [lhs, rhs]; ring

lemma pairWeight_nonneg [NeZero M] (c : Codebooks n K M) (w w' y) : 0 ≤ pairWeight c w w' y :=
  div_nonneg (mul_nonneg (lik_pos _ _).le (lik_pos _ _).le) (sum_lik_signal_pos c y).le

/-- Marginals of the pair weight. -/
theorem sum_pairWeight [NeZero M] (c : Codebooks n K M) (y : Euc n) (g : (Fin K → Fin M) → ℝ) :
    ∑ w, ∑ w', pairWeight c w w' y * (g w + g w') = 2 * ∑ w, lik (signal c w) y * g w := by
  have hW := (sum_lik_signal_pos c y).ne'
  unfold pairWeight
  set W := ∑ v, lik (signal c v) y with hWd
  have : ∀ w w', lik (signal c w) y * lik (signal c w') y / W * (g w + g w') =
      (lik (signal c w) y * g w) * lik (signal c w') y / W +
      lik (signal c w) y * (lik (signal c w') y * g w') / W := fun w w' => by ring
  simp_rw [this, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [← hWd]; field_simp; ring

end InfoTheory.PaperProofs.UnsourcedRandomAccessTdma
