import InfoTheory.PaperProofs.UnsourcedRandomAccessTdmaSupport.Sphere

/-! The square is not optimal in three dimensions: lifting its vertices alternately out of the plane
helps. Consequently four optimal points are never coplanar. -/

namespace InfoTheory.PaperProofs.UnsourcedRandomAccessTdma
open MeasureTheory ProbabilityTheory Real InnerProductSpace Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

/-- The standard normal law on the line. -/
noncomputable abbrev g₁ : Measure ℝ := gaussianReal 0 1

lemma std_real : stdGaussian ℝ = g₁ := by
  have h := map_inner_std (F := ℝ) (1:ℝ)
  have e : (fun z : ℝ => ⟪(1:ℝ), z⟫) = id := by funext z; simp
  rwa [e, Measure.map_id, norm_one, one_pow, Real.toNNReal_one] at h

/-- `E exp(a|N| - a²/2)`. -/
noncomputable def fold (a : ℝ) : ℝ := ∫ y, exp (a * |y| - a ^ 2 / 2) ∂g₁

lemma maxLik_anti_real (a y : ℝ) : maxLik (anti a) y = exp (|a * y| - a ^ 2 / 2) := by
  have h0 : lik (anti a 0) y = exp (-(a * y) - a ^ 2 / 2) := by simp [anti, lik, mul_comm]
  have h1 : lik (anti a 1) y = exp (a * y - a ^ 2 / 2) := by simp [anti, lik, mul_comm]
  refine le_antisymm (maxLik_le fun m => ?_) ?_
  · fin_cases m
    · exact h0.trans_le (exp_le_exp.2 (by linarith [neg_abs_le (a * y)]))
    · exact h1.trans_le (exp_le_exp.2 (by linarith [le_abs_self (a * y)]))
  · rcases abs_cases (a * y) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    · rw [← h1]; exact le_maxLik _ _ 1
    · rw [← h0]; exact le_maxLik _ _ 0

lemma fold_eq {a : ℝ} (ha : 0 ≤ a) : fold a = 2 * Phi a := by
  have h := Pc_two (F := ℝ) (anti a)
  have e : ‖anti a 1 - anti a 0‖ / 2 = a := by
    simp only [anti, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs]
    rw [show a - -a = 2 * a by ring, abs_of_nonneg (by linarith)]; ring
  rw [e, Pc, std_real] at h
  rw [← h, fold]
  simp_rw [maxLik_anti_real, abs_mul, abs_of_nonneg ha]
  push_cast; ring

lemma integrable_fold {a : ℝ} (ha : 0 ≤ a) : Integrable (fun y => exp (a * |y| - a ^ 2 / 2)) g₁ := by
  have h := integrable_maxLik (F := ℝ) (anti a)
  rw [std_real] at h
  have e : maxLik (anti a) = fun y => exp (a * |y| - a ^ 2 / 2) := by
    funext y; rw [maxLik_anti_real, abs_mul, abs_of_nonneg ha]
  rwa [e] at h

lemma lintegral_fold {a : ℝ} (ha : 0 ≤ a) : ∫⁻ y, ENNReal.ofReal (exp (a * |y| - a ^ 2 / 2)) ∂g₁ = ENNReal.ofReal (2 * Phi a) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_fold ha) (Eventually.of_forall fun _ => (exp_pos _).le), ← fold_eq ha, fold]

/-- Coordinates in `ℝ³`. -/
lemma map_triple : (g₁.prod (g₁.prod g₁)).map (fun p => (!₂[p.1, p.2.1, p.2.2] : Euc 3)) = stdGaussian (Euc 3) := by
  have hm : Measurable fun p : ℝ × ℝ × ℝ => (!₂[p.1, p.2.1, p.2.2] : Euc 3) := by
    refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_apply, integral_map hm.aemeasurable (by fun_prop), charFun_stdGaussian]
  have e : ∀ p : ℝ × ℝ × ℝ, Complex.exp ((⟪(!₂[p.1, p.2.1, p.2.2] : Euc 3), t⟫ : ℝ) * Complex.I) =
      Complex.exp ((t 0 : ℂ) * p.1 * Complex.I) * (Complex.exp ((t 1 : ℂ) * p.2.1 * Complex.I) * Complex.exp ((t 2 : ℂ) * p.2.2 * Complex.I)) := fun p => by
    rw [← Complex.exp_add, ← Complex.exp_add, PiLp.inner_apply, Fin.sum_univ_three]
    congr 1; simp; ring
  have h1 : ∀ s : ℝ, ∫ x, Complex.exp ((s : ℂ) * x * Complex.I) ∂g₁ = Complex.exp (-(s:ℂ) ^ 2 / 2) := fun s => by
    rw [← charFun_apply_real, charFun_gaussianReal]; congr 1; simp; ring
  simp_rw [e]
  rw [integral_prod_mul (fun x : ℝ => Complex.exp ((t 0 : ℂ) * x * Complex.I))
      (fun q : ℝ × ℝ => Complex.exp ((t 1 : ℂ) * q.1 * Complex.I) * Complex.exp ((t 2 : ℂ) * q.2 * Complex.I)),
    integral_prod_mul (fun x : ℝ => Complex.exp ((t 1 : ℂ) * x * Complex.I)) (fun x : ℝ => Complex.exp ((t 2 : ℂ) * x * Complex.I)),
    h1, h1, h1, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  rw [← Complex.ofReal_pow ‖t‖, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  push_cast; ring

/-- The lifted square `(±b, ±b, ±h)`, the last sign being the product of the others. -/
noncomputable def lift4 (b h : ℝ) (m : Fin 4) : Euc 3 := !₂[b * sgn₁ m, b * sgn₂ m, h * (sgn₁ m * sgn₂ m)]

lemma norm_lift4 (b h : ℝ) (m : Fin 4) : ‖lift4 b h m‖ ^ 2 = 2 * b ^ 2 + h ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  fin_cases m <;> simp [lift4, sgn₁, sgn₂] <;> ring

lemma lik_lift4 (b h : ℝ) (m : Fin 4) (x y t : ℝ) : lik (lift4 b h m) !₂[x, y, t] =
    exp (b * (sgn₁ m * x) + b * (sgn₂ m * y) + h * (sgn₁ m * sgn₂ m * t) - (b ^ 2 + h ^ 2 / 2)) := by
  rw [lik, norm_lift4, PiLp.inner_apply, Fin.sum_univ_three]
  congr 1
  simp [lift4]; ring

/-- Sign of `xy`. -/
noncomputable def sg2 (x y : ℝ) : ℝ := (if 0 ≤ x then 1 else -1) * if 0 ≤ y then 1 else -1

lemma sg2_cases (x y : ℝ) : sg2 x y = 1 ∨ sg2 x y = -1 := by unfold sg2; split_ifs <;> simp

/-- Kernel of the gain from the neighbour across the closer wall. -/
noncomputable def gk (b h u v t : ℝ) : ℝ :=
  exp (b * |u| + b * |v| + h * t - (b ^ 2 + h ^ 2 / 2)) * if |u| < |v| then max 0 (-(2 * b * |u|) - 2 * h * t) else 0

lemma gk_nonneg (b h u v t : ℝ) : 0 ≤ gk b h u v t := by
  unfold gk; split_ifs <;> positivity

lemma measurable_gk (b h : ℝ) : Measurable fun p : ℝ × ℝ × ℝ => gk b h p.1 p.2.1 p.2.2 := by
  unfold gk
  refine Measurable.mul (by fun_prop) (Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) (by fun_prop) measurable_const)

/-- Pointwise lower bound for the lifted square. -/
lemma lift_lower (b h x y t : ℝ) :
    exp (b * |x| + b * |y| + h * (sg2 x y * t) - (b ^ 2 + h ^ 2 / 2)) + gk b h x y (sg2 x y * t) + gk b h y x (sg2 x y * t) ≤
      maxLik (lift4 b h) !₂[x, y, t] := by
  set e := b ^ 2 + h ^ 2 / 2
  set s := sg2 x y with hs
  have key : ∀ (σ₁ σ₂ : ℝ), (σ₁ = 1 ∨ σ₁ = -1) → (σ₂ = 1 ∨ σ₂ = -1) →
      exp (b * (σ₁ * |x|) + b * (σ₂ * |y|) + h * (σ₁ * σ₂ * (s * t)) - e) ≤ maxLik (lift4 b h) !₂[x, y, t] := by
    intro σ₁ σ₂ h1 h2
    obtain ⟨m, hm⟩ : ∃ m : Fin 4, lik (lift4 b h m) !₂[x, y, t] =
        exp (b * (σ₁ * |x|) + b * (σ₂ * |y|) + h * (σ₁ * σ₂ * (s * t)) - e) := by
      have hh : ∀ a b : ℝ, (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) → ∃ m : Fin 4, sgn₁ m = a ∧ sgn₂ m = b := by
        rintro a b (rfl | rfl) (rfl | rfl)
        exacts [⟨0, by simp [sgn₁, sgn₂]⟩, ⟨1, by simp [sgn₁, sgn₂]⟩, ⟨2, by simp [sgn₁, sgn₂]⟩, ⟨3, by simp [sgn₁, sgn₂]⟩]
      obtain ⟨m, m1, m2⟩ := hh (σ₁ * if 0 ≤ x then 1 else -1) (σ₂ * if 0 ≤ y then 1 else -1)
        (by rcases h1 with rfl | rfl <;> split_ifs <;> simp) (by rcases h2 with rfl | rfl <;> split_ifs <;> simp)
      refine ⟨m, ?_⟩
      rw [lik_lift4, m1, m2, hs, sg2]
      have ax : |x| = (if 0 ≤ x then 1 else -1) * x := by
        split_ifs with hx
        · rw [abs_of_nonneg hx, one_mul]
        · rw [abs_of_neg (not_le.1 hx)]; ring
      have ay : |y| = (if 0 ≤ y then 1 else -1) * y := by
        split_ifs with hy
        · rw [abs_of_nonneg hy, one_mul]
        · rw [abs_of_neg (not_le.1 hy)]; ring
      rw [ax, ay]; congr 1; ring
    rw [← hm]; exact le_maxLik _ _ m
  have k0 := key 1 1 (.inl rfl) (.inl rfl)
  have k1 := key (-1) 1 (.inr rfl) (.inl rfl)
  have k2 := key 1 (-1) (.inl rfl) (.inr rfl)
  set X := b * |x| + b * |y| + h * (s * t) - e with hX
  rw [show b * (1 * |x|) + b * (1 * |y|) + h * (1 * 1 * (s * t)) - e = X by rw [hX]; ring] at k0
  rw [show b * (-1 * |x|) + b * (1 * |y|) + h * (-1 * 1 * (s * t)) - e = X + (-(2 * b * |x|) - 2 * h * (s * t)) by rw [hX]; ring, exp_add] at k1
  rw [show b * (1 * |x|) + b * (-1 * |y|) + h * (1 * -1 * (s * t)) - e = X + (-(2 * b * |y|) - 2 * h * (s * t)) by rw [hX]; ring, exp_add] at k2
  have hp := exp_pos X
  have g1 : ∀ r, exp X * exp r ≤ maxLik (lift4 b h) !₂[x, y, t] → exp X + exp X * max 0 r ≤ maxLik (lift4 b h) !₂[x, y, t] := fun r hr => by
    rcases max_cases (0:ℝ) r with ⟨q, _⟩ | ⟨q, _⟩ <;> rw [q]
    · simpa using k0
    · have := mul_le_mul_of_nonneg_left (add_one_le_exp r) hp.le
      linarith
  have e1 : gk b h x y (s * t) = exp X * if |x| < |y| then max 0 (-(2 * b * |x|) - 2 * h * (s * t)) else 0 := rfl
  have e2 : gk b h y x (s * t) = exp X * if |y| < |x| then max 0 (-(2 * b * |y|) - 2 * h * (s * t)) else 0 := by
    rw [gk, hX]; congr 2; ring
  rw [e1, e2]
  rcases lt_trichotomy |x| |y| with c | c | c
  · rw [if_pos c, if_neg c.not_gt]; linarith [g1 _ k1]
  · rw [if_neg c.not_lt, if_neg c.not_gt]; linarith
  · rw [if_neg c.not_gt, if_pos c]; linarith [g1 _ k2]

end InfoTheory.PaperProofs.UnsourcedRandomAccessTdma
