import InfoTheory.PaperProofs.UnsourcedRandomAccessTdmaSupport.BinaryUser
import InfoTheory.PaperProofs.UnsourcedRandomAccessTdmaSupport.Spectral

/-! Binary payloads: every user beyond the number of dimensions costs a fixed amount of success
probability. -/

namespace InfoTheory.PaperProofs.UnsourcedRandomAccessTdma
open MeasureTheory ProbabilityTheory Real InnerProductSpace Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

variable {n K : ℕ}

/-- Coefficients of the antipodal direction. -/
noncomputable def half : Fin 2 → ℝ := ![-(1 / 2), 1 / 2]
lemma half_sum : ∑ m, half m = 0 := by simp [half]

/-- Gaussian average of a sine. -/
theorem smooth_sin (f : Euc n) (ω t : ℝ) :
    smooth f (fun s => sin (ω * s)) t = exp (-(ω ^ 2 * ‖f‖ ^ 2 / 2)) * sin (ω * t) := by
  have h := charFun_stdGaussian (E := Euc n) (ω • f)
  rw [charFun_apply] at h
  have h1 : ∫ z, Complex.exp ((ω * (⟪f, z⟫ + t) : ℝ) * Complex.I) ∂stdGaussian (Euc n) =
      (exp (-(ω ^ 2 * ‖f‖ ^ 2 / 2)) : ℝ) * Complex.exp ((ω * t : ℝ) * Complex.I) := by
    have e : ∀ z : Euc n, Complex.exp ((ω * (⟪f, z⟫ + t) : ℝ) * Complex.I) =
        Complex.exp (⟪z, ω • f⟫ * Complex.I) * Complex.exp ((ω * t : ℝ) * Complex.I) := fun z => by
      rw [← Complex.exp_add, real_inner_smul_right, real_inner_comm f z]; push_cast; ring_nf
    simp_rw [e]
    rw [integral_mul_const, h]
    congr 1
    have e2 : ((‖ω • f‖ : ℝ) : ℂ) ^ 2 = (ω : ℂ) ^ 2 * (‖f‖ : ℂ) ^ 2 := by
      rw [← Complex.ofReal_pow, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; push_cast; ring
    rw [e2]; push_cast; ring_nf
  have hi : Integrable (fun z : Euc n => Complex.exp ((ω * (⟪f, z⟫ + t) : ℝ) * Complex.I)) (stdGaussian (Euc n)) := by
    refine (integrable_const (1:ℝ)).mono' (by fun_prop) (.of_forall fun z => ?_)
    rw [Complex.norm_exp_ofReal_mul_I]
  have h2 := congrArg Complex.im h1
  have h3 : (∫ z, Complex.exp ((ω * (⟪f, z⟫ + t) : ℝ) * Complex.I) ∂stdGaussian (Euc n)).im =
      ∫ z, sin (ω * (⟪f, z⟫ + t)) ∂stdGaussian (Euc n) := by
    have := integral_im hi
    simp only [RCLike.im_to_complex, Complex.exp_ofReal_mul_I_im] at this
    exact this.symm
  rw [h3, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im] at h2
  exact h2

/-- Correlation of the sine statistic of user `i` with the tilt of another user. -/
theorem avg_sin_tilt {c : Codebooks n K 2} {x : Fin K → Euc n} (hc : ∀ i, c i = anti (x i)) {i j : Fin K}
    (hij : i ≠ j) (ω g : ℝ) :
    avg (fun w => ∫ y, stat c i (x i) (fun s => g * sin (ω * s)) w y * tilt c j half w y ∂stdGaussian (Euc n)) =
      -(g * exp (-(ω ^ 2 * ‖x i‖ ^ 2 / 2)) * cos (ω * ‖x i‖ ^ 2)) * sin (ω * ⟪x i, x j⟫) := by
  have hsm : ∀ t, smooth (x i) (fun s => g * sin (ω * s)) t = g * exp (-(ω ^ 2 * ‖x i‖ ^ 2 / 2)) * sin (ω * t) := fun t => by
    have := smooth_sin (x i) ω t
    unfold smooth at this ⊢
    rw [integral_const_mul, this]; ring
  simp_rw [integral_stat_tilt c i j (x i) (τ := fun s => g * sin (ω * s)) (by fun_prop), hsm]
  rw [avg_resample i, avg_resample j]
  have e0 : ⟪x i, c i 0⟫ = -‖x i‖ ^ 2 ∧ ⟪x i, c i 1⟫ = ‖x i‖ ^ 2 := by
    rw [hc]; exact ⟨by show ⟪x i, -x i⟫ = _; rw [inner_neg_right, real_inner_self_eq_norm_sq], real_inner_self_eq_norm_sq _⟩
  have e1 : ⟪x i, c j 0⟫ = -⟪x i, x j⟫ ∧ ⟪x i, c j 1⟫ = ⟪x i, x j⟫ := by
    rw [hc]; exact ⟨by show ⟪x i, -x j⟫ = _; rw [inner_neg_right], rfl⟩
  have hfin : ∀ w : Fin K → Fin 2, (∑ l, (∑ l', (((2:ℕ):ℝ) * half (Function.update (Function.update w j l) i l' j)) *
      (g * exp (-(ω ^ 2 * ‖x i‖ ^ 2 / 2)) * sin (ω * (⟪x i, c i (Function.update (Function.update w j l) i l' i)⟫ -
        ⟪x i, c j (Function.update (Function.update w j l) i l' j)⟫)))) / ((2:ℕ):ℝ)) / ((2:ℕ):ℝ) =
      -(g * exp (-(ω ^ 2 * ‖x i‖ ^ 2 / 2)) * cos (ω * ‖x i‖ ^ 2)) * sin (ω * ⟪x i, x j⟫) := by
    intro w
    simp only [Function.update_self, Function.update_of_ne hij.symm, Fin.sum_univ_two, e0.1, e0.2, e1.1, e1.2]
    have s1 : sin (ω * (-‖x i‖ ^ 2 - -⟪x i, x j⟫)) = sin (ω * ⟪x i, x j⟫) * cos (ω * ‖x i‖ ^ 2) - cos (ω * ⟪x i, x j⟫) * sin (ω * ‖x i‖ ^ 2) := by
      rw [← sin_sub]; congr 1; ring
    have s2 : sin (ω * (‖x i‖ ^ 2 - -⟪x i, x j⟫)) = sin (ω * ⟪x i, x j⟫) * cos (ω * ‖x i‖ ^ 2) + cos (ω * ⟪x i, x j⟫) * sin (ω * ‖x i‖ ^ 2) := by
      rw [← sin_add]; congr 1; ring
    have s3 : sin (ω * (-‖x i‖ ^ 2 - ⟪x i, x j⟫)) = -(sin (ω * ⟪x i, x j⟫) * cos (ω * ‖x i‖ ^ 2) + cos (ω * ⟪x i, x j⟫) * sin (ω * ‖x i‖ ^ 2)) := by
      rw [← sin_add, ← sin_neg]; congr 1; ring
    have s4 : sin (ω * (‖x i‖ ^ 2 - ⟪x i, x j⟫)) = -(sin (ω * ⟪x i, x j⟫) * cos (ω * ‖x i‖ ^ 2) - cos (ω * ⟪x i, x j⟫) * sin (ω * ‖x i‖ ^ 2)) := by
      rw [← sin_sub, ← sin_neg]; congr 1; ring
    rw [s1, s2, s3, s4]
    simp only [half, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    push_cast; ring
  simp_rw [hfin]
  exact avg_const _

/-- Second moments of the tilts, averaged over the messages. -/
theorem avg_tilt_tilt {c : Codebooks n K 2} {x : Fin K → Euc n} (hc : ∀ i, c i = anti (x i)) (i j : Fin K) :
    avg (fun w => ((2:ℕ):ℝ) * half (w i) * (((2:ℕ):ℝ) * half (w j)) * exp ⟪c i (w i), c j (w j)⟫) =
      if i = j then exp (‖x i‖ ^ 2) else sinh ⟪x i, x j⟫ := by
  have hv : ∀ i j a b, ⟪c i a, c j b⟫ = (2 * half a) * (2 * half b) * ⟪x i, x j⟫ := by
    intro i j a b
    rw [hc, hc]
    fin_cases a <;> fin_cases b <;> simp [anti, half]
  split_ifs with h
  · subst h
    have : ∀ w : Fin K → Fin 2, ((2:ℕ):ℝ) * half (w i) * (((2:ℕ):ℝ) * half (w i)) * exp ⟪c i (w i), c i (w i)⟫ = exp (‖x i‖ ^ 2) := by
      intro w
      rw [hv, real_inner_self_eq_norm_sq]
      rcases Fin.exists_fin_two.1 ⟨w i, rfl⟩ with h | h <;> rw [h] <;> simp [half]
    simp_rw [this]; exact avg_const _
  · rw [avg_resample i, avg_resample j]
    have : ∀ w : Fin K → Fin 2, (∑ l, (∑ l', ((2:ℕ):ℝ) * half (Function.update (Function.update w j l) i l' i) *
        (((2:ℕ):ℝ) * half (Function.update (Function.update w j l) i l' j)) *
        exp ⟪c i (Function.update (Function.update w j l) i l' i), c j (Function.update (Function.update w j l) i l' j)⟫) / ((2:ℕ):ℝ)) / ((2:ℕ):ℝ) =
        sinh ⟪x i, x j⟫ := by
      intro w
      simp only [Function.update_self, Function.update_of_ne (Ne.symm h), Fin.sum_univ_two, hv]
      simp only [half, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [sinh_eq]; norm_num; ring
    simp_rw [this]; exact avg_const _

/-- `|sin s - sin s'|` against the truncated distance. -/
lemma sin_dist (ω g s s' : ℝ) : (g * sin (ω * s) - g * sin (ω * s')) ^ 2 ≤ g ^ 2 * (4 + ω ^ 2) * min 1 |s - s'| ^ 2 := by
  have h1 : |sin (ω * s) - sin (ω * s')| ≤ |ω| * |s - s'| := by
    rw [← abs_mul, mul_sub]
    have := LipschitzWith.dist_le_mul lipschitzWith_sin (ω * s) (ω * s')
    simpa [Real.dist_eq] using this
  have h2 : |sin (ω * s) - sin (ω * s')| ≤ 2 := by
    rw [abs_le]; constructor <;> linarith [neg_one_le_sin (ω * s), sin_le_one (ω * s), neg_one_le_sin (ω * s'), sin_le_one (ω * s')]
  have h3 : (sin (ω * s) - sin (ω * s')) ^ 2 ≤ (4 + ω ^ 2) * min 1 |s - s'| ^ 2 := by
    rw [← sq_abs (sin _ - sin _)]
    rcases le_total 1 |s - s'| with h | h
    · rw [min_eq_left h]
      have : |sin (ω * s) - sin (ω * s')| ^ 2 ≤ 2 ^ 2 := by gcongr
      nlinarith [sq_nonneg ω]
    · rw [min_eq_right h]
      have : |sin (ω * s) - sin (ω * s')| ^ 2 ≤ (|ω| * |s - s'|) ^ 2 := by gcongr
      rw [mul_pow, sq_abs ω] at this
      nlinarith [sq_nonneg |s - s'|]
  rw [← mul_sub, mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left h3 (sq_nonneg g)

/-- Remainder of the sine, with nonnegative majorant. -/
lemma sin_series (ω : ℝ) (hω : ω ≠ 0) (s : ℝ) :
    HasSum (fun m : ℕ => (if m = 0 then 0 else -((-1) ^ m * ω ^ (2 * m) / (2 * m + 1).factorial)) * s ^ (2 * m + 1))
      (s - sin (ω * s) / ω) := by
  have h1 := (Real.hasSum_sin (ω * s)).div_const ω
  have h2 : HasSum (fun m : ℕ => if m = 0 then s else 0) s := by
    simpa using hasSum_ite_eq (0:ℕ) s
  convert h2.sub h1 using 1
  funext m
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp; field_simp; ring
  · rw [if_neg hm.ne', if_neg hm.ne', mul_pow, pow_succ ω]; field_simp; ring

lemma sin_series_abs {ω A : ℝ} (hω : 0 < ω) (hA : 0 < A) (h1 : ω * A ≤ 1) :
    ∃ F, HasSum (fun m : ℕ => |if m = 0 then (0:ℝ) else -((-1) ^ m * ω ^ (2 * m) / (2 * m + 1).factorial)| * A ^ (2 * m)) F ∧
      F ≤ (ω * A) ^ 2 := by
  set u := ω * A with hu
  have hu0 : 0 < u := by positivity
  have h2 := (Real.hasSum_sinh u).div_const u
  have h3 : HasSum (fun m : ℕ => if m = 0 then (1:ℝ) else 0) 1 := by simpa using hasSum_ite_eq (0:ℕ) (1:ℝ)
  refine ⟨sinh u / u - 1, ?_, ?_⟩
  · convert h2.sub h3 using 1
    funext m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [hu0.ne']
    · rw [if_neg hm.ne', if_neg hm.ne', sub_zero, abs_neg, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (pow_pos hω _), Nat.abs_cast, pow_succ u, hu, mul_pow]
      field_simp
  · have hs : sinh u ≤ u + u ^ 3 := by
      have b1 := Real.exp_bound (x := u) (by rw [abs_of_pos hu0]; exact h1) (n := 3) (by norm_num)
      have b2 := Real.exp_bound (x := -u) (by rw [abs_neg, abs_of_pos hu0]; exact h1) (n := 3) (by norm_num)
      rw [abs_neg, abs_of_pos hu0] at b2
      rw [abs_of_pos hu0] at b1
      have c1 := (abs_le.1 b1).2
      have c2 := (abs_le.1 b2).1
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at c1 c2
      norm_num at c1 c2
      have : 0 < u ^ 3 := by positivity
      rw [sinh_eq]; nlinarith
    rw [sub_le_iff_le_add, div_le_iff₀ hu0]; nlinarith

/-- Explicit frequency, amplitude and variance constants. -/
noncomputable def freqC (lo hi : ℝ) : ℝ := min 1 (√(lo / (16 * hi))) / hi
noncomputable def ampC (lo hi : ℝ) : ℝ := 1 / (freqC lo hi * (exp (-(freqC lo hi ^ 2 * hi / 2)) * cos 1))
noncomputable def varC (lo hi : ℝ) : ℝ :=
  min (lo / 4) (1 / 4) / (2 * (2 * ((sinh hi / hi + exp hi / hi + 1) * (2 * hi + 2)) / min (lo / 4) (1 / 4)))

set_option maxHeartbeats 2000000 in
/-- **Total variance grows with the number of excess users.** -/
theorem variance_lower {lo hi : ℝ} (hlo : 0 < lo) (hhi : lo ≤ hi) : ∃ ω > 0, ∃ g₀ > 0, ∃ v > 0,
    (ω = freqC lo hi ∧ g₀ = ampC lo hi ∧ v = varC lo hi) ∧
    ∀ (n K : ℕ) (c : Codebooks n K 2) (x : Fin K → Euc n), (∀ i, c i = anti (x i)) →
      ∀ J : Finset (Fin K), (∀ i ∈ J, lo ≤ ‖x i‖ ^ 2 ∧ ‖x i‖ ^ 2 ≤ hi) →
      ∃ g : Fin K → ℝ, (∀ i ∈ J, |g i| ≤ g₀) ∧
        v * ((J.card : ℝ) - n) ≤ ∑ i ∈ J, condVar c (stat c i (x i) fun s => g i * sin (ω * s)) := by
  have hhi0 : 0 < hi := hlo.trans_le hhi
  -- frequency
  set η : ℝ := min 1 (√(lo / (16 * hi))) with hη
  have hη0 : 0 < η := lt_min one_pos (sqrt_pos.2 (by positivity))
  have hη1 : η ≤ 1 := min_le_left _ _
  have hη2 : η ^ 2 ≤ lo / (16 * hi) := by
    calc η ^ 2 ≤ √(lo / (16 * hi)) ^ 2 := by gcongr; exact min_le_right _ _
      _ = _ := sq_sqrt (by positivity)
  have hη3 : η ^ 2 ≤ 1 / 16 := hη2.trans (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith)
  set ω := η / hi with hω
  have hω0 : 0 < ω := by positivity
  have hωhi : ω * hi = η := by rw [hω]; field_simp
  set k₀ := exp (-(ω ^ 2 * hi / 2)) * cos 1 with hk₀
  have hcos1 : 0 < cos 1 := cos_one_pos
  have hk₀0 : 0 < k₀ := by positivity
  set S := sinh hi / hi + exp hi / hi + 1 with hS
  have hS0 : 0 < S := by have : 0 ≤ sinh hi := sinh_nonneg_iff.2 hhi0.le
                         positivity
  set m := min (lo / 4) (1 / 4) with hm
  have hm0 : 0 < m := by positivity
  set B := S * (2 * hi + 2) with hB
  have hB0 : 0 < B := by positivity
  set s := 2 * B / m with hs
  have hs0 : 0 < s := by positivity
  refine ⟨ω, hω0, 1 / (ω * k₀), by positivity, m / (2 * s), by positivity, ⟨rfl, rfl, rfl⟩, fun n K c x hc J hJ => ?_⟩
  classical
  let κ : Fin K → ℝ := fun i => exp (-(ω ^ 2 * ‖x i‖ ^ 2 / 2)) * cos (ω * ‖x i‖ ^ 2)
  let g : Fin K → ℝ := fun i => 1 / (ω * κ i)
  have hκ : ∀ i ∈ J, k₀ ≤ κ i := fun i hi' => by
    have h1 : ω * ‖x i‖ ^ 2 ≤ 1 := by
      calc _ ≤ ω * hi := mul_le_mul_of_nonneg_left (hJ i hi').2 hω0.le
        _ ≤ 1 := by rw [hωhi]; exact hη1
    have h2 : cos 1 ≤ cos (ω * ‖x i‖ ^ 2) := cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.two_le_pi]) h1
    have h3 : exp (-(ω ^ 2 * hi / 2)) ≤ exp (-(ω ^ 2 * ‖x i‖ ^ 2 / 2)) := by
      gcongr; exact (hJ i hi').2
    exact mul_le_mul h3 h2 hcos1.le (exp_pos _).le
  refine ⟨g, fun i hi' => ?_, ?_⟩
  · have := hκ i hi'
    have h4 : 0 < κ i := hk₀0.trans_le this
    rw [abs_of_pos (by positivity)]
    exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left this hω0.le)
  -- dual matrix
  let x' : J → Euc n := fun a => x a
  obtain ⟨E⟩ := exists_eigenData x'
  have hL : 0 < 2 * hi := by positivity
  let Q := E.Q (2 * hi)
  have hq := E.q_nonneg
  have ht := E.t_nonneg (2 * hi)
  set q := E.q
  set t := E.t (2 * hi)
  have hqn : (J.card : ℝ) - n ≤ q := by
    have := E.count; rw [Fintype.card_coe] at this; exact this
  have hx' : ∀ a, ‖x' a‖ ^ 2 ≤ hi := fun a => (hJ a a.2).2
  let T : J → (Fin K → Fin 2) → Euc n → ℝ := fun a => stat c a (x a) fun s => g a * sin (ω * s)
  have hT : ∀ a w, Tame (T a w) := fun a w =>
    Tame.of_bdd (by simp only [T]; unfold stat; fun_prop) (B := |g a|) fun y => by
      show |g a * sin _| ≤ _
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)
  have hdual := dual_bound c (fun a : J => (a : Fin K)) (β := fun _ => half) (fun _ => half_sum) T hT Q hs0
  have hcorr : ∀ a b : J, avg (fun w => ∫ y, T a w y * tilt c b half w y ∂stdGaussian (Euc n)) =
      -(sin (ω * ⟪x' a, x' b⟫) / ω) + if a = b then sin (ω * ‖x' a‖ ^ 2) / ω else 0 := fun a b => by
    by_cases h : a = b
    · subst h
      rw [if_pos rfl, real_inner_self_eq_norm_sq, neg_add_cancel]
      exact avg_stat_tilt_same c a (x a) (by fun_prop) half_sum
    · rw [if_neg h, add_zero]
      have h1 := avg_sin_tilt hc (i := (a : Fin K)) (j := b) (fun e => h (Subtype.ext e)) ω (g a)
      refine h1.trans ?_
      have h2 : 0 < κ a := hk₀0.trans_le (hκ a a.2)
      have h3 : g a * exp (-(ω ^ 2 * ‖x a‖ ^ 2 / 2)) * cos (ω * ‖x a‖ ^ 2) = 1 / ω := by
        have : g a * exp (-(ω ^ 2 * ‖x a‖ ^ 2 / 2)) * cos (ω * ‖x a‖ ^ 2) = g a * κ a := by simp only [κ]; ring
        rw [this]; simp only [g]; field_simp
      rw [h3]; show -(1 / ω) * sin (ω * ⟪x a, x b⟫) = -(sin (ω * ⟪x a, x b⟫) / ω); ring
  -- lower bound of the correlation
  have hlower : m * (q + t) ≤ ∑ a, ∑ b, Q a b * avg (fun w => ∫ y, T a w y * tilt c b half w y ∂stdGaussian (Euc n)) := by
    obtain ⟨Fs, hFs, hFle⟩ := sin_series_abs hω0 hhi0 (by rw [hωhi]; exact hη1)
    rw [hωhi] at hFle
    have hr := (E.series_bound hL hx' hhi0.le (sin_series ω hω0.ne') hFs).1
    have hg := E.Q_gram hL
    have hd := E.Q_diag hL (d := fun a => sin (ω * ‖x' a‖ ^ 2) / ω) (D := hi) (m := lo * (7 / 8)) (fun a => by
        have a1 := (hJ a a.2).1
        have a2 : 0 < ω * ‖x' a‖ ^ 2 := mul_pos hω0 (hlo.trans_le a1)
        have a3 : ω * ‖x' a‖ ^ 2 ≤ η := by rw [← hωhi]; exact mul_le_mul_of_nonneg_left (hx' a) hω0.le
        have a4 := (sin_gt_sub_cube a2).le
        rw [le_div_iff₀ hω0]
        have a5 : (ω * ‖x' a‖ ^ 2) ^ 2 ≤ 1 / 16 := (pow_le_pow_left₀ a2.le a3 2).trans hη3
        have a6 : (ω * ‖x' a‖ ^ 2) ^ 3 / 4 ≤ ω * ‖x' a‖ ^ 2 / 64 := by nlinarith
        have a7 : lo * ω ≤ ω * ‖x' a‖ ^ 2 := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left a1 hω0.le
        nlinarith) (fun a => by
        rw [div_le_iff₀ hω0]
        have : sin (ω * ‖x' a‖ ^ 2) ≤ ω * ‖x' a‖ ^ 2 := sin_le (by positivity)
        nlinarith [mul_le_mul_of_nonneg_left (hx' a) hω0.le]) hhi0.le
    have e : ∑ a, ∑ b, Q a b * avg (fun w => ∫ y, T a w y * tilt c b half w y ∂stdGaussian (Euc n)) =
        ∑ a, ∑ b, Q a b * (⟪x' a, x' b⟫ - sin (ω * ⟪x' a, x' b⟫) / ω) - ∑ a, ∑ b, Q a b * ⟪x' a, x' b⟫ +
          ∑ a, Q a a * (sin (ω * ‖x' a‖ ^ 2) / ω) := by
      simp_rw [hcorr]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_sub_distrib]
      simp_rw [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      congr 1
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [e]
    have h1 := (abs_le.1 hr).1
    have hQg : ∑ a, ∑ b, Q a b * ⟪x' a, x' b⟫ = -t := hg
    rw [hQg]
    have h2 : Fs * (2 * hi * q + 2 * t) ≤ lo / 8 * q + t / 8 := by
      have h3 : 0 ≤ 2 * hi * q + 2 * t := by positivity
      calc _ ≤ η ^ 2 * (2 * hi * q + 2 * t) := mul_le_mul_of_nonneg_right hFle h3
        _ = (η ^ 2 * (2 * hi)) * q + (η ^ 2 * 2) * t := by ring
        _ ≤ lo / 8 * q + 1 / 8 * t := by
          gcongr
          · calc _ ≤ lo / (16 * hi) * (2 * hi) := by gcongr
              _ = _ := by field_simp; norm_num
          · linarith
        _ = _ := by ring
    have h4 : hi * (t / (2 * hi)) = t / 2 := by field_simp
    rw [h4] at hd
    have h5 : m * q ≤ lo / 4 * q := mul_le_mul_of_nonneg_right (min_le_left _ _) hq
    have h6 : m * t ≤ 1 / 4 * t := mul_le_mul_of_nonneg_right (min_le_right _ _) ht
    have h7 : 0 ≤ lo * q := by positivity
    have h1' : -(Fs * (2 * hi * q + 2 * t)) ≤ ∑ a, ∑ b, Q a b * (⟪x' a, x' b⟫ - sin (ω * ⟪x' a, x' b⟫) / ω) := h1
    have hd' : lo * (7 / 8) * q - t / 2 ≤ ∑ a, Q a a * (sin (ω * ‖x' a‖ ^ 2) / ω) := hd
    linarith
  -- upper bound of the second moment
  have hupper : ∑ a, avg (fun w => ∫ y, (∑ b, Q a b * tilt c b half w y) ^ 2 / lik (signal c w) y ∂stdGaussian (Euc n)) ≤ B * (q + t) := by
    have hexp : ∀ a : J, avg (fun w => ∫ y, (∑ b, Q a b * tilt c b half w y) ^ 2 / lik (signal c w) y ∂stdGaussian (Euc n)) =
        ∑ b, ∑ b', Q a b * Q a b' * if b = b' then exp (‖x' b‖ ^ 2) else sinh ⟪x' b, x' b'⟫ := by
      intro a
      have h1 : ∀ w, ∫ y, (∑ b, Q a b * tilt c b half w y) ^ 2 / lik (signal c w) y ∂stdGaussian (Euc n) =
          ∑ b : J, ∑ b' : J, Q a b * Q a b' * (((2:ℕ):ℝ) * half (w b) * (((2:ℕ):ℝ) * half (w b')) * exp ⟪c b (w b), c b' (w b')⟫) := by
        intro w
        have h2 : ∀ y, (∑ b, Q a b * tilt c b half w y) ^ 2 / lik (signal c w) y =
            ∑ b : J, ∑ b' : J, Q a b * Q a b' * (tilt c b half w y * tilt c b' half w y / lik (signal c w) y) := fun y => by
          rw [sq, Finset.sum_mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun b' _ => by ring
        simp_rw [h2]
        rw [integral_finsetSum _ fun b _ => integrable_finsetSum _ fun b' _ => (integrable_tilt_mul ..).const_mul _]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [integral_finsetSum _ fun b' _ => (integrable_tilt_mul ..).const_mul _]
        refine Finset.sum_congr rfl fun b' _ => ?_
        rw [integral_const_mul, integral_tilt_mul]
      simp_rw [h1]
      rw [avg_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [avg_sum]
      refine Finset.sum_congr rfl fun b' _ => ?_
      rw [avg_const_mul, avg_tilt_tilt hc]
      congr 1
      by_cases h : b = b'
      · subst h; simp; rfl
      · rw [if_neg h, if_neg fun e => h (Subtype.ext e)]
    simp_rw [hexp]
    have hswap : ∑ a, ∑ b, ∑ b', Q a b * Q a b' * (if b = b' then exp (‖x' b‖ ^ 2) else sinh ⟪x' b, x' b'⟫) =
        ∑ b, ∑ b', E.R (2 * hi) b b' * if b = b' then exp (‖x' b‖ ^ 2) else sinh ⟪x' b, x' b'⟫ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b' _ => ?_
      rw [← Finset.sum_mul, E.sum_QQ]
    rw [hswap]
    have hsplit : ∑ b, ∑ b', E.R (2 * hi) b b' * (if b = b' then exp (‖x' b‖ ^ 2) else sinh ⟪x' b, x' b'⟫) =
        ∑ b, ∑ b', E.R (2 * hi) b b' * sinh ⟪x' b, x' b'⟫ + ∑ b, E.R (2 * hi) b b * (exp (‖x' b‖ ^ 2) - sinh (‖x' b‖ ^ 2)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      have : ∀ b', E.R (2 * hi) b b' * (if b = b' then exp (‖x' b‖ ^ 2) else sinh ⟪x' b, x' b'⟫) =
          E.R (2 * hi) b b' * sinh ⟪x' b, x' b'⟫ + if b = b' then E.R (2 * hi) b b * (exp (‖x' b‖ ^ 2) - sinh (‖x' b‖ ^ 2)) else 0 := by
        intro b'
        by_cases h : b = b'
        · subst h; rw [if_pos rfl, if_pos rfl, real_inner_self_eq_norm_sq]; ring
        · rw [if_neg h, if_neg h, add_zero]
      simp_rw [this, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [hsplit]
    have hsh : ∀ s : ℝ, HasSum (fun m : ℕ => 1 / ((2 * m + 1).factorial : ℝ) * s ^ (2 * m + 1)) (sinh s) := fun s => by
      convert Real.hasSum_sinh s using 2; ring
    have hshF : HasSum (fun m : ℕ => |1 / ((2 * m + 1).factorial : ℝ)| * hi ^ (2 * m)) (sinh hi / hi) := by
      convert (Real.hasSum_sinh hi).div_const hi using 2 with m
      rw [abs_of_pos (by positivity), pow_succ]; field_simp
    have h1 := (E.series_bound hL hx' hhi0.le hsh hshF).2 fun m => by positivity
    have h2 := E.R_diag hL (d := fun b => exp (‖x' b‖ ^ 2) - sinh (‖x' b‖ ^ 2)) (D := exp hi) (fun b => by
        have := exp_sub_sinh (‖x' b‖ ^ 2); rw [this]; exact (cosh_pos _).le) (fun b => by
        have a1 : 0 ≤ sinh (‖x' b‖ ^ 2) := sinh_nonneg_iff.2 (sq_nonneg _)
        have a2 := exp_le_exp.2 (hx' b)
        linarith) (exp_pos _).le
    have hsn : 0 ≤ sinh hi / hi := div_nonneg (sinh_nonneg_iff.2 hhi0.le) hhi0.le
    have hen : 0 < exp hi / hi := by positivity
    have e3 : exp hi * (q + t / (2 * hi)) = exp hi / hi * (hi * q + t / 2) := by field_simp
    have h2' : ∑ b, E.R (2 * hi) b b * (exp (‖x' b‖ ^ 2) - sinh (‖x' b‖ ^ 2)) ≤ exp hi / hi * (hi * q + t / 2) := by
      rw [← e3]; exact h2
    have h1' : ∑ b, ∑ b', E.R (2 * hi) b b' * sinh ⟪x' b, x' b'⟫ ≤ sinh hi / hi * (2 * hi * q + 2 * t) := h1
    have e4 : hi * q + t / 2 ≤ 2 * hi * q + 2 * t := by nlinarith [mul_nonneg hhi0.le hq]
    have e5 : 2 * hi * q + 2 * t ≤ (2 * hi + 2) * (q + t) := by nlinarith [mul_nonneg hhi0.le ht]
    have e6 : 0 ≤ (2 * hi + 2) * (q + t) := by positivity
    calc _ ≤ sinh hi / hi * ((2 * hi + 2) * (q + t)) + exp hi / hi * ((2 * hi + 2) * (q + t)) :=
          add_le_add (h1'.trans (mul_le_mul_of_nonneg_left e5 hsn)) (h2'.trans (mul_le_mul_of_nonneg_left (e4.trans e5) hen.le))
      _ ≤ B * (q + t) := by rw [hB, hS]; nlinarith
  have hsum : ∑ a : J, condVar c (T a) = ∑ i ∈ J, condVar c (stat c i (x i) fun s => g i * sin (ω * s)) :=
    Finset.sum_coe_sort J fun i => condVar c (stat c i (x i) fun s => g i * sin (ω * s))
  rw [hsum] at hdual
  have h1 := mul_le_mul_of_nonneg_left hupper (one_div_nonneg.2 hs0.le)
  have h2 : 1 / s * (B * (q + t)) = m / 2 * (q + t) := by rw [hs]; field_simp
  have h3 : m / 2 * (q + t) ≤ s * ∑ i ∈ J, condVar c (stat c i (x i) fun s => g i * sin (ω * s)) := by linarith
  have h4 : m / 2 * ((J.card : ℝ) - n) ≤ m / 2 * (q + t) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h5 : m / (2 * s) * ((J.card : ℝ) - n) = (m / 2 * ((J.card : ℝ) - n)) / s := by field_simp
  rw [h5, div_le_iff₀ hs0, mul_comm _ s]
  exact h4.trans h3

end InfoTheory.PaperProofs.UnsourcedRandomAccessTdma
