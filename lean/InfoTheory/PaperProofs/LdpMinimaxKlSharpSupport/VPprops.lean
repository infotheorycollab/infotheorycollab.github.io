import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.RRChan

/-!
# Elementary properties of the Poisson profile `V_P`
-/

open scoped BigOperators ENNReal NNReal
open Set Filter Topology MeasureTheory ProbabilityTheory

namespace InfoTheory.PaperProofs.LdpMinimaxKlSharp

lemma lintegral_poi {r : ℝ} (hr : 0 ≤ r) {f : ℕ → ℝ} (hf : ∀ y, 0 ≤ f y) :
    ∫⁻ y, ENNReal.ofReal (f y) ∂(poi r) = ∑' y, ENNReal.ofReal (f y * poiP r y) := by
  rw [lintegral_countable']
  exact tsum_congr fun y => by rw [poi_singleton hr, ENNReal.ofReal_mul (hf y)]

lemma hasSum_poiP {r : ℝ} (hr : 0 ≤ r) : HasSum (poiP r) 1 := by
  have := hasSum_one_poissonMeasure r.toNNReal
  rw [Real.coe_toNNReal r hr] at this
  exact this

/-! ### Monotonicity and finiteness -/

theorem VP_mono {l l' : ℝ} (h0 : 0 ≤ l) (hl : l ≤ l') : VP l ≤ VP l' := by
  refine mmx_le_of_sim (ρ := poi (l' - l)) (T := fun p : ℕ × ℕ => p.1 + p.2) (by fun_prop)
    (fun θ _ => θ.2) fun θ => ?_
  have h1 := poissonMeasure_conv_poissonMeasure (l + θ : ℝ).toNNReal (l' - l).toNNReal
  rw [← Real.toNNReal_add (add_nonneg h0 θ.2) (sub_nonneg.mpr hl)] at h1
  have e : l + (θ : ℝ) + (l' - l) = l' + θ := by ring
  rw [e] at h1
  exact h1.symm

theorem VP_le {lam : ℝ} (hl : 0 ≤ lam) : VP lam ≤ ENNReal.ofReal (1 + lam) := by
  let v : Rule ℕ Unit := ⟨fun y _ => (y:ℝ) + 1, measurable_from_top, fun y _ => by positivity⟩
  refine (mmx_le_risk v).trans (iSup_le fun θ => ?_)
  obtain ⟨h, hh⟩ := θ
  have hh0 : 0 ≤ h := hh
  set r := lam + h with hr
  have hr0 : 0 ≤ r := add_nonneg hl hh0
  have h1 := hasSum_poiP hr0
  -- first moment
  have h2 : HasSum (fun y : ℕ => (y:ℝ) * poiP r y) r := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
    have := h1.mul_left r
    rw [mul_one] at this
    have e : (fun y : ℕ => ((y + 1 : ℕ) : ℝ) * poiP r (y + 1)) = fun y => r * poiP r y := by
      funext y
      unfold poiP
      rw [Nat.factorial_succ, pow_succ]; push_cast; field_simp
    rw [e]; exact this
  -- pointwise domination
  have h3 : ∀ y : ℕ, phi h ((y:ℝ) + 1) * poiP r y ≤ (y:ℝ) * poiP r y + (1 - 2 * h) * poiP r y + h * poiP r (y + 1) := by
    intro y
    have hp := poiP_nonneg hr0 y
    have hy : (0:ℝ) < (y:ℝ) + 1 := by positivity
    have e1 : phi h ((y:ℝ) + 1) ≤ (y:ℝ) + 1 - 2 * h + h ^ 2 / ((y:ℝ) + 1) := by
      refine (phi_le_quad hh0 hy).trans (le_of_eq ?_)
      field_simp; ring
    have e2 : poiP r (y + 1) = r * (poiP r y / ((y:ℝ) + 1)) := by
      unfold poiP; rw [Nat.factorial_succ, pow_succ]; push_cast; field_simp
    have e3 : h ^ 2 / ((y:ℝ) + 1) * poiP r y ≤ h * poiP r (y + 1) := by
      rw [e2]
      have : 0 ≤ poiP r y / ((y:ℝ) + 1) := div_nonneg hp hy.le
      have e4 : h ^ 2 / ((y:ℝ) + 1) * poiP r y = h * (h * (poiP r y / ((y:ℝ) + 1))) := by ring
      rw [e4]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) this) hh0
    calc _ ≤ ((y:ℝ) + 1 - 2 * h + h ^ 2 / ((y:ℝ) + 1)) * poiP r y := mul_le_mul_of_nonneg_right e1 hp
      _ = (y:ℝ) * poiP r y + (1 - 2 * h) * poiP r y + h ^ 2 / ((y:ℝ) + 1) * poiP r y := by ring
      _ ≤ _ := by linarith
  have h4 : HasSum (fun y => poiP r (y + 1)) (1 - poiP r 0) := by
    have := (hasSum_nat_add_iff' 1).mpr h1
    simpa using this
  have h5 := (h2.add (h1.mul_left (1 - 2 * h))).add (h4.mul_left h)
  have e : mRisk (poi r) (fun _ : Unit => h) v.1 = ∑' y : ℕ, ENNReal.ofReal (phi h ((y:ℝ) + 1) * poiP r y) := by
    unfold mRisk
    rw [lintegral_poi hr0 fun y => loss_nonneg (fun _ => hh0) fun i => v.pos y i]
    exact tsum_congr fun y => by simp [loss, v]
  show mRisk (poi r) (fun _ : Unit => h) v.1 ≤ _
  rw [e]
  have hnn : ∀ y : ℕ, 0 ≤ phi h ((y:ℝ) + 1) * poiP r y := fun y =>
    mul_nonneg (phi_nonneg hh0 (by positivity)) (poiP_nonneg hr0 y)
  refine (ENNReal.tsum_le_tsum fun y => ENNReal.ofReal_le_ofReal (h3 y)).trans ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun y => (hnn y).trans (h3 y)) h5.summable, h5.tsum_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  have := mul_nonneg hh0 (poiP_nonneg hr0 0)
  rw [hr]; linarith

lemma VP_ne_top {lam : ℝ} (hl : 0 ≤ lam) : VP lam ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (VP_le hl)

/-! ### The Gamma-prior lower bound `V_P ≥ 1/2` -/

lemma gamma_int (n : ℕ) {β : ℝ} (hβ : 0 < β) :
    IntegrableOn (fun h : ℝ => h ^ n * Real.exp (-β * h)) (Ioi 0) ∧
      ∫ h in Ioi (0:ℝ), h ^ n * Real.exp (-β * h) = n.factorial / β ^ (n + 1) := by
  constructor
  · have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := n) (b := β) (by
      have : (0:ℝ) ≤ n := Nat.cast_nonneg n
      linarith) one_pos hβ
    simpa using this
  · have := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := n + 1) (r := β) (by positivity) hβ
    rw [Real.Gamma_nat_eq_factorial] at this
    have e : ∀ h : ℝ, h ^ ((n:ℝ) + 1 - 1) * Real.exp (-(β * h)) = h ^ n * Real.exp (-β * h) := fun h => by
      rw [add_sub_cancel_right, Real.rpow_natCast, neg_mul]
    simp only [e] at this
    rw [this]
    have e2 : (1 / β) ^ ((n:ℝ) + 1) = 1 / β ^ (n + 1) := by
      rw [← Nat.cast_succ, Real.rpow_natCast, one_div_pow]
    rw [e2]; ring

lemma phi_cubic_lower {h m : ℝ} (hh : 0 < h) (hm : 0 < m) :
    (h - m) ^ 2 / (2 * m) - (h - m) ^ 3 / (6 * m ^ 2) ≤ phi h m := by
  -- `f(u) = u log u - u + 1 - (u-1)²/2 + (u-1)³/6 ≥ 0`
  let f : ℝ → ℝ := fun u => u * Real.log u - u + 1 - (u - 1) ^ 2 / 2 + (u - 1) ^ 3 / 6
  have hder : ∀ u, 0 < u → HasDerivAt f (Real.log u - (u - 1) + (u - 1) ^ 2 / 2) u := by
    intro u hu
    have h1 := ((((Real.hasDerivAt_mul_log hu.ne').sub (hasDerivAt_id u)).add_const 1).sub
      ((((hasDerivAt_id u).sub_const 1).pow 2).div_const 2)).add ((((hasDerivAt_id u).sub_const 1).pow 3).div_const 6)
    refine h1.congr_deriv ?_
    simp; ring
  have hf1 : f 1 = 0 := by simp [f]
  have hg : ∀ u, 0 < u → 0 ≤ f u := by
    -- sign of the derivative through a second monotonicity step
    let g : ℝ → ℝ := fun u => Real.log u - (u - 1) + (u - 1) ^ 2 / 2
    have hgd : ∀ u, 0 < u → HasDerivAt g ((u - 1) ^ 2 / u) u := by
      intro u hu
      have h1 := ((Real.hasDerivAt_log hu.ne').sub ((hasDerivAt_id u).sub_const 1)).add
        ((((hasDerivAt_id u).sub_const 1).pow 2).div_const 2)
      refine h1.congr_deriv ?_
      simp; field_simp; ring
    have hgm : MonotoneOn g (Ioi 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) (fun u hu => (hgd u hu).continuousAt.continuousWithinAt)
        (fun u hu => ?_) fun u hu => ?_
      · rw [interior_Ioi] at hu; exact (hgd u hu).differentiableAt.differentiableWithinAt
      · rw [interior_Ioi] at hu; rw [(hgd u hu).deriv]; exact div_nonneg (sq_nonneg _) (le_of_lt hu)
    have hg1 : g 1 = 0 := by simp [g]
    intro u hu
    rcases le_total 1 u with h1 | h1
    · have hm : MonotoneOn f (Ici 1) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 1)
          (fun x hx => (hder x (one_pos.trans_le hx)).continuousAt.continuousWithinAt) (fun x hx => ?_) fun x hx => ?_
        · rw [interior_Ici] at hx
          exact (hder x (one_pos.trans hx)).differentiableAt.differentiableWithinAt
        · rw [interior_Ici] at hx
          have hx0 : (0:ℝ) < x := one_pos.trans hx
          rw [(hder x hx0).deriv]
          have := hgm (mem_Ioi.mpr one_pos) (mem_Ioi.mpr hx0) (le_of_lt hx)
          rw [hg1] at this; exact this
      have := hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr h1) h1
      rwa [hf1] at this
    · have hm : AntitoneOn f (Ioc 0 1) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 1)
          (fun x hx => (hder x hx.1).continuousAt.continuousWithinAt) (fun x hx => ?_) fun x hx => ?_
        · rw [interior_Ioc] at hx; exact (hder x hx.1).differentiableAt.differentiableWithinAt
        · rw [interior_Ioc] at hx
          rw [(hder x hx.1).deriv]
          have := hgm (mem_Ioi.mpr hx.1) (mem_Ioi.mpr one_pos) hx.2.le
          rw [hg1] at this; exact this
      have := hm ⟨hu, h1⟩ ⟨one_pos, le_rfl⟩ h1
      rwa [hf1] at this
  have h1 := mul_nonneg hm.le (hg (h / m) (div_pos hh hm))
  rw [phi_of_pos hh]
  have e : m * f (h / m) = h * Real.log (h / m) - h + m - ((h - m) ^ 2 / (2 * m) - (h - m) ^ 3 / (6 * m ^ 2)) := by
    simp only [f]; field_simp; ring
  linarith

/-- Posterior-loss integral against `h^N e^{-βh}`. -/
lemma gamma_loss (N : ℕ) {β : ℝ} (hβ : 0 < β) {v : ℝ} (hv : 0 < v) :
    ENNReal.ofReal ((1 / 2 - 1 / (3 * (N + 1))) / β * (N.factorial / β ^ (N + 1))) ≤
      ∫⁻ h in Ioi (0:ℝ), ENNReal.ofReal (h ^ N * Real.exp (-β * h) * phi h v) := by
  set m : ℝ := (N + 1) / β with hm
  have hN : (0:ℝ) < N + 1 := by positivity
  have hm0 : 0 < m := div_pos hN hβ
  let c0 : ℝ := m / 2 + m / 6 + (v - m)
  let c1 : ℝ := -1 - 1 / 2 - (v - m) / m
  let c2 : ℝ := 1 / (2 * m) + 1 / (2 * m)
  let c3 : ℝ := -(1 / (6 * m ^ 2))
  let L : ℝ → ℝ := fun h => c0 * (h ^ N * Real.exp (-β * h)) + c1 * (h ^ (N + 1) * Real.exp (-β * h)) +
    c2 * (h ^ (N + 2) * Real.exp (-β * h)) + c3 * (h ^ (N + 3) * Real.exp (-β * h))
  have i0 := gamma_int N hβ
  have i1 := gamma_int (N + 1) hβ
  have i2 := gamma_int (N + 2) hβ
  have i3 := gamma_int (N + 3) hβ
  have hLi : IntegrableOn L (Ioi 0) :=
    (((i0.1.const_mul c0).add (i1.1.const_mul c1)).add (i2.1.const_mul c2)).add (i3.1.const_mul c3)
  have hLv : ∫ h in Ioi (0:ℝ), L h = (1 / 2 - 1 / (3 * (N + 1))) / β * (N.factorial / β ^ (N + 1)) := by
    have e : ∫ h in Ioi (0:ℝ), L h = c0 * (N.factorial / β ^ (N + 1)) + c1 * ((N + 1).factorial / β ^ (N + 1 + 1)) +
        c2 * ((N + 2).factorial / β ^ (N + 2 + 1)) + c3 * ((N + 3).factorial / β ^ (N + 3 + 1)) := by
      rw [← i0.2, ← i1.2, ← i2.2, ← i3.2, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
        ← integral_const_mul, ← integral_add, ← integral_add, ← integral_add]
      · exact ((i0.1.const_mul c0).add (i1.1.const_mul c1)).add (i2.1.const_mul c2)
      · exact i3.1.const_mul c3
      · exact (i0.1.const_mul c0).add (i1.1.const_mul c1)
      · exact i2.1.const_mul c2
      · exact i0.1.const_mul c0
      · exact i1.1.const_mul c1
    rw [e]
    simp only [c0, c1, c2, c3, hm]
    have f1 : ((N + 1).factorial : ℝ) = (N + 1) * N.factorial := by rw [Nat.factorial_succ]; push_cast; ring
    have f2 : ((N + 2).factorial : ℝ) = (N + 2) * ((N + 1) * N.factorial) := by
      rw [← f1, Nat.factorial_succ (N + 1)]; push_cast; ring
    have f3 : ((N + 3).factorial : ℝ) = (N + 3) * ((N + 2) * ((N + 1) * N.factorial)) := by
      rw [← f2, Nat.factorial_succ (N + 2)]; push_cast; ring
    rw [f1, f2, f3]
    generalize (N.factorial : ℝ) = F
    field_simp
    ring
  rw [← hLv]
  refine (ofReal_integral_le_lintegral hLi).trans (setLIntegral_mono' measurableSet_Ioi fun h hh => ?_)
  refine ENNReal.ofReal_le_ofReal ?_
  have hh0 : 0 < h := hh
  have h1 := phi_cubic_lower hh0 hm0
  have h2 := phi_tangent hh0.le hm0 hv
  have h3 : (h - m) ^ 2 / (2 * m) - (h - m) ^ 3 / (6 * m ^ 2) + (1 - h / m) * (v - m) ≤ phi h v := by linarith
  have hw : 0 ≤ h ^ N * Real.exp (-β * h) := by positivity
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h3 hw)
  simp only [L, c0, c1, c2, c3]
  field_simp
  ring

/-- Bayes bound under the `Gamma(a+1, b)` prior. -/
lemma VP_gamma (a : ℕ) {b : ℝ} (hb : 0 < b) : ENNReal.ofReal ((1 / 2 - 1 / (3 * (a + 1))) / (b + 1)) ≤ VP 0 := by
  refine le_iInf fun v => ?_
  set c := ⨆ θ : Set.Ici (0:ℝ), mRisk (poi (0 + θ)) (fun _ : Unit => (θ : ℝ)) v.1 with hc
  let A : ℝ := b ^ (a + 1) / a.factorial
  have hA : 0 < A := by positivity
  let π : ℝ → ℝ := fun h => A * (h ^ a * Real.exp (-b * h))
  have hπm : Measurable π := by fun_prop
  have hπ0 : ∀ h ∈ Ioi (0:ℝ), 0 ≤ π h := fun h hh => by have : 0 < h := hh; simp only [π]; positivity
  have hπ1 : ∫⁻ h in Ioi (0:ℝ), ENNReal.ofReal (π h) = 1 := by
    have h1 := gamma_int a hb
    rw [← ofReal_integral_eq_lintegral_ofReal (h1.1.const_mul A) ((ae_restrict_iff' measurableSet_Ioi).mpr
      (Eventually.of_forall hπ0)), integral_const_mul, h1.2]
    have : A * (a.factorial / b ^ (a + 1)) = 1 := by simp only [A]; field_simp
    rw [this, ENNReal.ofReal_one]
  have hβ : 0 < b + 1 := by linarith
  let κ : ℝ := (1 / 2 - 1 / (3 * (a + 1))) / (b + 1)
  have hκ0 : 0 ≤ κ := by
    refine div_nonneg ?_ hβ.le
    have : (0:ℝ) ≤ a := Nat.cast_nonneg a
    rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  let G : ℕ → ℝ≥0∞ := fun y => ∫⁻ h in Ioi (0:ℝ), ENNReal.ofReal (π h * poiP h y)
  have hprod : ∀ (y : ℕ) (h : ℝ), π h * poiP h y = A / y.factorial * (h ^ (a + y) * Real.exp (-(b + 1) * h)) := by
    intro y h
    have : Real.exp (-(b + 1) * h) = Real.exp (-b * h) * Real.exp (-h) := by rw [← Real.exp_add]; ring_nf
    simp only [π, poiP]; rw [this, pow_add]; ring
  have hmeasP : ∀ y, Measurable fun h : ℝ => ENNReal.ofReal (π h * poiP h y) := fun y => by
    unfold poiP; fun_prop
  have hGsum : ∑' y, G y = 1 := by
    simp only [G]
    rw [← lintegral_tsum fun y => (hmeasP y).aemeasurable, ← hπ1]
    refine setLIntegral_congr_fun measurableSet_Ioi fun h hh => ?_
    have hh0 : 0 ≤ h := le_of_lt hh
    simp only [ENNReal.ofReal_mul (hπ0 h hh)]
    rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (poiP_nonneg hh0) (hasSum_poiP hh0).summable,
      (hasSum_poiP hh0).tsum_eq, ENNReal.ofReal_one, mul_one]
  have hGy : ∀ y, G y = ENNReal.ofReal (A / y.factorial * ((a + y).factorial / (b + 1) ^ (a + y + 1))) := by
    intro y
    have h1 := gamma_int (a + y) hβ
    simp only [G, hprod]
    rw [← ofReal_integral_eq_lintegral_ofReal (h1.1.const_mul _) ((ae_restrict_iff' measurableSet_Ioi).mpr
      (Eventually.of_forall fun h hh => by have : 0 < h := hh; positivity)), integral_const_mul, h1.2]
  have hkey : ∀ y, ENNReal.ofReal κ * G y ≤ ∫⁻ h in Ioi (0:ℝ), ENNReal.ofReal (π h * (phi h (v.1 y ()) * poiP h y)) := by
    intro y
    have hAy : 0 ≤ A / y.factorial := by positivity
    have h1 := gamma_loss (a + y) hβ (v.pos y ())
    have h2 : ∀ h : ℝ, π h * (phi h (v.1 y ()) * poiP h y) =
        A / y.factorial * (h ^ (a + y) * Real.exp (-(b + 1) * h) * phi h (v.1 y ())) := fun h => by
      calc _ = (π h * poiP h y) * phi h (v.1 y ()) := by ring
        _ = _ := by rw [hprod]; ring
    simp only [h2, ENNReal.ofReal_mul hAy]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hGy, ENNReal.ofReal_mul hAy, mul_left_comm]
    refine mul_le_mul_right (le_trans ?_ h1) _
    rw [← ENNReal.ofReal_mul hκ0]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity))
    refine div_le_div_of_nonneg_right (sub_le_sub_left ?_ _) hβ.le
    refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
    push_cast
    have : (0:ℝ) ≤ y := Nat.cast_nonneg y
    linarith
  calc ENNReal.ofReal κ = ∑' y, ENNReal.ofReal κ * G y := by rw [ENNReal.tsum_mul_left, hGsum, mul_one]
    _ ≤ ∑' y, ∫⁻ h in Ioi (0:ℝ), ENNReal.ofReal (π h * (phi h (v.1 y ()) * poiP h y)) := ENNReal.tsum_le_tsum hkey
    _ = ∫⁻ h in Ioi (0:ℝ), ∑' y, ENNReal.ofReal (π h * (phi h (v.1 y ()) * poiP h y)) := by
        refine (lintegral_tsum fun y => ?_).symm
        have h1 : Measurable fun h : ℝ => phi h (v.1 y ()) := by
          have : (fun h : ℝ => phi h (v.1 y ())) = fun h => if h = 0 then v.1 y () else h * Real.log (h / v.1 y ()) - h + v.1 y () := by
            funext h; unfold phi; rfl
          rw [this]
          exact Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)
        have h2 : Measurable fun h : ℝ => poiP h y := by unfold poiP; fun_prop
        exact (hπm.mul (h1.mul h2)).ennreal_ofReal.aemeasurable
    _ ≤ ∫⁻ h in Ioi (0:ℝ), ENNReal.ofReal (π h) * c := by
        refine setLIntegral_mono' measurableSet_Ioi fun h hh => ?_
        have hh0 : 0 ≤ h := le_of_lt hh
        simp only [ENNReal.ofReal_mul (hπ0 h hh)]
        rw [ENNReal.tsum_mul_left]
        refine mul_le_mul_right ?_ _
        have h1 : mRisk (poi (0 + h)) (fun _ : Unit => h) v.1 ≤ c :=
          le_iSup (fun θ : Set.Ici (0:ℝ) => mRisk (poi (0 + θ)) (fun _ : Unit => (θ : ℝ)) v.1) ⟨h, hh0⟩
        refine le_trans (le_of_eq ?_) h1
        rw [zero_add]; unfold mRisk
        rw [lintegral_poi hh0 fun y => loss_nonneg (fun _ => hh0) fun i => v.pos y i]
        exact tsum_congr fun y => by simp [loss]
    _ = c := by rw [lintegral_mul_const _ hπm.ennreal_ofReal, hπ1, one_mul]

theorem half_le_VP {lam : ℝ} (hl : 0 ≤ lam) : ENNReal.ofReal (1 / 2) ≤ VP lam := by
  refine le_trans ?_ (VP_mono le_rfl hl)
  have h1 : Tendsto (fun a : ℕ => ((1:ℝ) / 2 - 1 / (3 * ((a:ℝ) + 1))) / (1 / ((a:ℝ) + 1) + 1)) atTop (𝓝 (1 / 2)) := by
    have e1 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have e2 : Tendsto (fun a : ℕ => ((1:ℝ) / 2 - 1 / 3 * (1 / ((a:ℝ) + 1))) / (1 / ((a:ℝ) + 1) + 1)) atTop
        (𝓝 ((1 / 2 - 1 / 3 * 0) / (0 + 1))) := ((e1.const_mul (1/3)).const_sub (1/2)).div (e1.add_const 1) (by norm_num)
    have e3 : ((1:ℝ) / 2 - 1 / 3 * 0) / (0 + 1) = 1 / 2 := by norm_num
    rw [e3] at e2
    refine e2.congr fun a => ?_
    have : (1:ℝ) / (3 * ((a:ℝ) + 1)) = 1 / 3 * (1 / ((a:ℝ) + 1)) := by rw [one_div_mul_one_div]
    rw [this]
  exact le_of_tendsto' ((ENNReal.continuous_ofReal.tendsto _).comp h1) fun a => VP_gamma a (by positivity)

lemma half_le_VP_real {lam : ℝ} (hl : 0 ≤ lam) : 1 / 2 ≤ (VP lam).toReal := by
  rw [← ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1 / 2)]
  exact ENNReal.toReal_mono (VP_ne_top hl) (half_le_VP hl)

end InfoTheory.PaperProofs.LdpMinimaxKlSharp
