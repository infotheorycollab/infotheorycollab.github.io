import InfoTheory.PaperProofs.TwoWayRelayStrictConverseSupport.Params

/-! Monotonicity of the two sides of the master inequality and the design that is strict at every
signal-to-noise ratio. -/

open Real Filter Topology

namespace InfoTheory.PaperProofs.TwoWayRelayStrictConverse

lemma kap_zero (s : ℝ) : kap s 0 = 0 := by simp [kap]

lemma kap_nonneg (s x : ℝ) : 0 ≤ kap s x := Real.sqrt_nonneg _

lemma kap_mono {s : ℝ} (hs : 0 < s) {x y : ℝ} (h : x ≤ y) : kap s x ≤ kap s y := by
  unfold kap
  refine Real.sqrt_le_sqrt ?_
  have : Real.exp (-2 * y) ≤ Real.exp (-2 * x) := Real.exp_le_exp.mpr (by linarith)
  gcongr

lemma continuous_kap (s : ℝ) : Continuous (kap s) := by unfold kap; fun_prop

lemma Cap_mono {x y : ℝ} (h0 : 0 ≤ x) (h : x ≤ y) : Cap x ≤ Cap y := by
  unfold Cap
  have := Real.log_le_log (by linarith : (0 : ℝ) < 1 + x) (by linarith : 1 + x ≤ 1 + y)
  linarith

/-- `G` is nonincreasing. -/
lemma Gf_anti {s : ℝ} (hs : 0 < s) {x y : ℝ} (h : x ≤ y) : Gf s y ≤ Gf s x := by
  unfold Gf
  have := Cap_mono (by have := kap_nonneg s x; positivity : 0 ≤ 2 * s + 2 * kap s x)
    (by have := kap_mono hs h; linarith : 2 * s + 2 * kap s x ≤ 2 * s + 2 * kap s y)
  linarith

lemma sig2_nonneg {θ η : ℝ} (h0 : 0 < θ) (h1 : θ < 1 / 2) (hη : 0 ≤ η) : 0 ≤ sig2 θ η := by
  unfold sig2
  have : Real.log (1 - 2 * θ) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  exact div_nonneg (by linarith) h0.le

lemma Rth_mono {θ η η' : ℝ} (h0 : 0 < θ) (h1 : θ < 1 / 2) (hη : 0 ≤ η) (h : η ≤ η') :
    Rth θ η ≤ Rth θ η' := by
  have k1 : sig2 θ η ≤ sig2 θ η' := by unfold sig2; gcongr
  have k0 := sig2_nonneg h0 h1 hη
  have k2 : √(2 * η) ≤ √(2 * η') := Real.sqrt_le_sqrt (by linarith)
  have k3 : √(2 * η * sig2 θ η) ≤ √(2 * η' * sig2 θ η') := by
    refine Real.sqrt_le_sqrt ?_
    have : 0 ≤ η' := hη.trans h
    gcongr
  unfold Rth; linarith

lemma Rth_zero (θ : ℝ) : Rth θ 0 = 0 := by simp [Rth]

namespace Design

variable (D : Design)

/-- `r` is nondecreasing. -/
lemma r_mono (hD : D.Adm) {s : ℝ} (hs : 0 < s) {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    D.r s x ≤ D.r s y := by
  have hk := kap_mono hs h
  have hu : D.u s x ≤ D.u s y := by unfold u; gcongr
  have hL := D.Lf_pos hs
  have k1 : Real.log (D.u s x * D.Lf s) ≤ Real.log (D.u s y * D.Lf s) :=
    Real.log_le_log (mul_pos (D.u_pos hs) hL) (by gcongr)
  have hv := D.v_pos
  have k2 : D.om ^ 2 * (1 + D.β) ^ 2 * (s + kap s x) / (4 * D.v) ≤
      D.om ^ 2 * (1 + D.β) ^ 2 * (s + kap s y) / (4 * D.v) := by gcongr
  have k3 := Rth_mono hD.hθ0 hD.hθ (by linarith : 0 ≤ 2 * x) (by linarith : 2 * x ≤ 2 * y)
  unfold r; linarith

/-- A strict violation at `x⋆` excludes every deficit up to `x⋆`. -/
theorem lt_of_violation (hD : D.Adm) {s xs : ℝ} (hs : 0 < s)
    (hv : D.r s xs < Gf s xs / (2 * D.K)) {x : ℝ} (hx : 0 ≤ x)
    (hm : Gf s x / (2 * D.K) ≤ D.r s x) : xs < x := by
  by_contra hc
  push Not at hc
  have hK := D.K_pos hD
  have k1 := D.r_mono hD hs hx hc
  have k2 : Gf s xs / (2 * D.K) ≤ Gf s x / (2 * D.K) := by
    have := Gf_anti hs hc; gcongr
  linarith

lemma continuous_Gf {s : ℝ} (hs : 0 < s) : Continuous (Gf s) := by
  unfold Gf Cap
  have hk := continuous_kap s
  have h0 : ∀ x, (1 : ℝ) + (2 * s + 2 * kap s x) ≠ 0 := fun x => by
    have := kap_nonneg s x; positivity
  have h1 : Continuous fun x => Real.log (1 + (2 * s + 2 * kap s x)) :=
    Continuous.log (by fun_prop) h0
  fun_prop

lemma continuous_r {s : ℝ} (hs : 0 < s) : Continuous (D.r s) := by
  have hk := continuous_kap s
  have hu : Continuous (D.u s) := by unfold u; fun_prop
  have h1 : Continuous fun x => Real.log (D.u s x * D.Lf s) :=
    Continuous.log (by fun_prop) fun x => (mul_pos (D.u_pos hs) (D.Lf_pos hs)).ne'
  have h2 : Continuous fun x => Rth D.θ (2 * x) := by unfold Rth sig2; fun_prop
  unfold r
  fun_prop

/-- The design of Theorem 1: `β = 0`, `t = 1+S`, `μ = 1`, `ϑ = 1/4`. -/
noncomputable def simple (s γ : ℝ) : Design := ⟨γ, 0, 1 + s, 1, 1 / 4⟩

lemma simple_adm {s γ : ℝ} (hs : 0 < s) (hγ : 0 < γ) (h : γ ≤ 4 * s / (1 + s)) :
    (simple s γ).Adm where
  hγ := hγ
  hβ := le_rfl
  hβγ := by simp [simple]
  hθ0 := by norm_num [simple]
  hθ := by norm_num [simple]
  ha0 := by
    have := (simple s γ).v_pos
    have hom : 0 < (simple s γ).om := by unfold om simple; positivity
    have : (simple s γ).β = 0 := rfl
    unfold a; rw [this]; positivity
  ha1 := by
    have hv := (simple s γ).v_pos
    have h1 : (simple s γ).v = 1 + (1 + s) ^ 2 * γ := by
      simp only [v, lam, simple]; rw [mul_pow, Real.sq_sqrt hγ.le]
    have h2 : (simple s γ).om = (1 + s) * γ := rfl
    have h3 : (simple s γ).β = 0 := rfl
    unfold a
    rw [div_le_one (Real.sqrt_pos.mpr hv), h1, h2, h3]
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ (by positivity)] at h
    have h4 : 0 ≤ (1 + s) * γ := by positivity
    nlinarith [mul_nonneg h4 (by linarith : 0 ≤ 4 * s - γ * (1 + s))]

/-- The exact value of `u(0) L_f` for the simple design. -/
lemma simple_u {s γ : ℝ} (hs : 0 < s) (hγ : 0 < γ) :
    (simple s γ).u s 0 * (simple s γ).Lf s =
      1 + (1 + s) ^ 2 * (1 + s + s) * γ ^ 3 + (1 + s) ^ 3 * s * γ ^ 4 := by
  obtain ⟨g, hg0, hg⟩ : ∃ g : ℝ, 0 < g ∧ γ = g ^ 2 := ⟨√γ, Real.sqrt_pos.mpr hγ, (Real.sq_sqrt hγ.le).symm⟩
  subst hg
  have hsq : √(g ^ 2) = g := Real.sqrt_sq hg0.le
  simp only [u, Lf, cA, cB, al, lam, om, v, simple, kap_zero, hsq]
  field_simp
  ring

lemma Gf_zero_pos {s : ℝ} (hs : 0 < s) : 0 < Gf s 0 := by
  unfold Gf Cap
  rw [kap_zero, mul_zero, add_zero]
  have h1 : Real.log (1 + 2 * s) < Real.log ((1 + s) ^ 2) :=
    Real.log_lt_log (by positivity) (by nlinarith)
  rw [Real.log_pow] at h1
  push_cast at h1
  linarith

/-- **The master inequality is violated at `x = 0` by a simple design.** -/
theorem exists_violation {s : ℝ} (hs : 0 < s) :
    ∃ (D : Design) (xs : ℝ), D.Adm ∧ 0 < xs ∧ D.r s xs < Gf s xs / (2 * D.K) := by
  have hG := Gf_zero_pos hs
  set b := 1 + s with hb
  have hb0 : 0 < b := by positivity
  set C := b ^ 2 * s / 4 + b ^ 2 * (b + s) / 2 + b ^ 3 * s / 2 with hC
  have hC0 : 0 < C := by positivity
  set γ := min 1 (min (4 * s / b) (Gf s 0 / (8 * C))) with hγd
  have hγ : 0 < γ := lt_min one_pos (lt_min (by positivity) (by positivity))
  have hγ1 : γ ≤ 1 := min_le_left _ _
  have hγ2 : γ ≤ 4 * s / b := (min_le_right _ _).trans (min_le_left _ _)
  have hγ3 : γ * C ≤ Gf s 0 / 8 := by
    have : γ ≤ Gf s 0 / (8 * C) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  set D := simple s γ with hD
  have hadm : D.Adm := simple_adm hs hγ hγ2
  have hv : D.v = 1 + b ^ 2 * γ := by
    simp only [hD, v, lam, simple]; rw [mul_pow, Real.sq_sqrt hγ.le]
  have hom : D.om = b * γ := rfl
  have hβ : D.β = 0 := rfl
  have hK : 1 / (2 * D.K) = γ / (2 * (1 + γ)) := by
    have : D.K = 1 + 1 / γ := by simp [Design.K, Kc, hD, simple]
    rw [this]; field_simp; ring
  have h0 : D.r s 0 < Gf s 0 / (2 * D.K) := by
    have hlog : Real.log (D.u s 0 * D.Lf s) ≤ b ^ 2 * (b + s) * γ ^ 3 + b ^ 3 * s * γ ^ 4 := by
      rw [hD, simple_u hs hγ]
      have := Real.log_le_sub_one_of_pos
        (by positivity : 0 < 1 + (1 + s) ^ 2 * (1 + s + s) * γ ^ 3 + (1 + s) ^ 3 * s * γ ^ 4)
      linarith
    have hmid : D.om ^ 2 * (1 + D.β) ^ 2 * (s + kap s 0) / (4 * D.v) ≤ b ^ 2 * γ ^ 2 * s / 4 := by
      rw [hom, hβ, kap_zero, hv, div_le_div_iff₀ (by positivity) (by norm_num)]
      have : 0 ≤ (b * γ) ^ 2 * s * (b ^ 2 * γ) := by positivity
      nlinarith
    have hr : D.r s 0 ≤ γ * (γ * C) := by
      unfold r
      rw [mul_zero, Rth_zero]
      have e1 : γ ^ 3 ≤ γ ^ 2 := pow_le_pow_of_le_one hγ.le hγ1 (by norm_num)
      have e2 : γ ^ 4 ≤ γ ^ 2 := pow_le_pow_of_le_one hγ.le hγ1 (by norm_num)
      have e3 : b ^ 2 * (b + s) * γ ^ 3 ≤ b ^ 2 * (b + s) * γ ^ 2 := by gcongr
      have e4 : b ^ 3 * s * γ ^ 4 ≤ b ^ 3 * s * γ ^ 2 := by gcongr
      rw [hC]
      nlinarith
    have hl : γ * (Gf s 0 / 4) ≤ Gf s 0 / (2 * D.K) := by
      rw [div_eq_mul_one_div (Gf s 0) (2 * D.K), hK]
      have : γ / 4 ≤ γ / (2 * (1 + γ)) := by gcongr; linarith
      calc γ * (Gf s 0 / 4) = Gf s 0 * (γ / 4) := by ring
        _ ≤ _ := by gcongr
    have : γ * (γ * C) < γ * (Gf s 0 / 4) := by
      apply mul_lt_mul_of_pos_left _ hγ; linarith
    linarith
  have hcont : Continuous fun x => Gf s x / (2 * D.K) - D.r s x :=
    ((continuous_Gf hs).div_const _).sub (D.continuous_r hs)
  have hev : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < Gf s x / (2 * D.K) - D.r s x :=
    hcont.continuousAt.eventually (lt_mem_nhds (by linarith))
  obtain ⟨xs, h1, h2⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  exact ⟨D, xs, hadm, h2, by linarith⟩

end Design

end InfoTheory.PaperProofs.TwoWayRelayStrictConverse
