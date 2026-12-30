import InfoTheory.PaperProofs.TwoWayRelayStrictConverseSupport.System

/-! Entropies of a code, power constraints, and the two uplink cuts. -/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal BigOperators

namespace InfoTheory.PaperProofs.TwoWayRelayStrictConverse

/-- `C(t) = ½ ln(1+t)` in nats. -/
noncomputable def Cap (t : ℝ) : ℝ := 1 / 2 * Real.log (1 + t)

/-- `κ(x) = √(S b (1 - e^{-2x}))` with `b = 1 + S`. -/
noncomputable def kap (s x : ℝ) : ℝ := √(s * ((1 + s) * (1 - Real.exp (-2 * x))))

lemma lz_sub (n : ℕ) {v : ℝ} (hv : 0 < v) : lz n v - lz n 1 = n / 2 * Real.log v := by
  unfold lz
  rw [mul_one, Real.log_mul (by positivity) hv.ne']; ring

namespace Sys

variable {ι κ : Type*} {n : ℕ}
variable [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
  [Fintype κ] [Nonempty κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]

/-- `H(M | H)`: entropy of the message pair given the whole transcript. -/
noncomputable def HM (S : Sys ι κ n) : ℝ := condEnt S.P (fun ω => ω.1) (fun ω => ω.2.1)

/-- `I(M_B; Y_A | M_A)`. -/
noncomputable def IB (S : Sys ι κ n) : ℝ :=
  Real.log (Fintype.card κ) - condEnt S.P (fun ω => ω.1.2) (fun ω => (ω.1.1, ω.2.1.2.1))

/-- `I(M_A; Y_B | M_B)`. -/
noncomputable def IA (S : Sys ι κ n) : ℝ :=
  Real.log (Fintype.card ι) - condEnt S.P (fun ω => ω.1.1) (fun ω => (ω.1.2, ω.2.1.2.2))

/-- The deficit `x = C(S) - min(I(M_A;Y_B|M_B), I(M_B;Y_A|M_A))/n`. -/
noncomputable def deficit (S : Sys ι κ n) (s : ℝ) : ℝ := Cap s - min S.IA S.IB / n

/-- Average power constraints. -/
structure Pow (S : Sys ι κ n) (s : ℝ) : Prop where
  pos : 0 < s
  iA : Integrable (fun ω : Om ι κ n => nsq (S.xA ω.1.1 ω.2.1.2)) S.P
  iB : Integrable (fun ω : Om ι κ n => nsq (S.xB ω.1.2 ω.2.1.2)) S.P
  iR : Integrable (fun ω : Om ι κ n => nsq (S.xR ω.2.1.1)) S.P
  eA : ∫ ω : Om ι κ n, nsq (S.xA ω.1.1 ω.2.1.2) ∂S.P ≤ n * s
  eB : ∫ ω : Om ι κ n, nsq (S.xB ω.1.2 ω.2.1.2) ∂S.P ≤ n * s
  eR : ∫ ω : Om ι κ n, nsq (S.xR ω.2.1.1) ∂S.P ≤ n * s

/-- Input correlation `E⟨X_A, X_B⟩`. -/
noncomputable def rho (S : Sys ι κ n) : ℝ :=
  ∫ ω : Om ι κ n, dot (S.xA ω.1.1 ω.2.1.2) (S.xB ω.1.2 ω.2.1.2) ∂S.P

omit [Nonempty ι] [Nonempty κ] in
@[fun_prop] lemma measurable_XA (S : Sys ι κ n) :
    Measurable fun ω : Om ι κ n => S.xA ω.1.1 ω.2.1.2 :=
  measurable_msg (f := fun m => S.xA m.1) (fun m => S.mA m.1) (by fun_prop)

omit [Nonempty ι] [Nonempty κ] in
@[fun_prop] lemma measurable_XB (S : Sys ι κ n) :
    Measurable fun ω : Om ι κ n => S.xB ω.1.2 ω.2.1.2 :=
  measurable_msg (f := fun m => S.xB m.2) (fun m => S.mB m.2) (by fun_prop)

omit [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ] [DiscreteMeasurableSpace ι]
  [DiscreteMeasurableSpace κ] in
@[fun_prop] lemma measurable_XR (S : Sys ι κ n) :
    Measurable fun ω : Om ι κ n => S.xR ω.2.1.1 := S.mR.comp (by fun_prop)

/-! ### Log-densities along the code -/

lemma log_gd_int (S : Sys ι κ n) {v : ℝ} (hv : 0 < v) {g : Om ι κ n → V n}
    (hi : Integrable (fun ω => nsq (g ω)) S.P) :
    Integrable (fun ω => Real.log (gd v (g ω))) S.P ∧
      ∫ ω, Real.log (gd v (g ω)) ∂S.P = -lz n v - (∫ ω, nsq (g ω) ∂S.P) / (2 * v) := by
  simp only [log_gd hv]
  refine ⟨(integrable_const _).fun_sub (hi.div_const _), ?_⟩
  rw [integral_sub (integrable_const _) (hi.div_const _), integral_div]
  simp

/-- Gibbs' inequality on the transcript. -/
lemma gibbs_tr (S : Sys ι κ n) {X : ι × κ → Tr n → ℝ} (hX : ∀ m, Measurable (X m))
    (h0 : ∀ m o, 0 ≤ X m o) (hpos : ∀ᵐ ω ∂S.P, 0 < X ω.1 ω.2.1)
    (h : ∑ m, wt ι κ * ∫⁻ o, ENNReal.ofReal (X m o * S.F m o) ≤ 1) :
    ∫ ω : Om ι κ n, Real.log (X ω.1 ω.2.1) ∂S.P ≤ 0 := by
  have hm : Measurable fun ω : Om ι κ n => X ω.1 ω.2.1 := measurable_msg hX (by fun_prop)
  refine integral_log_nonpos hm.aestronglyMeasurable hpos ?_
  rw [S.lintegral_P' (h := fun m o => ENNReal.ofReal (X m o)) fun m => (hX m).ennreal_ofReal]
  refine le_trans (le_of_eq ?_) h
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  exact lintegral_congr fun o => (ENNReal.ofReal_mul (h0 m o)).symm

omit [MeasurableSpace ι] [DiscreteMeasurableSpace ι] [MeasurableSpace κ]
  [DiscreteMeasurableSpace κ] in
lemma wt_mul (hc : ℝ) (h : hc = Fintype.card (ι × κ)) : wt ι κ * ENNReal.ofReal hc = 1 := by
  rw [h, wt, ENNReal.ofReal_natCast]
  exact ENNReal.inv_mul_cancel (by simp) (ENNReal.natCast_ne_top _)

lemma sum_post_test {R : ι × κ → Tr n → ℝ} (hR : ∀ m, Measurable (R m)) (h0 : ∀ m o, 0 ≤ R m o)
    (h1 : ∀ o, ∑ m, R m o = 1) {T : Tr n → ℝ} (hT : Measurable T) (hT0 : ∀ o, 0 ≤ T o) :
    ∑ m, wt ι κ * ∫⁻ o, ENNReal.ofReal (R m o * Fintype.card (ι × κ) * T o) =
      ∫⁻ o, ENNReal.ofReal (T o) := by
  have h2 : ∀ m, wt ι κ * ∫⁻ o, ENNReal.ofReal (R m o * Fintype.card (ι × κ) * T o) =
      ∫⁻ o, ENNReal.ofReal (R m o) * ENNReal.ofReal (T o) := by
    intro m
    rw [← lintegral_const_mul _ (by have := hR m; fun_prop)]
    refine lintegral_congr fun o => ?_
    rw [ENNReal.ofReal_mul (mul_nonneg (h0 _ _) (Nat.cast_nonneg _)), ENNReal.ofReal_mul (h0 _ _)]
    have := wt_mul (ι := ι) (κ := κ) _ rfl
    calc _ = (wt ι κ * ENNReal.ofReal (Fintype.card (ι × κ))) *
          (ENNReal.ofReal (R m o) * ENNReal.ofReal (T o)) := by ring
      _ = _ := by rw [this, one_mul]
  simp only [h2]
  rw [← lintegral_finsetSum _ fun m _ => by have := hR m; fun_prop]
  refine lintegral_congr fun o => ?_
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun m _ => h0 m o, h1, ENNReal.ofReal_one,
    one_mul]

/-- Uplink cut: `I(M;H) ≤ (n/2) ln σ² + (E|Y|²/σ² - n)/2` for every `σ² > 0`. -/
theorem mac_cut (S : Sys ι κ n) {v : ℝ} (hv : 0 < v)
    (hY : Integrable (fun ω : Om ι κ n => nsq ω.2.1.1) S.P) :
    Real.log (Fintype.card (ι × κ)) - S.HM ≤
      n / 2 * Real.log v + ((∫ ω : Om ι κ n, nsq ω.2.1.1 ∂S.P) / v - n) / 2 := by
  have hU : Measurable fun ω : Om ι κ n => ω.1 := measurable_fst
  have hO : Measurable fun ω : Om ι κ n => ω.2.1 := by fun_prop
  have hR := isPost_post (μ := S.P) hU hO
  set R := post S.P (fun ω : Om ι κ n => ω.1) (fun ω => ω.2.1) with hRd
  have hN : (0 : ℝ) < Fintype.card (ι × κ) := by exact_mod_cast Fintype.card_pos
  have hgpos : ∀ m (o : Tr n), 0 < gd v o.1 / gd 1 (o.1 - S.s m o.2) := fun m o =>
    div_pos (gd_pos hv _) (gd_pos one_pos _)
  have hms := S.measurable_s
  have key := S.gibbs_tr
    (X := fun m o => R m o * Fintype.card (ι × κ) * (gd v o.1 / gd 1 (o.1 - S.s m o.2)))
    (fun m => by have := hR.meas m; have := hms m; fun_prop)
    (fun m o => mul_nonneg (mul_nonneg (hR.nonneg _ _) hN.le) (hgpos m o).le)
    (by filter_upwards [hR.pos_ae hU hO] with ω h using mul_pos (mul_pos h hN) (hgpos _ _))
    (by
      have h1 : ∀ m o, R m o * Fintype.card (ι × κ) * (gd v o.1 / gd 1 (o.1 - S.s m o.2)) * S.F m o
          = R m o * Fintype.card (ι × κ) * (gd v o.1 * S.G o.1 o.2) := by
        intro m o
        unfold F
        field_simp [(gd_pos one_pos (o.1 - S.s m o.2)).ne']
      simp only [h1]
      rw [sum_post_test hR.meas hR.nonneg hR.sum_one (T := fun o => gd v o.1 * S.G o.1 o.2)
        (by have := S.measurable_G; fun_prop)
        (fun o => mul_nonneg (gd_nonneg hv _) (S.G_pos _ _).le)]
      have := S.lintegral_up (fun _ => 0) measurable_const (fun _ _ _ _ => rfl) hv
      simp only [sub_zero] at this
      rw [this])
  obtain ⟨i1, e1⟩ := S.log_gd_int hv hY
  obtain ⟨iZ, eZ⟩ := S.energy_Z
  obtain ⟨i2, e2⟩ := S.log_gd_int one_pos iZ
  have i3 := hR.integrable_log hU hO
  have hsplit : ∫ ω : Om ι κ n, Real.log (R ω.1 ω.2.1 * Fintype.card (ι × κ) *
        (gd v ω.2.1.1 / gd 1 (ω.2.1.1 - S.s ω.1 ω.2.1.2))) ∂S.P =
      ∫ ω : Om ι κ n, ((Real.log (R ω.1 ω.2.1) + Real.log (Fintype.card (ι × κ))) +
        (Real.log (gd v ω.2.1.1) - Real.log (gd 1 (S.Z ω)))) ∂S.P := by
    refine integral_congr_ae ?_
    filter_upwards [hR.pos_ae hU hO] with ω h
    rw [Real.log_mul (mul_pos h hN).ne' (hgpos _ _).ne', Real.log_mul h.ne' hN.ne',
      Real.log_div (gd_pos hv _).ne' (gd_pos one_pos _).ne']
    rfl
  rw [hsplit, integral_add (i3.fun_add (integrable_const _)) (i1.fun_sub i2),
    integral_add i3 (integrable_const _), integral_sub i1 i2, e1, e2, eZ] at key
  have h4 := lz_sub n hv
  have h5 : S.HM = -∫ ω : Om ι κ n, Real.log (R ω.1 ω.2.1) ∂S.P := rfl
  simp only [integral_const, probReal_univ, one_smul] at key
  rw [h5]
  have h6 : (∫ ω : Om ι κ n, nsq ω.2.1.1 ∂S.P) / (2 * v) =
      (∫ ω : Om ι κ n, nsq ω.2.1.1 ∂S.P) / v / 2 := by rw [mul_comm, div_div]
  rw [h6] at key
  linarith

lemma sum_post_test_right {R : ι → κ × Tr n → ℝ} (hR : ∀ a, Measurable (R a))
    (h0 : ∀ a p, 0 ≤ R a p) (h1 : ∀ p, ∑ a, R a p = 1) {T : κ → Tr n → ℝ}
    (hT : ∀ b, Measurable (T b)) (hT1 : ∀ b, ∫⁻ o, ENNReal.ofReal (T b o) = 1) :
    ∑ m : ι × κ, wt ι κ * ∫⁻ o, ENNReal.ofReal (R m.1 (m.2, o) * Fintype.card ι * T m.2 o) = 1 := by
  have hwt : wt ι κ = (Fintype.card κ : ℝ≥0∞)⁻¹ * (Fintype.card ι : ℝ≥0∞)⁻¹ := by
    rw [wt, Fintype.card_prod, Nat.cast_mul, mul_comm,
      ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _))]
  have hci : (Fintype.card ι : ℝ≥0∞)⁻¹ * ENNReal.ofReal (Fintype.card ι) = 1 := by
    rw [ENNReal.ofReal_natCast]
    exact ENNReal.inv_mul_cancel (by simp) (ENNReal.natCast_ne_top _)
  have h2 : ∀ m : ι × κ, wt ι κ *
      ∫⁻ o, ENNReal.ofReal (R m.1 (m.2, o) * Fintype.card ι * T m.2 o) =
      (Fintype.card κ : ℝ≥0∞)⁻¹ * ∫⁻ o, ENNReal.ofReal (R m.1 (m.2, o)) * ENNReal.ofReal (T m.2 o) := by
    intro m
    have hRm : Measurable fun o => R m.1 (m.2, o) := (hR m.1).comp measurable_prodMk_left
    have := hT m.2
    rw [hwt, mul_assoc, ← lintegral_const_mul _ (by fun_prop)]
    congr 1
    refine lintegral_congr fun o => ?_
    rw [ENNReal.ofReal_mul (mul_nonneg (h0 _ _) (Nat.cast_nonneg _)), ENNReal.ofReal_mul (h0 _ _)]
    calc _ = ((Fintype.card ι : ℝ≥0∞)⁻¹ * ENNReal.ofReal (Fintype.card ι)) *
          (ENNReal.ofReal (R m.1 (m.2, o)) * ENNReal.ofReal (T m.2 o)) := by ring
      _ = _ := by rw [hci, one_mul]
  simp only [h2]
  rw [Fintype.sum_prod_type_right]
  have h3 : ∀ b : κ, ∑ a : ι, (Fintype.card κ : ℝ≥0∞)⁻¹ *
      ∫⁻ o, ENNReal.ofReal (R a (b, o)) * ENNReal.ofReal (T b o) = (Fintype.card κ : ℝ≥0∞)⁻¹ := by
    intro b
    have hRb : ∀ a, Measurable fun o => R a (b, o) := fun a => (hR a).comp measurable_prodMk_left
    have := hT b
    rw [← Finset.mul_sum, ← lintegral_finsetSum _ fun a _ => by have := hRb a; fun_prop]
    have h4 : ∀ o, ∑ a, ENNReal.ofReal (R a (b, o)) * ENNReal.ofReal (T b o) =
        ENNReal.ofReal (T b o) := fun o => by
      rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun a _ => h0 a _, h1,
        ENNReal.ofReal_one, one_mul]
    simp only [h4, hT1, mul_one]
  simp only [h3, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (by simp) (ENNReal.natCast_ne_top _)

omit [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ] [MeasurableSpace ι]
  [DiscreteMeasurableSpace ι] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
/-- Linear combinations of the two inputs are causal. -/
lemma causalD_lin (S : Sys ι κ n) (p q : ℝ) :
    CausalD fun (m : ι × κ) d => p • S.xA m.1 d + q • S.xB m.2 d := by
  intro m i d d' h
  try simp only [Pi.add_apply, Pi.smul_apply, S.cA m.1 i d d' h, S.cB m.2 i d d' h]

omit [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ] [MeasurableSpace ι]
  [DiscreteMeasurableSpace ι] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
lemma measurable_lin (S : Sys ι κ n) (p q : ℝ) (m : ι × κ) :
    Measurable fun d => p • S.xA m.1 d + q • S.xB m.2 d := by
  have := S.mA m.1; have := S.mB m.2; fun_prop

namespace Pow

variable {S : Sys ι κ n} {s : ℝ} (h : S.Pow s)
include h

/-- Energy of a linear combination of the inputs. -/
lemma lin (p q : ℝ) :
    Integrable (fun ω : Om ι κ n => nsq (p • S.xA ω.1.1 ω.2.1.2 + q • S.xB ω.1.2 ω.2.1.2)) S.P ∧
    ∫ ω : Om ι κ n, nsq (p • S.xA ω.1.1 ω.2.1.2 + q • S.xB ω.1.2 ω.2.1.2) ∂S.P ≤
      (p ^ 2 + q ^ 2) * (n * s) + 2 * (p * q) * S.rho := by
  have i1 := integrable_nsq_smul p h.iA
  have i2 := integrable_nsq_smul q h.iB
  refine ⟨integrable_nsq_add (by fun_prop) (by fun_prop) i1 i2, ?_⟩
  rw [integral_nsq_add (by fun_prop) (by fun_prop) i1 i2]
  simp only [nsq_smul, dot_smul_left, dot_smul_right, integral_const_mul]
  have e1 := mul_le_mul_of_nonneg_left h.eA (sq_nonneg p)
  have e2 := mul_le_mul_of_nonneg_left h.eB (sq_nonneg q)
  unfold rho
  nlinarith

lemma abs_rho_le : |S.rho| ≤ n * s := by
  have h1 : |S.rho| ≤ ∫ ω : Om ι κ n,
      (nsq (S.xA ω.1.1 ω.2.1.2) + nsq (S.xB ω.1.2 ω.2.1.2)) / 2 ∂S.P := by
    unfold rho
    refine (abs_integral_le_integral_abs).trans (integral_mono
      (integrable_dot (by fun_prop) (by fun_prop) h.iA h.iB).abs ((h.iA.fun_add h.iB).div_const 2)
      fun ω => abs_dot_le _ _)
  rw [integral_div, integral_add h.iA h.iB] at h1
  have := h.eA; have := h.eB
  linarith

/-- Energy of the relay output. -/
lemma relay : Integrable (fun ω : Om ι κ n => nsq ω.2.1.1) S.P ∧
    ∫ ω : Om ι κ n, nsq ω.2.1.1 ∂S.P ≤ n * (1 + 2 * s) + 2 * S.rho := by
  obtain ⟨i1, e1⟩ := h.lin 1 1
  obtain ⟨i2, e2⟩ := S.energy_signal (X := fun m d => (1 : ℝ) • S.xA m.1 d + (1 : ℝ) • S.xB m.2 d)
    (S.measurable_lin 1 1) (S.causalD_lin 1 1) i1 1 0
  have hY : ∀ ω : Om ι κ n, (1 : ℝ) • S.xA ω.1.1 ω.2.1.2 + (1 : ℝ) • S.xB ω.1.2 ω.2.1.2 +
      (1 : ℝ) • S.Z ω + (0 : ℝ) • ω.2.2.1 = ω.2.1.1 := fun ω => by
    simp [Z, Sys.s]
  simp only [hY] at i2 e2
  refine ⟨i2, ?_⟩
  rw [e2]
  linarith

end Pow

/-- The cut that isolates `M_A` when `M_B` is known, with test mean `(1+a) X_B`. -/
theorem uplink_cut (S : Sys ι κ n) {s : ℝ} (h : S.Pow s) (a : ℝ) {v : ℝ} (hv : 0 < v)
    (hen : (1 + a ^ 2) * (n * s) - 2 * a * S.rho ≤ n * (v - 1)) :
    Real.log (Fintype.card ι) - condEnt S.P (fun ω => ω.1.1) (fun ω => (ω.1.2, ω.2.1)) ≤
      n / 2 * Real.log v := by
  have hU : Measurable fun ω : Om ι κ n => ω.1.1 := by fun_prop
  have hO : Measurable fun ω : Om ι κ n => (ω.1.2, ω.2.1) := by fun_prop
  have hR := isPost_post (μ := S.P) hU hO
  set R := post S.P (fun ω : Om ι κ n => ω.1.1) (fun ω => (ω.1.2, ω.2.1)) with hRd
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hgpos : ∀ (m : ι × κ) (o : Tr n), 0 < gd v (o.1 - (1 + a) • S.xB m.2 o.2) /
      gd 1 (o.1 - S.s m o.2) := fun m o => div_pos (gd_pos hv _) (gd_pos one_pos _)
  have hms := S.measurable_s
  have hmB := S.mB
  have key := S.gibbs_tr
    (X := fun m o => R m.1 (m.2, o) * Fintype.card ι *
      (gd v (o.1 - (1 + a) • S.xB m.2 o.2) / gd 1 (o.1 - S.s m o.2)))
    (fun m => by
      have h1 : Measurable fun o => R m.1 (m.2, o) := (hR.meas m.1).comp measurable_prodMk_left
      have h2 := hms m; have h3 := hmB m.2
      exact (h1.mul_const _).mul (by fun_prop))
    (fun m o => mul_nonneg (mul_nonneg (hR.nonneg _ _) hN.le) (hgpos m o).le)
    (by filter_upwards [hR.pos_ae hU hO] with ω h using mul_pos (mul_pos h hN) (hgpos _ _))
    (by
      have h1 : ∀ (m : ι × κ) o, R m.1 (m.2, o) * Fintype.card ι *
          (gd v (o.1 - (1 + a) • S.xB m.2 o.2) / gd 1 (o.1 - S.s m o.2)) * S.F m o
          = R m.1 (m.2, o) * Fintype.card ι * (gd v (o.1 - (1 + a) • S.xB m.2 o.2) * S.G o.1 o.2) := by
        intro m o
        unfold F
        field_simp [(gd_pos one_pos (o.1 - S.s m o.2)).ne']
      simp only [h1]
      rw [sum_post_test_right hR.meas hR.nonneg hR.sum_one
        (T := fun b o => gd v (o.1 - (1 + a) • S.xB b o.2) * S.G o.1 o.2)
        (fun b => by have := S.measurable_G; have := hmB b; fun_prop)
        (fun b => S.lintegral_up (fun d => (1 + a) • S.xB b d) ((hmB b).fun_const_smul _)
          (fun i d d' hd => by simp [S.cB b i d d' hd]) hv)])
  -- energies
  obtain ⟨i1, e1⟩ := h.lin 1 (-a)
  obtain ⟨iW, eW⟩ := S.energy_signal
    (X := fun m d => (1 : ℝ) • S.xA m.1 d + (-a) • S.xB m.2 d)
    (S.measurable_lin 1 (-a)) (S.causalD_lin 1 (-a)) i1 1 0
  have hY : ∀ ω : Om ι κ n, (1 : ℝ) • S.xA ω.1.1 ω.2.1.2 + (-a) • S.xB ω.1.2 ω.2.1.2 +
      (1 : ℝ) • S.Z ω + (0 : ℝ) • ω.2.2.1 = ω.2.1.1 - (1 + a) • S.xB ω.1.2 ω.2.1.2 := fun ω => by
    simp only [Z, Sys.s, one_smul, zero_smul, add_zero, add_smul, neg_smul]; abel
  simp only [hY] at iW eW
  obtain ⟨j1, f1⟩ := S.log_gd_int hv iW
  obtain ⟨iZ, eZ⟩ := S.energy_Z
  obtain ⟨j2, f2⟩ := S.log_gd_int one_pos iZ
  have i3 := hR.integrable_log hU hO
  have hsplit : ∫ ω : Om ι κ n, Real.log (R ω.1.1 (ω.1.2, ω.2.1) * Fintype.card ι *
        (gd v (ω.2.1.1 - (1 + a) • S.xB ω.1.2 ω.2.1.2) /
          gd 1 (ω.2.1.1 - S.s ω.1 ω.2.1.2))) ∂S.P =
      ∫ ω : Om ι κ n, ((Real.log (R ω.1.1 (ω.1.2, ω.2.1)) + Real.log (Fintype.card ι)) +
        (Real.log (gd v (ω.2.1.1 - (1 + a) • S.xB ω.1.2 ω.2.1.2)) - Real.log (gd 1 (S.Z ω)))) ∂S.P := by
    refine integral_congr_ae ?_
    filter_upwards [hR.pos_ae hU hO] with ω h
    rw [Real.log_mul (mul_pos h hN).ne' (hgpos _ _).ne', Real.log_mul h.ne' hN.ne',
      Real.log_div (gd_pos hv _).ne' (gd_pos one_pos _).ne']
    rfl
  rw [hsplit, integral_add (i3.fun_add (integrable_const _)) (j1.fun_sub j2),
    integral_add i3 (integrable_const _), integral_sub j1 j2, f1, f2, eZ] at key
  have h4 := lz_sub n hv
  have h5 : condEnt S.P (fun ω : Om ι κ n => ω.1.1) (fun ω => (ω.1.2, ω.2.1)) =
    -∫ ω : Om ι κ n, Real.log (R ω.1.1 (ω.1.2, ω.2.1)) ∂S.P := rfl
  simp only [integral_const, probReal_univ, one_smul] at key
  rw [h5]
  have h7 : ∫ ω : Om ι κ n, nsq (ω.2.1.1 - (1 + a) • S.xB ω.1.2 ω.2.1.2) ∂S.P ≤ n * v := by
    rw [eW]; nlinarith
  have h8 : (∫ ω : Om ι κ n, nsq (ω.2.1.1 - (1 + a) • S.xB ω.1.2 ω.2.1.2) ∂S.P) / (2 * v) ≤
      n / 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  linarith

lemma IA_le (S : Sys ι κ n) :
    S.IA ≤ Real.log (Fintype.card ι) -
      condEnt S.P (fun ω => ω.1.1) (fun ω => (ω.1.2, ω.2.1)) := by
  unfold IA
  have h := condEnt_le_comp (μ := S.P) (U := fun ω : Om ι κ n => ω.1.1)
    (O := fun ω : Om ι κ n => (ω.1.2, ω.2.1)) (by fun_prop) (by fun_prop)
    (f := fun p : κ × Tr n => (p.1, p.2.2.2)) (by fun_prop)
  linarith

/-- **Lemma 1(2)**: near the cut-set bound the inputs are nearly uncorrelated. -/
theorem abs_rho_le_kap (S : Sys ι κ n) {s : ℝ} (h : S.Pow s) (hn : 0 < n) {x : ℝ}
    (hx : n * (Cap s - x) ≤ S.IA) : |S.rho| ≤ n * kap s x := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs := h.pos
  set t := S.rho / n with ht
  have hrho : S.rho = n * t := by rw [ht]; field_simp
  have ht1 : |t| ≤ s := by
    have := h.abs_rho_le
    rw [hrho, abs_mul, abs_of_pos hn'] at this
    exact le_of_mul_le_mul_left this hn'
  have ht2 : t ^ 2 ≤ s ^ 2 := by rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg _) ht1 2
  have hv : 0 < 1 + s - t ^ 2 / s := by
    have : t ^ 2 / s ≤ s := by rw [div_le_iff₀ hs]; nlinarith
    linarith
  have h1 := S.uplink_cut h (t / s) hv (by
    rw [hrho]
    have : (1 + (t / s) ^ 2) * (n * s) - 2 * (t / s) * (n * t) = n * (s - t ^ 2 / s) := by
      field_simp; ring
    rw [this]; exact mul_le_mul_of_nonneg_left (by linarith) hn'.le)
  have h2 := hx.trans (S.IA_le.trans h1)
  have h3 : Cap s - x ≤ 1 / 2 * Real.log (1 + s - t ^ 2 / s) := by
    have : n * (Cap s - x) ≤ n * (1 / 2 * Real.log (1 + s - t ^ 2 / s)) := by linarith
    exact le_of_mul_le_mul_left this hn'
  have h4 : (1 + s) * Real.exp (-2 * x) ≤ 1 + s - t ^ 2 / s := by
    have h5 : Real.log (1 + s) + -2 * x ≤ Real.log (1 + s - t ^ 2 / s) := by
      unfold Cap at h3; linarith
    have h6 := Real.exp_le_exp.mpr h5
    rwa [Real.exp_add, Real.exp_log (by linarith), Real.exp_log hv] at h6
  have h7 : t ^ 2 ≤ s * ((1 + s) * (1 - Real.exp (-2 * x))) := by
    have : t ^ 2 / s ≤ (1 + s) * (1 - Real.exp (-2 * x)) := by linarith
    rw [div_le_iff₀ hs] at this; linarith
  rw [hrho, abs_mul, abs_of_pos hn']
  exact mul_le_mul_of_nonneg_left (Real.abs_le_sqrt h7) hn'.le

/-- Upper bound on the information the transcript carries about both messages. -/
theorem mac_info_le (S : Sys ι κ n) {s k : ℝ} (h : S.Pow s) (hn : 0 < n) (hk : 0 ≤ k)
    (hr : |S.rho| ≤ n * k) :
    Real.log (Fintype.card (ι × κ)) - S.HM ≤ n * Cap (2 * s + 2 * k) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs := h.pos
  obtain ⟨i, e⟩ := h.relay
  have hv : 0 < 1 + (2 * s + 2 * k) := by linarith
  have h1 := S.mac_cut hv i
  have h2 : ∫ ω : Om ι κ n, nsq ω.2.1.1 ∂S.P ≤ n * (1 + (2 * s + 2 * k)) := by
    have := (abs_le.mp hr).2; nlinarith
  have h3 : (∫ ω : Om ι κ n, nsq ω.2.1.1 ∂S.P) / (1 + (2 * s + 2 * k)) ≤ n := by
    rw [div_le_iff₀ hv]; exact h2
  unfold Cap
  linarith

end Sys

end InfoTheory.PaperProofs.TwoWayRelayStrictConverse
