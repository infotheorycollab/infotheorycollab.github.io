import InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicitySupport.GlobalMonotonicity
import InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicitySupport.SharpHighSNRCapacity

/-!
# Item 8: Lemma 5 and Theorem 3(2) for the Actual $(m+1)$-Point Optimal Law

Closes Handover Item 8 for the actual optimal law `opt.law P hP` approaching any transition
power `P_m > 0` from above (`P → 𝓝[>] P_m`):
- **Lemma 5 (`incoming_atom_d0_sub_delta_actual`):** Omitting the incoming atom `b e^{-s t}`
  perturbs the persisting contact system by `O(√b)`, so local Lipschitz stability of the smooth
  $m$-point branch yields `|d₀(P) - δ(P)| = O(√b(P))`.
- **Theorem 3(2) (`incoming_atom_asymptotics_actual`):** Hinge decomposition of `U(t)` with
  `O(s)` integrated remainder, double-contact evaluation at `s`, and asymptotic inversion
  yielding `s ~ δ / log(1/δ)` and `log(1/p) ~ (C'(P_m) / δ) (log(1/δ))²` as `P ↓ P_m`.
-/

open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicity

/-! ### Elementary Helpers for the Hinge Expansion -/

/-- Elementary log-hinge inequality: `0 ≤ log(1 + e^u) - max u 0 ≤ e^{-|u|}` for all `u : ℝ`. -/
lemma log_one_add_exp_sub_max_bounds (u : ℝ) :
    0 ≤ Real.log (1 + Real.exp u) - max u 0 ∧
      Real.log (1 + Real.exp u) - max u 0 ≤ Real.exp (-|u|) := by
  by_cases hu : u ≤ 0
  · rw [max_eq_right hu, sub_zero, abs_of_nonpos hu, neg_neg]
    have h1 : 1 ≤ 1 + Real.exp u := by linarith [Real.exp_pos u]
    exact ⟨Real.log_nonneg h1, by linarith [Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos h1)]⟩
  · push Not at hu
    rw [max_eq_left hu.le, abs_of_pos hu]
    have hrew : Real.log (1 + Real.exp u) - u = Real.log (1 + Real.exp (-u)) := by
      have h1 : 1 + Real.exp u = Real.exp u * (1 + Real.exp (-u)) := by
        rw [mul_add, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero, add_comm]
      rw [h1, Real.log_mul (Real.exp_pos u).ne' (by positivity), Real.log_exp]; ring
    rw [hrew]
    have h1 : 1 ≤ 1 + Real.exp (-u) := by linarith [Real.exp_pos (-u)]
    exact ⟨Real.log_nonneg h1, by linarith [Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos h1)]⟩

/-- `∫₀^∞ e^{-w |t - T|} dt ≤ 2 / w` for `w > 0`. -/
lemma integral_exp_neg_abs_sub_le {w T : ℝ} (hw : 0 < w) :
    IntegrableOn (fun t : ℝ => Real.exp (-w * |t - T|)) (Ioi (0 : ℝ)) ∧
      ∫ t in Ioi (0 : ℝ), Real.exp (-w * |t - T|) ≤ 2 / w := by
  have hpos : IntegrableOn (fun u : ℝ => Real.exp (-w * |u|)) (Ioi (0 : ℝ)) :=
    (integrable_exp_rate hw).congr_fun (fun u hu => by rw [abs_of_pos hu]) measurableSet_Ioi
  have hneg : IntegrableOn (fun u : ℝ => Real.exp (-w * |u|)) (Iio (0 : ℝ)) := by
    have h1 : IntegrableOn (fun u : ℝ => Real.exp (-w * |-u|)) (Ioi (0 : ℝ)) :=
      hpos.congr_fun (fun u _ => by rw [abs_neg]) measurableSet_Ioi
    have h2 := h1.comp_neg
    simpa [Set.neg_Ioi] using h2
  have h0 : Integrable (fun u : ℝ => Real.exp (-w * |u|)) := by
    rw [← integrableOn_univ, ← Iio_union_Ici (a := (0 : ℝ)), integrableOn_union]
    exact ⟨hneg, hpos.congr_set_ae Ioi_ae_eq_Ici.symm⟩
  have hint_all : Integrable (fun t : ℝ => Real.exp (-w * |t - T|)) := h0.comp_sub_right T
  refine ⟨hint_all.integrableOn, ?_⟩
  have hpos_val : ∫ u in Ioi (0 : ℝ), Real.exp (-w * |u|) = w⁻¹ := by
    rw [setIntegral_congr_fun measurableSet_Ioi fun u hu => by rw [abs_of_pos hu]]
    exact integral_exp_rate hw
  have hneg_val : ∫ u in Iio (0 : ℝ), Real.exp (-w * |u|) = w⁻¹ := by
    rw [← integral_Iic_eq_integral_Iio, show (0 : ℝ) = -(0 : ℝ) by ring, ← integral_comp_neg_Ioi]
    rw [setIntegral_congr_fun measurableSet_Ioi fun u hu => by rw [abs_neg, abs_of_pos hu]]
    exact integral_exp_rate hw
  calc ∫ t in Ioi (0 : ℝ), Real.exp (-w * |t - T|)
      ≤ ∫ t : ℝ, Real.exp (-w * |t - T|) :=
        setIntegral_le_integral hint_all (Eventually.of_forall fun _ => Real.exp_nonneg _)
    _ = ∫ u : ℝ, Real.exp (-w * |u|) := integral_sub_right_eq_self (fun u => Real.exp (-w * |u|)) T
    _ = (∫ u in Iio (0 : ℝ), Real.exp (-w * |u|)) + (∫ u in Ici (0 : ℝ), Real.exp (-w * |u|)) := by
        rw [← setIntegral_univ, ← Iio_union_Ici (a := (0 : ℝ)),
          setIntegral_union (Iio_disjoint_Ici le_rfl) measurableSet_Ici hneg
            (hpos.congr_set_ae Ioi_ae_eq_Ici.symm)]
    _ = (∫ u in Iio (0 : ℝ), Real.exp (-w * |u|)) + (∫ u in Ioi (0 : ℝ), Real.exp (-w * |u|)) := by
        rw [integral_Ici_eq_integral_Ioi]
    _ = 2 / w := by rw [hpos_val, hneg_val]; ring

/-- Differentiating `z ↦ ∫₀^∞ e^{-z t} log t dt = (-γ - log z) / z` at `z = s > 0` yields
`∫₀^∞ t e^{-s t} log t dt = (1 - γ - log s) / s²`. -/
lemma integral_time_log_exp_rate {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t => t * Real.exp (-s * t) * Real.log t) (Ioi (0 : ℝ)) ∧
      ∫ t in Ioi (0 : ℝ), t * Real.exp (-s * t) * Real.log t =
        (1 - eulerLogConstant - Real.log s) / s ^ 2 := by
  have hmeas : Measurable (fun t : ℝ => t * Real.exp (-s * t) * Real.log t) := by fun_prop
  have hint_t : IntegrableOn (fun t : ℝ => t * Real.exp (-s * t) * Real.log t) (Ioi (0 : ℝ)) := by
    have hdom : IntegrableOn (fun t : ℝ => Real.exp (-(s / 2) * t) * t * (2 / (s / 2)) +
        t ^ 2 * Real.exp (-s * t)) (Ioi (0 : ℝ)) :=
      ((integrable_time_exp_rate (half_pos hs)).mul_const _).add (integrable_pow_mul_exp_rate 2 hs)
    have hpow : IntegrableOn (fun t : ℝ => t ^ (1 / 2 : ℝ) * Real.exp (-s * t)) (Ioi (0 : ℝ)) := by
      simpa only [Real.rpow_one, neg_mul] using
        (integrableOn_rpow_mul_exp_neg_mul_rpow (s := (1 : ℝ) / 2) (p := 1) (b := s)
          (by norm_num) one_pos hs)
    refine ((hpow.const_mul 2).add (integrable_pow_mul_exp_rate 2 hs)).mono'
      hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    have hnlt : -(2 * t ^ (-(1 : ℝ) / 2)) ≤ Real.log t := by
      linarith [Real.neg_rpow_div_le_log ht'.le (by norm_num : (0 : ℝ) < 1 / 2)]
    have hlt : Real.log t ≤ t := Real.log_le_self ht'.le
    have hlog : |Real.log t| ≤ 2 * t ^ (-(1 : ℝ) / 2) + t := by
      rw [abs_le]; constructor <;> linarith [Real.rpow_nonneg ht'.le (-(1 : ℝ) / 2)]
    rw [norm_mul, norm_mul, Real.norm_of_nonneg ht'.le, Real.norm_of_nonneg (Real.exp_nonneg _),
      Real.norm_eq_abs]
    have hpow_mul : t * t ^ (-(1 : ℝ) / 2) = t ^ (1 / 2 : ℝ) := by
      conv_lhs => arg 1; rw [← Real.rpow_one t]
      rw [← Real.rpow_add ht']; norm_num
    calc t * Real.exp (-s * t) * |Real.log t|
        ≤ t * Real.exp (-s * t) * (2 * t ^ (-(1 : ℝ) / 2) + t) :=
          mul_le_mul_of_nonneg_left hlog (mul_nonneg ht'.le (Real.exp_nonneg _))
      _ = 2 * ((t * t ^ (-(1 : ℝ) / 2)) * Real.exp (-s * t)) + t ^ 2 * Real.exp (-s * t) := by ring
      _ = 2 * (t ^ (1 / 2 : ℝ) * Real.exp (-s * t)) + t ^ 2 * Real.exp (-s * t) := by rw [hpow_mul]
  refine ⟨hint_t, ?_⟩
  -- Differentiate F(z) = ∫_0^∞ e^{-z t} log t dt = (-γ - log z) / z at z = s
  have hF_eq : ∀ z > 0, (∫ t in Ioi (0 : ℝ), Real.exp (-z * t) * Real.log t) =
      (-eulerLogConstant - Real.log z) / z := by
    intro z hz
    have h := integral_log_exp_rate hz
    exact eq_div_of_mul_eq hz.ne' (by linarith)
  have hbound : IntegrableOn (fun t : ℝ => t * Real.exp (-(s / 2) * t) * |Real.log t|) (Ioi (0 : ℝ)) := by
    have hpow : IntegrableOn (fun t : ℝ => t ^ (1 / 2 : ℝ) * Real.exp (-(s / 2) * t)) (Ioi (0 : ℝ)) := by
      simpa only [Real.rpow_one, neg_mul] using
        (integrableOn_rpow_mul_exp_neg_mul_rpow (s := (1 : ℝ) / 2) (p := 1) (b := s / 2)
          (by norm_num) one_pos (half_pos hs))
    refine ((hpow.const_mul 2).add (integrable_pow_mul_exp_rate 2 (half_pos hs))).mono'
      (by fun_prop : Measurable (fun t : ℝ => t * Real.exp (-(s / 2) * t) * |Real.log t|)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    have hlog : |Real.log t| ≤ 2 * t ^ (-(1 : ℝ) / 2) + t := by
      rw [abs_le]
      constructor
      · linarith [Real.neg_rpow_div_le_log ht'.le (by norm_num : (0 : ℝ) < 1 / 2),
          Real.rpow_nonneg ht'.le (-(1 : ℝ) / 2)]
      · linarith [Real.log_le_self ht'.le, Real.rpow_nonneg ht'.le (-(1 : ℝ) / 2)]
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg ht'.le (Real.exp_nonneg _)) (abs_nonneg _))]
    have hpow_mul : t * t ^ (-(1 : ℝ) / 2) = t ^ (1 / 2 : ℝ) := by
      conv_lhs => arg 1; rw [← Real.rpow_one t]
      rw [← Real.rpow_add ht']; norm_num
    calc t * Real.exp (-(s / 2) * t) * |Real.log t|
        ≤ t * Real.exp (-(s / 2) * t) * (2 * t ^ (-(1 : ℝ) / 2) + t) :=
          mul_le_mul_of_nonneg_left hlog (mul_nonneg ht'.le (Real.exp_nonneg _))
      _ = 2 * ((t * t ^ (-(1 : ℝ) / 2)) * Real.exp (-(s / 2) * t)) + t ^ 2 * Real.exp (-(s / 2) * t) := by ring
      _ = 2 * (t ^ (1 / 2 : ℝ) * Real.exp (-(s / 2) * t)) + t ^ 2 * Real.exp (-(s / 2) * t) := by rw [hpow_mul]
  have hderiv_int : HasDerivAt (fun z => ∫ t in Ioi (0 : ℝ), Real.exp (-z * t) * Real.log t)
      (∫ t in Ioi (0 : ℝ), -t * Real.exp (-s * t) * Real.log t) s := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun z t => Real.exp (-z * t) * Real.log t)
      (F' := fun z t => -t * Real.exp (-z * t) * Real.log t)
      (Metric.ball_mem_nhds s (half_pos hs))
      (Eventually.of_forall fun z => (by fun_prop : Measurable (fun t => Real.exp (-z * t) * Real.log t)).aestronglyMeasurable)
      (integrable_log_exp_rate hs)
      ((by fun_prop : Measurable (fun t => -t * Real.exp (-s * t) * Real.log t)).aestronglyMeasurable)
      ?_ hbound ?_).2
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hz
      have hzs : s / 2 ≤ z := by linarith
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos ht, abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp (-z * t) ≤ Real.exp (-(s / 2) * t) :=
        Real.exp_le_exp.mpr (by nlinarith [Set.mem_Ioi.mp ht])
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (Set.mem_Ioi.mp ht).le) (abs_nonneg _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ z _
      have h1 : HasDerivAt (fun w => -w * t) (-t) z := by
        simpa using ((hasDerivAt_id z).neg).mul_const t
      simpa [mul_assoc, mul_comm, mul_left_comm] using (h1.exp).mul_const (Real.log t)
  have hderiv_rhs : HasDerivAt (fun z => (-eulerLogConstant - Real.log z) / z)
      (-(1 - eulerLogConstant - Real.log s) / s ^ 2) s := by
    have hnum : HasDerivAt (fun z => -eulerLogConstant - Real.log z) (0 - s⁻¹) s :=
      (hasDerivAt_const s (-eulerLogConstant)).sub (Real.hasDerivAt_log hs.ne')
    have hdiv := hnum.div (hasDerivAt_id s) hs.ne'
    have hval : ((0 - s⁻¹) * s - (-eulerLogConstant - Real.log s) * 1) / s ^ 2 =
        -(1 - eulerLogConstant - Real.log s) / s ^ 2 := by
      field_simp [hs.ne']; ring
    convert hdiv using 1
    · rfl
    · exact hval.symm
  have hderiv_int' : HasDerivAt (fun z => (-eulerLogConstant - Real.log z) / z)
      (∫ t in Ioi (0 : ℝ), -t * Real.exp (-s * t) * Real.log t) s := by
    refine hderiv_int.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hs] with z hz
    exact (hF_eq z hz).symm
  have heq := hderiv_int'.unique hderiv_rhs
  have hneg : ∫ t in Ioi (0 : ℝ), -t * Real.exp (-s * t) * Real.log t =
      -(∫ t in Ioi (0 : ℝ), t * Real.exp (-s * t) * Real.log t) := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun t => by ring)
  rw [hneg, neg_div] at heq
  linarith

private lemma integrable_time_exp_contactIntegrand {m : ℕ} [NeZero m] {a r : Fin m → ℝ}
    (ha : ∀ i, 0 < a i) (lam : ℝ) {z : ℝ} (hz : 0 < z) :
    IntegrableOn (fun t => t * Real.exp (-z * t) * contactIntegrand a r lam t) (Ioi (0 : ℝ)) := by
  have hdom : IntegrableOn (fun t => (2 / z) * |Real.exp (-(z / 2) * t) * contactIntegrand a r lam t|) (Ioi (0 : ℝ)) :=
    (integrable_exp_contactIntegrand ha lam (half_pos hz)).abs.const_mul (2 / z)
  have hmeas : Measurable (fun t => t * Real.exp (-z * t) * contactIntegrand a r lam t) := by
    unfold contactIntegrand exponentialMixture; fun_prop
  refine hdom.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : 0 < t := ht
  have hte : t * Real.exp (-(z / 2) * t) ≤ 2 / z := by
    have h1 : (z / 2) * t ≤ Real.exp ((z / 2) * t) := le_trans (by linarith) (Real.add_one_le_exp _)
    have h2 : (z / 2) * t * Real.exp (-(z / 2) * t) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg (-(z / 2) * t))
      rwa [← Real.exp_add, show (z / 2) * t + -(z / 2) * t = 0 by ring, Real.exp_zero] at this
    rw [le_div_iff₀ hz]; linarith
  have hexp : Real.exp (-z * t) = Real.exp (-(z / 2) * t) * Real.exp (-(z / 2) * t) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [Real.norm_eq_abs, hexp, abs_mul, abs_mul, abs_of_pos ht',
    abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _))]
  calc t * (Real.exp (-(z / 2) * t) * Real.exp (-(z / 2) * t)) * |contactIntegrand a r lam t|
      = (t * Real.exp (-(z / 2) * t)) * (Real.exp (-(z / 2) * t) * |contactIntegrand a r lam t|) := by ring
    _ ≤ (2 / z) * (Real.exp (-(z / 2) * t) * |contactIntegrand a r lam t|) :=
        mul_le_mul_of_nonneg_right hte (by positivity)
    _ = (2 / z) * |Real.exp (-(z / 2) * t) * contactIntegrand a r lam t| := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]

/-! ### Lemma 5 for the Actual $(m+1)$-Point Optimal Law -/

/-- **Lemma 5 (Actual $(m+1)$-Point Incoming-Atom Perturbation Bound):**
At any transition power `P_m > 0` (where `opt.card P_m = m` and `r_m(P_m) = C'(P_m)`),
let `branch` be the smooth $m$-point continuation from Lemma 2 (`contact_smooth_branch`),
`δ(P) = r_m^{cont}(C'(P)) - C'(P)`, `d₀(P) = r_m(P) - C'(P)`, and `b(P) = a_{m+1}(P)` be the
incoming atom's mixture coefficient. Then there exists `C > 0` such that
`|d₀(P) - δ(P)| ≤ C * √(b(P))` eventually as `P ↓ P_m`. -/
theorem incoming_atom_d0_sub_delta_actual (opt : CitedOptimalLaw)
    {P_m : ℝ} (hPm : 0 < P_m)
    (hr_last : (opt.law P_m hPm).r
      ⟨opt.card P_m - 1, by have := optimal_card_ge_two opt hPm; omega⟩ =
      deriv rayleighCapacity P_m)
    {branch : ℝ → ContactParams (opt.card P_m)}
    {v₀ : ContactParams (opt.card P_m)}
    (hbr_at : branch (deriv rayleighCapacity P_m) =
      packContactParams (optimal_card_ge_two opt hPm) (optCoeffs opt hPm) (opt.law P_m hPm).r)
    (hbr_deriv : HasStrictDerivAt branch v₀ (deriv rayleighCapacity P_m))
    (hbr_sol : ∀ᶠ lam in 𝓝 (deriv rayleighCapacity P_m),
      contactMap (optimal_card_ge_two opt hPm) (branch lam, lam) = 0)
    (hbr_lip : ∃ C_lip > 0, ∀ᶠ p in 𝓝 (packContactParams (optimal_card_ge_two opt hPm)
        (optCoeffs opt hPm) (opt.law P_m hPm).r, deriv rayleighCapacity P_m),
      ‖p.1 - branch p.2‖ ≤ C_lip * ‖contactMap (optimal_card_ge_two opt hPm) p‖) :
    ∃ C > 0, ∀ᶠ P in 𝓝[>] P_m,
      ∃ (hP : 0 < P) (hcard : opt.card P = opt.card P_m + 1),
        let m := opt.card P_m
        let hm := optimal_card_ge_two opt hPm
        let d₀ := (opt.law P hP).r ⟨m - 1, by omega⟩ - deriv rayleighCapacity P
        let δ := rOf hm (branch (deriv rayleighCapacity P)) ⟨m - 1, by omega⟩ -
          deriv rayleighCapacity P
        let b := optCoeffs opt hP ⟨m, by omega⟩
        |d₀ - δ| ≤ C * Real.sqrt b := by
  let m := opt.card P_m
  have hm : 2 ≤ m := optimal_card_ge_two opt hPm
  let lam₀ := deriv rayleighCapacity P_m
  let a₀ := optCoeffs opt hPm
  let r₀ := (opt.law P_m hPm).r
  have hlam₀_pos : 0 < lam₀ := deriv_rayleighCapacity_pos opt hPm
  have ha₀_last_pos : 0 < a₀ ⟨m - 1, by omega⟩ := optCoeffs_pos opt hPm ⟨m - 1, by omega⟩
  have hr₀_last_pos : 0 < r₀ ⟨m - 1, by omega⟩ := (opt.law P_m hPm).hr_pos ⟨m - 1, by omega⟩
  obtain ⟨C_lip, hClip_pos, hlip_ev⟩ := hbr_lip
  obtain ⟨δ_lip, hδ_lip_pos, hlip_ball⟩ := Metric.eventually_nhds_iff.mp hlip_ev
  -- Right-jump neighborhood where opt.card P = m + 1
  obtain ⟨ε_jump, hε_jump_pos, hjump⟩ :=
    ((hasLocalUnitJumpDichotomy_actual opt).2 P_m hPm).mpr hr_last
  -- Continuity of C' at P_m
  have hlam_cont : ContinuousAt (deriv rayleighCapacity) P_m :=
    (continuousOn_deriv_rayleighCapacity opt P_m hPm).continuousAt (isOpen_Ioi.mem_nhds hPm)
  -- Local stability tolerance small enough to stay inside the Lipschitz ball and keep a_last, r_last bounded below
  let δ_stab := min (min (a₀ ⟨m - 1, by omega⟩ / 2) (r₀ ⟨m - 1, by omega⟩ / 2)) (δ_lip / 2)
  have hδ_stab_pos : 0 < δ_stab := by positivity
  have hstab := local_stability_contacts opt hPm hδ_stab_pos
  have hlam_close : ∀ᶠ P in 𝓝 P_m, |deriv rayleighCapacity P - lam₀| < δ_lip :=
    hlam_cont.eventually (Metric.ball_mem_nhds lam₀ hδ_lip_pos)
  have hjump_ev : ∀ᶠ P in 𝓝[>] P_m, P ∈ Ioo P_m (P_m + ε_jump) :=
    Ioo_mem_nhdsGT (lt_add_of_pos_right P_m hε_jump_pos)
  -- Explicit constant C
  let r_min := r₀ ⟨m - 1, by omega⟩ / 2
  let a_min := a₀ ⟨m - 1, by omega⟩ / 2
  have hr_min_pos : 0 < r_min := half_pos hr₀_last_pos
  have ha_min_pos : 0 < a_min := half_pos ha₀_last_pos
  let C_pert := max (4 / (Real.sqrt a_min * r_min)) (8 / (Real.sqrt a_min * r_min ^ 2))
  have hC_pert_pos : 0 < C_pert := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C_lip * C_pert, mul_pos hClip_pos hC_pert_pos, ?_⟩
  filter_upwards [hjump_ev, nhdsWithin_le_nhds hstab, nhdsWithin_le_nhds hlam_close]
    with P hP_Ioo hP_stab hP_lam
  obtain ⟨hP_pos, _, hclose, hinc⟩ := hP_stab
  have hcard : opt.card P = m + 1 := hjump P hP_Ioo
  refine ⟨hP_pos, hcard, ?_⟩
  dsimp only
  -- Split the (m+1)-point optimal law into m persisting terms + incoming atom (b, s)
  let a_per : Fin m → ℝ := fun i => optCoeffs opt hP_pos ⟨i.1, by omega⟩
  let r_per : Fin m → ℝ := fun i => (opt.law P hP_pos).r ⟨i.1, by omega⟩
  let b : ℝ := optCoeffs opt hP_pos ⟨m, by omega⟩
  let s : ℝ := (opt.law P hP_pos).r ⟨m, by omega⟩
  let lam := deriv rayleighCapacity P
  have ha_per_pos : ∀ i, 0 < a_per i := fun i => optCoeffs_pos opt hP_pos _
  have hb_pos : 0 < b := optCoeffs_pos opt hP_pos _
  have hs_pos : 0 < s := (opt.law P hP_pos).hr_pos _
  have hr_per_anti : StrictAnti r_per := fun i j hij =>
    (opt.law P hP_pos).hr_anti (Fin.mk_lt_mk.mpr hij)
  have hr_per_zero : r_per ⟨0, by omega⟩ = 1 := (opt.law P hP_pos).hr_zero_atom (by omega)
  have hs_lt_last : s < r_per ⟨m - 1, by omega⟩ :=
    (opt.law P hP_pos).hr_anti (Fin.mk_lt_mk.mpr (by omega))
  -- Bounds on a_last and r_last from hclose
  have ha_last_ge : a_min ≤ a_per ⟨m - 1, by omega⟩ := by
    obtain ⟨_, _, _, ha_c⟩ := hclose ⟨m - 1, by omega⟩
    have h1 := (abs_lt.mp ha_c).1
    have h2 : δ_stab ≤ a₀ ⟨m - 1, by omega⟩ / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
    dsimp only [a_min, a_per]; linarith
  have hr_last_ge : r_min ≤ r_per ⟨m - 1, by omega⟩ := by
    obtain ⟨_, hr_c, _, _⟩ := hclose ⟨m - 1, by omega⟩
    have h1 := (abs_lt.mp hr_c).1
    have h2 : δ_stab ≤ r₀ ⟨m - 1, by omega⟩ / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
    dsimp only [r_min, r_per]; linarith
  -- Mixture split: F_full(t) = F_per(t) + b * exp(-s * t)
  have hF_split : ∀ t, exponentialMixture (optCoeffs opt hP_pos) (opt.law P hP_pos).r t =
      exponentialMixture a_per r_per t + b * Real.exp (-s * t) := by
    intro t
    unfold exponentialMixture
    have hcast : ∑ j : Fin (opt.card P), optCoeffs opt hP_pos j * Real.exp (-(opt.law P hP_pos).r j * t) =
        ∑ j : Fin (m + 1), optCoeffs opt hP_pos ⟨j.1, by omega⟩ *
          Real.exp (-(opt.law P hP_pos).r ⟨j.1, by omega⟩ * t) := by
      refine Fintype.sum_equiv (finCongr hcard) _ _ fun j => ?_
      simp [finCongr_apply]
    rw [hcast, Fin.sum_univ_castSucc]
    rfl
  -- Lower bound F_per(t) ≥ a_last * exp(-r_last * t)
  have hF_ge : ∀ t > 0, a_per ⟨m - 1, by omega⟩ * Real.exp (-r_per ⟨m - 1, by omega⟩ * t) ≤
      exponentialMixture a_per r_per t := by
    intro t _
    exact Finset.single_le_sum (f := fun i : Fin m => a_per i * Real.exp (-r_per i * t))
      (fun i _ => mul_nonneg (ha_per_pos i).le (Real.exp_nonneg _))
      (Finset.mem_univ (⟨m - 1, by omega⟩ : Fin m))
  -- Contact KKT for the full (m+1)-point law
  have hct_full := (optimal_contactLaplace_kkt opt hP_pos).2.2
  haveI : NeZero (opt.card P) := ⟨by omega⟩
  haveI : NeZero m := ⟨by omega⟩
  have hL_full_eq : ∀ z > 0,
      contactLaplace (optCoeffs opt hP_pos) (opt.law P hP_pos).r lam z -
        contactLaplace a_per r_per lam z =
      ∫ t in Ioi (0 : ℝ), Real.exp (-z * t) *
        (Real.log (t * (exponentialMixture a_per r_per t + b * Real.exp (-s * t))) + lam * t -
          contactIntegrand a_per r_per lam t) := by
    intro z hz
    have h1 := integrable_exp_contactIntegrand (r := (opt.law P hP_pos).r) (optCoeffs_pos opt hP_pos) lam hz
    have h2 := integrable_exp_contactIntegrand (r := r_per) ha_per_pos lam hz
    unfold contactLaplace
    rw [← integral_sub h1 h2]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    unfold contactIntegrand
    rw [hF_split t]; ring
  have hL'_full_eq : ∀ z > 0,
      deriv (contactLaplace (optCoeffs opt hP_pos) (opt.law P hP_pos).r lam) z -
        deriv (contactLaplace a_per r_per lam) z =
      -(∫ t in Ioi (0 : ℝ), t * Real.exp (-z * t) *
        (Real.log (t * (exponentialMixture a_per r_per t + b * Real.exp (-s * t))) + lam * t -
          contactIntegrand a_per r_per lam t)) := by
    intro z hz
    rw [deriv_contactLaplace_eq_neg_integral (optCoeffs_pos opt hP_pos) lam hz,
      deriv_contactLaplace_eq_neg_integral ha_per_pos lam hz]
    have h1 := integrable_time_exp_contactIntegrand (r := (opt.law P hP_pos).r) (optCoeffs_pos opt hP_pos) lam hz
    have h2 := integrable_time_exp_contactIntegrand (r := r_per) ha_per_pos lam hz
    rw [neg_sub_neg, ← integral_sub h2 h1]
    have hneg_int : ∫ t in Ioi (0 : ℝ), (t * Real.exp (-z * t) * contactIntegrand a_per r_per lam t -
        t * Real.exp (-z * t) * contactIntegrand (optCoeffs opt hP_pos) (opt.law P hP_pos).r lam t) =
      -(∫ t in Ioi (0 : ℝ), t * Real.exp (-z * t) *
        (Real.log (t * (exponentialMixture a_per r_per t + b * Real.exp (-s * t))) + lam * t -
          contactIntegrand a_per r_per lam t)) := by
      rw [← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      unfold contactIntegrand
      rw [hF_split t]; ring
    exact hneg_int
  -- Bound ‖contactMap hm (packContactParams hm a_per r_per, lam)‖ ≤ C_pert * √b
  let x_per : ContactParams m := packContactParams hm a_per r_per
  have hx_a : aOf x_per = a_per := rfl
  have hx_r : rOf hm x_per = r_per := rOf_packContactParams hm hr_per_zero
  have hcm_norm : ‖contactMap hm (x_per, lam)‖ ≤ C_pert * Real.sqrt b := by
    rw [Prod.norm_def, max_le_iff]
    constructor
    · rw [pi_norm_le_iff_of_nonneg (mul_nonneg hC_pert_pos.le (Real.sqrt_nonneg b))]
      intro i
      dsimp only [contactMap]
      rw [hx_a, hx_r, Real.norm_eq_abs]
      have hri_ge : r_per ⟨m - 1, by omega⟩ ≤ r_per i := by
        by_cases h : i = ⟨m - 1, by omega⟩
        · rw [h]
        · exact (hr_per_anti (lt_of_le_of_ne (by show i.1 ≤ m - 1; omega) h)).le
      have hri_pos : 0 < r_per i := lt_of_lt_of_le (lt_of_lt_of_le hr_min_pos hr_last_ge) hri_ge
      have h0 : contactLaplace (optCoeffs opt hP_pos) (opt.law P hP_pos).r lam (r_per i) = 0 :=
        hct_full.1 ⟨i.1, by omega⟩
      have hdiff : |contactLaplace a_per r_per lam (r_per i)| =
          |contactLaplace (optCoeffs opt hP_pos) (opt.law P hP_pos).r lam (r_per i) -
            contactLaplace a_per r_per lam (r_per i)| := by rw [h0, zero_sub, abs_neg]
      rw [hdiff, hL_full_eq (r_per i) hri_pos]
      have hbd := (incoming_atom_perturbation_bound (a_per := a_per) (r_per := r_per)
        (lam := lam) (a := a_per ⟨m - 1, by omega⟩) (r := r_per ⟨m - 1, by omega⟩)
        (b := b) (s := s) ha_per_pos
        (ha_per_pos ⟨m - 1, by omega⟩) (lt_of_lt_of_le hr_min_pos hr_last_ge)
        hb_pos hs_pos hs_lt_last hF_ge hri_ge).1
      calc |∫ t in Ioi (0 : ℝ), Real.exp (-r_per i * t) *
              (Real.log (t * (exponentialMixture a_per r_per t + b * Real.exp (-s * t))) + lam * t -
                contactIntegrand a_per r_per lam t)|
          ≤ 4 * Real.sqrt (b / a_per ⟨m - 1, by omega⟩) / r_per ⟨m - 1, by omega⟩ := hbd
        _ ≤ 4 * Real.sqrt (b / a_min) / r_min := by
            gcongr
        _ = (4 / (Real.sqrt a_min * r_min)) * Real.sqrt b := by
            rw [Real.sqrt_div hb_pos.le]; ring
        _ ≤ C_pert * Real.sqrt b := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg b)
    · rw [pi_norm_le_iff_of_nonneg (mul_nonneg hC_pert_pos.le (Real.sqrt_nonneg b))]
      intro j
      dsimp only [contactMap]
      rw [hx_a, hx_r, Real.norm_eq_abs]
      let i : Fin m := ⟨j.1 + 1, by omega⟩
      have hri_ge : r_per ⟨m - 1, by omega⟩ ≤ r_per i := by
        by_cases h : i = ⟨m - 1, by omega⟩
        · rw [h]
        · exact (hr_per_anti (lt_of_le_of_ne (by show i.1 ≤ m - 1; omega) h)).le
      have hri_pos : 0 < r_per i := lt_of_lt_of_le (lt_of_lt_of_le hr_min_pos hr_last_ge) hri_ge
      have h0 : deriv (contactLaplace (optCoeffs opt hP_pos) (opt.law P hP_pos).r lam) (r_per i) = 0 :=
        hct_full.2.1 ⟨i.1, by omega⟩ (by show 0 < i.1; dsimp [i]; omega)
      have hdiff : |deriv (contactLaplace a_per r_per lam) (r_per i)| =
          |deriv (contactLaplace (optCoeffs opt hP_pos) (opt.law P hP_pos).r lam) (r_per i) -
            deriv (contactLaplace a_per r_per lam) (r_per i)| := by rw [h0, zero_sub, abs_neg]
      change |deriv (contactLaplace a_per r_per lam) (r_per i)| ≤ C_pert * Real.sqrt b
      rw [hdiff, hL'_full_eq (r_per i) hri_pos, abs_neg]
      have hbd := (incoming_atom_perturbation_bound (a_per := a_per) (r_per := r_per)
        (lam := lam) (a := a_per ⟨m - 1, by omega⟩) (r := r_per ⟨m - 1, by omega⟩)
        (b := b) (s := s) ha_per_pos
        (ha_per_pos ⟨m - 1, by omega⟩) (lt_of_lt_of_le hr_min_pos hr_last_ge)
        hb_pos hs_pos hs_lt_last hF_ge hri_ge).2
      calc |∫ t in Ioi (0 : ℝ), t * Real.exp (-r_per i * t) *
              (Real.log (t * (exponentialMixture a_per r_per t + b * Real.exp (-s * t))) + lam * t -
                contactIntegrand a_per r_per lam t)|
          ≤ 8 * Real.sqrt (b / a_per ⟨m - 1, by omega⟩) / r_per ⟨m - 1, by omega⟩ ^ 2 := hbd
        _ ≤ 8 * Real.sqrt (b / a_min) / r_min ^ 2 := by
            gcongr
        _ = (8 / (Real.sqrt a_min * r_min ^ 2)) * Real.sqrt b := by
            rw [Real.sqrt_div hb_pos.le]; ring
        _ ≤ C_pert * Real.sqrt b := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg b)
  -- Apply local Lipschitz stability of the smooth branch!
  have hdist : dist (x_per, lam) (packContactParams hm a₀ r₀, lam₀) < δ_lip := by
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨?_, ?_⟩
    · rw [Prod.dist_eq, max_lt_iff]
      constructor
      · rw [dist_pi_lt_iff hδ_lip_pos]
        intro i
        obtain ⟨_, _, _, ha_c⟩ := hclose i
        have : δ_stab < δ_lip := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_lip_pos)
        exact lt_trans (by simpa [Real.dist_eq, x_per, packContactParams, a_per] using ha_c) this
      · rw [dist_pi_lt_iff hδ_lip_pos]
        intro j
        obtain ⟨_, hr_c, _, _⟩ := hclose ⟨j.1 + 1, by omega⟩
        have : δ_stab < δ_lip := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_lip_pos)
        exact lt_trans (by simpa [Real.dist_eq, x_per, packContactParams, r_per] using hr_c) this
    · simpa [Real.dist_eq, lam] using hP_lam
  have hlip_P := @hlip_ball (x_per, lam) hdist
  have hcoord : |r_per ⟨m - 1, by omega⟩ - rOf hm (branch lam) ⟨m - 1, by omega⟩| ≤
      ‖x_per - branch lam‖ := by
    let j : Fin (m - 1) := ⟨m - 2, by omega⟩
    have hj : (⟨j.1 + 1, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
    rw [← hj, ← hx_r, rOf_succ hm x_per j, rOf_succ hm (branch lam) j]
    exact (norm_le_pi_norm (x_per.2 - (branch lam).2) j).trans (norm_snd_le (x_per - branch lam))
  have hsub : ((opt.law P hP_pos).r ⟨m - 1, by omega⟩ - deriv rayleighCapacity P) -
      (rOf hm (branch (deriv rayleighCapacity P)) ⟨m - 1, by omega⟩ - deriv rayleighCapacity P) =
      r_per ⟨m - 1, by omega⟩ - rOf hm (branch lam) ⟨m - 1, by omega⟩ := by
    dsimp [r_per, lam]; ring
  rw [hsub]
  calc |r_per ⟨m - 1, by omega⟩ - rOf hm (branch lam) ⟨m - 1, by omega⟩|
      ≤ ‖x_per - branch lam‖ := hcoord
    _ ≤ C_lip * ‖contactMap hm (x_per, lam)‖ := hlip_P
    _ ≤ C_lip * (C_pert * Real.sqrt b) := mul_le_mul_of_nonneg_left hcm_norm hClip_pos.le
    _ = C_lip * C_pert * Real.sqrt b := by ring

/-! ### Theorem 3(2) for the Actual $(m+1)$-Point Optimal Law -/

/-- Exact hinge-pair identities for an `(m+1)`-point optimal law with double contact at `s`.
Returns the two remainder terms `E₁, E₂` satisfying `|E₁| ≤ R_bd`, `|E₂| ≤ R_bd` and:
`d₀ / s = A + (w / s) * e^{-k} + E₁` and `d₀ / s = 1 + (1 + k) * (w / s) * e^{-k} + E₂`. -/
lemma hinge_pair_identities {m : ℕ} (hm : 2 ≤ m) {a_per r_per : Fin m → ℝ}
    (ha_per : ∀ i, 0 < a_per i) (hr_per_anti : StrictAnti r_per)
    {b s lam C₁ c₁ : ℝ} (hb : 0 < b) (hs : 0 < s) (hC₁ : 0 < C₁) (hc₁ : 0 < c₁)
    (hs_lt : s < r_per ⟨m - 1, by omega⟩)
    (hT_nn : 0 ≤ Real.log (a_per ⟨m - 1, by omega⟩ / b) / (r_per ⟨m - 1, by omega⟩ - s))
    (hfast_bd : ∀ t > 0, ∑ i ∈ Finset.univ.erase (⟨m - 1, by omega⟩ : Fin m),
      (a_per i / a_per ⟨m - 1, by omega⟩) * Real.exp (-(r_per i - r_per ⟨m - 1, by omega⟩) * t) ≤
        C₁ * Real.exp (-c₁ * t))
    (hLs : contactLaplace (Fin.snoc a_per b) (Fin.snoc r_per s) lam s = 0)
    (hL's : deriv (contactLaplace (Fin.snoc a_per b) (Fin.snoc r_per s) lam) s = 0) :
    let a := a_per ⟨m - 1, by omega⟩
    let r := r_per ⟨m - 1, by omega⟩
    let d₀ := r - lam
    let w := r - s
    let T := Real.log (a / b) / w
    let k := s * T
    let A := Real.log (1 / s) + Real.log a - eulerLogConstant
    |d₀ / s - (A + (w / s) * Real.exp (-k))| ≤ s * (C₁ / c₁ + 2 / w) ∧
    |d₀ / s - (1 + (1 + k) * (w / s) * Real.exp (-k))| ≤ s * (C₁ / c₁ + 2 / w) := by
  intro a r d₀ w T k A
  have ha_pos : 0 < a := ha_per ⟨m - 1, by omega⟩
  have hw_pos : 0 < w := sub_pos.mpr hs_lt
  have ha_snoc : ∀ i : Fin (m + 1), 0 < (Fin.snoc a_per b : Fin (m + 1) → ℝ) i := by
    intro i; refine Fin.lastCases ?_ ?_ i
    · simpa using hb
    · intro j; simpa using ha_per j
  -- Define F_full, U_full, and remainder R(t)
  let F_full := exponentialMixture (Fin.snoc a_per b) (Fin.snoc r_per s)
  let U_full := contactIntegrand (Fin.snoc a_per b) (Fin.snoc r_per s) lam
  let R : ℝ → ℝ := fun t => U_full t - (Real.log (a * t) - d₀ * t + w * max (t - T) 0)
  -- Pointwise bound: 0 ≤ R(t) ≤ C₁ e^{-c₁ t} + e^{-w |t - T|} for all t > 0
  have hR_bd : ∀ t > 0, 0 ≤ R t ∧ R t ≤ C₁ * Real.exp (-c₁ * t) + Real.exp (-w * |t - T|) := by
    intro t ht
    let E : ℝ := ∑ i ∈ Finset.univ.erase (⟨m - 1, by omega⟩ : Fin m),
      (a_per i / a) * Real.exp (-(r_per i - r) * t)
    have hE_nn : 0 ≤ E := Finset.sum_nonneg fun i _ =>
      mul_nonneg (div_nonneg (ha_per i).le ha_pos.le) (Real.exp_nonneg _)
    have hF_fac : F_full t = a * Real.exp (-r * t) * (1 + Real.exp (w * (t - T)) + E) := by
      unfold F_full exponentialMixture
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨m - 1, by omega⟩ : Fin m))]
      have hterm_b : b * Real.exp (-s * t) = a * Real.exp (-r * t) * Real.exp (w * (t - T)) := by
        have hT_eq : w * T = Real.log (a / b) := mul_div_cancel₀ _ hw_pos.ne'
        have hexp : Real.exp (w * (t - T)) = (b / a) * Real.exp (w * t) := by
          rw [mul_sub, hT_eq, Real.exp_sub, Real.exp_log (div_pos ha_pos hb)]
          field_simp [ha_pos.ne', hb.ne']
        rw [hexp]
        have hexp2 : Real.exp (-r * t) * Real.exp (w * t) = Real.exp (-s * t) := by
          rw [← Real.exp_add]; congr 1; dsimp [w]; ring
        calc b * Real.exp (-s * t) = a * (b / a) * Real.exp (-s * t) := by field_simp [ha_pos.ne']
          _ = a * (b / a) * (Real.exp (-r * t) * Real.exp (w * t)) := by rw [hexp2]
          _ = a * Real.exp (-r * t) * ((b / a) * Real.exp (w * t)) := by ring
      have hsum_E : ∑ i ∈ Finset.univ.erase (⟨m - 1, by omega⟩ : Fin m),
            a_per i * Real.exp (-r_per i * t) = a * Real.exp (-r * t) * E := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hexp : Real.exp (-r * t) * Real.exp (-(r_per i - r) * t) = Real.exp (-r_per i * t) := by
          rw [← Real.exp_add]; congr 1; ring
        calc a_per i * Real.exp (-r_per i * t)
            = a_per i * (Real.exp (-r * t) * Real.exp (-(r_per i - r) * t)) := by rw [hexp]
          _ = a * Real.exp (-r * t) * ((a_per i / a) * Real.exp (-(r_per i - r) * t)) := by
              field_simp [ha_pos.ne']
      rw [hsum_E, hterm_b]; ring
    have hR_eq : R t = (Real.log (1 + Real.exp (w * (t - T))) - max (w * (t - T)) 0) +
        Real.log (1 + E / (1 + Real.exp (w * (t - T)))) := by
      have hpos1 : 0 < 1 + Real.exp (w * (t - T)) := by positivity
      have hpos2 : 0 < 1 + Real.exp (w * (t - T)) + E := by linarith
      have hmax : w * max (t - T) 0 = max (w * (t - T)) 0 := by
        rw [mul_max_of_nonneg _ _ hw_pos.le, mul_zero]
      have hlogF : Real.log (t * F_full t) = Real.log (a * t) - r * t +
          Real.log (1 + Real.exp (w * (t - T))) + Real.log (1 + E / (1 + Real.exp (w * (t - T)))) := by
        rw [hF_fac]
        have h1 : t * (a * Real.exp (-r * t) * (1 + Real.exp (w * (t - T)) + E)) =
            (a * t) * Real.exp (-r * t) * ((1 + Real.exp (w * (t - T))) *
              (1 + E / (1 + Real.exp (w * (t - T))))) := by
          field_simp [hpos1.ne']
        rw [h1, Real.log_mul (mul_pos (mul_pos ha_pos ht) (Real.exp_pos _)).ne'
            (mul_pos hpos1 (by positivity)).ne',
          Real.log_mul (mul_pos ha_pos ht).ne' (Real.exp_pos _).ne',
          Real.log_mul hpos1.ne' (by positivity), Real.log_exp]
        ring
      dsimp only [R, U_full, contactIntegrand, d₀]
      rw [hlogF, hmax]; ring
    rw [hR_eq]
    obtain ⟨h1_nn, h1_le⟩ := log_one_add_exp_sub_max_bounds (w * (t - T))
    have h2_nn : 0 ≤ Real.log (1 + E / (1 + Real.exp (w * (t - T)))) :=
      Real.log_nonneg (by linarith [div_nonneg hE_nn (by positivity : 0 ≤ 1 + Real.exp (w * (t - T)))])
    have h2_le : Real.log (1 + E / (1 + Real.exp (w * (t - T)))) ≤ C₁ * Real.exp (-c₁ * t) := by
      have hle1 : Real.log (1 + E / (1 + Real.exp (w * (t - T)))) ≤ E / (1 + Real.exp (w * (t - T))) := by
        linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + E / (1 + Real.exp (w * (t - T))))]
      have hle2 : E / (1 + Real.exp (w * (t - T))) ≤ E :=
        div_le_self hE_nn (le_add_of_nonneg_right (Real.exp_nonneg _))
      exact (hle1.trans hle2).trans (hfast_bd t ht)
    have habs_w : |w * (t - T)| = w * |t - T| := by rw [abs_mul, abs_of_pos hw_pos]
    rw [habs_w, ← neg_mul] at h1_le
    exact ⟨add_nonneg h1_nn h2_nn, by linarith⟩
  -- Integrability and O(s) bound for ∫ R(t) p_s(t) dt and ∫ R(t) (s t - 1) p_s(t) dt
  have hR_meas : Measurable R := by
    unfold R U_full contactIntegrand exponentialMixture; fun_prop
  obtain ⟨hint_abs, hle_abs⟩ := integral_exp_neg_abs_sub_le (T := T) hw_pos
  have hdom_R : IntegrableOn (fun t => s * (C₁ * Real.exp (-c₁ * t) + Real.exp (-w * |t - T|))) (Ioi (0 : ℝ)) :=
    (((integrable_exp_rate hc₁).const_mul C₁).add hint_abs).const_mul s
  have hdom_val : ∫ t in Ioi (0 : ℝ), s * (C₁ * Real.exp (-c₁ * t) + Real.exp (-w * |t - T|)) ≤
      s * (C₁ / c₁ + 2 / w) := by
    rw [integral_const_mul, integral_add ((integrable_exp_rate hc₁).const_mul C₁) hint_abs,
      integral_const_mul, integral_exp_rate hc₁]
    have : C₁ * c₁⁻¹ = C₁ / c₁ := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left (by linarith) hs.le
  have hps_le : ∀ t > 0, (1 + s * t) * expChannelPdf s t ≤ s := by
    intro t ht
    unfold expChannelPdf
    have h1 : 1 + s * t ≤ Real.exp (s * t) := by linarith [Real.add_one_le_exp (s * t)]
    have h2 : (1 + s * t) * Real.exp (-s * t) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg (-s * t))
      rwa [← Real.exp_add, show s * t + -s * t = 0 by ring, Real.exp_zero] at this
    calc (1 + s * t) * (s * Real.exp (-s * t)) = s * ((1 + s * t) * Real.exp (-s * t)) := by ring
      _ ≤ s * 1 := mul_le_mul_of_nonneg_left h2 hs.le
      _ = s := mul_one s
  have hint_R1 : IntegrableOn (fun t => R t * expChannelPdf s t) (Ioi (0 : ℝ)) := by
    refine hdom_R.mono' (hR_meas.mul (by unfold expChannelPdf; fun_prop)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    obtain ⟨h0, hle⟩ := hR_bd t ht
    have hp_nn : 0 ≤ expChannelPdf s t := by unfold expChannelPdf; positivity
    rw [Real.norm_of_nonneg (mul_nonneg h0 hp_nn)]
    have hp_le : expChannelPdf s t ≤ s := by
      have := hps_le t ht; nlinarith [mul_nonneg (mul_nonneg hs.le ht.le) hp_nn]
    calc R t * expChannelPdf s t ≤ (C₁ * Real.exp (-c₁ * t) + Real.exp (-w * |t - T|)) * s :=
          mul_le_mul hle hp_le hp_nn (by positivity)
      _ = s * (C₁ * Real.exp (-c₁ * t) + Real.exp (-w * |t - T|)) := mul_comm _ _
  have hint_R2 : IntegrableOn (fun t => R t * (s * t - 1) * expChannelPdf s t) (Ioi (0 : ℝ)) := by
    refine hdom_R.mono' ((hR_meas.mul (by fun_prop)).mul (by unfold expChannelPdf; fun_prop)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    obtain ⟨h0, hle⟩ := hR_bd t ht
    have hp_nn : 0 ≤ expChannelPdf s t := by unfold expChannelPdf; positivity
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg hp_nn]
    have habs_st : |s * t - 1| ≤ 1 + s * t := by
      rw [abs_le]; constructor <;> linarith [mul_nonneg hs.le ht.le]
    calc R t * |s * t - 1| * expChannelPdf s t
        ≤ (C₁ * Real.exp (-c₁ * t) + Real.exp (-w * |t - T|)) * ((1 + s * t) * expChannelPdf s t) := by
          rw [mul_assoc]
          exact mul_le_mul hle (mul_le_mul_of_nonneg_right habs_st hp_nn)
            (mul_nonneg (abs_nonneg _) hp_nn) (by positivity)
      _ ≤ (C₁ * Real.exp (-c₁ * t) + Real.exp (-w * |t - T|)) * s :=
          mul_le_mul_of_nonneg_left (hps_le t ht) (by positivity)
      _ = s * (C₁ * Real.exp (-c₁ * t) + Real.exp (-w * |t - T|)) := mul_comm _ _
  have hE1_bd : |∫ t in Ioi (0 : ℝ), R t * expChannelPdf s t| ≤ s * (C₁ / c₁ + 2 / w) := by
    refine (abs_integral_le_integral_abs).trans ((setIntegral_mono_on hint_R1.abs hdom_R measurableSet_Ioi fun t ht => ?_).trans hdom_val)
    obtain ⟨h0, hle⟩ := hR_bd t ht
    have hp_nn : 0 ≤ expChannelPdf s t := by unfold expChannelPdf; positivity
    have hp_le : expChannelPdf s t ≤ s := by
      have := hps_le t ht; nlinarith [mul_nonneg (mul_nonneg hs.le ht.le) hp_nn]
    rw [abs_of_nonneg (mul_nonneg h0 hp_nn)]
    calc R t * expChannelPdf s t ≤ (C₁ * Real.exp (-c₁ * t) + Real.exp (-w * |t - T|)) * s :=
          mul_le_mul hle hp_le hp_nn (by positivity)
      _ = s * (C₁ * Real.exp (-c₁ * t) + Real.exp (-w * |t - T|)) := mul_comm _ _
  have hE2_bd : |∫ t in Ioi (0 : ℝ), R t * (s * t - 1) * expChannelPdf s t| ≤ s * (C₁ / c₁ + 2 / w) := by
    refine (abs_integral_le_integral_abs).trans ((setIntegral_mono_on hint_R2.abs hdom_R measurableSet_Ioi fun t ht => ?_).trans hdom_val)
    obtain ⟨h0, hle⟩ := hR_bd t ht
    have hp_nn : 0 ≤ expChannelPdf s t := by unfold expChannelPdf; positivity
    have habs_st : |s * t - 1| ≤ 1 + s * t := by
      rw [abs_le]; constructor <;> linarith [mul_nonneg hs.le ht.le]
    rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg hp_nn]
    calc R t * |s * t - 1| * expChannelPdf s t
        ≤ (C₁ * Real.exp (-c₁ * t) + Real.exp (-w * |t - T|)) * ((1 + s * t) * expChannelPdf s t) := by
          rw [mul_assoc]
          exact mul_le_mul hle (mul_le_mul_of_nonneg_right habs_st hp_nn)
            (mul_nonneg (abs_nonneg _) hp_nn) (by positivity)
      _ ≤ (C₁ * Real.exp (-c₁ * t) + Real.exp (-w * |t - T|)) * s :=
          mul_le_mul_of_nonneg_left (hps_le t ht) (by positivity)
      _ = s * (C₁ * Real.exp (-c₁ * t) + Real.exp (-w * |t - T|)) := mul_comm _ _
  -- Exact integrals of the 3 main terms against p_s(t) and (s t - 1) p_s(t)
  have hU_eq1 : ∫ t in Ioi (0 : ℝ), U_full t * expChannelPdf s t = 0 := by
    have heq : (fun t => U_full t * expChannelPdf s t) =
        fun t => s * (Real.exp (-s * t) * U_full t) := by
      ext t; unfold expChannelPdf; ring
    rw [heq, integral_const_mul]
    change s * contactLaplace (Fin.snoc a_per b) (Fin.snoc r_per s) lam s = 0
    rw [hLs, mul_zero]
  have hU_eq2 : ∫ t in Ioi (0 : ℝ), U_full t * (s * t - 1) * expChannelPdf s t = 0 := by
    have hL' := deriv_contactLaplace_eq_neg_integral (r := Fin.snoc r_per s) ha_snoc lam hs
    rw [hL's] at hL'
    have hzero_t : ∫ t in Ioi (0 : ℝ), t * Real.exp (-s * t) * U_full t = 0 := by linarith
    have heq : (fun t => U_full t * (s * t - 1) * expChannelPdf s t) =
        fun t => s ^ 2 * (t * Real.exp (-s * t) * U_full t) - s * (Real.exp (-s * t) * U_full t) := by
      ext t; unfold expChannelPdf; ring
    rw [heq, integral_sub ((integrable_time_exp_contactIntegrand ha_snoc lam hs).const_mul _)
      ((integrable_exp_contactIntegrand ha_snoc lam hs).const_mul _),
      integral_const_mul, integral_const_mul, hzero_t]
    change s ^ 2 * 0 - s * contactLaplace (Fin.snoc a_per b) (Fin.snoc r_per s) lam s = 0
    rw [hLs]; ring
  -- Evaluate the 3 main terms for eq 1: ∫ (log(a t) - d₀ t + w max(t-T,0)) p_s(t) dt = A - d₀/s + (w/s) e^{-k}
  have hmain1 : ∫ t in Ioi (0 : ℝ), (Real.log (a * t) - d₀ * t + w * max (t - T) 0) * expChannelPdf s t =
      A - d₀ / s + (w / s) * Real.exp (-k) := by
    have h1 : IntegrableOn (fun t => Real.log (a * t) * expChannelPdf s t) (Ioi (0 : ℝ)) := by
      have heq : ∀ t ∈ Ioi (0 : ℝ), Real.log (a * t) * expChannelPdf s t =
          (s * Real.log a) * Real.exp (-s * t) + s * (Real.exp (-s * t) * Real.log t) := by
        intro t ht; unfold expChannelPdf; rw [Real.log_mul ha_pos.ne' (Set.mem_Ioi.mp ht).ne']; ring
      have htmp : IntegrableOn (fun t => (s * Real.log a) * Real.exp (-s * t) +
          s * (Real.exp (-s * t) * Real.log t)) (Ioi (0 : ℝ)) :=
        ((integrable_exp_rate hs).const_mul _).add ((integrable_log_exp_rate hs).const_mul s)
      exact htmp.congr_fun (fun t ht => (heq t ht).symm) measurableSet_Ioi
    have h2 : IntegrableOn (fun t => (d₀ * t) * expChannelPdf s t) (Ioi (0 : ℝ)) := by
      have heq : (fun t => (d₀ * t) * expChannelPdf s t) = fun t => (d₀ * s) * (Real.exp (-s * t) * t) := by
        ext t; unfold expChannelPdf; ring
      rw [heq]; exact (integrable_time_exp_rate hs).const_mul _
    have h3 : IntegrableOn (fun t => (w * max (t - T) 0) * expChannelPdf s t) (Ioi (0 : ℝ)) := by
      have hdom : IntegrableOn (fun t => (w * s) * (Real.exp (-s * t) * t)) (Ioi (0 : ℝ)) :=
        (integrable_time_exp_rate hs).const_mul _
      refine hdom.mono' (by unfold expChannelPdf; fun_prop : Measurable _).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hmax : 0 ≤ max (t - T) 0 ∧ max (t - T) 0 ≤ t := ⟨le_max_right _ _, max_le (by linarith) (Set.mem_Ioi.mp ht).le⟩
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hw_pos.le hmax.1) (by unfold expChannelPdf; positivity))]
      unfold expChannelPdf
      calc w * max (t - T) 0 * (s * Real.exp (-s * t)) ≤ w * t * (s * Real.exp (-s * t)) := by gcongr; exact hmax.2
        _ = w * s * (Real.exp (-s * t) * t) := by ring
    have hI1 : ∫ t in Ioi (0 : ℝ), Real.log (a * t) * expChannelPdf s t = A := by
      rw [setIntegral_congr_fun measurableSet_Ioi fun t ht => by
        show Real.log (a * t) * expChannelPdf s t =
          (s * Real.log a) * Real.exp (-s * t) + s * (Real.exp (-s * t) * Real.log t)
        unfold expChannelPdf; rw [Real.log_mul ha_pos.ne' (Set.mem_Ioi.mp ht).ne']; ring]
      rw [integral_add ((integrable_exp_rate hs).const_mul _) ((integrable_log_exp_rate hs).const_mul s),
        integral_const_mul, integral_const_mul, integral_exp_rate hs, integral_log_exp_rate hs]
      dsimp [A]; rw [one_div, Real.log_inv]; field_simp [hs.ne']; ring
    have hI2 : ∫ t in Ioi (0 : ℝ), (d₀ * t) * expChannelPdf s t = d₀ / s := by
      have heq : (fun t => (d₀ * t) * expChannelPdf s t) = fun t => (d₀ * s) * (Real.exp (-s * t) * t) := by
        ext t; unfold expChannelPdf; ring
      rw [heq, integral_const_mul, integral_time_exp_rate hs]; field_simp [hs.ne']
    have hI3 : ∫ t in Ioi (0 : ℝ), (w * max (t - T) 0) * expChannelPdf s t = (w / s) * Real.exp (-k) := by
      have heq : (fun t => (w * max (t - T) 0) * expChannelPdf s t) =
          fun t => w * (max (t - T) 0 * expChannelPdf s t) := by ext t; ring
      rw [heq, integral_const_mul, hinge_integral_val hs hT_nn]
      dsimp [k]; rw [neg_mul]; ring
    have hsplit : (fun t => (Real.log (a * t) - d₀ * t + w * max (t - T) 0) * expChannelPdf s t) =
        fun t => (Real.log (a * t) * expChannelPdf s t - (d₀ * t) * expChannelPdf s t) +
          (w * max (t - T) 0) * expChannelPdf s t := by ext t; ring
    have h12 : IntegrableOn (fun t => Real.log (a * t) * expChannelPdf s t - (d₀ * t) * expChannelPdf s t) (Ioi (0 : ℝ)) :=
      h1.sub h2
    rw [hsplit, integral_add h12 h3, integral_sub h1 h2, hI1, hI2, hI3]
  -- Evaluate the 3 main terms for eq 2: ∫ (log(a t) - d₀ t + w max(t-T,0)) (s t - 1) p_s(t) dt = 1 - d₀/s + (1+k)(w/s) e^{-k}
  have hmain2 : ∫ t in Ioi (0 : ℝ),
      (Real.log (a * t) - d₀ * t + w * max (t - T) 0) * (s * t - 1) * expChannelPdf s t =
      1 - d₀ / s + (1 + k) * (w / s) * Real.exp (-k) := by
    obtain ⟨hint_tlog, hval_tlog⟩ := integral_time_log_exp_rate hs
    have ha1 : IntegrableOn (fun t => (s ^ 2 * Real.log a) * (Real.exp (-s * t) * t)) (Ioi (0 : ℝ)) :=
      (integrable_time_exp_rate hs).const_mul _
    have ha2 : IntegrableOn (fun t => (s * Real.log a) * Real.exp (-s * t)) (Ioi (0 : ℝ)) :=
      (integrable_exp_rate hs).const_mul _
    have ha3 : IntegrableOn (fun t => s ^ 2 * (t * Real.exp (-s * t) * Real.log t)) (Ioi (0 : ℝ)) :=
      hint_tlog.const_mul _
    have ha4 : IntegrableOn (fun t => s * (Real.exp (-s * t) * Real.log t)) (Ioi (0 : ℝ)) :=
      (integrable_log_exp_rate hs).const_mul _
    have h1 : IntegrableOn (fun t => Real.log (a * t) * (s * t - 1) * expChannelPdf s t) (Ioi (0 : ℝ)) := by
      have heq : ∀ t ∈ Ioi (0 : ℝ), Real.log (a * t) * (s * t - 1) * expChannelPdf s t =
          (s ^ 2 * Real.log a) * (Real.exp (-s * t) * t) - (s * Real.log a) * Real.exp (-s * t) +
          s ^ 2 * (t * Real.exp (-s * t) * Real.log t) - s * (Real.exp (-s * t) * Real.log t) := by
        intro t ht; unfold expChannelPdf; rw [Real.log_mul ha_pos.ne' (Set.mem_Ioi.mp ht).ne']; ring
      have htmp : IntegrableOn (fun t =>
          (s ^ 2 * Real.log a) * (Real.exp (-s * t) * t) - (s * Real.log a) * Real.exp (-s * t) +
          s ^ 2 * (t * Real.exp (-s * t) * Real.log t) - s * (Real.exp (-s * t) * Real.log t)) (Ioi (0 : ℝ)) :=
        ((ha1.sub ha2).add ha3).sub ha4
      exact htmp.congr_fun (fun t ht => (heq t ht).symm) measurableSet_Ioi
    have h2 : IntegrableOn (fun t => (d₀ * t) * (s * t - 1) * expChannelPdf s t) (Ioi (0 : ℝ)) := by
      have heq : (fun t => (d₀ * t) * (s * t - 1) * expChannelPdf s t) =
          fun t => (d₀ * s ^ 2) * (t ^ 2 * Real.exp (-s * t)) - (d₀ * s) * (Real.exp (-s * t) * t) := by
        ext t; unfold expChannelPdf; ring
      rw [heq]; exact ((integrable_pow_mul_exp_rate 2 hs).const_mul _).sub ((integrable_time_exp_rate hs).const_mul _)
    have h3 : IntegrableOn (fun t => (w * max (t - T) 0) * (s * t - 1) * expChannelPdf s t) (Ioi (0 : ℝ)) := by
      have hdom : IntegrableOn (fun t => (w * s ^ 2) * (t ^ 2 * Real.exp (-s * t)) +
          (w * s) * (Real.exp (-s * t) * t)) (Ioi (0 : ℝ)) :=
        ((integrable_pow_mul_exp_rate 2 hs).const_mul _).add ((integrable_time_exp_rate hs).const_mul _)
      refine hdom.mono' (by unfold expChannelPdf; fun_prop : Measurable _).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hmax : 0 ≤ max (t - T) 0 ∧ max (t - T) 0 ≤ t := ⟨le_max_right _ _, max_le (by linarith) (Set.mem_Ioi.mp ht).le⟩
      have habs_st : |s * t - 1| ≤ s * t + 1 := by rw [abs_le]; constructor <;> linarith [mul_nonneg hs.le (Set.mem_Ioi.mp ht).le]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (mul_nonneg hw_pos.le hmax.1),
        abs_of_nonneg (by unfold expChannelPdf; positivity : 0 ≤ expChannelPdf s t)]
      unfold expChannelPdf
      calc w * max (t - T) 0 * |s * t - 1| * (s * Real.exp (-s * t))
          ≤ w * t * (s * t + 1) * (s * Real.exp (-s * t)) := by
            gcongr
            · exact mul_nonneg hw_pos.le (Set.mem_Ioi.mp ht).le
            · exact hmax.2
        _ = w * s ^ 2 * (t ^ 2 * Real.exp (-s * t)) + w * s * (Real.exp (-s * t) * t) := by ring
    have hI1 : ∫ t in Ioi (0 : ℝ), Real.log (a * t) * (s * t - 1) * expChannelPdf s t = 1 := by
      rw [setIntegral_congr_fun measurableSet_Ioi fun t ht => by
        show Real.log (a * t) * (s * t - 1) * expChannelPdf s t =
          (s ^ 2 * Real.log a) * (Real.exp (-s * t) * t) - (s * Real.log a) * Real.exp (-s * t) +
          s ^ 2 * (t * Real.exp (-s * t) * Real.log t) - s * (Real.exp (-s * t) * Real.log t)
        unfold expChannelPdf; rw [Real.log_mul ha_pos.ne' (Set.mem_Ioi.mp ht).ne']; ring]
      have ha12 : IntegrableOn (fun t => (s ^ 2 * Real.log a) * (Real.exp (-s * t) * t) -
          (s * Real.log a) * Real.exp (-s * t)) (Ioi (0 : ℝ)) := ha1.sub ha2
      have ha123 : IntegrableOn (fun t => (s ^ 2 * Real.log a) * (Real.exp (-s * t) * t) -
          (s * Real.log a) * Real.exp (-s * t) +
          s ^ 2 * (t * Real.exp (-s * t) * Real.log t)) (Ioi (0 : ℝ)) := ha12.add ha3
      rw [integral_sub ha123 ha4, integral_add ha12 ha3, integral_sub ha1 ha2,
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
        integral_time_exp_rate hs, integral_exp_rate hs, hval_tlog, integral_log_exp_rate hs]
      field_simp [hs.ne']; ring
    have hI2 : ∫ t in Ioi (0 : ℝ), (d₀ * t) * (s * t - 1) * expChannelPdf s t = d₀ / s := by
      have hint_u2 : ∫ t in Ioi (0 : ℝ), t ^ 2 * Real.exp (-s * t) = 2 / s ^ 3 := by
        have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 3) (by norm_num) hs
        have hG : Real.Gamma 3 = 2 := by
          rw [show (3 : ℝ) = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
        rw [hG] at h
        convert h using 1
        · refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
          rw [show (3 : ℝ) - 1 = (2 : ℕ) by norm_num, Real.rpow_natCast, neg_mul]
        · rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]; ring
      have heq : (fun t => (d₀ * t) * (s * t - 1) * expChannelPdf s t) =
          fun t => (d₀ * s ^ 2) * (t ^ 2 * Real.exp (-s * t)) - (d₀ * s) * (Real.exp (-s * t) * t) := by
        ext t; unfold expChannelPdf; ring
      rw [heq, integral_sub ((integrable_pow_mul_exp_rate 2 hs).const_mul _) ((integrable_time_exp_rate hs).const_mul _),
        integral_const_mul, integral_const_mul, hint_u2, integral_time_exp_rate hs]
      field_simp [hs.ne']; ring
    have hI3 : ∫ t in Ioi (0 : ℝ), (w * max (t - T) 0) * (s * t - 1) * expChannelPdf s t =
        (1 + k) * (w / s) * Real.exp (-k) := by
      have heq : (fun t => (w * max (t - T) 0) * (s * t - 1) * expChannelPdf s t) =
          fun t => w * (max (t - T) 0 * (s * t - 1) * expChannelPdf s t) := by ext t; ring
      rw [heq, integral_const_mul, hinge_integral_deriv hs hT_nn]
      dsimp [k]; rw [neg_mul]; ring
    have hsplit : (fun t => (Real.log (a * t) - d₀ * t + w * max (t - T) 0) * (s * t - 1) * expChannelPdf s t) =
        fun t => (Real.log (a * t) * (s * t - 1) * expChannelPdf s t - (d₀ * t) * (s * t - 1) * expChannelPdf s t) +
          (w * max (t - T) 0) * (s * t - 1) * expChannelPdf s t := by ext t; ring
    have h12 : IntegrableOn (fun t => Real.log (a * t) * (s * t - 1) * expChannelPdf s t -
        (d₀ * t) * (s * t - 1) * expChannelPdf s t) (Ioi (0 : ℝ)) := h1.sub h2
    rw [hsplit, integral_add h12 h3, integral_sub h1 h2, hI1, hI2, hI3]
  -- Connect U_full = main + R
  have hU1_int : IntegrableOn (fun t => U_full t * expChannelPdf s t) (Ioi (0 : ℝ)) := by
    have heq : (fun t => U_full t * expChannelPdf s t) = fun t => s * (Real.exp (-s * t) * U_full t) := by
      ext t; unfold expChannelPdf; ring
    rw [heq]; exact (integrable_exp_contactIntegrand ha_snoc lam hs).const_mul s
  have hU2_int : IntegrableOn (fun t => U_full t * (s * t - 1) * expChannelPdf s t) (Ioi (0 : ℝ)) := by
    have heq : (fun t => U_full t * (s * t - 1) * expChannelPdf s t) =
        fun t => s ^ 2 * (t * Real.exp (-s * t) * U_full t) - s * (Real.exp (-s * t) * U_full t) := by
      ext t; unfold expChannelPdf; ring
    rw [heq]
    exact ((integrable_time_exp_contactIntegrand ha_snoc lam hs).const_mul _).sub
      ((integrable_exp_contactIntegrand ha_snoc lam hs).const_mul _)
  have hdiff1 : d₀ / s - (A + (w / s) * Real.exp (-k)) = ∫ t in Ioi (0 : ℝ), R t * expChannelPdf s t := by
    have heq : (fun t => R t * expChannelPdf s t) =
        fun t => U_full t * expChannelPdf s t -
          (Real.log (a * t) - d₀ * t + w * max (t - T) 0) * expChannelPdf s t := by
      ext t; dsimp [R]; ring
    rw [heq, integral_sub hU1_int (by
      have heq2 : (fun t => (Real.log (a * t) - d₀ * t + w * max (t - T) 0) * expChannelPdf s t) =
          fun t => U_full t * expChannelPdf s t - R t * expChannelPdf s t := by ext t; dsimp [R]; ring
      rw [heq2]; exact hU1_int.sub hint_R1), hU_eq1, hmain1]
    ring
  have hdiff2 : d₀ / s - (1 + (1 + k) * (w / s) * Real.exp (-k)) =
      ∫ t in Ioi (0 : ℝ), R t * (s * t - 1) * expChannelPdf s t := by
    have heq : (fun t => R t * (s * t - 1) * expChannelPdf s t) =
        fun t => U_full t * (s * t - 1) * expChannelPdf s t -
          (Real.log (a * t) - d₀ * t + w * max (t - T) 0) * (s * t - 1) * expChannelPdf s t := by
      ext t; dsimp [R]; ring
    rw [heq, integral_sub hU2_int (by
      have heq2 : (fun t => (Real.log (a * t) - d₀ * t + w * max (t - T) 0) * (s * t - 1) * expChannelPdf s t) =
          fun t => U_full t * (s * t - 1) * expChannelPdf s t - R t * (s * t - 1) * expChannelPdf s t := by
        ext t; dsimp [R]; ring
      rw [heq2]; exact hU2_int.sub hint_R2), hU_eq2, hmain2]
    ring
  rw [hdiff1, hdiff2]
  exact ⟨hE1_bd, hE2_bd⟩

/-- **Theorem 3 (Part 2 — Incoming-Atom Asymptotics for the Actual Optimal Law):**
Approaching any transition power `P_m > 0` from above (`P → 𝓝[>] P_m`), let `λ₀ = C'(P_m)`,
`δ(P) = r_m^{cont}(C'(P)) - C'(P)`, `s(P) = r_{m+1}(P)`, and `p(P) = p_{m+1}(P)`. Then:
1. `s(P) / (δ(P) / log(1 / δ(P))) → 1`, and
2. `log(1 / p(P)) / ((λ₀ / δ(P)) * (log(1 / δ(P)))²) → 1`. -/
theorem theorem_3_part2_actual (opt : CitedOptimalLaw)
    {P_m : ℝ} (hPm : 0 < P_m)
    (hr_last : (opt.law P_m hPm).r
      ⟨opt.card P_m - 1, by have := optimal_card_ge_two opt hPm; omega⟩ =
      deriv rayleighCapacity P_m)
    {branch : ℝ → ContactParams (opt.card P_m)}
    {v₀ : ContactParams (opt.card P_m)}
    (hbr_at : branch (deriv rayleighCapacity P_m) =
      packContactParams (optimal_card_ge_two opt hPm) (optCoeffs opt hPm) (opt.law P_m hPm).r)
    (hbr_deriv : HasStrictDerivAt branch v₀ (deriv rayleighCapacity P_m))
    (hbr_sol : ∀ᶠ lam in 𝓝 (deriv rayleighCapacity P_m),
      contactMap (optimal_card_ge_two opt hPm) (branch lam, lam) = 0)
    (hbr_lip : ∃ C_lip > 0, ∀ᶠ p in 𝓝 (packContactParams (optimal_card_ge_two opt hPm)
        (optCoeffs opt hPm) (opt.law P_m hPm).r, deriv rayleighCapacity P_m),
      ‖p.1 - branch p.2‖ ≤ C_lip * ‖contactMap (optimal_card_ge_two opt hPm) p‖) :
    let m := opt.card P_m
    let hm := optimal_card_ge_two opt hPm
    let lam₀ := deriv rayleighCapacity P_m
    let δ : ℝ → ℝ := fun P => rOf hm (branch (deriv rayleighCapacity P)) ⟨m - 1, by omega⟩ -
      deriv rayleighCapacity P
    let s : ℝ → ℝ := fun P => if h : 0 < P then
      (opt.law P h).r ⟨opt.card P - 1, by have := optimal_card_ge_two opt h; omega⟩ else 0
    let p_in : ℝ → ℝ := fun P => if h : 0 < P then
      (opt.law P h).p ⟨opt.card P - 1, by have := optimal_card_ge_two opt h; omega⟩ else 0
    Tendsto (fun P => s P / (δ P / Real.log (1 / δ P))) (𝓝[>] P_m) (𝓝 1) ∧
    Tendsto (fun P => Real.log (1 / p_in P) / (lam₀ / δ P * (Real.log (1 / δ P)) ^ 2)) (𝓝[>] P_m) (𝓝 1) := by
  intro m hm lam₀ δ s p_in
  have hlam₀_pos : 0 < lam₀ := deriv_rayleighCapacity_pos opt hPm
  let a₀ := optCoeffs opt hPm
  let r₀ := (opt.law P_m hPm).r
  have ha₀_pos : ∀ i, 0 < a₀ i := optCoeffs_pos opt hPm
  have hr₀_anti : StrictAnti r₀ := (opt.law P_m hPm).hr_anti
  have hr₀_zero : r₀ ⟨0, by omega⟩ = 1 := (opt.law P_m hPm).hr_zero_atom (by omega)
  -- Auxiliary functions on (0, ∞)
  let d₀ : ℝ → ℝ := fun P => if h : 0 < P ∧ opt.card P = m + 1 then
    (opt.law P h.1).r ⟨m - 1, by omega⟩ - deriv rayleighCapacity P else 0
  let a_last : ℝ → ℝ := fun P => if h : 0 < P ∧ opt.card P = m + 1 then
    optCoeffs opt h.1 ⟨m - 1, by omega⟩ else 1
  let r_last : ℝ → ℝ := fun P => if h : 0 < P ∧ opt.card P = m + 1 then
    (opt.law P h.1).r ⟨m - 1, by omega⟩ else 1
  let b : ℝ → ℝ := fun P => if h : 0 < P ∧ opt.card P = m + 1 then
    optCoeffs opt h.1 ⟨m, by omega⟩ else 0
  let w : ℝ → ℝ := fun P => r_last P - s P
  let T : ℝ → ℝ := fun P => Real.log (a_last P / b P) / w P
  let k : ℝ → ℝ := fun P => s P * T P
  let A : ℝ → ℝ := fun P => Real.log (1 / s P) + Real.log (a_last P) - eulerLogConstant
  -- Step 1: Collect basic eventual properties on 𝓝[>] P_m
  obtain ⟨ε_jump, hε_jump_pos, hjump⟩ :=
    ((hasLocalUnitJumpDichotomy_actual opt).2 P_m hPm).mpr hr_last
  have hcard_ev : ∀ᶠ P in 𝓝[>] P_m, 0 < P ∧ opt.card P = m + 1 := by
    filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right P_m hε_jump_pos)] with P hP
    exact ⟨lt_trans hPm hP.1, hjump P hP⟩
  have hs_pos : ∀ᶠ P in 𝓝[>] P_m, 0 < s P := by
    filter_upwards [hcard_ev] with P ⟨hP, _⟩
    simp only [s, hP, ↓reduceDIte]; exact (opt.law P hP).hr_pos _
  have hs_zero : Tendsto s (𝓝[>] P_m) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hcard_ev, nhdsWithin_le_nhds (local_stability_contacts opt hPm hε)] with P ⟨hP, hcard⟩ hstab
    obtain ⟨_, _, _, hinc⟩ := hstab
    obtain ⟨hs_lt, _⟩ := hinc hcard
    simp only [s, hP, ↓reduceDIte, Real.dist_eq, sub_zero, abs_of_pos ((opt.law P hP).hr_pos _)]
    have hidx : (⟨opt.card P - 1, by have := optimal_card_ge_two opt hP; omega⟩ : Fin (opt.card P)) =
        ⟨m, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx]; exact hs_lt
  have hlam_tend : Tendsto (deriv rayleighCapacity) (𝓝[>] P_m) (𝓝 lam₀) :=
    ((continuousOn_deriv_rayleighCapacity opt P_m hPm).continuousAt (isOpen_Ioi.mem_nhds hPm)).tendsto.mono_left nhdsWithin_le_nhds
  have ha_tend : Tendsto a_last (𝓝[>] P_m) (𝓝 (a₀ ⟨m - 1, by omega⟩)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hcard_ev, nhdsWithin_le_nhds (local_stability_contacts opt hPm hε)] with P ⟨hP, hcard⟩ hstab
    obtain ⟨_, _, hclose, _⟩ := hstab
    obtain ⟨_, _, _, ha_c⟩ := hclose ⟨m - 1, by omega⟩
    simp only [a_last, hP, hcard, and_self, ↓reduceDIte, Real.dist_eq]
    exact ha_c
  have hr_tend : Tendsto r_last (𝓝[>] P_m) (𝓝 lam₀) := by
    have hr0_eq : r₀ ⟨m - 1, by omega⟩ = lam₀ := hr_last
    rw [← hr0_eq, Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hcard_ev, nhdsWithin_le_nhds (local_stability_contacts opt hPm hε)] with P ⟨hP, hcard⟩ hstab
    obtain ⟨_, _, hclose, _⟩ := hstab
    obtain ⟨_, hr_c, _, _⟩ := hclose ⟨m - 1, by omega⟩
    simp only [r_last, hP, hcard, and_self, ↓reduceDIte, Real.dist_eq]
    exact hr_c
  have hw_tend : Tendsto w (𝓝[>] P_m) (𝓝 lam₀) := by
    simpa [sub_zero] using hr_tend.sub hs_zero
  have hd₀_zero : Tendsto d₀ (𝓝[>] P_m) (𝓝 0) := by
    have hsub := hr_tend.sub hlam_tend
    rw [sub_self] at hsub
    refine hsub.congr' ?_
    filter_upwards [hcard_ev] with P ⟨hP, hcard⟩
    simp [d₀, r_last, hP, hcard]
  have hd₀_pos : ∀ᶠ P in 𝓝[>] P_m, 0 < d₀ P := by
    filter_upwards [hcard_ev] with P ⟨hP, hcard⟩
    simp only [d₀, hP, hcard, and_self, ↓reduceDIte]
    have hsat := contact_saturation (optimal_card_ge_two opt hP) (optCoeffs_pos opt hP)
      (opt.law P hP).hr_anti ((opt.law P hP).hr_zero_atom (by omega)) (opt.law P hP).hr_pos
      (optimal_contactLaplace_kkt opt hP).2.2
    have hidx : (⟨opt.card P - 2, by have := optimal_card_ge_two opt hP; omega⟩ : Fin (opt.card P)) =
        ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    have h1 := hsat.1
    rw [hidx] at h1; linarith
  -- δ(P) > 0 eventually on 𝓝[>] P_m (from Theorem 2: crossing slope v_m < 1)
  have hv_lt1 : drOfCLM hm v₀ ⟨m - 1, by omega⟩ < 1 :=
    crossing_direction_lt_one_actual hm ha₀_pos hr₀_anti hr₀_zero (opt.law P_m hPm).hr_pos
      hlam₀_pos hr_last (optimal_contactLaplace_kkt opt hPm).2.2 hbr_at hbr_deriv hbr_sol
  have hδ_pos : ∀ᶠ P in 𝓝[>] P_m, 0 < δ P := by
    let f : ℝ → ℝ := fun lam => rOf hm (branch lam) ⟨m - 1, by omega⟩ - lam
    have hf0 : f lam₀ = 0 := by
      have hrm : r₀ ⟨m - 1, by omega⟩ = lam₀ := hr_last
      dsimp [f]; rw [hbr_at, rOf_packContactParams hm hr₀_zero, hrm, sub_self]
    have hf_deriv : HasDerivAt f (drOfCLM hm v₀ ⟨m - 1, by omega⟩ - 1) lam₀ := by
      have h1 : HasDerivAt (fun lam => rOf hm (branch lam) ⟨m - 1, by omega⟩)
          (drOfCLM hm v₀ ⟨m - 1, by omega⟩) lam₀ := by
        let proj : ContactParams m →L[ℝ] ℝ := (ContinuousLinearMap.proj (⟨m - 1, by omega⟩ : Fin m)).comp (drOfCLM hm)
        have hcomp := (proj.hasFDerivAt.comp_hasDerivAt lam₀ hbr_deriv.hasDerivAt)
        refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun lam => ?_)
        dsimp [proj, drOfCLM, rOf]
        split_ifs with h0
        · exfalso; omega
        · rfl
      exact h1.sub (hasDerivAt_id lam₀)
    have hslope := hasDerivAt_iff_tendsto_slope.mp hf_deriv
    have hlt_lam : ∀ᶠ lam in 𝓝[<] lam₀, 0 < f lam := by
      have hev := (hslope.mono_left (nhdsWithin_mono lam₀ (show Iio lam₀ ⊆ {lam₀}ᶜ from fun x hx => ne_of_lt hx))).eventually (gt_mem_nhds (sub_neg.mpr hv_lt1))
      filter_upwards [hev, self_mem_nhdsWithin] with lam hlam_sl hlam_lt
      rw [slope_def_field, hf0, sub_zero, div_neg_iff] at hlam_sl
      rcases hlam_sl with ⟨hpos, _⟩ | ⟨_, hpos⟩
      · exact hpos
      · linarith [show lam < lam₀ from hlam_lt]
    have hlam_left : Tendsto (deriv rayleighCapacity) (𝓝[>] P_m) (𝓝[<] lam₀) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨hlam_tend, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with P hP
      exact deriv_rayleighCapacity_strictAntiOn opt hPm (lt_trans hPm hP) hP
    exact hlam_left.eventually hlt_lam
  -- b(P) → 0⁺ and M(P) → M(P_m) > 0
  have hM_tend : Tendsto (optScaleM opt) (𝓝[>] P_m) (𝓝 (optScaleM opt P_m)) :=
    (tendsto_optScaleM opt hPm).mono_left nhdsWithin_le_nhds
  have hM₀_pos : 0 < optScaleM opt P_m := Real.exp_pos _
  have hb_zero : Tendsto b (𝓝[>] P_m) (𝓝 0) := by
    have hprod : Tendsto (fun P => optScaleM opt P * s P) (𝓝[>] P_m) (𝓝 0) := by
      simpa [mul_zero] using hM_tend.mul hs_zero
    refine squeeze_zero' ?_ ?_ hprod
    · filter_upwards [hcard_ev] with P ⟨hP, hcard⟩
      simp only [b, hP, hcard, and_self, ↓reduceDIte]
      exact (optCoeffs_pos opt hP _).le
    · filter_upwards [hcard_ev] with P ⟨hP, hcard⟩
      simp only [b, s, hP, hcard, and_self, ↓reduceDIte, optCoeffs, Nat.add_sub_cancel]
      have hp_le1 : (opt.law P hP).p ⟨m, by omega⟩ ≤ 1 := by
        rw [← (opt.law P hP).hp_sum]
        exact Finset.single_le_sum (fun i _ => ((opt.law P hP).hp_pos i).le) (Finset.mem_univ _)
      have hM_nn : 0 ≤ optScaleM opt P := (Real.exp_pos _).le
      have h1 := mul_le_mul_of_nonneg_left hp_le1 hM_nn
      rw [mul_one] at h1
      calc optScaleM opt P * ((opt.law P hP).p ⟨m, by omega⟩ * (opt.law P hP).r ⟨m, by omega⟩)
          = (optScaleM opt P * (opt.law P hP).p ⟨m, by omega⟩) * (opt.law P hP).r ⟨m, by omega⟩ := by ring
        _ ≤ optScaleM opt P * (opt.law P hP).r ⟨m, by omega⟩ :=
            mul_le_mul_of_nonneg_right h1 ((opt.law P hP).hr_pos _).le
  -- Step 2: Uniform hinge-pair inequalities eventually on 𝓝[>] P_m
  have hhinge_ev : ∃ C_err > 0, ∀ᶠ P in 𝓝[>] P_m,
      |d₀ P / s P - (A P + (w P / s P) * Real.exp (-k P))| ≤ C_err * s P ∧
      |d₀ P / s P - (1 + (1 + k P) * (w P / s P) * Real.exp (-k P))| ≤ C_err * s P := by
    -- Uniform exponential decay rate c₁ for faster persisting ratios
    let c₁ := (r₀ ⟨m - 2, by omega⟩ - r₀ ⟨m - 1, by omega⟩) / 2
    have hc₁_pos : 0 < c₁ := half_pos (sub_pos.mpr (hr₀_anti (Fin.mk_lt_mk.mpr (by omega))))
    let a_sum0 := ∑ i : Fin m, a₀ i
    let C₁ := (a_sum0 + m) / (a₀ ⟨m - 1, by omega⟩ / 2)
    have hsum0_pos : 0 < a_sum0 :=
      Finset.sum_pos (fun i _ => ha₀_pos i) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hC₁_pos : 0 < C₁ := div_pos (by linarith [Nat.cast_nonneg (α := ℝ) m])
      (half_pos (ha₀_pos ⟨m - 1, by omega⟩))
    let δ_st := min (min (c₁ / 2) (a₀ ⟨m - 1, by omega⟩ / 2)) 1
    have hδ_st_pos : 0 < δ_st := lt_min (lt_min (half_pos hc₁_pos) (half_pos (ha₀_pos ⟨m - 1, by omega⟩))) one_pos
    let C_err := C₁ / c₁ + 4 / lam₀
    refine ⟨C_err, by positivity, ?_⟩
    have ha_over_b_ge : ∀ᶠ P in 𝓝[>] P_m, 1 ≤ a_last P / b P := by
      have h1 : ∀ᶠ P in 𝓝[>] P_m, a₀ ⟨m - 1, by omega⟩ / 2 < a_last P :=
        ha_tend.eventually (lt_mem_nhds (half_lt_self (ha₀_pos ⟨m - 1, by omega⟩)))
      have h2 : ∀ᶠ P in 𝓝[>] P_m, b P < a₀ ⟨m - 1, by omega⟩ / 2 :=
        hb_zero.eventually (gt_mem_nhds (half_pos (ha₀_pos ⟨m - 1, by omega⟩)))
      filter_upwards [hcard_ev, h1, h2] with P ⟨hP, hcard⟩ ha_gt hb_lt
      have hb_p : 0 < b P := by simp only [b, hP, hcard, and_self, ↓reduceDIte]; exact optCoeffs_pos opt hP _
      exact (one_le_div hb_p).mpr (by linarith)
    have hw_ge : ∀ᶠ P in 𝓝[>] P_m, lam₀ / 2 ≤ w P :=
      hw_tend.eventually (le_mem_nhds (half_lt_self hlam₀_pos))
    filter_upwards [hcard_ev, nhdsWithin_le_nhds (local_stability_contacts opt hPm hδ_st_pos),
      ha_over_b_ge, hw_ge] with P ⟨hP, hcard⟩ hstab hab_ge hw_lb
    obtain ⟨_, _, hclose, _⟩ := hstab
    let a_per : Fin m → ℝ := fun i => optCoeffs opt hP ⟨i.1, by omega⟩
    let r_per : Fin m → ℝ := fun i => (opt.law P hP).r ⟨i.1, by omega⟩
    have hsnoc_a : Fin.snoc a_per (b P) = fun j : Fin (m + 1) => optCoeffs opt hP ⟨j.1, by omega⟩ := by
      ext j; refine Fin.lastCases ?_ ?_ j
      · simp [b, hP, hcard]
      · intro i; simp [a_per]
    have hsnoc_r : Fin.snoc r_per (s P) = fun j : Fin (m + 1) => (opt.law P hP).r ⟨j.1, by omega⟩ := by
      ext j; refine Fin.lastCases ?_ ?_ j
      · simp only [Fin.snoc_last, s, hP, ↓reduceDIte]
        congr 1; exact Fin.ext (by dsimp; omega)
      · intro i; simp [r_per]
    have hL_eq : contactLaplace (Fin.snoc a_per (b P)) (Fin.snoc r_per (s P)) (deriv rayleighCapacity P) =
        contactLaplace (optCoeffs opt hP) (opt.law P hP).r (deriv rayleighCapacity P) := by
      ext z; unfold contactLaplace contactIntegrand exponentialMixture
      congr 1; ext t; congr 2; congr 1
      rw [hsnoc_a, hsnoc_r]
      congr 1
      exact Fintype.sum_equiv (finCongr hcard.symm) _ _ fun j => rfl
    have hctP := (optimal_contactLaplace_kkt opt hP).2.2
    have hs_eq : s P = (opt.law P hP).r ⟨m, by omega⟩ := by
      simp only [s, hP, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp; omega)
    have hLs : contactLaplace (Fin.snoc a_per (b P)) (Fin.snoc r_per (s P)) (deriv rayleighCapacity P) (s P) = 0 := by
      rw [hL_eq, hs_eq]; exact hctP.1 ⟨m, by omega⟩
    have hL's : deriv (contactLaplace (Fin.snoc a_per (b P)) (Fin.snoc r_per (s P)) (deriv rayleighCapacity P)) (s P) = 0 := by
      rw [hL_eq, hs_eq]; exact hctP.2.1 ⟨m, by omega⟩ (by show 0 < m; omega)
    have hfast_bd : ∀ t > 0, ∑ i ∈ Finset.univ.erase (⟨m - 1, by omega⟩ : Fin m),
        (a_per i / a_per ⟨m - 1, by omega⟩) * Real.exp (-(r_per i - r_per ⟨m - 1, by omega⟩) * t) ≤
          C₁ * Real.exp (-c₁ * t) := by
      intro t ht
      have ha_last_ge : a₀ ⟨m - 1, by omega⟩ / 2 ≤ a_per ⟨m - 1, by omega⟩ := by
        obtain ⟨_, _, _, ha_c⟩ := hclose ⟨m - 1, by omega⟩
        have h1 := (abs_lt.mp ha_c).1
        have h2 : δ_st ≤ a₀ ⟨m - 1, by omega⟩ / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
        dsimp [a_per]; linarith
      calc ∑ i ∈ Finset.univ.erase (⟨m - 1, by omega⟩ : Fin m),
            (a_per i / a_per ⟨m - 1, by omega⟩) * Real.exp (-(r_per i - r_per ⟨m - 1, by omega⟩) * t)
          ≤ ∑ i ∈ Finset.univ.erase (⟨m - 1, by omega⟩ : Fin m),
              ((a₀ i + 1) / (a₀ ⟨m - 1, by omega⟩ / 2)) * Real.exp (-c₁ * t) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hi_lt : i.1 ≤ m - 2 := by
              have hne := (Finset.mem_erase.mp hi).1
              have : i.1 ≠ m - 1 := fun h => hne (Fin.ext h)
              omega
            obtain ⟨_, hr_i, _, ha_i⟩ := hclose i
            obtain ⟨_, hr_last_c, _, _⟩ := hclose ⟨m - 1, by omega⟩
            have hr_gap : c₁ ≤ r_per i - r_per ⟨m - 1, by omega⟩ := by
              have hr0_ge : r₀ ⟨m - 2, by omega⟩ ≤ r₀ i := by
                by_cases h : i = ⟨m - 2, by omega⟩
                · rw [h]
                · exact (hr₀_anti (Fin.mk_lt_mk.mpr (lt_of_le_of_ne hi_lt (by intro heq; exact h (Fin.ext heq))))).le
              have hδ1 : δ_st ≤ c₁ / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
              have h1 := (abs_lt.mp hr_i).1
              have h2 := (abs_lt.mp hr_last_c).2
              dsimp only [r_per, c₁] at *; linarith
            have ha_le : a_per i ≤ a₀ i + 1 := by
              have h1 := (abs_lt.mp ha_i).2
              have h2 : δ_st ≤ 1 := min_le_right _ _
              dsimp only [a_per]; linarith
            have hrhs_nn : 0 ≤ (a₀ i + 1) / (a₀ ⟨m - 1, by omega⟩ / 2) :=
              div_nonneg (by linarith [ha₀_pos i]) (half_pos (ha₀_pos ⟨m - 1, by omega⟩)).le
            refine mul_le_mul ?_ (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_nonneg _) hrhs_nn
            exact div_le_div₀ (by linarith [ha₀_pos i]) ha_le (half_pos (ha₀_pos ⟨m - 1, by omega⟩)) ha_last_ge
        _ ≤ (∑ i : Fin m, (a₀ i + 1) / (a₀ ⟨m - 1, by omega⟩ / 2)) * Real.exp (-c₁ * t) := by
            rw [← Finset.sum_mul]
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun i _ _ => by
              exact div_nonneg (by linarith [ha₀_pos i]) (half_pos (ha₀_pos ⟨m - 1, by omega⟩)).le
        _ = C₁ * Real.exp (-c₁ * t) := by
            congr 1; rw [← Finset.sum_div, Finset.sum_add_distrib]; simp [C₁, a_sum0]
    have hb_p : 0 < b P := by simp only [b, hP, hcard, and_self, ↓reduceDIte]; exact optCoeffs_pos opt hP _
    have hs_p : 0 < s P := by rw [hs_eq]; exact (opt.law P hP).hr_pos _
    have hs_lt_r : s P < r_per ⟨m - 1, by omega⟩ := by
      rw [hs_eq]; exact (opt.law P hP).hr_anti (Fin.mk_lt_mk.mpr (by omega))
    have hT_nn : 0 ≤ Real.log (a_per ⟨m - 1, by omega⟩ / b P) / (r_per ⟨m - 1, by omega⟩ - s P) := by
      have ha_eq : a_per ⟨m - 1, by omega⟩ = a_last P := by simp [a_per, a_last, hP, hcard]
      rw [ha_eq]
      exact div_nonneg (Real.log_nonneg hab_ge) (sub_pos.mpr hs_lt_r).le
    have hpair := hinge_pair_identities hm (a_per := a_per) (r_per := r_per)
      (fun i => optCoeffs_pos opt hP _)
      (fun i j hij => (opt.law P hP).hr_anti (Fin.mk_lt_mk.mpr hij))
      hb_p hs_p hC₁_pos hc₁_pos hs_lt_r hT_nn hfast_bd hLs hL's
    have hbd_le : s P * (C₁ / c₁ + 2 / w P) ≤ C_err * s P := by
      have h2w : 2 / w P ≤ 4 / lam₀ := by
        rw [div_le_div_iff₀ (lt_of_lt_of_le (half_pos hlam₀_pos) hw_lb) hlam₀_pos]; linarith
      dsimp only [C_err]; nlinarith [hs_p]
    have hsimp_d : r_per ⟨m - 1, by omega⟩ - deriv rayleighCapacity P = d₀ P := by
      simp [r_per, d₀, hP, hcard]
    have hsimp_a : a_per ⟨m - 1, by omega⟩ = a_last P := by simp [a_per, a_last, hP, hcard]
    have hsimp_w : r_per ⟨m - 1, by omega⟩ - s P = w P := by simp [r_per, w, r_last, hP, hcard]
    dsimp only at hpair
    dsimp only [k, T, A]
    rw [← hsimp_d, ← hsimp_a, ← hsimp_w]
    exact ⟨hpair.1.trans (by rw [hsimp_w]; exact hbd_le), hpair.2.trans (by rw [hsimp_w]; exact hbd_le)⟩
  obtain ⟨C_err, hC_err_pos, hhinge⟩ := hhinge_ev
  -- Step 3: Deduce k → ∞, k / log(1/s) → 1, (w/s) e^{-k} → 1, d₀ / (s log(1/s)) → 1, log(1/p) / ((λ₀/s) log(1/s)) → 1
  have hlogs_top : Tendsto (fun P => Real.log (1 / s P)) (𝓝[>] P_m) atTop := by
    have hinv : Tendsto (fun P => (s P)⁻¹) (𝓝[>] P_m) atTop :=
      tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hs_zero, hs_pos⟩)
    exact (Real.tendsto_log_atTop.comp hinv).congr fun P => by dsimp; rw [one_div]
  have hA_ratio : Tendsto (fun P => A P / Real.log (1 / s P)) (𝓝[>] P_m) (𝓝 1) := by
    have h1 : Tendsto (fun P => (Real.log (a_last P) - eulerLogConstant) / Real.log (1 / s P)) (𝓝[>] P_m) (𝓝 0) :=
      (((Real.continuousAt_log (ha₀_pos ⟨m - 1, by omega⟩).ne').tendsto.comp ha_tend).sub
        tendsto_const_nhds).div_atTop hlogs_top
    have h2 : Tendsto (fun P => 1 + (Real.log (a_last P) - eulerLogConstant) / Real.log (1 / s P)) (𝓝[>] P_m) (𝓝 1) := by
      simpa using tendsto_const_nhds.add h1
    refine h2.congr' ?_
    filter_upwards [hlogs_top.eventually (Ioi_mem_atTop (1 : ℝ))] with P hls
    have hne : Real.log (1 / s P) ≠ 0 := (lt_trans one_pos hls).ne'
    dsimp only [A]; field_simp [hne]; ring
  -- k → ∞: from first hinge equation, w * e^{-k} = d₀ - s * A + O(s²) → 0, and w → λ₀ > 0!
  have hsA_zero : Tendsto (fun P => s P * A P) (𝓝[>] P_m) (𝓝 0) := by
    have hslog : Tendsto (fun P => s P * Real.log (1 / s P)) (𝓝[>] P_m) (𝓝 0) := by
      have h0 : Tendsto (fun x : ℝ => -(x * Real.log x)) (𝓝[>] 0) (𝓝 0) := by
        simpa [Real.rpow_one, mul_comm] using (tendsto_log_mul_rpow_nhdsGT_zero one_pos).neg
      refine (h0.comp (tendsto_nhdsWithin_iff.mpr ⟨hs_zero, hs_pos⟩)).congr' ?_
      filter_upwards [hs_pos] with P hsp
      dsimp; rw [one_div, Real.log_inv]; ring
    have hprod := hslog.mul hA_ratio
    rw [zero_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [hlogs_top.eventually (Ioi_mem_atTop (1 : ℝ))] with P hls
    have hne : Real.log (1 / s P) ≠ 0 := (lt_trans one_pos hls).ne'
    field_simp [hne]
  have hwek_zero : Tendsto (fun P => w P * Real.exp (-k P)) (𝓝[>] P_m) (𝓝 0) := by
    have hbd_zero : Tendsto (fun P => |d₀ P - s P * A P| + C_err * s P ^ 2) (𝓝[>] P_m) (𝓝 0) := by
      simpa using (hd₀_zero.sub hsA_zero).abs.add ((hs_zero.pow 2).const_mul C_err)
    refine squeeze_zero_norm' ?_ hbd_zero
    filter_upwards [hhinge, hs_pos] with P ⟨h1, _⟩ hsp
    rw [Real.norm_eq_abs]
    have hmul : |d₀ P - s P * A P - w P * Real.exp (-k P)| ≤ C_err * s P ^ 2 := by
      have hrew : d₀ P - s P * A P - w P * Real.exp (-k P) =
          s P * (d₀ P / s P - (A P + w P / s P * Real.exp (-k P))) := by field_simp [hsp.ne']; ring
      rw [hrew, abs_mul, abs_of_pos hsp]
      calc s P * |d₀ P / s P - (A P + w P / s P * Real.exp (-k P))|
          ≤ s P * (C_err * s P) := mul_le_mul_of_nonneg_left h1 hsp.le
        _ = C_err * s P ^ 2 := by ring
    have htri := abs_sub_abs_le_abs_sub (w P * Real.exp (-k P)) (d₀ P - s P * A P)
    rw [abs_sub_comm (w P * Real.exp (-k P)) (d₀ P - s P * A P)] at htri
    linarith
  have hk_top : Tendsto k (𝓝[>] P_m) atTop := by
    have hek_zero : Tendsto (fun P => Real.exp (-k P)) (𝓝[>] P_m) (𝓝 0) := by
      have hdiv := hwek_zero.div hw_tend hlam₀_pos.ne'
      rw [zero_div] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [hw_tend.eventually (lt_mem_nhds hlam₀_pos)] with P hwp
      exact mul_div_cancel_left₀ _ hwp.ne'
    have hinv : Tendsto (fun P => (Real.exp (-k P))⁻¹) (𝓝[>] P_m) atTop :=
      tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hek_zero, Eventually.of_forall fun _ => Real.exp_pos _⟩)
    exact (Real.tendsto_log_atTop.comp hinv).congr fun P => by
      dsimp; rw [Real.log_inv, Real.log_exp, neg_neg]
  -- Subtract the two hinge equations: |w * k * e^{-k} / s - (A - 1)| ≤ 2 * C_err * s
  have hsub_hinge : ∀ᶠ P in 𝓝[>] P_m, |k P * (w P / s P) * Real.exp (-k P) - (A P - 1)| ≤ 2 * C_err * s P := by
    filter_upwards [hhinge] with P ⟨h1, h2⟩
    have heq : k P * (w P / s P) * Real.exp (-k P) - (A P - 1) =
        (d₀ P / s P - (A P + (w P / s P) * Real.exp (-k P))) -
        (d₀ P / s P - (1 + (1 + k P) * (w P / s P) * Real.exp (-k P))) := by ring
    rw [heq]; exact (abs_sub _ _).trans (by linarith)
  -- Take logs: k - log k = log(1/s) - log(log(1/s)) + O(1), so k / log(1/s) → 1!
  have hk_ratio : Tendsto (fun P => k P / Real.log (1 / s P)) (𝓝[>] P_m) (𝓝 1) := by
    -- Divide k - log k by log(1/s):
    -- k * (w/s) * e^{-k} / log(1/s) → 1, so log(k * (w/s) * e^{-k}) - log(log(1/s)) → 0,
    -- i.e. log k + log w + log(1/s) - k - log(log(1/s)) → 0!
    have hprod_rat : Tendsto (fun P => k P * (w P / s P) * Real.exp (-k P) / Real.log (1 / s P)) (𝓝[>] P_m) (𝓝 1) := by
      have hdiff_zero : Tendsto (fun P => (k P * (w P / s P) * Real.exp (-k P) - (A P - 1)) / Real.log (1 / s P)) (𝓝[>] P_m) (𝓝 0) := by
        refine squeeze_zero_norm' ?_ ((hs_zero.const_mul (2 * C_err)).div_atTop hlogs_top)
        filter_upwards [hsub_hinge, hlogs_top.eventually (Ioi_mem_atTop (1 : ℝ))] with P hsh hls
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (lt_trans one_pos hls)]
        exact div_le_div_of_nonneg_right hsh (lt_trans one_pos hls).le
      have hA1 : Tendsto (fun P => (A P - 1) / Real.log (1 / s P)) (𝓝[>] P_m) (𝓝 1) := by
        have h := hA_ratio.sub (tendsto_const_nhds (x := (1 : ℝ)).div_atTop hlogs_top)
        rw [sub_zero] at h
        refine h.congr fun P => by ring
      have hsum := hdiff_zero.add hA1
      rw [zero_add] at hsum
      exact hsum.congr fun P => by ring
    have hlog_prod : Tendsto (fun P => Real.log (k P * (w P / s P) * Real.exp (-k P) / Real.log (1 / s P))) (𝓝[>] P_m) (𝓝 0) := by
      rw [← Real.log_one]
      exact (Real.continuousAt_log one_ne_zero).tendsto.comp hprod_rat
    -- (k - log k) / log(1/s) = 1 + (log w - log(log(1/s)) - log_prod) / log(1/s) → 1
    have hklk : Tendsto (fun P => (k P - Real.log (k P)) / Real.log (1 / s P)) (𝓝[>] P_m) (𝓝 1) := by
      have h1_base : Tendsto (fun y : ℝ => Real.log y / y) atTop (𝓝 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have h1 : Tendsto (fun P => Real.log (Real.log (1 / s P)) / Real.log (1 / s P)) (𝓝[>] P_m) (𝓝 0) :=
        h1_base.comp hlogs_top
      have h2 : Tendsto (fun P => Real.log (w P) / Real.log (1 / s P)) (𝓝[>] P_m) (𝓝 0) :=
        ((Real.continuousAt_log hlam₀_pos.ne').tendsto.comp hw_tend).div_atTop hlogs_top
      have h3 : Tendsto (fun P => Real.log (k P * (w P / s P) * Real.exp (-k P) / Real.log (1 / s P)) / Real.log (1 / s P)) (𝓝[>] P_m) (𝓝 0) :=
        hlog_prod.div_atTop hlogs_top
      have hcomb : Tendsto (fun P => 1 + Real.log (w P) / Real.log (1 / s P) -
          Real.log (Real.log (1 / s P)) / Real.log (1 / s P) -
          Real.log (k P * (w P / s P) * Real.exp (-k P) / Real.log (1 / s P)) / Real.log (1 / s P)) (𝓝[>] P_m) (𝓝 1) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ)).add h2).sub h1).sub h3
      refine hcomb.congr' ?_
      filter_upwards [hs_pos, hw_tend.eventually (lt_mem_nhds hlam₀_pos),
        hk_top.eventually (Ioi_mem_atTop (1 : ℝ)), hlogs_top.eventually (Ioi_mem_atTop (1 : ℝ))]
        with P hsp hwp hkp hls
      have hkp_pos : 0 < k P := lt_trans one_pos hkp
      have hls_pos : 0 < Real.log (1 / s P) := lt_trans one_pos hls
      have hlog_exp : Real.log (k P * (w P / s P) * Real.exp (-k P) / Real.log (1 / s P)) =
          Real.log (k P) + Real.log (w P) + Real.log (1 / s P) - k P - Real.log (Real.log (1 / s P)) := by
        rw [Real.log_div (by positivity) hls_pos.ne',
          Real.log_mul (by positivity) (Real.exp_pos _).ne',
          Real.log_mul hkp_pos.ne' (div_pos hwp hsp).ne',
          Real.log_exp, show w P / s P = w P * (1 / s P) by ring,
          Real.log_mul hwp.ne' (one_div_pos.mpr hsp).ne']
        ring
      rw [hlog_exp]; field_simp [hls_pos.ne']; ring
    -- Since (k - log k) / k = 1 - (log k) / k → 1, dividing gives k / log(1/s) → 1!
    have h1_base : Tendsto (fun y : ℝ => Real.log y / y) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hk_self : Tendsto (fun P => (k P - Real.log (k P)) / k P) (𝓝[>] P_m) (𝓝 1) := by
      have h := tendsto_const_nhds (x := (1 : ℝ)).sub (h1_base.comp hk_top)
      simp only [sub_zero] at h
      refine h.congr' ?_
      filter_upwards [hk_top.eventually (Ioi_mem_atTop (1 : ℝ))] with P hkp
      have hne : k P ≠ 0 := (lt_trans one_pos hkp).ne'
      dsimp only [Function.comp_apply]
      field_simp [hne]
    have hq := hklk.div hk_self one_ne_zero
    rw [div_one] at hq
    refine hq.congr' ?_
    filter_upwards [hk_top.eventually (Ioi_mem_atTop (2 : ℝ)), hlogs_top.eventually (Ioi_mem_atTop (1 : ℝ))]
      with P hkp hls
    have hne : k P - Real.log (k P) ≠ 0 := by
      have := Real.log_le_sub_one_of_pos (lt_trans (by norm_num : (0 : ℝ) < 2) hkp)
      linarith
    have hk_ne : k P ≠ 0 := (lt_trans (by norm_num : (0 : ℝ) < 2) hkp).ne'
    have hls_ne : Real.log (1 / s P) ≠ 0 := (lt_trans one_pos hls).ne'
    dsimp only [Pi.div_apply]
    field_simp [hne, hk_ne, hls_ne]
  -- Hence (w / s) * e^{-k} → 1 and d₀ / (s * log(1/s)) → 1!
  have hwsek_one : Tendsto (fun P => (w P / s P) * Real.exp (-k P)) (𝓝[>] P_m) (𝓝 1) := by
    have hnum : Tendsto (fun P => k P * (w P / s P) * Real.exp (-k P) / Real.log (1 / s P)) (𝓝[>] P_m) (𝓝 1) := by
      have hdiff_zero : Tendsto (fun P => (k P * (w P / s P) * Real.exp (-k P) - (A P - 1)) / Real.log (1 / s P)) (𝓝[>] P_m) (𝓝 0) := by
        refine squeeze_zero_norm' ?_ ((hs_zero.const_mul (2 * C_err)).div_atTop hlogs_top)
        filter_upwards [hsub_hinge, hlogs_top.eventually (Ioi_mem_atTop (1 : ℝ))] with P hsh hls
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (lt_trans one_pos hls)]
        exact div_le_div_of_nonneg_right hsh (lt_trans one_pos hls).le
      have hA1 : Tendsto (fun P => (A P - 1) / Real.log (1 / s P)) (𝓝[>] P_m) (𝓝 1) := by
        have h := hA_ratio.sub (tendsto_const_nhds (x := (1 : ℝ)).div_atTop hlogs_top)
        rw [sub_zero] at h
        refine h.congr fun P => by ring
      have hsum := hdiff_zero.add hA1
      rw [zero_add] at hsum
      exact hsum.congr fun P => by ring
    have hq := hnum.div hk_ratio one_ne_zero
    rw [div_one] at hq
    refine hq.congr' ?_
    filter_upwards [hk_top.eventually (Ioi_mem_atTop (1 : ℝ)), hlogs_top.eventually (Ioi_mem_atTop (1 : ℝ))]
      with P hkp hls
    have hk_ne : k P ≠ 0 := (lt_trans one_pos hkp).ne'
    have hls_ne : Real.log (1 / s P) ≠ 0 := (lt_trans one_pos hls).ne'
    dsimp only [Pi.div_apply]; field_simp [hk_ne, hls_ne]
  have hd₀_s : Tendsto (fun P => d₀ P / (s P * Real.log (1 / s P))) (𝓝[>] P_m) (𝓝 1) := by
    have hdiff_zero : Tendsto (fun P => (d₀ P / s P - (A P + (w P / s P) * Real.exp (-k P))) / Real.log (1 / s P)) (𝓝[>] P_m) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ ((hs_zero.const_mul C_err).div_atTop hlogs_top)
      filter_upwards [hhinge, hlogs_top.eventually (Ioi_mem_atTop (1 : ℝ))] with P ⟨h1, _⟩ hls
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (lt_trans one_pos hls)]
      exact div_le_div_of_nonneg_right h1 (lt_trans one_pos hls).le
    have hmain : Tendsto (fun P => (A P + (w P / s P) * Real.exp (-k P)) / Real.log (1 / s P)) (𝓝[>] P_m) (𝓝 1) := by
      have h := hA_ratio.add (hwsek_one.div_atTop hlogs_top)
      rw [add_zero] at h
      refine h.congr fun P => by ring
    have hsum := hdiff_zero.add hmain
    rw [zero_add] at hsum
    refine hsum.congr' ?_
    filter_upwards [hs_pos, hlogs_top.eventually (Ioi_mem_atTop (1 : ℝ))] with P hsp hls
    have hls_ne : Real.log (1 / s P) ≠ 0 := (lt_trans one_pos hls).ne'
    field_simp [hsp.ne', hls_ne]; ring
  -- log(1 / p_in) / ((lam₀ / s) * log(1 / s)) → 1
  -- Since b = M * p_in * s and log(a / b) = w * k / s, we have log(1/p_in) = w*k/s + log(M*s/a)!
  have hlogp_s : Tendsto (fun P => Real.log (1 / p_in P) / (lam₀ / s P * Real.log (1 / s P))) (𝓝[>] P_m) (𝓝 1) := by
    have hterm1 : Tendsto (fun P => (w P / lam₀) * (k P / Real.log (1 / s P))) (𝓝[>] P_m) (𝓝 1) := by
      have h1 := hw_tend.div_const lam₀
      rw [div_self hlam₀_pos.ne'] at h1
      simpa using h1.mul hk_ratio
    have hterm2 : Tendsto (fun P => (s P * Real.log (optScaleM opt P * s P / a_last P)) / (lam₀ * Real.log (1 / s P))) (𝓝[>] P_m) (𝓝 0) := by
      have hs_log_s : Tendsto (fun P => s P * Real.log (optScaleM opt P * s P / a_last P)) (𝓝[>] P_m) (𝓝 0) := by
        have h1 : Tendsto (fun P => s P * Real.log (optScaleM opt P / a_last P)) (𝓝[>] P_m) (𝓝 0) := by
          simpa [zero_mul] using hs_zero.mul ((Real.continuousAt_log (div_pos hM₀_pos (ha₀_pos ⟨m - 1, by omega⟩)).ne').tendsto.comp
            (hM_tend.div ha_tend (ha₀_pos ⟨m - 1, by omega⟩).ne'))
        have h2 : Tendsto (fun P => s P * Real.log (s P)) (𝓝[>] P_m) (𝓝 0) := by
          have h0 : Tendsto (fun x : ℝ => x * Real.log x) (𝓝[>] 0) (𝓝 0) := by
            simpa [Real.rpow_one, mul_comm] using tendsto_log_mul_rpow_nhdsGT_zero one_pos
          exact h0.comp (tendsto_nhdsWithin_iff.mpr ⟨hs_zero, hs_pos⟩)
        have hadd := h1.add h2
        rw [add_zero] at hadd
        refine hadd.congr' ?_
        filter_upwards [hs_pos, ha_tend.eventually (lt_mem_nhds (ha₀_pos ⟨m - 1, by omega⟩))] with P hsp hap
        have hMp : 0 < optScaleM opt P := Real.exp_pos _
        rw [show optScaleM opt P * s P / a_last P = (optScaleM opt P / a_last P) * s P by ring,
          Real.log_mul (div_pos hMp hap).ne' hsp.ne']; ring
      exact hs_log_s.div_atTop (hlogs_top.const_mul_atTop hlam₀_pos)
    have hcomb := hterm1.add hterm2
    rw [add_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [hcard_ev, hs_pos, ha_tend.eventually (lt_mem_nhds (ha₀_pos ⟨m - 1, by omega⟩)),
      hw_tend.eventually (lt_mem_nhds hlam₀_pos), hlogs_top.eventually (Ioi_mem_atTop (1 : ℝ))]
      with P ⟨hP, hcard⟩ hsp hap hwp hls
    have hp_pos : 0 < p_in P := by simp only [p_in, hP, ↓reduceDIte]; exact (opt.law P hP).hp_pos _
    have hb_eq : b P = optScaleM opt P * p_in P * s P := by
      simp only [b, p_in, s, hP, hcard, and_self, ↓reduceDIte, optCoeffs, Nat.add_sub_cancel]
      ring
    have hlogp_eq : Real.log (1 / p_in P) = w P * k P / s P + Real.log (optScaleM opt P * s P / a_last P) := by
      have hwk : w P * k P / s P = Real.log (a_last P / b P) := by
        dsimp only [k, T]; field_simp [hwp.ne', hsp.ne']
      have hMp : 0 < optScaleM opt P := Real.exp_pos _
      rw [hwk, hb_eq, ← Real.log_mul (div_pos hap (by positivity)).ne' (div_pos (mul_pos hMp hsp) hap).ne']
      congr 1; field_simp [hap.ne', hMp.ne', hp_pos.ne', hsp.ne']
    have hls_ne : Real.log (1 / s P) ≠ 0 := (lt_trans one_pos hls).ne'
    rw [hlogp_eq]; field_simp [hlam₀_pos.ne', hsp.ne', hls_ne]
  -- Step 4: √b / d₀ → 0, hence d₀ / δ → 1 via Lemma 5!
  have hsqrtb_d₀ : Tendsto (fun P => Real.sqrt (b P) / d₀ P) (𝓝[>] P_m) (𝓝 0) := by
    -- √b / d₀ = (√a / d₀) * e^{-w k / (2 s)}; since w k / (2 s) ≥ (λ₀ / 4) / s and 1/d₀ ≤ 2 / s,
    -- we have √b / d₀ ≤ C * (1/s) * e^{-c / s} → 0!
    have hexp_zero : Tendsto (fun P => (1 / s P) * Real.exp (-(lam₀ / 4) / s P)) (𝓝[>] P_m) (𝓝 0) := by
      have hbase : Tendsto (fun y : ℝ => y * Real.exp (-(lam₀ / 4) * y)) atTop (𝓝 0) := by
        have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
        have hscale : Tendsto (fun y : ℝ => (lam₀ / 4) * y) atTop atTop :=
          tendsto_id.const_mul_atTop (by positivity)
        have hcomp := (h.comp hscale).div_const (lam₀ / 4)
        rw [zero_div] at hcomp
        refine hcomp.congr fun y => by
          dsimp; rw [pow_one]; field_simp [(by positivity : lam₀ / 4 ≠ 0)]
      have hinv : Tendsto (fun P => 1 / s P) (𝓝[>] P_m) atTop :=
        (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hs_zero, hs_pos⟩)).congr fun P => by
          dsimp; rw [one_div]
      exact (hbase.comp hinv).congr fun P => by dsimp; congr 2; ring
    have ha0_last_pos : 0 < a₀ ⟨m - 1, by omega⟩ := ha₀_pos ⟨m - 1, by omega⟩
    have hlim_zero : Tendsto (fun P => (2 * Real.sqrt (2 * a₀ ⟨m - 1, by omega⟩)) *
        ((1 / s P) * Real.exp (-(lam₀ / 4) / s P))) (𝓝[>] P_m) (𝓝 0) := by
      simpa [mul_zero] using hexp_zero.const_mul (2 * Real.sqrt (2 * a₀ ⟨m - 1, by omega⟩))
    refine squeeze_zero' ?_ ?_ hlim_zero
    · filter_upwards [hd₀_pos] with P hd0
      exact div_nonneg (Real.sqrt_nonneg _) hd0.le
    · filter_upwards [hcard_ev, hs_pos, hd₀_pos,
        ha_tend.eventually (gt_mem_nhds (lt_mul_of_one_lt_left (ha₀_pos ⟨m - 1, by omega⟩) one_lt_two)),
        hw_tend.eventually (lt_mem_nhds (half_lt_self hlam₀_pos)),
        hk_top.eventually (Ioi_mem_atTop (1 : ℝ)),
        hd₀_s.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
        hlogs_top.eventually (Ioi_mem_atTop (1 : ℝ))]
        with P ⟨hP, hcard⟩ hsp hd0 ha_lt hw_gt hk1 hd_rat hls1
      have ha_pos_P : 0 < a_last P := by simp only [a_last, hP, hcard, and_self, ↓reduceDIte]; exact optCoeffs_pos opt hP _
      have hb_pos_P : 0 < b P := by simp only [b, hP, hcard, and_self, ↓reduceDIte]; exact optCoeffs_pos opt hP _
      have hb_eq : b P = a_last P * Real.exp (-w P * k P / s P) := by
        have hwk : w P * k P / s P = Real.log (a_last P / b P) := by
          dsimp only [k, T]; field_simp [(lt_trans (half_pos hlam₀_pos) hw_gt).ne', hsp.ne']
        rw [neg_mul, neg_div, hwk, Real.exp_neg, Real.exp_log (div_pos ha_pos_P hb_pos_P)]
        field_simp [ha_pos_P.ne', hb_pos_P.ne']
      have hsqrt_b : Real.sqrt (b P) = Real.sqrt (a_last P) * Real.exp (-(w P * k P / (2 * s P))) := by
        rw [hb_eq, Real.sqrt_mul ha_pos_P.le]
        congr 1
        rw [show -w P * k P / s P = (-(w P * k P / (2 * s P))) + (-(w P * k P / (2 * s P))) by ring,
          Real.exp_add, Real.sqrt_mul_self (Real.exp_nonneg _)]
      have hexp_le : Real.exp (-(w P * k P / (2 * s P))) ≤ Real.exp (-(lam₀ / 4) / s P) := by
        apply Real.exp_le_exp.mpr
        rw [neg_div, neg_le_neg_iff]
        have h1 : lam₀ / 2 ≤ w P * k P := by
          simpa [mul_one] using mul_le_mul hw_gt.le hk1.le zero_le_one (lt_trans (half_pos hlam₀_pos) hw_gt).le
        rw [div_le_div_iff₀ hsp (mul_pos two_pos hsp)]
        have hrew : lam₀ / 4 * (2 * s P) = lam₀ / 2 * s P := by ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_right h1 hsp.le
      have hd₀_ge : s P / 2 ≤ d₀ P := by
        have hls_pos : 0 < Real.log (1 / s P) := lt_trans one_pos hls1
        have h1 : (1 / 2 : ℝ) * (s P * Real.log (1 / s P)) ≤ d₀ P :=
          (le_div_iff₀ (mul_pos hsp hls_pos)).mp hd_rat.le
        have h2 : s P ≤ s P * Real.log (1 / s P) := by
          simpa [mul_one] using mul_le_mul_of_nonneg_left hls1.le hsp.le
        have h3 : s P / 2 ≤ (1 / 2 : ℝ) * (s P * Real.log (1 / s P)) := by
          rw [div_eq_mul_inv, one_div, mul_comm]; exact mul_le_mul_of_nonneg_left h2 (by norm_num)
        exact h3.trans h1
      rw [hsqrt_b]
      calc Real.sqrt (a_last P) * Real.exp (-(w P * k P / (2 * s P))) / d₀ P
          ≤ Real.sqrt (2 * a₀ ⟨m - 1, by omega⟩) * Real.exp (-(lam₀ / 4) / s P) / (s P / 2) := by
            gcongr
        _ = 2 * Real.sqrt (2 * a₀ ⟨m - 1, by omega⟩) * ((1 / s P) * Real.exp (-(lam₀ / 4) / s P)) := by
            field_simp [hsp.ne']
  have hd₀_δ : Tendsto (fun P => d₀ P / δ P) (𝓝[>] P_m) (𝓝 1) := by
    obtain ⟨C_l5, hCl5_pos, hl5_ev⟩ :=
      incoming_atom_d0_sub_delta_actual opt hPm hr_last hbr_at hbr_deriv hbr_sol hbr_lip
    -- First show δ / d₀ → 1 via |δ / d₀ - 1| = |d₀ - δ| / d₀ ≤ C_l5 * √b / d₀ → 0
    have hδ_d₀ : Tendsto (fun P => δ P / d₀ P) (𝓝[>] P_m) (𝓝 1) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero_norm' ?_ (by simpa [mul_zero] using hsqrtb_d₀.const_mul C_l5)
      filter_upwards [hl5_ev, hd₀_pos] with P ⟨hP, hcard, hbd⟩ hd0
      have hrew : δ P / d₀ P - 1 = -(d₀ P - δ P) / d₀ P := by field_simp [hd0.ne']; ring
      rw [Real.norm_eq_abs, abs_norm, Real.norm_eq_abs, hrew, abs_div, abs_neg, abs_of_pos hd0]
      have hbd' : |d₀ P - δ P| ≤ C_l5 * Real.sqrt (b P) := by
        simpa [d₀, δ, b, hP, hcard, m] using hbd
      calc |d₀ P - δ P| / d₀ P ≤ C_l5 * Real.sqrt (b P) / d₀ P :=
            div_le_div_of_nonneg_right hbd' hd0.le
        _ = C_l5 * (Real.sqrt (b P) / d₀ P) := by ring
    have hinv := hδ_d₀.inv₀ one_ne_zero
    rw [inv_one] at hinv
    exact hinv.congr fun P => by rw [inv_div]
  -- Step 5: Invoke incoming_atom_asymptotics from MonotonicityStaircase!
  exact incoming_atom_asymptotics hlam₀_pos hs_pos hδ_pos hs_zero hd₀_s hd₀_δ hlogp_s

end InfoTheory.PaperProofs.NoncoherentRayleighSupportMonotonicity
