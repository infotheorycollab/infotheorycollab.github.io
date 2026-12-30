import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.GapDepthWindows
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.Corollary2Full
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The support estimates evaluated at the actual maximized root-window gap depth. -/

open Filter Set
open scoped Topology Real

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-- Gaussian growth, the local Jensen estimate, and the global bound share one constant. -/
theorem theorem7_poisson_root_gap_depth_count {lam₀ : ℝ} (hlam : 0 ≤ lam₀) :
    ∃ K C : ℝ, 1 ≤ K ∧ 0 < C ∧
      ∀ {A : ℝ}, 1 ≤ A → ∀ opt : ShamaiOptimizer lam₀ A,
        let B := A + lam₀
        let f := complexRootGap lam₀ opt.pts opt.w (dtpcCapNats lam₀ A A)
        let S_atoms := Finset.univ.image (fun i : Fin opt.k => rootCoord (opt.pts i + lam₀))
        let Λ' := max 2 (poissonRootGapDepth opt + Real.log (K * (1 + B) ^ 4))
        AnalyticOnNhd ℂ f {ζ : ℂ | 0 < ζ.re} ∧
        (∀ ζ : ℂ, 0 < ζ.re → ‖ζ‖ ≤ 4 * Real.sqrt B →
          ‖f ζ‖ ≤ K * (1 + B) ^ 4 * Real.exp (ζ.im ^ 2 / 2)) ∧
        (∀ {ζ₀ r R : ℝ}, 0 < r → r < R → R < ζ₀ → ζ₀ + R ≤ 4 * Real.sqrt B → f (ζ₀ : ℂ) ≠ 0 →
          let n := (S_atoms.filter (fun t => ζ₀ - r ≤ t ∧ t ≤ ζ₀ + r)).card
          (2 * (n : ℝ) - 2) * Real.log (R / r) ≤
            R ^ 2 / 4 + Real.log (K * (1 + B) ^ 4) + Real.log (1 / ‖f (ζ₀ : ℂ)‖)) ∧
        (1 ≤ rootCoord B - rootCoord lam₀ → Λ' ≤ B / 4 →
          (opt.k : ℝ) ≤ (Λ' + 1) * (rootCoord B / (4 * Real.sqrt Λ' / Real.exp 1 - 1) + 2) +
            Real.exp 1 * Λ' + C * Real.log (1 + B)) := by
  obtain ⟨K₁, hK₁, hlocal⟩ := theorem7_part2_local_atom_count_optimizer hlam
  obtain ⟨K₂, C, hK₂, hC, hcount⟩ := theorem7_part3_complete hlam
  let K := max K₁ K₂
  refine ⟨K, C, hK₁.trans (le_max_left _ _), hC, ?_⟩
  intro A hA opt B f S_atoms Λ'
  obtain ⟨hana, hgrowth, hlocal⟩ := hlocal hA opt
  have hB : 0 < B := by dsimp [B]; linarith only [hlam, hA]
  have hpow : 0 ≤ (1 + B) ^ (4 : ℕ) := by positivity
  have hlog (K₀ : ℝ) (h₀ : 1 ≤ K₀) (h₁ : K₀ ≤ K) :
      Real.log (K₀ * (1 + B) ^ 4) ≤ Real.log (K * (1 + B) ^ 4) :=
    Real.log_le_log (mul_pos (zero_lt_one.trans_le h₀) (by positivity))
      (mul_le_mul_of_nonneg_right h₁ hpow)
  refine ⟨hana, ?_, ?_, ?_⟩
  · intro ζ hζ hnorm
    exact (hgrowth ζ hζ hnorm).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left K₁ K₂) hpow) (Real.exp_nonneg _))
  · intro ζ₀ r R hr hrR hRζ hζ hne
    have h := hlocal hr hrR hRζ hζ hne
    exact h.trans (add_le_add_left (add_le_add_right (hlog K₁ hK₁ (le_max_left _ _)) _) _)
  · intro hlen hΛ'
    have hΛ₂ : poissonRootGapDepth opt + Real.log (K₂ * (1 + B) ^ 4) ≤ Λ' :=
      (add_le_add_right (hlog K₂ hK₂ (le_max_right _ _)) (poissonRootGapDepth opt)).trans
        (le_max_right _ _)
    exact hcount hA opt hlen (le_max_left _ _) hΛ₂ hΛ'
      (poissonRootGapDepth_witness hlam hA opt hlen)

/-- The exact window expression has leading coefficient `e / 2`. -/
theorem root_gap_window_leading_term {B x : ℝ} (hB : 0 ≤ B) (hx : 2 ≤ x) :
    let mainTerm := Real.exp 1 / 2 * Real.sqrt (B * x)
    let count := (x + 1) * (rootCoord B / (4 * Real.sqrt x / Real.exp 1 - 1) + 2) + Real.exp 1 * x
    0 ≤ count - mainTerm ∧ count - mainTerm ≤ 12 * Real.sqrt B + 6 * x := by
  intro mainTerm count
  let e := Real.exp 1
  let r := Real.sqrt x
  let D := 4 * r / e - 1
  let q := (e / 2 * r + 2) / D
  have hx₀ : 0 ≤ x := (by norm_num : (0 : ℝ) ≤ 2).trans hx
  have hr : 1 ≤ r := (Real.le_sqrt (by norm_num) hx₀).mpr (by linarith only [hx])
  have hr₀ : 0 ≤ r := zero_le_one.trans hr
  have hr₂ : r ^ 2 = x := Real.sq_sqrt hx₀
  have he₀ : 0 < e := Real.exp_pos 1
  have he₃ : e ≤ 3 := by dsimp [e]; linarith only [Real.exp_one_lt_d9]
  have hratio : (4 / 3 : ℝ) ≤ 4 / e := (le_div_iff₀ he₀).mpr (by linarith only [he₃])
  have hD : r / 3 ≤ D := by
    have h := mul_le_mul_of_nonneg_right hratio hr₀
    change r / 3 ≤ 4 * r / e - 1
    rw [show 4 * r / e = (4 / e) * r by ring]
    linarith only [h, hr]
  have hD₀ : 0 < D := (by linarith only [hr] : 0 < r / 3).trans_le hD
  have hq₀ : 0 ≤ q := div_nonneg (by positivity) hD₀.le
  have hq : q ≤ 12 := by
    have heR := mul_le_mul_of_nonneg_right he₃ hr₀
    rw [show q = (e / 2 * r + 2) / D by rfl, div_le_iff₀ hD₀]
    linarith only [hD, heR, hr]
  have hED : (e / 2 * r) * D = 2 * x - e / 2 * r := by
    calc
      _ = 2 * r ^ 2 - e / 2 * r := by dsimp only [D]; field_simp [he₀.ne'] <;> ring
      _ = _ := by rw [hr₂]
  have hId : (x + 1) * (2 / D) = e / 2 * r + q := by
    apply mul_right_cancel₀ hD₀.ne'
    dsimp only [q]
    rw [mul_assoc (x + 1), div_mul_cancel₀ _ hD₀.ne', add_mul (e / 2 * r), hED,
      div_mul_cancel₀ _ hD₀.ne']
    ring
  have hcount : count - mainTerm = q * Real.sqrt B + 2 * (x + 1) + e * x := by
    change (x + 1) * (2 * Real.sqrt B / D + 2) + e * x - e / 2 * Real.sqrt (B * x) = _
    rw [Real.sqrt_mul hB]
    change (x + 1) * (2 * Real.sqrt B / D + 2) + e * x - e / 2 * (Real.sqrt B * r) = _
    calc
      _ = ((x + 1) * (2 / D)) * Real.sqrt B + 2 * (x + 1) + e * x -
          e / 2 * (Real.sqrt B * r) := by ring
      _ = _ := by rw [hId]; ring
  rw [hcount]
  have hqB := mul_le_mul_of_nonneg_right hq (Real.sqrt_nonneg B)
  have heX := mul_le_mul_of_nonneg_right he₃ hx₀
  exact ⟨by positivity, by linarith only [hqB, heX, hx]⟩

private theorem eventually_poisson_unit_root_windows {lam₀ : ℝ} (hlam : 0 ≤ lam₀) :
    ∀ᶠ A : ℝ in atTop, 1 ≤ A ∧ 1 ≤ rootCoord (A + lam₀) - rootCoord lam₀ := by
  filter_upwards [eventually_ge_atTop (max 1 ((Real.sqrt lam₀ + 1) ^ 2))] with A hA
  have hA₁ : 1 ≤ A := (le_max_left _ _).trans hA
  have hA₂ : (Real.sqrt lam₀ + 1) ^ 2 ≤ A := (le_max_right _ _).trans hA
  have hrt : Real.sqrt lam₀ + 1 ≤ Real.sqrt (A + lam₀) :=
    (Real.le_sqrt (by positivity) (by linarith only [hA₁, hlam])).mpr
      (hA₂.trans (le_add_of_nonneg_right hlam))
  exact ⟨hA₁, by unfold rootCoord; linarith only [hrt]⟩

/-- The quantitative sublinearity implication for the attained window depth. -/
theorem corollary2_poisson_root_gap_depth_upper {lam₀ δ K : ℝ} (hlam : 0 ≤ lam₀)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 2) (hK : 0 < K)
    (hdepth : ∀ᶠ A : ℝ in atTop, ∀ opt : ShamaiOptimizer lam₀ A,
      poissonRootGapDepth opt ≤ K * A ^ (1 - 2 * δ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ A : ℝ in atTop, ∀ opt : ShamaiOptimizer lam₀ A,
      (opt.k : ℝ) ≤ C * (A ^ (1 - δ) + Real.sqrt (A * Real.log A)) := by
  obtain ⟨C, A₀, hC, hA₀, hbound⟩ := corollary2_sublinearity_reduction_full hlam hδ₀ hδ₁ hK
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop A₀, eventually_poisson_unit_root_windows hlam, hdepth]
    with A hA hwin hdep opt
  let Λ := max 0 (poissonRootGapDepth opt)
  have hΛ : Λ ≤ K * A ^ (1 - 2 * δ) := by
    have hApos : 0 < A := zero_lt_one.trans_le hwin.1
    exact max_le (by positivity) (hdep opt)
  exact hbound hA opt (le_max_left _ _) hΛ fun s hs₁ hs₂ => by
    obtain ⟨t, ht, hf, hlog⟩ := poissonRootGapDepth_witness hlam hwin.1 opt hwin.2 s hs₁ hs₂
    exact ⟨t, ht, hf, hlog.trans (le_max_right _ _)⟩

/-- The attained depth itself grows at least as the cube root of the peak. -/
theorem corollary2_poisson_root_gap_depth_lower (hρ : DigammaInfDivInput) {lam₀ : ℝ}
    (hlam : 0 ≤ lam₀) (hLM : LapidothMoserInput lam₀)
    (hOpt : ∀ A : ℝ, 1 ≤ A → Nonempty (ShamaiOptimizer lam₀ A)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ A : ℝ in atTop, ∀ opt : ShamaiOptimizer lam₀ A,
      c * A ^ (1 / 3 : ℝ) ≤ poissonRootGapDepth opt := by
  obtain ⟨c, hc, hbound⟩ := corollary2_gap_depth_sharp_full hρ hlam hLM hOpt
  refine ⟨c, hc, ?_⟩
  filter_upwards [eventually_poisson_unit_root_windows hlam, hbound] with A hwin hb opt
  let Λ := max 0 (poissonRootGapDepth opt)
  have hΛ := hb opt Λ (le_max_left _ _) fun s hs₁ hs₂ => by
    obtain ⟨t, ht, hf, hlog⟩ := poissonRootGapDepth_witness hlam hwin.1 opt hwin.2 s hs₁ hs₂
    exact ⟨t, ht, hf, hlog.trans (le_max_right _ _)⟩
  have hApos : 0 < A := zero_lt_one.trans_le hwin.1
  have hpositive : 0 < c * A ^ (1 / 3 : ℝ) := by positivity
  exact (le_max_iff.mp hΛ).resolve_left hpositive.not_ge

/-- A cube-root upper bound on depth gives the sharp `A^(2/3)` support order. -/
theorem corollary2_poisson_root_gap_depth_order (hρ : DigammaInfDivInput) {lam₀ K : ℝ}
    (hlam : 0 ≤ lam₀) (hLM : LapidothMoserInput lam₀) (hK : 0 < K)
    (hOpt : ∀ A : ℝ, 1 ≤ A → Nonempty (ShamaiOptimizer lam₀ A))
    (hdepth : ∀ᶠ A : ℝ in atTop, ∀ opt : ShamaiOptimizer lam₀ A,
      poissonRootGapDepth opt ≤ K * A ^ (1 / 3 : ℝ)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ A : ℝ in atTop, ∀ opt : ShamaiOptimizer lam₀ A,
      c * A ^ (2 / 3 : ℝ) ≤ (opt.k : ℝ) ∧ (opt.k : ℝ) ≤ C * A ^ (2 / 3 : ℝ) := by
  have hD := corollary2_poisson_root_gap_depth_upper hlam (δ := 1 / 3)
    (by norm_num) (by norm_num) hK (by
      simpa only [show (1 : ℝ) - 2 * (1 / 3) = 1 / 3 by norm_num] using hdepth)
  obtain ⟨C, hC, hupper⟩ := hD
  let c := theorem3ConstInf / 2
  have hc : 0 < c := half_pos (by linarith only [theorem3ConstInf_pos])
  have hlower := theorem3_exact_lower_full hρ hlam (δ := c) hc hLM hOpt
  have hlog := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).bound
    (show (0 : ℝ) < 1 by norm_num)
  refine ⟨c, 2 * C, hc, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), hlog, hupper, hlower] with A hA hlogA hu hl opt
  have hL : Real.log A ≤ A ^ (1 / 3 : ℝ) := by
    have hpow₀ : 0 ≤ A ^ (1 / 3 : ℝ) := Real.rpow_nonneg hA.le _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_nonneg hpow₀] at hlogA
    exact (le_abs_self _).trans hlogA
  have hsq : (A ^ (2 / 3 : ℝ)) ^ 2 = A * A ^ (1 / 3 : ℝ) := by
    calc
      _ = A ^ (4 / 3 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hA.le]; norm_num
      _ = A ^ (1 : ℝ) * A ^ (1 / 3 : ℝ) := by rw [← Real.rpow_add hA]; norm_num
      _ = _ := by rw [Real.rpow_one]
  have hroot : Real.sqrt (A * Real.log A) ≤ A ^ (2 / 3 : ℝ) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [hsq]
    exact mul_le_mul_of_nonneg_left hL hA.le
  have hcard : (((Finset.univ.filter (fun i : Fin opt.k =>
      (A + lam₀) / 4 ≤ opt.pts i + lam₀ ∧ opt.pts i + lam₀ ≤ 3 * (A + lam₀) / 4)).image
        (fun i => opt.pts i + lam₀)).card : ℝ) ≤ (opt.k : ℝ) := by
    exact_mod_cast (Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans (by simp)
  have hlc : c * A ^ (2 / 3 : ℝ) ≤ (opt.k : ℝ) := by
    have h := (hl opt).trans hcard
    dsimp only [c] at h ⊢
    linarith only [h]
  have hu' := hu opt
  rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num] at hu'
  exact ⟨hlc, hu'.trans (by nlinarith only [mul_le_mul_of_nonneg_left hroot hC.le])⟩

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  for result in #[``InfoTheory.PaperProofs.PoissonChannelSupportBounds.theorem7_poisson_root_gap_depth_count,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.root_gap_window_leading_term,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.corollary2_poisson_root_gap_depth_upper,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.corollary2_poisson_root_gap_depth_lower,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.corollary2_poisson_root_gap_depth_order] do
    let extra := (← Lean.collectAxioms result).filter
      (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
