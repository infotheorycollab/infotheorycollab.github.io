import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessInteriorBulkCommutator
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.HalfLineCompactness

/-!
# Symmetrized divergence on a fractional Poisson root window
-/

open scoped Topology
open Filter Finset MeasureTheory Set
open InfoTheory.Problems.PoissonChannelDiscreteCapacity

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-- A piecewise-linear normalized bump bounds the symmetrized divergence on
its plateau by the log-ratio mass in a surrounding fractional root window. -/
theorem fractional_bump_energy_le (hρ : DigammaInfDivInput) {lam₀ l a a₂ b₂ b r : ℝ}
    (hlam : 0 ≤ lam₀) (hl : 0 ≤ l) (hla : l < a) (ha₂ : a < a₂)
    (hab₂ : a₂ ≤ b₂) (hb₂ : b₂ < b) (hbr : b < r) (hr : r < 1) :
    ∃ R₀ C : ℝ, 1 ≤ R₀ ∧ 0 < C ∧
      ∀ {A : ℝ}, 1 ≤ A → ∀ opt : ShamaiOptimizer lam₀ A,
        let B := A + lam₀
        let R := 2 * Real.sqrt B
        R₀ ≤ R → lam₀ ≤ a ^ 2 * B → ∀ S V : Finset ℕ,
          (∀ y : ℕ, y ∈ S ↔ l * R ≤ rootCoord (y : ℝ) ∧ rootCoord (y : ℝ) ≤ r * R) →
          (∀ y ∈ V, a₂ * R ≤ rootCoord (y : ℝ) ∧ rootCoord (y : ℝ) ≤ b₂ * R) →
          ∑ y ∈ V, symKL (opt.rescaledQ y) (digammaWeight y) ≤
            (C / R) * ((∑ y ∈ S, digammaWeight y * |opt.logRatio y|) + 1) := by
  let L := max (1 / (a₂ - a)) (1 / (b - b₂))
  have hL : 0 ≤ L := le_trans (by positivity [sub_pos.mpr ha₂]) (le_max_left _ _)
  obtain ⟨Rcomm, Ccomm, hRcomm, hCcomm, hcomm⟩ := fractional_commutator_localized hρ hlam hl hla
    (ha₂.le.trans (hab₂.trans hb₂.le)) hbr hr hL
  let κ := a ^ 2 / 4
  have ha : 0 < a := hl.trans_lt hla
  have hk : 0 < κ := by dsimp [κ]; positivity
  have ht := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 κ hk).comp
      (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0) : Tendsto (fun u : ℝ => u ^ 2) atTop atTop)).const_mul
      (9 * Real.exp 1 / 2)
  have hev : ∀ᶠ u : ℝ in atTop, (9 * Real.exp 1 / 2) * (u ^ 2 * Real.exp (-κ * u ^ 2)) ≤ 1 := by
    simpa only [Function.comp_apply, Real.rpow_one, mul_zero, Set.mem_Iic] using
      ht.eventually (Iic_mem_nhds (show (9 * Real.exp 1 / 2) * 0 < 1 by norm_num))
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.1 hev
  refine ⟨max R₁ Rcomm, Ccomm + 1, hRcomm.trans (le_max_right _ _), by positivity, ?_⟩
  intro A hA opt B R hRmax hdark S V hS hV
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  have hB₁ : 1 ≤ B := by dsimp [B]; linarith
  have hB₀ : 0 < B := zero_lt_one.trans_le hB₁
  have hR : 0 < R := by dsimp [R]; positivity
  have hRsq : R ^ 2 = 4 * B := by dsimp [R]; rw [mul_pow, Real.sq_sqrt hB₀.le]; norm_num
  let ξ := bumpCutoff a a₂ b₂ b
  let χ := fun u : ℝ => ξ (rootCoord u / R)
  have hχcont : Continuous χ := (continuous_bumpCutoff _ _ _ _).comp
    ((continuous_const.mul Real.continuous_sqrt).div_const R)
  have hχ (u : ℝ) : 0 ≤ χ u ∧ χ u ≤ 1 := bumpCutoff_mem_Icc _ _ _ _ _
  have hχhi (u : ℝ) (hu : B < u) : χ u = 0 := by
    apply bumpCutoff_eq_zero_right hb₂
    rw [le_div_iff₀ hR]
    have hb : b ≤ 1 := hbr.le.trans hr.le
    have hroot : R ≤ rootCoord u := by
      dsimp [R, rootCoord]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hu.le) (by norm_num)
    exact (mul_le_of_le_one_left hR.le hb).trans hroot
  have hχlo (u : ℝ) (hu : 0 ≤ u) (hua : u ≤ a ^ 2 * B) : χ u = 0 := by
    apply bumpCutoff_eq_zero_left ha₂
    rw [div_le_iff₀ hR]
    unfold rootCoord
    have hs : Real.sqrt u ≤ a * Real.sqrt B := by
      have hsq : u ≤ (a * Real.sqrt B) ^ 2 := by rw [mul_pow, Real.sq_sqrt hB₀.le]; exact hua
      exact (Real.sqrt_le_iff).mpr ⟨by positivity, hsq⟩
    dsimp [R]
    nlinarith only [hs]
  have hsum₀ (u : ℝ) (hu : u ∈ Ioi (0 : ℝ)) : 0 ≤
      χ u * (∑' y, poissonPmf u y * opt.logRatio y) := by
    by_cases hul : u < lam₀
    · rw [hχlo u hu.le (hul.le.trans hdark), zero_mul]
    · by_cases hub : B < u
      · rw [hχhi u hub, zero_mul]
      · exact mul_nonneg (hχ u).1 ((digammaDualGap_nonneg hu.le).trans
          ((opt.kkt_logRatio hlam hA₀).1 u (not_lt.mp hul) (not_lt.mp hub)))
  have hρ₀ := setIntegral_nonneg (μ := digammaMeasure hρ) measurableSet_Ioi hsum₀
  have hterm (i : Fin opt.k) :
      χ (opt.pts i + lam₀) * (∑' y, poissonPmf (opt.pts i + lam₀) y * opt.logRatio y) ≤
        Real.exp (-κ * R ^ 2) := by
    let u := opt.pts i + lam₀
    have hu : 0 ≤ u := add_nonneg (opt.pts_mem i).1 hlam
    rw [(opt.kkt_logRatio hlam hA₀).2 i]
    by_cases hua : u ≤ a ^ 2 * B
    · rw [hχlo u hu hua, zero_mul]
      exact (Real.exp_pos _).le
    · calc
        _ ≤ 1 * Real.exp (-u) := mul_le_mul (hχ u).2 (digammaDualGap_le_exp_neg hu)
          (digammaDualGap_nonneg hu) zero_le_one
        _ ≤ Real.exp (-κ * R ^ 2) := by
          rw [one_mul, hRsq]
          apply Real.exp_le_exp.mpr
          dsimp [κ]
          nlinarith only [not_le.mp hua]
  have hv : (∑ i : Fin opt.k, Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i * χ (opt.pts i + lam₀) *
        (∑' y, poissonPmf (opt.pts i + lam₀) y * opt.logRatio y)) ≤ 1 / R := by
    calc
      _ ≤ ∑ i : Fin opt.k, (Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i) * Real.exp (-κ * R ^ 2) :=
        Finset.sum_le_sum fun i _ => by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (hterm i)
            (mul_nonneg (Real.exp_pos _).le (opt.w.nonneg i))
      _ = Real.exp (dtpcCapNats lam₀ A A) * Real.exp (-κ * R ^ 2) := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, opt.w.sum_one, mul_one]
      _ ≤ (9 * Real.exp 1 / 2) * R * Real.exp (-κ * R ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        exact (exp_dtpcCapNats_le_sqrt hlam hA₀ hB₁ opt).trans_eq (by dsimp [R]; ring)
      _ ≤ 1 / R := by
        apply (le_div_iff₀ hR).mpr
        have h := hR₁ R ((le_max_left _ _).trans hRmax)
        nlinarith only [h]
  have hcomm_bound := hcomm hA opt ((le_max_right _ _).trans hRmax) S hS ξ
    (bumpCutoff_lipschitz ha₂ hb₂)
    (fun s t hs ht => by dsimp [ξ]; rw [bumpCutoff_eq_zero_left ha₂ hs, bumpCutoff_eq_zero_left ha₂ ht])
    (fun s t hs ht => by dsimp [ξ]; rw [bumpCutoff_eq_zero_right hb₂ hs, bumpCutoff_eq_zero_right hb₂ ht])
  have hidentity := commutator_identity hρ hlam hA opt hχcont hχ hB₀ hχhi
  have hplateau (y : ℕ) (hy : y ∈ V) : χ (y : ℝ) = 1 :=
    bumpCutoff_eq_one ha₂ hb₂ ((le_div_iff₀ hR).mpr (hV y hy).1) ((div_le_iff₀ hR).mpr (hV y hy).2)
  have hJ : (∑ y ∈ V, symKL (opt.rescaledQ y) (digammaWeight y)) ≤
      ∑' y : ℕ, χ (y : ℝ) * symKL (opt.rescaledQ y) (digammaWeight y) := by
    calc
      _ = ∑ y ∈ V, χ (y : ℝ) * symKL (opt.rescaledQ y) (digammaWeight y) :=
        Finset.sum_congr rfl (fun y hy => by rw [hplateau y hy, one_mul])
      _ ≤ _ := hidentity.1.sum_le_tsum V (fun y _ => mul_nonneg (hχ y).1
        (symKL_nonneg (opt.rescaledQ_pos hlam hA₀ y) (digammaWeight_pos y)))
  let G := ∑ y ∈ S, digammaWeight y * |opt.logRatio y|
  have hG : 0 ≤ G := Finset.sum_nonneg fun y _ => mul_nonneg (digammaWeight_pos y).le (abs_nonneg _)
  have htriangle := neg_le_abs (∑' y : ℕ, commutatorOp hρ opt χ y * opt.logRatio y)
  have hcom : |∑' y : ℕ, commutatorOp hρ opt χ y * opt.logRatio y| ≤ Ccomm / R * (G + 1) := hcomm_bound
  have hDj : ∑ y ∈ V, symKL (opt.rescaledQ y) (digammaWeight y) ≤ 1 / R + Ccomm / R * (G + 1) := by
    linarith only [hJ, hidentity.2.2, htriangle, hcom, hv, hρ₀]
  exact hDj.trans (by
    change 1 / R + Ccomm / R * (G + 1) ≤ (Ccomm + 1) / R * (G + 1)
    rw [add_div, add_mul]
    have h := mul_le_mul_of_nonneg_left (show 1 ≤ G + 1 by linarith) (show 0 ≤ 1 / R by positivity)
    linarith only [h])

run_cmd do
  let declaration := ``fractional_bump_energy_le
  let extra := (← Lean.collectAxioms declaration).filter
    (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
  unless extra.isEmpty do
    throwError "{declaration} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
