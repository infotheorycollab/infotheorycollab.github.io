import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthTernarySystem
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthTernaryCurvature

/-!
# Implicit Poisson three-atom branch at a transverse binary contact

Subtract the derivative along the binary face from the derivative along
the ternary branch. The first two equations then eliminate the change
in the endpoint weight and give the exact slope of the middle weight.
-/

open Filter Set
open scoped ContDiff Topology

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-- The Schur formula follows from the derivative of the difference
between the binary and ternary stationary paths. -/
theorem ternaryMiddleWeight_slope_of_stationary_branches
    {F : ℝ × (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ} {a₀ g : ℝ}
    {z : ℝ × ℝ × ℝ} {zB zT : ℝ → ℝ × ℝ × ℝ}
    (hF : DifferentiableAt ℝ F (a₀, z)) (hzB : zB a₀ = z) (hzT : zT a₀ = z)
    (hB : DifferentiableAt ℝ zB a₀) (hT : DifferentiableAt ℝ zT a₀)
    (hBzero : ∀ᶠ a in 𝓝 a₀, (F (a, zB a)).1 = 0)
    (hBq : ∀ᶠ a in 𝓝 a₀, (zB a).2.1 = 0)
    (hcross : HasDerivAt (fun a => (F (a, zB a)).2.1) g a₀)
    (hTzero : ∀ᶠ a in 𝓝 a₀, F (a, zT a) = 0)
    {G₁₁ G₁₂ G₂₂ Lp Lq Lt : ℝ}
    (hJac : fderiv ℝ F (a₀, z) ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ × ℝ) =
      ternaryStationaryJacobian G₁₁ G₁₂ G₂₂ Lp Lq Lt)
    (hG₁₁ : 0 < G₁₁) (hS : 0 < G₂₂ - G₁₂ ^ 2 / G₁₁) :
    HasDerivAt (fun a => (zT a).2.1) (g / (G₂₂ - G₁₂ ^ 2 / G₁₁)) a₀ := by
  let L := fderiv ℝ F (a₀, z)
  let dB := deriv zB a₀
  let dT := deriv zT a₀
  let P₁ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let P₂ := (ContinuousLinearMap.fst ℝ ℝ ℝ) ∘L (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hBpath : HasDerivAt (fun a => F (a, zB a)) (L (1, dB)) a₀ :=
    hF.hasFDerivAt.comp_hasDerivAt_of_eq a₀
      ((hasDerivAt_id a₀).prodMk hB.hasDerivAt) (by simp [hzB])
  have hTpath : HasDerivAt (fun a => F (a, zT a)) (L (1, dT)) a₀ :=
    hF.hasFDerivAt.comp_hasDerivAt_of_eq a₀
      ((hasDerivAt_id a₀).prodMk hT.hasDerivAt) (by simp [hzT])
  have hB₁ : (L (1, dB)).1 = 0 :=
    (P₁.hasFDerivAt.comp_hasDerivAt a₀ hBpath).unique
      ((hasDerivAt_const a₀ (0 : ℝ)).congr_of_eventuallyEq hBzero)
  have hB₂ : (L (1, dB)).2.1 = g := (P₂.hasFDerivAt.comp_hasDerivAt a₀ hBpath).unique hcross
  have hT' : L (1, dT) = 0 :=
    hTpath.unique ((hasDerivAt_const a₀ (0 : ℝ × ℝ × ℝ)).congr_of_eventuallyEq hTzero)
  have hdiff : L (0, dT - dB) = L (1, dT) - L (1, dB) := by
    rw [← map_sub]
    simp
  have hIdent := congrArg (fun J : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) => J (dT - dB)) hJac
  change L (0, dT - dB) = ternaryStationaryJacobian G₁₁ G₁₂ G₂₂ Lp Lq Lt (dT - dB) at hIdent
  rw [hdiff, hT', ternaryStationaryJacobian_apply] at hIdent
  have h₁ := congrArg Prod.fst hIdent
  have h₂ := congrArg (fun x : ℝ × ℝ × ℝ => x.2.1) hIdent
  simp only [Prod.fst_sub, Prod.snd_sub, zero_sub, Prod.fst_neg, Prod.snd_neg, hB₁, hB₂,
    neg_zero] at h₁ h₂
  have hdiffSlope : (dT - dB).2.1 = g / (G₂₂ - G₁₂ ^ 2 / G₁₁) := by
    refine ternaryMiddleWeight_slope (p := dT.1 - dB.1) hG₁₁ hS ?_ ?_
    · simpa only [Prod.snd_sub, Prod.fst_sub] using h₁.symm
    · simp only [Prod.snd_sub, Prod.fst_sub]
      linarith only [h₂]
  have hBq' : dB.2.1 = 0 :=
    (P₂.hasFDerivAt.comp_hasDerivAt a₀ hB.hasDerivAt).unique
      ((hasDerivAt_const a₀ (0 : ℝ)).congr_of_eventuallyEq hBq)
  simp only [Prod.snd_sub, Prod.fst_sub, hBq', sub_zero] at hdiffSlope
  exact (P₂.hasFDerivAt.comp_hasDerivAt a₀ hT.hasDerivAt).congr_deriv hdiffSlope

/-- At a binary Poisson contact with negative location curvature, the
signed three-equation system has a smooth local branch. The positive
transverse slope places all three weights and the middle location in the
feasible range on the right. -/
theorem poissonTernaryStationaryBranch_of_transverse_binary
    {b a p t g : ℝ} (hb : 0 < b) (ha : 0 < a)
    (hpl : 1 / 4 ≤ p) (hpr : p ≤ 3 / 4) (htₗ : -a < t) (htᵣ : t < a)
    (hzero : poissonTernaryKKTSystem b (a, p, 0, t) = 0)
    (hstationary : deriv (fun s => centeredPoissonTernaryDiv b ((a, p, 0, t), s)) t = 0)
    (hneg : deriv (deriv (fun s => centeredPoissonTernaryDiv b ((a, p, 0, t), s))) t < 0)
    (hg : 0 < g) {bin : ℝ → ℝ × ℝ × ℝ} (hbin₀ : bin a = (p, 0, t))
    (hbin : DifferentiableAt ℝ bin a)
    (hbinar : ∀ᶠ u in 𝓝 a, (poissonTernaryKKTSystem b (u, bin u)).1 = 0)
    (hbinq : ∀ᶠ u in 𝓝 a, (bin u).2.1 = 0)
    (hcross : HasDerivAt (fun u => (poissonTernaryKKTSystem b (u, bin u)).2.1) g a) :
    let lo := b ^ 2
    let u := (b + (a + t) / 2) ^ 2
    let hi := (b + a) ^ 2
    let Q := fun y => (1 - p) * poissonPmf lo y + p * poissonPmf hi y
    let d₁ := fun y => poissonPmf hi y - poissonPmf lo y
    let d₂ := fun y => poissonPmf u y - poissonPmf lo y
    let S := (∑' y, d₂ y ^ 2 / Q y) - (∑' y, d₁ y * d₂ y / Q y) ^ 2 / (∑' y, d₁ y ^ 2 / Q y)
    ∃ z : ℝ → ℝ × ℝ × ℝ, z a = (p, 0, t) ∧ ContDiffAt ℝ 3 z a ∧ 0 < S ∧
      HasDerivAt (fun u => (z u).2.1) (g / S) a ∧
      (∀ᶠ u in 𝓝 a, poissonTernaryKKTSystem b (u, z u) = 0) ∧
      ∀ᶠ u in 𝓝[>] a,
        0 < (z u).1 ∧ 0 < (z u).2.1 ∧ 0 < 1 - (z u).1 - (z u).2.1 ∧
          -u < (z u).2.2 ∧ (z u).2.2 < u := by
  intro lo u hi Q d₁ d₂ S
  have hp : 0 < p := by linarith
  have hpp : p < 1 := by linarith
  have hlow : b < b + (a + t) / 2 := by linarith only [htₗ]
  have hhigh : b + (a + t) / 2 < b + a := by linarith only [htᵣ]
  have hGram := poisson_ternary_gram_schur_pos (sq_pos_of_pos hb)
    (pow_lt_pow_left₀ hlow hb.le (by norm_num : 2 ≠ 0))
    (pow_lt_pow_left₀ hhigh (hb.trans hlow).le (by norm_num : 2 ≠ 0)) hpl hpr
  have hS : 0 < S := hGram.2
  obtain ⟨Lp, Lq, hJac⟩ := poissonTernaryKKTSystem_partial_eq_jacobian hb ha hpl hpr htₗ htᵣ hstationary
  have hF := poissonTernaryKKTSystem_contDiffAt hb ha hp hpp htₗ htᵣ 3
  obtain ⟨z, hz, hzsm, hzKKT, _⟩ := ternaryStationary_implicitBranch
    hF (by norm_num) hzero hJac hGram.1 hS hneg.ne
  have hdz := ternaryMiddleWeight_slope_of_stationary_branches
    (hF.differentiableAt (by norm_num : (3 : ℕ∞ω) ≠ 0)) hbin₀ hz hbin
    (hzsm.differentiableAt (by norm_num : (3 : ℕ∞ω) ≠ 0)) hbinar hbinq hcross hzKKT
    hJac hGram.1 hS
  refine ⟨z, hz, hzsm, hS, hdz, hzKKT, ?_⟩
  have hLinear := ternaryWeight_eventually_ge_linear
    (show (z a).2.1 = 0 by rw [hz]) hdz (div_pos hg hS)
  have hpos : ∀ᶠ u in 𝓝 a, 0 < (z u).1 ∧ 0 < 1 - (z u).1 - (z u).2.1 ∧
      -u < (z u).2.2 ∧ (z u).2.2 < u := by
    have hcont := hzsm.continuousAt
    have hP : ContinuousAt (fun u => (z u).1) a := hcont.fst
    have hW : ContinuousAt (fun u => 1 - (z u).1 - (z u).2.1) a := by fun_prop
    have hL : ContinuousAt (fun u => (z u).2.2 + u) a := by fun_prop
    have hR : ContinuousAt (fun u => u - (z u).2.2) a := by fun_prop
    have hp₀ : 0 < (z a).1 := by simpa only [hz] using hp
    have hw₀ : 0 < 1 - (z a).1 - (z a).2.1 := by simp [hz]; linarith
    have hl₀ : 0 < (z a).2.2 + a := by rw [hz]; dsimp; linarith only [htₗ]
    have hr₀ : 0 < a - (z a).2.2 := by rw [hz]; dsimp; linarith only [htᵣ]
    filter_upwards [hP.eventually (Ioi_mem_nhds hp₀), hW.eventually (Ioi_mem_nhds hw₀),
      hL.eventually (Ioi_mem_nhds hl₀), hR.eventually (Ioi_mem_nhds hr₀)] with w h1 h2 h3 h4
    exact ⟨h1, h2, by linarith [show 0 < (z w).2.2 + w from h3],
      by linarith [show 0 < w - (z w).2.2 from h4]⟩
  filter_upwards [hLinear, hpos.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with w hw hfeas hwa
  have hq := (mul_pos (half_pos (div_pos hg hS)) (sub_pos.mpr (show a < w from hwa))).trans_le hw
  exact ⟨hfeas.1, hq, hfeas.2⟩

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  for thm in [``InfoTheory.PaperProofs.PoissonChannelSupportBounds.ternaryMiddleWeight_slope_of_stationary_branches,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.poissonTernaryStationaryBranch_of_transverse_binary] do
    let axioms ← Lean.collectAxioms thm
    let unexpected := axioms.filter (fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound)
    unless unexpected.isEmpty do
      throwError "{thm} depends on non-standard axioms: {unexpected}"
