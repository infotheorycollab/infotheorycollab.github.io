import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.StationaryExteriorContinuation
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.CurveRootAtOne
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.PoleCoordinateLimits
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.PoleRemovable

/-! The actual normalized continuation quotient has a finite exterior
limit at the exceptional point, in each arrival-rate regime. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

open Complex Filter Metric Set Topology
open scoped ENNReal

/-- The exterior region on which the unit-disk kernel root is selected. -/
def kernelExterior (P : Params3) (law : ArrivalLaw) : Set ℂ :=
  {x : ℂ | 1 ≤ ‖x‖ ∧ x ≠ 1 ∧ ‖x‖ < P.xEq law}

private theorem complexQueuePgf_queue3_continuousOn (π : PMF (ℕ × ℕ)) :
    ContinuousOn (complexQueuePgf π 0) (closedBall 0 1) := by
  have hw (q : ℕ × ℕ) : ‖(0 : ℂ) ^ q.1‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (by simp)
  exact complex_pgf_continuousOn π Prod.snd _ hw

theorem arrivalPGF_eventually_ne_zero_one (law : ArrivalLaw) (lam : ℝ) :
    ∀ᶠ x in 𝓝 (1 : ℂ), arrivalPGF law lam x ≠ 0 := by
  have h1 : arrivalPGF law lam 1 = 1 := by cases law <;> simp [arrivalPGF]
  have hC : ContinuousAt (arrivalPGF law lam) (1 : ℂ) := by
    cases law
    · unfold arrivalPGF
      fun_prop
    · have hn : (1 : ℂ) + (lam : ℂ) * (1 - (1 : ℂ)) ≠ 0 := by simp
      unfold arrivalPGF
      fun_prop (disch := first | assumption | norm_num)
  exact hC.eventually_ne (h1.symm ▸ one_ne_zero)

private theorem exterior_ratio_of_surviving_coordinate
    {F : Filter ℂ} {u v : ℂ → ℂ} {lim : ℂ}
    (hu : Tendsto u F (𝓝 0)) (hv : Tendsto v F (𝓝 lim)) (hne : lim ≠ 0) :
    (∀ᶠ x in F, v x ≠ 0) ∧ Tendsto (fun x => u x / v x) F (𝓝 0) := by
  have h := hu.div hv hne
  have he : u / v = (fun x => u x / v x) := rfl
  change Tendsto (u / v) F (𝓝 (0 / lim)) at h
  rw [he, zero_div] at h
  exact ⟨hv.eventually_ne hne, h⟩

/-- The exterior continuation quotient always has a finite limit at one.
Its proof uses the real limit of the actual selected kernel root, including
the case where the two roots coincide. -/
theorem aloha_stationary_quotient_tendsto_at_one {P : Params3} (hB1 : P.Branch1) (law : ArrivalLaw)
    (π : PMF (ℕ × ℕ)) :
    ∃ L : ℂ, Tendsto
      (fun x => stationaryKernelQuotient P π x (Params3.unitKernelSelectedRoot hB1 law x))
      (𝓝[kernelExterior P law] (1 : ℂ)) (𝓝 L) := by
  let S := kernelExterior P law
  let F := 𝓝[S] (1 : ℂ)
  let f := Params3.unitKernelSelectedRoot hB1 law
  let Y : ℂ := if P.s3 < P.lam3 then (P.yEq law : ℂ) else 1
  let u : ℂ → ℂ := fun x => x⁻¹ - 1
  let v : ℂ → ℂ := fun x => (f x)⁻¹ - 1
  let m : ℂ := (π (0, 0)).toReal
  let H : ℂ → ℂ := fun x => (complexQueuePgf π 0 (f x) - m) / m
  let Hlim : ℂ := (complexQueuePgf π 0 Y - m) / m
  have hX : Tendsto (fun x : ℂ => x) F (𝓝 1) := nhdsWithin_le_nhds
  have hFpunct : F ≤ 𝓝[≠] (1 : ℂ) := nhdsWithin_mono _ (fun _ hx => hx.2.1)
  have hF0 : ∀ᶠ x in F, x ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact norm_pos_iff.mp (zero_lt_one.trans_le (show 1 ≤ ‖x‖ from hx.1))
  have hF1 : ∀ᶠ x in F, x ≠ 1 := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact hx.2.1
  have hu0 : Tendsto u F (𝓝 0) := by
    simpa [u] using (hX.inv₀ one_ne_zero).sub
      (tendsto_const_nhds : Tendsto (fun _ : ℂ => (1 : ℂ)) F (𝓝 1))
  have huNe : ∀ᶠ x in F, u x ≠ 0 := by
    filter_upwards [hF1] with x hx
    intro h
    have h' : x⁻¹ = 1 := sub_eq_zero.mp h
    exact hx (by simpa using congrArg Inv.inv h')
  have hfT : Tendsto f F (𝓝 Y) := Params3.lemma1_annulus_selected_root_tendsto_at_one hB1 law
  have hY0 : Y ≠ 0 := by
    by_cases h : P.s3 < P.lam3
    · dsimp only [Y]
      rw [if_pos h]
      exact Complex.ofReal_ne_zero.mpr (Params3.yEq_pos hB1 law).ne'
    · simp [Y, h]
  have hYN : ‖Y‖ ≤ 1 := by
    by_cases h : P.s3 < P.lam3
    · dsimp only [Y]
      rw [if_pos h, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Params3.yEq_pos hB1 law)]
      exact ((Params3.yEq_lt_one_iff hB1 law).2 h).le
    · simp [Y, h]
  have hfWithin : Tendsto f F (𝓝[closedBall 0 1] Y) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hfT, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact mem_closedBall_zero_iff.mpr
      (Params3.lemma1_annulus_selected_root_holomorphic hB1 law hx.1 hx.2.1 hx.2.2).2.1.le
  have hH : Tendsto H F (𝓝 Hlim) := by
    have hC : Tendsto (complexQueuePgf π 0) (𝓝[closedBall 0 1] Y) (𝓝 (complexQueuePgf π 0 Y)) :=
      complexQueuePgf_queue3_continuousOn π Y (mem_closedBall_zero_iff.mpr hYN)
    exact ((hC.comp hfWithin).sub tendsto_const_nhds).div_const _
  have hker : ∀ᶠ x in F, x ≠ 0 ∧ f x ≠ 0 ∧
      arrivalPGF law P.lam2 x * arrivalPGF law P.lam3 (f x) ≠ 0 ∧ kernelR P law x (f x) = 0 := by
    filter_upwards [self_mem_nhdsWithin, hF0,
      (arrivalPGF_eventually_ne_zero_one law P.lam2).filter_mono nhdsWithin_le_nhds]
      with x hx hx0 hp
    obtain ⟨_, hy0, hpy, hr⟩ :=
      Params3.lemma1_annulus_selected_root_kernel hB1 law hx.1 hx.2.1 hx.2.2 hp
    exact ⟨hx0, hy0, mul_ne_zero hp hpy, hr⟩
  have hQ : (fun x => stationaryKernelQuotient P π x (f x)) =
      P.continuedH2Quotient 1 u v H := by
    funext x
    simp [stationaryKernelQuotient, Params3.continuedH2Quotient, u, v, H, m]
  change ∃ L, Tendsto (fun x => stationaryKernelQuotient P π x (f x)) F (𝓝 L)
  rw [hQ]
  have hex (a b : ℂ) (d : ℂ → ℂ) (hd : ∀ᶠ x in F, d x ≠ 0)
      (hu' : Tendsto (fun x => u x / d x) F (𝓝 a))
      (hv' : Tendsto (fun x => v x / d x) F (𝓝 b))
      (hden : (P.c : ℂ) * a - (P.s3 : ℂ) * b ≠ 0) :
      ∃ L, Tendsto (P.continuedH2Quotient 1 u v H) F (𝓝 L) :=
    ⟨_, P.continuedH2Quotient_tendsto_of_coordinate_limits 1 u v H d hH hd hu' hv' hden⟩
  have atV (hvNe : ∀ᶠ x in F, v x ≠ 0) (huv : Tendsto (fun x => u x / v x) F (𝓝 0)) :
      ∃ L, Tendsto (P.continuedH2Quotient 1 u v H) F (𝓝 L) := by
    have hvv : Tendsto (fun x => v x / v x) F (𝓝 1) :=
      tendsto_const_nhds.congr' (hvNe.mono fun _ hx => (div_self hx).symm)
    exact hex 0 1 v hvNe huv hvv (by simp [Complex.ofReal_ne_zero.mpr P.s3_pos.ne'])
  by_cases hsuper : P.s3 < P.lam3
  · have hY_lt : ‖Y‖ < 1 := by
      dsimp only [Y]
      rw [if_pos hsuper, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Params3.yEq_pos hB1 law)]
      exact (Params3.yEq_lt_one_iff hB1 law).2 hsuper
    have hv : Tendsto v F (𝓝 (Y⁻¹ - 1)) :=
      (hfT.inv₀ hY0).sub (tendsto_const_nhds : Tendsto (fun _ : ℂ => (1 : ℂ)) F (𝓝 1))
    have hvNe : Y⁻¹ - 1 ≠ 0 := by
      intro h
      have h' : Y⁻¹ = 1 := sub_eq_zero.mp h
      have hY1 : Y = 1 := by simpa using congrArg Inv.inv h'
      rw [hY1, norm_one] at hY_lt
      exact (lt_irrefl _) hY_lt
    obtain ⟨hn, ht⟩ := exterior_ratio_of_surviving_coordinate hu0 hv hvNe
    exact atV hn ht
  · have hY : Y = 1 := if_neg hsuper
    rw [hY] at hfT
    obtain ⟨hsub, hcrit⟩ := Params3.kernel_coordinate_ratios_of_unit_limit_at_filter hB1 law f hFpunct hfT hker
    rcases lt_or_eq_of_le (le_of_not_gt hsuper) with h | h
    · let b : ℂ := ((-((P.s2 - P.lam2) / (P.s3 - P.lam3)) : ℝ) : ℂ)
      have hden : (P.c : ℂ) * 1 - (P.s3 : ℂ) * b ≠ 0 := by
        have hp := (Params3.lemma2_part2_x1_regimes hB1 law).2.1 h
        have hp' : 0 < P.c * 1 - P.s3 * (-((P.s2 - P.lam2) / (P.s3 - P.lam3))) := by linarith
        dsimp only [b]
        exact_mod_cast hp'.ne'
      exact hex 1 b u huNe
        (tendsto_const_nhds.congr' (huNe.mono fun _ hx => (div_self hx).symm)) (hsub h) hden
    · exact atV (hcrit h).1 (hcrit h).2

open Lean Elab Command in
run_cmd do
  for n in [``arrivalPGF_eventually_ne_zero_one, ``aloha_stationary_quotient_tendsto_at_one] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
