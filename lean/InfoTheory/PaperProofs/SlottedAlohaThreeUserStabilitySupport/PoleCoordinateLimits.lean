import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.Defs

/-! Factoring the kernel in inverse coordinates gives the subcritical
and critical ratios without a Puiseux expansion once the sheet tends to one. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability.Params3

noncomputable section

open Complex Filter Topology

variable {P : Params3}

private def shiftedArrivalDen (law : ArrivalLaw) (lam : ℝ) : ℂ :=
  match law with
  | .bernoulli => 1 - (lam : ℂ)
  | .geometric => 1

private lemma arrivalPGF_inv_shift (law : ArrivalLaw) (lam : ℝ) {x : ℂ}
    (hx : x ≠ 0) (hφ : arrivalPGF law lam x ≠ 0) :
    (arrivalPGF law lam x)⁻¹ =
      1 + (lam : ℂ) * (x⁻¹ - 1) / (1 + shiftedArrivalDen law lam * (x⁻¹ - 1)) := by
  let u := x⁻¹ - 1
  have hxi := mul_inv_cancel₀ hx
  have hu : x * u = 1 - x := by dsimp only [u]; linear_combination hxi
  cases law
  · let d := 1 + (1 - (lam : ℂ)) * u
    have hxd : x * d = arrivalPGF .bernoulli lam x := by
      dsimp only [d, arrivalPGF]
      linear_combination (1 - (lam : ℂ)) * hu
    have hxd0 : x * d ≠ 0 := by rw [hxd]; exact hφ
    have hd : d ≠ 0 := right_ne_zero_of_mul hxd0
    change (arrivalPGF .bernoulli lam x)⁻¹ = 1 + (lam : ℂ) * u / d
    apply mul_left_cancel₀ hφ
    calc
      _ = 1 := mul_inv_cancel₀ hφ
      _ = x * (d + (lam : ℂ) * u) := by
        dsimp only [d]
        linear_combination -hu
      _ = _ := by
        rw [← hxd]
        field_simp [hd] <;> ring
  · have hd : (1 : ℂ) + u ≠ 0 := by
      rw [show 1 + u = x⁻¹ by dsimp [u]; ring]
      exact inv_ne_zero hx
    have he : 1 - x = u / (1 + u) := by
      rw [eq_div_iff hd]
      linear_combination -hu
    change ((1 + (lam : ℂ) * (1 - x))⁻¹)⁻¹ = 1 + (lam : ℂ) * u / (1 + 1 * u)
    rw [inv_inv, he, one_mul, mul_div_assoc]

def shiftedKernelU (P : Params3) (law : ArrivalLaw) (u v : ℂ) : ℂ :=
  ((P.lam2 : ℂ) / (1 + shiftedArrivalDen law P.lam2 * u)) *
      (1 + (P.lam3 : ℂ) * v / (1 + shiftedArrivalDen law P.lam3 * v)) - (P.s2 : ℂ)

def shiftedKernelV (P : Params3) (law : ArrivalLaw) (v : ℂ) : ℂ :=
  (P.lam3 : ℂ) / (1 + shiftedArrivalDen law P.lam3 * v) - (P.s3 : ℂ)

theorem kernelR_shifted_factorization (law : ArrivalLaw) {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hpgf : arrivalPGF law P.lam2 x * arrivalPGF law P.lam3 y ≠ 0) :
    kernelR P law x y =
      (x⁻¹ - 1) * P.shiftedKernelU law (x⁻¹ - 1) (y⁻¹ - 1) +
        (y⁻¹ - 1) * P.shiftedKernelV law (y⁻¹ - 1) := by
  unfold kernelR shiftedKernelU shiftedKernelV
  rw [mul_inv_rev, arrivalPGF_inv_shift law P.lam2 hx (left_ne_zero_of_mul hpgf),
    arrivalPGF_inv_shift law P.lam3 hy (right_ne_zero_of_mul hpgf)]
  simp only [div_eq_mul_inv]
  ring

/-- A sheet that tends to the double or unit root at one gives the
normalized coordinate ratios used for removal of the stationary PGF pole. -/
theorem kernel_coordinate_ratios_of_unit_limit_at_filter (hB1 : P.Branch1) (law : ArrivalLaw) (y : ℂ → ℂ)
    {F : Filter ℂ} (hF : F ≤ 𝓝[≠] (1 : ℂ))
    (hy1 : Tendsto y F (𝓝 1))
    (hker : ∀ᶠ x in F,
      x ≠ 0 ∧ y x ≠ 0 ∧ arrivalPGF law P.lam2 x * arrivalPGF law P.lam3 (y x) ≠ 0 ∧
        kernelR P law x (y x) = 0) :
    let u := fun x : ℂ => x⁻¹ - 1
    let v := fun x : ℂ => (y x)⁻¹ - 1
    (P.lam3 < P.s3 → Tendsto (fun x => v x / u x) F
      (𝓝 ((-((P.s2 - P.lam2) / (P.s3 - P.lam3)) : ℝ) : ℂ))) ∧
    (P.lam3 = P.s3 → (∀ᶠ x in F, v x ≠ 0) ∧
      Tendsto (fun x => u x / v x) F (𝓝 0)) := by
  let u := fun x : ℂ => x⁻¹ - 1
  let v := fun x : ℂ => (y x)⁻¹ - 1
  let Au := fun x => P.shiftedKernelU law (u x) (v x)
  let Bv := fun x => P.shiftedKernelV law (v x)
  have hx1 : Tendsto (fun x : ℂ => x) F (𝓝 1) := hF.trans nhdsWithin_le_nhds
  have hu0 : Tendsto u F (𝓝 0) := by
    simpa [u] using (hx1.inv₀ one_ne_zero).sub
      (tendsto_const_nhds : Tendsto (fun _ : ℂ => (1 : ℂ)) _ _)
  have hv0 : Tendsto v F (𝓝 0) := by
    simpa [v] using (hy1.inv₀ one_ne_zero).sub
      (tendsto_const_nhds : Tendsto (fun _ : ℂ => (1 : ℂ)) _ _)
  have hU : Tendsto (fun x => 1 + shiftedArrivalDen law P.lam2 * u x) F (𝓝 1) := by
    simpa using (tendsto_const_nhds : Tendsto (fun _ : ℂ => (1 : ℂ)) _ _).add
      (tendsto_const_nhds.mul hu0 :
        Tendsto (fun x => shiftedArrivalDen law P.lam2 * u x) _ (𝓝 (shiftedArrivalDen law P.lam2 * 0)))
  have hV : Tendsto (fun x => 1 + shiftedArrivalDen law P.lam3 * v x) F (𝓝 1) := by
    simpa using (tendsto_const_nhds : Tendsto (fun _ : ℂ => (1 : ℂ)) _ _).add
      (tendsto_const_nhds.mul hv0 :
        Tendsto (fun x => shiftedArrivalDen law P.lam3 * v x) _ (𝓝 (shiftedArrivalDen law P.lam3 * 0)))
  have hBv : Tendsto Bv F (𝓝 ((P.lam3 : ℂ) - (P.s3 : ℂ))) := by
    simpa only [Bv, shiftedKernelV, Pi.div_apply, div_one] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℂ => (P.lam3 : ℂ)) _ _).div hV one_ne_zero).sub
        (tendsto_const_nhds : Tendsto (fun _ : ℂ => (P.s3 : ℂ)) _ _)
  have hAu : Tendsto Au F (𝓝 ((P.lam2 : ℂ) - (P.s2 : ℂ))) := by
    have hleft := (tendsto_const_nhds : Tendsto (fun _ : ℂ => (P.lam2 : ℂ)) _ _).div hU one_ne_zero
    have hvn := (tendsto_const_nhds : Tendsto (fun _ : ℂ => (P.lam3 : ℂ)) _ _).mul hv0
    have hright := (tendsto_const_nhds : Tendsto (fun _ : ℂ => (1 : ℂ)) _ _).add
      (hvn.div hV one_ne_zero)
    simpa only [Au, shiftedKernelU, Pi.div_apply, div_one, mul_zero, add_zero, mul_one] using
      (hleft.mul hright).sub (tendsto_const_nhds : Tendsto (fun _ : ℂ => (P.s2 : ℂ)) _ _)
  have hre : ∀ᶠ x in F, u x * Au x + v x * Bv x = 0 := by
    filter_upwards [hker] with x hx
    exact (kernelR_shifted_factorization law hx.1 hx.2.1 hx.2.2.1).symm.trans hx.2.2.2
  have hpunctured : ∀ᶠ x in 𝓝[≠] (1 : ℂ), x ≠ 1 := self_mem_nhdsWithin
  have hu_ne : ∀ᶠ x in F, u x ≠ 0 := by
    filter_upwards [hpunctured.filter_mono hF] with x hx
    have hne : x ≠ 1 := hx
    intro he
    apply hne
    have hi : x⁻¹ = 1 := sub_eq_zero.mp he
    simpa using congrArg Inv.inv hi
  have hAuNe : (P.lam2 : ℂ) - (P.s2 : ℂ) ≠ 0 := by
    exact_mod_cast (sub_ne_zero.mpr (P.lam2_lt_s2 hB1).ne)
  constructor
  · intro hlt
    have hbne : (P.lam3 : ℂ) - (P.s3 : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hlt.ne
    have ht := hAu.neg.div hBv hbne
    have hl :
        (-((P.lam2 : ℂ) - (P.s2 : ℂ))) / ((P.lam3 : ℂ) - (P.s3 : ℂ)) =
          ((-((P.s2 - P.lam2) / (P.s3 - P.lam3)) : ℝ) : ℂ) := by
      push_cast
      rw [show -((P.lam2 : ℂ) - (P.s2 : ℂ)) = (P.s2 : ℂ) - (P.lam2 : ℂ) by ring,
        show (P.lam3 : ℂ) - (P.s3 : ℂ) = -((P.s3 : ℂ) - (P.lam3 : ℂ)) by ring, div_neg]
    rw [hl] at ht
    refine ht.congr' ?_
    filter_upwards [hre, hu_ne, hBv.eventually_ne hbne] with x he hux hbx
    apply (div_eq_div_iff hbx hux).mpr
    linear_combination -he
  · intro hcrit
    have hAv : ∀ᶠ x in F, Au x ≠ 0 := hAu.eventually_ne hAuNe
    have hnv : ∀ᶠ x in F, v x ≠ 0 := by
      filter_upwards [hre, hu_ne, hAv] with x he hux hax
      intro hz
      rw [hz, zero_mul, add_zero] at he
      exact mul_ne_zero hux hax he
    refine ⟨hnv, ?_⟩
    have ht := hBv.neg.div hAu hAuNe
    rw [hcrit, sub_self, neg_zero, zero_div] at ht
    refine ht.congr' ?_
    filter_upwards [hre, hnv, hAv] with x he hvx hax
    apply (div_eq_div_iff hax hvx).mpr
    linear_combination -he

/-- A sheet that tends to the double or unit root at one gives the
normalized coordinate ratios used for removal of the stationary PGF pole. -/
theorem lemma2_coordinate_ratios_of_unit_limit (hB1 : P.Branch1) (law : ArrivalLaw) (y : ℂ → ℂ)
    (hy1 : Tendsto y (𝓝[≠] (1 : ℂ)) (𝓝 1))
    (hker : ∀ᶠ x in 𝓝[≠] (1 : ℂ),
      x ≠ 0 ∧ y x ≠ 0 ∧ arrivalPGF law P.lam2 x * arrivalPGF law P.lam3 (y x) ≠ 0 ∧
        kernelR P law x (y x) = 0) :
    let u := fun x : ℂ => x⁻¹ - 1
    let v := fun x : ℂ => (y x)⁻¹ - 1
    (P.lam3 < P.s3 → Tendsto (fun x => v x / u x) (𝓝[≠] (1 : ℂ))
      (𝓝 ((-((P.s2 - P.lam2) / (P.s3 - P.lam3)) : ℝ) : ℂ))) ∧
    (P.lam3 = P.s3 → (∀ᶠ x in 𝓝[≠] (1 : ℂ), v x ≠ 0) ∧
      Tendsto (fun x => u x / v x) (𝓝[≠] (1 : ℂ)) (𝓝 0)) :=
  kernel_coordinate_ratios_of_unit_limit_at_filter hB1 law y le_rfl hy1 hker

end

open Lean Elab Command in
run_cmd do
  for n in [``kernelR_shifted_factorization, ``kernel_coordinate_ratios_of_unit_limit_at_filter,
      ``lemma2_coordinate_ratios_of_unit_limit] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability.Params3
