import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelaySyntheticObservation

/-! Conditional Gaussian densities of the physical synthetic-observation experiment. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
namespace RelayCode

variable {n M K : ℕ} (c : RelayCode n M K)

/-- The physical label, relay output, probe and synthetic observation have the
successive conditional Gaussian densities used in the factorization proof. -/
theorem relaySynthetic_observations_lintegral [NeZero M] (S t : ℝ) {w : ℝ} (hw : 0 < w)
    (π : Measure (Fin M)) [IsProbabilityMeasure π]
    {L : Fin M × V n × V n × V n → ℝ≥0∞} (hL : Measurable L) :
    (∫⁻ p, L (p.1.1, c.Z S p.1, c.relayProbe S t p.1, c.relaySyntheticB S w p)
      ∂(relaySyntheticLaw n π)) =
      ∫⁻ i, (∫⁻ z : V n,
        (∫⁻ a : V n,
          (∫⁻ b : V n, L (i, z, a, b) *
            ENNReal.ofReal (gd w (b - z - (w * Real.sqrt S) • c.x i))) *
          ENNReal.ofReal (gd 1 (a - Real.sqrt t • z))) *
        ENNReal.ofReal (gd 1 (z - Real.sqrt S • c.x i))) ∂π := by
  let Ω := Fin M × V n × V n
  let γ := gam n 1
  let T (p : Ω × V n) :=
    (p.1.1, c.Z S p.1, c.relayProbe S t p.1, c.relaySyntheticB S w p)
  let B (i : Fin M) (z : V n) := z + (w * Real.sqrt S) • c.x i
  let pB (p : Fin M × V n × V n × V n) := ENNReal.ofReal (gd w (p.2.2.2 - B p.1 p.2.1))
  let pA (p : Fin M × V n × V n) := ENNReal.ofReal (gd 1 (p.2.2 - Real.sqrt t • p.2.1))
  let v (p : Fin M × V n × V n) := ∫⁻ b : V n, L (p.1, p.2.1, p.2.2, b) *
    pB (p.1, p.2.1, p.2.2, b)
  let q (p : Fin M × V n) := ∫⁻ a : V n, v (p.1, p.2, a) * pA (p.1, p.2, a)
  let S₀ (p : Ω) := (p.1, c.Z S p, c.relayProbe S t p)
  have hA : Measurable (c.relayProbe S t) :=
    ((measurable_const (a := Real.sqrt t)).smul (c.measurable_Z S)).add
      (measurable_snd.comp measurable_snd)
  have hS₀ : Measurable S₀ :=
    measurable_fst.prodMk ((c.measurable_Z S).prodMk hA)
  have hT : Measurable T := (measurable_fst.comp measurable_fst).prodMk
    (((c.measurable_Z S).comp measurable_fst).prodMk
      ((hA.comp measurable_fst).prodMk (c.measurable_relaySyntheticB S w)))
  have hpB : Measurable pB := ((measurable_gd w).comp
    ((measurable_snd.comp (measurable_snd.comp measurable_snd)).sub
      ((measurable_fst.comp measurable_snd).add ((measurable_const (a := w * Real.sqrt S)).smul
        ((measurable_of_finite c.x).comp measurable_fst))))).ennreal_ofReal
  have hpA : Measurable pA := ((measurable_gd 1).comp
    ((measurable_snd.comp measurable_snd).sub
      ((measurable_const (a := Real.sqrt t)).smul (measurable_fst.comp measurable_snd)))).ennreal_ofReal
  have hv : Measurable v := by
    let A (p : (Fin M × V n × V n) × V n) := (p.1.1, p.1.2.1, p.1.2.2, p.2)
    have hA : Measurable A := (measurable_fst.comp measurable_fst).prodMk
      ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
        ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd))
    have hInt : Measurable (fun p => L (A p) * pB (A p)) := (hL.mul hpB).comp hA
    exact hInt.lintegral_prod_right'
  have hq : Measurable q := by
    let A (p : (Fin M × V n) × V n) := (p.1.1, p.1.2, p.2)
    have hA : Measurable A := (measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    have hInt : Measurable (fun p => v (A p) * pA (A p)) := (hv.mul hpA).comp hA
    exact hInt.lintegral_prod_right'
  have hBShift (p : Ω) :
      (∫⁻ b, L (T (p, b)) ∂γ) = v (S₀ p) := by
    let g (b : V n) := L (p.1, c.Z S p, c.relayProbe S t p, b)
    have hg : Measurable g := hL.comp (measurable_const.prodMk
      (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
    change (∫⁻ b, g (B p.1 (c.Z S p) + Real.sqrt w • b) ∂(gam n 1)) = v (S₀ p)
    rw [lintegral_gam_shift_scale _ hw hg] <;> rfl
  have hAShift (i : Fin M) (z : V n) :
      (∫⁻ a : V n, v (i, z, Real.sqrt t • z + a) ∂γ) = q (i, z) := by
    let g (a : V n) := v (i, z, a)
    have hg : Measurable g := hv.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    change (∫⁻ a, g (Real.sqrt t • z + a) ∂(gam n 1)) = q (i, z)
    rw [lintegral_gam_shift_one _ hg] <;> rfl
  have hZShift (i : Fin M) :
      (∫⁻ z : V n, q (i, Real.sqrt S • c.x i + z) ∂γ) =
        ∫⁻ z : V n, q (i, z) * ENNReal.ofReal (gd 1 (z - Real.sqrt S • c.x i)) := by
    exact lintegral_gam_shift_one _ (hq.comp measurable_prodMk_left)
  change (∫⁻ p, L (T p) ∂((priorLaw n π).prod γ)) = _
  have hLT : Measurable (fun p : Ω × V n => L (T p)) := hL.comp hT
  rw [lintegral_prod _ hLT.aemeasurable]
  simp_rw [hBShift]
  change (∫⁻ p, v (S₀ p) ∂(π.prod (γ.prod γ))) = _
  have hvS : Measurable (fun p : Ω => v (S₀ p)) := hv.comp hS₀
  rw [lintegral_prod _ hvS.aemeasurable]
  refine lintegral_congr fun i => ?_
  have hMeas : Measurable (fun p : V n × V n => v (S₀ (i, p))) :=
    (hv.comp hS₀).comp measurable_prodMk_left
  rw [lintegral_prod _ hMeas.aemeasurable]
  change (∫⁻ z, ∫⁻ a, v (i, Real.sqrt S • c.x i + z,
    Real.sqrt t • (Real.sqrt S • c.x i + z) + a) ∂γ ∂γ) = _
  simp_rw [hAShift, hZShift]
  simp only [q, v, pB, B, pA, sub_add_eq_sub_sub]

/-- The part of the synthetic joint density that depends on the codeword. -/
noncomputable def relaySyntheticCodeWeight (S w : ℝ) (i : Fin M) (b : V n) : ℝ :=
  Real.exp (-((1 + w) * S / 2) * nsq (c.x i) + Real.sqrt S * dot b (c.x i))

/-- The other part of the synthetic joint density, including the relay cell. -/
noncomputable def relaySyntheticRelayWeight (t w : ℝ) (j : Fin K) (z a b : V n) : ℝ :=
  if c.f z = j then
    (1 / Real.sqrt (2 * Real.pi * 1)) ^ n * (1 / Real.sqrt (2 * Real.pi * w)) ^ n *
      gd 1 (a - Real.sqrt t • z) * Real.exp (-nsq z / 2 - nsq (b - z) / (2 * w))
  else 0

/-- On the actual synthetic extension, conditioning on the relay index keeps
precisely the relay-cell factor in the factorized density. -/
theorem relaySynthetic_factorized_lintegral [NeZero M]
    {S : ℝ} (hS : 0 ≤ S) (t : ℝ) {w : ℝ} (hw : 0 < w)
    (π : Measure (Fin M)) [IsProbabilityMeasure π]
    {L : Fin M × Fin K × V n × V n × V n → ℝ≥0∞} (hL : Measurable L) :
    (∫⁻ p, L (p.1.1, c.J S p.1, c.Z S p.1, c.relayProbe S t p.1, c.relaySyntheticB S w p)
      ∂(relaySyntheticLaw n π)) =
      ∫⁻ i, (∫⁻ z : V n, ∫⁻ a : V n, ∫⁻ b : V n, L (i, c.f z, z, a, b) *
        ENNReal.ofReal (c.relaySyntheticCodeWeight S w i b) *
        ENNReal.ofReal (c.relaySyntheticRelayWeight t w (c.f z) z a b)) ∂π := by
  let H (p : Fin M × V n × V n × V n) := L (p.1, c.f p.2.1, p.2)
  have hH : Measurable H := hL.comp (measurable_fst.prodMk
    ((c.hf.comp (measurable_fst.comp measurable_snd)).prodMk measurable_snd))
  let dZ (i : Fin M) (z : V n) := ENNReal.ofReal (gd 1 (z - Real.sqrt S • c.x i))
  let dA (z a : V n) := ENNReal.ofReal (gd 1 (a - Real.sqrt t • z))
  let dB (i : Fin M) (z b : V n) :=
    ENNReal.ofReal (gd w (b - z - (w * Real.sqrt S) • c.x i))
  change (∫⁻ p, H (p.1.1, c.Z S p.1, c.relayProbe S t p.1, c.relaySyntheticB S w p)
    ∂(relaySyntheticLaw n π)) = _
  rw [c.relaySynthetic_observations_lintegral S t hw π hH]
  apply lintegral_congr
  intro i
  apply lintegral_congr
  intro z
  let B (a b : V n) := H (i, z, a, b) * dB i z b
  have hD : Measurable (dB i z) := ((measurable_gd w).comp
    ((measurable_id.sub measurable_const).sub measurable_const)).ennreal_ofReal
  have hB : Measurable (Function.uncurry B) := by
    let F (p : V n × V n) := (i, z, p.1, p.2)
    have hF : Measurable F := measurable_const.prodMk (measurable_const.prodMk measurable_id)
    exact (hH.comp hF).mul (hD.comp measurable_snd)
  let G (a : V n) := (∫⁻ b, B a b) * dA z a
  have hA : Measurable (dA z) :=
    ((measurable_gd 1).comp (measurable_id.sub measurable_const)).ennreal_ofReal
  have hG : Measurable G := (hB.lintegral_prod_right').mul hA
  change (∫⁻ a, G a) * dZ i z = _
  rw [← lintegral_mul_const (dZ i z) hG]
  apply lintegral_congr
  intro a
  have hRow : Measurable (B a) :=
    hB.comp (measurable_prodMk_left (x := a) : Measurable (Prod.mk a : V n → V n × V n))
  change (∫⁻ b, B a b) * dA z a * dZ i z = _
  rw [mul_assoc, ← lintegral_mul_const _ hRow]
  apply lintegral_congr
  intro b
  have hFact :
      dZ i z * dA z a * dB i z b =
        ENNReal.ofReal (c.relaySyntheticCodeWeight S w i b) *
          ENNReal.ofReal (c.relaySyntheticRelayWeight t w (c.f z) z a b) := by
    have h₁ := (gd_pos zero_lt_one (z - Real.sqrt S • c.x i)).le
    have h₂ := (gd_pos zero_lt_one (a - Real.sqrt t • z)).le
    have hU : 0 ≤ c.relaySyntheticCodeWeight S w i b := Real.exp_nonneg _
    rw [show dZ i z * dA z a * dB i z b = ENNReal.ofReal
        (gd 1 (z - Real.sqrt S • c.x i) * gd 1 (a - Real.sqrt t • z) *
          gd w (b - z - (w * Real.sqrt S) • c.x i)) by
        rw [ENNReal.ofReal_mul (mul_nonneg h₁ h₂), ENNReal.ofReal_mul h₁],
      lemma_6_factorization hS hw, ← ENNReal.ofReal_mul hU]
    simp [relaySyntheticCodeWeight, relaySyntheticRelayWeight]
  change (H (i, z, a, b) * dB i z b) * (dA z a * dZ i z) = _
  calc
    _ = H (i, z, a, b) * (dZ i z * dA z a * dB i z b) := by ac_rfl
    _ = _ := by rw [hFact, ← mul_assoc]

end RelayCode
end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
