import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Lean.Util.CollectAxioms

/-! Local injectivity forces a nonzero derivative. Factoring at the
point and taking a local holomorphic root reduces the only possible
obstruction to the noninjectivity of a power map. -/

open Complex Filter Metric Set
open scoped Topology

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

private theorem barrier_root_of_unity (m : ℕ) (hm : 1 < m) :
    ∃ ζ : ℂ, ζ^m=1 ∧ ‖ζ‖=1 ∧ ζ≠1 := by
  let ζ := Complex.exp (2 * Real.pi * I / m)
  have hm0 : m ≠ 0 := by omega
  have hmc : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
  have he : ζ^m=1 := by
    dsimp [ζ]
    rw [← Complex.exp_nat_mul]
    have heq : (m : ℂ)*(2*(Real.pi : ℂ)*I/m)=2*(Real.pi : ℂ)*I := by field_simp [hmc]
    rw [heq,Complex.exp_two_pi_mul_I]
  have hn : ‖ζ‖=1 := by
    have hnp := congrArg norm he
    rw [norm_pow,norm_one] at hnp
    exact (pow_left_inj₀ (norm_nonneg ζ) zero_le_one hm0).mp (by simpa only [one_pow] using hnp)
  have hne : ζ≠1 := by
    intro h
    have hd : m ∣ 1 := (Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (k := 1) hm0).1
      (by simpa [ζ] using h)
    exact (Nat.not_dvd_of_pos_of_lt zero_lt_one hm) hd
  exact ⟨ζ,he,hn,hne⟩

theorem barrier_deriv_ne_of_holomorphic_injOn {Ω : Set ℂ} (ho : IsOpen Ω)
    {a : ℂ} (ha : a ∈ Ω) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f Ω) (hi : InjOn f Ω) :
    deriv f a ≠ 0 := by
  let Fa := fun z => f z-f a
  have hA : AnalyticAt ℂ Fa a := (hf.analyticOnNhd ho a ha).sub (analyticAt_const (v := f a))
  have hNot : ¬∀ᶠ z in 𝓝 a, Fa z = 0 := by
    intro he
    have hΩ : ∀ᶠ z in 𝓝[≠] a, z ∈ Ω := nhdsWithin_le_nhds (ho.mem_nhds ha)
    have hne : ∀ᶠ z in 𝓝[≠] a, z ≠ a := eventually_mem_nhdsWithin
    have h0 := he.filter_mono (show 𝓝[≠] a ≤ 𝓝 a from nhdsWithin_le_nhds)
    obtain ⟨z,hz,hza,hze⟩ := (hΩ.and (hne.and h0)).exists
    exact hza (hi hz ha (sub_eq_zero.mp hze))
  obtain ⟨m,w,hw,hwa,hfactor⟩ := hA.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hNot
  have hm0 : m ≠ 0 := by
    rintro rfl
    have hh : Fa a = (a-a)^0 • w a := hfactor.self_of_nhds
    exact hwa (by simpa [Fa] using hh.symm)
  by_cases hm : m = 1
  · have hd := (hf.differentiableAt (ho.mem_nhds ha)).hasDerivAt.sub_const (f a)
    have hp := ((hasDerivAt_id a).sub_const a).mul hw.differentiableAt.hasDerivAt
    have hEq : (fun z => (z-a)*w z) =ᶠ[𝓝 a] Fa := by
      filter_upwards [hfactor] with z hz
      exact (by simpa only [hm, pow_one, smul_eq_mul] using hz.symm)
    have h := (hd.congr_of_eventuallyEq hEq).unique hp
    exact h.trans_ne (by simpa using hwa)
  have hM : 1 < m := by omega
  let R := fun z => w z / w a
  have hR1 : R a = 1 := div_self hwa
  have hR : AnalyticAt ℂ R a := hw.div_const (c := w a)
  have hslit : R a ∈ Complex.slitPlane := by rw [hR1]; exact Complex.one_mem_slitPlane
  have he : AnalyticAt ℂ (fun z => Complex.log (R z)) a := (analyticAt_clog hslit).comp hR
  let T := fun z => Complex.exp (Complex.log (R z)/(m : ℂ))
  have hT : AnalyticAt ℂ T a := analyticAt_cexp.comp (he.div_const (c := (m : ℂ)))
  have hT1 : T a = 1 := by simp [T,hR1]
  let v := fun z => (z-a)*T z
  have hv0 : v a=0 := by simp [v]
  have hv : AnalyticAt ℂ v a := (analyticAt_id.sub analyticAt_const).mul hT
  have hVderiv : HasDerivAt v 1 a := by
    have hd := ((hasDerivAt_id a).sub_const a).mul hT.differentiableAt.hasDerivAt
    change HasDerivAt ((fun z => z - a) * T) 1 a
    simpa only [id_eq, hT1, mul_one, sub_self, zero_mul, add_zero, one_mul] using hd
  have hn : ¬∀ᶠ z in 𝓝 a, v z = v a := by
    intro h
    have he : (fun _ : ℂ => v a) =ᶠ[𝓝 a] v := h.mono fun _ hz => hz.symm
    have hd := hVderiv.congr_of_eventuallyEq he
    exact one_ne_zero (hd.unique (hasDerivAt_const a (v a)))
  have hvOpen := hv.eventually_constant_or_nhds_le_map_nhds.resolve_left hn
  have hRv : ∀ᶠ z in 𝓝 a, R z ≠ 0 := hR.continuousAt.eventually_ne (by simp [hR1])
  have hP : ∀ᶠ z in 𝓝 a, f z-f a=w a*(v z)^m := by
    filter_upwards [hRv,hfactor] with z hz hh
    have hpow : (T z)^m = R z := by
      dsimp only [T]
      rw [← Complex.exp_nat_mul]
      have hmc : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
      rw [show (m : ℂ) * (Complex.log (R z) / (m : ℂ)) = Complex.log (R z) by
        field_simp [hmc], Complex.exp_log hz]
    change f z - f a = (z - a)^m * w z at hh
    rw [hh,show (v z)^m=(z-a)^m*(T z)^m from mul_pow ..,hpow]
    dsimp only [R]
    field_simp [hwa]
  let U := Ω ∩ {z | f z-f a=w a*(v z)^m}
  have hU : U ∈ 𝓝 a := inter_mem (ho.mem_nhds ha) hP
  have hImg : v '' U ∈ 𝓝 (0 : ℂ) := hv0 ▸ hvOpen (image_mem_map hU)
  obtain ⟨δ,hδ,hcover⟩ := Metric.mem_nhds_iff.mp hImg
  obtain ⟨ζ,hζ,hζnorm,hζne⟩ := barrier_root_of_unity m hM
  let b : ℂ := ((δ/2 : ℝ) : ℂ)
  have hb0 : b ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hb : b ∈ ball (0 : ℂ) δ := by
    rw [mem_ball_zero_iff]
    simp [b,abs_of_pos hδ,show δ/2 < δ by linarith only [hδ]]
  have hb' : ζ*b ∈ ball (0 : ℂ) δ := by
    simpa only [mem_ball_zero_iff,norm_mul,hζnorm,one_mul] using hb
  obtain ⟨x,hx,hxb⟩ := hcover hb
  obtain ⟨y,hy,hyb⟩ := hcover hb'
  have hfxy : f x = f y := by
    have hxb' : f x-f a=w a*b^m := hxb ▸ hx.2
    have hyb' : f y-f a=w a*(ζ*b)^m := hyb ▸ hy.2
    rw [mul_pow,hζ,one_mul] at hyb'
    linear_combination hxb'.trans hyb'.symm
  have hxy := hi hx.1 hy.1 hfxy
  rw [hxy,hyb] at hxb
  exact False.elim (hζne ((mul_right_cancel₀ hb0) (by simpa only [one_mul] using hxb)))

open Lean Elab Command in
run_cmd do
  let n := ``barrier_deriv_ne_of_holomorphic_injOn
  let axioms := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless axioms.isEmpty do
    throwError "{n} depends on disallowed axioms {axioms}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
