import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.OptimizedConverse
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.TiltExpansion
import Mathlib.Analysis.Asymptotics.Lemmas

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Filter Topology Real Asymptotics

theorem agreeMin_eq {p q γ : ℝ} {x : Params}
    (hx : x ∈ agreeSet γ) (h : ∀ y ∈ agreeSet γ, agreeObj p (1-2*q) x ≤ agreeObj p (1-2*q) y) :
    agreeMin p q γ = agreeObj p (1-2*q) x := by
  refine IsLeast.csInf_eq ⟨⟨x,hx,rfl⟩,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  exact h z hz

theorem disagreeMin_eq {p q γ t : ℝ}
    (ht : |t| ≤ (1-γ^2)/2)
    (h : ∀ s, |s| ≤ (1-γ^2)/2 → disagreeObj p (1-2*q) γ t ≤ disagreeObj p (1-2*q) γ s) :
    disagreeMin p q γ = disagreeObj p (1-2*q) γ t := by
  refine IsLeast.csInf_eq ⟨⟨t,ht,rfl⟩,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  exact h z hz

/-- The optimizer is sandwiched to sixth order by an explicit dual tilt
and a feasible primal law, uniformly over the forward channel. -/
theorem optimized_remainder {p q : ℝ} (hp : 0 < p ∧ p < 1/2)
    (hr : 0 < 1-2*q ∧ 1-2*q ≤ 1/8) :
    |couplingUpper p q (1/2) - fourthPolynomial p (1-2*q)| ≤ 40*(1-2*q)^6 := by
  let r := 1-2*q
  let s := (1-2*p)*r/2
  have he : (1-2*p)*r = 2*s := by unfold s; ring
  have hr' : 0 < r ∧ r ≤ 1/8 := hr
  have hs : 0 ≤ s ∧ s ≤ r := by constructor <;> nlinarith [hp.1,hp.2,hr'.1]
  have hp' : 0 < p ∧ p < 1 := ⟨hp.1, by linarith [hp.2]⟩
  have hv : |r| < 1 := abs_lt.mpr ⟨by linarith [hr'.1],by linarith [hr'.2]⟩
  have hz : |s| < 1 := abs_lt.mpr ⟨by linarith [hs.1],by linarith [hs.2,hr'.2]⟩
  let S := (fun γ => (1-1/2)*agreeMin p q γ + 1/2*disagreeMin p q γ) '' Set.Ico (0:ℝ) 1
  have hL : tiltBenchmark p r s ∈ lowerBounds S := by
    rintro _ ⟨γ,hγ,rfl⟩
    have hg : 0 ≤ γ ∧ γ ≤ 1 := ⟨hγ.1,hγ.2.le⟩
    obtain ⟨x,hx,hm⟩ := agree_minimum hg p (1-2*q)
    obtain ⟨t,ht,hn⟩ := disagree_minimum hg p (1-2*q)
    dsimp only
    rw [agreeMin_eq hx hm,disagreeMin_eq ht hn]
    have h := tilt_sandwich_lower hp' hv hz hg hx ht
    unfold r at *
    linarith only [h]
  obtain ⟨z,hz',ht',hU⟩ := tilt_sandwich_upper hp' hr' hs he
  obtain ⟨_,hg,hg'⟩ := target_bounds hr' hs
  have hγ : targetMean s ∈ Set.Ico (0:ℝ) 1 := ⟨hg,by linarith [hr'.2]⟩
  have hmem : (1-1/2)*agreeMin p q (targetMean s) + 1/2*disagreeMin p q (targetMean s) ∈ S :=
    ⟨_,hγ,rfl⟩
  have hlo : tiltBenchmark p r s ≤ sInf S := le_csInf ⟨_,hmem⟩ hL
  have hhi := csInf_le (show BddBelow S from ⟨_,hL⟩) hmem
  have hg₀ : 0 ≤ targetMean s ∧ targetMean s ≤ 1 := ⟨hg,hγ.2.le⟩
  obtain ⟨x,hx,hm⟩ := agree_minimum hg₀ p (1-2*q)
  obtain ⟨t,ht,hn⟩ := disagree_minimum hg₀ p (1-2*q)
  rw [agreeMin_eq hx hm,disagreeMin_eq ht hn] at hhi
  have hb := abs_le.mp (benchmark_error hr' hs he)
  change |sInf S - fourthPolynomial p r| ≤ 40*r^6
  have hA := hm z hz'
  have hB := hn r ht'
  rw [abs_le]
  unfold r at *
  constructor <;> linarith only [hA,hB,hlo,hhi,hU,hb.1,hb.2,pow_nonneg hr.1.le 6]

theorem optimized_fourth_order {p : ℝ} (hp : 0 < p ∧ p < 1/2) :
    (fun r : ℝ => couplingUpper p ((1-r)/2) (1/2) - fourthPolynomial p r)
      =O[𝓝[>] 0] (fun r : ℝ => r^6) := by
  refine IsBigO.of_bound 40 ?_
  have hi : Set.Iio ((1:ℝ)/8) ∈ 𝓝[>] (0:ℝ) := nhdsWithin_le_nhds
    (Iio_mem_nhds (show (0:ℝ) < 1/8 by norm_num))
  filter_upwards [self_mem_nhdsWithin,hi] with r hr hr'
  have h : 1-2*((1-r)/2) = r := by ring
  have he := optimized_remainder (q := (1-r)/2) hp (by rw [h]; exact ⟨hr,le_of_lt hr'⟩)
  rw [h] at he
  simp only [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (show 0 ≤ r from le_of_lt hr) 6)]
  exact he

open Lean Elab Command in
run_cmd do
  let axioms ← Lean.collectAxioms ``optimized_fourth_order
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do throwError "optimized_fourth_order depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
