import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.OptimizedFourth
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.WeightedExpansion

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Filter Topology Asymptotics

theorem weighted_remainder {p q c : ℝ} (hp : 0 < p ∧ p < 1/2)
    (hr : 0 < 1-2*q ∧ 1-2*q ≤ 1/4) (hc : 0 ≤ c ∧ c ≤ 1) :
    |couplingUpper p q c - leadingTerm p (1-2*q) c| ≤ 4*(1-2*q)^4 := by
  let r := 1-2*q
  let S := (fun γ => (1-c)*agreeMin p q γ + c*disagreeMin p q γ) '' Set.Ico (0:ℝ) 1
  have hL : leadingTerm p r c - r^4 ∈ lowerBounds S := by
    rintro _ ⟨γ,hγ,rfl⟩
    have hg : 0 ≤ γ ∧ γ ≤ 1 := ⟨hγ.1,hγ.2.le⟩
    obtain ⟨x,hx,hm⟩ := agree_minimum hg p (1-2*q)
    obtain ⟨t,ht,hn⟩ := disagree_minimum hg p (1-2*q)
    dsimp only
    rw [agreeMin_eq hx hm,disagreeMin_eq ht hn]
    exact weighted_lower hp hr hc hg hx ht
  obtain ⟨γ,hγ,z,hz,ht',hU⟩ := weighted_upper hp hr hc
  have hmem : (1-c)*agreeMin p q γ + c*disagreeMin p q γ ∈ S := ⟨_,hγ,rfl⟩
  have hlo : leadingTerm p r c - r^4 ≤ sInf S := le_csInf ⟨_,hmem⟩ hL
  have hhi := csInf_le (show BddBelow S from ⟨_,hL⟩) hmem
  have hg : 0 ≤ γ ∧ γ ≤ 1 := ⟨hγ.1,hγ.2.le⟩
  obtain ⟨x,hx,hm⟩ := agree_minimum hg p (1-2*q)
  obtain ⟨t,ht,hn⟩ := disagree_minimum hg p (1-2*q)
  rw [agreeMin_eq hx hm,disagreeMin_eq ht hn] at hhi
  have hh := hhi.trans ((add_le_add
    (mul_le_mul_of_nonneg_left (hm z hz) (sub_nonneg.mpr hc.2))
    (mul_le_mul_of_nonneg_left (hn r ht') hc.1)).trans hU)
  change |sInf S - leadingTerm p r c| ≤ 4*r^4
  rw [abs_le]
  unfold r at *
  constructor <;> linarith only [hlo,hh,pow_nonneg hr.1.le 4]

theorem fixed_message_expansion {p : ℝ} (hp : 0 < p ∧ p < 1/2) (m : ℕ) (hm : 2 ≤ m) :
    (fun r : ℝ => couplingUpper p ((1-r)/2) (plotkinFraction m) -
      leadingTerm p r (plotkinFraction m)) =O[𝓝[>] 0] (fun r : ℝ => r^4) := by
  have hc : 0 ≤ plotkinFraction m ∧ plotkinFraction m ≤ 1 := by
    obtain ⟨ha,hb⟩ := plotkin_bounds m hm
    have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
    have hv : 1/(2*((m:ℝ)-1)) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    constructor <;> linarith
  refine IsBigO.of_bound 4 ?_
  have hi : Set.Iio ((1:ℝ)/4) ∈ 𝓝[>] (0:ℝ) := nhdsWithin_le_nhds
    (Iio_mem_nhds (show (0:ℝ) < 1/4 by norm_num))
  filter_upwards [self_mem_nhdsWithin,hi] with r hr hr'
  have h : 1-2*((1-r)/2) = r := by ring
  have he := weighted_remainder (q := (1-r)/2) hp (by rw [h]; exact ⟨hr,le_of_lt hr'⟩) hc
  rw [h] at he
  simp only [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (show 0 ≤ r from le_of_lt hr) 4)]
  exact he

open Lean Elab Command in
run_cmd do
  let axioms ← Lean.collectAxioms ``fixed_message_expansion
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do throwError "fixed_message_expansion depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
