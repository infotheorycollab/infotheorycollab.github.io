import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.BiasCurvature
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.ZeroRateConverse

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real Filter Topology
noncomputable section

def weakExcess (a r : ℝ) := (a^2*r^2/8)/(1-(r+a*r/2)^2)

theorem weak_points {p r : ℝ} (hp : 0 < p ∧ p < 1/2) (hr : 0 < r ∧ r ≤ 1/4) :
    let s := (1-2*p)*r/2
    s ∈ Set.Ico (0:ℝ) 1 ∧ (1-p,r-s,-r-s) ∈ agreeSet s ∧ |r| ≤ (1-s^2)/2 ∧
      agreeObj p r (1-p,r-s,-r-s) ≤ weakExcess (1-2*p) r ∧
      disagreeObj p r s r ≤ bernCost (1/2) (1-p) + weakExcess (1-2*p) r := by
  intro s
  obtain ⟨h₁,h₂⟩ := hp
  obtain ⟨h₃,h₄⟩ := hr
  have hs : 0 ≤ s := by unfold s; nlinarith
  have hs' : s ≤ r/2 := by unfold s; nlinarith
  have ht : r+s < 1 := by linarith
  have hv : |r| ≤ r+s := by rw [abs_of_pos h₃]; linarith
  have hv' : |-r| ≤ r+s := by simpa using hv
  have ha : |r-s| ≤ r+s := abs_le.mpr ⟨by linarith,by linarith⟩
  have hb : |-r-s| ≤ r+s := abs_le.mpr ⟨by linarith,by linarith⟩
  have hc : |s+r| ≤ r+s := abs_le.mpr ⟨by linarith,by linarith⟩
  have hd : |s-r| ≤ r+s := abs_le.mpr ⟨by linarith,by linarith⟩
  have he : s^2/(2*(1-(r+s)^2)) = weakExcess (1-2*p) r := by
    unfold weakExcess s
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hA := bias_quadratic ht ha hv
  have hB := bias_quadratic ht hb hv'
  have hC := bias_quadratic ht hc hv
  have hD := bias_quadratic ht hd hv'
  rw [show (r-s-r)^2 = s^2 by ring,he] at hA
  rw [show (-r-s- -r)^2 = s^2 by ring,he] at hB
  rw [show (s+r-r)^2 = s^2 by ring,he] at hC
  rw [show (s-r- -r)^2 = s^2 by ring,he] at hD
  refine ⟨⟨hs,by linarith⟩,?_,?_,?_,?_⟩
  · refine ⟨⟨⟨by linarith,by linarith⟩,abs_le.mp (ha.trans ht.le),abs_le.mp (hb.trans ht.le)⟩,?_,?_⟩
    · change (1-p)*(r-s)+(1-(1-p))*(-r-s) = s
      unfold s
      ring
    · change (1-p)*|r-s|+(1-(1-p))*|-r-s| ≤ (1+s^2)/2
      linarith [mul_le_mul_of_nonneg_left ha (by linarith : 0 ≤ 1-p),
        mul_le_mul_of_nonneg_left hb h₁.le,sq_nonneg s]
  · rw [abs_of_pos h₃]
    nlinarith [show s ≤ 1/8 by linarith]
  · have hz : bernCost (1-p) (1-p) = 0 := by simp [bernCost]
    simp only [agreeObj, hz, sub_sub_cancel]
    linarith only [mul_le_mul_of_nonneg_left hA (show 0 ≤ 1-p by linarith),
      mul_le_mul_of_nonneg_left hB h₁.le]
  · unfold disagreeObj
    linarith only [hC,hD]

theorem local_lower {p q : ℝ} (hp : 0 < p ∧ p < 1) (hq : 0 < q ∧ q < 1)
    (k : Triple → ℝ) (hk : ∀ a, 0 ≤ k a) (y : Bool) :
    -(∑ b, trueStep p q true b) ≤ pairKL p q y k := by
  apply le_max_of_le_left
  unfold localMoment
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun b _ => ?_
  let x := marginal leftObs k b
  let z := trueStep p q true b
  have hx : 0 ≤ x := Finset.sum_nonneg fun i _ => by split <;> simp [hk]
  have hz : 0 < z := trueStep_pos hp hq true b
  have h := mul_le_mul_of_nonneg_left (self_sub_one_le_mul_log (div_nonneg hx hz.le)) hz.le
  rw [mul_sub,mul_div_cancel₀ _ hz.ne',← mul_assoc,mul_div_cancel₀ _ hz.ne'] at h
  change -z ≤ x * log (x/z)^1
  rw [pow_one]
  linarith only [hx,h]

theorem coupling_bddBelow {p q : ℝ} (hp : 0 < p ∧ p < 1/2) (hq : 0 < q ∧ q < 1/2) :
    BddBelow ((fun γ => (1-1/2) * agreeMin p q γ + 1/2 * disagreeMin p q γ) ''
      Set.Ico (0 : ℝ) 1) := by
  refine ⟨-(∑ b, trueStep p q true b),?_⟩
  rintro _ ⟨γ,hγ,rfl⟩
  have hp' : 0 < p ∧ p < 1 := ⟨hp.1,by linarith [hp.2]⟩
  have hq' : 0 < q ∧ q < 1 := ⟨hq.1,by linarith [hq.2]⟩
  obtain ⟨ha,_,hc⟩ := optimal_couplings hp' hq' (γ := γ) ⟨hγ.1,hγ.2.le⟩
  obtain ⟨k,hk,he⟩ := ha.1
  have h := local_lower hp' hq' k (show feasible γ true k from hk).1 true
  dsimp only
  linarith only [h,he,hc]

theorem explicit_weak_converse {p q R : ℝ} (hp : 0 < p ∧ p < 1/2)
    (hq : 3/8 ≤ q ∧ q < 1/2) (hR : 0 < R) :
    upperExponent p q (rateMessages R) ≤ upperZeroRate p q ∧
    upperZeroRate p q ≤ -log (2*sqrt (p*(1-p)))/2 + weakExcess (1-2*p) (1-2*q) := by
  have hq' : 0 < q ∧ q < 1/2 := ⟨by linarith [hq.1],hq.2⟩
  obtain ⟨h₀,h₁⟩ := (zero_rate_converse hp hq').2 R hR
  refine ⟨h₀,h₁.trans ?_⟩
  let r := 1-2*q
  let s := (1-2*p)*r/2
  have hr : 0 < r ∧ r ≤ 1/4 := by unfold r; constructor <;> linarith [hq.1,hq.2]
  obtain ⟨hs,ha,hb,hA,hB⟩ := weak_points hp hr
  have hg : 0 ≤ s ∧ s ≤ 1 := ⟨hs.1,hs.2.le⟩
  obtain ⟨x,hx,hm⟩ := agree_minimum hg p r
  obtain ⟨t,ht,hn⟩ := disagree_minimum hg p r
  have he : agreeMin p q s = agreeObj p r x := by
    refine IsLeast.csInf_eq ⟨⟨x,hx,rfl⟩,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact hm z hz
  have hd : disagreeMin p q s = disagreeObj p r s t := by
    refine IsLeast.csInf_eq ⟨⟨t,ht,rfl⟩,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact hn z hz
  have hle : couplingUpper p q (1/2) ≤ (1-1/2)*agreeMin p q s + 1/2*disagreeMin p q s := by
    unfold couplingUpper
    refine csInf_le ?_ ⟨s,hs,rfl⟩
    exact coupling_bddBelow hp hq'
  rw [he,hd] at hle
  rw [← bern_half (show 0 < p ∧ p < 1 from ⟨hp.1,by linarith [hp.2]⟩)]
  linarith only [hle,(hm _ ha).trans hA,(hn _ hb).trans hB]
end
open Lean Elab Command in
run_cmd do
  let axioms ← Lean.collectAxioms ``explicit_weak_converse
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do throwError "explicit_weak_converse depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
