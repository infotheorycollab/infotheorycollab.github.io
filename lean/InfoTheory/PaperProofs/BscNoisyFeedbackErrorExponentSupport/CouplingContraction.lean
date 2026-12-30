import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.BinaryCosts
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.OptimizedFourth
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.WeakConverse

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section

/-- Joint convexity of one relative entropy summand, including zero numerator. -/
theorem atomKL_blend {a b x y z w : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1)
    (hx : 0 ≤ x) (hy : 0 < y) (hz : 0 ≤ z) (hw : 0 < w) :
    atomKL (a*x+b*z) (a*y+b*w) ≤ a*atomKL x y+b*atomKL z w := by
  let v := a*y+b*w
  have hv : 0 < v := by
    unfold v
    rcases ha.eq_or_lt with h|h
    · rw [← h,zero_mul,zero_add]
      exact mul_pos (by linarith) hw
    · exact add_pos_of_pos_of_nonneg (mul_pos h hy) (mul_nonneg hb hw.le)
  have h := convexOn_mul_log.2 (Set.mem_Ici.mpr (div_nonneg hx hy.le))
    (Set.mem_Ici.mpr (div_nonneg hz hw.le))
    (div_nonneg (mul_nonneg ha hy.le) hv.le) (div_nonneg (mul_nonneg hb hw.le) hv.le)
    (show a*y/v + b*w/v = 1 by rw [← add_div]; exact div_self hv.ne')
  simp only [smul_eq_mul] at h
  rw [show a*y/v*(x/y)+b*w/v*(z/w) = (a*x+b*z)/v by field_simp] at h
  have he : v * (a*y/v * (x/y * log (x/y)) + b*w/v * (z/w * log (z/w))) =
      a * atomKL x y + b * atomKL z w := by
    unfold atomKL
    field_simp
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left h hv.le).trans_eq he)
  change atomKL _ v ≤ v * ((a*x+b*z)/v * log ((a*x+b*z)/v))
  rw [← mul_assoc,mul_div_cancel₀ _ hv.ne']
  exact le_rfl

/-- Simultaneously scaling both biases by a number in [0,1] contracts KL. -/
theorem bias_contraction {c x y : ℝ} (hc : 0 ≤ c ∧ c ≤ 1)
    (hx : |x| ≤ 1) (hy : |y| < 1) : biasCost (c*x) (c*y) ≤ biasCost x y := by
  let a := (1+c)/2
  let b := (1-c)/2
  let u := (1+x)/2
  let v := (1+y)/2
  have ha : 0 ≤ a := by unfold a; linarith [hc.1]
  have hb : 0 ≤ b := by unfold b; linarith [hc.2]
  have hab : a+b = 1 := by unfold a b; ring
  have hu : 0 ≤ u ∧ u ≤ 1 := by
    unfold u
    constructor <;> linarith [(abs_le.mp hx).1,(abs_le.mp hx).2]
  have hv : 0 < v ∧ v < 1 := by
    unfold v
    constructor <;> linarith [(abs_lt.mp hy).1,(abs_lt.mp hy).2]
  have hm : 0 < (1+c*y)/2 ∧ (1+c*y)/2 < 1 := by
    have ht : |c*y| < 1 := by
      rw [abs_mul,abs_of_nonneg hc.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hc.2).trans_lt hy
    constructor <;> linarith [(abs_lt.mp ht).1,(abs_lt.mp ht).2]
  have h₁ := atomKL_blend ha hb hab hu.1 hv.1 (sub_nonneg.mpr hu.2) (sub_pos.mpr hv.2)
  have h₂ := atomKL_blend ha hb hab (sub_nonneg.mpr hu.2) (sub_pos.mpr hv.2) hu.1 hv.1
  have he (s : ℝ) : a*((1+s)/2)+b*(1-(1+s)/2) = (1+c*s)/2 ∧
      a*(1-(1+s)/2)+b*((1+s)/2) = 1-(1+c*s)/2 := by
    unfold a b
    constructor <;> ring
  unfold u v at h₁ h₂
  rw [(he x).1,(he y).1] at h₁
  rw [(he x).2,(he y).2] at h₂
  unfold v at hv
  unfold biasCost
  rw [bernCost_atoms _ hm,bernCost_atoms _ hv]
  refine (add_le_add h₁ h₂).trans_eq ?_
  rw [show b = 1-a by linarith only [hab]]
  ring

end
open Lean Elab Command in
run_cmd do
  for result in #[``atomKL_blend,``bias_contraction] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section

/-- Scale the two conditional echo means by the added-channel bias. -/
theorem scale_agree {c γ : ℝ} (hc : 0 ≤ c ∧ c ≤ 1) (hg : 0 ≤ γ ∧ γ ≤ 1)
    {x : Params} (hx : x ∈ agreeSet γ) :
    (x.1,c*x.2.1,c*x.2.2) ∈ agreeSet (c*γ) := by
  have hh {z : ℝ} (hz : z ∈ Set.Icc (-1:ℝ) 1) : c*z ∈ Set.Icc (-1:ℝ) 1 := by
    apply abs_le.mp
    rw [abs_mul,abs_of_nonneg hc.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc.2).trans (abs_le.mpr hz)
  refine ⟨⟨hx.1.1,hh hx.1.2.1,hh hx.1.2.2⟩,?_,?_⟩
  · change x.1*(c*x.2.1)+(1-x.1)*(c*x.2.2) = c*γ
    rw [← (show x.1*x.2.1+(1-x.1)*x.2.2 = γ from hx.2.1)]
    ring
  change x.1*|c*x.2.1|+(1-x.1)*|c*x.2.2| ≤ (1+(c*γ)^2)/2
  rw [abs_mul,abs_mul c,abs_of_nonneg hc.1]
  have ha : x.1*|x.2.1|+(1-x.1)*|x.2.2| ≤ (1+γ^2)/2 := hx.2.2
  have hs : c*γ^2 ≤ 1 :=
    (mul_le_of_le_one_left (sq_nonneg _) hc.2).trans (by nlinarith [hg.1,hg.2])
  linarith only [mul_le_mul_of_nonneg_left ha hc.1,
    mul_nonneg (sub_nonneg.mpr hc.2) (sub_nonneg.mpr hs)]

theorem contract_minima {p q q' c γ : ℝ} (hr : |1-2*q| < 1)
    (hc : 0 ≤ c ∧ c ≤ 1) (he : 1-2*q' = c*(1-2*q)) (hg : 0 ≤ γ ∧ γ ≤ 1) :
    agreeMin p q' (c*γ) ≤ agreeMin p q γ ∧
    disagreeMin p q' (c*γ) ≤ disagreeMin p q γ := by
  have hcg : 0 ≤ c*γ ∧ c*γ ≤ 1 :=
    ⟨mul_nonneg hc.1 hg.1,(mul_le_of_le_one_left hg.1 hc.2).trans hg.2⟩
  have hn : |-(1-2*q)| < 1 := by rw [abs_neg]; exact hr
  constructor
  · obtain ⟨x,hx,hm⟩ := agree_minimum hg p (1-2*q)
    obtain ⟨y,hy,hm'⟩ := agree_minimum hcg p (1-2*q')
    rw [agreeMin_eq hy hm',agreeMin_eq hx hm]
    refine (hm' _ (scale_agree hc hg hx)).trans ?_
    unfold agreeObj
    dsimp only
    rw [he,← mul_neg]
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (bias_contraction hc (abs_le.mpr hx.1.2.1) hr) hx.1.1.1))
      (mul_le_mul_of_nonneg_left (bias_contraction hc (abs_le.mpr hx.1.2.2) hn)
        (sub_nonneg.mpr hx.1.1.2))
  · obtain ⟨t,ht,hm⟩ := disagree_minimum hg p (1-2*q)
    obtain ⟨s,hs,hm'⟩ := disagree_minimum hcg p (1-2*q')
    obtain ⟨ha,hb,_,_⟩ := disagree_to_agree hg ht
    have ht' : |c*t| ≤ (1-(c*γ)^2)/2 := by
      rw [abs_mul,abs_of_nonneg hc.1]
      refine ((mul_le_of_le_one_left (abs_nonneg _) hc.2).trans ht).trans ?_
      nlinarith [mul_le_of_le_one_left hg.1 hc.2,hcg.1]
    rw [disagreeMin_eq hs hm',disagreeMin_eq ht hm]
    refine (hm' _ ht').trans ?_
    unfold disagreeObj
    rw [he,← mul_neg,← mul_add,← mul_sub]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right
      (add_le_add (bias_contraction hc ha hr) (bias_contraction hc hb hn)) (by norm_num))

/-- Monotonicity of the optimized bound itself, as needed to extend a
single numerical witness to the entire interval of noisier echoes. -/
theorem coupling_antitone {p q q' f : ℝ} (hp : 0 < p ∧ p < 1/2)
    (hq : 0 < q) (h : q ≤ q') (hq' : q' < 1/2) (hf : 0 ≤ f ∧ f ≤ 1) :
    couplingUpper p q' f ≤ couplingUpper p q f := by
  let c := (1-2*q')/(1-2*q)
  have hd : 0 < 1-2*q := by linarith
  have hc : 0 ≤ c ∧ c ≤ 1 :=
    ⟨div_nonneg (by linarith) hd.le,(div_le_one hd).mpr (by linarith)⟩
  have he : 1-2*q' = c*(1-2*q) := (div_mul_cancel₀ _ hd.ne').symm
  have hr : |1-2*q| < 1 := abs_lt.mpr ⟨by linarith,by linarith⟩
  have hb : BddBelow ((fun γ => (1-f)*agreeMin p q' γ + f*disagreeMin p q' γ) ''
      Set.Ico (0:ℝ) 1) := by
    refine ⟨-(∑ b, trueStep p q' true b),?_⟩
    rintro _ ⟨γ,hγ,rfl⟩
    have hp₁ : 0 < p ∧ p < 1 := ⟨hp.1,by linarith [hp.2]⟩
    have hq₁ : 0 < q' ∧ q' < 1 := ⟨by linarith,by linarith⟩
    obtain ⟨ha,_,ho⟩ := optimal_couplings hp₁ hq₁ (γ:=γ) ⟨hγ.1,hγ.2.le⟩
    obtain ⟨k,hk,hk'⟩ := ha.1
    have hl := local_lower hp₁ hq₁ k (show feasible γ true k from hk).1 true
    dsimp only
    linarith only [hl,hk',mul_le_mul_of_nonneg_left ho hf.1]
  apply le_csInf ((Set.nonempty_Ico.mpr zero_lt_one).image _)
  rintro _ ⟨γ,hγ,rfl⟩
  have hcg : c*γ ∈ Set.Ico (0:ℝ) 1 :=
    ⟨mul_nonneg hc.1 hγ.1,(mul_le_of_le_one_left hγ.1 hc.2).trans_lt hγ.2⟩
  obtain ⟨ha,hd⟩ := contract_minima (p:=p) (γ:=γ) hr hc he ⟨hγ.1,hγ.2.le⟩
  exact (csInf_le hb ⟨_,hcg,rfl⟩).trans
    (add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hf.2))
      (mul_le_mul_of_nonneg_left hd hf.1))

end
open Lean Elab Command in
run_cmd do
  for result in #[``scale_agree,``contract_minima,``coupling_antitone] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
