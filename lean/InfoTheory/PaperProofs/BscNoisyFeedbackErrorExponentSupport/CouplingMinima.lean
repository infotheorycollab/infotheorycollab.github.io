import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.SymmetricFibers
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent

noncomputable section
open Real Set

def bernCost (x y : ℝ) : ℝ :=
  x * log x - x * log y + ((1-x) * log (1-x) - (1-x) * log (1-y))

def biasCost (x y : ℝ) : ℝ := bernCost ((1+x)/2) ((1+y)/2)

abbrev Params := ℝ × ℝ × ℝ

def agreeSet (γ : ℝ) : Set Params :=
  (Icc 0 1 ×ˢ Icc (-1) 1 ×ˢ Icc (-1) 1) ∩
    ({x | x.1*x.2.1 + (1-x.1)*x.2.2 = γ} ∩
     {x | x.1*|x.2.1| + (1-x.1)*|x.2.2| ≤ (1+γ^2)/2})

def agreeObj (p r : ℝ) (x : Params) :=
  bernCost x.1 (1-p) + x.1 * biasCost x.2.1 r + (1-x.1) * biasCost x.2.2 (-r)

def disagreeObj (p r γ t : ℝ) :=
  bernCost (1/2) (1-p) + (biasCost (γ+t) r + biasCost (γ-t) (-r))/2

theorem bernCost_cont (y : ℝ) : Continuous (fun x => bernCost x y) := by
  unfold bernCost
  exact ((continuous_mul_log.sub (continuous_id.mul continuous_const)).add
    ((continuous_mul_log.comp (continuous_const.sub continuous_id)).sub
      ((continuous_const.sub continuous_id).mul continuous_const)))

theorem biasCost_cont (y : ℝ) : Continuous (fun x => biasCost x y) :=
  (bernCost_cont _).comp (by fun_prop : Continuous (fun x : ℝ => (1+x)/2))

theorem agreeSet_compact (γ : ℝ) : IsCompact (agreeSet γ) := by
  apply (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).inter_right
  exact (isClosed_eq (by fun_prop) continuous_const).inter
    (isClosed_le (by fun_prop) continuous_const)

theorem equal_feasible {γ u : ℝ} (hγ : 0 ≤ γ ∧ γ ≤ 1) (hu : 0 ≤ u ∧ u ≤ 1) :
    (u,γ,γ) ∈ agreeSet γ := by
  have hb : γ ∈ Icc (-1) 1 := ⟨by linarith [hγ.1],hγ.2⟩
  refine ⟨⟨hu,hb,hb⟩,by change u*γ+(1-u)*γ = γ; ring,?_⟩
  change u*|γ| + (1-u)*|γ| ≤ (1+γ^2)/2
  rw [abs_of_nonneg hγ.1]
  nlinarith [sq_nonneg (1-γ)]

theorem agree_minimum {γ : ℝ} (hγ : 0 ≤ γ ∧ γ ≤ 1) (p r : ℝ) :
    ∃ x ∈ agreeSet γ, ∀ y ∈ agreeSet γ, agreeObj p r x ≤ agreeObj p r y := by
  suffices hc : Continuous (agreeObj p r) by
    obtain ⟨x,hx,hm⟩ := (agreeSet_compact γ).exists_isMinOn
      ⟨_, equal_feasible hγ ⟨le_rfl,zero_le_one⟩⟩ hc.continuousOn
    exact ⟨x,hx,fun _ hy => hm hy⟩
  unfold agreeObj
  exact ((bernCost_cont _).comp continuous_fst).add
    (continuous_fst.mul ((biasCost_cont _).comp (continuous_fst.comp continuous_snd))) |>.add
      ((continuous_const.sub continuous_fst).mul
        ((biasCost_cont _).comp (continuous_snd.comp continuous_snd)))

theorem disagree_minimum {γ : ℝ} (hγ : 0 ≤ γ ∧ γ ≤ 1) (p r : ℝ) :
    ∃ t : ℝ, |t| ≤ (1-γ^2)/2 ∧ ∀ s, |s| ≤ (1-γ^2)/2 →
      disagreeObj p r γ t ≤ disagreeObj p r γ s := by
  have hh : 0 ≤ (1-γ^2)/2 := by nlinarith [hγ.1,hγ.2]
  have hc : Continuous (disagreeObj p r γ) := by
    unfold disagreeObj
    exact continuous_const.add ((((biasCost_cont _).comp (continuous_const.add continuous_id)).add
      ((biasCost_cont _).comp (continuous_const.sub continuous_id))).div_const _)
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (show -((1-γ^2)/2) ≤ (1-γ^2)/2 by linarith)) hc.continuousOn
  exact ⟨t,abs_le.mpr ht,fun s hs => hm (abs_le.mp hs)⟩

theorem agree_le_disagree {γ : ℝ} (hγ : 0 ≤ γ ∧ γ ≤ 1) (p r : ℝ)
    (x : Params) (hx : ∀ y ∈ agreeSet γ, agreeObj p r x ≤ agreeObj p r y)
    (t : ℝ) (ht : |t| ≤ (1-γ^2)/2) : agreeObj p r x ≤ disagreeObj p r γ t := by
  obtain ⟨ha,hb,he,hc⟩ := disagree_to_agree hγ ht
  have hy : ((1/2 : ℝ),γ+t,γ-t) ∈ agreeSet γ := by
    refine ⟨⟨⟨by norm_num,by norm_num⟩,abs_le.mp ha,abs_le.mp hb⟩,?_,?_⟩
    · change 1/2*(γ+t)+(1-1/2)*(γ-t) = γ
      ring
    · change 1/2*|γ+t|+(1-1/2)*|γ-t| ≤ _
      linarith
  refine (hx _ hy).trans_eq ?_
  unfold agreeObj disagreeObj
  dsimp
  ring

/-- A small mixture beats a pure atom, whatever the finite affine costs. -/
theorem cheaper_mixture (a b : ℝ) :
    ∃ u : ℝ, 0 < u ∧ u < 1 ∧
      u * log u + (1-u) * log (1-u) + u*a + (1-u)*b < b := by
  let z := min 0 (b-a) - 1
  have hz : z < 0 := by unfold z; linarith [min_le_left (0 : ℝ) (b-a)]
  have h' : z < b-a := by unfold z; linarith [min_le_right (0 : ℝ) (b-a)]
  have hu := exp_pos z
  have hu' := exp_lt_one_iff.mpr hz
  refine ⟨exp z, hu, hu', ?_⟩
  rw [log_exp]
  have hl := log_nonpos (sub_nonneg.mpr hu'.le) (show 1-exp z ≤ 1 by linarith)
  linarith only [mul_lt_mul_of_pos_left h' hu, mul_nonpos_of_nonneg_of_nonpos
    (sub_nonneg.mpr hu'.le) hl]

theorem agree_minimum_interior {γ : ℝ} (hγ : 0 ≤ γ ∧ γ ≤ 1) (p r : ℝ)
    (x : Params) (hx : x ∈ agreeSet γ)
    (hm : ∀ y ∈ agreeSet γ, agreeObj p r x ≤ agreeObj p r y) :
    0 < x.1 ∧ x.1 < 1 := by
  rcases x with ⟨u,a,b⟩
  have hu : 0 ≤ u ∧ u ≤ 1 := hx.1.1
  have he : u*a+(1-u)*b = γ := hx.2.1
  let A := biasCost γ r - log (1-p)
  let B := biasCost γ (-r) - log (1-(1-p))
  change 0 < u ∧ u < 1
  constructor
  · apply hu.1.lt_of_ne
    intro e
    have hb : b = γ := by rw [← e] at he; linarith
    obtain ⟨s,hs,hs',h⟩ := cheaper_mixture A B
    have hmin := hm _ (equal_feasible hγ ⟨hs.le,hs'.le⟩)
    simp only [agreeObj, bernCost, ← e, hb, sub_zero, log_one, zero_mul, one_mul] at hmin
    unfold A B at h
    linarith only [h,hmin]
  · apply hu.2.lt_of_ne
    intro e
    have ha : a = γ := by rw [e] at he; linarith
    obtain ⟨s,hs,hs',h⟩ := cheaper_mixture B A
    have hmin := hm _ (equal_feasible hγ (u := 1-s) ⟨by linarith,by linarith⟩)
    simp only [agreeObj, bernCost, e, ha, sub_self, log_one, zero_mul, one_mul,
      sub_sub_cancel] at hmin
    unfold A B at h
    rw [sub_sub_cancel] at h
    linarith only [h,hmin]

end
open Lean Elab Command in
run_cmd do
  for result in #[``agree_minimum, ``disagree_minimum, ``agree_le_disagree, ``agree_minimum_interior] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
