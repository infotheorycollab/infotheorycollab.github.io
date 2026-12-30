import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.SphereDerivative

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section

open Set Filter Topology
variable {p x d U : ℝ}

theorem sphere_support_identity (hp : 0 < p ∧ p < 1/2) (hd : 0 < d ∧ d < 1/2)
    (x : ℝ) :
    bernCost x p - (tangentHeight p d+gvRate x*sphereSlope p d) =
      (gvSlope p / gvSlope d)*bernCost x d := by
  have hh := slope_positive hd
  have h₀ : bernCost x p - bernCost d p =
      gvRate x-gvRate d + (x-d)*gvSlope p := by
    unfold bernCost gvRate binEntropy gvSlope
    rw [log_div (by linarith [hp.2]) hp.1.ne']
    simp only [log_inv]
    ring
  have h₁ : bernCost x d = gvRate x-gvRate d + (x-d)*gvSlope d := by
    unfold bernCost gvRate binEntropy gvSlope
    rw [log_div (by linarith [hd.2]) hd.1.ne']
    simp only [log_inv]
    ring
  unfold tangentHeight sphereSlope
  rw [h₁]
  field_simp
  linear_combination gvSlope d*h₀

theorem sphere_support (hp : 0 < p ∧ p < 1/2) (hd : 0 < d ∧ d < 1/2)
    (hx : 0 < x ∧ x < 1/2) :
    tangentHeight p d + gvRate x*sphereSlope p d ≤ bernCost x p ∧
    (x ≠ d → tangentHeight p d + gvRate x*sphereSlope p d < bernCost x p) := by
  have hr := div_pos (slope_positive hp) (slope_positive hd)
  have h := bern_pinsker (show 0 ≤ x ∧ x ≤ 1 by constructor <;> linarith [hx.1,hx.2])
    (show 0 < d ∧ d < 1 from ⟨hd.1,by linarith [hd.2]⟩)
  have he := sphere_support_identity hp hd x
  constructor
  · exact sub_nonneg.mp ((mul_nonneg hr.le (le_trans (by positivity) h)).trans he.ge)
  · intro hne
    apply sub_pos.mp
    rw [he]
    exact mul_pos hr (lt_of_lt_of_le (mul_pos (by norm_num) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))) h)

theorem tangent_increasing (hp : 0 < p ∧ p < 1/2) (hx : 0 < x)
    (h : x < d) (hd : d < 1/2) :
    tangentHeight p x < tangentHeight p d := by
  have hx' := And.intro hx (h.trans hd)
  have hd' := And.intro (hx.trans h) hd
  have hv := (sphere_support hp hx' hd').2 h.ne'
  have hs := mul_lt_mul_of_pos_left (tangent_slope_strict hp hx h hd) (gv_positive hd')
  unfold tangentHeight
  unfold tangentHeight at hv
  linarith

theorem tangent_continuous (p : ℝ) (hd : 0 < d ∧ d < 1/2) :
    ContinuousAt (tangentHeight p) d := by
  have hg : ContinuousAt gvRate d := by unfold gvRate; fun_prop
  have hh : 0 < 1-d := by linarith [hd.2]
  have hs : ContinuousAt gvSlope d := by
    unfold gvSlope
    exact ((continuousAt_const.sub continuousAt_id).div continuousAt_id hd.1.ne').log
      (div_pos hh hd.1).ne'
  exact (cost_continuous p).continuousAt.sub (hg.mul
    (continuousAt_const.sub (continuousAt_const.div hs (slope_positive hd).ne')))

theorem tangent_at_forward (hp : 0 < p ∧ p < 1/2) : tangentHeight p p = 0 := by
  simp [tangentHeight,sphereSlope,(slope_positive hp).ne',bernCost]

end
open Lean Elab Command in
run_cmd do
  for result in #[``sphere_support,``tangent_increasing,``tangent_continuous,
    ``tangent_at_forward,``sphere_support_identity] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section

open Set Filter Topology
variable {p U R d : ℝ}

def sphereHeight (p R : ℝ) := sphereRate p R - R*deriv (sphereRate p) R

theorem sphere_height_root (hp : 0 < p ∧ p < 1/2) (hR : R ∈ Ioo 0 (gvRate p)) :
    sphereHeight p R = tangentHeight p (sphereRoot p R) := by
  rw [sphereHeight,tangentHeight,(sphere_deriv hp hR).deriv,(sphere_root hp hR).2]
  rfl

theorem tangent_exists (hp : 0 < p ∧ p < 1/2) (hU : 0 < U ∧ U < bscB p) :
    ∃ d ∈ Ioo p (1/2), tangentHeight p d = U := by
  have h₀ : bernCost (1/2) p = bscB p := by
    have he := bern_half (p:=p) ⟨hp.1,by linarith [hp.2]⟩
    unfold bernCost at he ⊢
    rw [show (1:ℝ)-1/2 = 1/2 by norm_num] at he ⊢
    rw [sub_sub_cancel] at he
    unfold bscB
    linarith
  have ht : Tendsto (fun x => bernCost x p) (𝓝[<] (1/2:ℝ)) (𝓝 (bscB p)) := by
    rw [← h₀]
    exact (cost_continuous p).continuousWithinAt.tendsto
  have h₁ : ∀ᶠ x in 𝓝[<] (1/2:ℝ), p < x :=
    (lt_mem_nhds hp.2).filter_mono nhdsWithin_le_nhds
  obtain ⟨x,hx,hx',hu⟩ := (h₁.and (eventually_mem_nhdsWithin.and
    (ht.eventually (lt_mem_nhds hU.2)))).exists
  have hx₀ : x < 1/2 := hx'
  have hhigh : U < tangentHeight p x := by
    unfold tangentHeight
    linarith only [hu,mul_neg_of_pos_of_neg
      (gv_positive ⟨hp.1.trans hx,hx₀⟩) (slope_negative hp ⟨hx,hx₀⟩)]
  have hc : ContinuousOn (tangentHeight p) (Icc p x) := fun y hy =>
    (tangent_continuous p ⟨hp.1.trans_le hy.1,hy.2.trans_lt hx₀⟩).continuousWithinAt
  obtain ⟨d,hd,he⟩ := intermediate_value_Icc hx.le hc
    (show U ∈ Icc (tangentHeight p p) (tangentHeight p x) from
      ⟨(tangent_at_forward hp).le.trans hU.1.le,hhigh.le⟩)
  refine ⟨d,⟨lt_of_le_of_ne hd.1 ?_,hd.2.trans_lt hx₀⟩,he⟩
  intro e
  rw [← e,tangent_at_forward hp] at he
  exact hU.1.ne he

theorem tangency_unique (hp : 0 < p ∧ p < 1/2) (hU : 0 < U ∧ U < bscB p) :
    ∃! R : ℝ, R ∈ Ioo 0 (gvRate p) ∧ sphereHeight p R = U := by
  obtain ⟨d,hd,he⟩ := tangent_exists hp hU
  obtain ⟨hr,hr'⟩ := sphere_of_gv hp hd
  refine ⟨gvRate d,⟨hr,by rw [sphere_height_root hp hr,hr',he]⟩,?_⟩
  rintro R ⟨hR,hR'⟩
  obtain ⟨ht,ht'⟩ := sphere_root hp hR
  rw [sphere_height_root hp hR] at hR'
  rcases lt_trichotomy (sphereRoot p R) d with h|h|h
  · exact False.elim ((tangent_increasing hp (hp.1.trans ht.1) h hd.2).ne (hR'.trans he.symm))
  · rw [← h]; exact ht'.symm
  · exact False.elim ((tangent_increasing hp (hp.1.trans hd.1) h ht.2).ne (he.trans hR'.symm))

end
open Lean Elab Command in
run_cmd do
  for result in #[``sphere_height_root,``tangent_exists,``tangency_unique] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section

open Set
variable {p q R U d a : ℝ}

def straightSet (p R U : ℝ) :=
  (fun a => a*sphereRate p (R/a)+(1-a)*U) '' Ioc (R/gvRate p) 1

def straightBound (p R U : ℝ) := min U (sInf (straightSet p R U))

theorem straight_nonempty (hp : 0 < p ∧ p < 1/2) (hR : R ∈ Ioo 0 (gvRate p)) :
    (straightSet p R U).Nonempty := by
  have h : R/gvRate p < 1 := (div_lt_one (gv_positive hp)).mpr hR.2
  exact (nonempty_Ioc.mpr h).image _

theorem straight_domain (hp : 0 < p ∧ p < 1/2) (hR : R ∈ Ioo 0 (gvRate p))
    (ha : a ∈ Ioc (R/gvRate p) 1) :
    (0 < a ∧ a ≤ 1) ∧ R/a ∈ Ioo 0 (gvRate p) := by
  have h₀ := (div_pos hR.1 (gv_positive hp)).trans ha.1
  exact ⟨⟨h₀,ha.2⟩,div_pos hR.1 h₀,(div_lt_iff₀ h₀).mpr (by
    rw [mul_comm]; exact (div_lt_iff₀ (gv_positive hp)).mp ha.1)⟩

theorem straight_converse (hp : 0 < p ∧ p < 1/2) (hq : 0 < q ∧ q < 1/2)
    (hR : R ∈ Ioo 0 (gvRate p)) :
    upperExponent p q (rateMessages R) ≤ straightBound p R (couplingUpper p q (1/2)) := by
  refine le_min (rate_converse hp hq hR.1) (le_csInf (straight_nonempty hp hR) ?_)
  rintro _ ⟨a,ha,rfl⟩
  obtain ⟨ha',hr⟩ := straight_domain hp hR ha
  obtain ⟨hd,he⟩ := sphere_root hp hr
  exact straight_at_root hp hq ha' hR.1 ⟨hp.1.trans hd.1,hd.2⟩ he

theorem straight_support (hp : 0 < p ∧ p < 1/2) (hR : R ∈ Ioo 0 (gvRate p))
    (hd : d ∈ Ioo p (1/2)) (hU : tangentHeight p d ≤ U) :
    tangentHeight p d + R*sphereSlope p d ≤ straightBound p R U ∧
      BddBelow (straightSet p R U) := by
  have he : tangentHeight p d + R*sphereSlope p d ∈ lowerBounds (straightSet p R U) := by
    rintro _ ⟨a,ha,rfl⟩
    obtain ⟨h₁,h₂⟩ := straight_domain hp hR ha
    obtain ⟨hx,hx'⟩ := sphere_root hp h₂
    have hs := (sphere_support hp ⟨hp.1.trans hd.1,hd.2⟩ ⟨hp.1.trans hx.1,hx.2⟩).1
    rw [hx'] at hs
    change _ ≤ a*sphereRate p (R/a)+(1-a)*U
    have h₃ := mul_le_mul_of_nonneg_left hs h₁.1.le
    rw [mul_add,← mul_assoc,show a*(R/a) = R by field_simp [h₁.1.ne']] at h₃
    unfold sphereRate
    linarith only [h₃,mul_le_mul_of_nonneg_left hU (sub_nonneg.mpr h₁.2)]
  exact ⟨le_min ((add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hR.1.le
    (slope_negative hp hd).le)).trans hU) (le_csInf (straight_nonempty hp hR) he),⟨_,he⟩⟩

theorem straight_tangent (hp : 0 < p ∧ p < 1/2) (hd : d ∈ Ioo p (1/2))
    (hR : R ∈ Ioo 0 (gvRate d)) :
    straightBound p R (tangentHeight p d) = tangentHeight p d + R*sphereSlope p d := by
  obtain ⟨hr,hr'⟩ := sphere_of_gv hp hd
  have hR' : R ∈ Ioo 0 (gvRate p) := ⟨hR.1,hR.2.trans hr.2⟩
  obtain ⟨hl,hb⟩ := straight_support hp hR' hd (le_refl _)
  refine le_antisymm ?_ hl
  let a := R/gvRate d
  have ha : a ∈ Ioc (R/gvRate p) 1 := ⟨div_lt_div_of_pos_left hR.1 hr.1 hr.2,
    ((div_lt_one hr.1).mpr hR.2).le⟩
  have he : R/a = gvRate d := by unfold a; field_simp [hR.1.ne',hr.1.ne']
  have hs : a*sphereRate p (R/a)+(1-a)*tangentHeight p d ∈
      straightSet p R (tangentHeight p d) := ⟨_,ha,rfl⟩
  refine ((min_le_right _ _).trans (csInf_le hb hs)).trans_eq ?_
  rw [he,sphereRate,hr',tangentHeight]
  unfold a
  field_simp [hr.1.ne']
  ring

end
open Lean Elab Command in
run_cmd do
  for result in #[``straight_converse,``straight_support,``straight_tangent,
    ``straight_nonempty,``straight_domain] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
