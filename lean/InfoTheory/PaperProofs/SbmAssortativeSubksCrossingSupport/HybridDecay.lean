import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.HybridStep
import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.OrbitEdge
import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.PositiveEdge

open MeasureTheory Set Topology Filter
noncomputable section
namespace InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
variable {q : ℕ} {d t c : ℝ}

lemma branchMass_cont : Continuous branchMass := by unfold branchMass; fun_prop

lemma tree_step_algebra {m z p G D a h J X W V b : ℝ}
    (hG : 0 < G) (hh : 0 ≤ h) (hX : 0 ≤ X) (hl : 0 ≤ a) (hD : 0 ≤ D)
    (hm : D-p ≤ m) (hm0 : 0 ≤ m) (hm' : m ≤ D) (hz : z ≤ p)
    (hj : a*X ≤ J) (hj' : J ≤ h*X)
    (hs : (D-p)*G ≤ 1)
    (hw : V ≤ W - (1-(D-z)*G)*m*J - b*X^2) :
    V ≤ W - ((1-(D-p)*G)*(D-p)*a - (p-z)*G*D*h + b*X)*X := by
  have lo : (1-(D-p)*G)*((D-p)*(a*X)) ≤ (1-(D-p)*G)*(m*J) :=
    mul_le_mul_of_nonneg_left (mul_le_mul hm hj (mul_nonneg hl hX) hm0) (sub_nonneg.mpr hs)
  have hi : (p-z)*G*(m*J) ≤ (p-z)*G*(D*(h*X)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul hm' hj' ((mul_nonneg hl hX).trans hj) hD)
      (mul_nonneg (sub_nonneg.mpr hz) hG.le)
  linarith only [hw,lo,hi]

set_option maxHeartbeats 1200000 in
theorem broadcast_decay (hq : 3 ≤ q) (hd : 1 < d) (hc : 0 ≤ c) (hcap : c ≤ cSym q)
    (ht : t ∈ domain q) (ht1 : t < 1) (hne : t ≠ 0)
    (hm : pathMultiplier q c d (pathProb d) t ≤ 1)
    (hs : pathMultiplier q c d (pathProb d) t < 1 ∨ c < cSym q)
    (B : Broadcast q d t) :
    Tendsto (treeValue B c (pathProb d)) atTop (𝓝 0) := by
  let p := pathProb d
  let G := maxR q c p t
  let X (n : ℕ) := chiInfo (B.branch n)
  let A := (1 - (d-p)*G)*(d-p)*(2*alphaKL q)
  let a (n : ℕ) := A - (p-lost d (n+1))*G*d*(2+c)
  let g (m : ℝ) := d*G*branchMass m*treeLoss q c
  have h₂ : 2 ≤ q := by omega
  have hp : p ∈ Ioo (0:ℝ) 1 := pathProb_mem hd
  have hdp := sub_pos.mpr (hp.2.trans hd)
  have hG : 0 < G := maxR_pos_tree hq hc hp ht hne
  have hα := alphaKL_pos_tree h₂
  have h0 : 0 < d := by linarith
  have ht2 := sq_pos_of_ne_zero hne
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg (sub_nonneg.mpr hm) hdp.le) (by positivity)
  have hl : 0 ≤ treeLoss q c := by
    unfold treeLoss
    rw [cSym, mul_div_assoc] at hcap
    linarith
  have hg (m : ℝ) (h : 0 < m) : 0 ≤ g m :=
    mul_nonneg (mul_nonneg (mul_pos h0 hG).le (pois_mass_pos h).le) hl
  have hpos : 0 < A ∨ 0 < g (d-p) := by
    rcases hs with h|h
    · exact Or.inl (mul_pos (mul_pos (sub_pos.mpr h) hdp) (by positivity))
    exact Or.inr (mul_pos (mul_pos (mul_pos h0 hG) (pois_mass_pos hdp)) (hybrid_coefficient_pos h))
  have ha : Tendsto a atTop (𝓝 A) := by
    have h := (lost_lim hd).comp (tendsto_add_atTop_nat 1)
    have hh := tendsto_const_nhds (x := A) (f := atTop) |>.sub
      ((((tendsto_const_nhds (x := p)).sub h).mul_const G).mul_const d |>.mul_const (2+c))
    simpa [p] using hh
  have cg : Continuous g := (continuous_const.mul branchMass_cont).mul continuous_const
  have hb : Tendsto (fun n => g (live d n)) atTop (𝓝 (g (d-p))) :=
    cg.continuousAt.tendsto.comp (tendsto_const_nhds.sub (lost_lim hd))
  have edge : 0 < t → Edge q c := fun _ _ hu hu' _ => positive_edge hq hc hcap ⟨hu,hu'⟩
  refine tree_drift (X := X) ha hb hA (hg _ hdp) hpos (fun n => hg _ (live_pos hd n))
    (show 0 < d*G*(2+c)/t^2 by positivity) ?_ (fun n => chiInfo_nonneg h₂ _) ?_ ?_
  · intro n
    exact mul_nonneg (live_pos hd n).le (integral_nonneg (pathCost_nn hq hp.1.le ht hc))
  · intro n
    have hh := (tree_upper hq hc hcap hp ht ht1 hne edge (B.level n)).trans
      (mul_le_mul_of_nonneg_left (tree_J h₂ hc (B.level n)).2 hG.le)
    have hn := chiInfo_nonneg h₂ (B.level n)
    have hi := mul_le_mul_of_nonneg_left hh (live_pos hd n).le
    apply hi.trans
    refine (mul_le_mul_of_nonneg_right (live_bounds hd n).2 (by positivity)).trans_eq ?_
    unfold X
    rw [tree_chi hq ht B n]
    change d * (G * ((2+c) * _)) = d*G*(2+c)/t^2 * (t^2 * _)
    field_simp
  · intro n
    exact tree_step_algebra hG (by positivity : 0 ≤ 2+c) (chiInfo_nonneg h₂ (B.branch n))
      (by positivity : 0 ≤ 2 * alphaKL q) h0.le (live_bounds hd n).1 (live_pos hd n).le
      (live_bounds hd n).2 (lost_le hd (n+1)) (tree_J h₂ hc (B.branch n)).1
      (tree_J h₂ hc (B.branch n)).2 hm (tree_update hq hd hc hcap ht ht1 hne edge B n)

/-- Expected posterior KL to uniform for the Poisson broadcast. Empty
levels contribute zero. The recursion conditions on observing at least
one vertex at level n, whose probability is live d n / d. -/
def levelKL (B : Broadcast q d t) (n : ℕ) := live d n / d * kInfo (B.level n)

/-- Even a general symmetric boundary experiment carries vanishing information.
Exact spin observation is the special case of uniform vertex masses at n = 0. -/
def TreeNonreconstruction (q : ℕ) (d t : ℝ) : Prop :=
  ∀ B : Broadcast q d t, Tendsto (levelKL B) atTop (𝓝 0)

set_option maxHeartbeats 700000 in
theorem tree_nonreconstruction (hq : 3 ≤ q) (hd : 1 < d) (hc : 0 ≤ c) (hcap : c ≤ cSym q)
    (ht : t ∈ domain q) (ht1 : t < 1) (hne : t ≠ 0)
    (hm : pathMultiplier q c d (pathProb d) t ≤ 1)
    (hs : pathMultiplier q c d (pathProb d) t < 1 ∨ c < cSym q) :
    TreeNonreconstruction q d t := by
  intro B
  have h₂ : 2 ≤ q := by omega
  have hα := alphaKL_pos_tree h₂
  have h0 : 0 < d := by linarith
  have h₁ : 0 < d * alphaKL q * t^2 := by positivity
  have tend := (broadcast_decay hq hd hc hcap ht ht1 hne hm hs B).div_const (d*alphaKL q*t^2)
  rw [zero_div] at tend
  refine squeeze_zero ?_ ?_ tend
  · intro n
    have hχ := chiInfo_nonneg h₂ (B.level n)
    have hχ' : 0 ≤ twiceChi (B.level n) := by unfold chiInfo at hχ; linarith
    exact mul_nonneg (div_nonneg (live_pos hd n).le h0.le)
      ((mul_nonneg hα.le hχ').trans (tree_kl_bounds h₂ (B.level n)).1)
  · intro n
    apply (le_div_iff₀ h₁).mpr
    have hj := (tree_J h₂ hc (B.branch n)).1.trans
      (tree_lower hq hc (pathProb_mem hd) ht B n)
    rw [tree_chi hq ht B n] at hj
    unfold levelKL treeValue
    apply le_trans _ (mul_le_mul_of_nonneg_left hj (live_pos hd n).le)
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ h0]
    unfold chiInfo
    have h := mul_le_mul_of_nonneg_left (tree_kl_bounds h₂ (B.level n)).2
      (show 0 ≤ live d n * (d * alphaKL q * t^2) from mul_nonneg (live_pos hd n).le h₁.le)
    linarith only [h]


run_cmd do
  for result in #[``tree_step_algebra, ``broadcast_decay, ``tree_nonreconstruction] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
