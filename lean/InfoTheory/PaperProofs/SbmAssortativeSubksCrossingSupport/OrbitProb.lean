import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Poisson duality and strict increase of the mean branching number. -/
namespace InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
open Set Filter Topology Real
noncomputable section
variable {q : ℕ} {t c x p d : ℝ}

private def dualFn (u : ℝ) := u * exp (-u)

private theorem dual_cont : Continuous dualFn := by unfold dualFn; fun_prop

private theorem dual_deriv (x : ℝ) : deriv dualFn x = (1-x)*exp (-x) := by
  have h := ((hasDerivAt_id' x).mul (hasDerivAt_id' x).neg.exp).deriv
  convert h using 1 <;> try rfl
  simp only [Pi.neg_apply]; ring

private theorem dual_left : StrictMonoOn dualFn (Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) dual_cont.continuousOn ?_
  intro x hx
  rw [interior_Icc] at hx
  rw [dual_deriv]
  exact mul_pos (sub_pos.mpr hx.2) (exp_pos _)

private theorem dual_right : StrictAntiOn dualFn (Ici 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici _) dual_cont.continuousOn ?_
  intro x hx
  rw [interior_Ici] at hx
  rw [dual_deriv]
  exact mul_neg_of_neg_of_pos (sub_neg.mpr hx) (exp_pos _)

private theorem dual_exists (hd : 1 ≤ d) :
    ∃ u ∈ Icc (0:ℝ) 1, dualFn u = dualFn d := by
  apply intermediate_value_Icc zero_le_one dual_cont.continuousOn
  exact ⟨by unfold dualFn; rw [zero_mul]; exact mul_nonneg (zero_le_one.trans hd) (exp_pos _).le,
    dual_right.antitoneOn self_mem_Ici hd hd⟩

def pathProb (d : ℝ) : ℝ :=
  if h : 1 ≤ d then (dual_exists h).choose else 1

private theorem dual_spec (hd : 1 ≤ d) :
    pathProb d ∈ Icc (0:ℝ) 1 ∧ dualFn (pathProb d) = dualFn d := by
  unfold pathProb
  rw [dif_pos hd]
  exact (dual_exists hd).choose_spec

theorem pathProb_one : pathProb 1 = 1 :=
  dual_left.injOn (dual_spec le_rfl).1 (right_mem_Icc.mpr zero_le_one)
    (dual_spec le_rfl).2

theorem pathProb_anti : StrictAntiOn pathProb (Ici 1) := by
  intro a ha b hb hab
  apply (dual_left.lt_iff_lt (dual_spec hb).1 (dual_spec ha).1).mp
  rw [(dual_spec ha).2, (dual_spec hb).2]
  exact dual_right ha hb hab

theorem pathProb_mem (hd : 1 < d) : pathProb d ∈ Ioo 0 1 := by
  refine ⟨?_, (pathProb_anti self_mem_Ici hd.le hd).trans_eq pathProb_one⟩
  apply (dual_left.lt_iff_lt (left_mem_Icc.mpr zero_le_one) (dual_spec hd.le).1).mp
  rw [(dual_spec hd.le).2]
  unfold dualFn
  rw [zero_mul]
  exact mul_pos (zero_lt_one.trans hd) (exp_pos _)

theorem pathProb_eq (hd : 1 < d) : pathProb d = d * exp (pathProb d - d) := by
  have e := (dual_spec hd.le).2
  unfold dualFn at e
  rw [show pathProb d - d = -d + pathProb d by ring, exp_add, ← mul_assoc, ← e,
    mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]

theorem pathProb_unique (hd : 1 < d) (hp : p ∈ Ioo 0 1)
    (he : p = d * exp (p-d)) : pathProb d = p := by
  apply dual_left.injOn (dual_spec hd.le).1 (Ioo_subset_Icc_self hp)
  rw [(dual_spec hd.le).2]
  unfold dualFn
  conv_rhs => lhs; rw [he]
  rw [mul_assoc, ← exp_add, show p - d + -p = -d by ring]

theorem pathProb_continuous : ContinuousOn pathProb (Ici 1) := by
  let g : Icc (0:ℝ) 1 → ℝ := fun z => dualFn z
  have hg : IsClosedEmbedding g :=
    (dual_cont.comp continuous_subtype_val).isClosedEmbedding
      (fun a b h => Subtype.ext (dual_left.injOn a.property b.property h))
  let f : Ici (1:ℝ) → Icc (0:ℝ) 1 := fun z => ⟨pathProb z, (dual_spec z.property).1⟩
  have hf : Continuous f := by
    apply hg.isInducing.continuous_iff.mpr
    have e : g ∘ f = fun z => dualFn z.val := funext fun z => (dual_spec z.property).2
    rw [e]
    exact dual_cont.comp continuous_subtype_val
  exact continuousOn_iff_continuous_restrict.mpr (continuous_subtype_val.comp hf)

private def invBranch (x : ℝ) := 1 / x - 1 / (exp x - 1)

private theorem invBranch_anti : StrictAntiOn invBranch (Ioi 0) := by
  have hn (x : ℝ) (hx : 0 < x) : 0 < exp x - 1 :=
    sub_pos.mpr (one_lt_exp_iff.mpr hx)
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (ContinuousOn.sub (continuousOn_const.div continuousOn_id (fun x hx => ne_of_gt hx))
      (continuousOn_const.div (continuous_exp.continuousOn.sub continuousOn_const)
        (fun x hx => (hn x hx).ne'))) ?_
  intro x hx
  have hp : 0 < x := interior_subset hx
  have he := hn x hp
  have h := (((hasDerivAt_const x (1:ℝ)).div (hasDerivAt_id' x) hp.ne').sub
    ((hasDerivAt_const x (1:ℝ)).div ((hasDerivAt_exp x).sub_const 1) he.ne')).deriv
  have hs := self_lt_sinh_iff.mpr (half_pos hp)
  rw [sinh_eq, exp_neg] at hs
  have hz := exp_pos (x/2)
  have h2 : exp (x/2) ^ 2 = exp x := by rw [sq, ← exp_add, add_halves]
  have hh : x * exp (x/2) < exp x - 1 := by
    have h' := mul_lt_mul_of_pos_right (by linarith :
      x < exp (x/2) - (exp (x/2))⁻¹) hz
    rwa [sub_mul, inv_mul_cancel₀ hz.ne', ← sq, h2] at h'
  have h3 := pow_lt_pow_left₀ hh (mul_pos hp hz).le (by decide : (2:ℕ) ≠ 0)
  rw [mul_pow, h2] at h3
  unfold invBranch
  change deriv ((fun _ : ℝ => (1:ℝ)) / (fun x : ℝ => x) - (fun _ => (1:ℝ)) / (fun x : ℝ => exp x - 1)) x < 0
  rw [h]
  field_simp
  linarith only [h3]

theorem branch_strict :
    StrictMonoOn (fun d => (d - pathProb d) / (1 - pathProb d)) (Ioi 1) := by
  have e (d : ℝ) (hd : 1 < d) :
      invBranch (d - pathProb d) = (1 - pathProb d) / (d - pathProb d) := by
    have hp := pathProb_mem hd
    have h := pathProb_eq hd
    rw [show pathProb d - d = -(d - pathProb d) by ring, exp_neg, ← div_eq_mul_inv,
      eq_div_iff (exp_pos _).ne'] at h
    have h' : exp (d - pathProb d) - 1 = (d - pathProb d) / pathProb d := by
      rw [eq_div_iff hp.1.ne']; nlinarith
    have hm := sub_pos.mpr (hp.2.trans hd)
    unfold invBranch
    rw [h']
    have := hp.1
    field_simp
    <;> ring
  intro a ha b hb hab
  have h := pathProb_anti (show 1 ≤ a from le_of_lt ha) (show 1 ≤ b from le_of_lt hb) hab
  have pa := (pathProb_mem ha).2
  have pb := (pathProb_mem hb).2
  have h' := invBranch_anti (show 0 < a - pathProb a from sub_pos.mpr (pa.trans ha))
    (sub_pos.mpr (pb.trans hb)) (sub_lt_sub hab h)
  change invBranch (b - pathProb b) < invBranch (a - pathProb a) at h'
  rw [e a ha, e b hb, div_lt_div_iff₀ (sub_pos.mpr (pb.trans hb))
    (sub_pos.mpr (pa.trans ha))] at h'
  exact (div_lt_div_iff₀ (sub_pos.mpr pa) (sub_pos.mpr pb)).mpr (by linarith)

run_cmd do
  for result in #[``pathProb_continuous, ``pathProb_mem, ``pathProb_eq, ``pathProb_unique, ``pathProb_one, ``pathProb_anti, ``branch_strict] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end
end InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
