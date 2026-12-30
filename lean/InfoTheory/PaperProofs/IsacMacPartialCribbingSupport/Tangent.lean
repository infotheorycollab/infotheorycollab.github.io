import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Smooth
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.PositiveCube
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Set

theorem tangent_of_antitone {f g : ℝ → ℝ}
    (h : ContinuousOn f (Icc (0:ℝ) 1))
    (hd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt f (g x) x)
    (ha : AntitoneOn g (Ioo (0:ℝ) 1))
    {p y : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    f y ≤ f p + g p * (y-p) := by
  have hh (a b : ℝ) (ha' : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) :
      ∃ c ∈ Ioo a b, g c = (f b-f a)/(b-a) :=
    exists_hasDerivAt_eq_slope f g hab (h.mono (Icc_subset_Icc ha' hb))
      (fun x hx => hd x ⟨ha'.trans_lt hx.1,hx.2.trans_le hb⟩)
  rcases lt_trichotomy p y with h₁|h₁|h₁
  · obtain ⟨c,hc,he⟩ := hh p y hp.1.le hy.2 h₁
    have hk := ha hp ⟨hp.1.trans hc.1,hc.2.trans_le hy.2⟩ hc.1.le
    rw [he,div_le_iff₀ (sub_pos.mpr h₁)] at hk
    linarith
  · subst y
    simp
  obtain ⟨c,hc,he⟩ := hh y p hy.1 hp.2.le h₁
  have hk := ha ⟨hy.1.trans_lt hc.1,hc.2.trans hp.2⟩ hp hc.2.le
  rw [he,le_div_iff₀ (sub_pos.mpr h₁)] at hk
  linarith

theorem tangent {q p y : ℝ} (hq : q ∈ Icc (0:ℝ) 1) (hp : p ∈ Ioo (0:ℝ) 1)
    (hy : y ∈ Icc (0:ℝ) 1) :
    coeff * max (y-max p q) 0 ^ 3 ≤
      F p q + deriv (fun x => F x q) p * (y-p) - F y q := by
  let m := max p q
  let f := fun x => F x q + ramp coeff m x
  let g := fun x => slope x q + speed coeff m x
  have hc : ContinuousOn f (Icc (0:ℝ) 1) :=
    (slice hq).add (fun x _ => (ramp_d coeff m x).continuousAt.continuousWithinAt)
  have hd (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : HasDerivAt f (g x) x :=
    (has_slope hx q).add (ramp_d coeff m x)
  have hg (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
      HasDerivAt g (-curvature x q + 6*coeff*max (x-m) 0) x :=
    (has_curvature hx q).add (speed_d coeff m x)
  have ha : AntitoneOn g (Ioo (0:ℝ) 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioo _ _)
      (fun x hx => (hg x hx).continuousAt.continuousWithinAt)
    · rw [interior_Ioo]
      exact fun x hx => (hg x hx).differentiableAt.differentiableWithinAt
    rw [interior_Ioo]
    intro x hx
    rw [(hg x hx).deriv]
    have hh := mul_le_mul_of_nonneg_left
      (max_le_max (show x-m ≤ x-q from sub_le_sub_left (le_max_right _ _) _) (le_refl 0))
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 6) coeff_pos.le)
    linarith only [hh,curvature_bound hx q]
  have ht := tangent_of_antitone hc hd ha hp hy
  have hz := max_eq_right (sub_nonpos.mpr (show p ≤ m from le_max_left _ _))
  simp only [f,g,ramp,speed,hz,zero_pow (by decide : 3 ≠ 0),zero_pow (by decide : 2 ≠ 0),
    mul_zero,add_zero] at ht
  rw [(has_slope hp q).deriv]
  unfold m at ht
  linarith only [ht]

open Lean in
run_cmd do
  for n in #[``tangent_of_antitone, ``tangent] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
