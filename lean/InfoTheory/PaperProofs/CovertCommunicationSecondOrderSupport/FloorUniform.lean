import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.FloorHeavy

/-! Uniform deterministic word bound over small, intermediate, and large weights. The two Gaussian CDFs retain the exact self-likelihood cutoff and the actual warden shift. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

theorem floor_uniform (W : DMC Bool Z) (hw : ∀ z, 0 < W.trans false z)
    (hd : 0 < klNats (dmcRow W true) (dmcRow W false))
    (hv : 0 < binaryVariance W)
    (hp : 0 < chiSqDivergence (dmcRow W true) (dmcRow W false))
    {A : ℝ} (ha : 0 < A) (b t₀ : ℝ) :
    let Q := dmcRow W true
    let D := klNats Q (dmcRow W false)
    let V := binaryVariance W
    let χ := chiSqDivergence Q (dmcRow W false)
    ∃ C > 0, ∀ᶠ x : ℝ in atTop, ∀ {n M : ℕ} (X : Fin M → Fin n → Bool) (i : Fin M)
      (t : ℝ), x ≤ A*√n → 4*x ≤ n → log M = floorRate D b x → t₀ ≤ t → t ≤ √x →
      eventMass (dmcRow (W.power n) (X i)) (moderateAccept W n t 0 \ floorUnion W X x) ≤
        floorSelf b V x * stdNormalCDF (t-x*√χ/√n) +
          C*(1+max (x-(binaryWeight (X i):ℝ)) 0)/√x := by
  intro Q D V χ
  let u := moderateScore W
  let B := 1+∑ z, |u z|
  obtain ⟨J,hJ,hjoint⟩ := floor_joint_word W hw hv hp
  obtain ⟨K,hK,hhidden⟩ := floor_hidden W hv
  obtain ⟨L,hL,hself⟩ := floor_self hd hv b
  obtain ⟨H,hH,hscore⟩ := floor_score ha hp (show 0 ≤ B by unfold B; positivity)
    (finiteVariance_nonneg Q u)
  let C := 2+2*J+2*K+L+2*H
  have hc : 0 < C := by unfold C; positivity
  refine ⟨C,hc,?_⟩
  filter_upwards [floor_heavy (A := A) hd hv hp b t₀,eventually_ge_atTop 1]
    with x hheavy hx n M X i t hx' hn hm ht ht'
  let w := (binaryWeight (X i):ℝ)
  let d := max (x-w) 0
  let R := dmcRow (W.power n) (X i)
  let G := moderateAccept W n t 0
  let U := floorUnion W X x
  let a := floorSelf b V x
  let q := stdNormalCDF (t-x*√χ/√n)
  let p := stdNormalCDF ((log M-D*w)/(√w*√V))
  have ha' : 0 < a := (multiTesting_range _).1
  have hq : 0 < q := (multiTesting_range _).1
  have hp' : p ≤ 1 := (multiTesting_range _).2.le
  have hd' : 0 ≤ d := le_max_right _ _
  have hx0 := zero_lt_one.trans_le hx
  have hn0 : 0 < (n:ℝ) := by linarith
  have hm0 : 0 ≤ floorRate D b x := by
    rw [← hm]
    exact log_nonneg (by exact_mod_cast (show 1 ≤ M from Nat.succ_le_of_lt ((Nat.zero_le i.val).trans_lt i.isLt)))
  change eventMass R (G \ U) ≤ a*q+C*(1+d)/√x
  by_cases hl : x/2 ≤ w
  swap
  · have h1 : eventMass R (G \ U) ≤ 1 :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun z _ _ => R.nonneg z)).trans_eq R.sum_one
    apply le_add_of_nonneg_of_le (mul_pos ha' hq).le
    refine h1.trans ((le_div_iff₀ (by positivity)).mpr ?_)
    have h2 : 2 ≤ C := by unfold C; linarith
    have hrs : √x ≤ x := by
      apply sqrt_le_iff.mpr
      exact ⟨hx0.le,by nlinarith⟩
    linarith only [hrs,not_le.mp hl,show x-w ≤ d from le_max_left _ _,
      mul_le_mul_of_nonneg_right h2 (show 0 ≤ 1+d by positivity)]
  have hw0 := (half_pos hx0).trans_le hl
  have hr : √x ≤ 2*√w := by
    apply sqrt_le_iff.mpr
    rw [mul_pow,sq_sqrt hw0.le]
    exact ⟨by positivity,by linarith⟩
  have he (F : ℝ) (hf : 0 ≤ F) : F/√w ≤ 2*F/√x := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hr hf]
  have hcd : 0 ≤ C*d := mul_nonneg hc.le hd'
  rcases le_total (2*x) w with h|h
  · refine (floor_union_hidden W X i hl G).trans ?_
    let s := floor_support (X i)
    have hs : (s.card:ℝ) = w := by simp [s,floor_support,w,binaryWeight,Fintype.card_subtype]
    have h₁ := hhidden s (Nat.cast_pos.mp (hs.symm ▸ hw0 : 0 < (s.card:ℝ))) (log M)
    rw [hs,show shellInput s = X i by funext j; simp [s,shellInput,floor_support]] at h₁
    have h₂ : p ≤ a*q := by unfold p; rw [hm]; exact hheavy _ _ _ hn0 hx' h ht
    exact (sum_le_sum_of_subset_of_nonneg inter_subset_left (fun z _ _ => R.nonneg z)).trans
      (h₁.trans (add_le_add h₂ ((he K hK).trans (div_le_div_of_nonneg_right
        (by
            rw [mul_add,mul_one]
            have h0 : 2*K ≤ C := by unfold C; linarith
            linarith only [h0,hcd]) (sqrt_nonneg _)))))
  let v := √(((n:ℝ)-w)*χ)
  let r := stdNormalCDF ((t*√χ*√n-w*χ)/v)
  have hr1 : r ≤ 1 := (multiTesting_range _).2.le
  have hr0 : 0 < r := (multiTesting_range _).1
  have hp0 : 0 < p := (multiTesting_range _).1
  have h₁ : p ≤ a+L*d/√x := by unfold p; rw [hm]; exact hself hx hl hm0
  obtain ⟨h₂,h₃⟩ := hscore hx hx' hn hw0.le h ht'
  have h₄ := hjoint X i (t*√χ*√n) hx0 hl (by change w < (n:ℝ); linarith)
  have hg : G = univ.filter (fun z : Fin n → Z => (∑ j, u (z j)) ≤ t*√χ*√n) := by
    simp [G,moderateAccept,u,χ,Q]
  rw [hg]
  refine h₄.trans ((add_le_add le_rfl h₃).trans ?_)
  change (p+J/√w)*r+H/√x ≤ _
  change r ≤ q+H*(1+d)/√x at h₂
  have h₅ : (p+J/√w)*r ≤ p*q+H*(1+d)/√x+2*J/√x := by
    linarith only [mul_le_mul_of_nonneg_left h₂ hp0.le,
      mul_le_mul_of_nonneg_right hp' (show 0 ≤ H*(1+d)/√x by positivity),
      mul_le_mul_of_nonneg_left hr1 (show 0 ≤ J/√w by positivity),he J hJ]
  have hq1 : q ≤ 1 := (multiTesting_range _).2.le
  have h₆ : p*q ≤ a*q+L*d/√x := by
    linarith only [mul_le_mul_of_nonneg_right h₁ hq.le,
      mul_le_mul_of_nonneg_left hq1 (show 0 ≤ L*d/√x by positivity)]
  refine (add_le_add (h₅.trans (add_le_add (add_le_add h₆ le_rfl) le_rfl)) le_rfl).trans ?_
  rw [add_assoc,add_assoc,add_assoc,← add_div,← add_div,← add_div]
  apply add_le_add le_rfl
  refine div_le_div_of_nonneg_right ?_ (sqrt_nonneg x)
  unfold C
  nlinarith only [hK,hL,hH,hd',mul_nonneg hK hd',mul_nonneg hJ hd',mul_nonneg hH.le hd']

end
open Lean in
run_cmd do
  for decl in [``floor_uniform] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
