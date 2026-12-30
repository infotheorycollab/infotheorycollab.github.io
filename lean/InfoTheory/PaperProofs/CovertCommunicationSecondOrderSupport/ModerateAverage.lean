import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ModerateTestWord

/-! Averaging score acceptance and a retained-word gain under the same uniform codeword prior. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

theorem moderate_average {I : Type*} [Fintype I] [Nonempty I] (Q : I → ProbDist Z)
    (T : Finset Z) (w : I → ℝ)
    {x y H C p b r q L U : ℝ}
    (hr : 0 ≤ r) (hh : 0 ≤ H) (hp : 0 < p) (hb : 0 < b) (hq : 0 < q)
    (hx : y ≤ x+H) (hc : 2*C ≤ q)
    (hs : (∑ i, max (x-w i) 0) / Fintype.card I ≤ C)
    (h : ∀ i, ∀ d : ℝ, 0 ≤ d → d ≤ b → (x-w i ≤ q ∨ d = 0) →
      eventMass (Q i) T + d*p ≤ U+L+r*max (y-w i) 0)
    (hu : U ≤ eventMass (mixtureDist ProbDist.uniform Q) T) :
    b*p/2 ≤ L+r*(H+C) := by
  let a := r+b*p/q
  have ha : 0 ≤ a := by unfold a; positivity
  have hpt (i) : eventMass (Q i) T + b*p ≤ U+L+r*H+a*max (x-w i) 0 := by
    have hle : max (y-w i) 0 ≤ H+max (x-w i) 0 := by
      refine max_le ?_ (add_nonneg hh (le_max_right _ _))
      linarith only [hx,le_max_left (x-w i) 0]
    have hd := mul_le_mul_of_nonneg_left hle hr
    have hp' : 0 ≤ b*p/q := by positivity
    unfold a
    by_cases he : x-w i ≤ q
    · linarith only [hd,h i b hb.le le_rfl (Or.inl he),mul_nonneg hp' (le_max_right (x-w i) 0)]
    have hk := mul_le_mul_of_nonneg_left ((not_le.mp he).le.trans (le_max_left _ 0)) hp'
    rw [div_mul_cancel₀ _ hq.ne'] at hk
    linarith only [hd,h i 0 le_rfl hb.le (Or.inr rfl),hk]
  have ht := sum_le_sum (s := univ) fun i _ => hpt i
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,← mul_sum,card_univ,nsmul_eq_mul,
    nsmul_eq_mul] at ht
  have hj := div_le_div_of_nonneg_right ht (Nat.cast_nonneg (Fintype.card I) : (0:ℝ) ≤ _)
  have hi : (Fintype.card I:ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  rw [add_div,add_div,mul_div_cancel_left₀ _ hi,mul_div_cancel_left₀ _ hi,
    mul_div_assoc a,← fixedKey_mass] at hj
  have hc' := mul_le_mul_of_nonneg_left hc (show 0 ≤ b*p/q by positivity)
  rw [div_mul_cancel₀ _ hq.ne'] at hc'
  have hs' := mul_le_mul_of_nonneg_left hs ha
  unfold a at hj hs'
  linarith only [hu,hj,hc',hs']

theorem moderate_acceptance [DecidableEq Z] (N R : ProbDist Z) (G S : Finset Z) (t s d : ℝ)
    (h : multiTestingCover N R t s) (hg : stdNormalCDF t + d ≤ eventMass N G)
    (hs : eventMass N S ≤ d) : stdNormalCDF (t-s) ≤ eventMass R (G \ S) := by
  have he (P : ProbDist Z) : multiChance P (↑(G \ S) : Set Z) = eventMass P (G \ S) := by
    rw [multiChance,eventMass]
    conv_rhs => rw [show G \ S = univ.filter (fun z => z ∈ G \ S) by ext; simp,sum_filter]
    refine sum_congr rfl fun z _ => ?_
    by_cases hz : z ∈ G \ S <;> simp only [mem_coe,hz,ite_true,ite_false]
  rw [← he]
  apply h
  rw [he]
  have hu : eventMass N (G \ S) + eventMass N (G ∩ S) = eventMass N G := by
    unfold eventMass
    rw [add_comm,sum_inter_add_sum_sdiff]
  have hx : eventMass N (G ∩ S) ≤ eventMass N S :=
    sum_le_sum_of_subset_of_nonneg inter_subset_right (fun z _ _ => N.nonneg z)
  linarith only [hu,hx,hg,hs]

end
open Lean in
run_cmd do
  for decl in [``moderate_average,
      ``moderate_acceptance] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
