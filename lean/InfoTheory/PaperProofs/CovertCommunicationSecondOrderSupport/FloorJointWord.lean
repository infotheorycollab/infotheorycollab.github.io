import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.FloorUnionNull

/-! Finite joint acceptance upper bound for a retained word including covariance and self-likelihood corrections. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

theorem floor_union_hidden (W : DMC Bool Z) (X : Fin M → Fin n → Bool)
    {x : ℝ} (i : Fin M) (hi : x/2 ≤ (binaryWeight (X i):ℝ))
    (G : Finset (Fin n → Z)) :
    let Q := dmcRow (W.power n) (X i)
    eventMass Q (G \ floorUnion W X x) ≤
      eventMass Q (floorHidden W (floor_support (X i)) (log M) ∩ G) := by
  intro Q
  let A := floorHidden W (floor_support (X i)) (log M)
  let S := floorUnion W X x
  have he : shellInput (floor_support (X i)) = X i := by funext j; simp [shellInput,floor_support]
  have hp (z) : wordMass W (floor_support (X i)) z = Q.pmf z := by
    change (W.power n).trans (shellInput (floor_support (X i))) z = _
    rw [he]
    rfl
  rw [eventMass,show G \ S = univ.filter (fun z => z ∈ G \ S) by ext; simp,
    eventMass,show A ∩ G = univ.filter (fun z => z ∈ A ∩ G) by ext; simp,sum_filter,sum_filter]
  refine sum_le_sum fun z _ => ?_
  split
  · rename_i hz
    obtain ⟨hg,hs⟩ := mem_sdiff.mp hz
    rcases (Q.nonneg z).eq_or_lt with h|h
    · simp [← h]
    have hu : wordScore W (floor_support (X i)) z < log M := by
      by_contra! hh
      exact hs (mem_filter.mpr ⟨mem_univ _,i,hi,mem_filter.mpr
        ⟨mem_univ _,by rw [hp]; exact h,hh⟩⟩)
    rw [ite_eq_left (show z ∈ A ∩ G from mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hu⟩,hg⟩)]
  split
  · exact Q.nonneg _
  exact le_rfl

theorem floor_joint_word (W : DMC Bool Z) (hw : ∀ z, 0 < W.trans false z)
    (hv : 0 < binaryVariance W)
    (hχ : 0 < chiSqDivergence (dmcRow W true) (dmcRow W false)) :
    let P := dmcRow W false
    let U := dmcRow W true
    let D := klNats U P
    let χ := chiSqDivergence U P
    let u := moderateScore W
    let B := 1+∑ z, |u z|
    ∃ C ≥ 0, ∀ {n M : ℕ} (X : Fin M → Fin n → Bool) {x : ℝ} (i : Fin M) (t : ℝ),
      let w := (binaryWeight (X i):ℝ)
      let Q := dmcRow (W.power n) (X i)
      let G := univ.filter fun z : Fin n → Z => (∑ j, u (z j)) ≤ t
      let v := √(((n:ℝ)-w)*χ)
      0 < x → x/2 ≤ w → w < n →
      eventMass Q (G \ floorUnion W X x) ≤
        (stdNormalCDF ((log M-D*w)/(√w*√(binaryVariance W)))+C/√w) *
          stdNormalCDF ((t-w*χ)/v) + (30*B+√(w*finiteVariance U u))/v := by
  intro P U D χ u B
  obtain ⟨C,hC,h⟩ := floor_hidden W hv
  refine ⟨C,hC,?_⟩
  intro n M X x i t w Q G v hx hi hw'
  let s := floor_support (X i)
  let A := floorHidden W s (log M)
  have hs : (s.card:ℝ) = w := by simp [s,floor_support,w,binaryWeight,Fintype.card_subtype]
  have hk : (sᶜ.card:ℝ) = n-w := by
    have h : (s.card:ℝ)+sᶜ.card = n := by exact_mod_cast (show s.card+sᶜ.card=n by simp)
    linarith
  have hk' : 0 < sᶜ.card := Nat.cast_pos.mp (hk.symm ▸ sub_pos.mpr hw' : 0 < (sᶜ.card:ℝ))
  have hs' : 0 < s.card := Nat.cast_pos.mp (hs.symm ▸ (half_pos hx).trans_le hi : 0 < (s.card:ℝ))
  have ha (z y : Fin n → Z) (he : ∀ j ∈ s, z j = y j) : z ∈ A ↔ y ∈ A := by
    have h : wordScore W s z = wordScore W s y :=
      sum_congr rfl fun j hj => congrArg _ (he j hj)
    simp [A,floorHidden,h]
  have he : shellInput s = X i := by funext j; simp [shellInput,s,floor_support]
  have hh := floor_joint W hw hχ s hk' A ha t
  have hh' := h s hs' (log M)
  rw [he,hs,hk] at hh
  rw [he,hs] at hh'
  exact (floor_union_hidden W X i hi G).trans (hh.trans (add_le_add
    (mul_le_mul_of_nonneg_right hh' (multiTesting_range _).1.le) le_rfl))

end
open Lean in
run_cmd do
  for decl in [``floor_union_hidden,
      ``floor_joint_word] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
