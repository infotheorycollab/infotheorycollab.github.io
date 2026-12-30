import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ModerateUniform

/-! Moderate likelihood-union power for every binary word, intersected with any event on inactive coordinates. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

theorem moderate_word (W : DMC Bool Z) (hw : ∀ z, 0 < W.trans false z)
    (hv : 0 < binaryVariance W) {c r A : ℝ} (hc : 0 < c) (hcr : c^2 < 2*r)
    (hr : r ≤ 1) (ha : 0 < A) :
    let D := klNats (dmcRow W true) (dmcRow W false)
    let V := binaryVariance W
    ∀ᶠ n : ℕ in atTop, ∀ {K M : ℕ}, 0 < K → 0 < M →
      ∀ (enc : Fin K × Fin M → Fin n → Bool) (d : ℝ) (i : Fin K × Fin M),
      let w := (binaryWeight (enc i) : ℝ)
      let Q := fun j => dmcRow (W.power n) (enc j)
      let N := iidDist (dmcRow W false) n
      A*√n ≤ w → log K + log M + d ≤ w*D + √(w*V)*(c*√(log n)) →
      ∀ B : Finset (Fin n → Z),
        (∀ x y : Fin n → Z, (∀ j, enc i j = false → x j = y j) → (x ∈ B ↔ y ∈ B)) →
        1/(n:ℝ)^r * eventMass (Q i) B ≤ eventMass (Q i) (likelihoodUnion Q N d ∩ B) := by
  intro D V
  let P := dmcRow W false
  let U := dmcRow W true
  let f := trueRowLog P U
  obtain ⟨b,hb⟩ := trueRow_bound P (dmcRow W)
  have hm : ∑ z, U.pmf z*f z = D := trueRowMean_kl P U
  have hvar : ∑ z, U.pmf z*(f z-D)^2 = V := by
    rw [← hm]
    rfl
  have hbound (z) : |f z-D| ≤ 1+|b| := by
    rw [← hm]
    exact (hb true z).trans ((le_abs_self b).trans (le_add_of_nonneg_left zero_le_one))
  have ht := moderate_uniform U f hm hvar hv hbound (by positivity) hc hcr hr ha
  filter_upwards [ht] with n hn K M hK hM enc d i w Q N hlow hth B hB
  let s := univ.filter fun j => enc i j = true
  let R := fun j => dmcRow W (enc i j)
  have hs : (s.card:ℝ) = w := by simp [s,w,binaryWeight,Fintype.card_subtype]
  have hR : ∀ j ∈ s, R j = U := fun j hj => by simp [R,(mem_filter.mp hj).2,U]
  let T := moderateTail s f D V (c*√(log n))
  have htail := hn R s (by rw [hs]; exact hlow) hR
  have hind : eventMass (Q i) (T ∩ B) = eventMass (Q i) T * eventMass (Q i) B := by
    apply moderate_blocks R s
    · intro x y hh
      have hu : (∑ j ∈ s, f (x j)) = ∑ j ∈ s, f (y j) :=
        sum_congr rfl fun j hj => congrArg f (hh j hj)
      simp [T,moderateTail,hu]
    intro x y hh
    exact hB x y fun j hj => hh j (by simp [s,hj])
  have hp : 0 ≤ eventMass (Q i) B := sum_nonneg fun z _ => (Q i).nonneg z
  refine (mul_le_mul_of_nonneg_right htail hp).trans ?_
  change eventMass (Q i) T * eventMass (Q i) B ≤ _
  rw [← hind]
  have hsub (z : Fin n → Z) (hz : z ∈ T) (hp : (Q i).pmf z ≠ 0) :
      z ∈ likelihoodUnion Q N d := by
    have ht' := (mem_filter.mp hz).2
    rw [hs] at ht'
    have hlog : log ((Q i).pmf z/N.pmf z) = ∑ j ∈ s, f (z j) := by
      have h := trueWord_log P R hw z hp
      refine h.trans ?_
      unfold s
      rw [sum_filter]
      apply sum_congr rfl
      intro j _
      cases hj : enc i j with
      | true => simp [R,hj,f,U]
      | false =>
        simp [R,hj,trueRowLog,P,div_self (show (dmcRow W false).pmf (z j) ≠ 0 from (hw _).ne')]
    have hN : 0 < N.pmf z := prod_pos (s := univ) fun j _ => hw (z j)
    have hpos := lt_of_le_of_ne ((Q i).nonneg z) (Ne.symm hp)
    have hu := (lt_div_iff₀ hN).mp ((Real.lt_log_iff_exp_lt (div_pos hpos hN)).mp
      ((hth.trans_lt ht').trans_eq hlog.symm))
    rw [exp_add,exp_add,exp_log (Nat.cast_pos.mpr hK),exp_log (Nat.cast_pos.mpr hM)] at hu
    refine mem_filter.mpr ⟨mem_univ _,i,?_⟩
    simpa only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] using hu
  have he (S : Finset (Fin n → Z)) : eventMass (Q i) S = ∑ z, if z ∈ S then (Q i).pmf z else 0 := by
    rw [eventMass,← sum_filter,show univ.filter (fun z => z ∈ S) = S by ext; simp]
  rw [he,he]
  apply sum_le_sum
  intro z _
  by_cases hz : (Q i).pmf z = 0
  · simp [hz]
  by_cases h : z ∈ T ∩ B
  · obtain ⟨htz,hbz⟩ := mem_inter.mp h
    simp [hsub z htz hz,hbz,htz]
  rw [ite_eq_right h]
  split <;> first | exact (Q i).nonneg _ | exact le_rfl

end
open Lean in
run_cmd do
  for decl in [``moderate_word] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
