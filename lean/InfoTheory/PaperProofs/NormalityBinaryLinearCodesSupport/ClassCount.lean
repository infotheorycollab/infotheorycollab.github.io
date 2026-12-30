import InfoTheory.PaperProofs.NormalityBinaryLinearCodesSupport.Basic

/-!
# A ball-counting lemma over the alphabet `𝔽₂²`

If `W₀, W₁ ⊆ (𝔽₂²)^m` have at most `b` elements each and
`b · V₂(m) + b · V₃(m) < 4^m` (`V_r` the volume of a radius-`r` Hamming ball over a
4-letter alphabet), then some `κ` is at distance `≥ 3` from `W₀` and `≥ 4` from `W₁`.
-/

namespace InfoTheory.PaperProofs.NormalityBinaryLinearCodes

open InfoTheory

/-- The class alphabet `𝔽₂²`. -/
abbrev Cls := ZMod 2 × ZMod 2

/-- Ball volume over a 4-letter alphabet. -/
def ballVol (m r : ℕ) : ℕ := ∑ k ∈ Finset.range (r + 1), m.choose k * 3 ^ k

theorem card_cls : Fintype.card Cls = 4 := by rfl

theorem hamming_comp_equiv {α β : Type*} [DecidableEq α] [DecidableEq β] (e : α ≃ β) {m : ℕ}
    (x y : Fin m → α) : hammingDistVec (fun r => e (x r)) (fun r => e (y r)) =
      hammingDistVec x y := by
  unfold hammingDistVec
  congr 1
  ext r
  simp [e.apply_eq_iff_eq]

theorem exists_far_class {m b : ℕ} (W₀ W₁ : Finset (Fin m → Cls)) (h₀ : W₀.card ≤ b)
    (h₁ : W₁.card ≤ b) (hcount : b * ballVol m 2 + b * ballVol m 3 < 4 ^ m) :
    ∃ κ : Fin m → Cls, (∀ v ∈ W₀, 3 ≤ hammingDistVec κ v) ∧
      (∀ v ∈ W₁, 4 ≤ hammingDistVec κ v) := by
  classical
  let e : Cls ≃ Fin 4 := Fintype.equivFinOfCardEq card_cls
  let φ : (Fin m → Cls) → (Fin m → Fin 4) := fun x r => e (x r)
  let bad : Finset (Fin m → Fin 4) :=
    (W₀.image φ).biUnion (fun w => InfoTheory.Known.hammingBall w 2) ∪
      (W₁.image φ).biUnion (fun w => InfoTheory.Known.hammingBall w 3)
  have hball : ∀ (w : Fin m → Fin 4) (r : ℕ),
      (InfoTheory.Known.hammingBall w r).card = ballVol m r := by
    intro w r
    rw [InfoTheory.Known.card_hammingBall]
    rfl
  have hbad : bad.card < Fintype.card (Fin m → Fin 4) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    refine lt_of_le_of_lt (Finset.card_union_le _ _) (lt_of_le_of_lt ?_ hcount)
    refine add_le_add ?_ ?_
    · refine (Finset.card_biUnion_le).trans ?_
      rw [Finset.sum_congr rfl fun w _ => hball w 2, Finset.sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (Finset.card_image_le.trans h₀)
    · refine (Finset.card_biUnion_le).trans ?_
      rw [Finset.sum_congr rfl fun w _ => hball w 3, Finset.sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (Finset.card_image_le.trans h₁)
  obtain ⟨κ', hκ'⟩ : ∃ κ', κ' ∉ bad := by
    by_contra h
    push Not at h
    have : (Finset.univ : Finset (Fin m → Fin 4)) ⊆ bad := fun x _ => h x
    have := Finset.card_le_card this
    rw [Finset.card_univ] at this
    omega
  refine ⟨fun r => e.symm (κ' r), fun v hv => ?_, fun v hv => ?_⟩
  · have hmem : φ v ∈ W₀.image φ := Finset.mem_image_of_mem φ hv
    have hnot : κ' ∉ InfoTheory.Known.hammingBall (φ v) 2 := fun h =>
      hκ' (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨_, hmem, h⟩))
    rw [InfoTheory.Known.mem_hammingBall] at hnot
    change ¬ hammingDistVec (fun r => e (v r)) κ' ≤ _ at hnot
    rw [← hamming_comp_equiv e]
    have e1 : (fun r => e (e.symm (κ' r))) = κ' := by funext r; simp
    rw [e1, InfoTheory.Bridge.hammingDistVec_comm]
    omega
  · have hmem : φ v ∈ W₁.image φ := Finset.mem_image_of_mem φ hv
    have hnot : κ' ∉ InfoTheory.Known.hammingBall (φ v) 3 := fun h =>
      hκ' (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨_, hmem, h⟩))
    rw [InfoTheory.Known.mem_hammingBall] at hnot
    change ¬ hammingDistVec (fun r => e (v r)) κ' ≤ _ at hnot
    rw [← hamming_comp_equiv e]
    have e1 : (fun r => e (e.symm (κ' r))) = κ' := by funext r; simp
    rw [e1, InfoTheory.Bridge.hammingDistVec_comm]
    omega

theorem ballVol_five : 2 * ballVol 5 2 + 2 * ballVol 5 3 < 4 ^ 5 := by decide

theorem ballVol_six : 4 * ballVol 6 2 + 4 * ballVol 6 3 < 4 ^ 6 := by decide

end InfoTheory.PaperProofs.NormalityBinaryLinearCodes
