import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.KernelErasurePolarizingBranch

/-! Linear upper bounds and a quadratic branch at each erasure endpoint. -/

open Matrix
open InfoTheory.PaperProofs.ReedMullerWeightPlateaus (erasureMass erasureMass_nonneg erasureMass_sum)
open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

private theorem kernelTailRecovers_singleton_coordinate {F : Type*} [Field F] {l : ℕ}
    (G : Matrix (Fin l) (Fin l) F) (i j : Fin l) (S : Finset (Fin l))
    (hS : (kernelFullTailReceive G (i.val + 1)).range = kernelCoordinateSpace id S) :
    kernelTailRecovers G i {j} ↔ j ∉ S ∧ G i j ≠ 0 := by
  classical
  rw [kernelTailRecovers_iff_row_outside_range, kernelTailReceive_coordinateRange G (i.val + 1) {j} S hS]
  constructor
  · intro h
    by_contra hn
    apply h
    intro r hr
    have he : r.val = j := Finset.mem_singleton.mp r.property
    change G i r.val = 0
    rw [he]
    have hj : j ∉ S := by simpa only [he] using hr
    exact not_not.mp (fun hg => hn ⟨hj, hg⟩)
  · rintro ⟨hS', hNonzero⟩ hg
    exact hNonzero (hg ⟨j, Finset.mem_singleton_self j⟩ hS')

private theorem kernelTailRecovers_empty_false {F : Type*} [Field F] {l : ℕ}
    (G : Matrix (Fin l) (Fin l) F) (i : Fin l) : ¬kernelTailRecovers G i ∅ := by
  rw [kernelTailRecovers_iff_row_outside_range, not_not]
  have h : kernelObservedRow G i ∅ = 0 := by
    funext j
    exact False.elim (Finset.notMem_empty _ j.property)
  rw [h]
  exact Submodule.zero_mem _

private theorem kernelErasurePolarizing_has_no_singleton_branch {F : Type*} [Field F] {l : ℕ}
    (G : Matrix (Fin l) (Fin l) F) (hG : IsUnit G.det)
    (hNo : ¬ ∃ σ : Equiv.Perm (Fin l), ∀ i j, j < i → G i (σ j) = 0) :
    ∃ i : Fin l, ∀ j, ¬kernelTailRecovers G i {j} := by
  classical
  obtain ⟨i₀, S, hS, hD⟩ := kernelErasurePolarizing_large_coordinateRemainder G hG hNo
  let Q (i : Fin l) := ∑ j : Fin l, if kernelTailRecovers G i {j} then (1 : ℕ) else 0
  have hQ : (∑ i, Q i) = l := by
    dsimp only [Q]
    rw [Finset.sum_comm]
    simp [kernelTailRecovers_count_eq_received G hG]
  have hQ₀ : 2 ≤ Q i₀ := by
    unfold Q
    simp_rw [kernelTailRecovers_singleton_coordinate G i₀ _ S hS]
    rw [← Finset.sum_filter]
    simpa [kernelCoordinateRemainder] using hD
  have hExists : ∃ i : Fin l, Q i = 0 := by
    by_contra! h
    have hLower : l - 1 ≤ ∑ j ∈ (Finset.univ : Finset (Fin l)).erase i₀, Q j := by
      calc
        _ = ∑ _j ∈ (Finset.univ : Finset (Fin l)).erase i₀, (1 : ℕ) := by
          simp [Finset.card_erase_of_mem (Finset.mem_univ i₀)]
        _ ≤ _ := Finset.sum_le_sum fun j _ => Nat.one_le_iff_ne_zero.mpr (h j)
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i₀)] at hQ
    have := i₀.isLt
    omega
  obtain ⟨i, h₀⟩ := hExists
  refine ⟨i, fun j hj => ?_⟩
  have h : (if kernelTailRecovers G i {j} then (1 : ℕ) else 0) ≤ Q i :=
    Finset.single_le_sum (f := fun j => if kernelTailRecovers G i {j} then (1 : ℕ) else 0)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  simp [hj, h₀] at h

private def complementErasureMask (l : ℕ) : (Fin l → Bool) ≃ (Fin l → Bool) where
  toFun w := fun j => !(w j)
  invFun w := fun j => !(w j)
  left_inv w := funext fun j => Bool.not_not (w j)
  right_inv w := funext fun j => Bool.not_not (w j)

private theorem kernelReceived_large_probability (l k : ℕ) (z : ℝ) :
    (∑ w : Fin l → Bool, if k ≤ (kernelReceived w).card then erasureMass z w else 0) =
      kernelErasureTail (1 - z) l k := by
  classical
  rw [kernelErasureTail_eq_patternProbability, ← (complementErasureMask l).sum_comp
    (fun w => if k ≤ (kernelReceived w).card then erasureMass z w else 0)]
  apply Finset.sum_congr rfl
  intro w _
  have hCount : (kernelReceived (complementErasureMask l w)).card = (List.ofFn w).count true := by
    rw [erasureCount_eq_card]
    simp [kernelReceived, complementErasureMask]
  have hMass : erasureMass z (complementErasureMask l w) = erasureMass (1 - z) w := by
    unfold erasureMass
    apply Finset.prod_congr rfl
    intro j _
    cases h : w j <;> simp [complementErasureMask, h]
  rw [hCount, hMass]

private theorem kernelSyntheticErasure_contact {F : Type*} [Field F] {l : ℕ}
    (G : Matrix (Fin l) (Fin l) F) (z : ℝ) (i : Fin l) :
    1 - kernelSyntheticErasure G z i = (by
      classical
      exact ∑ w : Fin l → Bool, if kernelTailRecovers G i (kernelReceived w) then erasureMass z w else 0) := by
  classical
  rw [kernelSyntheticErasure, ← erasureMass_sum (ι := Fin l) z, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : kernelTailRecovers G i (kernelReceived w) <;> simp [h]

private theorem kernelSyntheticErasure_contact_le {F : Type*} [Field F] {l : ℕ}
    (G : Matrix (Fin l) (Fin l) F) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) (i : Fin l) (k : ℕ)
    (h : ∀ w, kernelTailRecovers G i (kernelReceived w) → k ≤ (kernelReceived w).card) :
    1 - kernelSyntheticErasure G z i ≤ kernelErasureTail (1 - z) l k := by
  classical
  rw [kernelSyntheticErasure_contact, ← kernelReceived_large_probability l k z]
  apply Finset.sum_le_sum
  intro w _
  by_cases hw : kernelTailRecovers G i (kernelReceived w)
  · rw [ite_eq_left hw, ite_eq_left (h w hw)]
  · rw [ite_eq_right hw]
    split_ifs
    · exact erasureMass_nonneg hz w
    · exact le_rfl

/-- Uniform linear endpoint losses, and one branch at each endpoint with
    quadratic gain. The two branches may have different indices. -/
theorem kernelErasurePolarizing_branch_drift {F : Type*} [Field F] {l : ℕ}
    (G : Matrix (Fin l) (Fin l) F) (hG : IsUnit G.det)
    (hNo : ¬ ∃ σ : Equiv.Perm (Fin l), ∀ i j, j < i → G i (σ j) = 0) :
    ∃ iGood iBad : Fin l, ∀ z ∈ Set.Icc (0 : ℝ) 1,
      kernelSyntheticErasure G z iGood ≤ z ^ 2 ∧
      1 - kernelSyntheticErasure G z iBad ≤ (l.choose 2 : ℝ) * (1 - z) ^ 2 ∧
      ∀ i, kernelSyntheticErasure G z i ≤ (l : ℝ) * z ∧
        1 - kernelSyntheticErasure G z i ≤ (l : ℝ) * (1 - z) := by
  classical
  obtain ⟨iGood, d, hd, _, hPower⟩ := kernelErasurePolarizing_has_power_branch G hG hNo
  obtain ⟨iBad, hBad⟩ := kernelErasurePolarizing_has_no_singleton_branch G hG hNo
  refine ⟨iGood, iBad, fun z hz => ⟨?_, ?_, ?_⟩⟩
  · rw [hPower]
    exact pow_le_pow_of_le_one hz.1 hz.2 hd
  · apply (kernelSyntheticErasure_contact_le G hz iBad 2 ?_).trans
      (kernelErasureTail_le_choose_pow (1 - z) ⟨sub_nonneg.mpr hz.2, sub_le_self _ hz.1⟩ l 2)
    intro w hw
    by_contra! hSmall
    have hCase : (kernelReceived w).card = 0 ∨ (kernelReceived w).card = 1 := by omega
    rcases hCase with hZero | hOne
    · rw [Finset.card_eq_zero.mp hZero] at hw
      exact kernelTailRecovers_empty_false G iBad hw
    · obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hOne
      exact hBad j (hj ▸ hw)
  · intro i
    have hErasure : kernelSyntheticErasure G z i ≤ ∑ j, kernelSyntheticErasure G z j :=
      Finset.single_le_sum (fun j _ => (kernelSyntheticErasure_unit G hz j).1) (Finset.mem_univ i)
    rw [kernelSyntheticErasure_sum G hG z] at hErasure
    have hSuccess : 1 - kernelSyntheticErasure G z i ≤ ∑ j : Fin l, (1 - kernelSyntheticErasure G z j) :=
      Finset.single_le_sum (fun j _ => sub_nonneg.mpr (kernelSyntheticErasure_unit G hz j).2)
        (Finset.mem_univ i)
    have hSum : (∑ j : Fin l, (1 - kernelSyntheticErasure G z j)) = (l : ℝ) * (1 - z) := by
      calc
        _ = (l : ℝ) - (l : ℝ) * z := by
          rw [Finset.sum_sub_distrib, kernelSyntheticErasure_sum G hG z]
          simp [nsmul_eq_mul]
        _ = _ := by ring
    exact ⟨hErasure, hSuccess.trans_eq hSum⟩

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
