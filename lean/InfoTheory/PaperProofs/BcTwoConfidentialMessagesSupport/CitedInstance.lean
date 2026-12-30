import InfoTheory.PaperProofs.BcTwoConfidentialMessagesSupport.Capacity

/-! A proved instance of the cited achievability theorem: receiver 1 sees the input bit and
receiver 2 sees nothing. One confidential bit per use is achievable, so the instance is not vacuous. -/

noncomputable section
namespace InfoTheory.PaperProofs.BcTwoConfidentialMessages
open InfoTheory InfoTheory.Bridge

/-- Receiver 1 sees the input bit; receiver 2 sees a constant. -/
def bitBC : BroadcastChannel Bool Bool Unit where
  trans := fun x y => if y.1 = x then 1 else 0
  nonneg := fun x y => by split_ifs <;> norm_num
  sum_one := fun x => by rw [Fintype.sum_prod_type]; cases x <;> simp

/-- Send the message bit uncoded. -/
def bitCode : Code (Fin 1 → Bool) (Fin 1 → Bool) (Fin 1 → Unit) 2 1 where
  enc :=
    { trans := fun m x => if x 0 = decide (m.1 = 1) then 1 else 0
      nonneg := fun m x => by split_ifs <;> norm_num
      sum_one := fun m => by
        rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp]
        simp }
  dec₁ := fun y => if y 0 then 1 else 0
  dec₂ := fun _ => 0

lemma bitCode_law (a : Fin 2) (b : Fin 1) (y : Fin 1 → Bool) (z : Fin 1 → Unit)
    (h : bitCode.dec₁ y ≠ a) :
    (codeLaw (blockBC bitBC 1) two_pos one_pos bitCode).pmf ((a, b), (y, z)) = 0 := by
  simp only [codeLaw, mul_eq_zero]
  right
  refine Finset.sum_eq_zero fun x _ => ?_
  simp only [bitCode, blockBC, bitBC, Finset.univ_unique, Finset.prod_singleton, Fin.default_eq_zero]
  by_cases c : x 0 = decide (a = 1)
  · by_cases d : y 0 = x 0
    · exfalso; apply h
      rw [c] at d
      simp only [bitCode, d]
      fin_cases a <;> simp
    · simp [d]
  · simp [c]

lemma bit_err₁ : errProb₁ (blockBC bitBC 1) two_pos one_pos bitCode = 0 := by
  classical
  unfold errProb₁ estErrorProb
  refine Finset.sum_eq_zero fun ab _ => ?_
  split_ifs with h
  · simp only [ProbDist.map]
    refine Finset.sum_eq_zero fun t _ => ?_
    split_ifs with e
    · obtain ⟨⟨a, b⟩, y, z⟩ := t
      subst e
      exact bitCode_law a b y z h
    · rfl
  · rfl

lemma bit_err₂ : errProb₂ (blockBC bitBC 1) two_pos one_pos bitCode = 0 := by
  classical
  unfold errProb₂ estErrorProb
  refine Finset.sum_eq_zero fun ab _ => ?_
  rw [if_neg]
  simp only [ne_eq, not_not]
  exact Subsingleton.elim _ _

/-- **The cited theorem holds for this channel**, with rates up to one bit per use. -/
theorem lmsyInnerBound_instance : (∀ R ∈ lmsyInner bitBC, R ∈ secrecyCapacity bitBC) ∧
    Achievable bitBC (1, 0) := by
  have key : ∀ R : ℝ × ℝ, 0 ≤ R.1 → R.1 ≤ 1 → R.2 = 0 → Achievable bitBC R := by
    intro R h1 h2 h3
    refine ⟨h1, h3.ge, fun ε hε => ⟨1, one_pos, 2, 1, two_pos, one_pos, bitCode, ?_⟩⟩
    have k1 : (2 : ℝ) ^ (((1 : ℕ) : ℝ) * R.1) ≤ ((2 : ℕ) : ℝ) := by
      calc (2 : ℝ) ^ (((1 : ℕ) : ℝ) * R.1) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two (by simpa using h2)
        _ = ((2 : ℕ) : ℝ) := by norm_num
    have k2 : (2 : ℝ) ^ (((1 : ℕ) : ℝ) * R.2) ≤ ((1 : ℕ) : ℝ) := by rw [h3]; norm_num
    obtain ⟨e1, e2⟩ := equiv_of_leak (blockBC bitBC 1) two_pos one_pos bitCode k1 k2
    have l1 : leak₁ (blockBC bitBC 1) two_pos one_pos bitCode ≤ 0 := by
      have e : leak₁ (blockBC bitBC 1) two_pos one_pos bitCode = _ :=
        minf_eq (codeLaw (blockBC bitBC 1) two_pos one_pos bitCode) (fun t => t.1.1) (fun t => t.2.2)
      have a := Hf_le (codeLaw (blockBC bitBC 1) two_pos one_pos bitCode)
        (fun t => (t.1.1, t.2.2)) (fun p => p.1)
      have b : Hf (codeLaw (blockBC bitBC 1) two_pos one_pos bitCode) (fun t => t.2.2) ≤ 0 := by
        have := shannonEntropy_le_log2_card
          ((codeLaw (blockBC bitBC 1) two_pos one_pos bitCode).map fun t => t.2.2)
        simpa [Hf, log2] using this
      rw [e]; linarith
    have l2 : leak₂ (blockBC bitBC 1) two_pos one_pos bitCode ≤ 0 := by
      have e : leak₂ (blockBC bitBC 1) two_pos one_pos bitCode = _ :=
        minf_eq (codeLaw (blockBC bitBC 1) two_pos one_pos bitCode) (fun t => t.1.2) (fun t => t.2.1)
      have a := Hf_le (codeLaw (blockBC bitBC 1) two_pos one_pos bitCode)
        (fun t => (t.1.2, t.2.1)) (fun p => p.2)
      have b : Hf (codeLaw (blockBC bitBC 1) two_pos one_pos bitCode) (fun t => t.1.2) ≤ 0 := by
        rw [Hf_msg2]; simp [log2]
      rw [e]; linarith
    have ε0 : (0 : ℝ) ≤ ((1 : ℕ) : ℝ) * ε := by simpa using hε.le
    exact ⟨k1, k2, bit_err₁.trans_le hε.le, bit_err₂.trans_le hε.le, (e1.trans l1).trans ε0,
      (e2.trans l2).trans ε0⟩
  refine ⟨fun R hR => ?_, key (1, 0) (by norm_num) (by norm_num) rfl⟩
  obtain ⟨h1, h2, U, V₁, V₂, _, _, _, P, _, h3, h4⟩ := hR
  have a1 : iV1Y1 P bitBC ≤ _ := cmi_le _ _ _ _
  have a2 : iV2Y2 P bitBC ≤ _ := cmi_le _ _ _ _
  have b1 : 0 ≤ iV1V2 P bitBC := cmi_nonneg _ _ _ _
  have b2 : 0 ≤ iV1Y2c P bitBC := cmi_nonneg _ _ _ _
  have b3 : 0 ≤ iV2Y1c P bitBC := cmi_nonneg _ _ _ _
  have c1 : log2 (Fintype.card Bool) = 1 := by
    unfold log2; rw [Fintype.card_bool, Nat.cast_ofNat]
    exact div_self (Real.log_pos one_lt_two).ne'
  have c2 : log2 (Fintype.card Unit) = 0 := by simp [log2]
  rw [c1] at a1; rw [c2] at a2
  exact subset_closure (key R h1 (by linarith) (le_antisymm (by linarith) h2))

end InfoTheory.PaperProofs.BcTwoConfidentialMessages
