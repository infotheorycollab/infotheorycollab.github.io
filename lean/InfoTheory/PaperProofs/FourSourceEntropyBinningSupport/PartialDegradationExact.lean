import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.DegradedPart2c

/-! # Exact support maxima and sign orthants for partial degradation -/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Problems.FourSourceEntropyCharacterization

noncomputable section

namespace InfoTheory.PaperProofs.FourSourceEntropyBinning

/-- Attainment by a bounded nested chain identifies the maximum over the whole chain region. -/
theorem Rm_support_isGreatest_of_attained {k : ℕ} {X : Type} {Y : Fin k → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin k, Y j))) (w : Fin (k + 1) → ℝ) {m B : ℕ}
    (hAttained : ∃ v ∈ RmBounded P m B, dot w v = kSourceSupport P w) :
    IsGreatest (dot w '' Rm P m) (kSourceSupport P w) := by
  obtain ⟨v, ⟨C, c, _, hFeasible, rfl⟩, hValue⟩ := hAttained
  refine ⟨⟨_, ⟨C, c, hFeasible, rfl⟩, hValue⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact dot_le_kSourceSupport P w (Rm_subset_kSourceRegion P m hx)

section
variable {X : Type} {Y : Fin 3 → Type}
variable [Fintype X] [DecidableEq X] [∀ j, Fintype (Y j)]

local notation "cap" => (Fintype.card X + 1) ^ 2

private lemma cap_pos : 1 ≤ cap := by
  exact Nat.succ_le_of_lt (pow_pos (Nat.succ_pos (Fintype.card X)) _)

/-- The two sign-uniform output cases have bounded-chain attainment for arbitrary sources. -/
theorem commonSignOutput_attains (P : ProbDist (X × (∀ j : Fin 3, Y j))) (w : Fin 4 → ℝ)
    (hw : (∀ j : Fin 3, 0 ≤ w j.succ) ∨ (∀ j : Fin 3, w j.succ ≤ 0)) :
    ∃ v ∈ RmBounded P 2 cap, dot w v = kSourceSupport P w := by
  classical
  rcases hw with hp | hn
  · obtain ⟨v₀, _, h0, hX, hVal⟩ := (kSourceSupport_nonneg_out P).2 w hp
    let c : Fin 4 → ℝ := Fin.cases (sourceHX P) (fun j => sourceHY P j)
    have hc := const_encoder_mem_RmBounded P cap
    have hc2 : c ∈ RmBounded P 2 cap := RmBounded_mono_stages P (by omega) cap_pos hc
    refine ⟨binningClamp P v₀ c, binningClamp_mem_RmBounded P hc2 h0 hX, ?_⟩
    rw [hVal]
    simp only [c, dot, binningClamp, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ]
  · obtain ⟨U, hU, Q, hCard, hScore⟩ := (nonpositiveOutput_support_envelope P w hn).2.2
    letI : Fintype U := hU
    haveI : Nonempty U := probDist_nonempty (Q (Classical.choice (probDist_nonempty P.fst)))
    have hcap : Fintype.card X + 1 ≤ cap := by nlinarith
    have hR1 := singleAuxPoint_mem_RmBounded1 P Q (hCard.trans hcap)
    exact ⟨_, RmBounded_mono_stages P (by omega) cap_pos hR1, hScore⟩

/-- The attained support maximum over two-stage chains in the classes of Theorem 5(b). -/
theorem partially_degraded_support_exact (P : ProbDist (X × (∀ j : Fin 3, Y j)))
    (D23 : Channel (Y 1) (Y 2)) (h23 : sourceChannel P 2 = compChannel (sourceChannel P 1) D23)
    (w : Fin 4 → ℝ)
    (hSolved :
      (0 ≤ w 1 ∧ w 2 ≤ 0 ∧ w 3 ≤ 0) ∨
      (w 1 ≤ 0 ∧ 0 ≤ w 2 ∧ w 3 ≤ 0) ∨
      (w 1 ≤ 0 ∧ 0 ≤ w 2 ∧ 0 ≤ w 3 ∧ (-w 2 ≤ w 0 ∨ w 0 ≤ -(w 2 + w 3))) ∨
      ((∀ j : Fin 3, 0 ≤ w j.succ) ∨ (∀ j : Fin 3, w j.succ ≤ 0))) :
    IsGreatest (dot w '' Rm P 2) (kSourceSupport P w) := by
  apply Rm_support_isGreatest_of_attained (B := cap) P w
  rcases hSolved with hI | hI' | hII' | hSigns
  · exact partially_degraded_classI P D23 h23 w hI.1 hI.2.1 hI.2.2
  · exact partially_degraded_classI_prime P (degraded_eq_implies_lessNoisy _ _ D23 h23)
      w hI'.1 hI'.2.1 hI'.2.2
  · obtain ⟨v, hv, hScore⟩ :=
      partially_degraded_classII_prime P D23 h23 w hII'.1 hII'.2.1 hII'.2.2.1 hII'.2.2.2
    have hcap : Fintype.card X + 1 ≤ cap := by nlinarith
    exact ⟨v, RmBounded_mono_stages P (by omega) cap_pos (RmBounded_mono_cap P hcap hv), hScore⟩
  · exact commonSignOutput_attains P w hSigns

/-- The Class I' maximum already holds under the weaker less-noisy order. -/
theorem lessNoisy_classI_prime_support_exact (P : ProbDist (X × (∀ j : Fin 3, Y j)))
    (hln : LessNoisy (sourceChannel P 1) (sourceChannel P 2))
    (w : Fin 4 → ℝ) (h1 : w 1 ≤ 0) (h2 : 0 ≤ w 2) (h3 : w 3 ≤ 0) :
    IsGreatest (dot w '' Rm P 2) (classIPrimeEnvelope P w) := by
  obtain ⟨hValue, hAttain⟩ := partially_degraded_classI_prime_envelope P hln w h1 h2 h3
  rw [← hValue]
  exact Rm_support_isGreatest_of_attained P w hAttain

end

/-- A sign vector, with `true` for positive, belongs to a whole solved strict orthant
    when all weight vectors with those signs satisfy one of the hypotheses of Theorem 5(b). -/
def partiallyDegradedSolvedSign (s : Fin 4 → Bool) : Bool :=
  match s 1, s 2, s 3 with
  | true, true, true | false, false, false | true, false, false | false, true, false => true
  | false, true, true => s 0
  | _, _, _ => false

theorem partially_degraded_whole_orthant_support {X : Type} {Y : Fin 3 → Type}
    [Fintype X] [DecidableEq X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin 3, Y j))) (D23 : Channel (Y 1) (Y 2))
    (h23 : sourceChannel P 2 = compChannel (sourceChannel P 1) D23)
    (w : Fin 4 → ℝ)
    (hSolved : partiallyDegradedSolvedSign (fun j => decide (0 < w j)) = true) :
    IsGreatest (dot w '' Rm P 2) (kSourceSupport P w) := by
  apply partially_degraded_support_exact P D23 h23 w
  by_cases h1 : 0 < w 1 <;> by_cases h2 : 0 < w 2 <;> by_cases h3 : 0 < w 3
  · right; right; right; left
    intro j
    fin_cases j
    · exact h1.le
    · exact h2.le
    · exact h3.le
  · simp [partiallyDegradedSolvedSign, h1, h2, h3] at hSolved
  · simp [partiallyDegradedSolvedSign, h1, h2, h3] at hSolved
  · exact Or.inl ⟨h1.le, le_of_not_gt h2, le_of_not_gt h3⟩
  · simp [partiallyDegradedSolvedSign, h1, h2, h3] at hSolved
    right; right; left
    exact ⟨le_of_not_gt h1, h2.le, h3.le, Or.inl (by linarith)⟩
  · exact Or.inr (Or.inl ⟨le_of_not_gt h1, h2.le, le_of_not_gt h3⟩)
  · simp [partiallyDegradedSolvedSign, h1, h2, h3] at hSolved
  · right; right; right; right
    intro j
    fin_cases j
    · exact le_of_not_gt h1
    · exact le_of_not_gt h2
    · exact le_of_not_gt h3

/-- Exactly nine of the sixteen strict orthants are covered in full by these cases. -/
theorem partially_degraded_orthant_count :
    (Finset.univ.filter (fun s => partiallyDegradedSolvedSign s = true)).card = 9 ∧
      Fintype.card (Fin 4 → Bool) = 16 := by
  decide

end InfoTheory.PaperProofs.FourSourceEntropyBinning
