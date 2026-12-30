import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinStencilVisit

/-! # Exact execution of the three shifted scalar weights -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinStencilVisit

private theorem input_next {s : RegisterState Register} {n j : ℕ} {x : ℚ} (h : Input s n j x) (shift : Fin 3) :
    Input (output s n j shift) n j x := by
  have one : s.bank (.inr (literal 1)) = 1 := by simpa using h.literal_eq 1
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (parameter_preserved s shift n j degree Sum.inl_ne_inr one).trans h.degree_eq
  · exact (parameter_preserved s shift n j column Sum.inl_ne_inr one).trans h.column_eq
  · exact (parameter_preserved s shift n j point Sum.inl_ne_inr one).trans h.point_eq
  · intro i
    exact (parameter_preserved s shift n j (literal i) Sum.inl_ne_inr one).trans (h.literal_eq i)

noncomputable def visitResult (shifts : List (Fin 3)) (s : RegisterState Register) (n j : ℕ) : RegisterState Register :=
  shifts.foldl (fun state shift => output state n j shift) s

def visitWidth (n : ℕ) : ℕ → ℕ → ℕ
  | 0, B => B
  | count + 1, B => visitWidth n count (width n B)

def visitTime (solver : KhachiyanBinarySolver) (n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | count + 1, B => time solver n B + visitTime solver n count (width n B)

structure Visits (solver : KhachiyanBinarySolver) (shifts : List (Fin 3)) (s : RegisterState Register)
    (n j B : ℕ) (x : ℚ) where
  run : (Routine.sequence (routine solver) shifts).Runs (memory solver s) (memory solver (visitResult shifts s n j))
    (visitTime solver n shifts.length B)
  fits : BankFits (visitWidth n shifts.length B) (visitResult shifts s n j)
  exact_weights : ∀ i, (visitResult shifts s n j).bank (.inr (weight i)) =
    if i ∈ shifts then BernsteinHessianFactors.shiftedWeight n j i.val x else s.bank (.inr (weight i))

/-- All shifts share one scalar workspace. Every visit preserves the retained
inputs and every previously stored weight at a different shift. -/
noncomputable def visitsInTime (solver : KhachiyanBinarySolver) (shifts : List (Fin 3)) (s : RegisterState Register)
    {n j B : ℕ} {x : ℚ} (input : Input s n j x) (fits : BankFits B s) : Visits solver shifts s n j B x := by
  induction shifts generalizing s B with
  | nil => exact ⟨Routine.idleInTime _, fits, fun i => by simp [visitResult]⟩
  | cons shift rest ih =>
    let first := inTime solver s shift input fits
    let tail := ih (output s n j shift) (input_next input shift) first.fits
    refine ⟨Routine.followedByInTime _ _ first.run tail.run, tail.fits, ?_⟩
    intro i
    change (visitResult rest (output s n j shift) n j).bank (.inr (weight i)) = _
    rw [tail.exact_weights]
    by_cases already : i ∈ rest
    · simp [already]
    · by_cases same : i = shift
      · subst i
        simpa [already] using first.exact_weight
      · have one : s.bank (.inr (literal 1)) = 1 := by simpa using input.literal_eq 1
        have different : weight i ≠ weight shift := fun h => same (Sum.inr.inj h)
        simpa [already, same] using parameter_preserved s shift n j (weight i) different one

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinStencilVisit
