import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRateReducerLP

/-! # Exact reducer-fold identity and additional binary LP solver budget -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RateReducerVisit

def fromReply (K CP : ℚ) (D : ℚ × ℚ) (previous : Option ℚ) (reply : RationalDualReply) :
    RateReducerVisit :=
  ⟨K, CP, D, reply.1, reply.2, previous⟩

/-- The calls are sequential. Each canonical reply is the previous score field
of the next call. The first call starts with no previous score. -/
def solveFold (solver : KhachiyanBinarySolver) (K CP : ℚ) (D : ℚ × ℚ) :
    List RationalDualReply → Option ℚ → Option ℚ
  | [], previous => previous
  | reply :: more, previous =>
    let v := fromReply K CP D previous reply
    solveFold solver K CP D more (some (solver.solve v.program))

theorem solveFold_some (solver : KhachiyanBinarySolver) (K CP : ℚ) (D : ℚ × ℚ)
    (replies : List RationalDualReply) (acc : RationalPostResult) :
    solveFold solver K CP D replies (some acc.value) =
      some (rationalDualOutputFold K CP D replies acc).value := by
  induction replies generalizing acc with
  | nil => rfl
  | cons reply more ih =>
    rw [solveFold, solve_program]
    let candidate := rationalDualCandidate K CP D reply
    let maximum : RationalPostStep := ⟨.maximum, acc.value, candidate.value⟩
    change solveFold solver K CP D more (some (max candidate.value acc.value)) =
      some (rationalDualOutputFold K CP D more
        ⟨maximum.value, maximum :: (candidate.steps ++ acc.steps)⟩).value
    rw [max_comm candidate.value acc.value]
    exact ih ⟨maximum.value, maximum :: (candidate.steps ++ acc.steps)⟩

/-- The zero-penalty seed followed by the remaining replies gives exactly the
existing rational postprocessing. -/
theorem solveFold_seeded (solver : KhachiyanBinarySolver) (K CP : ℚ) (D : ℚ × ℚ)
    (zeroReply : ℚ) (replies : List RationalDualReply) :
    solveFold solver K CP D (((0, 0), zeroReply) :: replies) none =
      some (rationalDualOutputFold K CP D replies
        (rationalDualCandidate K CP D ((0, 0), zeroReply))).value := by
  rw [solveFold, solve_program]
  exact solveFold_some solver K CP D replies _

/-- The new score has a uniform height bound before it is compared with the
previous maximum. -/
theorem score_height {v : RateReducerVisit} {H : ℕ}
    (hK : BernsteinRatHeight v.multiplier H) (hCP : BernsteinRatHeight v.cutSet H)
    (hD₁ : BernsteinRatHeight v.targets.1 H) (hD₂ : BernsteinRatHeight v.targets.2 H)
    (hPenalty₁ : BernsteinRatHeight v.penalties.1 H) (hPenalty₂ : BernsteinRatHeight v.penalties.2 H)
    (hReply : BernsteinRatHeight v.reply H) :
    BernsteinRatHeight v.score (7 * H + 3) := by
  rw [score, rationalDualCandidate_value]
  have hs := (hCP.sub (hK.mul hReply)).sub ((hPenalty₁.mul hD₁).add (hPenalty₂.mul hD₂))
  exact hs.mono (by omega)

theorem update_height {v : RateReducerVisit} {H : ℕ}
    (hScore : BernsteinRatHeight v.score H)
    (hPrevious : ∀ q ∈ v.previous, BernsteinRatHeight q H) :
    BernsteinRatHeight v.update H := by
  cases h : v.previous with
  | none => simpa [update, h] using hScore
  | some q =>
    have hq := hPrevious q (by simp [h])
    simp only [update, h, Option.elim]
    rcases le_total v.score q with hle | hle
    · rwa [max_eq_right hle]
    · rwa [max_eq_left hle]

private theorem field_height {v : RateReducerVisit} {H : ℕ}
    (hK : BernsteinRatHeight v.multiplier H) (hCP : BernsteinRatHeight v.cutSet H)
    (hD₁ : BernsteinRatHeight v.targets.1 H) (hD₂ : BernsteinRatHeight v.targets.2 H)
    (hPenalty₁ : BernsteinRatHeight v.penalties.1 H) (hPenalty₂ : BernsteinRatHeight v.penalties.2 H)
    (hReply : BernsteinRatHeight v.reply H)
    (hPrevious : ∀ q ∈ v.previous, BernsteinRatHeight q (7 * H + 3)) (s : RateVisitField) :
    BernsteinRatHeight (v.field s) (7 * H + 3) := by
  cases s with
  | multiplier => exact hK.mono (by omega)
  | cutSet => exact hCP.mono (by omega)
  | targetOne => exact hD₁.mono (by omega)
  | targetTwo => exact hD₂.mono (by omega)
  | penaltyOne => exact hPenalty₁.mono (by omega)
  | penaltyTwo => exact hPenalty₂.mono (by omega)
  | reply => exact hReply.mono (by omega)
  | previous =>
    cases h : v.previous with
    | none =>
      simp only [field, h, Option.getD_none]
      exact (show BernsteinRatHeight (0 : ℚ) 0 by simp [BernsteinRatHeight]).mono (Nat.zero_le _)
    | some q => simpa only [field, h, Option.getD_some] using hPrevious q (by simp [h])

/-- The existing field widths and previous exact maximum bound the additional
solver's request width throughout the reduction. -/
theorem fold_field_width {v : RateReducerVisit} {H : ℕ}
    (hK : BernsteinRatHeight v.multiplier H) (hCP : BernsteinRatHeight v.cutSet H)
    (hD₁ : BernsteinRatHeight v.targets.1 H) (hD₂ : BernsteinRatHeight v.targets.2 H)
    (hPenalty₁ : BernsteinRatHeight v.penalties.1 H) (hPenalty₂ : BernsteinRatHeight v.penalties.2 H)
    (hReply : BernsteinRatHeight v.reply H)
    (hPrevious : ∀ q ∈ v.previous, BernsteinRatHeight q (7 * H + 3)) (s : RateVisitField) :
    (encodeRational (v.field s)).length ≤ 4 * (7 * H + 3) + 7 := by
  rw [encodeRational_length]
  exact (field_height hK hCP hD₁ hD₂ hPenalty₁ hPenalty₂ hReply hPrevious s).bitLength_le

def solveFoldSteps (solver : KhachiyanBinarySolver) (K CP : ℚ) (D : ℚ × ℚ) :
    List RationalDualReply → Option ℚ → ℕ
  | [], _ => 0
  | reply :: more, previous =>
    let v := fromReply K CP D previous reply
    solver.prefactor * (v.program.maxBitLength + 13) ^ solver.degree +
      solveFoldSteps solver K CP D more (some (solver.solve v.program))

/-- The additional calls to the binary solver have polynomial cost in the field
width and the number of framed replies. -/
theorem solveFold_budget (solver : KhachiyanBinarySolver) {K CP : ℚ} {D : ℚ × ℚ} {H : ℕ}
    (replies : List RationalDualReply) (previous : Option ℚ)
    (hK : BernsteinRatHeight K H) (hCP : BernsteinRatHeight CP H)
    (hD₁ : BernsteinRatHeight D.1 H) (hD₂ : BernsteinRatHeight D.2 H)
    (hReply : ∀ r ∈ replies, BernsteinRatHeight r.1.1 H ∧ BernsteinRatHeight r.1.2 H ∧
      BernsteinRatHeight r.2 H) (hPrevious : ∀ q ∈ previous, BernsteinRatHeight q (7 * H + 3)) :
    (∀ q ∈ solveFold solver K CP D replies previous, BernsteinRatHeight q (7 * H + 3)) ∧
      solveFoldSteps solver K CP D replies previous ≤
        replies.length * (solver.prefactor * (4 * (7 * H + 3) + 20) ^ solver.degree) := by
  induction replies generalizing previous with
  | nil =>
    constructor
    · exact hPrevious
    · simp [solveFoldSteps]
  | cons reply more ih =>
    let v := fromReply K CP D previous reply
    obtain ⟨hPenalty₁, hPenalty₂, hopt⟩ := hReply reply List.mem_cons_self
    have hScore := score_height (v := v) hK hCP hD₁ hD₂ hPenalty₁ hPenalty₂ hopt
    have hUpdate := update_height hScore hPrevious
    have hNext : ∀ q ∈ some (solver.solve v.program), BernsteinRatHeight q (7 * H + 3) := by
      rw [v.solve_program solver]
      simpa using hUpdate
    have width := v.program_width (4 * (7 * H + 3) + 7) (by omega)
      (fold_field_width (v := v) hK hCP hD₁ hD₂ hPenalty₁ hPenalty₂ hopt hPrevious)
    have stepBound := Nat.mul_le_mul_left solver.prefactor
      (Nat.pow_le_pow_left (show v.program.maxBitLength + 13 ≤ 4 * (7 * H + 3) + 20 by omega)
        solver.degree)
    obtain ⟨hFinal, hMore⟩ := ih _ (fun r hr => hReply r (List.mem_cons_of_mem _ hr)) hNext
    refine ⟨hFinal, ?_⟩
    exact (Nat.add_le_add stepBound hMore).trans_eq (by simp [Nat.add_mul, Nat.add_comm])

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RateReducerVisit
