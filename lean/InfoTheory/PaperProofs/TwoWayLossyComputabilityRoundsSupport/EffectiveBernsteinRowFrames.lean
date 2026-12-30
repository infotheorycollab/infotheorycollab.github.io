import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinRowContinuation

/-! # Exact arithmetic write frames for the rank decoder and row continuation -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.BernsteinRowRegisters

open RationalRegisters

variable {R : Type} [DecidableEq R] [Fintype R]

def decoderWriteCells : List Cell :=
  [.offset, .dividend, .divisor, .tag, .directionRank, .leftOffset, .rightOffset, .quotient, .remainder]

def decoderWrites (L : DecoderLayout R) : List R :=
  decoderWriteCells.map L.row ++ BernsteinIndexExecution.resetFields.map L.euclidean

/-- Division and both direction guards leave every register outside their destinations alone. -/
theorem decoder_preserves_unwritten {L : DecoderLayout R} {s : RegisterState R}
    {ordinal columns leftCount rightCount B H : ℕ}
    (h : LoadedRow L s ordinal columns leftCount rightCount B H) {r : R} (hr : r ∉ decoderWrites L) :
    (decoderResult L s H).bank r = s.bank r := by
  have other (c : Cell) (hc : c ∈ decoderWriteCells) : r ≠ L.row c :=
    fun he => hr (List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, he.symm⟩))
  have hsetup := setup_preserves L.row s r (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨other .offset (by decide), other .dividend (by decide), other .divisor (by decide),
      other .tag (by decide), other .directionRank (by decide)⟩)
  have hi := BernsteinIndexExecution.result_preserves h.euclidean r
    (fun f hf he => hr (List.mem_append_right _ (List.mem_map.mpr ⟨f, hf, he.symm⟩)))
    (by simpa only [BernsteinIndexExecution.quotient, L.quotient_eq] using other .quotient (by decide))
    (by simpa only [BernsteinIndexExecution.remainder, L.remainder_eq] using other .remainder (by decide))
  have hfinish := finish_preserves L.row (BernsteinIndexExecution.result L.euclidean (setup L.row s) H) r (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨other .leftOffset (by decide), other .rightOffset (by decide),
      other .tag (by decide), other .directionRank (by decide)⟩)
  exact hfinish.trans (hi.trans hsetup)

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.BernsteinRowRegisters

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.BernsteinRowContinuation

open RationalRegisters

variable {k l : ℕ} {R : Type}

def Layout.writes (L : Layout k l R) : List R :=
  BernsteinRowRegisters.decoderWrites L.rank ++
    ([.plain, .left, .right] : List GuardCell).map L.routing ++
    (BernsteinUnrankExecution.writes ((k - 1) + (l - 1))).map L.simplex ++
    (BernsteinUnrankExecution.writes (Side.left.dimension k l)).map (L.direction .left) ++
    (BernsteinUnrankExecution.writes (Side.right.dimension k l)).map (L.direction .right) ++
    BernsteinRowValidity.writtenCells.map L.validity

variable [DecidableEq R] [Fintype R]

/-- Preserve a shared register outside the union of the four branch write
sets, including read-only registers that alias a local program address. -/
theorem result_preserves_unwritten {L : Layout k l R} {s : RegisterState R} {n N J ordinal B H K : ℕ}
    (h : Loaded L s n N J ordinal B H K) {r : R} (hr : r ∉ L.writes) : (result L s H K).bank r = s.bank r := by
  have hRank : r ∉ BernsteinRowRegisters.decoderWrites L.rank := fun hm => hr (by simp [Layout.writes, hm])
  have hRoute : r ∉ Set.range L.routing := by
    rintro ⟨cell, he⟩
    apply hr
    cases cell <;> simp [Layout.writes, ← he]
  have hSimplex : r ∉ (BernsteinUnrankExecution.writes ((k - 1) + (l - 1))).map L.simplex :=
    fun hm => hr (by simp [Layout.writes, hm])
  have hDirection (side : Side) : r ∉ (BernsteinUnrankExecution.writes (side.dimension k l)).map (L.direction side) := by
    cases side <;> exact fun hm => hr (by simp [Layout.writes, hm])
  have hValidation : r ∉ BernsteinRowValidity.writtenCells.map L.validity :=
    fun hm => hr (by simp [Layout.writes, hm])
  let p := prepared L s H
  let t := simplexStage L p K
  have hPrep : p.bank r = s.bank r :=
    (routed_preserves L _ r hRoute).trans (BernsteinRowRegisters.decoder_preserves_unwritten h.rank hRank)
  have hSimplexKeep : t.bank r = p.bank r := by
    dsimp only [t, simplexStage]
    split
    · exact BernsteinUnrankExecution.result_preserves_unwritten (simplex_loaded h) r hSimplex
    · rfl
  have hBody (m : Mode) : (bodyResult L t K m).bank r = t.bank r := by
    have keepDirection (side : Side) : (directionStage L side t K).bank r = t.bank r :=
      BernsteinUnrankExecution.result_preserves_unwritten (direction_loaded h side) r (hDirection side)
    cases m
    · apply BernsteinRowValidity.result_other
      intro i hi he
      simp only [boxCode, List.mem_singleton] at hi
      subst i
      exact hValidation (List.mem_map.mpr ⟨.verdict, by decide, he.symm⟩)
    · exact BernsteinRowValidity.result_preserves (L.validation none) t false r hValidation
    · exact (BernsteinRowValidity.result_preserves (L.validation (some .left)) _ true r hValidation).trans (keepDirection .left)
    · exact (BernsteinRowValidity.result_preserves (L.validation (some .right)) _ true r hValidation).trans (keepDirection .right)
  rw [result_active h]
  exact (hBody _).trans (hSimplexKeep.trans hPrep)

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.BernsteinRowContinuation
