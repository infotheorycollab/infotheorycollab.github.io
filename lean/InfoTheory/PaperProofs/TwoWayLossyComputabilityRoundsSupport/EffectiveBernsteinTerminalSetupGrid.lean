import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinTerminalSetupExecution
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinAcceptedRow

/-! # Supply exact terminal reward inputs from a decoded, reset-ready grid bank -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinTerminalSetup

open BernsteinTerminal
open ReducerEntropyLayout (constant sum localAt cutSetQueries)
open ReducerEntropyMassVisit (RoundField)
open scoped BigOperators

variable {k l : ℕ} {R : Type}
variable {p : Probability (k := k) (l := l)} {dx : Distortions k} {dy : Distortions l}
variable {penalty : ℚ × ℚ} {ε : ℚ} {N Q : ℕ}

abbrev grid (e : Bank k l ↪ R) : GridLayout k l R := gridLayout (majorant e)

private noncomputable def likelihoodState (e : Bank k l ↪ R) (s : RegisterState R) (ix : Fin k) (iy : Fin l) :
    RegisterState R :=
  BernsteinLikelihoodExecution.result (grid e).likelihoodFields
    (Nat.zero_lt_of_lt ix.isLt) (Nat.zero_lt_of_lt iy.isLt) s

private theorem terminalOutsideLikelihood (e : Bank k l ↪ R) (r : BernsteinTerminal.Register k l)
    (h : ∀ z, r ≠ likelihood z) (f : BernsteinLikelihoodExecution.Field k l) :
    majorant e (terminalSlot r) ≠ (grid e).likelihoodFields f := by
  rcases f with ((i | (z | z)) | (i | side))
  · intro eq; have bad := e.injective eq; cases bad
  · intro eq; have bad := e.injective eq; cases bad
  · intro eq
    exact h z (Sum.inl.inj (Sum.inr.inj (Sum.inl.inj (e.injective eq))))
  · intro eq; have bad := e.injective eq; cases bad
  · cases side <;> intro eq <;> have bad := e.injective eq <;> cases bad

private theorem coreOutsideLikelihood (e : Bank k l ↪ R) (r : BernsteinFieldBank.Register k l)
    (gridWord : r ≠ .persistent .grid) (oneWord : r ≠ .persistent .one)
    (digits : ∀ i, r ≠ .simplexDigit i) (f : BernsteinLikelihoodExecution.Field k l) :
    getCore e r ≠ (grid e).likelihoodFields f := by
  rcases f with ((i | (z | z)) | (i | side))
  · intro eq; have bad := e.injective eq; cases bad
  · intro eq; have bad := e.injective eq; cases bad
  · intro eq; have bad := e.injective eq; cases bad
  · exact fun eq => digits i (Sum.inl.inj (Sum.inl.inj (e.injective eq)))
  · cases side
    · exact fun eq => gridWord (Sum.inl.inj (Sum.inl.inj (e.injective eq)))
    · exact fun eq => oneWord (Sum.inl.inj (Sum.inl.inj (e.injective eq)))

private theorem terminalAfterLikelihood (e : Bank k l ↪ R) (s : RegisterState R) (ix : Fin k) (iy : Fin l)
    (r : BernsteinTerminal.Register k l) (h : ∀ z, r ≠ likelihood z) :
    (read (grid e).rightHandSide.totals (likelihoodState e s ix iy)).bank r =
      s.bank (majorant e (terminalSlot r)) :=
  BernsteinLikelihoodExecution.result_preservesOutside _ _ _ _
    (majorant e (terminalSlot r)) (terminalOutsideLikelihood e r h)

private theorem coreAfterTotals (e : Bank k l ↪ R) (s : RegisterState R) (ix : Fin k) (iy : Fin l)
    (H bits : ℕ) (r : BernsteinFieldBank.Register k l)
    (gridWord : r ≠ .persistent .grid) (oneWord : r ≠ .persistent .one) (digits : ∀ i, r ≠ .simplexDigit i) :
    (totalsOnBank (grid e).rightHandSide (likelihoodState e s ix iy) ix iy H bits).bank (getCore e r) =
      s.bank (getCore e r) := by
  have hTotal : (totalsOnBank (grid e).rightHandSide (likelihoodState e s ix iy) ix iy H bits).bank
      (getCore e r) = (likelihoodState e s ix iy).bank (getCore e r) := by
    apply installed_other
    rintro ⟨z, eq⟩
    have bad := e.injective eq
    cases bad
  exact hTotal.trans (BernsteinLikelihoodExecution.result_preservesOutside _ _ _ _
    (getCore e r) (coreOutsideLikelihood e r gridWord oneWord digits))

private theorem massBounds (p : Probability (k := k) (l := l)) (m : BernsteinSimplexNumerators k l N)
    (hk : 1 ≤ k) (hl : 1 ≤ l) (hN : 0 < N) (hP : ∀ z, 0 ≤ p z) (hSum : ∑ z, p z = 1)
    (hPHeight : ∀ z, BernsteinRatHeight (p z) Q) :
    let w := rationalAffineLikelihood p (bernsteinSimplexPoint m)
    ∀ q, BernsteinRatHeight (BernsteinTerminalEntropy.mass w q) (massHeight k l Q N) ∧
      0 ≤ BernsteinTerminalEntropy.mass w q ∧ BernsteinTerminalEntropy.mass w q ≤ 1 := by
  have hNHeight : N ≤ 2 ^ N := Nat.lt_two_pow_self.le
  have affine := simplexGrid_subset (bernsteinSimplexPoint_mem hN m)
  have h := BernsteinTerminalEntropy.affine_mass_bounds hk hl p hP hSum hPHeight m hNHeight affine
  dsimp only
  intro q
  have eq : Q + (k + 1) * (2 * N + 1) + (l + 1) * (2 * N + 1) =
      Q + (k + l + 2) * (2 * N + 1) := by ring
  obtain ⟨height, low, high⟩ := h q
  rw [eq] at height
  exact ⟨height.mono (by unfold massHeight; omega), low, high⟩

private theorem settings (e : Bank k l ↪ R) (s : RegisterState R) (ix : Fin k) (iy : Fin l)
    (ready : Ready e s p dx dy penalty ε N Q)
    (reset : ∀ r ∈ majorantScratch (majorant e), s.bank r = 0)
    (w : Fin k → Fin l → ℚ)
    (table : ∀ i j, (likelihoodState e s ix iy).bank ((grid e).rightHandSide.totals (likelihood (i, j))) = w i j) :
    BernsteinTerminal.Inputs (read (grid e).rightHandSide.totals (likelihoodState e s ix iy)) w dx dy
      (massHeight k l Q N) (binaryPrecision (ε / 64)) := by
  have keep (r : BernsteinTerminal.Register k l) (h : ∀ z, r ≠ likelihood z) :=
    terminalAfterLikelihood e s ix iy r h
  have const (j : Fin 6) := keep (entropy (constant j)) (by intro z eq; cases eq)
  have sums (j : Fin 3) := keep (entropy (sum j)) (by intro z eq; cases eq)
  have locals (q : ReducerEntropyQueries.Query k l) (f : RoundField) :=
    keep (entropy (localAt q (.inr (.inl f)))) (by intro z eq; cases eq)
  have left (i j : Fin k) := keep (distortionLeft (i, j)) (by intro z eq; cases eq)
  have right (i j : Fin l) := keep (distortionRight (i, j)) (by intro z eq; cases eq)
  have leftZero : s.bank (majorant e (terminalSlot lossLeft)) = 0 :=
    reset _ ((mem_majorantScratch (majorant e) _).mpr ⟨.inl lossLeft, rfl, rfl⟩)
  have rightZero : s.bank (majorant e (terminalSlot lossRight)) = 0 :=
    reset _ ((mem_majorantScratch (majorant e) _).mpr ⟨.inl lossRight, rfl, rfl⟩)
  refine ⟨⟨fun z => table z.1 z.2, (const 0).trans ready.zero, (const 1).trans ready.one,
    (const 2).trans ready.two, (const 3).trans ready.scale, (const 4).trans ready.terms,
    (const 5).trans ready.logWidth⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun j => (sums j).trans (reset _ (entropySum_in_majorantScratch (majorant e) j))
  · exact fun q _ f => (locals q f).trans (reset _ (entropyQuery_in_majorantScratch (majorant e) q (.inr (.inl f))))
  · exact fun i j => (left i j).trans (ready.source.left i j)
  · exact fun i j => (right i j).trans (ready.source.right i j)
  · exact (keep lossLeft (by intro z eq; cases eq)).trans leftZero
  · exact (keep lossRight (by intro z eq; cases eq)).trans rightZero

private theorem finish (e : Bank k l ↪ R) (s : RegisterState R) (ix : Fin k) (iy : Fin l)
    (ready : Ready e s p dx dy penalty ε N Q) :
    FinishInputs (grid e).rightHandSide
      (totalsOnBank (grid e).rightHandSide (likelihoodState e s ix iy) ix iy
        (massHeight k l Q N) (binaryPrecision (ε / 64))) ε penalty := by
  have keep (f : BernsteinFieldBank.Persistent) (hg : f ≠ .grid) (ho : f ≠ .one) :=
    coreAfterTotals e s ix iy (massHeight k l Q N) (binaryPrecision (ε / 64)) (.persistent f)
      (fun eq => hg (BernsteinFieldBank.Register.persistent.inj eq))
      (fun eq => ho (BernsteinFieldBank.Register.persistent.inj eq)) (by intro i eq; cases eq)
  exact ⟨(keep .two (by decide) (by decide)).trans ready.source.two,
    (keep .tolerance (by decide) (by decide)).trans ready.source.epsilon,
    (keep .eight (by decide) (by decide)).trans ready.source.eight,
    (keep .penalty₁ (by decide) (by decide)).trans ready.source.penalty₁,
    (keep .penalty₂ (by decide) (by decide)).trans ready.source.penalty₂⟩

/-- Acceptance gives the exact canonical simplex coordinates. The reset only
clears scratch and the retained setup supplies the rest of the terminal contract. -/
theorem gridInputs (e : Bank k l ↪ R) (s : RegisterState R) (ix : Fin k) (iy : Fin l)
    (m : BernsteinSimplexNumerators k l N) (hN : 0 < N)
    (ready : Ready e s p dx dy penalty ε N Q)
    (digits : ∀ i, s.bank ((BernsteinFieldBank.rowView (getCore e)).simplexDigit i) = ((m.val i).val : ℚ))
    (reset : ∀ r ∈ majorantScratch (majorant e), s.bank r = 0)
    (hP : ∀ z, 0 ≤ p z) (hSum : ∑ z, p z = 1) (hPHeight : ∀ z, BernsteinRatHeight (p z) Q)
    (hε : 0 < ε) (hEHeight : BernsteinRatHeight ε Q) :
    GridRhsInputs (grid e) ix iy s m p dx dy penalty ε (massHeight k l Q N) := by
  have bits := BernsteinTerminalPrecision.bits_bound hε hEHeight
  have hTerms : binaryPrecision (ε / 64) + 2 ≤ massHeight k l Q N := by
    unfold massHeight
    omega
  refine ⟨⟨?_, ready.source.grid, ready.source.probabilities, ready.source.one⟩, hTerms,
    massBounds p m (Nat.succ_le_of_lt (Nat.zero_lt_of_lt ix.isLt))
      (Nat.succ_le_of_lt (Nat.zero_lt_of_lt iy.isLt)) hN hP hSum hPHeight, ?_, finish e s ix iy ready⟩
  · intro i
    rw [grid_numerator]
    exact digits i
  · exact settings e s ix iy ready reset

/-- Loading the accepted typed row suffices for both the plain and directional grids. -/
theorem gridInputsOfAccepted (e : Bank k l ↪ R) (s : RegisterState R) (ix : Fin k) (iy : Fin l)
    {J : ℕ} (m : BernsteinSimplexNumerators k l N) (d : BernsteinRowContinuation.Direction k l J)
    (hN : 0 < N) (ready : Ready e s p dx dy penalty ε N Q)
    (accepted : BernsteinRowValidity.Loaded
      ((BernsteinFieldBank.rowView (getCore e)).validation (BernsteinRowContinuation.sideOf d)) s N J
      (List.ofFn fun i : Fin (k - 1) => (m.val (Fin.castAdd (l - 1) i)).val)
      (List.ofFn fun j : Fin (l - 1) => (m.val (Fin.natAdd (k - 1) j)).val)
      ((BernsteinRowContinuation.typedDirectionDigits d).getD []))
    (reset : ∀ r ∈ majorantScratch (majorant e), s.bank r = 0)
    (hP : ∀ z, 0 ≤ p z) (hSum : ∑ z, p z = 1) (hPHeight : ∀ z, BernsteinRatHeight (p z) Q)
    (hε : 0 < ε) (hEHeight : BernsteinRatHeight ε Q) :
    GridRhsInputs (grid e) ix iy s m p dx dy penalty ε (massHeight k l Q N) :=
  gridInputs e s ix iy m hN ready
    (BernsteinRowContinuation.accepted_simplexWords (m := m) (d := d) accepted)
    reset hP hSum hPHeight hε hEHeight

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinTerminalSetup
