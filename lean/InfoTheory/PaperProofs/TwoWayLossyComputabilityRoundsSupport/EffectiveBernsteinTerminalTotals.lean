import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinTerminalLayout

/-! # Execute the three entropy and both Bayes accumulators on one bank -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinTerminal

open ReducerEntropyLayout (constant cutSetQueries localAt probability sum sourceTraversal traversalBudget)
open ReducerEntropyMassVisit (RoundField)

variable {k l : ℕ}

def read {R S : Type} (f : R ↪ S) (s : RegisterState S) : RegisterState R :=
  ⟨fun r => s.bank (f r), s.held⟩

theorem read_fits {R S : Type} (f : R ↪ S) (s : RegisterState S) {B : ℕ} (fit : BankFits B s) :
    BankFits B (read f s) := ⟨fun r => fit.values (f r), fit.held⟩

theorem install_fits {R S : Type} (f : R ↪ S) (s : RegisterState S) (values : RegisterState R)
    {B W : ℕ} (fit : BankFits B s) (localFit : BankFits W values) :
    BankFits (B + W) (installed f s.bank values) := by
  refine ⟨?_, fun side => (localFit.held side).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (Nat.le_add_left W B)) 7)⟩
  intro r
  by_cases selected : ∃ q, f q = r
  · obtain ⟨q, rfl⟩ := selected
    rw [installed_at]
    exact (localFit.values q).mono (Nat.le_add_left W B)
  · rw [installed_other f _ _ selected]
    exact (fit.values r).mono (Nat.le_add_right B W)

private noncomputable def afterEntropy (s : RegisterState (Register k l)) (H bits : ℕ) :
    RegisterState (Register k l) := installed entropy s.bank
      (BernsteinTerminalEntropy.finish (cutSetQueries k l) (read entropy s) H bits)

private noncomputable def afterLeft (s : RegisterState (Register k l)) (first : Fin k) :
    RegisterState (Register k l) :=
  installed leftView s.bank (BayesLoss.result (List.finRange l) first (read leftView s))

private noncomputable def afterRight (s : RegisterState (Register k l)) (first : Fin l) :
    RegisterState (Register k l) :=
  installed rightView s.bank (BayesLoss.result (List.finRange k) first (read rightView s))

noncomputable def output (s : RegisterState (Register k l)) (ix : Fin k) (iy : Fin l) (H bits : ℕ) :
    RegisterState (Register k l) := afterRight (afterLeft (afterEntropy s H bits) ix) iy

def routine (solver : KhachiyanBinarySolver) (ix : Fin k) (iy : Fin l) : Routine (Alphabet solver (Register k l)) :=
  let H := RoutineTapeEmbedding.routine (registerWiring solver entropy) (sourceTraversal solver (cutSetQueries k l))
  let L := RoutineTapeEmbedding.routine (registerWiring solver leftView)
    (BayesLoss.routine (m := k) solver (List.finRange l) ix)
  let R := RoutineTapeEmbedding.routine (registerWiring solver rightView)
    (BayesLoss.routine (m := l) solver (List.finRange k) iy)
  H.followedBy (L.followedBy R)

def budgets (solver : KhachiyanBinarySolver) (k l B H bits : ℕ) : ℕ × ℕ :=
  let ent := traversalBudget solver H bits (cutSetQueries k l) B
  let C := B + ent.2
  let minLeft := BayesLoss.cost solver k k (List.finRange l) C
  let D := C + minLeft.2
  let minRight := BayesLoss.cost solver l l (List.finRange k) D
  (ent.1 + (minLeft.1 + minRight.1), D + minRight.2)

structure Inputs (s : RegisterState (Register k l)) (w : Fin k → Fin l → ℚ)
    (dx : Fin k → Fin k → ℚ) (dy : Fin l → Fin l → ℚ) (H bits : ℕ) : Prop where
  entropyWords : BernsteinTerminalEntropy.Inputs w (read entropy s) H bits
  sums : ∀ j : Fin 3, s.bank (entropy (sum j)) = 0
  ready : ∀ q ∈ cutSetQueries k l, ∀ f : RoundField, s.bank (entropy (localAt q (.inr (.inl f)))) = 0
  distortion₁ : ∀ i j, s.bank (distortionLeft (i, j)) = dx i j
  distortion₂ : ∀ i j, s.bank (distortionRight (i, j)) = dy i j
  zeroLeft : s.bank lossLeft = 0
  zeroRight : s.bank lossRight = 0

structure Totals [Nonempty (Fin k)] [Nonempty (Fin l)] (s : RegisterState (Register k l)) (w : Fin k → Fin l → ℚ)
    (dx : Fin k → Fin k → ℚ) (dy : Fin l → Fin l → ℚ) (bits : ℕ) : Prop where
  joint : s.bank (entropy (sum 0)) = finiteEntropyUpper bits (rationalJoint w)
  col : s.bank (entropy (sum 1)) = finiteEntropyLower bits (rationalCol w)
  row : s.bank (entropy (sum 2)) = finiteEntropyLower bits (rationalRow w)
  bayesLeft : s.bank lossLeft = rationalBayesLoss1 w dx
  bayesRight : s.bank lossRight = rationalBayesLoss2 w dy

noncomputable def inTime [Nonempty (Fin k)] [Nonempty (Fin l)] (solver : KhachiyanBinarySolver)
    (ix : Fin k) (iy : Fin l) (s : RegisterState (Register k l)) (w : Fin k → Fin l → ℚ)
    (dx : Fin k → Fin k → ℚ) (dy : Fin l → Fin l → ℚ) {B H bits : ℕ}
    (input : Inputs s w dx dy H bits) (fit : BankFits B s) (hTerms : bits + 2 ≤ H)
    (massBounds : ∀ q, BernsteinRatHeight (BernsteinTerminalEntropy.mass w q) H ∧
      0 ≤ BernsteinTerminalEntropy.mass w q ∧ BernsteinTerminalEntropy.mass w q ≤ 1) :
    (routine solver ix iy).Runs (memory solver s) (memory solver (output s ix iy H bits))
      (budgets solver k l B H bits).1 ×
      PLift (BankFits (budgets solver k l B H bits).2 (output s ix iy H bits) ∧
        Totals (output s ix iy H bits) w dx dy bits) := by
  let qs := cutSetQueries k l
  let e := afterEntropy s H bits
  let x := afterLeft e ix
  let y := afterRight x iy
  have he := BernsteinTerminalEntropy.foldInTime solver qs w (read entropy s) input.entropyWords
    (read_fits entropy s fit) hTerms massBounds (ReducerEntropyLayout.cutSetQueries_nodup k l) input.ready
  have eFit : BankFits (B + (traversalBudget solver H bits qs B).2) e := install_fits _ _ _ fit he.fits
  have hx := BayesLoss.inTime solver (List.finRange l) ix (read leftView e) (read_fits leftView e eFit)
  have xFit := install_fits leftView e _ eFit hx.fits
  have hy := BayesLoss.inTime solver (List.finRange k) iy (read rightView x) (read_fits rightView x xFit)
  have yFit := install_fits rightView x _ xFit hy.fits
  have rtE := registerRunFromInTime solver entropy (sourceTraversal solver qs) s he.run (fun _ => rfl) rfl
  have rtX := registerRunFromInTime solver leftView (BayesLoss.routine solver (List.finRange l) ix) e hx.run
    (fun _ => rfl) rfl
  have rtY := registerRunFromInTime solver rightView (BayesLoss.routine solver (List.finRange k) iy) x hy.run
    (fun _ => rfl) rfl
  have hRun := Routine.followedByInTime _ _ rtE (Routine.followedByInTime _ _ rtX rtY)
  refine ⟨?_, ⟨yFit, ?_⟩⟩
  · exact hRun
  have eWords (r : SideBank k ⊕ SideBank l) : e.bank (.inr r) = s.bank (.inr r) :=
    installed_other entropy _ _ (by rintro ⟨_, ⟨⟩⟩)
  have qMass (p : Fin k × Fin l) : e.bank (likelihood p) = w p.1 p.2 := by
    change (installed entropy s.bank _).bank (entropy (probability p)) = _
    rw [installed_at]
    exact he.retains.table p
  have leftMass (i : Fin k) (j : Fin l) :
      (read leftView e).bank (.inl (.inl (BayesScoreRegisters.mass (j, i)))) = w i j := qMass (i, j)
  have leftDist (i j : Fin k) :
      (read leftView e).bank (.inl (.inl (BayesScoreRegisters.distortion (i, j)))) = dx i j := by
    change e.bank (distortionLeft (i, j)) = _
    exact (eWords _).trans (input.distortion₁ i j)
  have leftZero : (read leftView e).bank BayesLoss.total = 0 := (eWords _).trans input.zeroLeft
  have xMass (p : Fin k × Fin l) : x.bank (likelihood p) = e.bank (likelihood p) := by
    change (installed leftView e.bank _).bank (leftView (.inl (.inl (BayesScoreRegisters.mass (p.2, p.1))))) = _
    rw [installed_at]
    exact hx.source (.inl (p.2, p.1))
  have xKeep (r : SideBank l) : x.bank (.inr (.inr r)) = e.bank (.inr (.inr r)) :=
    installed_other leftView _ _ (left_keeps_right r)
  have rightMass (i : Fin k) (j : Fin l) :
      (read rightView x).bank (.inl (.inl (BayesScoreRegisters.mass (i, j)))) = w i j :=
    (xMass (i, j)).trans (qMass (i, j))
  have rightDist (i j : Fin l) :
      (read rightView x).bank (.inl (.inl (BayesScoreRegisters.distortion (i, j)))) = dy i j :=
    (xKeep _).trans ((eWords _).trans (input.distortion₂ i j))
  have rightZero : (read rightView x).bank BayesLoss.total = 0 :=
    (xKeep _).trans ((eWords _).trans input.zeroRight)
  have leftExact := BayesLoss.exact_loss_left solver ix (read leftView e) w dx leftMass leftDist leftZero hx
  have rightExact := BayesLoss.exact_loss_right solver iy (read rightView x) w dy rightMass rightDist rightZero hy
  have leftFinal : y.bank lossLeft = rationalBayesLoss1 w dx := by
    change (installed rightView x.bank _).bank lossLeft = _
    rw [installed_other rightView _ _ (right_keeps_left _)]
    change (installed leftView e.bank _).bank (leftView BayesLoss.total) = _
    rw [installed_at]
    exact leftExact
  have rightFinal : y.bank lossRight = rationalBayesLoss2 w dy := by
    change (installed rightView x.bank _).bank (rightView BayesLoss.total) = _
    rw [installed_at]
    exact rightExact
  have entropyFinal (j : Fin 3) : y.bank (entropy (sum j)) =
      (BernsteinTerminalEntropy.finish qs (read entropy s) H bits).bank (sum j) := by
    change (installed rightView x.bank _).bank (entropy (sum j)) = _
    rw [installed_other rightView _ _ (right_keeps_entropy j)]
    change (installed leftView e.bank _).bank (entropy (sum j)) = _
    rw [installed_other leftView _ _ (left_keeps_entropy j)]
    exact installed_at entropy _ _ (sum j)
  obtain ⟨joint, col, row⟩ := BernsteinTerminalEntropy.exact_sums solver w (read entropy s) input.sums he
  exact ⟨(entropyFinal 0).trans joint, (entropyFinal 1).trans col, (entropyFinal 2).trans row, leftFinal, rightFinal⟩

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinTerminal
