import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.BecErasureCount

/-! BEC decisions and their correctness conditions at a mixed polar node. -/

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- An absent observation represents an erased bit. -/
abbrev BecReceived (m : ℕ) := Word m → Option Bool

def becObserve {m : ℕ} (mask word : ErasureMask m) : BecReceived m :=
  fun u => if mask u then none else some (word u)

/-- Assemble the two child codewords by the binary polar kernel. -/
def becJoin {m : ℕ} (left right : ErasureMask m) : ErasureMask (m + 1) :=
  fun w =>
    let v := (headWords m).symm w
    if v.1 then right v.2 else xor (left v.2) (right v.2)

@[simp] theorem becJoin_false {m : ℕ} (left right : ErasureMask m) (u : Word m) :
    becJoin left right (Fin.cons false u) = xor (left u) (right u) := by
  change becJoin left right (headWords m (false, u)) = _
  simp [becJoin]

@[simp] theorem becJoin_true {m : ℕ} (left right : ErasureMask m) (u : Word m) :
    becJoin left right (Fin.cons true u) = right u := by
  change becJoin left right (headWords m (true, u)) = _
  simp [becJoin]

theorem becJoin_eq_iff {m : ℕ} {left right left' right' : ErasureMask m} :
    becJoin left right = becJoin left' right' ↔ left = left' ∧ right = right' := by
  constructor
  · intro h
    have hr : right = right' := by
      funext u
      simpa using congrFun h (Fin.cons true u)
    subst right'
    refine ⟨?_, rfl⟩
    funext u
    have hl := congrFun h (Fin.cons false u)
    simp only [becJoin_false] at hl
    cases ha : left u <;> cases hb : left' u <;> cases hc : right u <;> simp_all
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The parity observation is available only when both physical bits are available. -/
def becMinusReceived {m : ℕ} (y : BecReceived (m + 1)) : BecReceived m :=
  fun u => (y (Fin.cons false u)).bind fun a => (y (Fin.cons true u)).map (xor a)

/-- The plus observation can use either physical bit given the previous decision.
Two conflicting observations are treated as erased. -/
def becPlusReceived {m : ℕ} (y : BecReceived (m + 1)) (left : ErasureMask m) : BecReceived m :=
  fun u =>
    match (y (Fin.cons false u)).map (xor (left u)), y (Fin.cons true u) with
    | none, b => b
    | some a, none => some a
    | some a, some b => if a = b then some b else none

theorem becMinusReceived_eq_observe {m : ℕ} (mask : ErasureMask (m + 1))
    (left right : ErasureMask m) :
    becMinusReceived (becObserve mask (becJoin left right)) = becObserve (becMinusMask mask) left := by
  funext u
  cases h₀ : mask (Fin.cons false u) <;> cases h₁ : mask (Fin.cons true u) <;>
    cases hl : left u <;> cases hr : right u <;>
    simp [becMinusReceived, becObserve, becMinusMask, h₀, h₁, hl, hr]

theorem becPlusReceived_eq_observe {m : ℕ} (mask : ErasureMask (m + 1))
    (left right : ErasureMask m) :
    becPlusReceived (becObserve mask (becJoin left right)) left = becObserve (becPlusMask mask) right := by
  funext u
  cases h₀ : mask (Fin.cons false u) <;> cases h₁ : mask (Fin.cons true u) <;>
    cases hl : left u <;> cases hr : right u <;>
    simp [becPlusReceived, becObserve, becPlusMask, h₀, h₁, hl, hr]

/-- A binary BEC decoder on its specified tree, with all ties resolved to zero. -/
def becDecode : {m : ℕ} → PrunedCircuit m → BecReceived m → ErasureMask m
  | _, .zero _, _ => fun _ => false
  | _, .wires _, y => fun u => (y u).getD false
  | _, .mixed left right, y =>
      let leftWord := becDecode left (becMinusReceived y)
      becJoin leftWord (becDecode right (becPlusReceived y leftWord))

theorem becDecode_mixed_success_iff {m : ℕ} (left right : PrunedCircuit m)
    (mask : ErasureMask (m + 1)) (sentLeft sentRight : ErasureMask m) :
    becDecode (.mixed left right) (becObserve mask (becJoin sentLeft sentRight)) =
        becJoin sentLeft sentRight ↔
      becDecode left (becObserve (becMinusMask mask) sentLeft) = sentLeft ∧
      becDecode right (becObserve (becPlusMask mask) sentRight) = sentRight := by
  rw [becDecode, becJoin_eq_iff, becMinusReceived_eq_observe]
  constructor
  · rintro ⟨hleft, hright⟩
    refine ⟨hleft, ?_⟩
    rwa [hleft, becPlusReceived_eq_observe] at hright
  · rintro ⟨hleft, hright⟩
    refine ⟨hleft, ?_⟩
    rwa [hleft, becPlusReceived_eq_observe]

theorem becDecode_wires_success_iff {m : ℕ} (mask word : ErasureMask m) :
    becDecode (.wires m) (becObserve mask word) = word ↔ ∀ u, (mask u && word u) = false := by
  have hpoint (u : Word m) :
      becDecode (.wires m) (becObserve mask word) u = word u ↔ (mask u && word u) = false := by
    cases hm : mask u <;> cases hx : word u <;> simp [becDecode, becObserve, hm, hx]
  exact funext_iff.trans (forall_congr' hpoint)

/-- Splitting a word into its two child input blocks does not change its degrees of freedom. -/
private def becSourcePairEquiv (m : ℕ) : ErasureMask (m + 1) ≃ ErasureMask m × ErasureMask m where
  toFun x := (fun u => x (Fin.cons false u), fun u => x (Fin.cons true u))
  invFun z := fun w =>
    let v := (headWords m).symm w
    if v.1 then z.2 v.2 else z.1 v.2
  left_inv x := by
    funext w
    obtain ⟨⟨b, u⟩, rfl⟩ := (headWords m).surjective w
    cases b <;> simp [headWords]
  right_inv z := by
    rcases z with ⟨left, right⟩
    congr 1

private def becJoinEquiv (m : ℕ) : ErasureMask m × ErasureMask m ≃ ErasureMask (m + 1) where
  toFun z := becJoin z.1 z.2
  invFun y :=
    (fun u => xor (y (Fin.cons false u)) (y (Fin.cons true u)), fun u => y (Fin.cons true u))
  left_inv z := by
    rcases z with ⟨left, right⟩
    apply Prod.ext _ (funext fun u => becJoin_true left right u)
    funext u
    simp only [becJoin_false, becJoin_true]
    cases left u <;> cases right u <;> rfl
  right_inv y := by
    funext w
    obtain ⟨⟨b, u⟩, rfl⟩ := (headWords m).surjective w
    cases b
    · change becJoin _ _ (Fin.cons false u) = y (Fin.cons false u)
      rw [becJoin_false]
      change xor (xor (y (Fin.cons false u)) (y (Fin.cons true u))) (y (Fin.cons true u)) = _
      cases y (Fin.cons false u) <;> cases y (Fin.cons true u) <;> rfl
    · exact becJoin_true _ _ u

/-- The polar transform on a Rate-1 block is a bijection of binary words. -/
def becRateOneEncoder : (m : ℕ) → ErasureMask m ≃ ErasureMask m
  | 0 => Equiv.refl _
  | m + 1 => (becSourcePairEquiv m).trans
      ((Equiv.prodCongr (becRateOneEncoder m) (becRateOneEncoder m)).trans (becJoinEquiv m))

/-- Expand every node in a Rate-1 block into a full SC tree. -/
def becFullRateOne : (m : ℕ) → PrunedCircuit m
  | 0 => .wires 0
  | m + 1 => .mixed (becFullRateOne m) (becFullRateOne m)

theorem becDecode_fullRateOne_success_iff (m : ℕ) (mask source : ErasureMask m) :
    becDecode (becFullRateOne m) (becObserve mask (becRateOneEncoder m source)) =
        becRateOneEncoder m source ↔ ∀ u, (becLeafMask m mask u && source u) = false := by
  induction m with
  | zero => exact becDecode_wires_success_iff _ _
  | succ m ih =>
    change becDecode (.mixed (becFullRateOne m) (becFullRateOne m))
        (becObserve mask (becJoin (becRateOneEncoder m fun u => source (Fin.cons false u))
          (becRateOneEncoder m fun u => source (Fin.cons true u)))) =
          becJoin (becRateOneEncoder m fun u => source (Fin.cons false u))
            (becRateOneEncoder m fun u => source (Fin.cons true u)) ↔ _
    rw [becDecode_mixed_success_iff, ih, ih]
    constructor
    · rintro ⟨hl, hr⟩ u
      obtain ⟨⟨b, w⟩, rfl⟩ := (headWords m).surjective u
      cases b
      · exact ((becLeafMask_cons_false mask w).symm ▸ hl w)
      · exact ((becLeafMask_cons_true mask w).symm ▸ hr w)
    · intro h
      exact ⟨fun u => becLeafMask_cons_false mask u ▸ h (Fin.cons false u),
        fun u => becLeafMask_cons_true mask u ▸ h (Fin.cons true u)⟩

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
