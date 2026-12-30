import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.MixedPrefixes

/-! The exact operation counts of the SSC tree in Theorem 2(b). -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

namespace PrunedCircuit

/-- Every mixed node performs one minus and one plus LLR update per suffix. -/
def sscLlrUpdates : {m : ℕ} → PrunedCircuit m → ℕ
  | _, .zero _ => 0
  | _, .wires _ => 0
  | _, @mixed m left right =>
      (headGateCount m + headGateCount m) + left.sscLlrUpdates + right.sscLlrUpdates

/-- Every mixed node combines its two child codewords with one XOR per suffix. -/
def sscPartialXors : {m : ℕ} → PrunedCircuit m → ℕ
  | _, .zero _ => 0
  | _, .wires _ => 0
  | _, @mixed m left right => headGateCount m + left.sscPartialXors + right.sscPartialXors

/-- A pure Rate-1 node makes one sign check per received coordinate. -/
def sscSignChecks : {m : ℕ} → PrunedCircuit m → ℕ
  | _, .zero _ => 0
  | _, .wires m => Fintype.card (Word m)
  | _, .mixed left right => left.sscSignChecks + right.sscSignChecks

theorem sscLlrUpdates_eq_gates {m : ℕ} (c : PrunedCircuit m) : c.sscLlrUpdates = c.gates := by
  induction c with
  | zero => rfl
  | wires => rfl
  | mixed a b ih₁ ih₂ => simp [sscLlrUpdates, gates, ih₁, ih₂]

theorem sscLlrUpdates_twice_xors {m : ℕ} (c : PrunedCircuit m) :
    c.sscLlrUpdates = 2 * c.sscPartialXors := by
  induction c with
  | zero => simp [sscLlrUpdates, sscPartialXors]
  | wires => simp [sscLlrUpdates, sscPartialXors]
  | mixed a b ih₁ ih₂ =>
    simp only [sscLlrUpdates, sscPartialXors, ih₁, ih₂, Nat.mul_add, Nat.two_mul]

end PrunedCircuit

/-- The cardinality of the information coordinates, computed by summing their indicators. -/
noncomputable def informationCard {m : ℕ} (p : Word m → Prop) : ℕ := by
  classical
  exact ∑ w : Word m, if p w then 1 else 0

theorem informationCard_eq_card {m : ℕ} (p : Word m → Prop) [DecidablePred p] :
    informationCard p = (Finset.univ.filter p).card := by
  classical
  rw [informationCard, Finset.card_eq_sum_ones, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hw : p w <;> simp [hw]

theorem informationCard_succ {m : ℕ} (p : Word (m + 1) → Prop) :
    informationCard p = informationCard (headSlice p false) + informationCard (headSlice p true) := by
  classical
  unfold informationCard
  rw [← (headWords m).sum_comp, Fintype.sum_prod_type]
  simp [headWords, headSlice, add_comm]
  congr 1

theorem sscSignChecks_eq_informationCard (m : ℕ) (p : Word m → Prop) :
    (PrunedCircuit.compile m p).sscSignChecks = informationCard p := by
  classical
  induction m with
  | zero =>
    unfold PrunedCircuit.compile
    split_ifs with hp
    · have hall (w : Word 0) : p w := by
        rw [Subsingleton.elim w (fun i => Fin.elim0 i)]
        exact hp
      simp [PrunedCircuit.sscSignChecks, informationCard, hall]
    · have hn (w : Word 0) : ¬p w := by
        rw [Subsingleton.elim w (fun i => Fin.elim0 i)]
        exact hp
      simp [PrunedCircuit.sscSignChecks, informationCard, hn]
  | succ m ih =>
    unfold PrunedCircuit.compile
    split_ifs with hp hn
    · simp [PrunedCircuit.sscSignChecks, informationCard, hp]
    · simp [PrunedCircuit.sscSignChecks, informationCard, hn]
    · simp [PrunedCircuit.sscSignChecks, ih, informationCard_succ p]

/-- The exact integer identities for SSC, with total operation count expressed in
the rationals to retain the printed factor of three halves. -/
theorem ssc_exact_operation_counts {m : ℕ} (p : Word m → Prop) [DecidablePred p] :
    let c := PrunedCircuit.compile m p
    let Φ : ℚ := 2 ^ m * ∑ j ∈ Finset.range m, mixedDensity p j
    c.gates = c.sscLlrUpdates ∧ c.sscLlrUpdates = 2 * c.sscPartialXors ∧
      (c.gates : ℚ) = Φ ∧ c.sscSignChecks = (Finset.univ.filter p).card ∧
      ((c.sscLlrUpdates + c.sscPartialXors + c.sscSignChecks : ℕ) : ℚ) =
        (3 / 2) * Φ + ((Finset.univ.filter p).card : ℚ) := by
  let c := PrunedCircuit.compile m p
  have hg := c.sscLlrUpdates_eq_gates
  have hx := c.sscLlrUpdates_twice_xors
  have hφ := gates_eq_mixed_density_sum p
  have hs := (sscSignChecks_eq_informationCard m p).trans (informationCard_eq_card p)
  refine ⟨hg.symm, hx, hφ, hs, ?_⟩
  have hq : (c.sscLlrUpdates : ℚ) = 2 * (c.sscPartialXors : ℚ) := by exact_mod_cast hx
  rw [Nat.cast_add, Nat.cast_add, hs, ← hφ, ← hg]
  linarith

/-- The encoder gate-count profile transfers pointwise to the SSC LLR-update profile. -/
theorem ssc_llr_profile_eq_gate_profile (p : (m : ℕ) → Word m → Prop) :
    (fun m => (PrunedCircuit.compile m (p m)).sscLlrUpdates) =
      (fun m => (PrunedCircuit.compile m (p m)).gates) :=
  funext fun m => (PrunedCircuit.compile m (p m)).sscLlrUpdates_eq_gates

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
