import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.Defs
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.CitedInputs
import Lean.Util.CollectAxioms

/-!
# Lemma 1: Network Monotonicity

This module formalizes **Lemma 1** (`lem:net-mono`) of
*"When Is Slotted ALOHA With Multipacket Reception Optimal?"*:
1. Sample-path queue monotonicity `Q_i(t) ≤ Q'_i(t)` for all `i` and all `t ≥ 0`
   by induction on `t` from `Q'(0) = Q(0) = 0`.
2. Transitivity of restricted stochastic dominance under full sample-path stochastic
   dominance of either `C` or `C'`.
3. Consequently, `S_ALOHA^{(C')}(p) ⊆ S_ALOHA^{(C)}(p)` for every `p ∈ [0, 1]^N`
   and `S_ALOHA^{(C')} ⊆ S_ALOHA^{(C)}`.
-/

noncomputable section

open scoped BigOperators
open Set Finset

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

/-! ### 1. Sample-Path Queue Monotonicity Induction -/

/-- One-step sample-path monotonicity: if `Q_i ≤ Q'_i` for all `i`, both queues use the
    same arrivals `A` and transmission coins `B`, and the reception sets satisfy
    `R' ∩ S ⊆ R` (where `S = {i : Q_i > 0 ∧ B_i = true}` and `R' ⊆ S'`), then
    `queueStep Q R A i ≤ queueStep Q' R' A i` for all `i`. -/
theorem queueStep_mono {N : ℕ} (Q Q' A : Fin N → ℕ) (B : Fin N → Bool)
    (R R' : Finset (Fin N))
    (hQ : ∀ i, Q i ≤ Q' i)
    (hR' : ∀ i ∈ R', 0 < Q' i ∧ B i = true)
    (hcoupl : ∀ i, i ∈ R' → 0 < Q i → B i = true → i ∈ R) :
    ∀ i : Fin N, queueStep Q R A i ≤ queueStep Q' R' A i := by
  intro i
  unfold queueStep
  have hle := hQ i
  by_cases heq : Q' i = Q i
  · rw [heq]
    by_cases h0 : Q i = 0
    · have hiR' : i ∉ R' := fun h => by
        have := (hR' i h).1
        omega
      simp [hiR', h0]
    · have hpos : 0 < Q i := Nat.pos_of_ne_zero h0
      by_cases hiR' : i ∈ R'
      · have hB : B i = true := (hR' i hiR').2
        have hiR : i ∈ R := hcoupl i hiR' hpos hB
        simp [hiR', hiR]
      · simp only [hiR', ↓reduceIte, Nat.sub_zero]
        omega
  · have hlt : Q i + 1 ≤ Q' i := by omega
    split_ifs <;> omega

/-- Multi-step sample-path queue monotonicity by induction on `t : ℕ`:
    started from `Q(0) = Q'(0) = 0`, coupled arrivals, transmission coins, and receptions
    satisfying `R'(t) ∩ S(t) ⊆ R(t)` preserve `Q_i(t) ≤ Q'_i(t)` for all `t` and `i`. -/
theorem samplePath_queue_mono {N : ℕ}
    (Q Q' : ℕ → Fin N → ℕ) (A : ℕ → Fin N → ℕ) (B : ℕ → Fin N → Bool)
    (R R' : ℕ → Finset (Fin N))
    (hinit : ∀ i, Q 0 i = 0 ∧ Q' 0 i = 0)
    (hstep : ∀ t, Q (t + 1) = queueStep (Q t) (R t) (A t))
    (hstep' : ∀ t, Q' (t + 1) = queueStep (Q' t) (R' t) (A t))
    (hR' : ∀ t, ∀ i ∈ R' t, 0 < Q' t i ∧ B t i = true)
    (hcoupl : ∀ t, ∀ i, i ∈ R' t → 0 < Q t i → B t i = true → i ∈ R t) :
    ∀ t i, Q t i ≤ Q' t i := by
  intro t
  induction t with
  | zero =>
    intro i
    rw [(hinit i).1, (hinit i).2]
  | succ t ih =>
    rw [hstep t, hstep' t]
    exact queueStep_mono (Q t) (Q' t) (A t) (B t) (R t) (R' t) ih (hR' t) (hcoupl t)

/-! ### 2. Transitivity of Stochastic Dominance under Full Sample-Path Dominance -/

/-- If `I` is an upper set on `2^S` and `S ⊆ S'`, then `{R ∈ 2^{S'} : R ∩ S ∈ I}`
    is an upper set on `2^{S'}`. -/
lemma isUpperSetOn_lift {N : ℕ} {S S' : Finset (Fin N)}
    {I : Finset (Finset (Fin N))} (hI : MprChannel.IsUpperSetOn S I) :
    MprChannel.IsUpperSetOn S' (S'.powerset.filter (fun R => R ∩ S ∈ I)) := by
  refine ⟨?_, ?_⟩
  · intro R hR
    simp only [Finset.mem_filter, Finset.mem_powerset] at hR
    exact hR.1
  · intro R hR R' hRR' hR'S'
    simp only [Finset.mem_filter, Finset.mem_powerset] at hR ⊢
    refine ⟨hR'S', hI.2 (R ∩ S) hR.2 (R' ∩ S) ?_ Finset.inter_subset_right⟩
    exact Finset.inter_subset_inter_right hRR'

/-- Lifting `restrictedProb` from `S` to `S'` when `S ⊆ S'`. -/
lemma restrictedProb_lift {N : ℕ} (C : MprChannel N) {S S' : Finset (Fin N)}
    (I : Finset (Finset (Fin N))) :
    C.restrictedProb S' S I =
      C.restrictedProb S' S' (S'.powerset.filter (fun R => R ∩ S ∈ I)) := by
  unfold MprChannel.restrictedProb
  congr 1
  ext R
  simp only [Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨hRS', hmem⟩
    rw [Finset.inter_eq_left.mpr hRS']
    exact ⟨hRS', hRS', hmem⟩
  · rintro ⟨hRS', hmem⟩
    rw [Finset.inter_eq_left.mpr hRS'] at hmem
    exact ⟨hRS', hmem.2⟩

/-- Combining `R'_{S'} ≤_st R_{S'}` with `FullStochDom` of `C` or `C'` gives
    `R'_{S'} ∩ S ≤_st R_S` for all `S ⊆ S'`. -/
theorem stochDomRestricted_of_fullStochDom {N : ℕ} (C' C : MprChannel N)
    (hfull : C'.FullStochDom ∨ C.FullStochDom)
    (hdom : C'.StochDom C) :
    ∀ ⦃S S' : Finset (Fin N)⦄, S ⊆ S' → C.StochDomRestricted C' S' S := by
  intro S S' hSS' I hI
  rcases hfull with hC' | hC
  · calc C'.restrictedProb S' S I
        ≤ C'.restrictedProb S S I := hC' hSS' I hI
      _ ≤ C.restrictedProb S S I := hdom S I hI
  · calc C'.restrictedProb S' S I
        = C'.restrictedProb S' S' (S'.powerset.filter (fun R => R ∩ S ∈ I)) :=
          restrictedProb_lift C' I
      _ ≤ C.restrictedProb S' S' (S'.powerset.filter (fun R => R ∩ S ∈ I)) :=
          hdom S' _ (isUpperSetOn_lift hI)
      _ = C.restrictedProb S' S I := (restrictedProb_lift C I).symm
      _ ≤ C.restrictedProb S S I := hC hSS' I hI

/-! ### 3. Lemma 1 (Network Monotonicity) -/

/-- **Lemma 1 (Network Monotonicity, `lem:net-mono`):**
    If `C'` and `C` are $N$-user MPR channels, at least one of which satisfies full
    sample-path stochastic dominance, and `R'_S ≤_st R_S` for every `S ⊆ M`, then:
    1. For every `p ∈ [0, 1]^N`, `S_ALOHA^{(C')}(p) ⊆ S_ALOHA^{(C)}(p)`;
    2. `S_ALOHA^{(C')} ⊆ S_ALOHA^{(C)}`. -/
theorem lemma1_network_monotonicity {N : ℕ} (C' C : MprChannel N)
    (hStr : StrassenCouplingInput) (hA : AlohaStabilityInput)
    (hfull : C'.FullStochDom ∨ C.FullStochDom)
    (hdom : C'.StochDom C) :
    (∀ p : Fin N → ℝ, (∀ i, p i ∈ Set.Icc (0 : ℝ) 1) →
      hA.stabFixed C' p ⊆ hA.stabFixed C p) ∧
    hA.stabUnion C' ⊆ hA.stabUnion C := by
  have hcoupl : ∀ S S' : Finset (Fin N), S ⊆ S' →
      Nonempty (MonotoneOneStepCoupling C' C S' S) := by
    intro S S' hSS'
    exact hStr.exists_coupling C' C S' S hSS'
      (stochDomRestricted_of_fullStochDom C' C hfull hdom hSS')
  have hfixed : ∀ p : Fin N → ℝ, (∀ i, p i ∈ Set.Icc (0 : ℝ) 1) →
      hA.stabFixed C' p ⊆ hA.stabFixed C p :=
    hA.monotone_coupling_stab C' C hcoupl
  refine ⟨hfixed, ?_⟩
  rw [hA.stabUnion_eq C', hA.stabUnion_eq C]
  apply closure_mono
  exact Set.iUnion₂_mono fun p hp => hfixed p hp

open Lean Elab Command in
run_cmd do
  for n in [``queueStep_mono,
      ``samplePath_queue_mono,
      ``isUpperSetOn_lift,
      ``restrictedProb_lift,
      ``stochDomRestricted_of_fullStochDom,
      ``lemma1_network_monotonicity] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
