import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.OperationalSlotLaw
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.OperationalIndependentCoins
import Lean.Util.CollectAxioms

/-! Joint busy/idle and transmission probabilities for two distinct users. -/

noncomputable section

open MeasureTheory Set Finset
open scoped BigOperators ENNReal

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

private theorem map_independent_pair {α β γ δ : Type*} (p : PMF α) (q : PMF β)
    (f : α → γ) (g : β → δ) :
    (mprTaggedBind p (fun _ => q)).map (fun z => (f z.1, g z.2)) =
      mprTaggedBind (p.map f) (fun _ => q.map g) := by
  simp only [mprTaggedBind, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def] <;> rfl

private theorem mpr_attempt_pair_mass {N : ℕ} (p : Fin N → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (j k : Fin N) (hjk : j ≠ k) (a b : Bool) :
    (((mprAttemptsPMF p hp).map (fun B => (B j, B k))) (a, b)).toReal =
      mprAttemptWeight (p j) a * mprAttemptWeight (p k) b := by
  classical
  let B₀ (i : Fin N) := if i = j then a else b
  have hset : (fun B : Fin N → Bool => (B j, B k)) ⁻¹' {(a,b)} =
      {B | ∀ i ∈ ({j,k} : Finset (Fin N)), B i = B₀ i} := by
    ext B
    simp [B₀, hjk.symm]
  let P := mprAttemptsPMF p hp
  rw [← PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton (a,b)),
    PMF.toMeasure_map_apply _ _ _ Measurable.of_discrete (MeasurableSet.singleton (a,b)), hset]
  change P.toMeasure.real _ = _
  simpa [P, B₀, hjk.symm, Finset.prod_pair, hjk] using
    mpr_attempts_pattern_mass p hp {j,k} B₀

/-- The transmitting-pair law is the independent bit law masked by the queue occupancies. -/
theorem mpr_slot_transmit_pair_law {N : ℕ} (C : MprChannel N)
    (arrivals π : PMF (Fin N → ℕ)) (p : Fin N → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (j k : Fin N) :
    let busy := fun Q : Fin N → ℕ => (decide (0 < Q j), decide (0 < Q k))
    let bits := fun B : Fin N → Bool => (B j, B k)
    let mask := fun z : (Bool × Bool) × (Bool × Bool) =>
      (z.1.1 && z.2.1, z.1.2 && z.2.2)
    (mprSlotLaw C arrivals π p hp).map
      (fun z => (decide (j ∈ mprSlotTransmit z), decide (k ∈ mprSlotTransmit z))) =
      (mprTaggedBind (π.map busy) (fun _ => (mprAttemptsPMF p hp).map bits)).map mask := by
  dsimp only
  let busy := fun Q : Fin N → ℕ => (decide (0 < Q j), decide (0 < Q k))
  let bits := fun B : Fin N → Bool => (B j, B k)
  let mask := fun z : (Bool × Bool) × (Bool × Bool) => (z.1.1 && z.2.1, z.1.2 && z.2.2)
  change _ = (mprTaggedBind (π.map busy) (fun _ => (mprAttemptsPMF p hp).map bits)).map mask
  rw [← map_independent_pair, ← mprSlotLaw_map_queue_bits C arrivals π p hp,
    PMF.map_comp, PMF.map_comp]
  congr 1
  funext z
  obtain ⟨⟨⟨Q, B⟩, R⟩, A⟩ := z
  simp [busy, bits, mask, mprSlotQueue, mprSlotBits, mprSlotTransmit]

/-- For an actual slot the four transmission probabilities are the four
stationary pair-quadrant probabilities with independent access applied. -/
theorem mpr_slot_transmit_pair_masses {N : ℕ} (C : MprChannel N)
    (arrivals π : PMF (Fin N → ℕ)) (p : Fin N → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (j k : Fin N) (hjk : j ≠ k) :
    let B := (mprSlotLaw C arrivals π p hp).map
      (fun z => (decide (j ∈ mprSlotTransmit z), decide (k ∈ mprSlotTransmit z)))
    let Q := π.map (fun q : Fin N → ℕ => (decide (0 < q j), decide (0 < q k)))
    (B (true, true)).toReal = p j * p k * (Q (true, true)).toReal ∧
    (B (true, false)).toReal =
      p j * (Q (true, false)).toReal + p j * (1 - p k) * (Q (true, true)).toReal ∧
    (B (false, true)).toReal =
      p k * (Q (false, true)).toReal + (1 - p j) * p k * (Q (true, true)).toReal ∧
    (B (false, false)).toReal =
      (Q (false, false)).toReal + (1 - p j) * (Q (true, false)).toReal +
        (1 - p k) * (Q (false, true)).toReal +
        (1 - p j) * (1 - p k) * (Q (true, true)).toReal := by
  classical
  dsimp only
  rw [mpr_slot_transmit_pair_law C arrivals π p hp j k]
  let Q := π.map (fun q : Fin N → ℕ => (decide (0 < q j), decide (0 < q k)))
  let B := (mprAttemptsPMF p hp).map (fun b => (b j, b k))
  let mask := fun z : (Bool × Bool) × (Bool × Bool) => (z.1.1 && z.2.1, z.1.2 && z.2.2)
  have hmass (e : Bool × Bool) :
      (((mprTaggedBind Q (fun _ => B)).map mask) e).toReal =
        ∑ z : (Bool × Bool) × (Bool × Bool),
          if e = mask z then (Q z.1).toReal * (B z.2).toReal else 0 := by
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
    · apply Finset.sum_congr rfl
      rintro ⟨a, b⟩ _
      split_ifs <;> simp [ENNReal.toReal_mul]
    · intro z _
      split_ifs
      · exact (mprTaggedBind Q (fun _ => B)).apply_ne_top z
      · simp
  have hb (a b : Bool) :
      (B (a, b)).toReal = mprAttemptWeight (p j) a * mprAttemptWeight (p k) b :=
    mpr_attempt_pair_mass p hp j k hjk a b
  let T := (mprTaggedBind Q (fun _ => B)).map mask
  change (T (true, true)).toReal = p j * p k * (Q (true, true)).toReal ∧
    (T (true, false)).toReal =
      p j * (Q (true, false)).toReal + p j * (1 - p k) * (Q (true, true)).toReal ∧
    (T (false, true)).toReal =
      p k * (Q (false, true)).toReal + (1 - p j) * p k * (Q (true, true)).toReal ∧
    (T (false, false)).toReal =
      (Q (false, false)).toReal + (1 - p j) * (Q (true, false)).toReal +
        (1 - p k) * (Q (false, true)).toReal +
        (1 - p j) * (1 - p k) * (Q (true, true)).toReal
  simp only [T]
  simp only [hmass, Fintype.sum_prod_type, Fintype.sum_bool, mask, Bool.and_true,
    Bool.and_false, Bool.true_and, Bool.false_and, Prod.mk.injEq, Bool.true_eq_false,
    Bool.false_eq_true, false_and, and_false, and_self, true_and, and_true, ↓reduceIte,
    zero_add, add_zero, hb, mprAttemptWeight]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

open Lean Elab Command in
run_cmd do
  for declaration in #[``mpr_slot_transmit_pair_law, ``mpr_slot_transmit_pair_masses] do
    let extra := (← Lean.collectAxioms declaration).filter
      (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
