import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.GeneralCollisionIdentity
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Lean.Util.CollectAxioms

/-! Uniformized dominant-system queues and their common-clock coupling. -/

open MeasureTheory ProbabilityTheory Set unitInterval
open scoped BigOperators ENNReal NNReal

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

abbrev AlohaCTState (m : ℕ) := Fin m → ℕ

abbrev AlohaCTMark (m : ℕ) := Option (Fin m) × (Bool × (Fin m → Bool))

/-- One Poisson clock event. `some j` is an arrival at queue `j`;
`none` is contention using the sampled independent access bits. -/
def alohaCTUpdate {m : ℕ} (q : AlohaCTState m) (z : AlohaCTMark m) : AlohaCTState m :=
  match z.1 with
  | some i => fun j => q j + if j = i then 1 else 0
  | none => fun j => q j - generalAlohaDeparture id j (q, z.2)

private theorem aloha_attempts_subset {m : ℕ} {q r : AlohaCTState m} (hqr : q ≤ r)
    (b : Fin m → Bool) : ordinaryAlohaAttempts q b ⊆ ordinaryAlohaAttempts r b := by
  intro j hj
  obtain ⟨_, hb, hq⟩ := Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hb, hq.trans_le (hqr j)⟩

/-- Common arrival and access marks preserve the coordinatewise queue order. -/
theorem aloha_ct_update_mono {m : ℕ} (z : AlohaCTMark m) : Monotone (fun q => alohaCTUpdate q z) := by
  rintro q r hqr j
  rcases z with ⟨clock, b⟩
  cases clock with
  | some i => exact Nat.add_le_add_right (hqr j) _
  | none =>
    change q j - generalAlohaDeparture id j (q, b) ≤ r j - generalAlohaDeparture id j (r, b)
    by_cases hleave : b.1 = false ∧ ordinaryAlohaAttempts r b.2 = {j}
    · have hR : generalAlohaDeparture id j (r, b) = 1 := by simp [generalAlohaDeparture, hleave]
      by_cases heq : q j = r j
      · have hrj : j ∈ ordinaryAlohaAttempts r b.2 := by simp [hleave.2]
        obtain ⟨_, hb, hrpos⟩ := Finset.mem_filter.mp hrj
        have hqj : j ∈ ordinaryAlohaAttempts q b.2 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, hb, heq.symm ▸ hrpos⟩
        have hs : ordinaryAlohaAttempts q b.2 = {j} := by
          apply Finset.Subset.antisymm
          · simpa only [hleave.2] using aloha_attempts_subset hqr b.2
          · exact Finset.singleton_subset_iff.mpr hqj
        have hQ : generalAlohaDeparture id j (q, b) = 1 := by
          simp [generalAlohaDeparture, hleave.1, hs]
        rw [hR, hQ, heq]
      · have hlt : q j < r j := lt_of_le_of_ne (hqr j) heq
        rw [hR]
        exact (Nat.sub_le _ _).trans (Nat.le_sub_one_of_lt hlt)
    · have hR : generalAlohaDeparture id j (r, b) = 0 := by simp [generalAlohaDeparture, hleave]
      rw [hR, Nat.sub_zero]
      exact (Nat.sub_le _ _).trans (hqr j)

/-- Every clock event is either upward or downward in the queue order. -/
theorem aloha_ct_update_comparable {m : ℕ} (q : AlohaCTState m) (z : AlohaCTMark m) :
    q ≤ alohaCTUpdate q z ∨ alohaCTUpdate q z ≤ q := by
  rcases z with ⟨clock, b⟩
  cases clock with
  | some i => exact Or.inl fun j => Nat.le_add_right _ _
  | none => exact Or.inr fun j => Nat.sub_le _ _

/-- An ordinary departure has exactly the stated intensity at the rate-one
contention clock. -/
theorem aloha_ct_departure_rate {m : ℕ} (p₁ : I) (p : Fin m → I) (q : AlohaCTState m) (j : Fin m) :
    (generalAlohaBitLaw p₁ p).real {b | generalAlohaDeparture id j (q, b) = 1} =
      (1 - (p₁ : ℝ)) * ((1 - ordinaryAlohaSilence p q j) *
        ∏ k ∈ Finset.univ.erase j, ordinaryAlohaSilence p q k) := by
  have he : {b | generalAlohaDeparture id j (q, b) = 1} =
      ({false} : Set Bool) ×ˢ {b | ordinaryAlohaAttempts q b = {j}} := by
    ext b
    by_cases h : b.1 = false ∧ ordinaryAlohaAttempts q b.2 = {j} <;>
      simp [generalAlohaDeparture, h]
  rw [he, generalAlohaBitLaw, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]
  change (bernoulliMeasure true false p₁).real {false} *
    (ordinaryAlohaBitLaw p).real {b | ordinaryAlohaAttempts q b = {j}} = _
  rw [bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton _) (by simp) (by simp),
    ordinary_aloha_single_probability]

/-- Total clock rate used in uniformization. -/
def alohaCTClockRate {m : ℕ} (rates : Fin m → ℝ≥0) : ℝ≥0 := 1 + ∑ j, rates j

private theorem alohaCTClockRate_ne_zero {m : ℕ} (rates : Fin m → ℝ≥0) : alohaCTClockRate rates ≠ 0 := by
  unfold alohaCTClockRate
  positivity

private def ctClockWeight {m : ℕ} (rates : Fin m → ℝ≥0) (clock : Option (Fin m)) : ℝ≥0 :=
  clock.elim 1 rates

/-- Arrival and contention clock labels, sampled in proportion to their rates. -/
def alohaCTClockLaw {m : ℕ} (rates : Fin m → ℝ≥0) : PMF (Option (Fin m)) :=
  PMF.ofFintype (fun clock => ((ctClockWeight rates clock / alohaCTClockRate rates : ℝ≥0) : ℝ≥0∞)) (by
    have h : (∑ clock, ctClockWeight rates clock) = alohaCTClockRate rates := by
      rw [Fintype.sum_option]
      rfl
    rw [← ENNReal.ofNNReal_finsetSum, ← Finset.sum_div, h, div_self (alohaCTClockRate_ne_zero rates), ENNReal.coe_one])

/-- An independent uniformization mark consists of a clock label and access bits. -/
def alohaCTMarkLaw {m : ℕ} (rates : Fin m → ℝ≥0) (p₁ : I) (p : Fin m → I) : PMF (AlohaCTMark m) :=
  (alohaCTClockLaw rates).bind fun clock => (generalAlohaBitLaw p₁ p).toPMF.map fun bits => (clock, bits)

/-- A fixed number of independent operational marks in chronological order. -/
def alohaCTMarkList {m : ℕ} (D : PMF (AlohaCTMark m)) : ℕ → PMF (List (AlohaCTMark m))
  | 0 => PMF.pure []
  | n + 1 => D.bind fun z => (alohaCTMarkList D n).map (List.cons z)

/-- The common mark-list law up to a given elapsed time. -/
def alohaCTMarksAtTime {m : ℕ} (rates : Fin m → ℝ≥0) (p₁ : I) (p : Fin m → I) (t : ℝ≥0) :
    PMF (List (AlohaCTMark m)) :=
  (poissonMeasure (alohaCTClockRate rates * t)).toPMF.bind (alohaCTMarkList (alohaCTMarkLaw rates p₁ p))

/-- Time marginal of the actual continuous-time dominant system, given its
initial queue state, using the uniformized Poisson clock. -/
def alohaCTLaw {m : ℕ} (rates : Fin m → ℝ≥0) (p₁ : I) (p : Fin m → I) (t : ℝ≥0)
    (q : AlohaCTState m) : PMF (AlohaCTState m) :=
  (alohaCTMarksAtTime rates p₁ p t).map (List.foldl alohaCTUpdate q)

private theorem ct_mark_list_mono {m : ℕ} (zs : List (AlohaCTMark m)) :
    Monotone (fun q : AlohaCTState m => zs.foldl alohaCTUpdate q) := by
  induction zs with
  | nil => exact monotone_id
  | cons z zs ih => exact ih.comp (aloha_ct_update_mono z)

/-- The actual continuous-time law preserves the stochastic order: the
same Poisson clock and mark list couple both initial conditions. -/
theorem aloha_ct_order_coupling {m : ℕ} (rates : Fin m → ℝ≥0) (p₁ : I) (p : Fin m → I)
    (t : ℝ≥0) {q r : AlohaCTState m} (hqr : q ≤ r) :
    ∃ C : PMF (AlohaCTState m × AlohaCTState m),
      C.map Prod.fst = alohaCTLaw rates p₁ p t q ∧ C.map Prod.snd = alohaCTLaw rates p₁ p t r ∧
      ∀ s ∈ C.support, s.1 ≤ s.2 := by
  let D := alohaCTMarksAtTime rates p₁ p t
  let f := fun zs : List (AlohaCTMark m) => (zs.foldl alohaCTUpdate q, zs.foldl alohaCTUpdate r)
  refine ⟨D.map f, ?_, ?_, ?_⟩
  · rw [PMF.map_comp]
    rfl
  · rw [PMF.map_comp]
    rfl
  · intro s hs
    rw [PMF.mem_support_map_iff] at hs
    obtain ⟨zs, _, rfl⟩ := hs
    exact ct_mark_list_mono zs hqr

open Lean Elab Command in
run_cmd do
  for n in [``aloha_ct_update_mono, ``aloha_ct_update_comparable, ``aloha_ct_departure_rate,
      ``aloha_ct_order_coupling] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
