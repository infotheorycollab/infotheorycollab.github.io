import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingBounds

/-! Product probabilities for events specified by the states of grid bonds. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

noncomputable section

def fadingBitWeight (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

variable {E : Type*} [Fintype E]

/-- Every physical undirected edge has one coordinate in the bond sample. -/
def fadingBondMass (p : ℝ) (ω : E → Bool) : ℝ := ∏ e, fadingBitWeight p (ω e)

theorem fadingBondMass_nonneg {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (ω : E → Bool) :
    0 ≤ fadingBondMass p ω := by
  apply Finset.prod_nonneg
  intro e _
  cases h : ω e
  · simpa [fadingBitWeight, h] using sub_nonneg.mpr h₁
  · simp [fadingBitWeight, h₀]

theorem fadingBondMass_pos {p : ℝ} (h₀ : 0 < p) (h₁ : p < 1) (ω : E → Bool) :
    0 < fadingBondMass p ω := by
  apply Finset.prod_pos
  intro e _
  cases h : ω e
  · simpa [fadingBitWeight, h] using sub_pos.mpr h₁
  · simp [fadingBitWeight, h₀]

variable [DecidableEq E]

theorem fadingBondMass_sum (p : ℝ) : (∑ ω : E → Bool, fadingBondMass p ω) = 1 := by
  classical
  unfold fadingBondMass
  rw [← Fintype.prod_sum]
  simp [fadingBitWeight]

/-- Independent one-bond constraints factor when intersected. -/
theorem fadingBondExpectation_rectangle (p : ℝ) (A : E → Bool → Prop)
    [∀ e b, Decidable (A e b)] :
    fadingExpectation (fadingBondMass p) (fun ω => if ∀ e, A e (ω e) then 1 else 0) =
      ∏ e, ∑ b : Bool, if A e b then fadingBitWeight p b else 0 := by
  classical
  have hfactor (ω : E → Bool) :
      (if ∀ e, A e (ω e) then 1 else 0 : ℝ) = ∏ e, if A e (ω e) then 1 else 0 := by
    by_cases h : ∀ e, A e (ω e)
    · simp [h]
    · obtain ⟨e, he⟩ := not_forall.mp h
      rw [ite_eq_right h, Finset.prod_eq_zero (Finset.mem_univ e) (ite_eq_right he)]
  unfold fadingExpectation fadingBondMass
  simp_rw [hfactor, ← Finset.prod_mul_distrib, mul_ite, mul_one, mul_zero]
  exact (Fintype.prod_sum (fun e b => if A e b then fadingBitWeight p b else 0)).symm

/-- Prescribing the ON and OFF bonds of any finite isolated subgraph has
probability `p ^ on.card * (1 - p) ^ off.card` when the prescriptions are disjoint. -/
theorem fadingBondExpectation_cylinder (p : ℝ) (on off : Finset E)
    (hd : Disjoint on off) :
    fadingExpectation (fadingBondMass p) (fun ω =>
      if (∀ e ∈ on, ω e = true) ∧ (∀ e ∈ off, ω e = false) then 1 else 0) =
      p^on.card * (1-p)^off.card := by
  let A := fun e b => (e ∈ on → b = true) ∧ (e ∈ off → b = false)
  letI (e : E) (b : Bool) : Decidable (A e b) := by unfold A; infer_instance
  have hA (ω : E → Bool) :
      ((∀ e ∈ on, ω e = true) ∧ (∀ e ∈ off, ω e = false)) ↔ ∀ e, A e (ω e) := by
    constructor
    · exact fun h e => ⟨h.1 e, h.2 e⟩
    · exact fun h => ⟨fun e => (h e).1, fun e => (h e).2⟩
  simp_rw [hA]
  rw [fadingBondExpectation_rectangle p A]
  let w := fun e => if e ∈ on then p else if e ∈ off then 1-p else 1
  have hw (e : E) : (∑ b : Bool, if A e b then fadingBitWeight p b else 0) = w e := by
    by_cases hon : e ∈ on
    · have hoff : e ∉ off := fun h => Finset.disjoint_left.mp hd hon h
      simp [Fintype.sum_bool, A, w, fadingBitWeight, hon, hoff]
    · by_cases hoff : e ∈ off <;> simp [Fintype.sum_bool, A, w, fadingBitWeight, hon, hoff]
  simp_rw [hw]
  calc
    (∏ e, w e) = ∏ e ∈ on ∪ off, w e := by
      symm
      apply Finset.prod_subset (Finset.subset_univ _)
      intro e _ he
      have h : e ∉ on ∧ e ∉ off := by simpa only [Finset.mem_union, not_or] using he
      simp [w, h.1, h.2]
    _ = (∏ e ∈ on, w e) * ∏ e ∈ off, w e := Finset.prod_union hd
    _ = p^on.card * (1-p)^off.card := by
      congr 1
      · rw [← Finset.prod_const]
        exact Finset.prod_congr rfl fun e he => if_pos he
      · rw [← Finset.prod_const]
        exact Finset.prod_congr rfl fun e he => by
          have hone : e ∉ on := fun h => Finset.disjoint_left.mp hd h he
          simp [w, hone, he]

/-- Counting local instances and then averaging is the same as adding the
individual probabilities that those instances occur. -/
theorem fadingExpectation_card_filter {Ω K : Type*} [Fintype Ω] [Fintype K]
    (mass : Ω → ℝ) (active : Ω → K → Prop) [∀ ω k, Decidable (active ω k)] :
    fadingExpectation mass (fun ω => ((Finset.univ.filter (active ω)).card : ℝ)) =
      ∑ k, fadingExpectation mass (fun ω => if active ω k then 1 else 0) := by
  classical
  unfold fadingExpectation
  simp_rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter, Finset.mul_sum,
    mul_ite, mul_one, mul_zero]
  exact Finset.sum_comm

open Lean Elab Command in
run_cmd do
  for theoremName in [``fadingBondMass_nonneg, ``fadingBondMass_pos, ``fadingBondMass_sum,
      ``fadingBondExpectation_rectangle, ``fadingBondExpectation_cylinder,
      ``fadingExpectation_card_filter] do
    let extra := (← Lean.collectAxioms theoremName).filter
      (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{theoremName} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
