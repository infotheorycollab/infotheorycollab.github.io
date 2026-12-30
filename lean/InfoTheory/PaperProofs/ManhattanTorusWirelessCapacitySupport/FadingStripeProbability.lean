import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingBondLaw

/-! Exact activation probabilities for the primary and fallback links. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

noncomputable section

variable {E : Type*} [Fintype E] [DecidableEq E]

theorem fadingBondExpectation_on (p : ℝ) (e : E) :
    fadingExpectation (fadingBondMass p) (fun ω => if ω e = true then 1 else 0) = p := by
  simpa using fadingBondExpectation_cylinder p {e} ∅ (Finset.disjoint_empty_right _)

/-- The fallback link requires one ON bond, two OFF bonds, and forbids
simultaneous ON states in each of two further pairs. -/
def fadingFallbackPattern (e : Fin 7 ↪ E) (ω : E → Bool) : Prop :=
  ω (e 0) = true ∧ ω (e 1) = false ∧ ω (e 2) = false ∧
    (ω (e 3) = false ∨ ω (e 4) = false) ∧ (ω (e 5) = false ∨ ω (e 6) = false)

private theorem fadingFallback_truth_table (a b c d e f g : Bool) :
    (if a = true ∧ b = false ∧ c = false ∧ (d = false ∨ e = false) ∧ (f = false ∨ g = false)
      then 1 else 0 : ℝ) =
      (if a = true ∧ b = false ∧ c = false then 1 else 0) -
      (if (a = true ∧ d = true ∧ e = true) ∧ b = false ∧ c = false then 1 else 0) -
      (if (a = true ∧ f = true ∧ g = true) ∧ b = false ∧ c = false then 1 else 0) +
      (if (a = true ∧ d = true ∧ e = true ∧ f = true ∧ g = true) ∧ b = false ∧ c = false
        then 1 else 0) := by
  cases a <;> cases b <;> cases c <;> norm_num
  cases d <;> cases e <;> cases f <;> cases g <;> norm_num

open Classical in
theorem fadingFallbackPattern_probability (p : ℝ) (e : Fin 7 ↪ E) :
    fadingExpectation (fadingBondMass p) (fun ω => if fadingFallbackPattern e ω then 1 else 0) =
      p*(1-p)^2*(1-p^2)^2 := by
  let off : Finset (Fin 7) := {1, 2}
  let a : Finset (Fin 7) := {0}
  let b : Finset (Fin 7) := {0, 3, 4}
  let c : Finset (Fin 7) := {0, 5, 6}
  let d : Finset (Fin 7) := {0, 3, 4, 5, 6}
  let indicator := fun (on : Finset (Fin 7)) (ω : E → Bool) =>
    if (∀ i ∈ on.map e, ω i = true) ∧ (∀ i ∈ off.map e, ω i = false) then (1 : ℝ) else 0
  have hprob (on : Finset (Fin 7)) (h : Disjoint on off) :
      fadingExpectation (fadingBondMass p) (indicator on) = p^on.card * (1-p)^2 := by
    have ho : off.card = 2 := by decide
    have hdisjoint : Disjoint (on.map e) (off.map e) := by
      apply Finset.disjoint_left.mpr
      intro i hi hj
      obtain ⟨j, hj₁, rfl⟩ := Finset.mem_map.mp hi
      obtain ⟨k, hk, hek⟩ := Finset.mem_map.mp hj
      have hkj : k = j := e.injective hek
      exact Finset.disjoint_left.mp h hj₁ (hkj ▸ hk)
    simpa only [indicator, Finset.card_map, ho] using
      fadingBondExpectation_cylinder p (on.map e) (off.map e) hdisjoint
  have h₁ := hprob a (by decide)
  have h₂ := hprob b (by decide)
  have h₃ := hprob c (by decide)
  have h₄ := hprob d (by decide)
  have ha : a.card = 1 := by decide
  have hb : b.card = 3 := by decide
  have hc : c.card = 3 := by decide
  have hd : d.card = 5 := by decide
  have hsplit (ω : E → Bool) :
      (if fadingFallbackPattern e ω then 1 else 0 : ℝ) =
        indicator a ω - indicator b ω - indicator c ω + indicator d ω := by
    simp only [indicator, fadingFallbackPattern, Finset.forall_mem_map, a, b, c, d, off,
      Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    convert fadingFallback_truth_table (ω (e 0)) (ω (e 1)) (ω (e 2)) (ω (e 3)) (ω (e 4))
      (ω (e 5)) (ω (e 6)) using 1
    split_ifs with h
    · exact ite_eq_left h
    · exact ite_eq_right h
  calc
    _ = fadingExpectation (fadingBondMass p) (indicator a) -
        fadingExpectation (fadingBondMass p) (indicator b) -
        fadingExpectation (fadingBondMass p) (indicator c) +
        fadingExpectation (fadingBondMass p) (indicator d) := by
      simp only [fadingExpectation, hsplit, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ = _ := by rw [h₁, h₂, h₃, h₄, ha, hb, hc, hd]; ring

open Lean Elab Command in
run_cmd do
  for theoremName in [``fadingBondExpectation_on, ``fadingFallbackPattern_probability] do
    let extra := (← Lean.collectAxioms theoremName).filter
      (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{theoremName} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
