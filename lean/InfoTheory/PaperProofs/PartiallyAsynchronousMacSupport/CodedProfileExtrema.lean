import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.RationalListExtrema
import Mathlib.Data.Rat.Cast.Order

/-! Finite coded extrema preserve a uniform error across equivalent enumerations. -/

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

open InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant (decodeBudgetRational)

def codedProfileMin (l : List ℕ) : ℕ := minRationalCodeList (l.getD 0 0, l)

def codedProfileMax (l : List ℕ) : ℕ := maxRationalCodeList (l.getD 0 0, l)

theorem codedProfileMin_primrec : Primrec codedProfileMin :=
  minRationalCodeList_primrec.comp (((Primrec.list_getD 0).comp Primrec.id (Primrec.const 0)).pair Primrec.id)

theorem codedProfileMax_primrec : Primrec codedProfileMax :=
  maxRationalCodeList_primrec.comp (((Primrec.list_getD 0).comp Primrec.id (Primrec.const 0)).pair Primrec.id)

private lemma lower_foldl_min (l : List ℝ) (a u : ℝ) :
    u ≤ l.foldl min a ↔ u ≤ a ∧ ∀ x ∈ l, u ≤ x := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih => simp [ih, le_min_iff, and_assoc]

private lemma foldl_max_upper (l : List ℝ) (a u : ℝ) :
    l.foldl max a ≤ u ↔ a ≤ u ∧ ∀ x ∈ l, x ≤ u := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih => simp [ih, max_le_iff, and_assoc]

private lemma cast_foldl_min (l : List ℚ) (a : ℚ) :
    ((l.foldl min a : ℚ) : ℝ) = (l.map ((↑) : ℚ → ℝ)).foldl min (a : ℝ) := by
  induction l generalizing a with
  | nil => rfl
  | cons x xs ih => simp [ih, Rat.cast_min]

private lemma cast_foldl_max (l : List ℚ) (a : ℚ) :
    ((l.foldl max a : ℚ) : ℝ) = (l.map ((↑) : ℚ → ℝ)).foldl max (a : ℝ) := by
  induction l generalizing a with
  | nil => rfl
  | cons x xs ih => simp [ih, Rat.cast_max]

private lemma codedProfileMin_le {l : List ℕ} {c : ℕ} (hc : c ∈ l) :
    (decodeBudgetRational (codedProfileMin l) : ℝ) ≤ (decodeBudgetRational c : ℝ) := by
  rw [codedProfileMin, decode_minRationalCodeList, cast_foldl_min, List.map_map]
  exact (lower_foldl_min _ _ _).mp le_rfl |>.2 _ (List.mem_map.mpr ⟨c, hc, rfl⟩)

private lemma le_codedProfileMin {l : List ℕ} (hne : l ≠ []) {x : ℝ}
    (h : ∀ c ∈ l, x ≤ (decodeBudgetRational c : ℝ)) :
    x ≤ (decodeBudgetRational (codedProfileMin l) : ℝ) := by
  rw [codedProfileMin, decode_minRationalCodeList, cast_foldl_min, List.map_map, lower_foldl_min]
  constructor
  · cases l with
    | nil => exact (hne rfl).elim
    | cons a as => exact h a (by simp)
  · intro _ he
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he
    exact h c hc

private lemma le_codedProfileMax {l : List ℕ} {c : ℕ} (hc : c ∈ l) :
    (decodeBudgetRational c : ℝ) ≤ (decodeBudgetRational (codedProfileMax l) : ℝ) := by
  rw [codedProfileMax, decode_maxRationalCodeList, cast_foldl_max, List.map_map]
  exact (foldl_max_upper _ _ _).mp le_rfl |>.2 _ (List.mem_map.mpr ⟨c, hc, rfl⟩)

private lemma codedProfileMax_le {l : List ℕ} (hne : l ≠ []) {x : ℝ}
    (h : ∀ c ∈ l, (decodeBudgetRational c : ℝ) ≤ x) :
    (decodeBudgetRational (codedProfileMax l) : ℝ) ≤ x := by
  rw [codedProfileMax, decode_maxRationalCodeList, cast_foldl_max, List.map_map, foldl_max_upper]
  constructor
  · cases l with
    | nil => exact (hne rfl).elim
    | cons a as => exact h a (by simp)
  · intro _ he
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he
    exact h c hc

theorem codedProfileMin_error {A : Type*} {s : Finset A} (hs : s.Nonempty) (f : A → ℝ)
    (l : List ℕ) {e : ℝ}
    (hlo : ∀ c ∈ l, ∃ i ∈ s, |(decodeBudgetRational c : ℝ) - f i| ≤ e)
    (hhi : ∀ i ∈ s, ∃ c ∈ l, |(decodeBudgetRational c : ℝ) - f i| ≤ e) :
    |(decodeBudgetRational (codedProfileMin l) : ℝ) - s.inf' hs f| ≤ e := by
  obtain ⟨i, hi, hmin⟩ := Finset.exists_mem_eq_inf' hs f
  obtain ⟨c, hc, herr⟩ := hhi i hi
  rw [abs_le]
  constructor
  · have hne : l ≠ [] := by rintro rfl; simp at hc
    have h := le_codedProfileMin hne (x := s.inf' hs f - e) (fun q hq => by
      obtain ⟨j, hj, hv⟩ := hlo q hq
      linarith [Finset.inf'_le f hj, (abs_le.mp hv).1])
    linarith
  · linarith [codedProfileMin_le hc, (abs_le.mp herr).2]

theorem codedProfileMax_error {A : Type*} {s : Finset A} (hs : s.Nonempty) (f : A → ℝ)
    (l : List ℕ) {e : ℝ}
    (hlo : ∀ c ∈ l, ∃ i ∈ s, |(decodeBudgetRational c : ℝ) - f i| ≤ e)
    (hhi : ∀ i ∈ s, ∃ c ∈ l, |(decodeBudgetRational c : ℝ) - f i| ≤ e) :
    |(decodeBudgetRational (codedProfileMax l) : ℝ) - s.sup' hs f| ≤ e := by
  obtain ⟨i, hi, hmax⟩ := Finset.exists_mem_eq_sup' hs f
  obtain ⟨c, hc, herr⟩ := hhi i hi
  rw [abs_le]
  constructor
  · linarith [le_codedProfileMax hc, (abs_le.mp herr).1]
  · have hne : l ≠ [] := by rintro rfl; simp at hc
    have h := codedProfileMax_le hne (x := s.sup' hs f + e) (fun q hq => by
      obtain ⟨j, hj, hv⟩ := hlo q hq
      linarith [Finset.le_sup' f hj, (abs_le.mp hv).2])
    linarith

end InfoTheory.PaperProofs.PartiallyAsynchronousMac

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``InfoTheory.PaperProofs.PartiallyAsynchronousMac.codedProfileMin_primrec,
      ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.codedProfileMax_primrec,
      ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.codedProfileMin_error,
      ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.codedProfileMax_error] do
    for ax in ← Lean.collectAxioms name do
      if ax ∉ allowed then
        throwError "Non-standard axiom {ax} in {name}"
