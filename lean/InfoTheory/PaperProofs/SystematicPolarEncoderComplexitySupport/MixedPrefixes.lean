import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.PrunedCircuit
import Mathlib.Tactic.FieldSimp

/-! Actual mixed-prefix counts for the explicit pruned butterfly. -/

open scoped BigOperators
open Finset Matrix

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- A word extends a prefix if their initial coordinates agree. -/
def PrefixMatch {s m : ℕ} (h : s ≤ m) (w : Word s) (v : Word m) : Prop :=
  ∀ i : Fin s, v (i.castLE h) = w i

/-- A mixed prefix has both a selected and an unselected completion. -/
def MixedPrefix {s m : ℕ} (p : Word m → Prop) (h : s ≤ m) (w : Word s) : Prop :=
  (∃ v, PrefixMatch h w v ∧ p v) ∧ (∃ v, PrefixMatch h w v ∧ ¬p v)

/-- The number of mixed prefixes at depth s. Depths beyond the word length contribute zero. -/
noncomputable def mixedCount {m : ℕ} (p : Word m → Prop) (s : ℕ) : ℕ := by
  classical
  exact if h : s ≤ m then ∑ w : Word s, if MixedPrefix p h w then 1 else 0 else 0

theorem mixedCount_card {m s : ℕ} (p : Word m → Prop) (h : s ≤ m) :
    mixedCount p s = (by
      classical
      exact (univ.filter fun w : Word s => MixedPrefix p h w).card) := by
  classical
  rw [mixedCount, dite_eq_left h, Finset.card_eq_sum_ones, Finset.sum_filter]

theorem prefixMatch_cons {s m : ℕ} (h : s + 1 ≤ m + 1) (b c : Bool)
    (w : Word s) (v : Word m) :
    PrefixMatch h (Fin.cons b w) (Fin.cons c v) ↔
      c = b ∧ PrefixMatch (Nat.le_of_succ_le_succ h) w v := by
  have hzero : (0 : Fin (s + 1)).castLE h = (0 : Fin (m + 1)) := rfl
  have hsucc (i : Fin s) :
      i.succ.castLE h = (i.castLE (Nat.le_of_succ_le_succ h)).succ := by
    ext
    rfl
  simp [PrefixMatch, Fin.forall_fin_succ, hzero, hsucc]

theorem exists_prefixMatch_cons {s m : ℕ} (h : s + 1 ≤ m + 1)
    (b : Bool) (w : Word s) (p : Word (m + 1) → Prop) :
    (∃ v, PrefixMatch h (Fin.cons b w) v ∧ p v) ↔
      ∃ v, PrefixMatch (Nat.le_of_succ_le_succ h) w v ∧ headSlice p b v := by
  constructor
  · rintro ⟨v, hv, hp⟩
    obtain ⟨⟨c,u⟩, rfl⟩ := (headWords m).surjective v
    change PrefixMatch h (Fin.cons b w) (Fin.cons c u) at hv
    rcases (prefixMatch_cons h b c w u).mp hv with ⟨rfl, hm⟩
    exact ⟨u, hm, hp⟩
  · rintro ⟨v, hv, hp⟩
    exact ⟨Fin.cons b v, (prefixMatch_cons h b b w v).mpr ⟨rfl, hv⟩, hp⟩

theorem mixedPrefix_cons {s m : ℕ} (h : s + 1 ≤ m + 1)
    (b : Bool) (w : Word s) (p : Word (m + 1) → Prop) :
    MixedPrefix p h (Fin.cons b w) ↔
      MixedPrefix (headSlice p b) (Nat.le_of_succ_le_succ h) w := by
  unfold MixedPrefix
  rw [exists_prefixMatch_cons, exists_prefixMatch_cons h b w (fun v => ¬ p v)]
  rfl

theorem mixedCount_succ {m : ℕ} (p : Word (m + 1) → Prop) (s : ℕ) :
    mixedCount p (s + 1) = mixedCount (headSlice p false) s + mixedCount (headSlice p true) s := by
  classical
  by_cases h : s ≤ m
  · have hs := Nat.succ_le_succ h
    simp only [mixedCount, dite_eq_left h, dite_eq_left hs]
    rw [← (headWords s).sum_comp, Fintype.sum_prod_type]
    simp only [headWords, Fin.consEquiv_apply, mixedPrefix_cons, Fintype.sum_bool, add_comm]
  · have hs : ¬s + 1 ≤ m + 1 := fun hh => h (Nat.le_of_succ_le_succ hh)
    simp [mixedCount, h, hs]

theorem prefixMatch_joinWords {s t : ℕ} (w : Word s) (a : Word s × Word t) :
    PrefixMatch (Nat.le_add_right s t) w (joinWords s t a) ↔ a.1 = w := by
  change (∀ i, Fin.append a.1 a.2 (Fin.castAdd t i) = w i) ↔ a.1 = w
  simp only [Fin.append_left, funext_iff]

theorem exists_prefixMatch_joinWords {s t : ℕ} (w : Word s) (p : Word (s + t) → Prop) :
    (∃ v, PrefixMatch (Nat.le_add_right s t) w v ∧ p v) ↔
      ∃ v, suffixSlice p w v := by
  constructor
  · rintro ⟨v, hv, hp⟩
    obtain ⟨⟨w', u⟩, rfl⟩ := (joinWords s t).surjective v
    have h : w' = w := (prefixMatch_joinWords w (w', u)).mp hv
    subst w'
    exact ⟨u, hp⟩
  · rintro ⟨v, hp⟩
    exact ⟨joinWords s t (w,v), (prefixMatch_joinWords w (w,v)).mpr rfl, hp⟩

theorem mixedPrefix_suffix {s t : ℕ} (w : Word s) (p : Word (s + t) → Prop) :
    MixedPrefix p (Nat.le_add_right s t) w ↔
      (∃ v, suffixSlice p w v) ∧ (∃ v, ¬ suffixSlice p w v) := by
  unfold MixedPrefix
  rw [exists_prefixMatch_joinWords, exists_prefixMatch_joinWords w (fun v => ¬p v)]
  rfl

theorem mixedCount_zero_depth {m : ℕ} (p : Word m → Prop) :
    mixedCount p 0 = (by
      classical
      exact if (∃ v, p v) ∧ (∃ v, ¬p v) then 1 else 0) := by
  classical
  have h (w : Word 0) :
      MixedPrefix p (Nat.zero_le m) w ↔ (∃ v, p v) ∧ (∃ v, ¬p v) := by
    have hmatch (v : Word m) : PrefixMatch (Nat.zero_le m) w v := fun t => Fin.elim0 t
    simp [MixedPrefix, hmatch]
  simp [mixedCount, h]

theorem mixedCount_all {m : ℕ} (p : Word m → Prop) (h : ∀ v, p v) (s : ℕ) :
    mixedCount p s = 0 := by
  classical
  by_cases hs : s ≤ m
  · simp [mixedCount, hs, MixedPrefix, h]
  · simp [mixedCount, hs]

theorem mixedCount_none {m : ℕ} (p : Word m → Prop) (h : ∀ v, ¬p v) (s : ℕ) :
    mixedCount p s = 0 := by
  classical
  by_cases hs : s ≤ m
  · simp [mixedCount, hs, MixedPrefix, h]
  · simp [mixedCount, hs]

namespace PrunedCircuit

theorem gates_compile (m : ℕ) (p : Word m → Prop) :
    (compile m p).gates = ∑ j ∈ range m, 2 ^ (m - j) * mixedCount p j := by
  classical
  induction m with
  | zero =>
    unfold compile
    split <;> simp [gates]
  | succ m ih =>
    unfold compile
    split_ifs with hp hn
    · simp [gates, mixedCount_all p hp]
    · simp [gates, mixedCount_none p hn]
    · have hyes : ∃ v, p v := by
        by_contra! he
        exact hn he
      have hno : ∃ v, ¬p v := by
        push Not at hp
        exact hp
      rw [Finset.sum_range_succ']
      simp_rw [mixedCount_succ, Nat.succ_sub_succ_eq_sub, Nat.mul_add, Finset.sum_add_distrib]
      have hmixed : (∃ v, p v) ∧ ∃ v, ¬p v := ⟨hyes, hno⟩
      rw [mixedCount_zero_depth, ite_eq_left hmixed, Nat.sub_zero, Nat.mul_one]
      simp only [gates, two_head_gate_layers, ih, Nat.add_assoc, Nat.add_comm]

end PrunedCircuit

/-- Mixed-prefix density is the mixed count divided by the number of prefixes. -/
noncomputable def mixedDensity {m : ℕ} (p : Word m → Prop) (s : ℕ) : ℚ :=
  (mixedCount p s : ℚ) / 2 ^ s

theorem gates_eq_mixed_density_sum {m : ℕ} (p : Word m → Prop) :
    ((PrunedCircuit.compile m p).gates : ℚ) =
      2 ^ m * ∑ j ∈ range m, mixedDensity p j := by
  rw [PrunedCircuit.gates_compile, Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hle : j ≤ m := Nat.le_of_lt (Finset.mem_range.mp hj)
  have hp : (2 : ℚ)^m = 2^(m-j) * 2^j := by rw [← pow_add, Nat.sub_add_cancel hle]
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hp, mixedDensity]
  field_simp

/-- Expose the information coordinates as inputs and fill the other wires with zero. -/
def extendInformation {ι : Type*} {p : ι → Prop} [DecidablePred p]
    (x : {j : ι // p j} → ZMod 2) (i : ι) : ZMod 2 :=
  if h : p i then x ⟨i, h⟩ else 0

theorem canonicalProjection_parity_output {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (ZMod 2)) (p : ι → Prop) [DecidablePred p]
    (x : {j : ι // p j} → ZMod 2) (i : {j : ι // ¬p j}) :
    (canonicalProjection M p *ᵥ extendInformation x) i =
      (parityMap M p *ᵥ x) i := by
  classical
  let f : ι → ZMod 2 := fun j =>
    if h : p j then systematicGenerator M p i ⟨j, h⟩ * x ⟨j, h⟩ else 0
  calc
    _ = ∑ j ∈ univ.filter p, f j := by
      rw [Matrix.mulVec, dotProduct, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : p j <;> simp [canonicalProjection, extendInformation, f, hj]
    _ = _ := by
      rw [← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ, Matrix.mulVec, dotProduct]
      apply Finset.sum_congr rfl
      intro j _
      simp only [f, j.property, dite_true]
      rfl

/-- Proposition 1(c) for all upward-closed information sets, with exact execution
and the printed gate count for the explicit circuit. -/
theorem prunedCanonical_exact {m : ℕ} (p : Word m → Prop) [DecidablePred p]
    (closed : ∀ x y : Word m, x ≤ y → p x → p y) :
    ∃ c : PrunedCircuit m, (∀ x, c.eval x = canonicalProjection (upper m) p *ᵥ x) ∧
      (∀ x (i : {j : Word m // ¬p j}),
        c.eval (extendInformation x) i = (parityMap (upper m) p *ᵥ x) i) ∧
      ((c.gates : ℚ) = 2 ^ m * ∑ j ∈ range m, mixedDensity p j) := by
  have heval (x : Word m → ZMod 2) :
      (PrunedCircuit.compile m p).eval x = canonicalProjection (upper m) p *ᵥ x := by
    rw [PrunedCircuit.eval_compile, upper_canonicalProjection p closed]
    rfl
  refine ⟨PrunedCircuit.compile m p, heval, ?_, gates_eq_mixed_density_sum p⟩
  intro x i
  rw [heval, canonicalProjection_parity_output]

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
