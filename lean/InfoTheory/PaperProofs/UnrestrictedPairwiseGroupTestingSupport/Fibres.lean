import InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTestingSupport.Entropy

/-!
# Patches and fibres

`upd2 x i j a b` overwrites coordinates `i, j` of `x` by `a, b`; the complement of `{i,j}` is kept.
Mass transport along patches is the only tool needed to compute conditional probabilities inside a
fibre (the set of feasible patterns for a fixed complement).
-/

namespace InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTesting

open Finset

variable {n : ℕ}

/-- Overwrite two coordinates. -/
def upd2 (x : Word n) (i j : Fin n) (a b : Bool) : Word n :=
  Function.update (Function.update x i a) j b

section upd2
variable {x : Word n} {i j : Fin n}

@[simp] lemma upd2_j (x : Word n) (i j : Fin n) (a b : Bool) : upd2 x i j a b j = b := by
  simp [upd2]

lemma upd2_i (hij : i ≠ j) (x : Word n) (a b : Bool) : upd2 x i j a b i = a := by
  simp [upd2, Function.update_of_ne hij]

lemma upd2_other {k : Fin n} (hki : k ≠ i) (hkj : k ≠ j) (x : Word n) (a b : Bool) :
    upd2 x i j a b k = x k := by
  simp [upd2, Function.update_of_ne hki, Function.update_of_ne hkj]

lemma upd2_upd2 (hij : i ≠ j) (x : Word n) (a b a' b' : Bool) :
    upd2 (upd2 x i j a b) i j a' b' = upd2 x i j a' b' := by
  funext k
  by_cases hkj : k = j
  · subst hkj; simp
  by_cases hki : k = i
  · subst hki; rw [upd2_i hij, upd2_i hij]
  · rw [upd2_other hki hkj, upd2_other hki hkj, upd2_other hki hkj]

lemma upd2_self (hij : i ≠ j) (x : Word n) : upd2 x i j (x i) (x j) = x := by
  funext k
  by_cases hkj : k = j
  · subst hkj; simp
  by_cases hki : k = i
  · subst hki; rw [upd2_i hij]
  · rw [upd2_other hki hkj]

lemma upd2_swap (hij : i ≠ j) (x : Word n) (a b : Bool) : upd2 x i j a b = upd2 x j i b a := by
  funext k
  by_cases hkj : k = j
  · subst hkj; rw [upd2_j, upd2_i hij.symm]
  by_cases hki : k = i
  · subst hki; rw [upd2_i hij, upd2_j]
  · rw [upd2_other hki hkj, upd2_other hkj hki]

lemma upd2_eq_iff (hij : i ≠ j) {x y : Word n} {a b : Bool} :
    upd2 x i j a b = y ↔ y i = a ∧ y j = b ∧ ∀ k, k ≠ i → k ≠ j → y k = x k := by
  constructor
  · rintro rfl
    exact ⟨upd2_i hij x a b, upd2_j x i j a b, fun k hki hkj => upd2_other hki hkj x a b⟩
  · rintro ⟨hi, hj, ho⟩
    funext k
    by_cases hkj : k = j
    · subst hkj; simp [hj]
    by_cases hki : k = i
    · subst hki; rw [upd2_i hij, hi]
    · rw [upd2_other hki hkj, ho k hki hkj]

lemma wt_upd2_mul (p : ℝ) (hij : i ≠ j) (x : Word n) (a b : Bool) :
    wt p (upd2 x i j a b) * (bf p (x i) * bf p (x j)) = wt p x * (bf p a * bf p b) := by
  have h1 := wt_update_mul p x i a
  have h2 := wt_update_mul p (Function.update x i a) j b
  have hxj : Function.update x i a j = x j := Function.update_of_ne hij.symm _ _
  rw [hxj] at h2
  unfold upd2
  calc wt p (Function.update (Function.update x i a) j b) * (bf p (x i) * bf p (x j))
      = (wt p (Function.update (Function.update x i a) j b) * bf p (x j)) * bf p (x i) := by ring
    _ = wt p (Function.update x i a) * bf p b * bf p (x i) := by rw [h2]
    _ = (wt p (Function.update x i a) * bf p (x i)) * bf p b := by ring
    _ = wt p x * bf p a * bf p b := by rw [h1]
    _ = _ := by ring

/-- Predicates of the complement of `{i,j}`. -/
def IndepOf2 (Φ : Word n → Prop) (i j : Fin n) : Prop :=
  ∀ x a b, Φ (upd2 x i j a b) ↔ Φ x

/-- Mass transport between two patterns inside a fibre class. -/
lemma W_patch_ratio (p : ℝ) (hij : i ≠ j) (S : Finset (Word n)) (Φ : Word n → Prop)
    [DecidablePred Φ] (hΦ : IndepOf2 Φ i j) (a b a' b' : Bool)
    (h1 : ∀ x ∈ S, Φ x → upd2 x i j a' b' ∈ S) (h2 : ∀ x ∈ S, Φ x → upd2 x i j a b ∈ S) :
    W p (S.filter fun x => Φ x ∧ x i = a ∧ x j = b) * (bf p a' * bf p b')
      = W p (S.filter fun x => Φ x ∧ x i = a' ∧ x j = b') * (bf p a * bf p b) := by
  symm
  refine W_bij_scale p (fun x => upd2 x i j a' b') (fun x => upd2 x i j a b) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hxS, hΦx, _, _⟩ := mem_filter.1 hx
    exact mem_filter.2 ⟨h1 x hxS hΦx, (hΦ x a' b').2 hΦx, upd2_i hij _ _ _, upd2_j _ _ _ _ _⟩
  · intro x hx
    obtain ⟨hxS, hΦx, _, _⟩ := mem_filter.1 hx
    exact mem_filter.2 ⟨h2 x hxS hΦx, (hΦ x a b).2 hΦx, upd2_i hij _ _ _, upd2_j _ _ _ _ _⟩
  · intro x hx
    obtain ⟨_, _, hxa, hxb⟩ := mem_filter.1 hx
    rw [upd2_upd2 hij, ← hxa, ← hxb, upd2_self hij]
  · intro x hx
    obtain ⟨_, _, hxa, hxb⟩ := mem_filter.1 hx
    rw [upd2_upd2 hij, ← hxa, ← hxb, upd2_self hij]
  · intro x hx
    obtain ⟨_, _, hxa, hxb⟩ := mem_filter.1 hx
    have := wt_upd2_mul p hij x a' b'
    rw [hxa, hxb] at this; exact this

/-- Single-coordinate analogue. -/
lemma W_flip_ratio (p : ℝ) (S : Finset (Word n)) (i : Fin n) (Φ : Word n → Prop)
    [DecidablePred Φ] (hΦ : IndepOf Φ i) (a a' : Bool)
    (h1 : ∀ x ∈ S, Φ x → Function.update x i a' ∈ S) (h2 : ∀ x ∈ S, Φ x → Function.update x i a ∈ S) :
    W p (S.filter fun x => Φ x ∧ x i = a) * bf p a'
      = W p (S.filter fun x => Φ x ∧ x i = a') * bf p a := by
  symm
  refine W_bij_scale p (fun x => Function.update x i a') (fun x => Function.update x i a) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hxS, hΦx, _⟩ := mem_filter.1 hx
    exact mem_filter.2 ⟨h1 x hxS hΦx, (hΦ x a').2 hΦx, by simp⟩
  · intro x hx
    obtain ⟨hxS, hΦx, _⟩ := mem_filter.1 hx
    exact mem_filter.2 ⟨h2 x hxS hΦx, (hΦ x a).2 hΦx, by simp⟩
  · intro x hx
    obtain ⟨_, _, hxa⟩ := mem_filter.1 hx
    simp only [Function.update_idem]; rw [← hxa, Function.update_eq_self]
  · intro x hx
    obtain ⟨_, _, hxa⟩ := mem_filter.1 hx
    simp only [Function.update_idem]; rw [← hxa, Function.update_eq_self]
  · intro x hx
    obtain ⟨_, _, hxa⟩ := mem_filter.1 hx
    have := wt_update_mul p x i a'
    rw [hxa] at this; exact this

end upd2

/-! ### Fibres of singleton and pair marks -/

/-- The fibre of a singleton mark `i` at `x` is the full reference support `{0,1}`. -/
def fullS (S : Finset (Word n)) (i : Fin n) (x : Word n) : Prop :=
  Function.update x i false ∈ S ∧ Function.update x i true ∈ S

/-- The fibre of a pair mark `{i,j}` at `x` contains the reference support `{01,10,11}`. -/
def fullP (S : Finset (Word n)) (i j : Fin n) (x : Word n) : Prop :=
  upd2 x i j false true ∈ S ∧ upd2 x i j true false ∈ S ∧ upd2 x i j true true ∈ S

instance (S : Finset (Word n)) (i : Fin n) : DecidablePred (fullS S i) := fun _ => by
  unfold fullS; infer_instance

instance (S : Finset (Word n)) (i j : Fin n) : DecidablePred (fullP S i j) := fun _ => by
  unfold fullP; infer_instance

lemma fullS_indep (S : Finset (Word n)) (i : Fin n) : IndepOf (fullS S i) i := by
  intro x b; simp [fullS, Function.update_idem]

lemma fullP_indep {i j : Fin n} (hij : i ≠ j) (S : Finset (Word n)) : IndepOf2 (fullP S i j) i j := by
  intro x a b; simp [fullP, upd2_upd2 hij]

lemma fullP_swap {i j : Fin n} (hij : i ≠ j) (S : Finset (Word n)) (x : Word n) :
    fullP S i j x ↔ fullP S j i x := by
  simp only [fullP, upd2_swap hij x]; tauto

/-- Proper-fibre (penalty) mass of a singleton mark. -/
noncomputable def eS (p : ℝ) (S : Finset (Word n)) (i : Fin n) : ℝ :=
  W p (S.filter fun x => ¬ fullS S i x)

/-- Proper-fibre (penalty) mass of a pair mark. -/
noncomputable def eP (p : ℝ) (S : Finset (Word n)) (i j : Fin n) : ℝ :=
  W p (S.filter fun x => ¬ fullP S i j x)

lemma eP_swap {i j : Fin n} (hij : i ≠ j) (p : ℝ) (S : Finset (Word n)) : eP p S i j = eP p S j i := by
  unfold eP; congr 1; ext x; simp [fullP_swap hij]

/-- A mark missed by the test keeps its penalty mass in expectation (complement invariance). -/
lemma eS_split (p : ℝ) (S : Finset (Word n)) {T : Finset (Fin n)} {i : Fin n} (hi : i ∉ T) :
    eS p S i = eS p (negS S T) i + eS p (posS S T) i := by
  unfold eS
  have hoff : ∀ (x : Word n) (b : Bool), ∀ k ∈ T, Function.update x i b k = x k := fun x b k hk =>
    Function.update_of_ne (fun e : k = i => hi (e ▸ hk)) _ _
  have hn : (negS S T).filter (fun x => ¬ fullS (negS S T) i x)
      = negS (S.filter fun x => ¬ fullS S i x) T := by
    ext x
    rw [mem_filter, mem_negS, mem_negS, mem_filter]
    unfold fullS
    constructor
    · rintro ⟨⟨hx, h0⟩, hf⟩
      refine ⟨⟨hx, fun h => hf ⟨mem_negS.2 ⟨h.1, ?_⟩, mem_negS.2 ⟨h.2, ?_⟩⟩⟩, h0⟩ <;>
      · intro k hk; rw [hoff x _ k hk]; exact h0 k hk
    · rintro ⟨⟨hx, hf⟩, h0⟩
      exact ⟨⟨hx, h0⟩, fun h => hf ⟨(mem_negS.1 h.1).1, (mem_negS.1 h.2).1⟩⟩
  have hp : (posS S T).filter (fun x => ¬ fullS (posS S T) i x)
      = posS (S.filter fun x => ¬ fullS S i x) T := by
    ext x
    rw [mem_filter, mem_posS, mem_posS, mem_filter]
    unfold fullS
    constructor
    · rintro ⟨⟨hx, k, hk, hxk⟩, hf⟩
      refine ⟨⟨hx, fun h => hf ⟨mem_posS.2 ⟨h.1, k, hk, ?_⟩, mem_posS.2 ⟨h.2, k, hk, ?_⟩⟩⟩,
        k, hk, hxk⟩ <;> rwa [hoff x _ k hk]
    · rintro ⟨⟨hx, hf⟩, k, hk, hxk⟩
      exact ⟨⟨hx, k, hk, hxk⟩, fun h => hf ⟨(mem_posS.1 h.1).1, (mem_posS.1 h.2).1⟩⟩
  rw [hn, hp, W_split]

lemma eP_split (p : ℝ) (S : Finset (Word n)) {T : Finset (Fin n)} {i j : Fin n}
    (hi : i ∉ T) (hj : j ∉ T) :
    eP p S i j = eP p (negS S T) i j + eP p (posS S T) i j := by
  unfold eP
  have hoff : ∀ x a b, ∀ k ∈ T, upd2 x i j a b k = x k := fun x a b k hk =>
    upd2_other (fun e : k = i => hi (e ▸ hk)) (fun e : k = j => hj (e ▸ hk)) x a b
  have hn : (negS S T).filter (fun x => ¬ fullP (negS S T) i j x)
      = negS (S.filter fun x => ¬ fullP S i j x) T := by
    ext x
    rw [mem_filter, mem_negS, mem_negS, mem_filter]
    unfold fullP
    constructor
    · rintro ⟨⟨hx, h0⟩, hf⟩
      refine ⟨⟨hx, fun h => hf ⟨mem_negS.2 ⟨h.1, ?_⟩, mem_negS.2 ⟨h.2.1, ?_⟩,
        mem_negS.2 ⟨h.2.2, ?_⟩⟩⟩, h0⟩ <;>
      · intro k hk; rw [hoff x _ _ k hk]; exact h0 k hk
    · rintro ⟨⟨hx, hf⟩, h0⟩
      exact ⟨⟨hx, h0⟩, fun h => hf ⟨(mem_negS.1 h.1).1, (mem_negS.1 h.2.1).1,
        (mem_negS.1 h.2.2).1⟩⟩
  have hp : (posS S T).filter (fun x => ¬ fullP (posS S T) i j x)
      = posS (S.filter fun x => ¬ fullP S i j x) T := by
    ext x
    rw [mem_filter, mem_posS, mem_posS, mem_filter]
    unfold fullP
    constructor
    · rintro ⟨⟨hx, k, hk, hxk⟩, hf⟩
      refine ⟨⟨hx, fun h => hf ⟨mem_posS.2 ⟨h.1, k, hk, ?_⟩, mem_posS.2 ⟨h.2.1, k, hk, ?_⟩,
        mem_posS.2 ⟨h.2.2, k, hk, ?_⟩⟩⟩, k, hk, hxk⟩ <;> rwa [hoff x _ _ k hk]
    · rintro ⟨⟨hx, hf⟩, k, hk, hxk⟩
      exact ⟨⟨hx, k, hk, hxk⟩, fun h => hf ⟨(mem_posS.1 h.1).1, (mem_posS.1 h.2.1).1,
        (mem_posS.1 h.2.2).1⟩⟩
  rw [hn, hp, W_split]

lemma eS_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset (Word n)) (i : Fin n) :
    0 ≤ eS p S i := W_nonneg hp0 hp1 _

lemma eP_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset (Word n)) (i j : Fin n) :
    0 ≤ eP p S i j := W_nonneg hp0 hp1 _

lemma eS_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset (Word n)) (i : Fin n) :
    eS p S i ≤ W p S := W_mono hp0 hp1 (filter_subset _ _)

lemma eP_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset (Word n)) (i j : Fin n) :
    eP p S i j ≤ W p S := W_mono hp0 hp1 (filter_subset _ _)

end InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTesting
