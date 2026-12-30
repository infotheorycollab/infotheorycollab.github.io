import Mathlib

/-!
# Unrestricted pairwise group testing: the model

Adaptive zero-error OR-testing of `n` i.i.d. Bernoulli(`p`) items.

* A word `x : Fin n → Bool` is the defect vector (`true` = defective).
* `wt p x` is its prior probability, `W p S` the prior mass of a finite set of words.
* A deterministic procedure is a finite binary decision tree whose internal nodes test a pool
  `T ⊆ Fin n`; the answer is the Boolean OR of the pooled bits.
* `cost p S t` is the *unnormalized* expected number of tests of `t` started on the set `S`
  of words consistent with the history: `∑ x ∈ S, wt p x * depth t x` (`cost_eq_sum_depth`).
* `Identifies S t`: every leaf of `t` is reached by at most one word of `S`, i.e. the transcript
  determines the defect vector (zero error).
-/

namespace InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTesting

open Finset

variable {n : ℕ}

/-- Defect vectors. -/
abbrev Word (n : ℕ) := Fin n → Bool

/-- Bernoulli factor of one coordinate. -/
noncomputable def bf (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

/-- Prior probability of a word under the product Bernoulli(`p`) prior. -/
noncomputable def wt (p : ℝ) (x : Word n) : ℝ := ∏ i, bf p (x i)

/-- Prior mass of a finite set of words. -/
noncomputable def W (p : ℝ) (S : Finset (Word n)) : ℝ := ∑ x ∈ S, wt p x

/-- Words answering *negative* on pool `T`. -/
def negS (S : Finset (Word n)) (T : Finset (Fin n)) : Finset (Word n) :=
  S.filter (fun x => ∀ i ∈ T, x i = false)

/-- Words answering *positive* on pool `T`. -/
def posS (S : Finset (Word n)) (T : Finset (Fin n)) : Finset (Word n) :=
  S.filter (fun x => ∃ i ∈ T, x i = true)

/-- A test is informative on `S` when both answers occur. -/
def Informative (S : Finset (Word n)) (T : Finset (Fin n)) : Prop :=
  (negS S T).Nonempty ∧ (posS S T).Nonempty

/-- Deterministic adaptive OR-testing procedures (finite decision trees). -/
inductive Tree (n : ℕ) where
  | leaf : Tree n
  | node (T : Finset (Fin n)) (neg pos : Tree n) : Tree n

/-- Number of tests used by tree `t` on input `x`. -/
def depth : Tree n → Word n → ℕ
  | .leaf, _ => 0
  | .node T t0 t1, x => 1 + if (∀ i ∈ T, x i = false) then depth t0 x else depth t1 x

/-- Unnormalized expected cost of `t` on the consistent set `S`. -/
noncomputable def cost (p : ℝ) : Finset (Word n) → Tree n → ℝ
  | _, .leaf => 0
  | S, .node T t0 t1 => W p S + cost p (negS S T) t0 + cost p (posS S T) t1

/-- Zero-error identification of every word of `S` by the transcript of `t`. -/
def Identifies : Finset (Word n) → Tree n → Prop
  | S, .leaf => S.card ≤ 1
  | S, .node T t0 t1 => Identifies (negS S T) t0 ∧ Identifies (posS S T) t1

/-- The leaf reached by `x`, recorded as its answer transcript. -/
def transcript : Tree n → Word n → List Bool
  | .leaf, _ => []
  | .node T t0 t1, x =>
      if (∀ i ∈ T, x i = false) then false :: transcript t0 x else true :: transcript t1 x

/-! ### Basic facts -/

lemma bf_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) : 0 ≤ bf p b := by
  cases b <;> simp [bf] <;> linarith

lemma bf_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (b : Bool) : 0 < bf p b := by
  cases b <;> simp [bf] <;> linarith

lemma wt_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : Word n) : 0 ≤ wt p x :=
  Finset.prod_nonneg fun i _ => bf_nonneg hp0 hp1 _

lemma wt_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (x : Word n) : 0 < wt p x :=
  Finset.prod_pos fun i _ => bf_pos hp0 hp1 _

lemma W_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset (Word n)) : 0 ≤ W p S :=
  Finset.sum_nonneg fun x _ => wt_nonneg hp0 hp1 x

lemma W_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {S : Finset (Word n)} (hS : S.Nonempty) :
    0 < W p S :=
  Finset.sum_pos (fun x _ => wt_pos hp0 hp1 x) hS

lemma W_mono {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {S S' : Finset (Word n)} (h : S ⊆ S') :
    W p S ≤ W p S' :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun x _ _ => wt_nonneg hp0 hp1 x

lemma W_filter_add (p : ℝ) (S : Finset (Word n)) (P : Word n → Prop) [DecidablePred P] :
    W p (S.filter P) + W p (S.filter fun x => ¬ P x) = W p S := by
  unfold W; exact Finset.sum_filter_add_sum_filter_not S P _

lemma W_empty (p : ℝ) : W p (∅ : Finset (Word n)) = 0 := by simp [W]

lemma W_union {p : ℝ} {S S' : Finset (Word n)} (h : Disjoint S S') :
    W p (S ∪ S') = W p S + W p S' := by
  unfold W; exact Finset.sum_union h

/-- Splitting a set by a test. -/
lemma W_split (p : ℝ) (S : Finset (Word n)) (T : Finset (Fin n)) :
    W p (negS S T) + W p (posS S T) = W p S := by
  have : posS S T = S.filter fun x => ¬ ∀ i ∈ T, x i = false := by
    unfold posS; congr 1; ext x; simp
  rw [this]; exact W_filter_add p S _

lemma negS_subset (S : Finset (Word n)) (T : Finset (Fin n)) : negS S T ⊆ S := filter_subset _ _
lemma posS_subset (S : Finset (Word n)) (T : Finset (Fin n)) : posS S T ⊆ S := filter_subset _ _

lemma mem_negS {S : Finset (Word n)} {T : Finset (Fin n)} {x : Word n} :
    x ∈ negS S T ↔ x ∈ S ∧ ∀ i ∈ T, x i = false := mem_filter

lemma mem_posS {S : Finset (Word n)} {T : Finset (Fin n)} {x : Word n} :
    x ∈ posS S T ↔ x ∈ S ∧ ∃ i ∈ T, x i = true := mem_filter

lemma disjoint_negS_posS (S : Finset (Word n)) (T : Finset (Fin n)) :
    Disjoint (negS S T) (posS S T) := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  obtain ⟨_, h0⟩ := mem_negS.1 hx
  obtain ⟨_, i, hi, h1⟩ := mem_posS.1 hx'
  simp [h0 i hi] at h1

lemma negS_union_posS (S : Finset (Word n)) (T : Finset (Fin n)) :
    negS S T ∪ posS S T = S := by
  ext x; simp only [mem_union, mem_negS, mem_posS]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro hx
    by_cases h : ∀ i ∈ T, x i = false
    · exact Or.inl ⟨hx, h⟩
    · push_neg at h
      obtain ⟨i, hi, h⟩ := h
      exact Or.inr ⟨hx, i, hi, by simpa using h⟩

lemma posS_eq_self_of_negS_empty {S : Finset (Word n)} {T : Finset (Fin n)}
    (h : negS S T = ∅) : posS S T = S := by
  have := negS_union_posS S T; rwa [h, empty_union] at this

lemma negS_eq_self_of_posS_empty {S : Finset (Word n)} {T : Finset (Fin n)}
    (h : posS S T = ∅) : negS S T = S := by
  have := negS_union_posS S T; rwa [h, union_empty] at this

lemma cost_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ (t : Tree n) (S : Finset (Word n)), 0 ≤ cost p S t
  | .leaf, S => by simp [cost]
  | .node T t0 t1, S => by
      simp only [cost]
      have := W_nonneg hp0 hp1 S
      have := cost_nonneg hp0 hp1 t0 (negS S T)
      have := cost_nonneg hp0 hp1 t1 (posS S T)
      linarith

/-- The unnormalized cost is the prior-weighted number of tests. -/
lemma cost_eq_sum_depth (p : ℝ) :
    ∀ (t : Tree n) (S : Finset (Word n)), cost p S t = ∑ x ∈ S, wt p x * (depth t x : ℝ)
  | .leaf, S => by simp [cost, depth]
  | .node T t0 t1, S => by
      simp only [cost, depth]
      rw [cost_eq_sum_depth p t0, cost_eq_sum_depth p t1]
      have hsplit : ∑ x ∈ S, wt p x *
          ((1 + if (∀ i ∈ T, x i = false) then depth t0 x else depth t1 x : ℕ) : ℝ)
          = W p S + ∑ x ∈ S, wt p x *
            (if (∀ i ∈ T, x i = false) then (depth t0 x : ℝ) else (depth t1 x : ℝ)) := by
        unfold W
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs <;> push_cast <;> ring
      rw [hsplit]
      simp_rw [mul_ite]
      rw [Finset.sum_ite]
      have e1 : S.filter (fun x => ∀ i ∈ T, x i = false) = negS S T := rfl
      have e2 : S.filter (fun x => ¬ ∀ i ∈ T, x i = false) = posS S T := by
        unfold posS; congr 1; ext x; simp
      rw [e1, e2]
      ring

/-- Identification is exactly injectivity of the transcript on `S` (zero-error decoding). -/
lemma identifies_iff_transcript :
    ∀ (t : Tree n) (S : Finset (Word n)),
      Identifies S t ↔ ∀ x ∈ S, ∀ y ∈ S, transcript t x = transcript t y → x = y
  | .leaf, S => by
      simp only [Identifies, transcript, forall_const]
      exact Finset.card_le_one
  | .node T t0 t1, S => by
      simp only [Identifies]
      rw [identifies_iff_transcript t0, identifies_iff_transcript t1]
      constructor
      · rintro ⟨h0, h1⟩ x hx y hy hxy
        simp only [transcript] at hxy
        by_cases hx0 : ∀ i ∈ T, x i = false <;> by_cases hy0 : ∀ i ∈ T, y i = false
        · rw [if_pos hx0, if_pos hy0, List.cons.injEq] at hxy
          exact h0 x (mem_negS.2 ⟨hx, hx0⟩) y (mem_negS.2 ⟨hy, hy0⟩) hxy.2
        · rw [if_pos hx0, if_neg hy0] at hxy; simp at hxy
        · rw [if_neg hx0, if_pos hy0] at hxy; simp at hxy
        · rw [if_neg hx0, if_neg hy0, List.cons.injEq] at hxy
          push_neg at hx0 hy0
          obtain ⟨i, hi, hxi⟩ := hx0; obtain ⟨j, hj, hyj⟩ := hy0
          exact h1 x (mem_posS.2 ⟨hx, i, hi, by simpa using hxi⟩)
            y (mem_posS.2 ⟨hy, j, hj, by simpa using hyj⟩) hxy.2
      · intro h
        refine ⟨fun x hx y hy hxy => ?_, fun x hx y hy hxy => ?_⟩
        · obtain ⟨hx, hx0⟩ := mem_negS.1 hx; obtain ⟨hy, hy0⟩ := mem_negS.1 hy
          exact h x hx y hy (by simp only [transcript]; rw [if_pos hx0, if_pos hy0, hxy])
        · obtain ⟨hx, i, hi, hxi⟩ := mem_posS.1 hx; obtain ⟨hy, j, hj, hyj⟩ := mem_posS.1 hy
          have hx0 : ¬ ∀ i ∈ T, x i = false := fun h => by simp [h i hi] at hxi
          have hy0 : ¬ ∀ i ∈ T, y i = false := fun h => by simp [h j hj] at hyj
          exact h x hx y hy (by simp only [transcript]; rw [if_neg hx0, if_neg hy0, hxy])

lemma identifies_mono :
    ∀ (t : Tree n) {S S' : Finset (Word n)}, S ⊆ S' → Identifies S' t → Identifies S t
  | .leaf, S, S', h, h' => le_trans (card_le_card h) h'
  | .node T t0 t1, S, S', h, h' => by
      refine ⟨identifies_mono t0 ?_ h'.1, identifies_mono t1 ?_ h'.2⟩
      · intro x hx; obtain ⟨hx, h0⟩ := mem_negS.1 hx; exact mem_negS.2 ⟨h hx, h0⟩
      · intro x hx; obtain ⟨hx, h0⟩ := mem_posS.1 hx; exact mem_posS.2 ⟨h hx, h0⟩

/-! ### Active coordinates and closed supports -/

/-- Coordinates not known to be zero on `S`. -/
def act (S : Finset (Word n)) : Finset (Fin n) := univ.filter fun i => ∃ x ∈ S, x i = true

lemma mem_act {S : Finset (Word n)} {i : Fin n} : i ∈ act S ↔ ∃ x ∈ S, x i = true := by
  simp [act]

/-- Reachable supports: the product prior conditioned on negative pools (known zeros) and on an
increasing set of positive constraints. Raising an active coordinate preserves feasibility. -/
def Closed (S : Finset (Word n)) : Prop :=
  ∀ x ∈ S, ∀ i ∈ act S, Function.update x i true ∈ S

lemma closed_univ : Closed (univ : Finset (Word n)) := fun _ _ _ _ => mem_univ _

lemma not_mem_act {S : Finset (Word n)} {i : Fin n} (h : i ∉ act S) {x : Word n} (hx : x ∈ S) :
    x i = false := by
  by_contra hc; exact h (mem_act.2 ⟨x, hx, by simpa using hc⟩)

lemma closed_posS {S : Finset (Word n)} (hS : Closed S) (T : Finset (Fin n)) :
    Closed (posS S T) := by
  intro x hx i hi
  obtain ⟨hxS, j, hj, hxj⟩ := mem_posS.1 hx
  obtain ⟨z, hz, hzi⟩ := mem_act.1 hi
  have hiS : i ∈ act S := mem_act.2 ⟨z, posS_subset S T hz, hzi⟩
  refine mem_posS.2 ⟨hS x hxS i hiS, j, hj, ?_⟩
  by_cases hij : j = i
  · subst hij; simp
  · simp [Function.update_of_ne hij, hxj]

lemma closed_negS {S : Finset (Word n)} (hS : Closed S) (T : Finset (Fin n)) :
    Closed (negS S T) := by
  intro x hx i hi
  obtain ⟨hxS, h0⟩ := mem_negS.1 hx
  obtain ⟨z, hz, hzi⟩ := mem_act.1 hi
  obtain ⟨hzS, hz0⟩ := mem_negS.1 hz
  have hiT : i ∉ T := fun h => by simp [hz0 i h] at hzi
  have hiS : i ∈ act S := mem_act.2 ⟨z, hzS, hzi⟩
  refine mem_negS.2 ⟨hS x hxS i hiS, fun j hj => ?_⟩
  have hji : j ≠ i := fun h => hiT (h ▸ hj)
  simp [Function.update_of_ne hji, h0 j hj]

lemma act_mono {S S' : Finset (Word n)} (h : S ⊆ S') : act S ⊆ act S' := by
  intro i hi; obtain ⟨x, hx, hxi⟩ := mem_act.1 hi; exact mem_act.2 ⟨x, h hx, hxi⟩

lemma act_posS {S : Finset (Word n)} (hS : Closed S) {T : Finset (Fin n)}
    (hne : (posS S T).Nonempty) : act (posS S T) = act S := by
  refine le_antisymm (act_mono (posS_subset S T)) fun i hi => ?_
  obtain ⟨x, hx⟩ := hne
  obtain ⟨hxS, j, hj, hxj⟩ := mem_posS.1 hx
  refine mem_act.2 ⟨Function.update x i true, mem_posS.2 ⟨hS x hxS i hi, j, hj, ?_⟩, by simp⟩
  by_cases hij : j = i
  · subst hij; simp
  · simp [Function.update_of_ne hij, hxj]

lemma act_negS {S : Finset (Word n)} (hS : Closed S) {T : Finset (Fin n)}
    (hne : (negS S T).Nonempty) : act (negS S T) = act S \ T := by
  ext i
  simp only [mem_sdiff]
  constructor
  · intro hi
    obtain ⟨z, hz, hzi⟩ := mem_act.1 hi
    obtain ⟨hzS, hz0⟩ := mem_negS.1 hz
    exact ⟨mem_act.2 ⟨z, hzS, hzi⟩, fun h => by simp [hz0 i h] at hzi⟩
  · rintro ⟨hi, hiT⟩
    obtain ⟨x, hx⟩ := hne
    obtain ⟨hxS, h0⟩ := mem_negS.1 hx
    refine mem_act.2 ⟨Function.update x i true, mem_negS.2 ⟨hS x hxS i hi, fun j hj => ?_⟩, by simp⟩
    have hji : j ≠ i := fun h => hiT (h ▸ hj)
    simp [Function.update_of_ne hji, h0 j hj]

/-- Known zeros can be dropped from a pool. -/
lemma negS_inter_act (S : Finset (Word n)) (T : Finset (Fin n)) :
    negS S (T ∩ act S) = negS S T := by
  ext x; simp only [mem_negS, mem_inter]
  constructor
  · rintro ⟨hx, h⟩; refine ⟨hx, fun i hi => ?_⟩
    by_cases ha : i ∈ act S
    · exact h i ⟨hi, ha⟩
    · exact not_mem_act ha hx
  · rintro ⟨hx, h⟩; exact ⟨hx, fun i hi => h i hi.1⟩

lemma posS_inter_act (S : Finset (Word n)) (T : Finset (Fin n)) :
    posS S (T ∩ act S) = posS S T := by
  ext x; simp only [mem_posS, mem_inter]
  constructor
  · rintro ⟨hx, i, hi, h⟩; exact ⟨hx, i, hi.1, h⟩
  · rintro ⟨hx, i, hi, h⟩; exact ⟨hx, i, ⟨hi, mem_act.2 ⟨x, hx, h⟩⟩, h⟩

/-! ### Weights under coordinate updates -/

lemma wt_update_mul (p : ℝ) (x : Word n) (i : Fin n) (b : Bool) :
    wt p (Function.update x i b) * bf p (x i) = wt p x * bf p b := by
  unfold wt
  rw [← Finset.mul_prod_erase univ _ (mem_univ i), ← Finset.mul_prod_erase univ _ (mem_univ i)]
  have : ∏ j ∈ univ.erase i, bf p (Function.update x i b j) = ∏ j ∈ univ.erase i, bf p (x j) :=
    Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
  rw [this]; simp; ring

/-- Transport of mass along a weight-scaling bijection. -/
lemma W_bij_scale (p : ℝ) {A B : Finset (Word n)} (φ ψ : Word n → Word n)
    (hφ : ∀ x ∈ A, φ x ∈ B) (hψ : ∀ y ∈ B, ψ y ∈ A)
    (hψφ : ∀ x ∈ A, ψ (φ x) = x) (hφψ : ∀ y ∈ B, φ (ψ y) = y)
    {a b : ℝ} (hw : ∀ x ∈ A, wt p (φ x) * a = wt p x * b) :
    W p B * a = W p A * b := by
  unfold W
  rw [Finset.sum_mul, Finset.sum_mul]
  symm
  refine Finset.sum_nbij' φ ψ hφ hψ hψφ hφψ ?_
  intro x hx; rw [hw x hx]

/-- Transport of mass along a weight-scaling injection. -/
lemma W_inj_scale_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {A B : Finset (Word n)}
    (φ : Word n → Word n) (hφ : ∀ x ∈ A, φ x ∈ B) (hinj : Set.InjOn φ A)
    {a b : ℝ} (ha : 0 ≤ a) (hw : ∀ x ∈ A, wt p (φ x) * a = wt p x * b) :
    W p A * b ≤ W p B * a := by
  unfold W
  rw [Finset.sum_mul, Finset.sum_mul]
  calc ∑ x ∈ A, wt p x * b = ∑ x ∈ A, wt p (φ x) * a := Finset.sum_congr rfl fun x hx => (hw x hx).symm
    _ = ∑ y ∈ A.image φ, wt p y * a :=
          (Finset.sum_image (f := fun y => wt p y * a) fun x hx y hy h => hinj hx hy h).symm
    _ ≤ ∑ y ∈ B, wt p y * a := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun y _ _ => mul_nonneg (wt_nonneg hp0 hp1 y) ha
      intro y hy; obtain ⟨x, hx, rfl⟩ := mem_image.1 hy; exact hφ x hx

/-- Independence of a predicate from coordinate `i`. -/
def IndepOf (E : Word n → Prop) (i : Fin n) : Prop := ∀ x b, E (Function.update x i b) ↔ E x

/-- Upward closure bounds every conditional zero probability by `q`:
`p · P(x_i = 0, E) ≤ q · P(x_i = 1, E)` for events `E` not depending on `x_i`. -/
lemma zero_mass_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {S : Finset (Word n)} (hS : Closed S)
    {i : Fin n} (hi : i ∈ act S) (E : Word n → Prop) [DecidablePred E] (hE : IndepOf E i) :
    W p (S.filter fun x => x i = false ∧ E x) * p
      ≤ W p (S.filter fun x => x i = true ∧ E x) * (1 - p) := by
  refine W_inj_scale_le hp0 hp1 (fun x => Function.update x i true) ?_ ?_ (by linarith) ?_
  · intro x hx; obtain ⟨hxS, hx0, hxE⟩ := mem_filter.1 hx
    exact mem_filter.2 ⟨hS x hxS i hi, by simp, (hE x true).2 hxE⟩
  · intro x hx y hy hxy
    have hx0 := (mem_filter.1 hx).2.1; have hy0 := (mem_filter.1 hy).2.1
    funext j
    by_cases hj : j = i
    · subst hj; rw [hx0, hy0]
    · have := congrFun hxy j; simpa [Function.update_of_ne hj] using this
  · intro x hx
    have hx0 := (mem_filter.1 hx).2.1
    have := wt_update_mul p x i true
    rw [hx0] at this; simpa [bf] using this

lemma zero_mass_le' {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {S : Finset (Word n)} (hS : Closed S)
    {i : Fin n} (hi : i ∈ act S) (E : Word n → Prop) [DecidablePred E] (hE : IndepOf E i) :
    W p (S.filter fun x => x i = false ∧ E x) ≤ (1 - p) * W p (S.filter E) := by
  have h := zero_mass_le hp0 hp1 hS hi E hE
  have hsplit : W p (S.filter fun x => x i = false ∧ E x) + W p (S.filter fun x => x i = true ∧ E x)
      = W p (S.filter E) := by
    rw [← W_filter_add p (S.filter E) (fun x => x i = false)]
    congr 1
    · congr 1; ext x; simp only [mem_filter]; tauto
    · congr 1; ext x; simp only [mem_filter, Bool.not_eq_false]; tauto
  nlinarith [W_nonneg hp0 hp1 (S.filter fun x => x i = false ∧ E x)]

/-- Successive conditioning: a pool of active items is negative with conditional
probability at most `q^k`, also inside any event not depending on the pooled coordinates. -/
lemma pool_zero_mass_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {S : Finset (Word n)} (hS : Closed S)
    (E : Word n → Prop) [DecidablePred E] :
    ∀ (T : Finset (Fin n)), T ⊆ act S → (∀ i ∈ T, IndepOf E i) →
      W p (S.filter fun x => E x ∧ ∀ i ∈ T, x i = false) ≤ (1 - p) ^ T.card * W p (S.filter E) := by
  intro T
  induction T using Finset.induction_on with
  | empty => intro _ _; simp
  | @insert i T hiT ih =>
    intro hsub hind
    have hi : i ∈ act S := hsub (mem_insert_self i T)
    have ih' := ih (fun j hj => hsub (mem_insert_of_mem hj)) (fun j hj => hind j (mem_insert_of_mem hj))
    let E' : Word n → Prop := fun x => E x ∧ ∀ j ∈ T, x j = false
    have hE' : IndepOf E' i := by
      intro x b
      simp only [E']
      rw [hind i (mem_insert_self i T) x b]
      apply and_congr_right; intro _
      apply forall₂_congr; intro j hj
      have hji : j ≠ i := fun h => hiT (h ▸ hj)
      simp [Function.update_of_ne hji]
    have key := zero_mass_le' hp0 hp1 hS hi E' hE'
    have e1 : (S.filter fun x => E x ∧ ∀ j ∈ insert i T, x j = false)
        = S.filter fun x => x i = false ∧ E' x := by
      ext x; simp only [mem_filter, mem_insert, E', forall_eq_or_imp]; tauto
    rw [e1, card_insert_of_notMem hiT, pow_succ]
    calc _ ≤ (1 - p) * W p (S.filter E') := key
      _ ≤ (1 - p) * ((1 - p) ^ T.card * W p (S.filter E)) :=
          mul_le_mul_of_nonneg_left ih' (by linarith)
      _ = _ := by ring

end InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTesting
