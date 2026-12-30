import InfoTheory.PaperProofs.ShannonCapacityOddCycleComplementsSupport.SubtreeDefs

/-!
# Separation of words and patterns over `[0, 2k] ∪ {*}`

`adjL k a b` is adjacency in `C_{2k+1}` for letters `a, b ∈ [0, 2k]`; `lsep k u v` says that some
common coordinate carries fixed, adjacent letters.  Generic lemmas for concatenation products.
-/

namespace InfoTheory.PaperProofs.ShannonCapacityOddCycleComplementsSupport.Subtree

/-- Adjacency of letters in `C_{2k+1}` (letters in `[0, 2k]`). -/
def adjL (k a b : ℕ) : Prop :=
  a + 1 = b ∨ b + 1 = a ∨ (a = 0 ∧ b = 2 * k) ∨ (a = 2 * k ∧ b = 0)

theorem adjL_symm {k a b : ℕ} (h : adjL k a b) : adjL k b a := by
  unfold adjL at *; omega

/-- Fixed separation of two words/patterns. -/
def lsep (k : ℕ) : List (Option ℕ) → List (Option ℕ) → Prop
  | some a :: u, some b :: v => adjL k a b ∨ lsep k u v
  | _ :: u, _ :: v => lsep k u v
  | _, _ => False

theorem lsep_cons {k : ℕ} (c c' : Option ℕ) (u v : List (Option ℕ)) :
    lsep k (c :: u) (c' :: v) ↔ ((∃ a b, c = some a ∧ c' = some b ∧ adjL k a b) ∨ lsep k u v) := by
  rcases c with _ | a <;> rcases c' with _ | b <;> simp [lsep]

theorem lsep_symm {k : ℕ} : ∀ {u v : List (Option ℕ)}, lsep k u v → lsep k v u
  | [], _, h => by simp [lsep] at h
  | _ :: _, [], h => by simp [lsep] at h
  | c :: u, c' :: v, h => by
    rw [lsep_cons] at h ⊢
    rcases h with ⟨a, b, ha, hb, hab⟩ | h
    · exact Or.inl ⟨b, a, hb, ha, adjL_symm hab⟩
    · exact Or.inr (lsep_symm h)

theorem lsep_append_left {k : ℕ} : ∀ {u u' : List (Option ℕ)} (v v' : List (Option ℕ)),
    u.length = u'.length → lsep k u u' → lsep k (u ++ v) (u' ++ v')
  | [], _, _, _, _, h => by simp [lsep] at h
  | _ :: _, [], _, _, _, h => by simp [lsep] at h
  | c :: u, c' :: u', v, v', hl, h => by
    simp only [List.cons_append]
    rw [lsep_cons] at h ⊢
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (lsep_append_left v v' (by simpa using hl) h)

theorem lsep_append_right {k : ℕ} : ∀ {u u' : List (Option ℕ)} {v v' : List (Option ℕ)},
    u.length = u'.length → lsep k v v' → lsep k (u ++ v) (u' ++ v')
  | [], [], _, _, _, h => by simpa using h
  | [], _ :: _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, hl, _ => by simp at hl
  | c :: u, c' :: u', v, v', hl, h => by
    simp only [List.cons_append]
    rw [lsep_cons]
    exact Or.inr (lsep_append_right (by simpa using hl) h)

/-- Every word of `A` is separated from every word of `B`. -/
def Cross (k : ℕ) (A B : List (List (Option ℕ))) : Prop := ∀ u ∈ A, ∀ v ∈ B, lsep k u v

theorem Cross.symm {k : ℕ} {A B : List (List (Option ℕ))} (h : Cross k A B) : Cross k B A :=
  fun u hu v hv => lsep_symm (h v hv u hu)

theorem mem_prod {A B : List (List (Option ℕ))} {w : List (Option ℕ)} :
    w ∈ prod A B ↔ ∃ u ∈ A, ∃ v ∈ B, w = u ++ v := by
  simp only [prod, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩; exact ⟨u, hu, v, hv, rfl⟩
  · rintro ⟨u, hu, v, hv, rfl⟩; exact ⟨u, hu, v, hv, rfl⟩

theorem length_prod (A B : List (List (Option ℕ))) :
    (prod A B).length = A.length * B.length := by
  induction A with
  | nil => simp [prod]
  | cons u A ih =>
    simp only [prod, List.flatMap_cons, List.length_append, List.length_map] at ih ⊢
    rw [ih, List.length_cons]; ring

theorem pairwise_prod {k n : ℕ} {A B : List (List (Option ℕ))}
    (hA : ∀ u ∈ A, u.length = n) (hpA : A.Pairwise (lsep k)) (hpB : B.Pairwise (lsep k)) :
    (prod A B).Pairwise (lsep k) := by
  unfold prod
  rw [List.pairwise_flatMap]
  refine ⟨fun u _ => ?_, ?_⟩
  · rw [List.pairwise_map]
    exact hpB.imp fun h => lsep_append_right rfl h
  · refine hpA.imp_of_mem fun {u u'} hu hu' h => ?_
    intro x hx y hy
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hx
    obtain ⟨v', -, rfl⟩ := List.mem_map.mp hy
    exact lsep_append_left _ _ ((hA u hu).trans (hA u' hu').symm) h

theorem cross_prod_left {k n : ℕ} {A A' B B' : List (List (Option ℕ))}
    (hA : ∀ u ∈ A, u.length = n) (hA' : ∀ u ∈ A', u.length = n) (h : Cross k A A') :
    Cross k (prod A B) (prod A' B') := by
  intro w hw w' hw'
  obtain ⟨u, hu, v, -, rfl⟩ := mem_prod.mp hw
  obtain ⟨u', hu', v', -, rfl⟩ := mem_prod.mp hw'
  exact lsep_append_left _ _ ((hA u hu).trans (hA' u' hu').symm) (h u hu u' hu')

theorem cross_prod_right {k n : ℕ} {A A' B B' : List (List (Option ℕ))}
    (hA : ∀ u ∈ A, u.length = n) (hA' : ∀ u ∈ A', u.length = n) (h : Cross k B B') :
    Cross k (prod A B) (prod A' B') := by
  intro w hw w' hw'
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_prod.mp hw
  obtain ⟨u', hu', v', hv', rfl⟩ := mem_prod.mp hw'
  exact lsep_append_right ((hA u hu).trans (hA' u' hu').symm) (h v hv v' hv')

theorem cross_append_left {k : ℕ} {A A' B : List (List (Option ℕ))}
    (h1 : Cross k A B) (h2 : Cross k A' B) : Cross k (A ++ A') B := by
  intro u hu v hv
  rcases List.mem_append.mp hu with hu | hu
  exacts [h1 u hu v hv, h2 u hu v hv]

theorem cross_append_right {k : ℕ} {A B B' : List (List (Option ℕ))}
    (h1 : Cross k A B) (h2 : Cross k A B') : Cross k A (B ++ B') := by
  intro u hu v hv
  rcases List.mem_append.mp hv with hv | hv
  exacts [h1 u hu v hv, h2 u hu v hv]

theorem pairwise_append_of_cross {k : ℕ} {A B : List (List (Option ℕ))}
    (hA : A.Pairwise (lsep k)) (hB : B.Pairwise (lsep k)) (h : Cross k A B) :
    (A ++ B).Pairwise (lsep k) :=
  List.pairwise_append.mpr ⟨hA, hB, fun u hu v hv => h u hu v hv⟩

/-- Sum over a `flatMap`. -/
theorem sum_map_flatMap {α β : Type*} (l : List α) (g : α → List β) (h : β → ℕ) :
    ((l.flatMap g).map h).sum = (l.map fun a => ((g a).map h).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]

theorem stars_append (u v : List (Option ℕ)) : stars (u ++ v) = stars u + stars v := by
  simp [stars, List.count_append]

theorem stars_eq_zero_of_some {u : List (Option ℕ)} (h : ∀ c ∈ u, c ≠ none) : stars u = 0 := by
  unfold stars
  exact List.count_eq_zero.mpr fun hm => h none hm rfl

theorem hit_append (k : ℕ) (u v : List (Option ℕ)) : hit k (u ++ v) = (hit k u || hit k v) := by
  simp [hit, List.any_append]

end InfoTheory.PaperProofs.ShannonCapacityOddCycleComplementsSupport.Subtree
