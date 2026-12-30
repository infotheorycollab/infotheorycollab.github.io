import InfoTheory.Bridge.ContinuityAndShearer

/-!
# Common labels in a postselected product space

Each message has several distinct witnesses. Observers see arbitrary, overlapping
coordinate sets. We account for the witness multiplicity by allocating a *single*
vector of entropy deficits to the coordinates, then construct simultaneous
packings by avoiding collisions in the active coordinates.
-/

open InfoTheory InfoTheory.Bridge Finset
namespace InfoTheory.PaperProofs.ArithmeticTensorCoding
noncomputable section

variable {n : ℕ}

/-- Extract nonnegative coordinate increments, tight on U. -/
private theorem increments {h : Finset (Fin n) → ℝ} (hp : IsPolymatroid n h)
    (U : Finset (Fin n)) :
    ∃ y : Fin n → ℝ, (∀ i, 0 ≤ y i) ∧ (∑ i ∈ U, y i) = h U ∧
      ∀ S ⊆ U, ∑ i ∈ S, y i ≤ h S := by
  induction U using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0, fun _ => le_rfl, by simp [hp.1], ?_⟩
    intro S hS
    simp [subset_empty.mp hS, hp.1]
  | @insert a U ha ih =>
    obtain ⟨y, hy, ht, hb⟩ := ih
    let z := Function.update y a (h (insert a U) - h U)
    have same : ∀ S : Finset (Fin n), a ∉ S → (∑ i ∈ S, z i) = ∑ i ∈ S, y i := by
      intro S hS
      exact sum_congr rfl fun i hi => Function.update_of_ne (show i ≠ a from
        fun e => hS (e ▸ hi)) _ _
    have za : z a = h (insert a U) - h U := Function.update_self ..
    refine ⟨z, ?_, ?_, ?_⟩
    · intro i
      by_cases e : i = a
      · rw [e, za]
        exact sub_nonneg.mpr (hp.2.1 _ _ (subset_insert ..))
      · simpa [z, e] using hy i
    · rw [sum_insert ha, za, same U ha, ht, sub_add_cancel]
    · intro S hS
      by_cases e : a ∈ S
      · have sub : S.erase a ⊆ U := by
          intro i hi
          exact (mem_insert.mp (hS (mem_erase.mp hi).2)).resolve_left (mem_erase.mp hi).1
        have hu : S ∪ U = insert a U := by
          ext i
          simp only [mem_union, mem_insert]
          exact ⟨fun h => h.elim (fun k => mem_insert.mp (hS k)) Or.inr,
            fun h => h.elim (fun k => Or.inl (k.symm ▸ e)) Or.inr⟩
        have hi : S ∩ U = S.erase a := by
          ext i
          simp only [mem_inter, mem_erase]
          exact ⟨fun h => ⟨fun k => ha (k ▸ h.2), h.1⟩,
            fun h => ⟨h.2, sub (mem_erase.mpr h)⟩⟩
        have hsub := hp.2.2 S U
        rw [hu, hi] at hsub
        rw [← add_sum_erase S z e, za, same _ (notMem_erase _ _)]
        linarith [hb _ sub]
      · rw [same S e]
        exact hb _ fun i hi => (mem_insert.mp (hS hi)).resolve_left fun k => e (k ▸ hi)

variable {A : Fin n → Type} [∀ i, Fintype (A i)]
    {M W : Type} [Fintype M] [Fintype W] [Nonempty M] [Nonempty W]

def view (S : Finset (Fin n)) (x : ∀ i, A i) : ∀ i : S, A i.val := fun i => x i.val

private theorem imageEntropy {B : Type} [Fintype B] [DecidableEq B] (f : W → B) :
    shannonEntropy (ProbDist.uniform.map f) ≤ log2 (Fintype.card (Set.range f)) := by
  classical
  let g : W → Set.range f := fun w => ⟨f w, w, rfl⟩
  have h := shannonEntropy_le_log2_card (ProbDist.uniform.map g)
  rw [← shannonEntropy_map_injective _ (Subtype.val_injective (p := fun b => b ∈ Set.range f)),
    map_comp_eq] at h
  exact h


private theorem logMean (u : M → ℝ) (hu : ∀ m, 0 < u m) {B : ℝ} (hB : 0 < B)
    (hb : ∑ m, u m ≤ B) :
    (∑ m, log2 (u m)) / Fintype.card M ≤ log2 B - log2 (Fintype.card M) := by
  have hm : (0 : ℝ) < Fintype.card M := by positivity
  let t := B / (Fintype.card M : ℝ)
  have ht : 0 < t := div_pos hB hm
  have b : ∑ m, (Real.log (u m) - Real.log t) ≤ ∑ m, (u m / t - 1) := by
    apply sum_le_sum
    intro m _
    rw [← Real.log_div (hu m).ne' ht.ne']
    exact Real.log_le_sub_one_of_pos (div_pos (hu m) ht)
  rw [sum_sub_distrib, sum_sub_distrib, ← sum_div, sum_const, sum_const, card_univ,
    nsmul_eq_mul, nsmul_eq_mul, mul_one] at b
  have d : (∑ m, u m) / t ≤ Fintype.card M := by
    rw [div_le_iff₀ ht, show (Fintype.card M : ℝ) * t = B from mul_div_cancel₀ _ hm.ne']
    exact hb
  have e : (∑ m, Real.log (u m)) ≤ Fintype.card M * Real.log t := by linarith
  unfold log2
  rw [← sum_div, ← sub_div, ← Real.log_div hB.ne' hm.ne', div_right_comm]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ hm).mpr (by rw [mul_comm]; exact e))
    (Real.log_nonneg (by norm_num))

def bits (A : Fin n → Type) [∀ i, Fintype (A i)] (i : Fin n) : ℝ :=
  log2 (Fintype.card (A i))

private theorem projectionBits [∀ i, Nonempty (A i)] (S : Finset (Fin n)) :
    log2 (Fintype.card (∀ i : S, A i.val)) = ∑ i ∈ S, bits A i := by
  classical
  unfold bits log2
  rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod (fun i _ => by positivity), Finset.sum_div]
  exact sum_attach S (fun i => Real.log (Fintype.card (A i) : ℝ) / Real.log 2)

def profile (f : M → W → ∀ i, A i) (S : Finset (Fin n)) : ℝ :=
  (∑ m, subsetEntropy (ProbDist.uniform.map (f m)) S) / Fintype.card M

private theorem poly (f : M → W → ∀ i, A i) : IsPolymatroid n (profile f) := by
  have p (m : M) := subsetEntropy_isPolymatroid (ProbDist.uniform.map (f m))
  refine ⟨?_, ?_, ?_⟩
  · unfold profile
    simp [fun m => (p m).1]
  · intro S T h
    exact div_le_div_of_nonneg_right (sum_le_sum fun m _ => (p m).2.1 S T h) (by positivity)
  · intro S T
    unfold profile
    rw [← add_div, ← add_div, ← sum_add_distrib, ← sum_add_distrib]
    exact div_le_div_of_nonneg_right (sum_le_sum fun m _ => (p m).2.2 S T) (by positivity)

variable [∀ i, Nonempty (A i)]

private theorem projected (f : M → W → ∀ i, A i) (S : Finset (Fin n)) :
    profile f S ≤ ∑ i ∈ S, bits A i := by
  rw [← projectionBits (A := A), profile, div_le_iff₀ (by positivity : (0 : ℝ) < Fintype.card M),
    mul_comm, ← nsmul_eq_mul, ← card_univ, ← sum_const]
  exact sum_le_sum fun m _ => shannonEntropy_le_log2_card _

/-- The observer sees at most L candidate labels for each projection. A tag
indexes a label within that list and may depend on the observed symbols. -/
def ListBound (f : M → W → ∀ i, A i) (S : Finset (Fin n)) (L : ℕ) : Prop :=
  ∃ tag : M → (∀ i : S, A i.val) → Fin L,
    ∀ m m' w w', view S (f m w) = view S (f m' w') →
      tag m (view S (f m w)) = tag m' (view S (f m' w')) → m = m'

private theorem listBoundBits (f : M → W → ∀ i, A i) {S : Finset (Fin n)}
    {L : ℕ} (hL : 0 < L) (h : ListBound f S L) :
    profile f S ≤ (∑ i ∈ S, bits A i) + log2 L - log2 (Fintype.card M) := by
  classical
  obtain ⟨tag, ht⟩ := h
  let g := fun m => view S ∘ f m
  let D := fun m => Set.range (g m)
  let B := ∀ i : S, A i.val
  let enc : (Σ m, D m) → B × Fin L := fun p => (p.2.val, tag p.1 p.2.val)
  have he : Function.Injective enc := by
    rintro ⟨m, x, w, rfl⟩ ⟨m', x', w', rfl⟩ e
    obtain rfl := ht m m' w w' (congrArg Prod.fst e) (congrArg Prod.snd e)
    exact congrArg (Sigma.mk m) (Subtype.ext (congrArg Prod.fst e))
  have bound := Fintype.card_le_of_injective _ he
  rw [Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin] at bound
  have hb : ∑ m, (Fintype.card (D m) : ℝ) ≤ (Fintype.card B : ℝ) * L := by exact_mod_cast bound
  have hm := logMean (fun m => (Fintype.card (D m) : ℝ)) (fun _ => by positivity)
    (by positivity) hb
  rw [← projectionBits (A := A)]
  unfold log2 at hm ⊢
  rw [Real.log_mul (by positivity) (by positivity), add_div] at hm
  refine le_trans ?_ hm
  unfold profile
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun m _ => ?_
  unfold subsetEntropy
  rw [map_comp_eq]
  exact imageEntropy (g m)

/-- Simultaneous allocation for all list observers. The saved coordinates
account exactly for the logarithm of the number of witnesses per message. -/
theorem allocation (f : M → W → ∀ i, A i) (hf : ∀ m, Function.Injective (f m)) :
    ∃ x : Fin n → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ bits A i) ∧
      (∑ i, x i) = (∑ i, bits A i) - log2 (Fintype.card W) ∧
      ∀ S L, 0 < L → ListBound f S L →
        log2 (Fintype.card M) ≤ log2 L + ∑ i ∈ S, x i := by
  obtain ⟨y, hy, ht, hb⟩ := increments (poly f) univ
  have full : profile f univ = log2 (Fintype.card W) := by
    have c (m : M) : subsetEntropy (ProbDist.uniform.map (f m)) univ = log2 (Fintype.card W) := by
      rw [subsetEntropy_univ, shannonEntropy_map_injective _ (hf m)]
      exact (shannonEntropy_eq_log2_card_iff _).mpr rfl
    unfold profile
    simp_rw [c]
    rw [sum_const, card_univ, nsmul_eq_mul, mul_comm, mul_div_cancel_right₀ _ (by positivity)]
  refine ⟨fun i => bits A i - y i, ?_, ?_, ?_⟩
  · intro i
    have a := (hb {i} (subset_univ _)).trans (projected f _)
    simp only [sum_singleton] at a
    exact ⟨sub_nonneg.mpr a, sub_le_self _ (hy i)⟩
  · rw [sum_sub_distrib, ht, full]
  · intro S L hL hl
    rw [sum_sub_distrib]
    linarith [(hb S (subset_univ _)).trans (listBoundBits f hL hl)]

variable {I : Type} [Fintype I]

omit [∀ i, Nonempty (A i)] in
private theorem cylinder [∀ i, DecidableEq (A i)] (S : Finset (Fin n)) (x : ∀ i, A i) :
    #(univ.filter fun y => view S y = view S x) ≤
      Fintype.card (∀ i : ↥(Sᶜ), A i.val) := by
  let D := univ.filter fun y => view S y = view S x
  have inj : Function.Injective (fun y : D => view Sᶜ y.val) := by
    intro y z h
    apply Subtype.ext
    funext i
    by_cases e : i ∈ S
    · have hy := (mem_filter.mp y.property).2
      have hz := (mem_filter.mp z.property).2
      exact congrFun (hy.trans hz.symm) ⟨i, e⟩
    · exact congrFun h ⟨i, mem_compl.mpr e⟩
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective _ inj

omit [Nonempty M] in
/-- Greedy selection with arbitrary observer side information. Only the
number of OTHER messages with the same tag enters each collision budget. -/
private theorem greedy [DecidableEq M] (S : I → Finset (Fin n)) (L : I → ℕ)
    (tag : ∀ j, M → Fin (L j))
    (limit : ∀ m, (∑ j, #(univ.filter fun m' => m' ≠ m ∧ tag j m' = tag j m) *
      Fintype.card (∀ i : ↥((S j)ᶜ), A i.val)) < Fintype.card (∀ i, A i))
    (U : Finset M) :
    ∃ g : M → ∀ i, A i, ∀ j, ∀ m ∈ U, ∀ m' ∈ U, tag j m = tag j m' →
      view (S j) (g m) = view (S j) (g m') → m = m' := by
  classical
  induction U using Finset.induction_on with
  | empty => exact ⟨fun _ _ => Classical.arbitrary _, by simp⟩
  | @insert a U ha ih =>
    obtain ⟨g, hg⟩ := ih
    let peers := fun j => univ.filter fun m => m ≠ a ∧ tag j m = tag j a
    let bad := fun j m => univ.filter fun y => view (S j) y = view (S j) (g m)
    let B := univ.biUnion fun j => (peers j).biUnion (bad j)
    have small : #B < Fintype.card (∀ i, A i) := by
      refine lt_of_le_of_lt card_biUnion_le (lt_of_le_of_lt ?_ (limit a))
      apply sum_le_sum
      intro j _
      refine le_trans card_biUnion_le ?_
      simpa only [sum_const, smul_eq_mul] using
        (sum_le_sum (s := peers j) fun m _ => cylinder (S j) (g m))
    obtain ⟨x, hx⟩ : ∃ x, x ∉ B := by
      by_contra! h
      have eq : B = univ := eq_univ_of_forall h
      simp [eq] at small
    have fresh (j : I) (m : M) (hm : m ∈ U) (he : tag j m = tag j a) :
        view (S j) x ≠ view (S j) (g m) := by
      intro e
      apply hx
      exact mem_biUnion.mpr ⟨j, mem_univ _, mem_biUnion.mpr
        ⟨m, mem_filter.mpr ⟨mem_univ _, fun q => ha (q ▸ hm), he⟩,
          mem_filter.mpr ⟨mem_univ _, e⟩⟩⟩
    refine ⟨Function.update g a x, ?_⟩
    intro j m hm m' hm' ht hv
    rcases mem_insert.mp hm with rfl | h
    · rcases mem_insert.mp hm' with e | h'
      · exact e.symm
      · have ne : m' ≠ m := fun e => ha (e ▸ h')
        rw [Function.update_self, Function.update_of_ne ne] at hv
        exact False.elim (fresh j _ h' ht.symm hv)
    · have ne : m ≠ a := fun e => ha (e ▸ h)
      rw [Function.update_of_ne ne] at hv
      rcases mem_insert.mp hm' with rfl | h'
      · rw [Function.update_self] at hv
        exact False.elim (fresh j _ h ht hv.symm)
      · rw [Function.update_of_ne (show m' ≠ a from fun e => ha (e ▸ h'))] at hv
        exact hg j _ h _ h' ht hv

omit [Nonempty M] in
/-- Product-alphabet packing. Include an observer of all coordinates with
a constant tag to guarantee that the messages have disjoint witness sets. -/
theorem packing [DecidableEq M] (S : I → Finset (Fin n)) (L : I → ℕ)
    (tag : ∀ j, M → Fin (L j))
    (all : ∃ j, S j = univ ∧ ∀ m m', tag j m = tag j m')
    (limit : ∀ m, (∑ j, #(univ.filter fun m' => m' ≠ m ∧ tag j m' = tag j m) *
      Fintype.card (∀ i : ↥((S j)ᶜ), A i.val)) < Fintype.card (∀ i, A i))
    (B : Fin n → Type) :
    ∃ f : M → (∀ i, B i) → ∀ i, A i × B i,
      Function.Injective (fun p : M × (∀ i, B i) => f p.1 p.2) ∧
      (∀ j m m' w w', tag j m = tag j m' →
        view (S j) (f m w) = view (S j) (f m' w') → m = m') ∧
      ∀ j, ListBound f (S j) (L j) := by
  obtain ⟨g, hg⟩ := greedy S L tag limit univ
  let f := fun (m : M) (w : ∀ i, B i) i => (g m i, w i)
  have reads (j : I) (m m' : M) (w w' : ∀ i, B i) (e : tag j m = tag j m')
      (h : view (S j) (f m w) = view (S j) (f m' w')) : m = m' :=
    hg j m (mem_univ _) m' (mem_univ _) e
      (funext fun i => congrArg Prod.fst (congrFun h i))
  refine ⟨f, ?_, reads, ?_⟩
  · rintro ⟨m, w⟩ ⟨m', w'⟩ h
    obtain ⟨j, _, ht⟩ := all
    apply Prod.ext
    · exact hg j m (mem_univ _) m' (mem_univ _) (ht m m')
        (funext fun i => congrArg Prod.fst (congrFun h i.val))
    · exact funext fun i => congrArg Prod.snd (congrFun h i)
  · intro j
    refine ⟨fun m _ => tag j m, ?_⟩
    intro m m' w w' h e
    exact reads j m m' w w' e h

/-- Binary packet, with the indicated number of bits. -/
abbrev Packet (k : ℕ) := Fin (2 ^ k)

private theorem packetBits (c : Fin n → ℕ) (i : Fin n) :
    bits (fun j => Packet (c j)) i = c i := by
  unfold bits Packet log2
  rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  exact mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne'

omit [∀ i, Nonempty (A i)] in
private theorem card_split (S : Finset (Fin n)) :
    Fintype.card (∀ i : S, A i.val) * Fintype.card (∀ i : ↥(Sᶜ), A i.val) =
      Fintype.card (∀ i, A i) := by
  classical
  rw [Fintype.card_pi, Fintype.card_pi, Fintype.card_pi]
  exact (congrArg₂ (· * ·) (prod_attach S (fun i => Fintype.card (A i)))
    (prod_attach Sᶜ (fun i => Fintype.card (A i)))).trans (prod_mul_prod_compl _ _)

private theorem cardinal_le {a b l : ℕ} (ha : 0 < a) (hb : 0 < b) (hl : 0 < l)
    (h : log2 a ≤ log2 l + log2 b) : a ≤ l * b := by
  unfold log2 at h
  rw [← add_div, ← Real.log_mul (by positivity) (by positivity)] at h
  have le := (div_le_div_iff_of_pos_right (Real.log_pos one_lt_two)).mp h
  have le' := (Real.log_le_log_iff (by positivity) (by positivity)).mp le
  exact_mod_cast le'

/-- Recode an arbitrary list layout in the same binary packet sizes.
The new tags may have unequal fibers. The budget uses a sum of conflicts
weighted by the list limits in the old layout. -/
theorem redesign {N : Type} [Fintype N] [DecidableEq N]
    (c : Fin n → ℕ) (f : M → W → ∀ i, Packet (c i)) (hf : ∀ m, Function.Injective (f m))
    (S : I → Finset (Fin n)) (L : I → ℕ) (pos : ∀ j, 0 < L j)
    (old : ∀ j, ListBound f (S j) (L j)) (tag : ∀ j, N → Fin (L j))
    (all : ∃ j, S j = univ ∧ ∀ m m', tag j m = tag j m')
    (cost : ∀ m, (∑ j, #(univ.filter fun m' => m' ≠ m ∧ tag j m' = tag j m) * L j)
      < Fintype.card M) :
    ∃ a : Fin n → ℕ, (∀ i, a i ≤ c i) ∧
      log2 (Fintype.card W) ≤ n + ∑ i, ((c i - a i : ℕ) : ℝ) ∧
      ∃ g : N → (∀ i, Packet (c i - a i)) → ∀ i, Packet (a i) × Packet (c i - a i),
        Function.Injective (fun p : N × (∀ i, Packet (c i - a i)) => g p.1 p.2) ∧
        (∀ j m m' w w', tag j m = tag j m' →
          view (S j) (g m w) = view (S j) (g m' w') → m = m') ∧
        ∀ j, ListBound g (S j) (L j) := by
  classical
  obtain ⟨x, hx, total, limits⟩ := allocation f hf
  simp_rw [packetBits] at hx total
  let a i := ⌈x i⌉₊
  have ac (i) : a i ≤ c i := Nat.ceil_le.mpr (hx i).2
  refine ⟨a, ac, ?_, ?_⟩
  · have h : (∑ i, (a i : ℝ)) ≤ ∑ i, (x i + 1) :=
      sum_le_sum fun i _ => (Nat.ceil_lt_add_one (hx i).1).le
    rw [sum_add_distrib, total, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
    simp_rw [fun i => Nat.cast_sub (R := ℝ) (ac i)]
    rw [sum_sub_distrib]
    linarith
  · let P := fun i => Packet (a i)
    have fits (j : I) : Fintype.card M ≤ L j * Fintype.card (∀ i : S j, P i.val) := by
      refine cardinal_le Fintype.card_pos Fintype.card_pos (pos j) ?_
      rw [projectionBits (A := P)]
      refine (limits _ _ (pos j) (old j)).trans (add_le_add_right ?_ _)
      apply sum_le_sum
      intro i _
      rw [show bits P i = (a i : ℝ) from packetBits a i]
      exact Nat.le_ceil (x i)
    apply packing (A := P) S L tag all
    intro m
    let d := fun j => #(univ.filter fun m' => m' ≠ m ∧ tag j m' = tag j m)
    let q := Fintype.card (∀ i, P i)
    have qpos : 0 < q := Fintype.card_pos
    have h := Nat.mul_lt_mul_of_pos_right (cost m) qpos
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (Fintype.card M))
    refine lt_of_le_of_lt ?_ h
    rw [mul_sum, sum_mul]
    apply sum_le_sum
    intro j _
    let b := Fintype.card (∀ i : ↥((S j)ᶜ), P i.val)
    calc
      Fintype.card M * (d j * b) ≤
          (L j * Fintype.card (∀ i : S j, P i.val)) * (d j * b) :=
        Nat.mul_le_mul_right _ (fits j)
      _ = d j * L j * (Fintype.card (∀ i : S j, P i.val) * b) := by ring
      _ = d j * L j * q := congrArg ((d j * L j) * ·) (card_split (A := P) (S j))


end
end InfoTheory.PaperProofs.ArithmeticTensorCoding

open Lean InfoTheory.PaperProofs.ArithmeticTensorCoding in
run_cmd do
  for result in [``allocation, ``packing, ``redesign] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
