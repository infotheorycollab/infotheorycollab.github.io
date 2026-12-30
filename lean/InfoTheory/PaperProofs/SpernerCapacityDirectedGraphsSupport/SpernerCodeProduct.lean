import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.SelfBounding

/-! Deterministic product and padding properties used in Theorem 5. -/

noncomputable section

open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

open InfoTheory InfoTheory.Problems.SpernerCapacityDirectedGraphs

/-! ### 2. Deterministic supermultiplicativity, padding monotonicity, and `W_2(T) ≥ t` -/

/-- Supermultiplicativity: `W_a(D) * W_b(D) ≤ W_{a + b}(D)`. -/
theorem spernerMaxCode_supermult {V : Type*} [Fintype V] (D : DiGraph V) (a b : ℕ) :
    spernerMaxCode D a * spernerMaxCode D b ≤ spernerMaxCode D (a + b) := by
  by_cases ha : a = 0
  · subst a
    rw [Nat.zero_add, show spernerMaxCode D 0 = 1 by simp [spernerMaxCode], one_mul]
  · by_cases hb : b = 0
    · subst hb; simp [spernerMaxCode]
    · have hab : a + b ≠ 0 := by omega
      have hne_a : (Finset.univ : Finset (Finset (Fin a → V))).Nonempty := ⟨∅, Finset.mem_univ _⟩
      have hne_b : (Finset.univ : Finset (Finset (Fin b → V))).Nonempty := ⟨∅, Finset.mem_univ _⟩
      obtain ⟨Ca, _, hCa_eq⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Finset (Fin a → V))) hne_a
        (fun C => if IsSpernerCode D a C then C.card else 0)
      obtain ⟨Cb, _, hCb_eq⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Finset (Fin b → V))) hne_b
        (fun C => if IsSpernerCode D b C then C.card else 0)
      unfold spernerMaxCode
      rw [if_neg ha, if_neg hb, if_neg hab, hCa_eq, hCb_eq]
      split_ifs with hCa hCb
      · let cat : (Fin a → V) × (Fin b → V) → (Fin (a + b) → V) := fun p i =>
          if hi : i.1 < a then p.1 ⟨i.1, hi⟩ else p.2 ⟨i.1 - a, by omega⟩
        have hcat_inj : Function.Injective cat := by
          intro p q h
          apply Prod.ext
          · ext i; have := congrFun h ⟨i.1, by omega⟩; simpa [cat, i.2] using this
          · ext j; have := congrFun h ⟨a + j.1, by omega⟩
            simpa [cat, show ¬ a + j.1 < a by omega] using this
        have hCcat : IsSpernerCode D (a + b) ((Ca ×ˢ Cb).image cat) := by
          intro x hx y hy hxy
          rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
          rcases Finset.mem_image.mp hy with ⟨q, hq, rfl⟩
          have hpq : p ≠ q := fun h => hxy (congrArg cat h)
          by_cases h1 : p.1 ≠ q.1
          · obtain ⟨i, hi⟩ := hCa p.1 (Finset.mem_product.mp hp).1 q.1 (Finset.mem_product.mp hq).1 h1
            exact ⟨⟨i.1, by omega⟩, by simpa [cat, i.2] using hi⟩
          · push_neg at h1
            have h2 : p.2 ≠ q.2 := fun h2 => hpq (Prod.ext h1 h2)
            obtain ⟨j, hj⟩ := hCb p.2 (Finset.mem_product.mp hp).2 q.2 (Finset.mem_product.mp hq).2 h2
            exact ⟨⟨a + j.1, by omega⟩, by simpa [cat, show ¬ a + j.1 < a by omega] using hj⟩
        have hsup := Finset.le_sup (f := fun C : Finset (Fin (a + b) → V) =>
          if IsSpernerCode D (a + b) C then C.card else 0) (Finset.mem_univ ((Ca ×ˢ Cb).image cat))
        rw [if_pos hCcat, Finset.card_image_of_injective _ hcat_inj, Finset.card_product] at hsup
        exact hsup
      · simp
      · simp
      · simp

/-- Monotonicity in blocklength: `a ≤ b → W_a(D) ≤ W_b(D)` (for nonempty `V`). -/
theorem spernerMaxCode_mono_len {V : Type*} [Fintype V] [Nonempty V] (D : DiGraph V)
    {a b : ℕ} (hab : a ≤ b) :
    spernerMaxCode D a ≤ spernerMaxCode D b := by
  have h1 : 1 ≤ spernerMaxCode D (b - a) := one_le_spernerMaxCode D (b - a)
  have h2 := spernerMaxCode_supermult D a (b - a)
  rw [Nat.add_sub_of_le hab] at h2
  calc
    spernerMaxCode D a = spernerMaxCode D a * 1 := by rw [mul_one]
    _ ≤ spernerMaxCode D a * spernerMaxCode D (b - a) := Nat.mul_le_mul_left _ h1
    _ ≤ spernerMaxCode D b := h2

/-- If a tournament `T` has a transitive subtournament of order `t ≥ 1`, then `t ≤ W_2(T)`. -/
theorem spernerMaxCode_two_ge_trans {V : Type*} [Fintype V] (T : DiGraph V) (hT : IsTournament T)
    {t : ℕ} (_ht : 1 ≤ t) (S : Finset V) (hScard : S.card = t)
    (hSacyc : IsAcyclic (inducedSubdigraph T S)) :
    t ≤ spernerMaxCode T 2 := by
  obtain ⟨ord, hord⟩ := hSacyc
  have hord_inj : Function.Injective ord := by
    intro x y hxy; by_contra hne
    have hne' : x.1 ≠ y.1 := fun h => hne (Subtype.ext h)
    rcases hT.2 x.1 y.1 hne' with h1 | h2
    · exact lt_irrefl _ (hxy ▸ hord x y h1)
    · exact lt_irrefl _ (hxy ▸ hord y x h2)
  let img := (Finset.univ : Finset S).image ord
  have himg_card : img.card = t := by
    rw [Finset.card_image_of_injective _ hord_inj, Finset.card_univ, Fintype.card_coe, hScard]
  let emb := img.orderEmbOfFin himg_card
  have hex_v : ∀ i : Fin t, ∃ x : S, ord x = emb i := fun i => by
    rcases Finset.mem_image.mp (Finset.orderEmbOfFin_mem img himg_card i) with ⟨x, _, hx⟩
    exact ⟨x, hx⟩
  choose vOf hvOf using hex_v
  have hvOf_inj : Function.Injective (fun i : Fin t => (vOf i).1) := fun i j hij =>
    emb.injective (by rw [← hvOf i, ← hvOf j, Subtype.ext hij])
  have hvOf_edge : ∀ i j : Fin t, i < j → T.edge (vOf i).1 (vOf j).1 := by
    intro i j hij
    have hne : (vOf i).1 ≠ (vOf j).1 := fun h => ne_of_lt hij (hvOf_inj h)
    rcases hT.2 (vOf i).1 (vOf j).1 hne with h1 | h2
    · exact h1
    · exfalso; have hlt := hord (vOf j) (vOf i) h2; rw [hvOf i, hvOf j] at hlt
      exact lt_asymm (emb.strictMono hij) hlt
  -- Codeword `i ↦ ![(vOf i).1, (vOf (rev i)).1]` is a length-2 `T`-Sperner code of size `t`!
  let revFin : Fin t → Fin t := fun i => ⟨t - 1 - i.1, by omega⟩
  let mkWord : Fin t → (Fin 2 → V) := fun i => ![(vOf i).1, (vOf (revFin i)).1]
  have hmk_inj : Function.Injective mkWord := fun i j h =>
    hvOf_inj (by simpa [mkWord] using congrFun h 0)
  have hCsperner : IsSpernerCode T 2 (Finset.univ.image mkWord) := by
    intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
    have hij : i ≠ j := fun h => hxy (congrArg mkWord h)
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact ⟨0, by simpa [mkWord] using hvOf_edge i j hlt⟩
    · have hrev_lt : revFin i < revFin j := by change t - 1 - i.1 < t - 1 - j.1; omega
      exact ⟨1, by simpa [mkWord] using hvOf_edge (revFin i) (revFin j) hrev_lt⟩
  unfold spernerMaxCode
  rw [if_neg (by norm_num)]
  have hsup := Finset.le_sup (f := fun C : Finset (Fin 2 → V) =>
    if IsSpernerCode T 2 C then C.card else 0) (Finset.mem_univ (Finset.univ.image mkWord))
  rw [if_pos hCsperner, Finset.card_image_of_injective _ hmk_inj, Finset.card_univ, Fintype.card_fin] at hsup
  exact hsup

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
