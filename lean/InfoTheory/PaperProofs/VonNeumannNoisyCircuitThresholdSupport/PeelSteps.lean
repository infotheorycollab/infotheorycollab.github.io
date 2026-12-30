import InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport.CircuitBounds

/-!
# One-Step Potential Estimates for Height-Ordered Peeling

The potential is `Φ_m(A, B, I) = |A| + η₂ |B| + (η₂ / m) |I|`. Each lemma shows that one peeling
rule preserves a bound `tM σ ≤ C₀ (Φ_m σ + E σ)`, given the bound for all states of smaller
measure `mu`. Here `E` is any charge that is monotone in the ancestor cone of the frontier.
-/

open scoped BigOperators
open InfoTheory
open InfoTheory.Problems.VonNeumannNoisyCircuitThreshold

namespace InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport

/-! ## The well-founded measure -/

/-- Termination measure: a half-noised gate `g` weighs `b^g`, a fully noised gate `2 b^g`. -/
def mu {n G : ℕ} (b : ℕ) (σ : FrontierState n G) : ℕ :=
  ∑ g ∈ σ.A, b ^ g.1 + ∑ g ∈ σ.B, 2 * b ^ g.1

lemma sum_pow_lt {G : ℕ} {b N : ℕ} (hb : 2 * N < b) {v : Fin G} (P₁ P₂ : Finset (Fin G))
    (h₁ : ∀ g ∈ P₁, g < v) (h₂ : ∀ g ∈ P₂, g < v) (hN : P₁.card + P₂.card ≤ N) :
    ∑ g ∈ P₁, b ^ g.1 + ∑ g ∈ P₂, 2 * b ^ g.1 < b ^ v.1 := by
  have hb0 : 0 < b := by omega
  by_cases hv : v.1 = 0
  · have e₁ : P₁ = ∅ := Finset.eq_empty_of_forall_notMem (fun g hg => by
      have := h₁ g hg; rw [Fin.lt_def] at this; omega)
    have e₂ : P₂ = ∅ := Finset.eq_empty_of_forall_notMem (fun g hg => by
      have := h₂ g hg; rw [Fin.lt_def] at this; omega)
    simp [e₁, e₂, hb0]
  · obtain ⟨m, hm⟩ : ∃ m, v.1 = m + 1 := ⟨v.1 - 1, by omega⟩
    have hle : ∀ g : Fin G, g < v → b ^ g.1 ≤ b ^ m := fun g hg =>
      Nat.pow_le_pow_right hb0 (by rw [Fin.lt_def] at hg; omega)
    have s₁ : ∑ g ∈ P₁, b ^ g.1 ≤ P₁.card * (2 * b ^ m) := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum (fun g hg => by have := hle g (h₁ g hg); omega)
    have s₂ : ∑ g ∈ P₂, 2 * b ^ g.1 ≤ P₂.card * (2 * b ^ m) := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum (fun g hg => by have := hle g (h₂ g hg); omega)
    have hpos : 0 < b ^ m := Nat.pow_pos hb0
    rw [hm, pow_succ]
    calc _ ≤ (P₁.card + P₂.card) * (2 * b ^ m) := by rw [add_mul]; omega
      _ ≤ N * (2 * b ^ m) := Nat.mul_le_mul_right _ hN
      _ = b ^ m * (2 * N) := by ring
      _ < b ^ m * b := Nat.mul_lt_mul_of_pos_left hb hpos

lemma sum_union_le' {α : Type*} [DecidableEq α] (f : α → ℕ) (S T : Finset α) :
    ∑ g ∈ S ∪ T, f g ≤ ∑ g ∈ S, f g + ∑ g ∈ T, f g := by
  rw [← Finset.sum_union_inter]; omega

/-- Replacing `v ∈ A` by at most `N` earlier gates decreases the measure. -/
lemma mu_lt_of_replace {n G : ℕ} {b N : ℕ} (hb : 2 * N < b) {σ τ : FrontierState n G} {v : Fin G}
    (hv : v ∈ σ.A) (P₁ P₂ : Finset (Fin G)) (h₁ : ∀ g ∈ P₁, g < v) (h₂ : ∀ g ∈ P₂, g < v)
    (hN : P₁.card + P₂.card ≤ N) (hA : τ.A ⊆ σ.A.erase v ∪ P₁) (hB : τ.B ⊆ σ.B ∪ P₂) :
    mu b τ < mu b σ := by
  have h := sum_pow_lt hb P₁ P₂ h₁ h₂ hN
  have a₁ : ∑ g ∈ τ.A, b ^ g.1 ≤ ∑ g ∈ σ.A.erase v, b ^ g.1 + ∑ g ∈ P₁, b ^ g.1 :=
    (Finset.sum_le_sum_of_subset hA).trans (sum_union_le' _ _ _)
  have a₂ : ∑ g ∈ τ.B, 2 * b ^ g.1 ≤ ∑ g ∈ σ.B, 2 * b ^ g.1 + ∑ g ∈ P₂, 2 * b ^ g.1 :=
    (Finset.sum_le_sum_of_subset hB).trans (sum_union_le' _ _ _)
  have a₃ := Finset.add_sum_erase σ.A (fun g => b ^ g.1) hv
  unfold mu
  omega

lemma mu_lt_dropB {n G : ℕ} {b : ℕ} (hb : 0 < b) {σ : FrontierState n G} {v : Fin G}
    (hv : v ∈ σ.B) : mu b ⟨σ.A, σ.B.erase v, σ.I⟩ < mu b σ := by
  have a₃ := Finset.add_sum_erase σ.B (fun g => 2 * b ^ g.1) hv
  have : 0 < b ^ v.1 := Nat.pow_pos hb
  unfold mu; dsimp only at *; omega

lemma mu_lt_halfB {n G : ℕ} {b : ℕ} (hb : 0 < b) {σ : FrontierState n G} {v : Fin G}
    (hv : v ∈ σ.B) (hvA : v ∉ σ.A) : mu b ⟨insert v σ.A, σ.B.erase v, σ.I⟩ < mu b σ := by
  have a₃ := Finset.add_sum_erase σ.B (fun g => 2 * b ^ g.1) hv
  have : 0 < b ^ v.1 := Nat.pow_pos hb
  unfold mu; dsimp only at *; rw [Finset.sum_insert hvA]; omega

/-! ## Structure of parents -/

lemma parent_lt {n K G : ℕ} {C : BoolCircuit n K G} {v g : Fin G} {j : Fin K}
    (h : pw C v j = gw g) : g < v := by
  have h1 : (C.inputs v j).1 = n + g.1 := congrArg Fin.val h
  have := (C.inputs v j).2
  rw [Fin.lt_def]; omega

lemma height_parent_lt {n K G : ℕ} {C : BoolCircuit n K G} {v g : Fin G} {j : Fin K}
    (h : pw C v j = gw g) : gateHeight C g < gateHeight C v :=
  gateHeight_lt_of_directParent C (isDirect_iff.mpr ⟨j, h⟩)

/-- Gates and primary inputs read through the slots `T` of `v` number at most `|T|`. -/
lemma card_slots_le {n K G : ℕ} {C : BoolCircuit n K G} {v : Fin G} (T : Finset (Fin K))
    {P : Finset (Fin G)} {Q : Finset (Fin n)} (hP : ∀ g ∈ P, ∃ j ∈ T, pw C v j = gw g)
    (hQ : ∀ k ∈ Q, ∃ j ∈ T, pw C v j = primW k) : P.card + Q.card ≤ T.card :=
  (Nat.add_le_add (Finset.card_le_card (fun g hg => mem_gateParentsOn.mpr (hP g hg)))
    (Finset.card_le_card (fun k hk => mem_primParentsOn.mpr (hQ k hk)))).trans
    (card_gateParentsOn_add_primParentsOn_le C v T)

/-- A slot of `v` repeats another slot or is already observed in `B ∪ I` (Rule `E₁`). -/
def SlotSaved {n K G : ℕ} (C : BoolCircuit n K G) (σ : FrontierState n G) (v : Fin G) : Prop :=
  (∃ j j', j ≠ j' ∧ pw C v j = pw C v j') ∨ ∃ j, SlotKnown C σ v j

/-! ## Potential -/

/-- `Φ_m(A, B, I) = |A| + η₂ |B| + (η₂ / m) |I|`. -/
noncomputable def pot {n G : ℕ} (s : NoiseSplit) (m : ℝ) (σ : FrontierState n G) : ℝ :=
  (σ.A.card : ℝ) + s.η₂ * (σ.B.card : ℝ) + s.η₂ / m * (σ.I.card : ℝ)

/-- The state reached by opening `v ∈ A`. -/
def openSt {n K G : ℕ} (C : BoolCircuit n K G) (σ : FrontierState n G) (v : Fin G) :
    FrontierState n G := ⟨σ.A.erase v, σ.B ∪ gateParents C v, σ.I ∪ primParents C v⟩

/-- The state reached by dropping `v ∈ A`. -/
def dropSt {n G : ℕ} (σ : FrontierState n G) (v : Fin G) : FrontierState n G :=
  ⟨σ.A.erase v, σ.B, σ.I⟩

lemma card_erase_real {α : Type*} [DecidableEq α] {S : Finset α} {v : α} (hv : v ∈ S) :
    ((S.erase v).card : ℝ) = (S.card : ℝ) - 1 := by
  have h1 : 1 ≤ S.card := Finset.card_pos.mpr ⟨v, hv⟩
  rw [Finset.card_erase_of_mem hv, Nat.cast_sub h1]; simp

lemma pot_drop {n G : ℕ} (s : NoiseSplit) (m : ℝ) {σ : FrontierState n G} {v : Fin G}
    (hv : v ∈ σ.A) : pot s m (dropSt σ v) = pot s m σ - 1 := by
  unfold pot dropSt; dsimp only; rw [card_erase_real hv]; ring

/-- Opening adds `a` new gates and `p` new primary inputs. -/
lemma pot_open {n K G : ℕ} (s : NoiseSplit) (m : ℝ) (C : BoolCircuit n K G) {σ : FrontierState n G}
    {v : Fin G} (hv : v ∈ σ.A) :
    pot s m (openSt C σ v) = pot s m σ - 1 + s.η₂ * ((gateParents C v \ σ.B).card : ℝ) +
      s.η₂ / m * ((primParents C v \ σ.I).card : ℝ) := by
  have h1 : ((σ.B ∪ gateParents C v).card : ℝ) = σ.B.card + (gateParents C v \ σ.B).card := by
    rw [← Finset.union_sdiff_self_eq_union, Finset.card_union_of_disjoint Finset.disjoint_sdiff]
    push_cast; ring
  have h2 : ((σ.I ∪ primParents C v).card : ℝ) = σ.I.card + (primParents C v \ σ.I).card := by
    rw [← Finset.union_sdiff_self_eq_union, Finset.card_union_of_disjoint Finset.disjoint_sdiff]
    push_cast; ring
  unfold pot openSt; dsimp only; rw [card_erase_real hv, h1, h2]; ring

lemma new_card_le {n K G : ℕ} (C : BoolCircuit n K G) (σ : FrontierState n G) (v : Fin G) :
    (gateParents C v \ σ.B).card + (primParents C v \ σ.I).card ≤ K := by
  have := card_slots_le (C := C) (v := v) Finset.univ (P := gateParents C v \ σ.B)
    (Q := primParents C v \ σ.I)
    (fun g hg => by obtain ⟨j, hj⟩ := mem_gateParents.mp (Finset.mem_sdiff.mp hg).1; exact ⟨j, Finset.mem_univ _, hj⟩)
    (fun k hk => by obtain ⟨j, hj⟩ := mem_primParents.mp (Finset.mem_sdiff.mp hk).1; exact ⟨j, Finset.mem_univ _, hj⟩)
  simpa using this

lemma new_card_le_of_saved {n K G : ℕ} (C : BoolCircuit n K G) (σ : FrontierState n G) (v : Fin G)
    (h : SlotSaved C σ v) :
    (gateParents C v \ σ.B).card + (primParents C v \ σ.I).card ≤ K - 1 := by
  obtain ⟨j₀, h₀⟩ : ∃ j₀ : Fin K, ∀ w : Fin (n + G), (∃ j, pw C v j = w) →
      (∀ g ∈ σ.B, w ≠ gw g) → (∀ k ∈ σ.I, w ≠ primW k) →
      ∃ j ∈ Finset.univ.erase j₀, pw C v j = w := by
    rcases h with ⟨j, j', hne, he⟩ | ⟨j, hj⟩
    · refine ⟨j, fun w ⟨i, hi⟩ _ _ => ?_⟩
      by_cases hij : i = j
      · subst hij; exact ⟨j', Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩, by rw [← he, hi]⟩
      · exact ⟨i, Finset.mem_erase.mpr ⟨hij, Finset.mem_univ _⟩, hi⟩
    · refine ⟨j, fun w ⟨i, hi⟩ hB hI => ?_⟩
      by_cases hij : i = j
      · subst hij
        rcases hj with ⟨g, hg, hw⟩ | ⟨k, hk, hw⟩
        · exact absurd (hi.symm.trans hw) (hB g hg)
        · exact absurd (hi.symm.trans hw) (hI k hk)
      · exact ⟨i, Finset.mem_erase.mpr ⟨hij, Finset.mem_univ _⟩, hi⟩
  have hgp : ∀ (g : Fin G) (k : Fin n), (gw g : Fin (n + G)) ≠ primW k := by
    intro g k h; have := congrArg Fin.val h; simp only [gw, primW] at this; omega
  have := card_slots_le (C := C) (v := v) (Finset.univ.erase j₀) (P := gateParents C v \ σ.B)
    (Q := primParents C v \ σ.I)
    (fun g hg => by
      rw [Finset.mem_sdiff] at hg
      exact h₀ (gw g) (mem_gateParents.mp hg.1) (fun g' hg' h => hg.2 (gw_inj h ▸ hg'))
        (fun k _ h => hgp g k h))
    (fun k hk => by
      rw [Finset.mem_sdiff] at hk
      exact h₀ (primW k) (mem_primParents.mp hk.1) (fun g _ h => hgp g k h.symm)
        (fun k' hk' h => hk.2 (primW_inj h ▸ hk')))
  rwa [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at this

lemma newGate_card_le_of_prim {n K G : ℕ} (C : BoolCircuit n K G) (σ : FrontierState n G)
    (v : Fin G) {j₀ : Fin K} {k₀ : Fin n} (h : pw C v j₀ = primW k₀) :
    (gateParents C v \ σ.B).card ≤ K - 1 := by
  have := card_slots_le (C := C) (v := v) (Finset.univ.erase j₀) (P := gateParents C v \ σ.B)
    (Q := ∅)
    (fun g hg => by
      obtain ⟨j, hj⟩ := mem_gateParents.mp (Finset.mem_sdiff.mp hg).1
      refine ⟨j, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, hj⟩
      rintro rfl
      rw [h] at hj; have := congrArg Fin.val hj; simp only [gw, primW] at this; omega)
    (fun k hk => absurd hk (Finset.notMem_empty _))
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at this
  simpa using this

/-! ## Ancestor cones and charges -/

/-- `g` lies in the ancestor cone of the frontier. -/
def InCone {n K G : ℕ} (C : BoolCircuit n K G) (σ : FrontierState n G) (g : Fin G) : Prop :=
  ∃ w ∈ σ.A ∪ σ.B, g = w ∨ ProperAnc C g w

/-- A charge monotone in the ancestor cone. -/
def ConeMono {n K G : ℕ} (C : BoolCircuit n K G) (E : FrontierState n G → ℝ) : Prop :=
  ∀ σ τ : FrontierState n G, (∀ g, InCone C τ g → InCone C σ g) → E τ ≤ E σ

lemma inCone_of_parents {n K G : ℕ} {C : BoolCircuit n K G} {σ τ : FrontierState n G}
    (h : ∀ w ∈ τ.A ∪ τ.B, InCone C σ w) : ∀ g, InCone C τ g → InCone C σ g := by
  rintro g ⟨w, hw, hg⟩
  obtain ⟨w', hw', hww⟩ := h w hw
  refine ⟨w', hw', ?_⟩
  rcases hg with rfl | hg
  · exact hww
  · rcases hww with rfl | hww
    · exact Or.inr hg
    · exact Or.inr (Relation.TransGen.trans hg hww)

/-- The inductive bound `tM τ ≤ C₀ (Φ_m τ + E τ)` for all admissible states of smaller measure. -/
def BelowBound {n K G : ℕ} (s : NoiseSplit) (C : BoolCircuit n K G) (x : Fin n → Bool)
    (m C₀ : ℝ) (E : FrontierState n G → ℝ) (b : ℕ) (σ : FrontierState n G) : Prop :=
  ∀ τ, mu b τ < mu b σ → FrontierInv C τ → tM s C x τ ≤ C₀ * (pot s m τ + E τ)

/-- `v` has maximal height in the frontier. -/
def IsTop {n K G : ℕ} (C : BoolCircuit n K G) (σ : FrontierState n G) (v : Fin G) : Prop :=
  HeightLe C (gateHeight C v) σ

lemma IsTop.max {n K G : ℕ} {C : BoolCircuit n K G} {σ : FrontierState n G} {v : Fin G}
    (h : IsTop C σ v) : ∀ w ∈ σ.A ∪ σ.B, ¬ ProperAnc C v w := fun w hw ha => by
  have h1 := gateHeight_lt_of_properAnc C ha
  have h2 := h w hw
  omega

section Steps

variable {n K G : ℕ} {s : NoiseSplit} {C : BoolCircuit n K G} {x : Fin n → Bool} {m C₀ : ℝ}
  {E : FrontierState n G → ℝ} {b : ℕ} {σ : FrontierState n G} {v : Fin G}

/-- Phase 1 step. -/
lemma step_B (hC₀ : 0 ≤ C₀) (hE : ConeMono C E) (hb : 0 < b) (hI : FrontierInv C σ)
    (hv : v ∈ σ.B) (htop : IsTop C σ v) (IH : BelowBound s C x m C₀ E b σ) :
    tM s C x σ ≤ C₀ * (pot s m σ + E σ) := by
  have hvA : v ∉ σ.A := Finset.disjoint_right.mp hI.1 hv
  obtain ⟨i1, -, i2, -⟩ := frontierInv_peel_B C hI htop hv rfl
  have h1 := IH _ (mu_lt_dropB hb hv) i1
  have h2 := IH _ (mu_lt_halfB hb hv hvA) i2
  have h := tM_drop_or_half s C x hv htop.max
  have e1 : E ⟨σ.A, σ.B.erase v, σ.I⟩ ≤ E σ := hE _ _ (inCone_of_parents (fun w hw => ⟨w, by
    rcases Finset.mem_union.mp hw with h | h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_of_mem_erase h), Or.inl rfl⟩))
  have e2 : E ⟨insert v σ.A, σ.B.erase v, σ.I⟩ ≤ E σ := hE _ _ (inCone_of_parents (fun w hw => ⟨w, by
    rcases Finset.mem_union.mp hw with h | h
    · rcases Finset.mem_insert.mp h with rfl | h
      · exact Finset.mem_union_right _ hv
      · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_of_mem_erase h), Or.inl rfl⟩))
  have p1 : pot s m ⟨σ.A, σ.B.erase v, σ.I⟩ = pot s m σ - s.η₂ := by
    unfold pot; dsimp only; rw [card_erase_real hv]; ring
  have p2 : pot s m ⟨insert v σ.A, σ.B.erase v, σ.I⟩ = pot s m σ - s.η₂ + 1 := by
    unfold pot; dsimp only; rw [card_erase_real hv, Finset.card_insert_of_notMem hvA]; push_cast; ring
  rw [p1] at h1; rw [p2] at h2
  have hη := s.η₂_nonneg; have hη' := s.η₂_le_one
  have h1' : tM s C x ⟨σ.A, σ.B.erase v, σ.I⟩ ≤ C₀ * (pot s m σ - s.η₂ + E σ) :=
    h1.trans (mul_le_mul_of_nonneg_left (by linarith) hC₀)
  have h2' : tM s C x ⟨insert v σ.A, σ.B.erase v, σ.I⟩ ≤ C₀ * (pot s m σ - s.η₂ + 1 + E σ) :=
    h2.trans (mul_le_mul_of_nonneg_left (by linarith) hC₀)
  calc _ ≤ _ := h
    _ ≤ (1 - s.η₂) * (C₀ * (pot s m σ - s.η₂ + E σ)) +
        s.η₂ * (C₀ * (pot s m σ - s.η₂ + 1 + E σ)) :=
        add_le_add (mul_le_mul_of_nonneg_left h1' (by linarith)) (mul_le_mul_of_nonneg_left h2' hη)
    _ = _ := by ring

lemma openSt_mu (hb : 2 * K < b) (hv : v ∈ σ.A) : mu b (openSt C σ v) < mu b σ :=
  mu_lt_of_replace hb hv ∅ (gateParents C v) (by simp)
    (fun g hg => by obtain ⟨j, hj⟩ := mem_gateParents.mp hg; exact parent_lt hj)
    (by have := card_gateParents_add_primParents_le C v; simp; omega) (by simp [openSt])
    (Finset.Subset.refl _)

lemma dropSt_mu (hb : 2 * K < b) (hv : v ∈ σ.A) : mu b (dropSt σ v) < mu b σ :=
  mu_lt_of_replace (N := K) hb hv ∅ ∅ (by simp) (by simp) (by simp) (by simp [dropSt]) (by simp [dropSt])

lemma openSt_cone (hv : v ∈ σ.A) : ∀ g, InCone C (openSt C σ v) g → InCone C σ g := by
  refine inCone_of_parents (fun w hw => ?_)
  rcases Finset.mem_union.mp hw with h | h
  · exact ⟨w, Finset.mem_union_left _ (Finset.mem_of_mem_erase h), Or.inl rfl⟩
  · rcases Finset.mem_union.mp h with h | h
    · exact ⟨w, Finset.mem_union_right _ h, Or.inl rfl⟩
    · obtain ⟨j, hj⟩ := mem_gateParents.mp h
      exact ⟨v, Finset.mem_union_left _ hv, Or.inr (Relation.TransGen.single (isDirect_iff.mpr ⟨j, hj⟩))⟩

lemma dropSt_cone : ∀ g, InCone C (dropSt σ v) g → InCone C σ g :=
  inCone_of_parents (fun w hw => ⟨w, by
    rcases Finset.mem_union.mp hw with h | h
    · exact Finset.mem_union_left _ (Finset.mem_of_mem_erase h)
    · exact Finset.mem_union_right _ h, Or.inl rfl⟩)

/-- Opening a top gate when the expected cost of its new wires is at most `1`. -/
lemma step_open (hC₀ : 0 ≤ C₀) (hE : ConeMono C E) (hb : 2 * K < b) (hI : FrontierInv C σ)
    (hv : v ∈ σ.A) (htop : IsTop C σ v) (IH : BelowBound s C x m C₀ E b σ)
    (hcost : s.η₁ * (s.η₂ * ((gateParents C v \ σ.B).card : ℝ) +
      s.η₂ / m * ((primParents C v \ σ.I).card : ℝ)) ≤ 1) :
    tM s C x σ ≤ C₀ * (pot s m σ + E σ) := by
  have hvB : v ∉ σ.B := Finset.disjoint_left.mp hI.1 hv
  obtain ⟨i1, -, i2, -⟩ := frontierInv_peel_A_bsc C hI htop hv rfl
  have h1 := IH (dropSt σ v) (dropSt_mu hb hv) i1
  have h2 := IH (openSt C σ v) (openSt_mu hb hv) i2
  have h := tM_open s C x hv hvB htop.max
  have e1 := hE _ _ (dropSt_cone (C := C) (σ := σ) (v := v))
  have e2 := hE _ _ (openSt_cone (C := C) hv)
  rw [pot_drop s m hv] at h1; rw [pot_open s m C hv] at h2
  have hη := s.η₁_nonneg; have hη' := s.η₁_le_one
  set c := s.η₂ * ((gateParents C v \ σ.B).card : ℝ) + s.η₂ / m * ((primParents C v \ σ.I).card : ℝ) with hc
  have h1' : tM s C x (dropSt σ v) ≤ C₀ * (pot s m σ - 1 + E σ) :=
    h1.trans (mul_le_mul_of_nonneg_left (by linarith) hC₀)
  have h2' : tM s C x (openSt C σ v) ≤ C₀ * (pot s m σ - 1 + c + E σ) :=
    h2.trans (mul_le_mul_of_nonneg_left (by linarith) hC₀)
  calc _ ≤ _ := h
    _ ≤ (1 - s.η₁) * (C₀ * (pot s m σ - 1 + E σ)) + s.η₁ * (C₀ * (pot s m σ - 1 + c + E σ)) :=
        add_le_add (mul_le_mul_of_nonneg_left h1' (by linarith)) (mul_le_mul_of_nonneg_left h2' hη)
    _ = C₀ * (pot s m σ + E σ) - C₀ * (1 - s.η₁ * c) := by ring
    _ ≤ _ := by have := mul_nonneg hC₀ (by linarith : 0 ≤ 1 - s.η₁ * c); linarith

/-- Rule `E₁`: some slot of `v` repeats or is already observed. -/
lemma step_E1 (hK : 1 ≤ K) (hm : 1 ≤ m) (hC₀ : 0 ≤ C₀) (hE : ConeMono C E) (hb : 2 * K < b)
    (hI : FrontierInv C σ) (hv : v ∈ σ.A) (htop : IsTop C σ v) (IH : BelowBound s C x m C₀ E b σ)
    (hE1 : ((K : ℝ) - 1) * (s.η₁ * s.η₂) ≤ 1) (hs : SlotSaved C σ v) :
    tM s C x σ ≤ C₀ * (pot s m σ + E σ) := by
  apply step_open hC₀ hE hb hI hv htop IH
  have hcard := new_card_le_of_saved C σ v hs
  have hc : ((gateParents C v \ σ.B).card : ℝ) + ((primParents C v \ σ.I).card : ℝ) ≤ (K : ℝ) - 1 := by
    have : (((gateParents C v \ σ.B).card + (primParents C v \ σ.I).card : ℕ) : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := by
      exact_mod_cast hcard
    rw [Nat.cast_sub hK] at this; push_cast at this; linarith
  have hη1 := s.η₁_nonneg; have hη2 := s.η₂_nonneg
  have hdiv : s.η₂ / m ≤ s.η₂ := div_le_self hη2 hm
  have hp : (0 : ℝ) ≤ ((primParents C v \ σ.I).card : ℝ) := Nat.cast_nonneg _
  calc _ ≤ s.η₁ * (s.η₂ * ((K : ℝ) - 1)) := by
        apply mul_le_mul_of_nonneg_left _ hη1
        calc _ ≤ s.η₂ * ((gateParents C v \ σ.B).card : ℝ) + s.η₂ * ((primParents C v \ σ.I).card : ℝ) :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_right hdiv hp)
          _ = s.η₂ * (((gateParents C v \ σ.B).card : ℝ) + ((primParents C v \ σ.I).card : ℝ)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hc hη2
    _ = ((K : ℝ) - 1) * (s.η₁ * s.η₂) := by ring
    _ ≤ 1 := hE1

/-- Opening costs at most `K η₂` in potential. -/
lemma open_cost_le (hm : 1 ≤ m) : s.η₂ * ((gateParents C v \ σ.B).card : ℝ) +
      s.η₂ / m * ((primParents C v \ σ.I).card : ℝ) ≤ (K : ℝ) * s.η₂ := by
  have hc : ((gateParents C v \ σ.B).card : ℝ) + ((primParents C v \ σ.I).card : ℝ) ≤ (K : ℝ) := by
    exact_mod_cast new_card_le C σ v
  have hη2 := s.η₂_nonneg
  have hdiv : s.η₂ / m ≤ s.η₂ := div_le_self hη2 hm
  have hp : (0 : ℝ) ≤ ((primParents C v \ σ.I).card : ℝ) := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_right hdiv hp
  nlinarith

/-- Opening a gate one of whose parents is a primary input. -/
lemma step_prim (hK : 1 ≤ K) (hm : 1 ≤ m) (hC₀ : 0 ≤ C₀) (hE : ConeMono C E) (hb : 2 * K < b)
    (hI : FrontierInv C σ) (hv : v ∈ σ.A) (htop : IsTop C σ v) (IH : BelowBound s C x m C₀ E b σ)
    (hcost : ((K : ℝ) - 1) * (s.η₁ * s.η₂) + s.η₁ * s.η₂ / m ≤ 1)
    {j₀ : Fin K} {k₀ : Fin n} (h : pw C v j₀ = primW k₀) :
    tM s C x σ ≤ C₀ * (pot s m σ + E σ) := by
  apply step_open hC₀ hE hb hI hv htop IH
  have h1 : ((gateParents C v \ σ.B).card : ℝ) ≤ (K : ℝ) - 1 := by
    have : ((gateParents C v \ σ.B).card : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := by
      exact_mod_cast newGate_card_le_of_prim C σ v h
    rwa [Nat.cast_sub hK, Nat.cast_one] at this
  have hc : ((gateParents C v \ σ.B).card : ℝ) + ((primParents C v \ σ.I).card : ℝ) ≤ (K : ℝ) := by
    exact_mod_cast new_card_le C σ v
  have hη1 := s.η₁_nonneg; have hη2 := s.η₂_nonneg
  have hm0 : 0 < m := by linarith
  have hdiv : s.η₂ / m ≤ s.η₂ := div_le_self hη2 hm
  have hdiv0 : 0 ≤ s.η₂ / m := div_nonneg hη2 hm0.le
  refine le_trans ?_ hcost
  have e : ((K : ℝ) - 1) * (s.η₁ * s.η₂) + s.η₁ * s.η₂ / m =
      s.η₁ * (s.η₂ * ((K : ℝ) - 1) + s.η₂ / m * 1) := by ring
  rw [e]
  apply mul_le_mul_of_nonneg_left _ hη1
  nlinarith

/-- Opening a gate all of whose parents are primary inputs. -/
lemma step_height_one (hm : 1 ≤ m) (hC₀ : 0 ≤ C₀) (hE : ConeMono C E) (hb : 2 * K < b)
    (hI : FrontierInv C σ) (hv : v ∈ σ.A) (htop : IsTop C σ v) (IH : BelowBound s C x m C₀ E b σ)
    (hcost : (K : ℝ) * (s.η₁ * s.η₂) / m ≤ 1) (h1 : gateHeight C v = 1) :
    tM s C x σ ≤ C₀ * (pot s m σ + E σ) := by
  apply step_open hC₀ hE hb hI hv htop IH
  have hempty : gateParents C v = ∅ := by
    apply Finset.eq_empty_of_forall_notMem; intro g hg
    obtain ⟨j, hj⟩ := mem_gateParents.mp hg
    have := height_parent_lt hj; have := gateHeight_pos C g; omega
  have hc : ((primParents C v \ σ.I).card : ℝ) ≤ (K : ℝ) := by
    have := new_card_le C σ v
    exact_mod_cast (by omega : (primParents C v \ σ.I).card ≤ K)
  have hm0 : 0 < m := by linarith
  have hdiv0 : 0 ≤ s.η₂ / m := div_nonneg s.η₂_nonneg hm0.le
  rw [hempty]
  simp only [Finset.empty_sdiff, Finset.card_empty, Nat.cast_zero, mul_zero, zero_add]
  calc _ ≤ s.η₁ * (s.η₂ / m * (K : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc hdiv0) s.η₁_nonneg
    _ = (K : ℝ) * (s.η₁ * s.η₂) / m := by ring
    _ ≤ 1 := hcost

end Steps

end InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport
