import InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport.MajOneLayer

/-!
# Credited Frontier States for Strictly Layered Circuits

States `(σ, U)` with a credited set `U ⊆ A` and the potential `Φ(σ, U) = |A| + η |B| + η |I| - κ |U|`
of Theorems 6 and 7. `Good1 H` is the invariant at the start of height `H` (credits sit at height
`H`); `Good2 H` is the invariant once all sharing at height `H` has been cleared (credits sit at
height `H - 1`).
-/

open scoped BigOperators
open InfoTheory
open InfoTheory.Problems.VonNeumannNoisyCircuitThreshold

namespace InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport

section Defs

variable {n G : ℕ} (C : BoolCircuit n 3 G)

/-- Two gates read a common wire. -/
def Shares (a b : Fin G) : Prop := ∃ j j' : Fin 3, pw C a j = pw C b j'

/-- Credit witness: `u` has a repeated or observed parent, or shares a parent with another gate of
the same height in `A`. -/
def Wit (σ : FrontierState n G) (u : Fin G) : Prop :=
  SlotSaved C σ u ∨ ∃ y ∈ σ.A, y ≠ u ∧ gateHeight C y = gateHeight C u ∧ Shares C u y

/-- Credited potential. -/
noncomputable def cphi (s : NoiseSplit) (κ : ℝ) (σ : FrontierState n G) (U : Finset (Fin G)) : ℝ :=
  pot s 1 σ - κ * (U.card : ℝ)

/-- Invariant at the start of height `H`. -/
structure Good1 (H : ℕ) (σ : FrontierState n G) (U : Finset (Fin G)) : Prop where
  inv : FrontierInv C σ
  ht : HeightLe C H σ
  sub : U ⊆ σ.A
  hU : ∀ u ∈ U, gateHeight C u = H
  wit : ∀ u ∈ U, Wit C σ u

/-- Invariant after all sharing at height `H` has been cleared. -/
structure Good2 (H : ℕ) (σ : FrontierState n G) (U : Finset (Fin G)) : Prop where
  inv : FrontierInv C σ
  ht : HeightLe C H σ
  hB : ∀ g ∈ σ.B, gateHeight C g + 2 ≤ H
  clean : ∀ v ∈ σ.A, gateHeight C v = H → ¬ SlotSaved C σ v
  nosh : ∀ v ∈ σ.A, ∀ w ∈ σ.A, gateHeight C v = H → gateHeight C w = H → v ≠ w → ¬ Shares C v w
  sub : U ⊆ σ.A
  hU : ∀ u ∈ U, gateHeight C u + 1 = H
  wit : ∀ u ∈ U, Wit C σ u

end Defs

section Lemmas

variable {n G : ℕ} {C : BoolCircuit n 3 G} {s : NoiseSplit} {x : Fin n → Bool}
  {σ : FrontierState n G} {U : Finset (Fin G)} {v : Fin G} {H : ℕ}

lemma Shares.symm {a b : Fin G} (h : Shares C a b) : Shares C b a := by
  obtain ⟨j, j', h⟩ := h; exact ⟨j', j, h.symm⟩

/-! ### Opening a gate -/

lemma tM_open1 (hd₁ : s.d₁ = 0) (hI : FrontierInv C σ) (hv : v ∈ σ.A) (htop : IsTop C σ v) :
    tM s C x σ ≤ tM s C x (openSt C σ v) := by
  have h := tM_open s C x hv (Finset.disjoint_left.mp hI.1 hv) htop.max
  have h1 : s.η₁ = 1 := by unfold NoiseSplit.η₁; rw [hd₁]; norm_num
  rw [h1] at h
  refine h.trans (le_of_eq ?_)
  unfold openSt; ring

lemma slotKnown_open_of_shares {u : Fin G} {j j' : Fin 3} (h : pw C u j = pw C v j') :
    SlotKnown C (openSt C σ v) u j := by
  rcases wire_cases (pw C v j') with ⟨k, hk⟩ | ⟨g, hg⟩
  · exact Or.inr ⟨k, Finset.mem_union_right _ (mem_primParents.mpr ⟨j', hk⟩), h.trans hk⟩
  · exact Or.inl ⟨g, Finset.mem_union_right _ (mem_gateParents.mpr ⟨j', hg⟩), h.trans hg⟩

lemma slotKnown_mono {τ : FrontierState n G} (hB : σ.B ⊆ τ.B) (hI : σ.I ⊆ τ.I) {u : Fin G}
    {j : Fin 3} (h : SlotKnown C σ u j) : SlotKnown C τ u j := by
  rcases h with ⟨g, hg, h⟩ | ⟨k, hk, h⟩
  · exact Or.inl ⟨g, hB hg, h⟩
  · exact Or.inr ⟨k, hI hk, h⟩

lemma slotSaved_mono {τ : FrontierState n G} (hB : σ.B ⊆ τ.B) (hI : σ.I ⊆ τ.I) {u : Fin G}
    (h : SlotSaved C σ u) : SlotSaved C τ u := by
  rcases h with h | ⟨j, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨j, slotKnown_mono hB hI h⟩

lemma slotSaved_open_of_shares {u : Fin G} (h : Shares C u v) : SlotSaved C (openSt C σ v) u := by
  obtain ⟨j, j', h⟩ := h; exact Or.inr ⟨j, slotKnown_open_of_shares h⟩

lemma slotSaved_open {u : Fin G} (h : SlotSaved C σ u) : SlotSaved C (openSt C σ v) u :=
  slotSaved_mono Finset.subset_union_left Finset.subset_union_left h

lemma Good1.isTop (h : Good1 C H σ U) (hv : gateHeight C v = H) : IsTop C σ v := by
  unfold IsTop; rw [hv]; exact h.ht

lemma good1_open (h : Good1 C H σ U) (hv : v ∈ σ.A) (hvH : gateHeight C v = H) :
    Good1 C H (openSt C σ v) (U.erase v) := by
  obtain ⟨-, -, i, t⟩ := frontierInv_peel_A_bsc C h.inv h.ht hv hvH
  refine ⟨i, t, Finset.erase_subset_erase v h.sub, fun u hu => h.hU u (Finset.mem_of_mem_erase hu),
    fun u hu => ?_⟩
  obtain ⟨huv, huU⟩ := Finset.mem_erase.mp hu
  rcases h.wit u huU with hs | ⟨y, hy, hyu, hyH, hsh⟩
  · exact Or.inl (slotSaved_open hs)
  · by_cases hyv : y = v
    · exact Or.inl (slotSaved_open_of_shares (hyv ▸ hsh))
    · exact Or.inr ⟨y, Finset.mem_erase.mpr ⟨hyv, hy⟩, hyu, hyH, hsh⟩

lemma card_erase_ge {α : Type*} [DecidableEq α] (S : Finset α) (v : α) :
    (S.card : ℝ) - 1 ≤ ((S.erase v).card : ℝ) := by
  have : S.card ≤ (S.erase v).card + 1 := by have := Finset.pred_card_le_card_erase (s := S) (a := v); omega
  have : (S.card : ℝ) ≤ ((S.erase v).card : ℝ) + 1 := by exact_mod_cast this
  linarith

/-- Potential change when opening `v` with at most `k` new parents. -/
lemma cphi_open {κ : ℝ} (hκ : 0 ≤ κ) (hv : v ∈ σ.A) {k : ℕ}
    (hk : (gateParents C v \ σ.B).card + (primParents C v \ σ.I).card ≤ k) :
    cphi s κ (openSt C σ v) (U.erase v) ≤ cphi s κ σ U - 1 + s.η₂ * (k : ℝ) + κ := by
  unfold cphi
  rw [pot_open s 1 C hv]
  have h1 : ((gateParents C v \ σ.B).card : ℝ) + ((primParents C v \ σ.I).card : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast hk
  have h2 := mul_le_mul_of_nonneg_left h1 s.η₂_nonneg
  have h3 := mul_le_mul_of_nonneg_left (card_erase_ge U v) hκ
  rw [div_one]
  linarith

/-- If the distinct slots `j ≠ j'` of `v` are both known, at most one new parent is opened. -/
lemma new_card_le_of_two (σ : FrontierState n G) (v : Fin G) {j j' : Fin 3} (hne : j ≠ j')
    (hj : SlotKnown C σ v j) (hj' : SlotKnown C σ v j') :
    (gateParents C v \ σ.B).card + (primParents C v \ σ.I).card ≤ 1 := by
  have hnot : ∀ i, (SlotKnown C σ v i) → (∀ g, pw C v i = gw g → g ∈ σ.B) ∧
      (∀ k, pw C v i = primW k → k ∈ σ.I) := by
    have hgp : ∀ (g : Fin G) (k : Fin n), (gw g : Fin (n + G)) ≠ primW k := by
      intro g k h; have := congrArg Fin.val h; simp only [gw, primW] at this; omega
    rintro i (⟨g, hg, h⟩ | ⟨k, hk, h⟩)
    · exact ⟨fun g' h' => gw_inj (h.symm.trans h') ▸ hg, fun k h' => absurd (h.symm.trans h') (hgp _ _)⟩
    · exact ⟨fun g h' => absurd (h'.symm.trans h) (hgp _ _), fun k' h' => primW_inj (h.symm.trans h') ▸ hk⟩
  have := card_slots_le (C := C) (v := v) ((Finset.univ.erase j).erase j') (P := gateParents C v \ σ.B)
    (Q := primParents C v \ σ.I)
    (fun g hg => by
      rw [Finset.mem_sdiff] at hg
      obtain ⟨i, hi⟩ := mem_gateParents.mp hg.1
      refine ⟨i, Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩, hi⟩
      · rintro rfl; exact hg.2 ((hnot _ hj').1 g hi)
      · rintro rfl; exact hg.2 ((hnot _ hj).1 g hi))
    (fun k hk => by
      rw [Finset.mem_sdiff] at hk
      obtain ⟨i, hi⟩ := mem_primParents.mp hk.1
      refine ⟨i, Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩, hi⟩
      · rintro rfl; exact hk.2 ((hnot _ hj').2 k hi)
      · rintro rfl; exact hk.2 ((hnot _ hj).2 k hi))
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at this
  omega

/-! ### Moving a gate of `B` -/

lemma frontierInv_half (hI : FrontierInv C σ) (hv : v ∈ σ.B)
    (hmax : ∀ w ∈ σ.A ∪ σ.B, ¬ ProperAnc C v w) :
    FrontierInv C ⟨insert v σ.A, σ.B.erase v, σ.I⟩ := by
  refine ⟨?_, fun a ha b hb => ?_⟩
  · rw [Finset.disjoint_left]; intro a ha hb
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact (Finset.mem_erase.mp hb).1 rfl
    · exact Finset.disjoint_left.mp hI.1 ha (Finset.mem_of_mem_erase hb)
  · have hb' : b ∈ σ.A ∪ σ.B := by
      rcases Finset.mem_union.mp hb with h | h
      · rcases Finset.mem_insert.mp h with rfl | h
        · exact Finset.mem_union_right _ hv
        · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_of_mem_erase h)
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact hmax b hb'
    · exact hI.2 a ha b hb'

lemma frontierInv_dropB (hI : FrontierInv C σ) (v : Fin G) :
    FrontierInv C ⟨σ.A, σ.B.erase v, σ.I⟩ :=
  ⟨Finset.disjoint_of_subset_right (Finset.erase_subset _ _) hI.1, fun a ha b hb => hI.2 a ha b (by
    rcases Finset.mem_union.mp hb with h | h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_of_mem_erase h))⟩

/-- Drop-or-half step for a gate of `B` that no credit uses. -/
lemma step_halfB {κ C₀ : ℝ} (hC₀ : 0 ≤ C₀) (hv : v ∈ σ.B) (hvA : v ∉ σ.A)
    (hmax : ∀ w ∈ σ.A ∪ σ.B, ¬ ProperAnc C v w)
    (h1 : tM s C x ⟨σ.A, σ.B.erase v, σ.I⟩ ≤ C₀ * cphi s κ ⟨σ.A, σ.B.erase v, σ.I⟩ U)
    (h2 : tM s C x ⟨insert v σ.A, σ.B.erase v, σ.I⟩ ≤
      C₀ * cphi s κ ⟨insert v σ.A, σ.B.erase v, σ.I⟩ U) :
    tM s C x σ ≤ C₀ * cphi s κ σ U := by
  have h := tM_drop_or_half s C x hv hmax
  have p1 : cphi s κ ⟨σ.A, σ.B.erase v, σ.I⟩ U = cphi s κ σ U - s.η₂ := by
    unfold cphi pot; dsimp only; rw [card_erase_real hv]; ring
  have p2 : cphi s κ ⟨insert v σ.A, σ.B.erase v, σ.I⟩ U = cphi s κ σ U - s.η₂ + 1 := by
    unfold cphi pot; dsimp only
    rw [card_erase_real hv, Finset.card_insert_of_notMem hvA]; push_cast; ring
  rw [p1] at h1; rw [p2] at h2
  have hη := s.η₂_nonneg; have hη' := s.η₂_le_one
  calc _ ≤ _ := h
    _ ≤ (1 - s.η₂) * (C₀ * (cphi s κ σ U - s.η₂)) + s.η₂ * (C₀ * (cphi s κ σ U - s.η₂ + 1)) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (by linarith)) (mul_le_mul_of_nonneg_left h2 hη)
    _ = _ := by ring

/-! ### Replacing a gate by earlier gates -/

lemma brSt_mu {P : Finset (Fin G)} (hv : v ∈ σ.A) (hP : ∀ g ∈ P, g < v) (hc : P.card ≤ 9) :
    mu 19 (brSt σ v P) < mu 19 σ :=
  mu_lt_of_replace (N := 9) (by norm_num) hv P ∅ hP (by simp) (by simpa using hc)
    (Finset.Subset.refl _) (by simp [brSt])

lemma brSt_pot {P : Finset (Fin G)} (hv : v ∈ σ.A) :
    pot s 1 (brSt σ v P) ≤ pot s 1 σ - 1 + (P.card : ℝ) := by
  have a1 : (((σ.A.erase v ∪ P).card : ℕ) : ℝ) ≤ (σ.A.card : ℝ) - 1 + (P.card : ℝ) := by
    rw [← card_erase_real hv]; exact_mod_cast Finset.card_union_le _ _
  unfold pot brSt; dsimp only; linarith

lemma wit_br {u0 : Fin G} (P : Finset (Fin G)) (h : Wit C σ u0)
    (hv : gateHeight C v ≠ gateHeight C u0 ∨ ¬ Shares C u0 v) : Wit C (brSt σ v P) u0 := by
  rcases h with h | ⟨y, hy, hyu, hyH, hsh⟩
  · exact Or.inl h
  · refine Or.inr ⟨y, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨?_, hy⟩), hyu, hyH, hsh⟩
    rintro rfl
    rcases hv with h | h
    · exact h hyH
    · exact h hsh

lemma good2_br {P U' : Finset (Fin G)} (h : Good2 C H σ U) (hP : ∀ p ∈ P, gateHeight C p < H)
    (hinv : FrontierInv C (brSt σ v P)) (hsub : U' ⊆ (brSt σ v P).A)
    (hU' : ∀ u ∈ U', gateHeight C u + 1 = H) (hwit : ∀ u ∈ U', Wit C (brSt σ v P) u) :
    Good2 C H (brSt σ v P) U' := by
  have key : ∀ w ∈ (brSt σ v P).A, gateHeight C w = H → w ∈ σ.A := fun w hw hH => by
    rcases Finset.mem_union.mp hw with hw | hw
    · exact Finset.mem_of_mem_erase hw
    · have := hP w hw; omega
  refine ⟨hinv, fun g hg => ?_, h.hB, fun w hw hH => h.clean w (key w hw hH) hH,
    fun w hw w' hw' hH hH' hne => h.nosh w (key w hw hH) w' (key w' hw' hH') hH hH' hne, hsub, hU', hwit⟩
  rcases Finset.mem_union.mp hg with hg | hg
  · rcases Finset.mem_union.mp hg with hg | hg
    · exact h.ht g (Finset.mem_union_left _ (Finset.mem_of_mem_erase hg))
    · exact (hP g hg).le
  · exact h.ht g (Finset.mem_union_right _ hg)

/-- A replacement state is admissible when the new gates have no proper descendants in it. -/
lemma frontierInv_br {P : Finset (Fin G)} (hI : FrontierInv C σ) (hv : v ∈ σ.A)
    (hanc : ∀ p ∈ P, ProperAnc C p v) (hPB : ∀ p ∈ P, p ∉ σ.B)
    (hdesc : ∀ p ∈ P, ∀ w ∈ σ.A.erase v ∪ σ.B, ¬ ProperAnc C p w)
    (hsib : ∀ p ∈ P, ∀ q ∈ P, ¬ ProperAnc C p q) : FrontierInv C (brSt σ v P) := by
  refine ⟨?_, fun a ha b hb => ?_⟩
  · unfold brSt; dsimp only
    rw [Finset.disjoint_union_left]
    exact ⟨Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hI.1,
      Finset.disjoint_left.mpr hPB⟩
  · unfold brSt at ha hb; dsimp only at ha hb
    rcases Finset.mem_union.mp ha with ha | ha
    · have haA := Finset.mem_of_mem_erase ha
      rcases Finset.mem_union.mp hb with hb | hb
      · rcases Finset.mem_union.mp hb with hb | hb
        · exact hI.2 a haA b (Finset.mem_union_left _ (Finset.mem_of_mem_erase hb))
        · exact fun hh => hI.2 a haA v (Finset.mem_union_left _ hv)
            (Relation.TransGen.trans hh (hanc b hb))
      · exact hI.2 a haA b (Finset.mem_union_right _ hb)
    · rcases Finset.mem_union.mp hb with hb | hb
      · rcases Finset.mem_union.mp hb with hb | hb
        · exact hdesc a ha b (Finset.mem_union_left _ hb)
        · exact hsib a ha b hb
      · exact hdesc a ha b (Finset.mem_union_right _ hb)

/-! ### Terminal bound at height two -/

/-- Number of primary inputs read by a frontier, counted along paths. -/
def leafWt (C : BoolCircuit n 3 G) (σ : FrontierState n G) : ℕ :=
  ∑ g ∈ σ.A, 3 ^ gateHeight C g + ∑ g ∈ σ.B, 3 ^ gateHeight C g + σ.I.card

lemma leafWt_open (C : BoolCircuit n 3 G) (hv : v ∈ σ.A) :
    leafWt C (openSt C σ v) ≤ leafWt C σ := by
  have h1 : ∑ g ∈ gateParents C v, 3 ^ gateHeight C g + (primParents C v).card ≤ 3 ^ gateHeight C v := by
    obtain ⟨m, hm⟩ : ∃ m, gateHeight C v = m + 1 := ⟨gateHeight C v - 1, by have := gateHeight_pos C v; omega⟩
    have hc := card_gateParents_add_primParents_le C v
    have a : ∑ g ∈ gateParents C v, 3 ^ gateHeight C g ≤ (gateParents C v).card * 3 ^ m := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum (fun g hg => Nat.pow_le_pow_right (by norm_num) ?_)
      obtain ⟨j, hj⟩ := mem_gateParents.mp hg
      have := height_parent_lt hj; omega
    have b : (primParents C v).card ≤ (primParents C v).card * 3 ^ m :=
      Nat.le_mul_of_pos_right _ (Nat.pow_pos (by norm_num))
    calc _ ≤ ((gateParents C v).card + (primParents C v).card) * 3 ^ m := by rw [add_mul]; omega
      _ ≤ 3 * 3 ^ m := Nat.mul_le_mul_right _ hc
      _ = _ := by rw [hm, pow_succ]; ring
  have h2 : ∑ g ∈ σ.B ∪ gateParents C v, 3 ^ gateHeight C g ≤
      ∑ g ∈ σ.B, 3 ^ gateHeight C g + ∑ g ∈ gateParents C v, 3 ^ gateHeight C g := sum_union_le' _ _ _
  have h3 : (σ.I ∪ primParents C v).card ≤ σ.I.card + (primParents C v).card := Finset.card_union_le _ _
  have h4 := Finset.add_sum_erase σ.A (fun g => 3 ^ gateHeight C g) hv
  unfold leafWt openSt; dsimp only at *; omega

lemma tM_le_leafWt (hd₁ : s.d₁ = 0) (x : Fin n → Bool) :
    ∀ σ : FrontierState n G, FrontierInv C σ → tM s C x σ ≤ Real.log 2 * (leafWt C σ : ℝ) := by
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have main : ∀ N (σ : FrontierState n G), mu 19 σ = N → FrontierInv C σ →
      tM s C x σ ≤ Real.log 2 * (leafWt C σ : ℝ) := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro σ hN hI
      by_cases hne : (σ.A ∪ σ.B).Nonempty
      · obtain ⟨v, hv, htop⟩ := exists_top C σ hne
        rcases Finset.mem_union.mp hv with hA | hB
        · refine (tM_open1 hd₁ hI hA htop).trans ((ih _ (hN ▸ openSt_mu (by norm_num) hA) _ rfl
            (frontierInv_peel_A_bsc C hI htop hA rfl).2.2.1).trans ?_)
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast leafWt_open C hA) hlog
        · have hvA : v ∉ σ.A := Finset.disjoint_right.mp hI.1 hB
          have h1 := ih _ (hN ▸ mu_lt_dropB (by norm_num) hB) _ rfl (frontierInv_dropB hI v)
          have h2 := ih _ (hN ▸ mu_lt_halfB (by norm_num) hB hvA) _ rfl (frontierInv_half hI hB htop.max)
          have h := tM_drop_or_half s C x hB htop.max
          have h4 := Finset.add_sum_erase σ.B (fun g => 3 ^ gateHeight C g) hB
          have w1 : leafWt C ⟨σ.A, σ.B.erase v, σ.I⟩ ≤ leafWt C σ := by
            have h5 : ∑ g ∈ σ.B.erase v, 3 ^ gateHeight C g ≤ ∑ g ∈ σ.B, 3 ^ gateHeight C g :=
              Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
            unfold leafWt; dsimp only; omega
          have w2 : leafWt C ⟨insert v σ.A, σ.B.erase v, σ.I⟩ ≤ leafWt C σ := by
            unfold leafWt; dsimp only at *; rw [Finset.sum_insert hvA]; omega
          have h1' := h1.trans (mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).mpr w1) hlog)
          have h2' := h2.trans (mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).mpr w2) hlog)
          have hη := s.η₂_nonneg; have hη' := s.η₂_le_one
          calc _ ≤ _ := h
            _ ≤ (1 - s.η₂) * (Real.log 2 * (leafWt C σ : ℝ)) + s.η₂ * (Real.log 2 * (leafWt C σ : ℝ)) :=
              add_le_add (mul_le_mul_of_nonneg_left h1' (by linarith)) (mul_le_mul_of_nonneg_left h2' hη)
            _ = _ := by ring
      · rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty] at hne
        obtain ⟨A, B, I⟩ := σ
        obtain ⟨rfl, rfl⟩ := hne
        refine (tM_terminal s C x I).trans (le_of_eq ?_)
        unfold leafWt; simp [mul_comm]
  exact fun σ => main _ σ rfl

/-- Terminal bound: a frontier of height at most `2` is dominated by its at most `9` primary
ancestors per gate. -/
lemma tM_terminal_two (hd₁ : s.d₁ = 0) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hterm : 9 * Real.log 2 ≤ C₀ * s.η₂) (hI : FrontierInv C σ) (ht : HeightLe C 2 σ) :
    tM s C x σ ≤ C₀ * pot s 1 σ := by
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h := tM_le_leafWt (s := s) hd₁ x σ hI
  have hS : ∀ S : Finset (Fin G), S ⊆ σ.A ∪ σ.B → ∑ g ∈ S, 3 ^ gateHeight C g ≤ 9 * S.card := by
    intro S hS
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum (fun g hg => (Nat.pow_le_pow_right (by norm_num) (ht g (hS hg))).trans (by norm_num))
  have hw : leafWt C σ ≤ 9 * (σ.A.card + σ.B.card + σ.I.card) := by
    have a := hS σ.A Finset.subset_union_left
    have b := hS σ.B Finset.subset_union_right
    unfold leafWt; omega
  have hw' : (leafWt C σ : ℝ) ≤ 9 * ((σ.A.card : ℝ) + σ.B.card + σ.I.card) := by exact_mod_cast hw
  have hη := s.η₂_nonneg; have hη' := s.η₂_le_one
  have hA : (0 : ℝ) ≤ σ.A.card := Nat.cast_nonneg _
  have hBI : (0 : ℝ) ≤ (σ.A.card : ℝ) + σ.B.card + σ.I.card := by positivity
  calc _ ≤ _ := h
    _ ≤ Real.log 2 * (9 * ((σ.A.card : ℝ) + σ.B.card + σ.I.card)) := mul_le_mul_of_nonneg_left hw' hlog
    _ = (9 * Real.log 2) * ((σ.A.card : ℝ) + σ.B.card + σ.I.card) := by ring
    _ ≤ (C₀ * s.η₂) * ((σ.A.card : ℝ) + σ.B.card + σ.I.card) := mul_le_mul_of_nonneg_right hterm hBI
    _ = C₀ * (s.η₂ * σ.A.card + s.η₂ * σ.B.card + s.η₂ / 1 * σ.I.card) := by ring
    _ ≤ _ := by
        unfold pot
        apply mul_le_mul_of_nonneg_left _ hC₀
        have := mul_le_mul_of_nonneg_right hη' hA
        linarith

end Lemmas

end InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport
