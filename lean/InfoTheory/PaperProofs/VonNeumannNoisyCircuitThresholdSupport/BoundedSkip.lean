import InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport.UnlayeredComplements
import InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport.ProfileTable

/-!
# Bounded Skip Spans (Theorem 5(2))

The chasing argument: after an exceptional gate is opened, a strong parent `a` that is observed in
`B` is a proper ancestor of another observed gate `b`. Opening gates on the paths from `a` forces a
repeated wire within the profile bound `L_D`.
-/

namespace InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport

open InfoTheory InfoTheory.Problems.VonNeumannNoisyCircuitThreshold

section Chase

variable {n G : ℕ} {s : NoiseSplit} {C : BoolCircuit n 3 G} {x : Fin n → Bool} {C₀ : ℝ} {b₀ : ℕ}

/-- Remove `b` from the frontier. -/
def rmSt {n G : ℕ} (σ : FrontierState n G) (b : Fin G) : FrontierState n G :=
  ⟨σ.A.erase b, σ.B.erase b, σ.I⟩

/-- Replace `b` by its fully noised parents. -/
def opSt {n K G : ℕ} (C : BoolCircuit n K G) (σ : FrontierState n G) (b : Fin G) :
    FrontierState n G :=
  ⟨σ.A.erase b, σ.B.erase b ∪ gateParents C b, σ.I ∪ primParents C b⟩

lemma rmSt_inv {σ : FrontierState n G} (hI : FrontierInv C σ) (b : Fin G) :
    FrontierInv C (rmSt σ b) := by
  refine ⟨Finset.disjoint_of_subset_left (Finset.erase_subset _ _)
    (Finset.disjoint_of_subset_right (Finset.erase_subset _ _) hI.1), fun a ha c hc => ?_⟩
  refine hI.2 a (Finset.mem_of_mem_erase ha) c ?_
  rcases Finset.mem_union.mp hc with h | h
  · exact Finset.mem_union_left _ (Finset.mem_of_mem_erase h)
  · exact Finset.mem_union_right _ (Finset.mem_of_mem_erase h)

lemma opSt_inv {σ : FrontierState n G} (hI : FrontierInv C σ) {b : Fin G} (hb : b ∈ σ.A ∪ σ.B) :
    FrontierInv C (opSt C σ b) := by
  have key : ∀ a ∈ σ.A.erase b, ∀ g ∈ gateParents C b, ¬ (a = g ∨ ProperAnc C a g) := by
    intro a ha g hg h
    obtain ⟨j, hj⟩ := mem_gateParents.mp hg
    have h2 : ProperAnc C a b := by
      rcases h with rfl | h
      · exact parent_properAnc hj
      · exact Relation.TransGen.trans h (parent_properAnc hj)
    exact hI.2 a (Finset.mem_of_mem_erase ha) b hb h2
  constructor
  · rw [Finset.disjoint_left]; intro a ha h
    rcases Finset.mem_union.mp h with h | h
    · exact Finset.disjoint_left.mp hI.1 (Finset.mem_of_mem_erase ha) (Finset.mem_of_mem_erase h)
    · exact key a ha a h (Or.inl rfl)
  · intro a ha c hc
    rcases Finset.mem_union.mp hc with h | h
    · exact hI.2 a (Finset.mem_of_mem_erase ha) c (Finset.mem_union_left _ (Finset.mem_of_mem_erase h))
    · rcases Finset.mem_union.mp h with h | h
      · exact hI.2 a (Finset.mem_of_mem_erase ha) c
          (Finset.mem_union_right _ (Finset.mem_of_mem_erase h))
      · exact fun hh => key a ha c h (Or.inr hh)

lemma opSt_mu {σ : FrontierState n G} (hI : FrontierInv C σ) {b : Fin G} (hb : b ∈ σ.A ∪ σ.B)
    (hb₀ : 2 * 3 < b₀) : mu b₀ (opSt C σ b) < mu b₀ σ := by
  rcases Finset.mem_union.mp hb with hA | hB
  · have hbB : b ∉ σ.B := Finset.disjoint_left.mp hI.1 hA
    have : opSt C σ b = openSt C σ b := by unfold opSt openSt; rw [Finset.erase_eq_of_notMem hbB]
    rw [this]; exact openSt_mu hb₀ hA
  · have hbA : b ∉ σ.A := Finset.disjoint_right.mp hI.1 hB
    have h1 := mu_lt_halfB (b := b₀) (by omega) hB hbA
    have h2 := openSt_mu (C := C) (σ := ⟨insert b σ.A, σ.B.erase b, σ.I⟩) (v := b) hb₀
      (Finset.mem_insert_self _ _)
    have : opSt C σ b = openSt C ⟨insert b σ.A, σ.B.erase b, σ.I⟩ b := by
      unfold opSt openSt; dsimp only
      rw [Finset.erase_insert hbA, Finset.erase_eq_of_notMem hbA]
    rw [this]; exact h2.trans h1

lemma rmSt_mu {σ : FrontierState n G} (hI : FrontierInv C σ) {b : Fin G} (hb : b ∈ σ.A ∪ σ.B)
    (hb₀ : 2 * 3 < b₀) : mu b₀ (rmSt σ b) < mu b₀ σ := by
  rcases Finset.mem_union.mp hb with hA | hB
  · have hbB : b ∉ σ.B := Finset.disjoint_left.mp hI.1 hA
    have : rmSt σ b = dropSt σ b := by unfold rmSt dropSt; rw [Finset.erase_eq_of_notMem hbB]
    rw [this]; exact dropSt_mu hb₀ hA
  · have hbA : b ∉ σ.A := Finset.disjoint_right.mp hI.1 hB
    have : rmSt σ b = ⟨σ.A, σ.B.erase b, σ.I⟩ := by unfold rmSt; rw [Finset.erase_eq_of_notMem hbA]
    rw [this]; exact mu_lt_dropB (by omega) hB

/-- Opening a maximal frontier gate succeeds with rate `η₁` in `A` and `η₁ η₂` in `B`. -/
lemma tM_op {σ : FrontierState n G} (hI : FrontierInv C σ) {b : Fin G} (hb : b ∈ σ.A ∪ σ.B)
    (hmax : ∀ w ∈ σ.A ∪ σ.B, ¬ ProperAnc C b w) :
    ∃ w : ℝ, (b ∈ σ.A ∧ w = 1 ∨ b ∈ σ.B ∧ w = s.η₂) ∧
      tM s C x σ ≤ (1 - s.η₁ * w) * tM s C x (rmSt σ b) + s.η₁ * w * tM s C x (opSt C σ b) := by
  rcases Finset.mem_union.mp hb with hA | hB
  · have hbB : b ∉ σ.B := Finset.disjoint_left.mp hI.1 hA
    refine ⟨1, Or.inl ⟨hA, rfl⟩, ?_⟩
    have h := tM_open s C x hA hbB hmax
    unfold rmSt opSt
    rw [Finset.erase_eq_of_notMem hbB, mul_one]; exact h
  · have hbA : b ∉ σ.A := Finset.disjoint_right.mp hI.1 hB
    refine ⟨s.η₂, Or.inr ⟨hB, rfl⟩, ?_⟩
    have h1 := tM_drop_or_half s C x hB hmax
    have h2 := tM_open s C x (σ := ⟨insert b σ.A, σ.B.erase b, σ.I⟩) (v := b)
      (Finset.mem_insert_self _ _) (Finset.notMem_erase _ _) (fun w hw => by
        rcases Finset.mem_union.mp hw with h | h
        · rcases Finset.mem_insert.mp h with rfl | h
          · intro hh; have := gateHeight_lt_of_properAnc C hh; omega
          · exact hmax w (Finset.mem_union_left _ h)
        · exact hmax w (Finset.mem_union_right _ (Finset.mem_of_mem_erase h)))
    dsimp only at h2
    rw [Finset.erase_insert hbA] at h2
    unfold rmSt opSt
    rw [Finset.erase_eq_of_notMem hbA]
    have h3 := mul_le_mul_of_nonneg_left h2 s.η₂_nonneg
    calc _ ≤ _ := h1
      _ ≤ (1 - s.η₂) * tM s C x ⟨σ.A, σ.B.erase b, σ.I⟩ + s.η₂ * ((1 - s.η₁) *
          tM s C x ⟨σ.A, σ.B.erase b, σ.I⟩ + s.η₁ * tM s C x ⟨σ.A, σ.B.erase b ∪ gateParents C b,
          σ.I ∪ primParents C b⟩) := by linarith
      _ = _ := by ring

lemma pot_rmSt {σ : FrontierState n G} (hI : FrontierInv C σ) {b : Fin G} {w : ℝ}
    (hw : b ∈ σ.A ∧ w = 1 ∨ b ∈ σ.B ∧ w = s.η₂) : pot s 2 (rmSt σ b) = pot s 2 σ - w := by
  unfold pot rmSt; dsimp only
  rcases hw with ⟨hA, rfl⟩ | ⟨hB, rfl⟩
  · rw [Finset.erase_eq_of_notMem (Finset.disjoint_left.mp hI.1 hA), card_erase_real hA]; ring
  · rw [Finset.erase_eq_of_notMem (Finset.disjoint_right.mp hI.1 hB), card_erase_real hB]; ring

lemma pot_opSt {σ : FrontierState n G} (hI : FrontierInv C σ) {b : Fin G} {w : ℝ}
    (hw : b ∈ σ.A ∧ w = 1 ∨ b ∈ σ.B ∧ w = s.η₂) {N : ℕ}
    (hN : (gateParents C b \ (rmSt σ b).B).card + (primParents C b \ (rmSt σ b).I).card ≤ N) :
    pot s 2 (opSt C σ b) ≤ pot s 2 σ - w + s.η₂ * N := by
  have h1 : (((rmSt σ b).B ∪ gateParents C b).card : ℝ) =
      (rmSt σ b).B.card + (gateParents C b \ (rmSt σ b).B).card := by
    rw [← Finset.union_sdiff_self_eq_union, Finset.card_union_of_disjoint Finset.disjoint_sdiff]
    push_cast; ring
  have h2 : (((rmSt σ b).I ∪ primParents C b).card : ℝ) =
      (rmSt σ b).I.card + (primParents C b \ (rmSt σ b).I).card := by
    rw [← Finset.union_sdiff_self_eq_union, Finset.card_union_of_disjoint Finset.disjoint_sdiff]
    push_cast; ring
  have h3 : pot s 2 (opSt C σ b) = pot s 2 (rmSt σ b) +
      s.η₂ * ((gateParents C b \ (rmSt σ b).B).card : ℝ) +
      s.η₂ / 2 * ((primParents C b \ (rmSt σ b).I).card : ℝ) := by
    unfold pot
    change ((rmSt σ b).A.card : ℝ) + s.η₂ * (((rmSt σ b).B ∪ gateParents C b).card : ℝ) +
      s.η₂ / 2 * (((rmSt σ b).I ∪ primParents C b).card : ℝ) = _
    rw [h1, h2]; ring
  rw [h3, pot_rmSt hI hw]
  have hN' : ((gateParents C b \ (rmSt σ b).B).card : ℝ) +
      ((primParents C b \ (rmSt σ b).I).card : ℝ) ≤ N := by exact_mod_cast hN
  have hη := s.η₂_nonneg
  have hp : (0 : ℝ) ≤ ((primParents C b \ (rmSt σ b).I).card : ℝ) := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hN' hη, mul_nonneg hη hp]

/-- **Terminal opening.** If a maximal frontier gate `b` has a saved slot, opening it saves
`w (1 - 2η)` in potential. -/
lemma chase_terminal {σ : FrontierState n G} (hC₀ : 0 ≤ C₀) (hb₀ : 2 * 3 < b₀)
    (hI : FrontierInv C σ) {b : Fin G} (hb : b ∈ σ.A ∪ σ.B)
    (hmax : ∀ w ∈ σ.A ∪ σ.B, ¬ ProperAnc C b w)
    (IH : BelowBound s C x 2 C₀ (fun _ => 0) b₀ σ) (hs : SlotSaved C (rmSt σ b) b) :
    ∃ w : ℝ, (b ∈ σ.A ∧ w = 1 ∨ b ∈ σ.B ∧ w = s.η₂) ∧
      tM s C x σ ≤ C₀ * (pot s 2 σ - w * (1 - 2 * (s.η₁ * s.η₂))) := by
  obtain ⟨w, hw, h⟩ := tM_op (s := s) (x := x) hI hb hmax
  refine ⟨w, hw, ?_⟩
  have h1 := IH _ (rmSt_mu hI hb hb₀) (rmSt_inv hI b)
  have h2 := IH _ (opSt_mu hI hb hb₀) (opSt_inv hI hb)
  have hp := pot_opSt (s := s) hI hw (new_card_le_of_saved C (rmSt σ b) b hs)
  rw [pot_rmSt hI hw, add_zero] at h1
  rw [add_zero] at h2
  have hw0 : 0 ≤ w := by rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩; norm_num; exact s.η₂_nonneg
  have hw1 : w ≤ 1 := by rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact le_rfl; exact s.η₂_le_one
  have hr0 : 0 ≤ s.η₁ * w := mul_nonneg s.η₁_nonneg hw0
  have hr1 : s.η₁ * w ≤ 1 := mul_le_one₀ s.η₁_le_one hw0 hw1
  have h2' := h2.trans (mul_le_mul_of_nonneg_left hp hC₀)
  calc _ ≤ _ := h
    _ ≤ (1 - s.η₁ * w) * (C₀ * (pot s 2 σ - w)) +
        s.η₁ * w * (C₀ * (pot s 2 σ - w + s.η₂ * ((3 - 1 : ℕ) : ℝ))) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (by linarith)) (mul_le_mul_of_nonneg_left h2' hr0)
    _ = _ := by push_cast; ring

/-- **Chasing lemma.** `a ∈ B` is a proper ancestor of the frontier gate `b`. If `P` is dominated by
the profile table at the depths of `a` and `b` below `H`, the state saves `(c/η₁) P` in potential,
where `c = 3η - 1`. -/
theorem chase {R : ℕ → ℕ → ℚ} {D H : ℕ} {L : ℚ}
    (hR : TableOk (fun d e => 0 < d ∧ d ≤ D ∧ e < d) R L) (hC₀ : 0 ≤ C₀) (hb₀ : 2 * 3 < b₀)
    (hα : 5 / 6 ≤ s.η₁) (hη : 1 / 3 ≤ s.η₁ * s.η₂)
    (hcL : (3 * (s.η₁ * s.η₂) - 1) * (L : ℝ) ≤ 1 / 3) :
    ∀ (N : ℕ) (σ : FrontierState n G), mu b₀ σ = N → FrontierInv C σ →
      BelowBound s C x 2 C₀ (fun _ => 0) b₀ σ →
      (∀ g ∈ σ.A ∪ σ.B, gateHeight C g ≤ H) → (∀ g ∈ σ.B, gateHeight C g < H) →
      ∀ a ∈ σ.B, ∀ b ∈ σ.A ∪ σ.B, ProperAnc C a b → H ≤ gateHeight C a + D →
      ∀ P : ℝ, P ≤ (R (H - gateHeight C a) (H - gateHeight C b) : ℝ) →
        tM s C x σ ≤ C₀ * (pot s 2 σ - (3 * (s.η₁ * s.η₂) - 1) / s.η₁ * P) := by
  have hα0 : 0 < s.η₁ := by linarith
  have hc0 : 0 ≤ 3 * (s.η₁ * s.η₂) - 1 := by linarith
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro σ hN hI IH hH hHB a ha b hb hab hD P hP
  -- reduce to a maximal `b`
  obtain ⟨a', b', ha', hb', hab', hD', hP', hmax'⟩ : ∃ a' b' : Fin G, a' ∈ σ.B ∧ b' ∈ σ.A ∪ σ.B ∧
      ProperAnc C a' b' ∧ H ≤ gateHeight C a' + D ∧
      P ≤ (R (H - gateHeight C a') (H - gateHeight C b') : ℝ) ∧
      ∀ w ∈ σ.A ∪ σ.B, ¬ ProperAnc C b' w := by
    classical
    by_cases hmax : ∀ w ∈ σ.A ∪ σ.B, ¬ ProperAnc C b w
    · exact ⟨a, b, ha, hb, hab, hD, hP, hmax⟩
    · push Not at hmax
      obtain ⟨w₀, hw₀, hbw₀⟩ := hmax
      have hbB : b ∈ σ.B := by
        rcases Finset.mem_union.mp hb with h | h
        · exact absurd hbw₀ (hI.2 b h w₀ hw₀)
        · exact h
      obtain ⟨b', hb', hmaxb'⟩ := Finset.exists_max_image
        ((σ.A ∪ σ.B).filter (fun w => ProperAnc C b w)) (gateHeight C)
        ⟨w₀, Finset.mem_filter.mpr ⟨hw₀, hbw₀⟩⟩
      rw [Finset.mem_filter] at hb'
      have h1 := gateHeight_lt_of_properAnc C hab
      have h2 := gateHeight_lt_of_properAnc C hb'.2
      have h3 := hH b' hb'.1
      refine ⟨b, b', hbB, hb'.1, hb'.2, by omega, hP.trans ?_, fun w hw hbw => ?_⟩
      · exact_mod_cast hR.block (H - gateHeight C a) (H - gateHeight C b) (by omega)
          (H - gateHeight C b') (by omega)
      · have h4 := hmaxb' w (Finset.mem_filter.mpr ⟨hw, Relation.TransGen.trans hb'.2 hbw⟩)
        have h5 := gateHeight_lt_of_properAnc C hbw
        omega
  clear hP hD hab hb ha a b
  have hlt := gateHeight_lt_of_properAnc C hab'
  have hbH := hH b' hb'
  have hdom : 0 < H - gateHeight C a' ∧ H - gateHeight C a' ≤ D ∧
      H - gateHeight C b' < H - gateHeight C a' := by omega
  have hR1 : (1 : ℝ) ≤ R (H - gateHeight C a') (H - gateHeight C b') := by
    exact_mod_cast hR.one_le _ _
  set r₀ : ℝ := (R (H - gateHeight C a') (H - gateHeight C b') : ℝ) with hr₀
  have hne : a' ≠ b' := by rintro rfl; omega
  -- the opening rate dominates the table rate
  have hrate : ∀ w : ℝ, (b' ∈ σ.A ∧ w = 1 ∨ b' ∈ σ.B ∧ w = s.η₂) →
      ((rateLB (H - gateHeight C b') : ℚ) : ℝ) ≤ s.η₁ * w := by
    rintro w (⟨_, rfl⟩ | ⟨hB, rfl⟩)
    · unfold rateLB; split_ifs <;> push_cast <;> linarith
    · have := hHB b' hB
      unfold rateLB; rw [if_neg (by omega)]; push_cast; linarith
  have hsLB : (0 : ℝ) < ((rateLB (H - gateHeight C b') : ℚ) : ℝ) := by exact_mod_cast rateLB_pos _
  have hstep : ∀ w : ℝ, (b' ∈ σ.A ∧ w = 1 ∨ b' ∈ σ.B ∧ w = s.η₂) → 0 < s.η₁ * w ∧
      P / (s.η₁ * w) ≤ r₀ / ((rateLB (H - gateHeight C b') : ℚ) : ℝ) := by
    intro w hw
    have h1 := hrate w hw
    have h0 : 0 < s.η₁ * w := lt_of_lt_of_le hsLB h1
    refine ⟨h0, ?_⟩
    calc P / (s.η₁ * w) ≤ r₀ / (s.η₁ * w) := div_le_div_of_nonneg_right hP' h0.le
      _ ≤ _ := div_le_div_of_nonneg_left (by linarith) hsLB h1
  by_cases hs : SlotSaved C (rmSt σ b') b'
  · -- terminal opening
    obtain ⟨w, hw, h⟩ := chase_terminal (x := x) hC₀ hb₀ hI hb' hmax' IH hs
    obtain ⟨h0, h1⟩ := hstep w hw
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hC₀)
    have h2 : (1 : ℝ) + r₀ / ((rateLB (H - gateHeight C b') : ℚ) : ℝ) ≤ L := by
      have := hR.bound _ _ hdom
      rw [hr₀]; exact_mod_cast this
    have h3 : (3 * (s.η₁ * s.η₂) - 1) * (1 + P / (s.η₁ * w)) ≤ s.η₁ * s.η₂ := by
      have := mul_le_mul_of_nonneg_left (show 1 + P / (s.η₁ * w) ≤ (L : ℝ) by linarith) hc0
      linarith
    have h4 : (3 * (s.η₁ * s.η₂) - 1) / s.η₁ * P ≤ w * (1 - 2 * (s.η₁ * s.η₂)) := by
      have h5 := mul_le_mul_of_nonneg_left h3 h0.le
      have h6 : s.η₁ * w * ((3 * (s.η₁ * s.η₂) - 1) * (1 + P / (s.η₁ * w))) =
          (3 * (s.η₁ * s.η₂) - 1) * (s.η₁ * w + P) := by
        have h7 : s.η₁ * w * (1 + P / (s.η₁ * w)) = s.η₁ * w + P := by
          rw [mul_add, mul_div_cancel₀ _ h0.ne', mul_one]
        rw [← h7]; ring
      rw [h6] at h5
      rw [div_mul_eq_mul_div, div_le_iff₀ hα0]
      nlinarith
    linarith
  · -- opening without a saving
    obtain ⟨w, hw, h⟩ := tM_op (s := s) (x := x) hI hb' hmax'
    obtain ⟨h0, h1⟩ := hstep w hw
    -- the parent of `b'` on a path from `a'`
    obtain ⟨p, hp1, hp2⟩ := Relation.TransGen.tail'_iff.mp hab'
    obtain ⟨j, hj⟩ := isDirect_iff.mp hp2
    have haB : a' ∈ (rmSt σ b').B := Finset.mem_erase.mpr ⟨hne, ha'⟩
    have hap : ProperAnc C a' p := by
      rcases Relation.reflTransGen_iff_eq_or_transGen.mp hp1 with h | h
      · exfalso; apply hs
        right; exact ⟨j, Or.inl ⟨a', haB, by rw [hj, h]⟩⟩
      · exact h
    have hpb := height_parent_lt hj
    have hap' := gateHeight_lt_of_properAnc C hap
    have hmu := opSt_mu (C := C) hI hb' hb₀
    have hinv := opSt_inv (C := C) hI hb'
    have hgH : ∀ g ∈ (opSt C σ b').B, gateHeight C g < H := by
      intro g hg
      rcases Finset.mem_union.mp hg with h | h
      · exact hHB g (Finset.mem_of_mem_erase h)
      · obtain ⟨j', hj'⟩ := mem_gateParents.mp h
        have := height_parent_lt hj'; omega
    have hrec := ih _ (hN ▸ hmu) (opSt C σ b') rfl hinv (IH.mono hmu)
      (fun g hg => by
        rcases Finset.mem_union.mp hg with h | h
        · exact hH g (Finset.mem_union_left _ (Finset.mem_of_mem_erase h))
        · exact (hgH g h).le) hgH a' (Finset.mem_union_left _ haB) p
      (Finset.mem_union_right _ (Finset.mem_union_right _ (mem_gateParents.mpr ⟨j, hj⟩))) hap hD'
      (1 + P / (s.η₁ * w)) (by
        have h2 := hR.next _ _ hdom (H - gateHeight C p) (by omega) (by omega)
        have h3 : (1 : ℝ) + r₀ / ((rateLB (H - gateHeight C b') : ℚ) : ℝ) ≤
            R (H - gateHeight C a') (H - gateHeight C p) := by rw [hr₀]; exact_mod_cast h2
        linarith)
    have hrm := IH _ (rmSt_mu (C := C) hI hb' hb₀) (rmSt_inv hI b')
    rw [pot_rmSt hI hw, add_zero] at hrm
    have hpot := pot_opSt (s := s) hI hw (new_card_le C (rmSt σ b') b')
    have hr1 : s.η₁ * w ≤ 1 := by
      rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · rw [mul_one]; exact s.η₁_le_one
      · exact mul_le_one₀ s.η₁_le_one s.η₂_nonneg s.η₂_le_one
    have hrec' := hrec.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hpot _) hC₀)
    calc _ ≤ _ := h
      _ ≤ (1 - s.η₁ * w) * (C₀ * (pot s 2 σ - w)) + s.η₁ * w * (C₀ * (pot s 2 σ - w + s.η₂ * ((3 : ℕ) : ℝ)
          - (3 * (s.η₁ * s.η₂) - 1) / s.η₁ * (1 + P / (s.η₁ * w)))) :=
          add_le_add (mul_le_mul_of_nonneg_left hrm (by linarith)) (mul_le_mul_of_nonneg_left hrec' h0.le)
      _ = _ := by
          have hw0 : w ≠ 0 := by rintro rfl; simp at h0
          push_cast; field_simp; ring

end Chase

/-! ## `D`-skip-bounded circuits -/

/-- `D`-skip-bounded circuits: every `f_25`-type gate with three distinct noisy parents whose weak
parent is uniquely highest has a strong parent within `D` heights of the gate, or one that directly
feeds the weak parent. -/
def SkipBounded (D : ℕ) {n G : ℕ} (C : BoolCircuit n 3 G) : Prop :=
  ∀ (v : Fin G) (j : Fin 3), IsWeakSlot (C.gateFn v) j → Function.Injective (pw C v) →
    (∀ i, ∃ g, pw C v i = gw g) → (∀ i, i ≠ j → slotHeight C v i < slotHeight C v j) →
    ∃ i, i ≠ j ∧ (gateHeight C v ≤ slotHeight C v i + D ∨
      ∃ (g : Fin G) (k : Fin 3), pw C v j = gw g ∧ pw C g k = pw C v i)

/-- The class of `D`-skip-bounded circuits over all `256` gates. -/
def skipBoundedCircuits (D : ℕ) : CircuitClass 3 := fun _ _ C => SkipBounded D C

lemma invariant_skipBounded (D : ℕ) : InvariantUnderGateFlip (skipBoundedCircuits D) := by
  intro n G C hC e v j hw hinj hg hlow
  rw [flipGates_gateFn, isWeakSlot_xor] at hw
  simp only [slotHeight_flip] at hlow
  obtain ⟨i, hi, h⟩ := hC v j hw hinj hg hlow
  refine ⟨i, hi, ?_⟩
  rw [slotHeight_flip, gateHeight_flip]
  exact h

/-- `η₀ = (1 - 2δ₀)²` at `δ₀ = 16429/78125`. -/
noncomputable def etaZero : ℝ := (1 - 2 * (16429 / 78125 : ℝ)) ^ 2

/-- `η_D = 1/3 + min(η₀ - 1/3, 1/(9 L_D))`. -/
noncomputable def etaD (D : ℕ) : ℝ :=
  1 / 3 + min (etaZero - 1 / 3) (1 / (9 * ((profileBound D : ℚ) : ℝ)))

/-- `δ_D = (1 - √η_D) / 2`. -/
noncomputable def deltaD (D : ℕ) : ℝ := (1 - Real.sqrt (etaD D)) / 2

lemma profileBound_real (D : ℕ) : (4 : ℝ) ≤ ((profileBound D : ℚ) : ℝ) := by
  exact_mod_cast four_le_profileBound D

lemma etaD_gt (D : ℕ) : 1 / 3 < etaD D := by
  have h := profileBound_real D
  have h1 : 0 < 1 / (9 * ((profileBound D : ℚ) : ℝ)) := by positivity
  have h2 : (0 : ℝ) < etaZero - 1 / 3 := by unfold etaZero; norm_num
  unfold etaD
  linarith [lt_min h2 h1]

lemma etaD_le (D : ℕ) : etaD D ≤ etaZero := by
  unfold etaD; linarith [min_le_left (etaZero - 1 / 3) (1 / (9 * ((profileBound D : ℚ) : ℝ)))]

lemma etaD_excess (D : ℕ) : (3 * etaD D - 1) * ((profileBound D : ℚ) : ℝ) ≤ 1 / 3 := by
  have h := profileBound_real D
  have h1 := min_le_right (etaZero - 1 / 3) (1 / (9 * ((profileBound D : ℚ) : ℝ)))
  have h2 : 3 * etaD D - 1 ≤ 3 * (1 / (9 * ((profileBound D : ℚ) : ℝ))) := by unfold etaD; linarith
  calc _ ≤ 3 * (1 / (9 * ((profileBound D : ℚ) : ℝ))) * ((profileBound D : ℚ) : ℝ) :=
        mul_le_mul_of_nonneg_right h2 (by linarith)
    _ = 1 / 3 := by field_simp; norm_num

lemma one_sub_two_deltaD (D : ℕ) : 1 - 2 * deltaD D = Real.sqrt (etaD D) := by
  unfold deltaD; ring

lemma one_sub_two_deltaD_sq (D : ℕ) : (1 - 2 * deltaD D) ^ 2 = etaD D := by
  rw [one_sub_two_deltaD, Real.sq_sqrt (by linarith [etaD_gt D])]

lemma deltaD_ge (D : ℕ) : 16429 / 78125 ≤ deltaD D := by
  have h : Real.sqrt (etaD D) ≤ 1 - 2 * (16429 / 78125 : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, etaD_le D⟩
  unfold deltaD; linarith

/-- `δ_D` lies strictly below the Evans--Schulman value `1/2 - 1/(2√3)`. -/
theorem deltaD_lt_evansSchulman (D : ℕ) : deltaD D < 1 / 2 - 1 / (2 * Real.sqrt 3) := by
  have h : Real.sqrt (1 / 3) < Real.sqrt (etaD D) := Real.sqrt_lt_sqrt (by norm_num) (etaD_gt D)
  rw [Real.sqrt_div (by norm_num), Real.sqrt_one] at h
  have h1 : 1 / (2 * Real.sqrt 3) = 1 / Real.sqrt 3 / 2 := by field_simp
  rw [h1]; unfold deltaD; linarith

lemma deltaD_lt_half (D : ℕ) : deltaD D < 1 / 2 := by
  have : 0 < Real.sqrt (etaD D) := Real.sqrt_pos.mpr (by linarith [etaD_gt D])
  unfold deltaD; linarith

/-- `δ_D = 16429/78125` for `D = 1, 2, 3`. -/
theorem deltaD_eq_of_le_three {D : ℕ} (h1 : 1 ≤ D) (h3 : D ≤ 3) : deltaD D = 16429 / 78125 := by
  obtain ⟨a1, a2, a3⟩ := profileBound_exact_1_2_3
  have hL : ((profileBound D : ℚ) : ℝ) ≤ 784 / 25 := by
    interval_cases D
    · rw [a1]; norm_num
    · rw [a2]; norm_num
    · rw [a3]; norm_num
  have h4 := profileBound_real D
  have h5 : 1 / (9 * (784 / 25 : ℝ)) ≤ 1 / (9 * ((profileBound D : ℚ) : ℝ)) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  have h6 : etaZero - 1 / 3 ≤ 1 / (9 * (784 / 25 : ℝ)) := by unfold etaZero; norm_num
  have h7 : etaD D = etaZero := by unfold etaD; rw [min_eq_left (h6.trans h5)]; ring
  unfold deltaD
  rw [h7, etaZero, Real.sqrt_sq (by norm_num)]; norm_num

lemma sqSens_skipBounded {D n G : ℕ} (C : BoolCircuit n 3 G) (hC : SkipBounded D C)
    (x : Fin n → Bool) : squaredSensitivity C (deltaD D) x ≤ 4 * Real.log 2 := by
  have h0 := deltaD_ge D
  have h1' := (deltaD_lt_half D).le
  set s := k3SplitAt (deltaD D) h0 h1' with hs
  have hηs : s.η₁ * s.η₂ = etaD D := (k3SplitAt_η h0 h1').trans (one_sub_two_deltaD_sq D)
  have hη₂ : s.η₂ = 6241 / 15625 := k3SplitAt_η₂ h0 h1'
  have hη : 1 / 3 ≤ s.η₁ * s.η₂ := by rw [hηs]; exact (etaD_gt D).le
  have hα : 5 / 6 ≤ s.η₁ := by rw [hη₂] at hη; linarith
  have hcL : (3 * (s.η₁ * s.η₂) - 1) * ((profileBound D : ℚ) : ℝ) ≤ 1 / 3 := by
    rw [hηs]; exact etaD_excess D
  have hL4 := profileBound_real D
  obtain ⟨R, hR⟩ := exists_profileTable D
  obtain ⟨hn1, hn2⟩ := k3_numerics h0 h1'
  have hlog : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  set C₀ : ℝ := 2 * Real.log 2 / s.η₂ with hC₀
  have hq : 0 < s.η₂ := by rw [hη₂]; norm_num
  have hC₀0 : 0 ≤ C₀ := by positivity
  have hE : ConeMono C (fun _ : FrontierState n G => (0 : ℝ)) := fun _ _ _ => le_rfl
  have hα0 : 0 < s.η₁ := by linarith
  have hc0 : 0 ≤ 3 * (s.η₁ * s.η₂) - 1 := by linarith
  have hind := peel_induction s C x (m := 2) hC₀0 (le_of_eq (by rw [hC₀]; field_simp))
    (fun _ => 0) hE (fun _ => le_rfl) (b := 7) (by norm_num) (fun σ v hI hv htop hB IH => by
      rcases k3_dichotomy (k3_localCert_at h0 h1') hn1 hn2 hC₀0 hE (by norm_num) hI hv htop hB IH with
        h | ⟨j, u, hst⟩
      · exact h
      · have hvB : v ∉ σ.B := Finset.disjoint_left.mp hI.1 hv
        have hvU : v ∈ σ.A ∪ σ.B := Finset.mem_union_left _ hv
        have hinj : Function.Injective (pw C v) := fun i i' he => by
          by_contra hne; exact hst.notSaved (Or.inl ⟨i, i', hne, he⟩)
        obtain ⟨i, hij, hi⟩ := hC v j hst.weak hinj (fun i => ⟨u i, hst.wire i⟩) (fun i hi => by
          rw [slotHeight_gate (hst.wire i), slotHeight_gate (hst.wire j)]; exact hst.lower i hi)
        rw [slotHeight_gate (hst.wire i)] at hi
        -- a certified fresh strong parent closes the step
        by_cases hfr : FreshSlots C σ v {i} u
        · have hc : LocalCert s (C.gateFn v) {i} 1 := by
            rcases k3_localCert_at h0 h1' (C.gateFn v) i with hc | hw'
            · exact hc
            · exact absurd (isWeakSlot_unique hw' hst.weak) hij
          exact (step_fresh (by norm_num) hC₀0 hE (by norm_num) hI hv htop IH hfr hc).trans
            (le_of_eq (by ring))
        -- the opened state
        have hτinv := (frontierInv_peel_A_bsc C hI htop hv rfl).2.2.1
        have hτmu := openSt_mu (C := C) (σ := σ) (v := v) (b := 7) (by norm_num) hv
        have hmemB : ∀ k, u k ∈ (openSt C σ v).B := fun k =>
          Finset.mem_union_right _ (mem_gateParents.mpr ⟨k, hst.wire k⟩)
        have hBlt : ∀ g ∈ (openSt C σ v).B, gateHeight C g < gateHeight C v := by
          intro g hg
          rcases Finset.mem_union.mp hg with h | h
          · exact lt_of_le_of_ne (htop g (Finset.mem_union_right _ h)) (hB g h)
          · obtain ⟨j', hj'⟩ := mem_gateParents.mp h; exact height_parent_lt hj'
        have hle : ∀ g ∈ (openSt C σ v).A ∪ (openSt C σ v).B, gateHeight C g ≤ gateHeight C v := by
          intro g hg
          rcases Finset.mem_union.mp hg with h | h
          · exact htop g (Finset.mem_union_left _ (Finset.mem_of_mem_erase h))
          · exact (hBlt g h).le
        -- the opened state saves `c / η₁`
        have hsave : tM s C x (openSt C σ v) ≤
            C₀ * (pot s 2 (openSt C σ v) - (3 * (s.η₁ * s.η₂) - 1) / s.η₁ * 1) := by
          rcases hi with hi | ⟨g, k, hg, hk⟩
          · -- a tracked proper descendant of the strong parent
            obtain ⟨b, hb, hab⟩ : ∃ b ∈ (openSt C σ v).A ∪ (openSt C σ v).B, ProperAnc C (u i) b := by
              by_contra hno
              push Not at hno
              apply hfr
              refine ⟨fun k hk => hst.wire k, fun k hk k' hk' _ => ?_, fun k hk hB' => ?_,
                fun k hk w hw => ?_, fun k hk k' hk' h => ?_, fun k hk k' hk' h => ?_⟩
              · rw [Finset.mem_singleton.mp hk, Finset.mem_singleton.mp hk']
              · exact hst.notSaved (Or.inr ⟨k, Or.inl ⟨u k, hB', hst.wire k⟩⟩)
              · rw [Finset.mem_singleton.mp hk]
                refine hno w ?_
                rcases Finset.mem_union.mp hw with h | h
                · exact Finset.mem_union_left _ h
                · exact Finset.mem_union_right _ (Finset.mem_union_left _ h)
              · rw [Finset.mem_singleton.mp hk, hst.wire k'] at h
                rcases ancW_gate.mp h with h | h
                · exact hk' (Finset.mem_singleton.mpr (hinj (by rw [hst.wire k', hst.wire i, h])))
                · exact hno _ (Finset.mem_union_right _ (hmemB k')) h
              · rw [Finset.mem_singleton.mp hk, Finset.mem_singleton.mp hk'] at h
                have := gateHeight_lt_of_properAnc C h; omega
            exact chase (x := x) hR hC₀0 (b₀ := 7) (by norm_num) hα hη hcL _ (openSt C σ v) rfl hτinv
              (IH.mono hτmu) hle hBlt (u i) (hmemB i) b hb hab hi 1 (by exact_mod_cast hR.one_le _ _)
          · -- the strong parent feeds the weak parent: open the weak parent next
            have hgu : g = u j := gw_inj (hg.symm.trans (hst.wire j))
            subst hgu
            have hub : u j ∈ (openSt C σ v).A ∪ (openSt C σ v).B := Finset.mem_union_right _ (hmemB j)
            have hAnc : ProperAnc C (u i) (u j) := parent_properAnc (hk.trans (hst.wire i))
            have huA : u j ∉ (openSt C σ v).A := Finset.disjoint_right.mp hτinv.1 (hmemB j)
            have hmaxu : ∀ w ∈ (openSt C σ v).A ∪ (openSt C σ v).B, ¬ ProperAnc C (u j) w := by
              intro w hw hh
              rcases Finset.mem_union.mp hw with h | h
              · exact hst.fresh.noDesc j (Finset.mem_singleton_self j) w (Finset.mem_union_left _ h) hh
              · rcases Finset.mem_union.mp h with h | h
                · exact hst.fresh.noDesc j (Finset.mem_singleton_self j) w (Finset.mem_union_right _ h) hh
                · obtain ⟨j', hj'⟩ := mem_gateParents.mp h
                  have h1 := height_parent_lt hj'
                  have h2 := gateHeight_lt_of_properAnc C hh
                  have h3 := hst.high; omega
            have hne : u i ≠ u j := fun h => by
              have := gateHeight_lt_of_properAnc C hAnc; rw [h] at this; omega
            obtain ⟨w, hw, h⟩ := chase_terminal (s := s) (x := x) hC₀0 (b₀ := 7) (by norm_num) hτinv
              hub hmaxu (IH.mono hτmu) (Or.inr ⟨k, Or.inl ⟨u i,
                Finset.mem_erase.mpr ⟨hne, hmemB i⟩, hk.trans (hst.wire i)⟩⟩)
            have hw' : w = s.η₂ := by
              rcases hw with ⟨h1, _⟩ | ⟨_, h1⟩
              · exact absurd h1 huA
              · exact h1
            have h' : tM s C x (openSt C σ v) ≤
                C₀ * (pot s 2 (openSt C σ v) - w * (1 - 2 * (s.η₁ * s.η₂))) := h
            refine h'.trans (mul_le_mul_of_nonneg_left ?_ hC₀0)
            rw [hw']
            have h4 : (3 * (s.η₁ * s.η₂) - 1) / s.η₁ * 1 ≤ s.η₂ * (1 - 2 * (s.η₁ * s.η₂)) := by
              rw [mul_one, div_le_iff₀ hα0]
              have h5 : (3 * (s.η₁ * s.η₂) - 1) * 4 ≤ 1 / 3 :=
                (mul_le_mul_of_nonneg_left hL4 hc0).trans hcL
              nlinarith
            linarith
        have i1 := (frontierInv_peel_A_bsc C hI htop hv rfl).1
        have b1 := IH (dropSt σ v) (dropSt_mu (K := 3) (by norm_num) hv) i1
        have hopen := tM_open s C x hv hvB htop.max
        rw [pot_drop s 2 hv] at b1
        have hpo := pot_open s 2 C hv
        have hc := open_cost_le (s := s) (C := C) (σ := σ) (v := v) (m := 2) (by norm_num)
        have b2 : tM s C x (openSt C σ v) ≤
            C₀ * (pot s 2 σ - 1 + 3 * s.η₂ - (3 * (s.η₁ * s.η₂) - 1) / s.η₁ * 1) :=
          hsave.trans (mul_le_mul_of_nonneg_left (by push_cast at hc; linarith) hC₀0)
        calc _ ≤ _ := hopen
          _ ≤ (1 - s.η₁) * (C₀ * (pot s 2 σ - 1 + 0)) + s.η₁ *
              (C₀ * (pot s 2 σ - 1 + 3 * s.η₂ - (3 * (s.η₁ * s.η₂) - 1) / s.η₁ * 1)) :=
              add_le_add (mul_le_mul_of_nonneg_left b1 (by linarith [s.η₁_le_one]))
                (mul_le_mul_of_nonneg_left b2 hα0.le)
          _ = _ := by field_simp; ring)
  have h := sqSens_le_of_tM_all s C x (L := 2 * Real.log 2) (by linarith) (fun g₀ _ => by
    refine (hind ⟨∅, {g₀}, ∅⟩ (frontierInv_single C g₀)).trans (le_of_eq ?_)
    unfold pot; simp only [Finset.card_empty, Finset.card_singleton]
    rw [hC₀, hη₂]; push_cast; field_simp; ring)
  rw [k3SplitAt_δ h0 h1'] at h
  refine h.trans (le_of_eq ?_); ring

/-- **Three-input circuits, part (2): bounded skip span.** For every `D ≥ 1`,
`δ_D < δ_ES(3)`, every `D`-skip-bounded circuit over all `256` gates has squared sensitivity at most
`4 ln 2` for all `δ ∈ [δ_D, 1/2)`, the threshold of this class is at most `δ_D`, and
`δ_D = 16429/78125` for `D ≤ 3`, with `L_3 = 784/25`. -/
theorem k3_boundedSkip_converse {D : ℕ} (hD : 1 ≤ D) :
    1 / 3 < etaD D ∧ deltaD D < 1 / 2 - 1 / (2 * Real.sqrt 3) ∧
    (∀ (n G : ℕ) (C : BoolCircuit n 3 G), SkipBounded D C → ∀ δ : ℝ, deltaD D ≤ δ → δ < 1 / 2 →
      ∀ x : Fin n → Bool, squaredSensitivity C δ x ≤ 4 * Real.log 2) ∧
    noisyCircuitThresholdIn 3 (skipBoundedCircuits D) ≤ deltaD D ∧
    profileBound 3 = 784 / 25 ∧ (D ≤ 3 → deltaD D = 16429 / 78125) := by
  have h0 : 0 ≤ deltaD D := le_trans (by norm_num) (deltaD_ge D)
  have hb : ∀ (n G : ℕ) (C : BoolCircuit n 3 G), skipBoundedCircuits D n G C →
      ∀ x : Fin n → Bool, squaredSensitivity C (deltaD D) x ≤ 4 * Real.log 2 :=
    fun n G C hC x => sqSens_skipBounded C hC x
  exact ⟨etaD_gt D, deltaD_lt_evansSchulman D,
    fun n G C hC δ h1 h2 x => output_flip_jensen_monotonicity (invariant_skipBounded D) h0
      (deltaD_lt_half D) hb h1 h2 C hC x,
    threshold_le_of_squaredSensitivity_bound (invariant_skipBounded D) h0 (deltaD_lt_half D) hb,
    profileBound_exact_1_2_3.2.2, deltaD_eq_of_le_three hD⟩

end InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport
