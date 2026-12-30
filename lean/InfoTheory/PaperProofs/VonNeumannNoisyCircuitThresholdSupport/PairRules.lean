import InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport.LayeredCore

/-!
# Pair Rules for Theorems 6 and 7

An isolated pair of gates sharing exactly one parent `z` is peeled either by revealing `W_z` and using
slice inequalities whose coefficients do not depend on `W_z`, or by the unrevealed contraction of a
selector, or (Theorem 7) by a two-fresh certificate of the first gate followed by a slice inequality of
the second.
-/

open scoped BigOperators
open InfoTheory
open InfoTheory.Problems.VonNeumannNoisyCircuitThreshold

namespace InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport

/-- Slice certificate: one coefficient vector, supported off the observed slot `j₀`, that is valid for
the local channel at both values of that slot, with weighted cost at most `γ`. -/
def SliceCert (s : NoiseSplit) (φ : (Fin 3 → Bool) → Bool) (j₀ : Fin 3) (γ : ℝ) : Prop :=
  ∃ α : Finset (Fin 3) → ℝ, (∀ S, 0 ≤ α S) ∧ ∑ S, α S ≤ 1 ∧ (∀ S, j₀ ∈ S → α S = 0) ∧
    ∑ S, α S * (S.card : ℝ) ≤ γ ∧
    ∀ c : Bool, FamilySdpi (fun y => effectiveGateChannel φ (Finset.univ.erase j₀) s.d₁ s.d₂ s.h10 s.h11'
      s.h20 s.h21' (Function.update y j₀ c)) α (fun S => restrictTuple (U := fun _ : Fin 3 => Bool) S)

/-- Unrevealed contraction of a selector: with slot `j₀` read without noise and the other two inputs
fresh, the gate is a deterministic function of its three inputs followed by `BSC(d₂)`. -/
def SelectorCert (s : NoiseSplit) (φ : (Fin 3 → Bool) → Bool) (j₀ : Fin 3) : Prop :=
  FamilySdpi (effectiveGateChannel φ (Finset.univ.erase j₀) s.d₁ s.d₂ s.h10 s.h11' s.h20 s.h21')
    (fun S => if S = Finset.univ then s.η₂ else 0)
    (fun S => restrictTuple (U := fun _ : Fin 3 => Bool) S)

/-- Two-fresh certificate with weight `w` on the shared slot `j₀`. -/
def SharedCert (s : NoiseSplit) (φ : (Fin 3 → Bool) → Bool) (j₀ : Fin 3) (w γ : ℝ) : Prop :=
  ∃ α : Finset (Fin 3) → ℝ, (∀ S, 0 ≤ α S) ∧ ∑ S, α S ≤ 1 ∧
    ∑ S, α S * (((S.erase j₀).card : ℝ) + if j₀ ∈ S then w else 0) ≤ γ ∧
    FamilySdpi (effectiveGateChannel φ (Finset.univ.erase j₀) s.d₁ s.d₂ s.h10 s.h11' s.h20 s.h21') α
      (fun S => restrictTuple (U := fun _ : Fin 3 => Bool) S)

section Steps

variable {n G : ℕ} {C : BoolCircuit n 3 G} {s : NoiseSplit} {x : Fin n → Bool} {κ C₀ : ℝ}
  {σ : FrontierState n G}

/-- Averaging the branch bounds of a fresh-parent step. -/
lemma average_bound {α : Finset (Fin 3) → ℝ} (hα : ∀ S, 0 ≤ α S) (hα1 : ∑ S, α S ≤ 1) {C₀ Q γ : ℝ}
    (hC₀ : 0 ≤ C₀) {t t0 : ℝ} {τ g : Finset (Fin 3) → ℝ}
    (ht : t ≤ (1 - ∑ S, α S) * t0 + ∑ S, α S * τ S) (h0 : t0 ≤ C₀ * Q)
    (hb : ∀ S, α S ≠ 0 → τ S ≤ C₀ * (Q + g S)) (hc : ∑ S, α S * g S ≤ γ) : t ≤ C₀ * (Q + γ) := by
  have hb' : ∀ S, α S * τ S ≤ α S * (C₀ * (Q + g S)) := fun S => by
    by_cases h : α S = 0
    · rw [h, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (hb S h) (hα S)
  calc _ ≤ _ := ht
    _ ≤ (1 - ∑ S, α S) * (C₀ * Q) + ∑ S, α S * (C₀ * (Q + g S)) :=
        add_le_add (mul_le_mul_of_nonneg_left h0 (by linarith)) (Finset.sum_le_sum fun S _ => hb' S)
    _ = C₀ * Q + C₀ * ∑ S, α S * g S := by
        have : ∀ S, α S * (C₀ * (Q + g S)) = α S * (C₀ * Q) + C₀ * (α S * g S) := fun S => by ring
        simp_rw [this]
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]; ring
    _ ≤ C₀ * Q + C₀ * γ := by linarith [mul_le_mul_of_nonneg_left hc hC₀]
    _ = _ := by ring

/-- Peeling a gate whose slot `j₀` is observed in `B`. -/
lemma slice_step {ρ : FrontierState n G} {v z : Fin G} {j₀ : Fin 3} {u : Fin 3 → Fin G}
    (hC₀ : 0 ≤ C₀) (hv : v ∈ ρ.A) (hvB : v ∉ ρ.B) (hmax : ∀ w ∈ ρ.A ∪ ρ.B, ¬ ProperAnc C v w)
    (hF : FreshSlots C ρ v (Finset.univ.erase j₀) u) (hz : z ∈ ρ.B) (hw : pw C v j₀ = gw z) {γ Q : ℝ}
    (hcert : SliceCert s (C.gateFn v) j₀ γ)
    (hb : ∀ S : Finset (Fin 3), j₀ ∉ S → tM s C x (brSt ρ v (S.image u)) ≤ C₀ * (Q + (S.card : ℝ))) :
    tM s C x ρ ≤ C₀ * (Q + γ) := by
  obtain ⟨α, hα, hα1, hsupp, hcost, hsd⟩ := hcert
  have ht := tM_fresh s C x hv hvB hmax (Finset.univ.erase j₀) {j₀} u hF
    (fun j hj hh => Finset.ne_of_mem_erase hj (Finset.mem_singleton.mp hh))
    (fun j hj => by rw [Finset.mem_singleton.mp hj]; exact Or.inl ⟨z, hz, hw⟩) α hα (fun c => by
      have e : ∀ y : Fin 3 → Bool, (fun j => if j ∈ ({j₀} : Finset (Fin 3)) then c j else y j) =
          Function.update y j₀ (c j₀) := fun y => by
        funext j
        by_cases hj : j = j₀
        · subst hj; simp
        · simp [hj]
      simp_rw [e]; exact hsd (c j₀))
  refine average_bound hα hα1 hC₀ ht ?_ (fun S hS => ?_) hcost
  · have := hb ∅ (Finset.notMem_empty _)
    rw [Finset.image_empty, Finset.card_empty, Nat.cast_zero, add_zero] at this
    exact (le_of_eq (by rw [← dropSt_eq_brSt]; rfl)).trans this
  · have hj : j₀ ∉ S := fun hh => hS (hsupp S hh)
    have hSF : S ⊆ Finset.univ.erase j₀ := fun j hj' =>
      Finset.mem_erase.mpr ⟨fun e => hj (e ▸ hj'), Finset.mem_univ _⟩
    exact (le_of_eq (congrArg (tM s C x) (freshSt_of_subset ρ hSF hF.wire))).trans (hb S hj)

lemma primParentsOn_eq_empty {v : Fin G} {S : Finset (Fin 3)} {u : Fin 3 → Fin G}
    (hu : ∀ j ∈ S, pw C v j = gw (u j)) : primParentsOn C v S = ∅ :=
  Finset.eq_empty_of_forall_notMem (fun k hk => by
    obtain ⟨j, hj, h⟩ := mem_primParentsOn.mp hk
    have := congrArg Fin.val ((hu j hj).symm.trans h); simp only [gw, primW] at this; omega)

/-- Opening a branch that contains the shared slot is dominated by revealing the shared wire. -/
lemma shared_branch_le {a b z : Fin G} {ja jb : Fin 3} {ua ub : Fin 3 → Fin G}
    (D : PairData C σ a b z ja jb ua ub) (S : Finset (Fin 3)) :
    tM s C x (freshSt C σ a (Finset.univ.erase ja) S) ≤
      tM s C x (brSt (addB σ z) a ((S.erase ja).image ua)) := by
  have hint : S ∩ Finset.univ.erase ja = S.erase ja := by ext j; simp [and_comm]
  have hsd : S \ Finset.univ.erase ja ⊆ {ja} := fun j hj => by
    simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true, not_not] at hj
    exact Finset.mem_singleton.mpr hj.2
  have hw : ∀ j ∈ S \ Finset.univ.erase ja, pw C a j = gw ((fun _ => z) j) := fun j hj => by
    rw [Finset.mem_singleton.mp (hsd hj)]; exact D.wa
  apply tM_mono
  · unfold freshSt brSt addB; dsimp only
    rw [hint, gateParentsOn_eq_image (fun j hj => D.fa.wire j (Finset.mem_erase.mpr
      ⟨Finset.ne_of_mem_erase hj, Finset.mem_univ _⟩))]
  · unfold freshSt brSt addB; dsimp only
    rw [gateParentsOn_eq_image hw]
    refine Finset.union_subset (Finset.subset_insert _ _) (fun g hg => ?_)
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hg; exact Finset.mem_insert_self _ _
  · unfold freshSt brSt addB; dsimp only
    rw [primParentsOn_eq_empty hw, Finset.union_empty]

/-- Peel the second gate of the pair once the shared wire is revealed and the first gate is gone. -/
lemma second_step {a b z : Fin G} {ja jb : Fin 3} {ua ub : Fin 3 → Fin G}
    (hC₀ : 0 ≤ C₀) (D : PairData C σ a b z ja jb ua ub) {γ P : ℝ}
    (hcert : SliceCert s (C.gateFn b) jb γ) (Sa : Finset (Fin 3)) (hSa : ja ∉ Sa)
    (h2 : ∀ Sb : Finset (Fin 3), jb ∉ Sb →
      tM s C x (brSt (brSt (addB σ z) a (Sa.image ua)) b (Sb.image ub)) ≤
        C₀ * (P - 2 + (Sa.card : ℝ) + (Sb.card : ℝ) + s.η₂)) :
    tM s C x (brSt (addB σ z) a (Sa.image ua)) ≤ C₀ * (P - 2 + (Sa.card : ℝ) + s.η₂ + γ) := by
  refine slice_step hC₀ (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨D.hab.symm, D.hb⟩)) ?_
    (D.topb' Sa hSa) (D.fb' Sa hSa) (Finset.mem_insert_self z σ.B) D.wb hcert (fun Sb hSb => ?_)
  · intro hh
    rcases Finset.mem_insert.mp hh with e | hh
    · exact D.bz e
    · exact Finset.disjoint_left.mp D.inv.1 D.hb hh
  · exact (h2 Sb hSb).trans (le_of_eq (by ring))

/-- Non-selector pair: reveal `W_z`, then peel both gates by slice certificates. -/
lemma pair_nonselector {a b z : Fin G} {ja jb : Fin 3} {ua ub : Fin 3 → Fin G}
    (hC₀ : 0 ≤ C₀) (D : PairData C σ a b z ja jb ua ub) {r P : ℝ}
    (ha : SliceCert s (C.gateFn a) ja r) (hb : SliceCert s (C.gateFn b) jb r)
    (hnum : s.η₂ + 2 * r - 2 + 2 * κ ≤ 0)
    (h2 : ∀ Sa Sb : Finset (Fin 3), ja ∉ Sa → jb ∉ Sb →
      tM s C x (brSt (brSt (addB σ z) a (Sa.image ua)) b (Sb.image ub)) ≤
        C₀ * (P - 2 + (Sa.card : ℝ) + (Sb.card : ℝ) + s.η₂)) :
    tM s C x σ ≤ C₀ * (P - 2 * κ) := by
  have h0 : tM s C x σ ≤ tM s C x (addB σ z) :=
    tM_mono s C x (Finset.Subset.refl _) (Finset.subset_insert _ _) (Finset.Subset.refl _)
  refine h0.trans ((slice_step (Q := P - 2 + s.η₂ + r) hC₀ (ρ := addB σ z) D.ha ?_ D.topa' D.fa'
    (Finset.mem_insert_self z σ.B) D.wa ha (fun Sa hSa => ?_)).trans
    (mul_le_mul_of_nonneg_left (by linarith) hC₀))
  · intro hh
    rcases Finset.mem_insert.mp hh with e | hh
    · exact D.az e
    · exact Finset.disjoint_left.mp D.inv.1 D.ha hh
  · exact (second_step hC₀ D hb Sa hSa (fun Sb hSb => h2 Sa Sb hSa hSb)).trans (le_of_eq (by ring))

/-- Selector pair: contract the selector `a` without revealing `W_z`, then peel `b`. -/
lemma pair_selector {a b z : Fin G} {ja jb : Fin 3} {ua ub : Fin 3 → Fin G}
    (hC₀ : 0 ≤ C₀) (D : PairData C σ a b z ja jb ua ub) {P : ℝ}
    (ha : SelectorCert s (C.gateFn a) ja) (hb : SliceCert s (C.gateFn b) jb (2 * s.η₂))
    (hnum : -1 + s.η₂ * (1 + 3 * s.η₂) + 2 * κ ≤ 0)
    (h1 : ∀ Sa : Finset (Fin 3), ja ∉ Sa →
      tM s C x (brSt σ a (Sa.image ua)) ≤ C₀ * (P - 1 + (Sa.card : ℝ)))
    (h2 : ∀ Sa Sb : Finset (Fin 3), ja ∉ Sa → jb ∉ Sb →
      tM s C x (brSt (brSt (addB σ z) a (Sa.image ua)) b (Sb.image ub)) ≤
        C₀ * (P - 2 + (Sa.card : ℝ) + (Sb.card : ℝ) + s.η₂)) :
    tM s C x σ ≤ C₀ * (P - 2 * κ) := by
  have hη := s.η₂_nonneg
  unfold SelectorCert at ha
  have hsum : ∀ g : Finset (Fin 3) → ℝ, ∑ S, (if S = Finset.univ then s.η₂ else 0) * g S =
      s.η₂ * g Finset.univ := fun g => by
    rw [Finset.sum_eq_single Finset.univ]
    · rw [if_pos rfl]
    · intro S _ hS; rw [if_neg hS, zero_mul]
    · intro hh; exact absurd (Finset.mem_univ _) hh
  have hsum1 : ∑ S : Finset (Fin 3), (if S = Finset.univ then s.η₂ else 0) = s.η₂ := by
    have := hsum (fun _ => 1); simpa using this
  have ht := tM_fresh s C x D.ha (Finset.disjoint_left.mp D.inv.1 D.ha) D.topa (Finset.univ.erase ja) ∅ ua
    D.fa (fun _ _ => Finset.notMem_empty _) (fun j hj => absurd hj (Finset.notMem_empty j))
    (fun S => if S = Finset.univ then s.η₂ else 0) (fun S => by split_ifs; exacts [hη, le_rfl])
    (fun c => by simpa only [Finset.notMem_empty, if_false] using ha)
  refine (average_bound (Q := P - 1) (g := fun _ => 1 + 3 * s.η₂) (γ := s.η₂ * (1 + 3 * s.η₂))
    (fun S => by split_ifs; exacts [hη, le_rfl]) (by rw [hsum1]; exact s.η₂_le_one) hC₀ ht ?_
    (fun S hS => ?_) (by rw [hsum])).trans (mul_le_mul_of_nonneg_left (by linarith) hC₀)
  · have := h1 ∅ (Finset.notMem_empty _)
    rw [Finset.image_empty, Finset.card_empty, Nat.cast_zero, add_zero] at this
    exact (le_of_eq (by rw [← dropSt_eq_brSt]; rfl)).trans this
  · have hSu : S = Finset.univ := by by_contra hh; exact hS (if_neg hh)
    subst hSu
    refine (shared_branch_le D Finset.univ).trans ((second_step hC₀ D hb (Finset.univ.erase ja)
      (Finset.notMem_erase _ _) (fun Sb hSb => h2 _ Sb (Finset.notMem_erase _ _) hSb)).trans
      (mul_le_mul_of_nonneg_left ?_ hC₀))
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    push_cast; linarith

/-- Theorem 7 pair step: a two-fresh certificate of `a`, followed by the slice certificate of `b` on
the branches that retain the shared wire. -/
lemma pair_shared {a b z : Fin G} {ja jb : Fin 3} {ua ub : Fin 3 → Fin G}
    (hC₀ : 0 ≤ C₀) (D : PairData C σ a b z ja jb ua ub) {cA c2f P : ℝ}
    (ha : SharedCert s (C.gateFn a) ja (s.η₂ + cA - 1) c2f) (hb : SliceCert s (C.gateFn b) jb cA)
    (hnum : c2f - 1 + 2 * κ ≤ 0)
    (h1 : ∀ Sa : Finset (Fin 3), ja ∉ Sa →
      tM s C x (brSt σ a (Sa.image ua)) ≤ C₀ * (P - 1 + (Sa.card : ℝ)))
    (h2 : ∀ Sa Sb : Finset (Fin 3), ja ∉ Sa → jb ∉ Sb →
      tM s C x (brSt (brSt (addB σ z) a (Sa.image ua)) b (Sb.image ub)) ≤
        C₀ * (P - 2 + (Sa.card : ℝ) + (Sb.card : ℝ) + s.η₂)) :
    tM s C x σ ≤ C₀ * (P - 2 * κ) := by
  obtain ⟨α, hα, hα1, hcost, hsd⟩ := ha
  have ht := tM_fresh s C x D.ha (Finset.disjoint_left.mp D.inv.1 D.ha) D.topa (Finset.univ.erase ja) ∅ ua
    D.fa (fun _ _ => Finset.notMem_empty _) (fun j hj => absurd hj (Finset.notMem_empty j)) α hα
    (fun c => by simpa only [Finset.notMem_empty, if_false] using hsd)
  refine (average_bound (Q := P - 1) hα hα1 hC₀ ht ?_ (fun S _ => ?_) hcost).trans
    (mul_le_mul_of_nonneg_left (by linarith) hC₀)
  · have := h1 ∅ (Finset.notMem_empty _)
    rw [Finset.image_empty, Finset.card_empty, Nat.cast_zero, add_zero] at this
    exact (le_of_eq (by rw [← dropSt_eq_brSt]; rfl)).trans this
  · by_cases hj : ja ∈ S
    · refine (shared_branch_le D S).trans ((second_step hC₀ D hb (S.erase ja)
        (Finset.notMem_erase _ _) (fun Sb hSb => h2 _ Sb (Finset.notMem_erase _ _) hSb)).trans
        (mul_le_mul_of_nonneg_left ?_ hC₀))
      rw [if_pos hj]; linarith
    · have hSF : S ⊆ Finset.univ.erase ja := fun j hj' =>
        Finset.mem_erase.mpr ⟨fun e => hj (e ▸ hj'), Finset.mem_univ _⟩
      refine (le_of_eq (congrArg (tM s C x) (freshSt_of_subset σ hSF D.fa.wire))).trans ((h1 S hj).trans
        (mul_le_mul_of_nonneg_left ?_ hC₀))
      rw [if_neg hj, Finset.erase_eq_of_notMem hj]; linarith

end Steps

/-- Pair rule of Theorem 6. -/
theorem pairRule_selector {s : NoiseSplit} {κ C₀ r : ℝ} {Gs : Set ((Fin 3 → Bool) → Bool)} (hC₀ : 0 ≤ C₀)
    (h2η : ∀ φ ∈ Gs, ∀ j, SliceCert s φ j (2 * s.η₂))
    (hsel : ∀ φ ∈ Gs, ∀ j, SliceCert s φ j r ∨ SelectorCert s φ j)
    (hn1 : s.η₂ + 2 * r - 2 + 2 * κ ≤ 0) (hn2 : -1 + s.η₂ * (1 + 3 * s.η₂) + 2 * κ ≤ 0) :
    PairRule s κ C₀ Gs := by
  intro n G C x σ a b z ja jb ua ub ha hb D D' P h1a h1b h2ab h2ba
  rcases hsel _ ha ja with hca | hsa
  · rcases hsel _ hb jb with hcb | hsb
    · exact pair_nonselector hC₀ D hca hcb hn1 h2ab
    · exact pair_selector hC₀ D' hsb (h2η _ ha ja) hn2 h1b
        (fun Sb Sa hSb hSa => (h2ba Sa Sb hSa hSb).trans (le_of_eq (by ring)))
  · exact pair_selector hC₀ D hsa (h2η _ hb jb) hn2 h1a h2ab

/-- Pair rule of Theorem 7. -/
theorem pairRule_shared {s : NoiseSplit} {κ C₀ cA c2f : ℝ} {Gs : Set ((Fin 3 → Bool) → Bool)}
    (hC₀ : 0 ≤ C₀) (hA : ∀ φ ∈ Gs, ∀ j, SliceCert s φ j cA)
    (hS : ∀ φ ∈ Gs, ∀ j, SharedCert s φ j (s.η₂ + cA - 1) c2f) (hn : c2f - 1 + 2 * κ ≤ 0) :
    PairRule s κ C₀ Gs := by
  intro n G C x σ a b z ja jb ua ub ha hb D D' P h1a h1b h2ab h2ba
  exact pair_shared hC₀ D (hS _ ha ja) (hA _ hb jb) hn h1a h2ab

end InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport
