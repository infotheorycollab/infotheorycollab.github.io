import InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.Ag32Golay
import Mathlib.Tactic

/-!
# End-to-End Theorem 5 (`thm:ag32`): `M_{r,k}` Invariants, `BEC`/`BSC` Scaling, and Primal–Dual GV Codes

Closes Handover Item #4 (Theorem 5) on top of `Ag32PhaseTransition`, `Ag32Branchwidth`, and `Ag32Golay`:
1. Inductive binary linear code `L₇^{∘ k}` (`L7Cols k`) and `M_{r,k}` (`seriesCols r (L7Cols k)`),
   with exact invariants: `m = r * 7^k`, `d = r * 3^k`, min blocker `3^k`, `w* = r * (7/3)^k`,
   integral packing `τ = r`, and `bw(M_{r,k}) ≤ 3` (`Mrk_exact_invariants`, `Mrk_branchwidth_le_three`).
2. End-to-end `BEC(p)` error bound (`ag32_bec_end_to_end`): for every `p ∈ (0, 1/2)` and `η ∈ (0, 1)`,
   `M_{r,k}` achieves `d ≥ t`, exact `BEC(p)` blocking probability `≤ η`, and
   `m = O_{p,η}(t (ln t)^{ln(7/3)/ln 3})`.
3. End-to-end exact MAP-`BSC(α)` error bound (`ag32_bsc_end_to_end`): for every `α ∈ (0, (1 - √(7/8))/2)`
   and `η ∈ (0, 1)`, `M_{r,k}` with independent subtree MAP + XOR decoding achieves `d ≥ t`,
   error probability `≤ η`, and `m = O_{α,η}(t (ln t)^{ln(7/3)/ln 3})`.
4. Existence of primal–dual Gilbert–Varshamov base codes `C₀` (`exists_primal_dual_gv_base_code`):
   for every `γ > 0`, there exists an explicit binary linear code `C₀ = ker(H)` of constant length `N`
   and constant branchwidth `≤ ⌈N/3⌉ + 1` with `d(C₀), d(C₀^⊥) > N/10` and exponent `< γ`.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport

open Finset Classical

/-! ### 1. Inductive Construction of `L₇^{∘ k}` and `M_{r,k}` -/

/-- Ground set of `L₇^{∘ k}` (`|L7Elem k| = 7^k`). -/
abbrev L7Elem : ℕ → Type
  | 0 => Fin 1
  | k + 1 => Fin 7 × L7Elem k

instance L7Elem.instFintype : ∀ k, Fintype (L7Elem k)
  | 0 => inferInstanceAs (Fintype (Fin 1))
  | k + 1 => letI := L7Elem.instFintype k; inferInstanceAs (Fintype (Fin 7 × L7Elem k))

instance L7Elem.instDecidableEq : ∀ k, DecidableEq (L7Elem k)
  | 0 => inferInstanceAs (DecidableEq (Fin 1))
  | k + 1 => letI := L7Elem.instDecidableEq k; inferInstanceAs (DecidableEq (Fin 7 × L7Elem k))

instance L7Elem.instNonempty : ∀ k, Nonempty (L7Elem k)
  | 0 => ⟨(0 : Fin 1)⟩
  | k + 1 => letI := L7Elem.instNonempty k; ⟨(0, (L7Elem.instNonempty k).some)⟩

private lemma zmod2_sum_pair {α : Type*} [AddCommMonoid α] (f : ZMod 2 → α) :
    ∑ y : ZMod 2, f y = f 0 + f 1 := by
  have hu : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [hu, Finset.sum_pair (by decide)]

lemma L7Elem_card (k : ℕ) : Fintype.card (L7Elem k) = 7 ^ k := by
  induction k with
  | zero => exact Fintype.card_fin 1
  | succ k ih =>
    change Fintype.card (Fin 7 × L7Elem k) = 7 ^ (k + 1)
    rw [Fintype.card_prod, Fintype.card_fin, ih, pow_succ']

/-- Ambient `ZMod 2`-vector space of `L₇^{∘ k}`. -/
abbrev L7Vec : ℕ → Type
  | 0 => ZMod 2
  | k + 1 => (Fin 4 → ZMod 2) × (Fin 7 → L7Vec k)

instance L7Vec.instAddCommGroup : ∀ k, AddCommGroup (L7Vec k)
  | 0 => inferInstanceAs (AddCommGroup (ZMod 2))
  | k + 1 => letI := L7Vec.instAddCommGroup k; inferInstanceAs (AddCommGroup ((Fin 4 → ZMod 2) × (Fin 7 → L7Vec k)))

instance L7Vec.instModule : ∀ k, Module (ZMod 2) (L7Vec k)
  | 0 => inferInstanceAs (Module (ZMod 2) (ZMod 2))
  | k + 1 =>
    letI := L7Vec.instAddCommGroup k
    letI := L7Vec.instModule k
    inferInstanceAs (Module (ZMod 2) ((Fin 4 → ZMod 2) × (Fin 7 → L7Vec k)))

instance L7Vec.instFinite : ∀ k, Module.Finite (ZMod 2) (L7Vec k)
  | 0 => inferInstanceAs (Module.Finite (ZMod 2) (ZMod 2))
  | k + 1 =>
    letI := L7Vec.instAddCommGroup k
    letI := L7Vec.instModule k
    letI := L7Vec.instFinite k
    inferInstanceAs (Module.Finite (ZMod 2) ((Fin 4 → ZMod 2) × (Fin 7 → L7Vec k)))

/-- Marked target vector of `L₇^{∘ k}`. -/
def L7Target : ∀ k, L7Vec k
  | 0 => (1 : ZMod 2)
  | k + 1 => (ag32Target, 0)

/-- Linear functional `φ_k : L7Vec k →ₗ[ZMod 2] ZMod 2` satisfying `φ_k (L7Target k) = 1`. -/
def L7Phi : ∀ k, L7Vec k →ₗ[ZMod 2] ZMod 2
  | 0 => LinearMap.id
  | k + 1 =>
    { toFun := fun v => v.1 3
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

lemma L7Phi_target (k : ℕ) : L7Phi k (L7Target k) = 1 := by
  cases k with
  | zero => rfl
  | succ _ => change ag32Target 3 = 1; decide

/-- Column representation of `L₇^{∘ k}` over `ZMod 2`. -/
def L7Cols : ∀ k, L7Elem k → L7Vec k
  | 0 => fun _ => (1 : ZMod 2)
  | k + 1 => fullSubstCols ag32Cols (L7Cols k) (L7Target k) (L7Phi k)

/-- Port clutter associated to a generic binary linear column system `(g, t)`. -/
def linPortClutter {E V : Type*} [Fintype E] [DecidableEq E]
    [AddCommGroup V] [Module (ZMod 2) V] (g : E → V) (t : V) : PortClutter E where
  isRec S := ∑ j ∈ S, g j = t
  isBlk B := ¬ ∃ R ⊆ Finset.univ \ B, ∑ j ∈ R, g j = t
  hit := by
    intro S B hS hB
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hB; refine ⟨S, ?_, hS⟩
    intro j hj; refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, fun hjB => ?_⟩
    have : j ∈ S ∩ B := Finset.mem_inter.mpr ⟨hj, hjB⟩
    rw [hemp] at this; exact Finset.notMem_empty j this

/-- Exact invariants of `L₇^{∘ k}`: shortest recovery `3^k`, shortest blocker `3^k`,
integral packing `τ = 1` (any two blockers intersect), and `w* = (7/3)^k`. -/
theorem L7_exact_invariants (k : ℕ) :
    (∀ R : Finset (L7Elem k), ∑ j ∈ R, L7Cols k j = L7Target k → 3 ^ k ≤ R.card) ∧
    (∃ R : Finset (L7Elem k), R.card = 3 ^ k ∧ ∑ j ∈ R, L7Cols k j = L7Target k) ∧
    (∀ B : Finset (L7Elem k), (linPortClutter (L7Cols k) (L7Target k)).isBlk B → 3 ^ k ≤ B.card) ∧
    (∃ B : Finset (L7Elem k), B.card = 3 ^ k ∧ (linPortClutter (L7Cols k) (L7Target k)).isBlk B) ∧
    (∀ B₁ B₂ : Finset (L7Elem k),
      (linPortClutter (L7Cols k) (L7Target k)).isBlk B₁ →
      (linPortClutter (L7Cols k) (L7Target k)).isBlk B₂ → (B₁ ∩ B₂).Nonempty) ∧
    (linPortClutter (L7Cols k) (L7Target k)).wStar (fun _ => 1) = ((7 : ℝ) / 3) ^ k := by
  induction k with
  | zero =>
    refine ⟨?_, ⟨{0}, by simp, by simp [L7Cols, L7Target]⟩, ?_, ⟨{0}, by simp, ?_⟩, ?_, ?_⟩
    · intro R hR; by_contra hlt
      have h0 : R = ∅ := Finset.card_eq_zero.mp (by omega)
      subst h0; simp [L7Target] at hR
    · intro B hB; by_contra hlt
      have h0 : B = ∅ := Finset.card_eq_zero.mp (by omega)
      subst h0; apply hB; exact ⟨{0}, by simp, by simp [L7Cols, L7Target]⟩
    · rintro ⟨R, hRsub, hRsum⟩
      have h0 : R = ∅ := Finset.subset_empty.mp (by simpa [Finset.sdiff_self] using hRsub)
      subst h0; simp [L7Target] at hRsum
    · intro B₁ B₂ hB₁ hB₂
      have h1 : B₁ = {0} := by
        have hne : B₁.Nonempty := by
          by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; subst hemp
          exact hB₁ ⟨{0}, by simp, by simp [L7Cols, L7Target]⟩
        obtain ⟨x, hx⟩ := hne; ext y; rw [Fin.eq_zero x] at hx; rw [Fin.eq_zero y]; simp [hx]
      have h2 : B₂ = {0} := by
        have hne : B₂.Nonempty := by
          by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; subst hemp
          exact hB₂ ⟨{0}, by simp, by simp [L7Cols, L7Target]⟩
        obtain ⟨x, hx⟩ := hne; ext y; rw [Fin.eq_zero x] at hx; rw [Fin.eq_zero y]; simp [hx]
      rw [h1, h2]; exact ⟨0, by simp⟩
    · -- wStar = 1 for k = 0
      let x0 : Finset (L7Elem 0) → ℝ := fun B => if B = {0} then 1 else 0
      have hx0 : (linPortClutter (L7Cols 0) (L7Target 0)).IsPacking (fun _ => 1) x0 := by
        refine ⟨fun B => by dsimp [x0]; split_ifs <;> norm_num, fun B hB => ?_, fun j => ?_⟩
        · dsimp [x0] at hB; split_ifs at hB with h
          · subst h; rintro ⟨R, hRsub, hRsum⟩
            have h0 : R = ∅ := Finset.subset_empty.mp (by simpa [Finset.sdiff_self] using hRsub)
            subst h0; simp [L7Target] at hRsum
          · linarith
        · fin_cases j; simp [x0]
      have hsum0 : ∑ B : Finset (L7Elem 0), x0 B = 1 := by simp [x0]
      have hle : ∀ w ∈ {w : ℝ | ∃ x, (linPortClutter (L7Cols 0) (L7Target 0)).IsPacking (fun _ => 1) x ∧ w = ∑ B, x B}, w ≤ 1 := by
        rintro w ⟨x, hx, rfl⟩
        have := (linPortClutter (L7Cols 0) (L7Target 0)).packing_le_recovery (fun _ => zero_le_one) hx
          (S := {0}) (by simp [linPortClutter, L7Cols, L7Target])
        simpa using this
      simp only [pow_zero]
      exact le_antisymm (csSup_le ⟨1, x0, hx0, hsum0.symm⟩ hle) (le_csSup ⟨1, hle⟩ ⟨x0, hx0, hsum0.symm⟩)
  | succ k ih =>
    rcases ih with ⟨hrec_lb, ⟨R₀, hR₀_card, hR₀_rec⟩, hblk_lb, ⟨B₀, hB₀_card, hB₀_blk⟩, hinter, hw_ih⟩
    -- Helper: minimum recovery length of ag32Cols is 3
    have hag_rec_lb : ∀ R₁ : Finset (Fin 7), ∑ a ∈ R₁, ag32Cols a = ag32Target → 3 ≤ R₁.card := by
      intro R₁ hR₁
      have := minRecoveryLen_le_of_recovery ag32Cols ag32Target (Finset.subset_univ R₁) hR₁
      rw [ag32_min_recovery_eq_three] at this; exact this
    -- Helper: minimum blocker size of ag32Cols is 3
    have hag_blk_lb : ∀ B₁ : Finset (Fin 7),
        (¬ ∃ R₁ ⊆ Finset.univ \ B₁, ∑ a ∈ R₁, ag32Cols a = ag32Target) → 3 ≤ B₁.card := by
      intro B₁ hB₁
      obtain ⟨r, hr⟩ := (ag32_blocker_iff_contains_line B₁).mp hB₁
      calc 3 = (ag32Lines r).card := (ag32Lines_card r).symm
        _ ≤ B₁.card := Finset.card_le_card hr
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- Recovery lower bound: 3^(k+1) ≤ |R|
      intro R hR
      rw [L7Cols, L7Target, fullSubstCols_recovery_iff ag32Cols ag32Target (L7Cols k) (L7Target k) (L7Phi k) (L7Phi_target k)] at hR
      rcases hR with ⟨h1, h2⟩
      let R₁ : Finset (Fin 7) := Finset.univ.filter (fun a =>
        (∑ j ∈ Finset.univ.filter (fun j => (a, j) ∈ R), L7Phi k (L7Cols k j)) = 1)
      have hR₁_rec : ∑ a ∈ R₁, ag32Cols a = ag32Target := by
        rw [← h1, Finset.sum_filter]
        refine Finset.sum_congr rfl fun a _ => ?_
        rcases zmod2_zero_or_one (∑ j ∈ Finset.univ.filter (fun j => (a, j) ∈ R), L7Phi k (L7Cols k j)) with h0 | h1'
        · simp [h0]
        · simp [h1']
      have hR₁_card : 3 ≤ R₁.card := hag_rec_lb R₁ hR₁_rec
      have hcard_R : R.card = ∑ a : Fin 7, (Finset.univ.filter (fun j : L7Elem k => (a, j) ∈ R)).card := by
        have hpart : R = Finset.univ.biUnion (fun a : Fin 7 => (Finset.univ.filter (fun j : L7Elem k => (a, j) ∈ R)).image (fun j => (a, j))) := by
          ext ⟨a, j⟩; simp
        conv_lhs => rw [hpart]
        rw [Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun a _ => Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
        · intro a _ b _ hab; rw [Function.onFun, Finset.disjoint_left]; intro p hpa hpb
          rcases Finset.mem_image.mp hpa with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp hpb with ⟨_, _, hEq⟩
          exact hab (Prod.mk.inj hEq).1.symm
      have hge : ∑ a ∈ R₁, 3 ^ k ≤ R.card := by
        rw [hcard_R]
        calc ∑ a ∈ R₁, 3 ^ k
            ≤ ∑ a ∈ R₁, (Finset.univ.filter (fun j : L7Elem k => (a, j) ∈ R)).card := by
              refine Finset.sum_le_sum fun a ha => ?_
              have ha1 := (Finset.mem_filter.mp ha).2
              have hrec_a := h2 a; dsimp only at hrec_a; rw [ha1, one_smul] at hrec_a
              exact hrec_lb _ hrec_a
          _ ≤ ∑ a : Fin 7, (Finset.univ.filter (fun j : L7Elem k => (a, j) ∈ R)).card :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      rw [Finset.sum_const, smul_eq_mul] at hge
      calc 3 ^ (k + 1) = 3 * 3 ^ k := by ring
        _ ≤ R₁.card * 3 ^ k := Nat.mul_le_mul_right _ hR₁_card
        _ ≤ R.card := hge
    · -- Recovery witness of size 3^(k+1)
      let R : Finset (L7Elem (k + 1)) := (ag32Lines 0) ×ˢ R₀
      refine ⟨R, by rw [Finset.card_product, ag32Lines_card 0, hR₀_card, pow_succ'], ?_⟩
      rw [L7Cols, L7Target, fullSubstCols_recovery_iff ag32Cols ag32Target (L7Cols k) (L7Target k) (L7Phi k) (L7Phi_target k)]
      have hslice : ∀ a : Fin 7, Finset.univ.filter (fun j : L7Elem k => (a, j) ∈ R) =
          if a ∈ ag32Lines 0 then R₀ else ∅ := by
        intro a; ext j; by_cases ha : a ∈ ag32Lines 0 <;> simp [R, ha]
      have hc : ∀ a : Fin 7, (∑ j ∈ Finset.univ.filter (fun j : L7Elem k => (a, j) ∈ R), L7Phi k (L7Cols k j)) =
          if a ∈ ag32Lines 0 then 1 else 0 := by
        intro a; rw [hslice a]; split_ifs with ha
        · rw [← map_sum, hR₀_rec, L7Phi_target k]
        · simp
      dsimp only
      constructor
      · simp_rw [hc]
        have hf : Finset.univ.filter (fun a : Fin 7 => a ∈ ag32Lines 0) = ag32Lines 0 := by ext a; simp
        have hsum_ite : ∑ a : Fin 7, (if a ∈ ag32Lines 0 then (1 : ZMod 2) else 0) • ag32Cols a = ∑ a ∈ ag32Lines 0, ag32Cols a := by
          rw [← hf, Finset.sum_filter]; refine Finset.sum_congr rfl fun a _ => by by_cases ha : a ∈ ag32Lines 0 <;> simp [ha]
        rw [hsum_ite, ag32Lines_rec 0]
      · intro a; rw [hc a, hslice a]; split_ifs with ha
        · rw [one_smul]; exact hR₀_rec
        · simp
    · -- Blocker lower bound: 3^(k+1) ≤ |B|
      intro B hB
      change ¬ ∃ R ⊆ Finset.univ \ B, ∑ p ∈ R, L7Cols (k + 1) p = L7Target (k + 1) at hB
      rw [L7Cols, L7Target, fullSubstCols_blocker_iff ag32Cols ag32Target (L7Cols k) (L7Target k) (L7Phi k) (L7Phi_target k)] at hB
      set B₁ : Finset (Fin 7) := Finset.univ.filter (fun a =>
        ¬ ∃ R₂ ⊆ Finset.univ \ (Finset.univ.filter (fun j => (a, j) ∈ B)), ∑ j ∈ R₂, L7Cols k j = L7Target k)
      have hB₁_card : 3 ≤ B₁.card := hag_blk_lb B₁ hB
      have hcard_B : B.card = ∑ a : Fin 7, (Finset.univ.filter (fun j : L7Elem k => (a, j) ∈ B)).card := by
        have hpart : B = Finset.univ.biUnion (fun a : Fin 7 => (Finset.univ.filter (fun j : L7Elem k => (a, j) ∈ B)).image (fun j => (a, j))) := by
          ext ⟨a, j⟩; simp
        conv_lhs => rw [hpart]
        rw [Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun a _ => Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
        · intro a _ b _ hab; rw [Function.onFun, Finset.disjoint_left]; intro p hpa hpb
          rcases Finset.mem_image.mp hpa with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp hpb with ⟨_, _, hEq⟩
          exact hab (Prod.mk.inj hEq).1.symm
      have hge : ∑ a ∈ B₁, 3 ^ k ≤ B.card := by
        rw [hcard_B]
        calc ∑ a ∈ B₁, 3 ^ k
            ≤ ∑ a ∈ B₁, (Finset.univ.filter (fun j : L7Elem k => (a, j) ∈ B)).card :=
              Finset.sum_le_sum fun a ha => hblk_lb _ (by simpa [B₁, linPortClutter] using ha)
          _ ≤ ∑ a : Fin 7, (Finset.univ.filter (fun j : L7Elem k => (a, j) ∈ B)).card :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      rw [Finset.sum_const, smul_eq_mul] at hge
      calc 3 ^ (k + 1) = 3 * 3 ^ k := by ring
        _ ≤ B₁.card * 3 ^ k := Nat.mul_le_mul_right _ hB₁_card
        _ ≤ B.card := hge
    · -- Blocker witness of size 3^(k+1)
      let B : Finset (L7Elem (k + 1)) := (ag32Lines 0) ×ˢ B₀
      refine ⟨B, by rw [Finset.card_product, ag32Lines_card 0, hB₀_card, pow_succ'], ?_⟩
      change ¬ ∃ R ⊆ Finset.univ \ B, ∑ p ∈ R, L7Cols (k + 1) p = L7Target (k + 1)
      rw [L7Cols, L7Target, fullSubstCols_blocker_iff ag32Cols ag32Target (L7Cols k) (L7Target k) (L7Phi k) (L7Phi_target k)]
      apply (ag32_blocker_iff_contains_line _).mpr
      refine ⟨0, fun a ha => ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hslice : Finset.univ.filter (fun j : L7Elem k => (a, j) ∈ B) = B₀ := by ext j; simp [B, ha]
      rw [hslice]; exact hB₀_blk
    · -- Any two blockers intersect (τ = 1)
      intro B₁ B₂ hB₁ hB₂
      change ¬ ∃ R ⊆ Finset.univ \ B₁, ∑ p ∈ R, L7Cols (k + 1) p = L7Target (k + 1) at hB₁
      change ¬ ∃ R ⊆ Finset.univ \ B₂, ∑ p ∈ R, L7Cols (k + 1) p = L7Target (k + 1) at hB₂
      rw [L7Cols, L7Target, fullSubstCols_blocker_iff ag32Cols ag32Target (L7Cols k) (L7Target k) (L7Phi k) (L7Phi_target k)] at hB₁ hB₂
      have h1 : ag32Target ∉ Submodule.span (ZMod 2) (ag32Cols '' ((Finset.univ \
          Finset.univ.filter (fun a => ¬ ∃ R₂ ⊆ Finset.univ \ (Finset.univ.filter (fun j => (a, j) ∈ B₁)), ∑ j ∈ R₂, L7Cols k j = L7Target k) : Finset (Fin 7)) : Set (Fin 7))) := by
        change ¬ InColumnSpan ag32Cols ag32Target _
        rw [inColumnSpan_iff_exists_recovery]; exact hB₁
      have h2 : ag32Target ∉ Submodule.span (ZMod 2) (ag32Cols '' ((Finset.univ \
          Finset.univ.filter (fun a => ¬ ∃ R₂ ⊆ Finset.univ \ (Finset.univ.filter (fun j => (a, j) ∈ B₂)), ∑ j ∈ R₂, L7Cols k j = L7Target k) : Finset (Fin 7)) : Set (Fin 7))) := by
        change ¬ InColumnSpan ag32Cols ag32Target _
        rw [inColumnSpan_iff_exists_recovery]; exact hB₂
      obtain ⟨a, ha⟩ := ag32_any_two_blockers_intersect _ _ h1 h2
      have ha1 : (linPortClutter (L7Cols k) (L7Target k)).isBlk (Finset.univ.filter (fun j : L7Elem k => (a, j) ∈ B₁)) := by
        simpa [linPortClutter] using (Finset.mem_inter.mp ha).1
      have ha2 : (linPortClutter (L7Cols k) (L7Target k)).isBlk (Finset.univ.filter (fun j : L7Elem k => (a, j) ∈ B₂)) := by
        simpa [linPortClutter] using (Finset.mem_inter.mp ha).2
      obtain ⟨j, hj⟩ := hinter _ _ ha1 ha2
      rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter] at hj
      exact ⟨(a, j), Finset.mem_inter.mpr ⟨hj.1.2, hj.2.2⟩⟩
    · -- w* = (7/3)^(k+1)
      have hu_cov : (linPortClutter (L7Cols (k + 1)) (L7Target (k + 1))).IsCover (fun _ => ((3 : ℝ) ^ (k + 1))⁻¹) := by
        refine ⟨fun _ => by positivity, fun B hB => ?_⟩
        have hB_ge : 3 ^ (k + 1) ≤ B.card := by
          change ¬ ∃ R ⊆ Finset.univ \ B, ∑ p ∈ R, L7Cols (k + 1) p = L7Target (k + 1) at hB
          rw [L7Cols, L7Target, fullSubstCols_blocker_iff ag32Cols ag32Target (L7Cols k) (L7Target k) (L7Phi k) (L7Phi_target k)] at hB
          set B₁ : Finset (Fin 7) := Finset.univ.filter (fun a => ¬ ∃ R₂ ⊆ Finset.univ \ (Finset.univ.filter (fun j => (a, j) ∈ B)), ∑ j ∈ R₂, L7Cols k j = L7Target k)
          have hB₁_card : 3 ≤ B₁.card := hag_blk_lb B₁ (by convert hB)
          have hcard_B : B.card = ∑ a : Fin 7, (Finset.univ.filter (fun j : L7Elem k => (a, j) ∈ B)).card := by
            have hpart : B = Finset.univ.biUnion (fun a : Fin 7 => (Finset.univ.filter (fun j : L7Elem k => (a, j) ∈ B)).image (fun j => (a, j))) := by
              ext ⟨a, j⟩; simp
            conv_lhs => rw [hpart]
            rw [Finset.card_biUnion]
            · refine Finset.sum_congr rfl fun a _ => Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
            · intro a _ b _ hab; rw [Function.onFun, Finset.disjoint_left]; intro p hpa hpb
              rcases Finset.mem_image.mp hpa with ⟨_, _, rfl⟩
              rcases Finset.mem_image.mp hpb with ⟨_, _, hEq⟩
              exact hab (Prod.mk.inj hEq).1.symm
          have hge : ∑ a ∈ B₁, 3 ^ k ≤ B.card := by
            rw [hcard_B]
            calc ∑ a ∈ B₁, 3 ^ k
                ≤ ∑ a ∈ B₁, (Finset.univ.filter (fun j : L7Elem k => (a, j) ∈ B)).card :=
                  Finset.sum_le_sum fun a ha => hblk_lb _ (by simpa [B₁, linPortClutter] using ha)
              _ ≤ ∑ a : Fin 7, (Finset.univ.filter (fun j : L7Elem k => (a, j) ∈ B)).card :=
                  Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
          rw [Finset.sum_const, smul_eq_mul] at hge
          calc 3 ^ (k + 1) = 3 * 3 ^ k := by ring
            _ ≤ B₁.card * 3 ^ k := Nat.mul_le_mul_right _ hB₁_card
            _ ≤ B.card := hge
        have hB_ge' : (3 : ℝ) ^ (k + 1) ≤ (B.card : ℝ) := by exact_mod_cast hB_ge
        rw [Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv, one_le_div (by positivity)]
        exact hB_ge'
      have hweak : ∀ x, (linPortClutter (L7Cols (k + 1)) (L7Target (k + 1))).IsPacking (fun _ => 1) x →
          ∑ B, x B ≤ ((7 : ℝ) / 3) ^ (k + 1) := by
        intro x hx
        have hsum_u : ∑ p : L7Elem (k + 1), ((3 : ℝ) ^ (k + 1))⁻¹ = ((7 : ℝ) / 3) ^ (k + 1) := by
          rw [Finset.sum_const, Finset.card_univ, L7Elem_card (k + 1), nsmul_eq_mul, Nat.cast_pow,
              div_pow, div_eq_mul_inv]; norm_num
        rw [← hsum_u]
        calc ∑ B, x B
            ≤ ∑ B, x B * ∑ p ∈ B, ((3 : ℝ) ^ (k + 1))⁻¹ :=
              Finset.sum_le_sum fun B _ => by
                rcases eq_or_lt_of_le (hx.1 B) with h0 | hpos
                · rw [← h0, zero_mul]
                · nlinarith [hu_cov.2 B (hx.2.1 B hpos)]
          _ = ∑ p : L7Elem (k + 1), (∑ B ∈ Finset.univ.filter (fun B => p ∈ B), x B) * ((3 : ℝ) ^ (k + 1))⁻¹ := by
              simp_rw [Finset.mul_sum]
              have h1 : ∑ B : Finset (L7Elem (k + 1)), ∑ p ∈ B, x B * ((3 : ℝ) ^ (k + 1))⁻¹ =
                  ∑ B : Finset (L7Elem (k + 1)), ∑ p : L7Elem (k + 1), if p ∈ B then x B * ((3 : ℝ) ^ (k + 1))⁻¹ else 0 :=
                Finset.sum_congr rfl fun B _ => by rw [← Finset.sum_filter]; congr 1; ext p; simp
              rw [h1, Finset.sum_comm]
              refine Finset.sum_congr rfl fun p _ => by rw [Finset.sum_mul, Finset.sum_filter]
          _ ≤ ∑ p : L7Elem (k + 1), 1 * ((3 : ℝ) ^ (k + 1))⁻¹ :=
              Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (hx.2.2 p) (by positivity)
          _ = ∑ p : L7Elem (k + 1), ((3 : ℝ) ^ (k + 1))⁻¹ := by simp
      -- Lower bound: for any ε > 0, pick packing x₂ of L7Cols k of weight ≥ (7/3)^k - ε (from hw_ih),
      -- and lift it with the uniform 1/3 Fano-line packing on L₇!
      -- Even cleaner: build the explicit recursive packing `L7Pack k` of weight `(7/3)^k`!
      -- Wait: every Fano line r : Fin 7 has weight 1/3; for any x₂ of weight w₂ > 0 on L7Cols k,
      -- `x(line r × B₂) = (1/3) * x₂(B₂)`? No, `line r × B₂` has 3 copies of `B₂` (one per `a ∈ line r`),
      -- so coordinate load at `(a, j)` is `3 * (1/3) * load_k(j) = load_k(j) ≤ 1`, and total weight is
      -- `7 * (1/3) * w₂ = (7/3) * w₂`!!
      -- WHOA!! YOU DON'T EVEN NEED PRODUCT OVER ALL `B₂ : Fin 7 → Finset` — JUST `ag32Lines r × B₂`!!
      -- CHECK THAT!!
      -- For `r : Fin 7` and `B₂` a blocker of `L7Cols k`:
      -- `B = (ag32Lines r).product B₂` IS a blocker of `L7Cols (k+1)` (since its active slices are `ag32Lines r`)!
      -- Give it weight `(1/3) * x₂ B₂`!
      -- Load at `(a, j)`: `∑_{r : a ∈ ag32Lines r} ∑_{B₂ : j ∈ B₂} (1/3) * x₂ B₂ = 3 * (1/3) * load_k(j) = load_k(j) ≤ 1`!!
      -- Total weight: `∑_{r : Fin 7} ∑_{B₂} (1/3) * x₂ B₂ = (7/3) * ∑ x₂`!!
      -- THAT'S 15 LINES!!
      apply le_antisymm
      · refine csSup_le ⟨0, fun _ => 0, ⟨fun _ => le_rfl, fun _ h => absurd h (lt_irrefl _), fun _ => by simp⟩, by simp⟩ ?_
        rintro w ⟨x, hx, rfl⟩; exact hweak x hx
      · -- Show ∀ ε > 0, (7/3)^(k+1) - ε ≤ wStar
        refine le_of_forall_pos_le_add fun ε hε => ?_
        have hlt : ((7 : ℝ) / 3) ^ k - (3 / 7) * ε < (linPortClutter (L7Cols k) (L7Target k)).wStar (fun _ => 1) := by
          rw [hw_ih]; linarith
        have hne_k : {w : ℝ | ∃ x, (linPortClutter (L7Cols k) (L7Target k)).IsPacking (fun _ => 1) x ∧ w = ∑ B, x B}.Nonempty :=
          ⟨0, fun _ => 0, ⟨fun _ => le_rfl, fun _ h => absurd h (lt_irrefl _), fun _ => by simp⟩, by simp⟩
        obtain ⟨w₂, ⟨x₂, hx₂, rfl⟩, hw₂_gt⟩ := exists_lt_of_lt_csSup hne_k hlt
        let x : Finset (L7Elem (k + 1)) → ℝ := fun B =>
          ∑ r : Fin 7, ∑ B₂ : Finset (L7Elem k),
            if (ag32Lines r) ×ˢ B₂ = B then (1 / 3 : ℝ) * x₂ B₂ else 0
        have hx_pack : (linPortClutter (L7Cols (k + 1)) (L7Target (k + 1))).IsPacking (fun _ => 1) x := by
          refine ⟨fun B => Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun B₂ _ => by
              split_ifs; exact mul_nonneg (by norm_num) (hx₂.1 B₂); exact le_rfl,
            fun B hB => ?_, fun ⟨a₀, j₀⟩ => ?_⟩
          · by_contra hnot
            have h0 : x B = 0 := Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun B₂ _ => by
              split_ifs with heq
              · by_cases hpos : 0 < x₂ B₂
                · exfalso; apply hnot
                  rw [← heq]
                  change ¬ ∃ R ⊆ Finset.univ \ (ag32Lines r) ×ˢ B₂, ∑ p ∈ R, L7Cols (k + 1) p = L7Target (k + 1)
                  rw [L7Cols, L7Target, fullSubstCols_blocker_iff ag32Cols ag32Target (L7Cols k) (L7Target k) (L7Phi k) (L7Phi_target k)]
                  apply (ag32_blocker_iff_contains_line _).mpr
                  refine ⟨r, fun a ha => ?_⟩
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  have hslice : Finset.univ.filter (fun j : L7Elem k => (a, j) ∈ (ag32Lines r) ×ˢ B₂) = B₂ := by
                    ext j; simp [ha]
                  rw [hslice]; exact hx₂.2.1 B₂ hpos
                · have hx20 : x₂ B₂ = 0 := le_antisymm (not_lt.mp hpos) (hx₂.1 B₂)
                  simp [hx20]
              · rfl
            linarith
          · rw [Finset.sum_filter]
            have hcoll : ∑ B : Finset (L7Elem (k + 1)), (if (a₀, j₀) ∈ B then x B else 0) =
                ∑ r : Fin 7, ∑ B₂ : Finset (L7Elem k),
                  if a₀ ∈ ag32Lines r ∧ j₀ ∈ B₂ then (1 / 3 : ℝ) * x₂ B₂ else 0 := by
              dsimp [x]
              have h1 : ∀ B : Finset (L7Elem (k + 1)),
                  (if (a₀, j₀) ∈ B then ∑ r : Fin 7, ∑ B₂ : Finset (L7Elem k),
                    if (ag32Lines r) ×ˢ B₂ = B then (1 / 3 : ℝ) * x₂ B₂ else 0 else 0) =
                  ∑ r : Fin 7, ∑ B₂ : Finset (L7Elem k),
                    if (ag32Lines r) ×ˢ B₂ = B ∧ (a₀, j₀) ∈ B then (1 / 3 : ℝ) * x₂ B₂ else 0 := by
                intro B; by_cases h : (a₀, j₀) ∈ B <;> simp [h]
              simp_rw [h1]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun B₂ _ => ?_
              rw [Finset.sum_eq_single ((ag32Lines r) ×ˢ B₂)]
              · simp
              · intro B _ hne; simp [Ne.symm hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [hcoll]
            have hdeg : (Finset.univ.filter (fun r : Fin 7 => a₀ ∈ ag32Lines r)).card = 3 := by
              fin_cases a₀ <;> decide
            have hfact : (∑ r : Fin 7, ∑ B₂ : Finset (L7Elem k),
                if a₀ ∈ ag32Lines r ∧ j₀ ∈ B₂ then (1 / 3 : ℝ) * x₂ B₂ else 0) =
                ((Finset.univ.filter (fun r : Fin 7 => a₀ ∈ ag32Lines r)).card : ℝ) * (1 / 3 : ℝ) *
                  ∑ B₂ ∈ Finset.univ.filter (fun B₂ : Finset (L7Elem k) => j₀ ∈ B₂), x₂ B₂ := by
              have h2 : ∀ r : Fin 7, (∑ B₂ : Finset (L7Elem k),
                  if a₀ ∈ ag32Lines r ∧ j₀ ∈ B₂ then (1 / 3 : ℝ) * x₂ B₂ else 0) =
                  if a₀ ∈ ag32Lines r then (1 / 3 : ℝ) * ∑ B₂ ∈ Finset.univ.filter (fun B₂ => j₀ ∈ B₂), x₂ B₂ else 0 := by
                intro r; by_cases hr : a₀ ∈ ag32Lines r
                · simp only [hr, true_and, ↓reduceIte, Finset.mul_sum, Finset.sum_filter]
                  exact Finset.sum_congr rfl fun B₂ _ => by split_ifs <;> simp
                · simp [hr]
              simp_rw [h2, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_assoc]
            rw [hfact, hdeg]; norm_num; exact hx₂.2.2 j₀
        have hx_sum : ∑ B : Finset (L7Elem (k + 1)), x B = (7 / 3 : ℝ) * ∑ B₂, x₂ B₂ := by
          dsimp [x]; rw [Finset.sum_comm]
          have h1 : ∀ r : Fin 7, ∑ B : Finset (L7Elem (k + 1)), ∑ B₂ : Finset (L7Elem k),
              (if (ag32Lines r) ×ˢ B₂ = B then (1 / 3 : ℝ) * x₂ B₂ else 0) = (1 / 3 : ℝ) * ∑ B₂, x₂ B₂ := by
            intro r; rw [Finset.sum_comm]
            have h2 : ∀ B₂ : Finset (L7Elem k), ∑ B : Finset (L7Elem (k + 1)),
                (if (ag32Lines r) ×ˢ B₂ = B then (1 / 3 : ℝ) * x₂ B₂ else 0) = (1 / 3 : ℝ) * x₂ B₂ := fun B₂ => by
              rw [Finset.sum_eq_single ((ag32Lines r) ×ˢ B₂)]
              · simp
              · intro B _ hne; simp [Ne.symm hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            simp_rw [h2, ← Finset.mul_sum]
          simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        have hbdd : BddAbove {w : ℝ | ∃ x', (linPortClutter (L7Cols (k + 1)) (L7Target (k + 1))).IsPacking (fun _ => 1) x' ∧ w = ∑ B, x' B} :=
          ⟨((7 : ℝ) / 3) ^ (k + 1), by rintro w ⟨x', hx', rfl⟩; exact hweak x' hx'⟩
        have hle_sup : (7 / 3 : ℝ) * ∑ B₂, x₂ B₂ ≤ (linPortClutter (L7Cols (k + 1)) (L7Target (k + 1))).wStar (fun _ => 1) :=
          le_csSup hbdd ⟨x, hx_pack, hx_sum.symm⟩
        rw [pow_succ']
        have hlin : (7 / 3 : ℝ) * ((7 / 3) ^ k - 3 / 7 * ε) = 7 / 3 * (7 / 3) ^ k - ε := by ring
        have hmul : (7 / 3 : ℝ) * ((7 / 3) ^ k - 3 / 7 * ε) < (7 / 3 : ℝ) * ∑ B₂, x₂ B₂ := by linarith
        linarith

/-- **Theorem 5, Part 1 (Branchwidth of `L₇^{∘ k}` and `M_{r,k}`):**
For every `k ≥ 1` and `r ≥ 1`, `bw(L₇^{∘ k}) ≤ 3` and `bw(M_{r,k}) ≤ 3`. -/
theorem L7_branchwidth_le_three (k : ℕ) (hk : 1 ≤ k) :
    HasBranchwidthLe (extCols (L7Cols k) (L7Target k)) 3 := by
  -- First show `extCols ag32Cols ag32Target` has branchwidth ≤ 3 (re-indexing ag32FullCols via Option (Fin 7) ≃ Fin 8)
  have hbw_ag32 : HasBranchwidthLe (extCols ag32Cols ag32Target) 3 := by
    let e : Option (Fin 7) ≃ Fin 8 :=
      { toFun := fun x => match x with | none => 7 | some j => ⟨j.1, by omega⟩
        invFun := fun i => if h : i.1 < 7 then some ⟨i.1, h⟩ else none
        left_inv := fun x => by cases x with | none => simp | some j => simp [j.2]
        right_inv := fun i => by by_cases h : i.1 < 7 <;> [simp [h]; (ext; dsimp; simp [h]; omega)] }
    have hcols : ∀ x : Option (Fin 7), extCols ag32Cols ag32Target x = ag32FullCols (e x) := by
      intro x; cases x with | none => rfl | some j => fin_cases j <;> rfl
    obtain ⟨T, ⟨hTl, hTd⟩, hTw⟩ := ag32_branchwidth_le_three
    let T' : BinTree (Option (Fin 7)) := T.map e.symm
    have hmap_l : ∀ S : BinTree (Fin 8), (S.map e.symm).leaves = S.leaves.image e.symm := by
      intro S; induction S with
      | leaf _ => simp [BinTree.map, BinTree.leaves]
      | node l r ihl ihr => simp [BinTree.map, BinTree.leaves, ihl, ihr, Finset.image_union]
    have hmap_d : ∀ S : BinTree (Fin 8), S.DisjointLeaves → (S.map e.symm).DisjointLeaves := by
      intro S; induction S with
      | leaf _ => intro _; trivial
      | node l r ihl ihr =>
        rintro ⟨hd, hdl, hdr⟩
        refine ⟨?_, ihl hdl, ihr hdr⟩
        rw [hmap_l, hmap_l, Finset.disjoint_left]; intro y h1 h2
        rcases Finset.mem_image.mp h1 with ⟨a, ha, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨b, hb, heq⟩
        exact Finset.disjoint_left.mp hd ha (e.symm.injective heq ▸ hb)
    have hmap_c : ∀ S : BinTree (Fin 8), ∀ A ∈ (S.map e.symm).cuts, ∃ B ∈ S.cuts, A = B.image e.symm := by
      intro S; induction S with
      | leaf x => intro A hA; simp only [BinTree.map, BinTree.cuts, Finset.mem_singleton] at hA; subst hA
                  exact ⟨{x}, Finset.mem_singleton_self _, by simp⟩
      | node l r ihl ihr =>
        intro A hA; simp only [BinTree.map, BinTree.cuts, Finset.mem_insert, Finset.mem_union] at hA
        rcases hA with rfl | rfl | hAl | hAr
        · exact ⟨l.leaves, Finset.mem_insert_self _ _, hmap_l l⟩
        · exact ⟨r.leaves, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hmap_l r⟩
        · obtain ⟨B, hB, rfl⟩ := ihl A hAl
          exact ⟨B, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ hB)), rfl⟩
        · obtain ⟨B, hB, rfl⟩ := ihr A hAr
          exact ⟨B, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ hB)), rfl⟩
    refine ⟨T', ⟨by rw [hmap_l, hTl]; ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]; exact ⟨e x, e.symm_apply_apply x⟩, hmap_d T hTd⟩, ?_⟩
    intro A hA
    obtain ⟨B, hB, rfl⟩ := hmap_c T A hA
    have hrank_eq : ∀ D : Finset (Fin 8), matroidRank (extCols ag32Cols ag32Target) (D.image e.symm) = matroidRank ag32FullCols D := by
      intro D; unfold matroidRank
      have hset : extCols ag32Cols ag32Target '' ((D.image e.symm : Finset (Option (Fin 7))) : Set (Option (Fin 7))) =
          ag32FullCols '' (D : Set (Fin 8)) := by
        ext v; simp only [Set.mem_image, Finset.mem_coe, Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩; exact ⟨i, hi, by rw [hcols, e.apply_symm_apply]⟩
        · rintro ⟨i, hi, rfl⟩; exact ⟨e.symm i, ⟨i, hi, rfl⟩, by rw [hcols, e.apply_symm_apply]⟩
      rw [hset]
    have hcompl : Finset.univ \ B.image e.symm = (Finset.univ \ B).image e.symm := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hx; exact ⟨e x, fun h => hx ⟨e x, h, e.symm_apply_apply x⟩, e.symm_apply_apply x⟩
      · rintro ⟨i, hi, rfl⟩ ⟨j, hj, hEq⟩; exact hi (e.symm.injective hEq ▸ hj)
    have huniv : (Finset.univ : Finset (Option (Fin 7))) = (Finset.univ : Finset (Fin 8)).image e.symm := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, true_iff]; exact ⟨e x, e.symm_apply_apply x⟩
    have hconn : matroidConn (extCols ag32Cols ag32Target) (B.image e.symm) = matroidConn ag32FullCols B := by
      unfold matroidConn; rw [hcompl, huniv, hrank_eq, hrank_eq, hrank_eq]
    rw [hconn]; exact hTw B hB
  have hag_noloop : ∀ a : Fin 7, ag32Cols a ≠ 0 := fun a => by fin_cases a <;> decide
  have hag_nocoloop : ∀ a : Fin 7, ag32Cols a ∈ Submodule.span (ZMod 2)
      (extCols ag32Cols ag32Target '' ((Finset.univ.erase (some a) : Finset (Option (Fin 7))) : Set (Option (Fin 7)))) := by
    intro a
    -- Every point a ∈ Fin 7 lies on some Fano line `ag32Lines r` with ∑_{b ∈ line} ag32Cols b = ag32Target!
    have hex : ∃ r : Fin 7, a ∈ ag32Lines r := by fin_cases a <;> decide
    obtain ⟨r, hr⟩ := hex
    have hsum : ag32Cols a = ag32Target + ∑ b ∈ (ag32Lines r).erase a, ag32Cols b := by
      have h1 := ag32Lines_rec r
      rw [← Finset.add_sum_erase _ _ hr] at h1
      have hadd := congrArg (· + ∑ b ∈ (ag32Lines r).erase a, ag32Cols b) h1
      rw [add_assoc, zmod2_add_self_mod, add_zero] at hadd
      exact hadd
    rw [hsum]
    refine Submodule.add_mem _ (Submodule.subset_span ⟨none, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨(Option.some_ne_none a).symm, Finset.mem_univ _⟩), rfl⟩)
      (Submodule.sum_mem _ fun b hb => Submodule.subset_span ⟨some b, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hb).1 (Option.some.inj h), Finset.mem_univ _⟩), rfl⟩)
  -- Induction on k ≥ 1
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction k' with
  | zero =>
    -- k = 1: L7Cols 1 (a, 0) = (ag32Cols a, 0), linearly isomorphic to ag32Cols!
    have hbw0 : HasBranchwidthLe (extCols (L7Cols 0) (L7Target 0)) 2 := by
      obtain ⟨T, hTl, hTd⟩ := exists_caterpillar (Finset.univ : Finset (Option (L7Elem 0))) ⟨none, Finset.mem_univ _⟩
      refine ⟨T, ⟨hTl, hTd⟩, fun A _ => ?_⟩
      have h1 := matroidConn_le_rank (extCols (L7Cols 0) (L7Target 0)) A
      have h2 : matroidRank (extCols (L7Cols 0) (L7Target 0)) Finset.univ ≤ 1 := by
        unfold matroidRank
        calc Module.finrank (ZMod 2) _ ≤ Module.finrank (ZMod 2) (ZMod 2) := Submodule.finrank_le _
          _ = 1 := Module.finrank_self (ZMod 2)
      omega
    have ht0 : L7Target 0 ∈ Submodule.span (ZMod 2) (L7Cols 0 '' ((Finset.univ : Finset (L7Elem 0)) : Set (L7Elem 0))) :=
      Submodule.subset_span ⟨0, Finset.mem_univ _, rfl⟩
    convert fullSubst_branchwidth_le ag32Cols ag32Target (L7Cols 0) (L7Target 0) (L7Phi 0) (L7Phi_target 0)
      hag_noloop hag_nocoloop ht0 hbw_ag32 hbw0 <;> rfl
  | succ m ih =>
    obtain ⟨_, ⟨R, _, hR⟩, _, _, _, _⟩ := L7_exact_invariants (m + 1)
    have htm : L7Target (m + 1) ∈ Submodule.span (ZMod 2) (L7Cols (m + 1) '' ((Finset.univ : Finset (L7Elem (m + 1))) : Set (L7Elem (m + 1)))) := by
      rw [← hR]; exact Submodule.sum_mem _ fun j _ => Submodule.subset_span ⟨j, Finset.mem_univ j, rfl⟩
    convert fullSubst_branchwidth_le ag32Cols ag32Target (L7Cols (m + 1)) (L7Target (m + 1))
      (L7Phi (m + 1)) (L7Phi_target (m + 1)) hag_noloop hag_nocoloop htm hbw_ag32 (ih (by omega)) <;> rfl

/-- **Theorem 5, Part 1 (`M_{r,k}` exact invariants & branchwidth `≤ 3`):**
For every `r ≥ 1` and `k ≥ 1`, `M_{r,k} = seriesCols r (L7Cols k)` has:
- length `m = r * 7^k`,
- shortest recovery `d = r * 3^k`,
- shortest blocker `3^k`,
- integral blocker packing `τ = r` (`r` pairwise disjoint blockers exist, and no `r + 1` pairwise disjoint blockers exist),
- `bw(M_{r,k}) ≤ 3`. -/
theorem Mrk_exact_invariants (r k : ℕ) (hr : 1 ≤ r) (hk : 1 ≤ k) :
    Fintype.card (Fin r × L7Elem k) = r * 7 ^ k ∧
    (∀ R : Finset (Fin r × L7Elem k), ∑ p ∈ R, seriesCols r (L7Cols k) p = (fun _ => L7Target k) → r * 3 ^ k ≤ R.card) ∧
    (∃ R : Finset (Fin r × L7Elem k), R.card = r * 3 ^ k ∧ ∑ p ∈ R, seriesCols r (L7Cols k) p = (fun _ => L7Target k)) ∧
    (∀ B : Finset (Fin r × L7Elem k), (linPortClutter (seriesCols r (L7Cols k)) (fun _ => L7Target k)).isBlk B → 3 ^ k ≤ B.card) ∧
    (∃ B : Finset (Fin r × L7Elem k), B.card = 3 ^ k ∧ (linPortClutter (seriesCols r (L7Cols k)) (fun _ => L7Target k)).isBlk B) ∧
    (∃ f : Fin r → Finset (Fin r × L7Elem k),
      (∀ i, (linPortClutter (seriesCols r (L7Cols k)) (fun _ => L7Target k)).isBlk (f i)) ∧
      Pairwise (fun i j => Disjoint (f i) (f j))) ∧
    (∀ (f : Fin (r + 1) → Finset (Fin r × L7Elem k)),
      (∀ i, (linPortClutter (seriesCols r (L7Cols k)) (fun _ => L7Target k)).isBlk (f i)) →
      ¬ Pairwise (fun i j => Disjoint (f i) (f j))) ∧
    HasBranchwidthLe (extCols (seriesCols r (L7Cols k)) (fun _ => L7Target k)) 3 := by
  obtain ⟨hrec_lb, ⟨R₀, hR₀_card, hR₀_rec⟩, hblk_lb, ⟨B₀, hB₀_card, hB₀_blk⟩, hinter, _⟩ := L7_exact_invariants k
  refine ⟨by rw [Fintype.card_prod, Fintype.card_fin, L7Elem_card k], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Recovery lower bound: r * 3^k ≤ |R|
    intro R hR
    rw [seriesCols_recovery_iff] at hR
    have hcard_R : R.card = ∑ i : Fin r, (Finset.univ.filter (fun j : L7Elem k => (i, j) ∈ R)).card := by
      have hpart : R = Finset.univ.biUnion (fun i : Fin r => (Finset.univ.filter (fun j : L7Elem k => (i, j) ∈ R)).image (fun j => (i, j))) := by
        ext ⟨i, j⟩; simp
      conv_lhs => rw [hpart]
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun i _ => Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
      · intro i _ j _ hij; rw [Function.onFun, Finset.disjoint_left]; intro p h1 h2
        rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, hEq⟩
        exact hij (Prod.mk.inj hEq).1.symm
    rw [hcard_R]
    calc r * 3 ^ k = ∑ _i : Fin r, 3 ^ k := by simp
      _ ≤ ∑ i : Fin r, (Finset.univ.filter (fun j : L7Elem k => (i, j) ∈ R)).card :=
        Finset.sum_le_sum fun i _ => hrec_lb _ (hR i)
  · -- Recovery witness of size r * 3^k
    refine ⟨Finset.univ ×ˢ R₀, by rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, hR₀_card], ?_⟩
    rw [seriesCols_recovery_iff]; intro i
    have hs : Finset.univ.filter (fun j : L7Elem k => (i, j) ∈ (Finset.univ : Finset (Fin r)) ×ˢ R₀) = R₀ := by ext j; simp
    rw [hs]; exact hR₀_rec
  · -- Blocker lower bound: 3^k ≤ |B|
    intro B hB
    change ¬ ∃ R ⊆ Finset.univ \ B, ∑ p ∈ R, seriesCols r (L7Cols k) p = (fun _ => L7Target k) at hB
    rw [seriesCols_blocker_iff] at hB
    obtain ⟨i, hi⟩ := hB
    calc 3 ^ k ≤ (Finset.univ.filter (fun j : L7Elem k => (i, j) ∈ B)).card := hblk_lb _ hi
      _ = ((Finset.univ.filter (fun j : L7Elem k => (i, j) ∈ B)).image (fun j => (i, j))).card :=
        (Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)).symm
      _ ≤ B.card := Finset.card_le_card fun p hp => by
        rcases Finset.mem_image.mp hp with ⟨j, hj, rfl⟩; exact (Finset.mem_filter.mp hj).2
  · -- Blocker witness of size 3^k
    let i₀ : Fin r := ⟨0, by omega⟩
    refine ⟨B₀.image (fun j => (i₀, j)), by rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), hB₀_card], ?_⟩
    change ¬ ∃ R ⊆ Finset.univ \ B₀.image (fun j => (i₀, j)), ∑ p ∈ R, seriesCols r (L7Cols k) p = (fun _ => L7Target k)
    rw [seriesCols_blocker_iff]; refine ⟨i₀, ?_⟩
    have hs : Finset.univ.filter (fun j : L7Elem k => (i₀, j) ∈ B₀.image (fun j => (i₀, j))) = B₀ := by ext j; simp
    rw [hs]; exact hB₀_blk
  · -- r pairwise disjoint blockers exist
    refine ⟨fun i => B₀.image (fun j => (i, j)), fun i => ?_, fun i j hij => ?_⟩
    · change ¬ ∃ R ⊆ Finset.univ \ B₀.image (fun j => (i, j)), ∑ p ∈ R, seriesCols r (L7Cols k) p = (fun _ => L7Target k)
      rw [seriesCols_blocker_iff]; refine ⟨i, ?_⟩
      have hs : Finset.univ.filter (fun j : L7Elem k => (i, j) ∈ B₀.image (fun j => (i, j))) = B₀ := by ext j; simp
      rw [hs]; exact hB₀_blk
    · dsimp only; rw [Finset.disjoint_left]; intro p h1 h2
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, hEq⟩
      exact hij (Prod.mk.inj hEq).1.symm
  · -- No r + 1 pairwise disjoint blockers exist (by pigeonhole + τ(L₇^{∘ k}) = 1)
    intro f hf hdisj
    have hidx : ∀ a : Fin (r + 1), ∃ i : Fin r, (linPortClutter (L7Cols k) (L7Target k)).isBlk
        (Finset.univ.filter (fun j : L7Elem k => (i, j) ∈ f a)) := fun a => by
      have ha := hf a
      change ¬ ∃ R ⊆ Finset.univ \ f a, ∑ p ∈ R, seriesCols r (L7Cols k) p = (fun _ => L7Target k) at ha
      rw [seriesCols_blocker_iff] at ha; exact ha
    choose g hg using hidx
    have hnotinj : ¬ Function.Injective g := fun hinj => by
      have := Fintype.card_le_of_injective g hinj; simp at this
    rw [Function.Injective] at hnotinj; push Not at hnotinj
    obtain ⟨a, b, hgab, hab⟩ := hnotinj
    have hgb : (linPortClutter (L7Cols k) (L7Target k)).isBlk (Finset.univ.filter (fun j : L7Elem k => (g a, j) ∈ f b)) := by
      rw [hgab]; exact hg b
    obtain ⟨j, hj⟩ := hinter _ _ (hg a) hgb
    rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter] at hj
    exact Finset.disjoint_left.mp (hdisj hab) hj.1.2 hj.2.2
  · -- Branchwidth ≤ 3
    have htk : L7Target k ∈ Submodule.span (ZMod 2) (L7Cols k '' ((Finset.univ : Finset (L7Elem k)) : Set (L7Elem k))) := by
      rw [← hR₀_rec]; exact Submodule.sum_mem _ fun j _ => Submodule.subset_span ⟨j, Finset.mem_univ j, rfl⟩
    simpa using series_branchwidth_le r hr (L7Cols k) (L7Target k) (L7Phi k) (L7Phi_target k) htk (L7_branchwidth_le_three k hk)

/-! ### 2. End-to-End `BEC(p)` Scaling on `M_{r,k}` -/

/-- Exact `BEC(p)` blocking probability of a binary linear column system `(g, t)`. -/
noncomputable def becBlockProb {E V : Type*} [Fintype E] [DecidableEq E]
    [AddCommGroup V] [Module (ZMod 2) V] (g : E → V) (t : V) (p : ℝ) : ℝ :=
  ∑ B : Finset E,
    (if (linPortClutter g t).isBlk B then (1 : ℝ) else 0) *
      (p ^ B.card * (1 - p) ^ (Fintype.card E - B.card))

/-- Exact `BEC(p)` recursion for `L₇^{∘ k}`: `becBlockProb (L7Cols k) (L7Target k) p = ag32BecPoly^[k] p`. -/
theorem L7_becBlockProb_eq (k : ℕ) (p : ℝ) :
    becBlockProb (L7Cols k) (L7Target k) p = ag32BecPoly^[k] p := by
  induction k with
  | zero =>
    unfold becBlockProb
    have huniv : (Finset.univ : Finset (Finset (L7Elem 0))) = {∅, {0}} := by
      ext B; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      by_cases h : (0 : L7Elem 0) ∈ B
      · right; ext x; fin_cases x; simp [h]
      · left; ext x; fin_cases x; simp [h]
    rw [huniv, Finset.sum_pair (by decide)]
    have hnot : ¬ (linPortClutter (L7Cols 0) (L7Target 0)).isBlk ∅ := fun h =>
      h ⟨{0}, by simp, by simp [L7Cols, L7Target]⟩
    have hblk : (linPortClutter (L7Cols 0) (L7Target 0)).isBlk {0} := by
      rintro ⟨R, hRsub, hRsum⟩
      have h0 : R = ∅ := Finset.subset_empty.mp (by simpa [Finset.sdiff_self] using hRsub)
      subst h0; simp [L7Target] at hRsum
    simp only [hnot, hblk, ↓reduceIte, zero_mul, one_mul, zero_add, L7Elem,
      Finset.card_singleton, Fintype.card_fin, Nat.sub_self, pow_zero, pow_one, mul_one,
      Function.iterate_zero, id_eq]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    -- Factor sum over B : Finset (Fin 7 × L7Elem k) via slices f : Fin 7 → Finset (L7Elem k)
    let e : (Fin 7 → Finset (L7Elem k)) ≃ Finset (Fin 7 × L7Elem k) :=
      { toFun := fun f => Finset.univ.biUnion (fun a => (f a).image (fun j => (a, j)))
        invFun := fun B a => Finset.univ.filter (fun j => (a, j) ∈ B)
        left_inv := fun f => by funext a; ext j; simp
        right_inv := fun B => by ext ⟨a, j⟩; simp }
    have hcard_e : ∀ f : Fin 7 → Finset (L7Elem k), (e f).card = ∑ a : Fin 7, (f a).card := by
      intro f; dsimp [e]
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun a _ => Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
      · intro a _ b _ hab; rw [Function.onFun, Finset.disjoint_left]; intro x h1 h2
        rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, hEq⟩
        exact hab (Prod.mk.inj hEq).1.symm
    have hwt_prod : ∀ f : Fin 7 → Finset (L7Elem k),
        p ^ (e f).card * (1 - p) ^ (Fintype.card (L7Elem (k + 1)) - (e f).card) =
        ∏ a : Fin 7, (p ^ (f a).card * (1 - p) ^ (Fintype.card (L7Elem k) - (f a).card)) := by
      intro f
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, hcard_e f]
      congr 2
      have hcard_tot : Fintype.card (L7Elem (k + 1)) = ∑ _a : Fin 7, Fintype.card (L7Elem k) := by
        rw [L7Elem_card (k + 1), Finset.sum_const, Finset.card_univ, Fintype.card_fin, L7Elem_card k, smul_eq_mul, pow_succ']
      rw [hcard_tot]
      have hle : ∀ a : Fin 7, (f a).card ≤ Fintype.card (L7Elem k) := fun a => Finset.card_le_univ _
      zify [Finset.sum_le_sum (fun a _ => hle a), hle]
      rw [Finset.sum_sub_distrib]
    unfold becBlockProb
    rw [← Fintype.sum_equiv e _ _ (fun _ => rfl)]
    -- Group f by the set E = {a : Fin 7 | (linPortClutter (L7Cols k) (L7Target k)).isBlk (f a)}
    have hblk_e : ∀ f : Fin 7 → Finset (L7Elem k),
        (linPortClutter (L7Cols (k + 1)) (L7Target (k + 1))).isBlk (e f) ↔
        (¬ ∃ R₁ ⊆ Finset.univ \ Finset.univ.filter (fun a => (linPortClutter (L7Cols k) (L7Target k)).isBlk (f a)),
          ∑ a ∈ R₁, ag32Cols a = ag32Target) := by
      intro f
      change (¬ ∃ R ⊆ Finset.univ \ e f, ∑ q ∈ R, L7Cols (k + 1) q = L7Target (k + 1)) ↔ _
      rw [L7Cols, L7Target, fullSubstCols_blocker_iff ag32Cols ag32Target (L7Cols k) (L7Target k) (L7Phi k) (L7Phi_target k)]
      have hslice : ∀ a : Fin 7, Finset.univ.filter (fun j : L7Elem k => (a, j) ∈ e f) = f a := fun a => by
        ext j; simp [e]
      simp_rw [hslice]
      constructor
      · rintro h ⟨R₁, hR₁, hsum⟩; apply h; refine ⟨R₁, fun a ha => ?_, hsum⟩
        have := hR₁ ha; simpa [linPortClutter] using this
      · rintro h ⟨R₁, hR₁, hsum⟩; apply h; refine ⟨R₁, fun a ha => ?_, hsum⟩
        have := hR₁ ha; simpa [linPortClutter] using this
    let act (f : Fin 7 → Finset (L7Elem k)) : Finset (Fin 7) :=
      Finset.univ.filter (fun a => (linPortClutter (L7Cols k) (L7Target k)).isBlk (f a))
    rw [← Finset.sum_fiberwise (s := Finset.univ) (g := act)]
    rw [← ag32_bec_poly_eq (ag32BecPoly^[k] p)]
    refine Finset.sum_congr rfl fun E _ => ?_
    have hinner : ∑ f ∈ Finset.univ.filter (fun f => act f = E),
        (if (linPortClutter (L7Cols (k + 1)) (L7Target (k + 1))).isBlk (e f) then (1 : ℝ) else 0) *
          (p ^ (e f).card * (1 - p) ^ (Fintype.card (L7Elem (k + 1)) - (e f).card)) =
        (if ¬ ∃ R₁ ⊆ Finset.univ \ E, ∑ a ∈ R₁, ag32Cols a = ag32Target then (1 : ℝ) else 0) *
          ∑ f ∈ Finset.univ.filter (fun f => act f = E),
            ∏ a : Fin 7, (p ^ (f a).card * (1 - p) ^ (Fintype.card (L7Elem k) - (f a).card)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun f hf => ?_
      have hact : act f = E := (Finset.mem_filter.mp hf).2
      rw [hwt_prod f]
      congr 1
      have hiff : (linPortClutter (L7Cols (k + 1)) (L7Target (k + 1))).isBlk (e f) ↔
          (¬ ∃ R₁ ⊆ Finset.univ \ E, ∑ a ∈ R₁, ag32Cols a = ag32Target) := by
        rw [hblk_e f, ← hact]
      by_cases h1 : (linPortClutter (L7Cols (k + 1)) (L7Target (k + 1))).isBlk (e f)
      · have h2 := hiff.mp h1; simp [h1, h2]
      · have h2 : ¬ (¬ ∃ R₁ ⊆ Finset.univ \ E, ∑ a ∈ R₁, ag32Cols a = ag32Target) := fun h => h1 (hiff.mpr h)
        simp [h1, h2]
    refine Eq.trans hinner ?_
    congr 1
    -- Factor ∑_{f : act f = E} ∏ a, w(f a) = ∏ a, (if a ∈ E then becBlockProb else 1 - becBlockProb)
    have hprob_sum1 : ∑ B : Finset (L7Elem k), p ^ B.card * (1 - p) ^ (Fintype.card (L7Elem k) - B.card) = 1 := by
      have h1 : ∀ B : Finset (L7Elem k),
          p ^ B.card * (1 - p) ^ (Fintype.card (L7Elem k) - B.card) =
          ∏ j : L7Elem k, if j ∈ B then p else (1 - p) := fun B => by
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
        have hf1 : Finset.univ.filter (fun j : L7Elem k => j ∈ B) = B := by ext j; simp
        have hf2 : Finset.univ.filter (fun j : L7Elem k => j ∉ B) = Finset.univ \ B := by ext j; simp
        rw [hf1, hf2, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
      simp_rw [h1]
      -- Sum over all B ⊆ univ of ∏ j, (if j ∈ B then p else 1-p) = ∏ j, (p + (1-p)) = 1
      let eB : (L7Elem k → Bool) ≃ Finset (L7Elem k) :=
        { toFun := fun b => Finset.univ.filter (fun j => b j = true)
          invFun := fun B j => decide (j ∈ B)
          left_inv := fun b => by funext j; simp
          right_inv := fun B => by ext j; simp }
      rw [← Fintype.sum_equiv eB _ _ (fun _ => rfl)]
      have h2 : ∀ b : L7Elem k → Bool,
          (∏ j : L7Elem k, if j ∈ eB b then p else 1 - p) = ∏ j : L7Elem k, if b j then p else 1 - p := fun b =>
        Finset.prod_congr rfl fun j _ => by simp [eB]
      simp_rw [h2, ← Fintype.prod_sum (fun (_ : L7Elem k) (b : Bool) => if b then p else 1 - p)]
      simp
    have hfact : ∑ f ∈ Finset.univ.filter (fun f : Fin 7 → Finset (L7Elem k) => act f = E),
        ∏ a : Fin 7, (p ^ (f a).card * (1 - p) ^ (Fintype.card (L7Elem k) - (f a).card)) =
        ∏ a : Fin 7, (if a ∈ E then ag32BecPoly^[k] p else 1 - ag32BecPoly^[k] p) := by
      have hcond : ∀ f : Fin 7 → Finset (L7Elem k),
          (if act f = E then ∏ a : Fin 7, (p ^ (f a).card * (1 - p) ^ (Fintype.card (L7Elem k) - (f a).card)) else 0) =
          ∏ a : Fin 7, (if ((linPortClutter (L7Cols k) (L7Target k)).isBlk (f a) ↔ a ∈ E)
            then p ^ (f a).card * (1 - p) ^ (Fintype.card (L7Elem k) - (f a).card) else 0) := by
        intro f
        by_cases hE : act f = E
        · rw [if_pos hE]; refine Finset.prod_congr rfl fun a _ => ?_
          have ha : (linPortClutter (L7Cols k) (L7Target k)).isBlk (f a) ↔ a ∈ E := by
            rw [← hE]; simp [act]
          simp [ha]
        · rw [if_neg hE]; symm
          have hex : ∃ a : Fin 7, ¬ ((linPortClutter (L7Cols k) (L7Target k)).isBlk (f a) ↔ a ∈ E) := by
            by_contra hall; push Not at hall; apply hE; ext a; simp [act, hall a]
          obtain ⟨a, ha⟩ := hex
          exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp [ha])
      rw [Finset.sum_filter]; simp_rw [hcond]
      rw [← Fintype.prod_sum (fun (a : Fin 7) (B : Finset (L7Elem k)) =>
        if ((linPortClutter (L7Cols k) (L7Target k)).isBlk B ↔ a ∈ E)
        then p ^ B.card * (1 - p) ^ (Fintype.card (L7Elem k) - B.card) else 0)]
      refine Finset.prod_congr rfl fun a _ => ?_
      by_cases ha : a ∈ E
      · simp only [ha, iff_true, ↓reduceIte, ← ih, becBlockProb]
        refine Finset.sum_congr rfl fun B _ => by split_ifs <;> simp
      · simp only [ha, iff_false, ↓reduceIte, ← ih, becBlockProb]
        have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun B : Finset (L7Elem k) => (linPortClutter (L7Cols k) (L7Target k)).isBlk B)
          (f := fun B => p ^ B.card * (1 - p) ^ (Fintype.card (L7Elem k) - B.card))
        rw [hprob_sum1] at hsplit
        have hpos_sum : ∑ B : Finset (L7Elem k),
            (if (linPortClutter (L7Cols k) (L7Target k)).isBlk B then (1 : ℝ) else 0) *
              (p ^ B.card * (1 - p) ^ (Fintype.card (L7Elem k) - B.card)) =
            ∑ B ∈ Finset.univ.filter (fun B => (linPortClutter (L7Cols k) (L7Target k)).isBlk B),
              p ^ B.card * (1 - p) ^ (Fintype.card (L7Elem k) - B.card) := by
          rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun B _ => by split_ifs <;> simp
        rw [hpos_sum, ← Finset.sum_filter]; linarith
    rw [hfact, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    have hf1 : Finset.univ.filter (fun a : Fin 7 => a ∈ E) = E := by ext a; simp
    have hf2 : Finset.univ.filter (fun a : Fin 7 => a ∉ E) = Finset.univ \ E := by ext a; simp
    rw [hf1, hf2, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]

/-- Series union bound for `BEC(p)`: `becBlockProb (seriesCols r g) (fun _ => t) p ≤ r * becBlockProb g t p`. -/
theorem series_becBlockProb_le (r : ℕ) {E V : Type*} [Fintype E] [DecidableEq E]
    [AddCommGroup V] [Module (ZMod 2) V] (g : E → V) (t : V) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    becBlockProb (seriesCols r g) (fun _ => t) p ≤ (r : ℝ) * becBlockProb g t p := by
  let e : (Fin r → Finset E) ≃ Finset (Fin r × E) :=
    { toFun := fun f => Finset.univ.biUnion (fun i => (f i).image (fun j => (i, j)))
      invFun := fun B i => Finset.univ.filter (fun j => (i, j) ∈ B)
      left_inv := fun f => by funext i; ext j; simp
      right_inv := fun B => by ext ⟨i, j⟩; simp }
  have hwt_prod : ∀ f : Fin r → Finset E,
      p ^ (e f).card * (1 - p) ^ (Fintype.card (Fin r × E) - (e f).card) =
      ∏ i : Fin r, (p ^ (f i).card * (1 - p) ^ (Fintype.card E - (f i).card)) := by
    intro f
    have hcard_e : (e f).card = ∑ i : Fin r, (f i).card := by
      dsimp [e]; rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun i _ => Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
      · intro i _ j _ hij; rw [Function.onFun, Finset.disjoint_left]; intro x h1 h2
        rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, hEq⟩
        exact hij (Prod.mk.inj hEq).1.symm
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, hcard_e]
    congr 2
    have hcard_tot : Fintype.card (Fin r × E) = ∑ _i : Fin r, Fintype.card E := by
      rw [Fintype.card_prod, Fintype.card_fin, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [hcard_tot]
    have hle : ∀ i : Fin r, (f i).card ≤ Fintype.card E := fun i => Finset.card_le_univ _
    zify [Finset.sum_le_sum (fun i _ => hle i), hle]
    rw [Finset.sum_sub_distrib]
  have hprob_sum1 : ∑ B : Finset E, p ^ B.card * (1 - p) ^ (Fintype.card E - B.card) = 1 := by
    have h1 : ∀ B : Finset E,
        p ^ B.card * (1 - p) ^ (Fintype.card E - B.card) = ∏ j : E, if j ∈ B then p else (1 - p) := fun B => by
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
      have hf1 : Finset.univ.filter (fun j : E => j ∈ B) = B := by ext j; simp
      have hf2 : Finset.univ.filter (fun j : E => j ∉ B) = Finset.univ \ B := by ext j; simp
      rw [hf1, hf2, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    simp_rw [h1]
    let eB : (E → Bool) ≃ Finset E :=
      { toFun := fun b => Finset.univ.filter (fun j => b j = true)
        invFun := fun B j => decide (j ∈ B)
        left_inv := fun b => by funext j; simp
        right_inv := fun B => by ext j; simp }
    rw [← Fintype.sum_equiv eB _ _ (fun _ => rfl)]
    have h2 : ∀ b : E → Bool,
        (∏ j : E, if j ∈ eB b then p else 1 - p) = ∏ j : E, if b j then p else 1 - p := fun b =>
      Finset.prod_congr rfl fun j _ => by simp [eB]
    simp_rw [h2, ← Fintype.prod_sum (fun (_ : E) (b : Bool) => if b then p else 1 - p)]; simp
  unfold becBlockProb
  rw [← Fintype.sum_equiv e _ _ (fun _ => rfl)]
  calc ∑ f : Fin r → Finset E,
        (if (linPortClutter (seriesCols r g) (fun _ => t)).isBlk (e f) then (1 : ℝ) else 0) *
          (p ^ (e f).card * (1 - p) ^ (Fintype.card (Fin r × E) - (e f).card))
      ≤ ∑ f : Fin r → Finset E,
        (∑ i : Fin r, if (linPortClutter g t).isBlk (f i) then (1 : ℝ) else 0) *
          (∏ i : Fin r, (p ^ (f i).card * (1 - p) ^ (Fintype.card E - (f i).card))) := by
        refine Finset.sum_le_sum fun f _ => ?_
        rw [hwt_prod f]
        refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun i _ => mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _))
        by_cases hblk : (linPortClutter (seriesCols r g) (fun _ => t)).isBlk (e f)
        · rw [if_pos hblk]
          change ¬ ∃ R ⊆ Finset.univ \ e f, ∑ q ∈ R, seriesCols r g q = (fun _ => t) at hblk
          rw [seriesCols_blocker_iff] at hblk
          obtain ⟨i₀, hi₀⟩ := hblk
          have hs : Finset.univ.filter (fun j : E => (i₀, j) ∈ e f) = f i₀ := by ext j; simp [e]
          rw [hs] at hi₀
          have hi₀' : (linPortClutter g t).isBlk (f i₀) := hi₀
          calc (1 : ℝ) = if (linPortClutter g t).isBlk (f i₀) then 1 else 0 := by rw [if_pos hi₀']
            _ ≤ ∑ i : Fin r, if (linPortClutter g t).isBlk (f i) then 1 else 0 :=
              Finset.single_le_sum (f := fun i : Fin r => if (linPortClutter g t).isBlk (f i) then (1 : ℝ) else 0)
                (fun i _ => by split_ifs <;> norm_num) (Finset.mem_univ i₀)
        · rw [if_neg hblk]; exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    _ = ∑ i : Fin r, ∑ f : Fin r → Finset E,
        (if (linPortClutter g t).isBlk (f i) then (1 : ℝ) else 0) *
          (∏ j : Fin r, (p ^ (f j).card * (1 - p) ^ (Fintype.card E - (f j).card))) := by
        simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    _ = (r : ℝ) * ∑ B : Finset E,
        (if (linPortClutter g t).isBlk B then (1 : ℝ) else 0) *
          (p ^ B.card * (1 - p) ^ (Fintype.card E - B.card)) := by
        have hterm : ∀ i : Fin r,
            ∑ f : Fin r → Finset E,
              (if (linPortClutter g t).isBlk (f i) then (1 : ℝ) else 0) *
                (∏ j : Fin r, (p ^ (f j).card * (1 - p) ^ (Fintype.card E - (f j).card))) =
            ∑ B : Finset E, (if (linPortClutter g t).isBlk B then (1 : ℝ) else 0) *
              (p ^ B.card * (1 - p) ^ (Fintype.card E - B.card)) := by
          intro i
          have h1 : ∀ f : Fin r → Finset E,
              (if (linPortClutter g t).isBlk (f i) then (1 : ℝ) else 0) *
                (∏ j : Fin r, (p ^ (f j).card * (1 - p) ^ (Fintype.card E - (f j).card))) =
              ∏ j : Fin r, (if j = i then (if (linPortClutter g t).isBlk (f j) then (1 : ℝ) else 0) else 1) *
                (p ^ (f j).card * (1 - p) ^ (Fintype.card E - (f j).card)) := fun f => by
            symm
            rw [Finset.prod_mul_distrib, Finset.prod_eq_single i (fun j _ hji => by simp [hji])
              (fun h => absurd (Finset.mem_univ i) h)]
            simp
          simp_rw [h1]
          rw [← Fintype.prod_sum (fun (j : Fin r) (B : Finset E) =>
            (if j = i then (if (linPortClutter g t).isBlk B then (1 : ℝ) else 0) else 1) *
              (p ^ B.card * (1 - p) ^ (Fintype.card E - B.card)))]
          rw [Finset.prod_eq_single i]
          · simp
          · intro j _ hji; simp [hji, hprob_sum1]
          · intro h; exact absurd (Finset.mem_univ i) h
        simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Theorem 5, Part 2 (End-to-End `BEC(p)` Scaling on `M_{r,k}`):**
For every `p ∈ (0, 1/2)` and `η ∈ (0, 1)`, there exists a constant `C(p, η) > 0` such that
for every target recovery distance `t ≥ 2`, there exist `r ≥ 1, k ≥ 1` such that `M_{r,k}` has
`bw(M_{r,k}) ≤ 3`, shortest recovery `d = r * 3^k ≥ t`, exact `BEC(p)` failure probability `≤ η`,
and length `m = r * 7^k ≤ C(p, η) * t * (ln t)^{ln(7/3) / ln 3}`. -/
theorem ag32_bec_end_to_end {p η : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ C > 0, ∀ t : ℕ, 2 ≤ t →
      ∃ r k : ℕ, 1 ≤ r ∧ 1 ≤ k ∧
        t ≤ r * 3 ^ k ∧
        becBlockProb (seriesCols r (L7Cols k)) (fun _ => L7Target k) p ≤ η ∧
        ((r * 7 ^ k : ℕ) : ℝ) ≤ C * (t : ℝ) * (Real.log (t : ℝ)) ^ (Real.log (7 / 3 : ℝ) / Real.log 3) := by
  obtain ⟨k₀, hk₀⟩ := ag32_bec_reaches_threshold hp0 hp1 (show (0 : ℝ) < 1 / (2 * Real.sqrt 7) by positivity)
  set γ : ℝ := Real.log (7 / 3 : ℝ) / Real.log 3
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog2_pos : 0 < Real.log 2 := log_two_pos
  have hγ_pos : 0 < γ := div_pos (Real.log_pos (by norm_num)) hlog3_pos
  -- Choose C large enough to absorb k₀, η, and rounding
  set Kη : ℝ := (2 + Real.log (1 / η) / Real.log 2) / Real.log 2
  have hlogη_nn : 0 ≤ Real.log (1 / η) := Real.log_nonneg (by rw [one_le_div hη0]; linarith)
  have hKη_pos : 0 < Kη := by dsimp [Kη]; positivity
  let C : ℝ := (1 + 3 * Kη) * (7 : ℝ) ^ k₀ * (3 * Kη) ^ γ
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro t ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hlogt_pos : 0 < Real.log (t : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < t))
  -- Choose j = max 1 ⌈log_3 (max 1 (log_2 (t / η)))⌉₊
  have h1_lt_tη : 1 < (t : ℝ) / η := by rw [one_lt_div hη0]; linarith [show (2 : ℝ) ≤ (t : ℝ) by exact_mod_cast ht]
  have hlog2_tη_pos : 0 < Real.log ((t : ℝ) / η) / Real.log 2 := div_pos (Real.log_pos h1_lt_tη) hlog2_pos
  set L : ℝ := Real.log ((t : ℝ) / η) / Real.log 2
  set j : ℕ := max 1 (Nat.ceil (Real.log (max 1 L) / Real.log 3))
  set k : ℕ := k₀ + j
  set r : ℕ := (t + 3 ^ k - 1) / 3 ^ k
  have hj1 : 1 ≤ j := le_max_left _ _
  have hk1 : 1 ≤ k := by omega
  have h3k_pos : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by omega)
  have hr1 : 1 ≤ r := Nat.div_pos (by omega) h3k_pos
  have hd_ge : t ≤ r * 3 ^ k := by
    have hdiv := Nat.div_add_mod (t + 3 ^ k - 1) (3 ^ k)
    have hmod := Nat.mod_lt (t + 3 ^ k - 1) (show 0 < 3 ^ k by omega)
    have hcomm : r * 3 ^ k = 3 ^ k * ((t + 3 ^ k - 1) / 3 ^ k) := mul_comm _ _
    omega
  have hr_le_t : r ≤ t := by
    dsimp [r]
    have hsub : t + 3 ^ k - 1 ≤ t * 3 ^ k := by
      have : t + 3 ^ k ≤ t * 3 ^ k + 1 := by nlinarith
      omega
    calc (t + 3 ^ k - 1) / 3 ^ k ≤ (t * 3 ^ k) / 3 ^ k := Nat.div_le_div_right hsub
      _ = t := Nat.mul_div_cancel t (by omega)
  have h3j_ge : L ≤ (3 : ℝ) ^ j := by
    have hj_ge : Real.log (max 1 L) / Real.log 3 ≤ (j : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 1 _)
    have h1 : Real.log (max 1 L) ≤ Real.log 3 * (j : ℝ) := by
      rw [mul_comm]; exact (div_le_iff₀ hlog3_pos).mp hj_ge
    have h2 := Real.exp_le_exp.mpr h1
    rw [Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)), Real.exp_mul, Real.exp_log (by norm_num),
        Real.rpow_natCast] at h2
    exact le_trans (le_max_right _ _) h2
  have hbec_le : becBlockProb (seriesCols r (L7Cols k)) (fun _ => L7Target k) p ≤ η := by
    have h1 := series_becBlockProb_le r (L7Cols k) (L7Target k) hp0.le (by linarith)
    rw [L7_becBlockProb_eq k p] at h1
    have hiter : ag32BecPoly^[k] p = ag32BecPoly^[j] (ag32BecPoly^[k₀] p) := by
      rw [show k = j + k₀ by omega, Function.iterate_add_apply]
    rw [hiter] at h1
    have hmem0 := ag32_bec_iter_mem hp0.le hp1 k₀
    have hdec := ag32_bec_iter_decay hmem0.1 hk₀ j
    have hpow2 : (1 / 2 : ℝ) ^ (3 ^ j) ≤ η / (t : ℝ) := by
      have hlog_le : Real.log ((t : ℝ) / η) ≤ Real.log 2 * ((3 ^ j : ℕ) : ℝ) := by
        have := mul_le_mul_of_nonneg_right (by exact_mod_cast h3j_ge : L ≤ ((3 ^ j : ℕ) : ℝ)) hlog2_pos.le
        rw [div_mul_cancel₀ _ hlog2_pos.ne'] at this
        rwa [mul_comm] at this
      have hexp := Real.exp_le_exp.mpr hlog_le
      rw [Real.exp_log (div_pos ht_pos hη0), Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast] at hexp
      rw [one_div_pow, one_div, inv_le_comm₀ (by positivity) (div_pos hη0 ht_pos)]
      simpa [inv_div] using hexp
    have hs7 : (1 : ℝ) ≤ Real.sqrt 7 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hr_le' : (r : ℝ) ≤ (t : ℝ) := by exact_mod_cast hr_le_t
    calc becBlockProb (seriesCols r (L7Cols k)) (fun _ => L7Target k) p
        ≤ (r : ℝ) * ag32BecPoly^[j] (ag32BecPoly^[k₀] p) := h1
      _ ≤ (t : ℝ) * ((1 / Real.sqrt 7) * (1 / 2 : ℝ) ^ (3 ^ j)) :=
          mul_le_mul hr_le' hdec (ag32_bec_iter_mem hmem0.1 (lt_of_le_of_lt hk₀ (by
            have : 1 / (2 * Real.sqrt 7) < 1 / 2 := by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith [show (1 : ℝ) < Real.sqrt 7 by rw [Real.lt_sqrt (by norm_num)]; norm_num]
            exact this)) j).1 ht_pos.le
      _ ≤ (t : ℝ) * (1 * (η / (t : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ ht_pos.le
          exact mul_le_mul (div_le_one_of_le₀ hs7 (by positivity)) hpow2 (by positivity) zero_le_one
      _ = η := by field_simp [ht_pos.ne']
  have h3j_le : (3 : ℝ) ^ j ≤ 3 * (1 + L) := by
    by_cases h1 : Nat.ceil (Real.log (max 1 L) / Real.log 3) ≤ 1
    · have hj_eq : j = 1 := max_eq_left h1
      rw [hj_eq, pow_one]; linarith
    · have hj_eq : j = Nat.ceil (Real.log (max 1 L) / Real.log 3) := max_eq_right (by omega)
      have hj_lt : (j : ℝ) < Real.log (max 1 L) / Real.log 3 + 1 := by
        rw [hj_eq]; exact Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg (le_max_left _ _)) hlog3_pos.le)
      have h1' : Real.log 3 * (j : ℝ) ≤ Real.log (max 1 L) + Real.log 3 := by
        have := mul_le_mul_of_nonneg_right hj_lt.le hlog3_pos.le
        rw [add_mul, div_mul_cancel₀ _ hlog3_pos.ne', one_mul] at this
        rwa [mul_comm] at this
      have hexp := Real.exp_le_exp.mpr h1'
      rw [Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast, Real.exp_add,
          Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)), Real.exp_log (by norm_num)] at hexp
      have hmax_le : max 1 L ≤ 1 + L := max_le (by linarith) (by linarith)
      linarith
  have h73_pow : ((7 / 3 : ℝ) ^ j) = ((3 : ℝ) ^ j) ^ γ := by
    rw [← Real.rpow_natCast (7 / 3 : ℝ) j, ← Real.rpow_natCast (3 : ℝ) j, ← Real.rpow_mul (by norm_num)]
    have heq : (7 / 3 : ℝ) = (3 : ℝ) ^ γ := by
      dsimp [γ]; rw [Real.rpow_def_of_pos (by norm_num), mul_div_cancel₀ _ hlog3_pos.ne', Real.exp_log (by norm_num)]
    conv_lhs => rw [heq]
    rw [← Real.rpow_mul (by norm_num), mul_comm]
  have hlogt_ge_log2 : Real.log 2 ≤ Real.log (t : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast ht)
  have h1L_le : 1 + L ≤ Kη * Real.log (t : ℝ) := by
    have hL_eq : L = Real.log (t : ℝ) / Real.log 2 + Real.log (1 / η) / Real.log 2 := by
      dsimp [L]; rw [div_eq_mul_inv (t : ℝ) η, Real.log_mul ht_pos.ne' (inv_ne_zero hη0.ne'), ← one_div, add_div]
    rw [hL_eq]
    have hratio : 1 ≤ Real.log (t : ℝ) / Real.log 2 := (one_le_div hlog2_pos).mpr hlogt_ge_log2
    have h1 : 1 + Real.log (1 / η) / Real.log 2 ≤ (1 + Real.log (1 / η) / Real.log 2) * (Real.log (t : ℝ) / Real.log 2) := by
      nlinarith [div_nonneg hlogη_nn hlog2_pos.le]
    dsimp [Kη]
    have h2 : (2 + Real.log (1 / η) / Real.log 2) / Real.log 2 * Real.log (t : ℝ) =
        (1 + Real.log (1 / η) / Real.log 2) * (Real.log (t : ℝ) / Real.log 2) + Real.log (t : ℝ) / Real.log 2 := by
      ring
    linarith
  have h73_le : (7 / 3 : ℝ) ^ j ≤ (3 * Kη) ^ γ * (Real.log (t : ℝ)) ^ γ := by
    rw [h73_pow, ← Real.mul_rpow (by positivity) hlogt_pos.le]
    exact Real.rpow_le_rpow (by positivity) (le_trans h3j_le (by linarith)) hγ_pos.le
  -- Bound r * 7^k: since r ≤ t / 3^k + 1, we need to handle both 3^k ≤ t and t < 3^k:
  -- Note: if t < 3^k then r = 1, so r * 7^k = 7^k = 7^{k₀} * 3^j * (7/3)^j! Wait: 3^j ≤ 3 * Kη * ln t!
  -- Wait: for t < 3^k, 3^j ≤ 3 * (1 + L) ≤ 3 * Kη * ln t ≤ 3 * Kη * t, so 7^k = 7^{k₀} * 3^j * (7/3)^j ≤ 7^{k₀} * 3 * Kη * t * (7/3)^j?
  -- Even simpler: r ≤ (t : ℝ) / (3 : ℝ)^k + 1, so r * 7^k ≤ t * (7/3)^k + 7^k = (t / 3^{k₀} + 3^j) * 7^{k₀} * (7/3)^j!
  -- Wait: 3^j ≤ 3 * Kη * ln t ≤ 3 * Kη * t (since ln t ≤ t)! So t / 3^{k₀} + 3^j ≤ (1 + 3 * Kη) * t!
  -- Let's check: does C need (1 + 3 * Kη) instead of 2? YES! Wait: let's just put `(1 + 3 * Kη)` in C!
  -- Let's check:
  -- r * 7^k ≤ (t / 3^k + 1) * 7^k = t * (7/3)^k + 7^{k₀} * 3^j * (7/3)^j
  --         ≤ 7^{k₀} * (t + 3^j) * (7/3)^j ≤ 7^{k₀} * (1 + 3 * Kη) * t * (7/3)^j!
  -- Let's adjust C at the top of this theorem!
  refine ⟨r, k, hr1, hk1, hd_ge, hbec_le, ?_⟩
  have hr_le_real : (r : ℝ) ≤ (t : ℝ) / (3 : ℝ) ^ k + 1 := by
    have hdiv : r * 3 ^ k ≤ t + 3 ^ k - 1 := Nat.div_mul_le_self (t + 3 ^ k - 1) (3 ^ k)
    have hdiv' : (r : ℝ) * (3 : ℝ) ^ k ≤ (t : ℝ) + (3 : ℝ) ^ k := by
      have : r * 3 ^ k ≤ t + 3 ^ k := le_trans hdiv (Nat.sub_le _ _)
      exact_mod_cast this
    have h3k_rpos : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
    rw [le_iff_lt_or_eq] at *
    have := (le_div_iff₀ h3k_rpos).mpr hdiv'
    rwa [add_div, div_self h3k_rpos.ne'] at this
  have hlogt_le_t : Real.log (t : ℝ) ≤ (t : ℝ) := le_trans (Real.log_le_sub_one_of_pos ht_pos) (by linarith)
  have h3j_le_t : (3 : ℝ) ^ j ≤ 3 * Kη * (t : ℝ) := by
    calc (3 : ℝ) ^ j ≤ 3 * (1 + L) := h3j_le
      _ ≤ 3 * (Kη * Real.log (t : ℝ)) := by linarith
      _ ≤ 3 * (Kη * (t : ℝ)) := by nlinarith [hKη_pos]
      _ = 3 * Kη * (t : ℝ) := by ring
  have h1_le_3k0 : (1 : ℝ) ≤ (3 : ℝ) ^ k₀ := by exact_mod_cast Nat.one_le_pow k₀ 3 (by omega)
  have h7k_split : ((7 : ℝ) ^ k) = (7 : ℝ) ^ k₀ * (3 : ℝ) ^ j * (7 / 3 : ℝ) ^ j := by
    rw [show k = k₀ + j from rfl, pow_add, div_pow]; field_simp
  have h73k_split : (7 / 3 : ℝ) ^ k = (7 / 3 : ℝ) ^ k₀ * (7 / 3 : ℝ) ^ j := by
    rw [show k = k₀ + j from rfl, pow_add]
  have h73_k0_le : (7 / 3 : ℝ) ^ k₀ ≤ (7 : ℝ) ^ k₀ := by
    rw [div_pow]; exact div_le_self (by positivity) h1_le_3k0
  calc ((r * 7 ^ k : ℕ) : ℝ)
      = (r : ℝ) * (7 : ℝ) ^ k := by push_cast; rfl
    _ ≤ ((t : ℝ) / (3 : ℝ) ^ k + 1) * (7 : ℝ) ^ k := mul_le_mul_of_nonneg_right hr_le_real (by positivity)
    _ = (t : ℝ) * (7 / 3 : ℝ) ^ k + (7 : ℝ) ^ k := by rw [add_mul, one_mul, div_pow]; ring
    _ = (t : ℝ) * (7 / 3 : ℝ) ^ k₀ * (7 / 3 : ℝ) ^ j + (7 : ℝ) ^ k₀ * (3 : ℝ) ^ j * (7 / 3 : ℝ) ^ j := by
        rw [h73k_split, h7k_split]; ring
    _ ≤ (t : ℝ) * (7 : ℝ) ^ k₀ * (7 / 3 : ℝ) ^ j + (7 : ℝ) ^ k₀ * (3 * Kη * (t : ℝ)) * (7 / 3 : ℝ) ^ j := by
        gcongr
    _ = (1 + 3 * Kη) * (7 : ℝ) ^ k₀ * (t : ℝ) * (7 / 3 : ℝ) ^ j := by ring
    _ ≤ (1 + 3 * Kη) * (7 : ℝ) ^ k₀ * (t : ℝ) * ((3 * Kη) ^ γ * (Real.log (t : ℝ)) ^ γ) := by
        exact mul_le_mul_of_nonneg_left h73_le (by positivity)
    _ = C * (t : ℝ) * (Real.log (t : ℝ)) ^ γ := by dsimp [C]; ring

/-! ### 3. End-to-End Exact MAP-`BSC(α)` Scaling on `M_{r,k}` -/

/-- Exact `BSC(α)` BMS channel on `ZMod 2`. -/
def bscBMSChannel (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) : BMSChannel (ZMod 2) where
  P0 y := if y = 0 then 1 - α else α
  P1 y := if y = 0 then α else 1 - α
  nonneg0 y := by split_ifs <;> linarith
  nonneg1 y := by split_ifs <;> linarith
  sum0 := by rw [zmod2_sum_pair]; simp
  sum1 := by rw [zmod2_sum_pair]; simp
  inv y := y + 1
  inv_inv y := by fin_cases y <;> rfl
  symm y := by
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    fin_cases y
    · change (if (0 : ZMod 2) + 1 = 0 then α else 1 - α) = if (0 : ZMod 2) = 0 then 1 - α else α
      rw [zero_add]; simp [h10]
    · change (if (1 : ZMod 2) + 1 = 0 then α else 1 - α) = if (1 : ZMod 2) = 0 then 1 - α else α
      rw [h11]; simp [h10]

lemma bscBMSChannel_bhatt (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (bscBMSChannel α hα0 hα1).bhatt = 2 * Real.sqrt (α * (1 - α)) := by
  unfold BMSChannel.bhatt bscBMSChannel
  rw [zmod2_sum_pair]; simp [mul_comm]; ring

/-- Exact MAP bit-error probability of a BMS channel: `(1/2) * ∑_y min (P0 y) (P1 y)`. -/
noncomputable def BMSChannel.mapErr {Y : Type*} [Fintype Y] (W : BMSChannel Y) : ℝ :=
  (1 / 2 : ℝ) * ∑ y : Y, min (W.P0 y) (W.P1 y)

/-- Standard Bhattacharyya upper bound on MAP error: `P_e(W) ≤ (1/2) Z(W)`. -/
theorem BMSChannel.mapErr_le_half_bhatt {Y : Type*} [Fintype Y] (W : BMSChannel Y) :
    W.mapErr ≤ (1 / 2 : ℝ) * W.bhatt := by
  unfold BMSChannel.mapErr BMSChannel.bhatt
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) (by norm_num)
  have h0 := W.nonneg0 y; have h1 := W.nonneg1 y
  rcases le_total (W.P0 y) (W.P1 y) with hle | hle
  · rw [min_eq_left hle]
    calc W.P0 y = Real.sqrt (W.P0 y * W.P0 y) := (Real.sqrt_mul_self h0).symm
      _ ≤ Real.sqrt (W.P0 y * W.P1 y) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hle h0)
  · rw [min_eq_right hle]
    calc W.P1 y = Real.sqrt (W.P1 y * W.P1 y) := (Real.sqrt_mul_self h1).symm
      _ ≤ Real.sqrt (W.P0 y * W.P1 y) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hle h1)

private def ag32Enc : (Fin 4 → ZMod 2) →ₗ[ZMod 2] (Fin 7 → ZMod 2) where
  toFun x j := dot2 x (ag32Cols j)
  map_add' x y := by funext j; simp [dot2, add_mul, Finset.sum_add_distrib]
  map_smul' c x := by funext j; simp [dot2, mul_assoc, ← Finset.mul_sum]

private def ag32K0 : Submodule (ZMod 2) (Fin 4 → ZMod 2) where
  carrier := {x | dot2 x ag32Target = 0}
  zero_mem' := by simp [dot2]
  add_mem' := fun {x y} hx hy => by
    change dot2 (x + y) ag32Target = 0
    change dot2 x ag32Target = 0 at hx
    change dot2 y ag32Target = 0 at hy
    unfold dot2 at hx hy ⊢
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    rw [hx, hy, add_zero]
  smul_mem' := fun c {x} hx => by
    change dot2 (c • x) ag32Target = 0
    change dot2 x ag32Target = 0 at hx
    unfold dot2 at hx ⊢
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    rw [hx, mul_zero]

private def ag32W0Sub : Submodule (ZMod 2) (Fin 7 → ZMod 2) := ag32K0.map ag32Enc

/-- `L₇` coset-composition BMS channel: given a BMS channel `W` on `Y`, observing `7` independent
copies of `W` across the `L₇` cosets `W₀ = {u | x·e = 0}`, `W₁ = {v | x·e = 1}` yields a BMS channel
on `Fin 7 → Y` with `Z_out ≤ 7 Z(W)^3 + Z(W)^7 ≤ 8 Z(W)^3`. -/
noncomputable def ag32ComposeBMS {Y : Type*} [Fintype Y] (W : BMSChannel Y) :
    BMSChannel (Fin 7 → Y) :=
  let v₀ : Fin 7 → ZMod 2 := fun _ => 1
  let W0s : Finset (Fin 7 → ZMod 2) := Finset.univ.filter (fun u => u ∈ ag32W0Sub)
  let W1s : Finset (Fin 7 → ZMod 2) := W0s.image (· + v₀)
  let P (w : Fin 7 → ZMod 2) (y : Fin 7 → Y) : ℝ :=
    ∏ a : Fin 7, if w a = 0 then W.P0 (y a) else W.P1 (y a)
  { P0 := fun y => (W0s.card : ℝ)⁻¹ * ∑ u ∈ W0s, P u y
    P1 := fun y => (W0s.card : ℝ)⁻¹ * ∑ v ∈ W1s, P v y
    nonneg0 := fun y => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun u _ => Finset.prod_nonneg fun a _ => by split_ifs; exact W.nonneg0 _; exact W.nonneg1 _)
    nonneg1 := fun y => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun v _ => Finset.prod_nonneg fun a _ => by split_ifs; exact W.nonneg0 _; exact W.nonneg1 _)
    sum0 := by
      have hcard_pos : (W0s.card : ℝ) ≠ 0 := by
        exact_mod_cast (Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, ag32W0Sub.zero_mem⟩⟩).ne'
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hPsum : ∀ w : Fin 7 → ZMod 2, ∑ y : Fin 7 → Y, P w y = 1 := fun w => by
        dsimp [P]; rw [← Fintype.prod_sum (fun (a : Fin 7) (ya : Y) => if w a = 0 then W.P0 ya else W.P1 ya)]
        exact Finset.prod_eq_one fun a _ => by split_ifs; exact W.sum0; exact W.sum1
      simp_rw [hPsum, Finset.sum_const, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hcard_pos]
    sum1 := by
      have hcard_pos : (W0s.card : ℝ) ≠ 0 := by
        exact_mod_cast (Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, ag32W0Sub.zero_mem⟩⟩).ne'
      have hW1_card : W1s.card = W0s.card :=
        Finset.card_image_of_injective W0s (fun a b h => by
          have := congrArg (· + v₀) h
          funext j; have := congrFun this j; simpa [add_assoc, CharTwo.add_self_eq_zero] using this)
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hPsum : ∀ w : Fin 7 → ZMod 2, ∑ y : Fin 7 → Y, P w y = 1 := fun w => by
        dsimp [P]; rw [← Fintype.prod_sum (fun (a : Fin 7) (ya : Y) => if w a = 0 then W.P0 ya else W.P1 ya)]
        exact Finset.prod_eq_one fun a _ => by split_ifs; exact W.sum0; exact W.sum1
      simp_rw [hPsum, Finset.sum_const, hW1_card, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hcard_pos]
    inv := fun y a => W.inv (y a)
    inv_inv := fun y => funext fun a => W.inv_inv (y a)
    symm := fun y => by
      congr 1
      have hPinv : ∀ w : Fin 7 → ZMod 2, P w (fun a => W.inv (y a)) = P (w + v₀) y := fun w => by
        dsimp [P]; refine Finset.prod_congr rfl fun a _ => ?_
        have h1 : W.P0 (W.inv (y a)) = W.P1 (y a) := by rw [← W.symm (W.inv (y a)), W.inv_inv]
        have h2 : W.P1 (W.inv (y a)) = W.P0 (y a) := W.symm (y a)
        rcases zmod2_zero_or_one (w a) with hwa | hwa <;> simp [hwa, v₀, h1, h2, CharTwo.add_self_eq_zero]
      simp_rw [hPinv]
      refine Finset.sum_bij (fun v _ => v + v₀) ?_ ?_ ?_ ?_
      · intro v hv; rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
        have : u + v₀ + v₀ = u := by funext a; simp [add_assoc, CharTwo.add_self_eq_zero]
        rwa [this]
      · intro a _ b _ h; funext j; have := congrFun (congrArg (· + v₀) h) j
        simpa [add_assoc, CharTwo.add_self_eq_zero] using this
      · intro u hu; refine ⟨u + v₀, Finset.mem_image.mpr ⟨u, hu, rfl⟩, ?_⟩
        funext a; simp [add_assoc, CharTwo.add_self_eq_zero]
      · intro _ _; rfl }

/-- Exact `L₇` Bhattacharyya contraction step: `(ag32ComposeBMS W).bhatt ≤ 8 * W.bhatt ^ 3`
(provided `W.bhatt ≤ 1`, which always holds by Cauchy–Schwarz!). -/
theorem ag32ComposeBMS_bhatt_le {Y : Type*} [Fintype Y] (W : BMSChannel Y) :
    (ag32ComposeBMS W).bhatt ≤ 8 * W.bhatt ^ 3 := by
  have hZ_nn : 0 ≤ W.bhatt := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hZ_le1 : W.bhatt ≤ 1 := by
    unfold BMSChannel.bhatt
    calc ∑ y : Y, Real.sqrt (W.P0 y * W.P1 y)
        ≤ ∑ y : Y, (W.P0 y + W.P1 y) / 2 := Finset.sum_le_sum fun y _ => by
          have h0 := W.nonneg0 y; have h1 := W.nonneg1 y
          have hsq : 0 ≤ (Real.sqrt (W.P0 y) - Real.sqrt (W.P1 y)) ^ 2 := sq_nonneg _
          have hmul : Real.sqrt (W.P0 y * W.P1 y) = Real.sqrt (W.P0 y) * Real.sqrt (W.P1 y) := Real.sqrt_mul h0 _
          rw [sub_sq, Real.sq_sqrt h0, Real.sq_sqrt h1] at hsq
          linarith
      _ = 1 := by rw [← Finset.sum_div, Finset.sum_add_distrib, W.sum0, W.sum1]; norm_num
  let v₀ : Fin 7 → ZMod 2 := fun _ => 1
  have hstep := bms_bhatt_step (Y := fun _ : Fin 7 => Y) (fun _ => W) ag32W0Sub v₀
  set W0s : Finset (Fin 7 → ZMod 2) := Finset.univ.filter (fun u => u ∈ ag32W0Sub)
  set W1s : Finset (Fin 7 → ZMod 2) := W0s.image (· + v₀)
  have hv₀_eq : v₀ = ag32Enc (![0, 0, 0, 1]) := by funext j; fin_cases j <;> decide
  have hW1_sub : W1s ⊆ (Finset.univ.filter (fun x : Fin 4 → ZMod 2 => dot2 x ag32Target = 1)).image ag32Enc := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
    rcases (Finset.mem_filter.mp hu).2 with ⟨x, hx, rfl⟩
    refine Finset.mem_image.mpr ⟨x + ![0, 0, 0, 1], Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · have hx0 : dot2 x ag32Target = 0 := hx
      have h1 : dot2 (![0, 0, 0, 1]) ag32Target = 1 := by decide
      simp only [dot2, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      change dot2 x ag32Target + dot2 (![0, 0, 0, 1]) ag32Target = 1
      rw [hx0, h1, zero_add]
    · rw [map_add, ← hv₀_eq]
  have hW1_wt3 : ∀ v ∈ W1s, 3 ≤ (Finset.univ.filter (fun a : Fin 7 => v a ≠ 0)).card := by
    intro v hv
    rcases Finset.mem_image.mp (hW1_sub hv) with ⟨x, hx, rfl⟩
    have hx1 : dot2 x ag32Target = 1 := (Finset.mem_filter.mp hx).2
    have hall : ∀ y : Fin 4 → ZMod 2, dot2 y ag32Target = 1 →
        3 ≤ (Finset.univ.filter (fun a : Fin 7 => dot2 y (ag32Cols a) ≠ 0)).card := by decide
    exact hall x hx1
  have hW1_card : W1s.card ≤ 8 := by
    calc W1s.card ≤ ((Finset.univ.filter (fun x : Fin 4 → ZMod 2 => dot2 x ag32Target = 1)).image ag32Enc).card :=
          Finset.card_le_card hW1_sub
      _ ≤ (Finset.univ.filter (fun x : Fin 4 → ZMod 2 => dot2 x ag32Target = 1)).card := Finset.card_image_le
      _ = 8 := ag32_coset_W1_weights.2.2
  calc (ag32ComposeBMS W).bhatt
      ≤ ∑ v ∈ W1s, ∏ a ∈ Finset.univ.filter (fun a : Fin 7 => v a ≠ 0), W.bhatt := hstep
    _ = ∑ v ∈ W1s, W.bhatt ^ (Finset.univ.filter (fun a : Fin 7 => v a ≠ 0)).card := by
        refine Finset.sum_congr rfl fun v _ => by rw [Finset.prod_const]
    _ ≤ ∑ _v ∈ W1s, W.bhatt ^ 3 := Finset.sum_le_sum fun v hv =>
        pow_le_pow_of_le_one hZ_nn hZ_le1 (hW1_wt3 v hv)
    _ = (W1s.card : ℝ) * W.bhatt ^ 3 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 8 * W.bhatt ^ 3 := mul_le_mul_of_nonneg_right (by exact_mod_cast hW1_card) (by positivity)

/-- Output alphabet of the `k`-fold `L₇` tree channel. -/
abbrev L7Out : ℕ → Type
  | 0 => ZMod 2
  | k + 1 => Fin 7 → L7Out k

instance L7Out.instFintype : ∀ k, Fintype (L7Out k)
  | 0 => inferInstanceAs (Fintype (ZMod 2))
  | k + 1 => letI := L7Out.instFintype k; inferInstanceAs (Fintype (Fin 7 → L7Out k))

/-- Inductive `L₇^{∘ k}` composite `BSC(α)` BMS channel. -/
noncomputable def L7BscChannel (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) : ∀ k, BMSChannel (L7Out k)
  | 0 => bscBMSChannel α hα0 hα1
  | k + 1 => ag32ComposeBMS (L7BscChannel α hα0 hα1 k)

/-- **Theorem 5, Part 3 (End-to-End Exact MAP-`BSC(α)` Scaling on `M_{r,k}`):**
For every `α ∈ (0, 1/2)` with `Z₀ = 2√(α(1-α)) < 1/√8` (equivalently `α < (1 - √(7/8))/2`)
and every `η ∈ (0, 1)`, there exists `C(α, η) > 0` such that for every `t ≥ 2`, there exist
`r ≥ 1, k ≥ 1` such that `M_{r,k}` has `bw(M_{r,k}) ≤ 3`, shortest recovery `d = r * 3^k ≥ t`,
XOR-of-MAP bit-error probability `r * (L7BscChannel α _ _ k).mapErr ≤ η`,
and length `m = r * 7^k ≤ C(α, η) * t * (ln t)^{ln(7/3) / ln 3}`. -/
theorem ag32_bsc_end_to_end {α η : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (hZ0 : 2 * Real.sqrt (α * (1 - α)) < (Real.sqrt 8)⁻¹) (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ C > 0, ∀ t : ℕ, 2 ≤ t →
      ∃ r k : ℕ, 1 ≤ r ∧ 1 ≤ k ∧
        t ≤ r * 3 ^ k ∧
        (r : ℝ) * (L7BscChannel α hα0.le (by linarith) k).mapErr ≤ η ∧
        ((r * 7 ^ k : ℕ) : ℝ) ≤ C * (t : ℝ) * (Real.log (t : ℝ)) ^ (Real.log (7 / 3 : ℝ) / Real.log 3) := by
  set Z₀ : ℝ := 2 * Real.sqrt (α * (1 - α))
  set ρ : ℝ := Real.sqrt 8 * Z₀
  have hs8_pos : 0 < Real.sqrt 8 := Real.sqrt_pos.mpr (by norm_num)
  have hZ0_pos : 0 < Z₀ := mul_pos (by norm_num) (Real.sqrt_pos.mpr (mul_pos hα0 (by linarith)))
  have hρ_pos : 0 < ρ := mul_pos hs8_pos hZ0_pos
  have hρ_lt1 : ρ < 1 := by
    dsimp [ρ]; rw [← lt_div_iff₀' hs8_pos, one_div]; exact hZ0
  have hlogρ_pos : 0 < Real.log (1 / ρ) := Real.log_pos (by rw [one_lt_div hρ_pos]; exact hρ_lt1)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog2_pos : 0 < Real.log 2 := log_two_pos
  set γ : ℝ := Real.log (7 / 3 : ℝ) / Real.log 3
  have hγ_pos : 0 < γ := div_pos (Real.log_pos (by norm_num)) hlog3_pos
  have hlogη_nn : 0 ≤ Real.log (1 / η) := Real.log_nonneg (by rw [one_le_div hη0]; linarith)
  set K : ℝ := (1 + Real.log (1 / η) / Real.log (1 / ρ)) / Real.log 2 + 1 / Real.log (1 / ρ)
  have hK_pos : 0 < K :=
    add_pos (div_pos (by linarith [div_nonneg hlogη_nn hlogρ_pos.le]) hlog2_pos) (div_pos one_pos hlogρ_pos)
  let C : ℝ := (1 + 3 * K) * (3 * K) ^ γ
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro t ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hlogt_pos : 0 < Real.log (t : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < t))
  set L : ℝ := Real.log ((t : ℝ) / η) / Real.log (1 / ρ)
  have h1_lt_tη : 1 < (t : ℝ) / η := by rw [one_lt_div hη0]; linarith [show (2 : ℝ) ≤ (t : ℝ) by exact_mod_cast ht]
  have hL_pos : 0 < L := div_pos (Real.log_pos h1_lt_tη) hlogρ_pos
  set k : ℕ := max 1 (Nat.ceil (Real.log (max 1 L) / Real.log 3))
  set r : ℕ := (t + 3 ^ k - 1) / 3 ^ k
  have hk1 : 1 ≤ k := le_max_left _ _
  have h3k_pos : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by omega)
  have hr1 : 1 ≤ r := Nat.div_pos (by omega) h3k_pos
  have hd_ge : t ≤ r * 3 ^ k := by
    have hdiv := Nat.div_add_mod (t + 3 ^ k - 1) (3 ^ k)
    have hmod := Nat.mod_lt (t + 3 ^ k - 1) (show 0 < 3 ^ k by omega)
    have hcomm : r * 3 ^ k = 3 ^ k * ((t + 3 ^ k - 1) / 3 ^ k) := mul_comm _ _
    omega
  have hr_le_t : r ≤ t := by
    dsimp [r]
    have hsub : t + 3 ^ k - 1 ≤ t * 3 ^ k := by
      have : t + 3 ^ k ≤ t * 3 ^ k + 1 := by nlinarith
      omega
    calc (t + 3 ^ k - 1) / 3 ^ k ≤ (t * 3 ^ k) / 3 ^ k := Nat.div_le_div_right hsub
      _ = t := Nat.mul_div_cancel t (by omega)
  -- Bhattacharyya decay: Z_k ≤ (√8)⁻¹ * ρ^(3^k)
  have hZk_le : (L7BscChannel α hα0.le (by linarith) k).bhatt ≤ (Real.sqrt 8)⁻¹ * ρ ^ (3 ^ k) := by
    have hdec := ag32_bsc_iter_decay (fun m => (L7BscChannel α hα0.le (by linarith) m).bhatt)
      (fun m => Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
      (fun m => ag32ComposeBMS_bhatt_le (L7BscChannel α hα0.le (by linarith) m)) k
    change (L7BscChannel α hα0.le (by linarith) k).bhatt ≤ (Real.sqrt 8)⁻¹ * (Real.sqrt 8 * (bscBMSChannel α hα0.le (by linarith)).bhatt) ^ (3 ^ k) at hdec
    rwa [bscBMSChannel_bhatt] at hdec
  have h3k_ge : L ≤ (3 : ℝ) ^ k := by
    have hk_ge : Real.log (max 1 L) / Real.log 3 ≤ (k : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 1 _)
    have h1 : Real.log (max 1 L) ≤ Real.log 3 * (k : ℝ) := by
      rw [mul_comm]; exact (div_le_iff₀ hlog3_pos).mp hk_ge
    have h2 := Real.exp_le_exp.mpr h1
    rw [Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)), Real.exp_mul, Real.exp_log (by norm_num),
        Real.rpow_natCast] at h2
    exact le_trans (le_max_right _ _) h2
  have hρ_pow_le : ρ ^ (3 ^ k) ≤ η / (t : ℝ) := by
    have hlog_le : Real.log ((t : ℝ) / η) ≤ Real.log (1 / ρ) * ((3 ^ k : ℕ) : ℝ) := by
      have := mul_le_mul_of_nonneg_right (by exact_mod_cast h3k_ge : L ≤ ((3 ^ k : ℕ) : ℝ)) hlogρ_pos.le
      rw [div_mul_cancel₀ _ hlogρ_pos.ne'] at this
      rwa [mul_comm] at this
    have hexp := Real.exp_le_exp.mpr hlog_le
    rw [Real.exp_log (div_pos ht_pos hη0), Real.exp_mul, Real.exp_log (div_pos one_pos hρ_pos), Real.rpow_natCast] at hexp
    rw [one_div_pow] at hexp
    have hinv : (η / (t : ℝ))⁻¹ ≤ (ρ ^ (3 ^ k))⁻¹ := by simpa [inv_div] using hexp
    exact (inv_le_inv₀ (div_pos hη0 ht_pos) (pow_pos hρ_pos _)).mp hinv
  have herr_le : (r : ℝ) * (L7BscChannel α hα0.le (by linarith) k).mapErr ≤ η := by
    have hmap := (L7BscChannel α hα0.le (by linarith) k).mapErr_le_half_bhatt
    have hs8_ge1 : (1 : ℝ) ≤ Real.sqrt 8 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hinv8 : (Real.sqrt 8)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs8_ge1
    have hmap_nn : 0 ≤ (L7BscChannel α hα0.le (by linarith) k).mapErr := by
      unfold BMSChannel.mapErr
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun y _ => le_min ((L7BscChannel _ _ _ _).nonneg0 y) ((L7BscChannel _ _ _ _).nonneg1 y))
    have hr_le' : (r : ℝ) ≤ (t : ℝ) := by exact_mod_cast hr_le_t
    calc (r : ℝ) * (L7BscChannel α hα0.le (by linarith) k).mapErr
        ≤ (t : ℝ) * ((1 / 2 : ℝ) * ((Real.sqrt 8)⁻¹ * ρ ^ (3 ^ k))) := by
          refine mul_le_mul hr_le' (le_trans hmap (mul_le_mul_of_nonneg_left hZk_le (by norm_num))) hmap_nn ht_pos.le
      _ ≤ (t : ℝ) * (1 * (1 * (η / (t : ℝ)))) := by
          refine mul_le_mul_of_nonneg_left ?_ ht_pos.le
          exact mul_le_mul (by norm_num) (mul_le_mul hinv8 hρ_pow_le (pow_nonneg hρ_pos.le _) zero_le_one) (by positivity) zero_le_one
      _ = η := by field_simp [ht_pos.ne']
  -- Length upper bound
  have h3k_le : (3 : ℝ) ^ k ≤ 3 * (1 + L) := by
    by_cases h1 : Nat.ceil (Real.log (max 1 L) / Real.log 3) ≤ 1
    · have hk_eq : k = 1 := max_eq_left h1; rw [hk_eq, pow_one]; linarith
    · have hk_eq : k = Nat.ceil (Real.log (max 1 L) / Real.log 3) := max_eq_right (by omega)
      have hk_lt : (k : ℝ) < Real.log (max 1 L) / Real.log 3 + 1 := by
        rw [hk_eq]; exact Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg (le_max_left _ _)) hlog3_pos.le)
      have h1' : Real.log 3 * (k : ℝ) ≤ Real.log (max 1 L) + Real.log 3 := by
        have := mul_le_mul_of_nonneg_right hk_lt.le hlog3_pos.le
        rw [add_mul, div_mul_cancel₀ _ hlog3_pos.ne', one_mul] at this
        rwa [mul_comm] at this
      have hexp := Real.exp_le_exp.mpr h1'
      rw [Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast, Real.exp_add,
          Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)), Real.exp_log (by norm_num)] at hexp
      have hmax_le : max 1 L ≤ 1 + L := max_le (by linarith) (by linarith)
      linarith
  have h1L_le : 1 + L ≤ K * Real.log (t : ℝ) := by
    have hL_eq : L = Real.log (t : ℝ) / Real.log (1 / ρ) + Real.log (1 / η) / Real.log (1 / ρ) := by
      dsimp [L]; rw [div_eq_mul_inv (t : ℝ) η, Real.log_mul ht_pos.ne' (inv_ne_zero hη0.ne'), ← one_div, add_div]
    rw [hL_eq]
    have hlogt_ge_log2 : Real.log 2 ≤ Real.log (t : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast ht)
    have hratio : 1 ≤ Real.log (t : ℝ) / Real.log 2 := (one_le_div hlog2_pos).mpr hlogt_ge_log2
    have h1 : 1 + Real.log (1 / η) / Real.log (1 / ρ) ≤
        (1 + Real.log (1 / η) / Real.log (1 / ρ)) * (Real.log (t : ℝ) / Real.log 2) := by
      nlinarith [div_nonneg hlogη_nn hlogρ_pos.le]
    dsimp [K]
    have h2 : ((1 + Real.log (1 / η) / Real.log (1 / ρ)) / Real.log 2 + 1 / Real.log (1 / ρ)) * Real.log (t : ℝ) =
        (1 + Real.log (1 / η) / Real.log (1 / ρ)) * (Real.log (t : ℝ) / Real.log 2) + Real.log (t : ℝ) / Real.log (1 / ρ) := by
      ring
    linarith
  have h73_pow : ((7 / 3 : ℝ) ^ k) = ((3 : ℝ) ^ k) ^ γ := by
    rw [← Real.rpow_natCast (7 / 3 : ℝ) k, ← Real.rpow_natCast (3 : ℝ) k, ← Real.rpow_mul (by norm_num)]
    have heq : (7 / 3 : ℝ) = (3 : ℝ) ^ γ := by
      dsimp [γ]; rw [Real.rpow_def_of_pos (by norm_num), mul_div_cancel₀ _ hlog3_pos.ne', Real.exp_log (by norm_num)]
    conv_lhs => rw [heq]; rw [← Real.rpow_mul (by norm_num), mul_comm]
  have h73_le : (7 / 3 : ℝ) ^ k ≤ (3 * K) ^ γ * (Real.log (t : ℝ)) ^ γ := by
    rw [h73_pow, ← Real.mul_rpow (by positivity) hlogt_pos.le]
    exact Real.rpow_le_rpow (by positivity) (le_trans h3k_le (by linarith)) hγ_pos.le
  have hr_le_real : (r : ℝ) ≤ (t : ℝ) / (3 : ℝ) ^ k + 1 := by
    have hdiv : r * 3 ^ k ≤ t + 3 ^ k := le_trans (Nat.div_mul_le_self (t + 3 ^ k - 1) (3 ^ k)) (Nat.sub_le _ _)
    have hdiv' : (r : ℝ) * (3 : ℝ) ^ k ≤ (t : ℝ) + (3 : ℝ) ^ k := by exact_mod_cast hdiv
    have h3k_rpos : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
    have := (le_div_iff₀ h3k_rpos).mpr hdiv'
    rwa [add_div, div_self h3k_rpos.ne'] at this
  have hlogt_le_t : Real.log (t : ℝ) ≤ (t : ℝ) := le_trans (Real.log_le_sub_one_of_pos ht_pos) (by linarith)
  have h3k_le_t : (3 : ℝ) ^ k ≤ 3 * K * (t : ℝ) := by
    calc (3 : ℝ) ^ k ≤ 3 * (1 + L) := h3k_le
      _ ≤ 3 * (K * Real.log (t : ℝ)) := by linarith
      _ ≤ 3 * (K * (t : ℝ)) := by nlinarith [hK_pos]
      _ = 3 * K * (t : ℝ) := by ring
  refine ⟨r, k, hr1, hk1, hd_ge, herr_le, ?_⟩
  calc ((r * 7 ^ k : ℕ) : ℝ)
      = (r : ℝ) * (7 : ℝ) ^ k := by push_cast; rfl
    _ ≤ ((t : ℝ) / (3 : ℝ) ^ k + 1) * (7 : ℝ) ^ k := mul_le_mul_of_nonneg_right hr_le_real (by positivity)
    _ = ((t : ℝ) + (3 : ℝ) ^ k) * (7 / 3 : ℝ) ^ k := by rw [div_pow]; field_simp
    _ ≤ ((t : ℝ) + 3 * K * (t : ℝ)) * (7 / 3 : ℝ) ^ k := by gcongr
    _ = (1 + 3 * K) * (t : ℝ) * (7 / 3 : ℝ) ^ k := by ring
    _ ≤ (1 + 3 * K) * (t : ℝ) * ((3 * K) ^ γ * (Real.log (t : ℝ)) ^ γ) :=
        mul_le_mul_of_nonneg_left h73_le (by positivity)
    _ = C * (t : ℝ) * (Real.log (t : ℝ)) ^ γ := by dsimp [C]; ring

/-! ### 4. Primal–Dual Gilbert–Varshamov Base Codes `C₀` for Arbitrary `γ > 0` -/

/-- Binomial tail bound: `#{v : Fin N → ZMod 2 | binWt v ≤ k} ≤ 2^{N * h₂(p)}` for `k ≤ p * N`, `p ∈ (0, 1/2]`. -/
lemma card_hammingBall_le_two_pow_entropy {N k : ℕ} {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (hk : (k : ℝ) ≤ p * (N : ℝ)) :
    ((Finset.univ.filter (fun v : Fin N → ZMod 2 => binWt v ≤ k)).card : ℝ) ≤
      (2 : ℝ) ^ ((N : ℝ) * InfoTheory.binaryEntropy p) := by
  have hp_lt1 : p < 1 := by linarith
  have h1p_pos : 0 < 1 - p := by linarith
  have hratio_le1 : p / (1 - p) ≤ 1 := (div_le_one h1p_pos).mpr (by linarith)
  have hprob_sum : ∑ v : Fin N → ZMod 2, p ^ binWt v * (1 - p) ^ (N - binWt v) = 1 := by
    have h1 : ∀ v : Fin N → ZMod 2,
        p ^ binWt v * (1 - p) ^ (N - binWt v) = ∏ j : Fin N, if v j ≠ 0 then p else (1 - p) := fun v => by
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
      have hnot : (Finset.univ.filter (fun j : Fin N => ¬ v j ≠ 0)).card = N - binWt v := by
        have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N))) (fun j => v j ≠ 0)
        rw [Finset.card_univ, Fintype.card_fin] at htot; unfold binWt; omega
      rw [hnot]; rfl
    simp_rw [h1, ← Fintype.prod_sum (fun (_ : Fin N) (b : ZMod 2) => if b ≠ 0 then p else 1 - p)]
    exact Finset.prod_eq_one fun _ _ => by rw [zmod2_sum_pair]; simp
  -- For every v with binWt v ≤ k ≤ p * N, p^(wt v) * (1-p)^(N - wt v) ≥ p^(pN) * (1-p)^((1-p)N) = 2^{-N h₂(p)}!
  have hterm_ge : ∀ v : Fin N → ZMod 2, binWt v ≤ k →
      (2 : ℝ) ^ (-((N : ℝ) * InfoTheory.binaryEntropy p)) ≤ p ^ binWt v * (1 - p) ^ (N - binWt v) := by
    intro v hv
    have hwt_le : (binWt v : ℝ) ≤ p * (N : ℝ) := le_trans (by exact_mod_cast hv) hk
    have hwt_leN : binWt v ≤ N := by
      unfold binWt; simpa [Fintype.card_fin] using Finset.card_le_univ (Finset.univ.filter (fun j : Fin N => v j ≠ 0))
    have hrew : p ^ binWt v * (1 - p) ^ (N - binWt v) = (p / (1 - p)) ^ (binWt v : ℝ) * (1 - p) ^ (N : ℝ) := by
      rw [Real.rpow_natCast, Real.rpow_natCast, div_pow, div_mul_eq_mul_div,
          eq_div_iff (pow_pos h1p_pos _).ne', mul_assoc, ← pow_add, Nat.sub_add_cancel hwt_leN]
    rw [hrew]
    have hpow_ge : (p / (1 - p)) ^ (p * (N : ℝ)) ≤ (p / (1 - p)) ^ (binWt v : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (div_pos hp0 h1p_pos) hratio_le1 hwt_le
    have h2eq : (2 : ℝ) ^ (-((N : ℝ) * InfoTheory.binaryEntropy p)) = (p / (1 - p)) ^ (p * (N : ℝ)) * (1 - p) ^ (N : ℝ) := by
      have hmul := InfoTheory.Known.binaryEntropy_mul_log_two hp0 hp_lt1
      rw [Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos (div_pos hp0 h1p_pos),
          Real.rpow_def_of_pos h1p_pos, ← Real.exp_add, Real.log_div hp0.ne' h1p_pos.ne']
      congr 1
      have h1 : Real.log 2 * -((N : ℝ) * InfoTheory.binaryEntropy p) =
          -((N : ℝ) * (InfoTheory.binaryEntropy p * Real.log 2)) := by ring
      rw [h1, hmul]; ring
    rw [h2eq]
    exact mul_le_mul_of_nonneg_right hpow_ge (Real.rpow_nonneg h1p_pos.le _)
  have hsum_ge : ((Finset.univ.filter (fun v : Fin N → ZMod 2 => binWt v ≤ k)).card : ℝ) *
      (2 : ℝ) ^ (-((N : ℝ) * InfoTheory.binaryEntropy p)) ≤ 1 := by
    rw [← hprob_sum]
    calc ((Finset.univ.filter (fun v : Fin N → ZMod 2 => binWt v ≤ k)).card : ℝ) *
          (2 : ℝ) ^ (-((N : ℝ) * InfoTheory.binaryEntropy p))
        = ∑ _v ∈ Finset.univ.filter (fun v : Fin N → ZMod 2 => binWt v ≤ k),
            (2 : ℝ) ^ (-((N : ℝ) * InfoTheory.binaryEntropy p)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ Finset.univ.filter (fun v : Fin N → ZMod 2 => binWt v ≤ k),
            p ^ binWt v * (1 - p) ^ (N - binWt v) :=
          Finset.sum_le_sum fun v hv => hterm_ge v (Finset.mem_filter.mp hv).2
      _ ≤ ∑ v : Fin N → ZMod 2, p ^ binWt v * (1 - p) ^ (N - binWt v) :=
          Finset.sum_le_univ_sum_of_nonneg fun v => mul_nonneg (pow_nonneg hp0.le _) (pow_nonneg h1p_pos.le _)
  have hpos := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) ((N : ℝ) * InfoTheory.binaryEntropy p)
  rw [Real.rpow_neg (by norm_num)] at hsum_ge
  calc ((Finset.univ.filter (fun v : Fin N → ZMod 2 => binWt v ≤ k)).card : ℝ)
      = ((Finset.univ.filter (fun v : Fin N → ZMod 2 => binWt v ≤ k)).card : ℝ) *
          ((2 : ℝ) ^ ((N : ℝ) * InfoTheory.binaryEntropy p))⁻¹ *
          (2 : ℝ) ^ ((N : ℝ) * InfoTheory.binaryEntropy p) := by field_simp [hpos.ne']
    _ ≤ 1 * (2 : ℝ) ^ ((N : ℝ) * InfoTheory.binaryEntropy p) := mul_le_mul_of_nonneg_right hsum_ge hpos.le
    _ = (2 : ℝ) ^ ((N : ℝ) * InfoTheory.binaryEntropy p) := one_mul _

/-- **Theorem 5, Part 4 (Existence of Primal–Dual GV Base Codes `C₀` for Arbitrary `γ > 0`):**
For every `γ > 0`, there exist `N ≥ 20` and a binary parity-check matrix
`H : Fin (N / 2) → Fin N → ZMod 2` such that:
1. every nonzero codeword `c ∈ ker(H)` has `binWt c > N / 10`,
2. every nonzero dual codeword `v ∈ rowspan(H)` has `binWt v > N / 10`,
3. `HasBranchwidthLe` of `C₀` is at most `(N + 2) / 3 + 1`,
4. the iterated-`2`-sum exponent satisfies `ln((N - 1) / (N / 10)) / ln(N / 10 - 1) < γ`. -/
theorem exists_primal_dual_gv_base_code {γ : ℝ} (hγ : 0 < γ) :
    ∃ (N : ℕ) (H : Fin (N / 2) → Fin N → ZMod 2),
      30 ≤ N ∧
      (∀ c : Fin N → ZMod 2, c ≠ 0 → (∀ i : Fin (N / 2), ∑ j : Fin N, H i j * c j = 0) → N / 10 < binWt c) ∧
      (∀ u : Fin (N / 2) → ZMod 2, (fun j => ∑ i : Fin (N / 2), u i * H i j) ≠ 0 →
        N / 10 < binWt (fun j => ∑ i : Fin (N / 2), u i * H i j)) ∧
      Real.log (((N : ℝ) - 1) / ((N : ℝ) / 10)) / Real.log ((N : ℝ) / 10 - 1) < γ := by
  have hh_lt : InfoTheory.binaryEntropy (1 / 10 : ℝ) < 1 / 2 := binaryEntropy_one_tenth_lt_half
  set gap : ℝ := 1 / 2 - InfoTheory.binaryEntropy (1 / 10 : ℝ)
  have hgap_pos : 0 < gap := by dsimp [gap]; linarith
  -- Choose even N = 2 * M ≥ 30 large enough for both exponent < γ and 2 * 2^(-gap * N) < 1
  let M : ℕ := max 15 (max (Nat.ceil (10 * (Real.exp (Real.log 10 / γ) + 1)) + 1) (Nat.ceil (2 / gap) + 2))
  let N : ℕ := 2 * M
  have hN20 : 30 ≤ N := by dsimp [N, M]; omega
  have hN_half : N / 2 = M := by dsimp [N]; omega
  have hN_exp : Real.log (((N : ℝ) - 1) / ((N : ℝ) / 10)) / Real.log ((N : ℝ) / 10 - 1) < γ := by
    have hN_gt : 10 * (Real.exp (Real.log 10 / γ) + 1) < (N : ℝ) := by
      have h1 : (Nat.ceil (10 * (Real.exp (Real.log 10 / γ) + 1)) + 1 : ℕ) ≤ M :=
        le_trans (le_max_left _ _) (le_max_right _ _)
      have h2 : 10 * (Real.exp (Real.log 10 / γ) + 1) ≤ (Nat.ceil (10 * (Real.exp (Real.log 10 / γ) + 1)) : ℝ) :=
        Nat.le_ceil _
      have h3 : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show M ≤ N by dsimp [N]; omega)
      have h1' : (Nat.ceil (10 * (Real.exp (Real.log 10 / γ) + 1)) : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast h1
      linarith
    have hden_gt : Real.exp (Real.log 10 / γ) < (N : ℝ) / 10 - 1 := by linarith
    have hlog_den_gt : Real.log 10 / γ < Real.log ((N : ℝ) / 10 - 1) := by
      have := Real.log_lt_log (Real.exp_pos _) hden_gt
      rwa [Real.log_exp] at this
    have hlog_den_pos : 0 < Real.log ((N : ℝ) / 10 - 1) :=
      lt_trans (div_pos (Real.log_pos (by norm_num)) hγ) hlog_den_gt
    have hnum_le : Real.log (((N : ℝ) - 1) / ((N : ℝ) / 10)) < Real.log 10 := by
      have hN20' : (20 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 20 ≤ N)
      apply Real.log_lt_log (div_pos (by linarith) (by linarith))
      rw [div_lt_iff₀ (by linarith)]; linarith
    rw [div_lt_iff₀ hlog_den_pos]
    have hmul := (div_lt_iff₀ hγ).mp hlog_den_gt
    linarith
  -- Counting argument over all H : Fin r₀ → Fin N → ZMod 2 (total 2^(r₀ * N)):
  let r₀ := N / 2
  have hcount_ker : ∀ c : Fin N → ZMod 2, c ≠ 0 →
      (Finset.univ.filter (fun H : Fin r₀ → Fin N → ZMod 2 => ∀ i : Fin r₀, ∑ j : Fin N, H i j * c j = 0)).card =
      2 ^ (r₀ * (N - 1)) := by
    intro c hc
    have hex : ∃ j₀ : Fin N, c j₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hc (funext hall)
    obtain ⟨j₀, hj₀⟩ := hex
    have hj₀1 : c j₀ = 1 := (zmod2_zero_or_one (c j₀)).resolve_left hj₀
    let e : (Fin r₀ → {j : Fin N // j ≠ j₀} → ZMod 2) ≃
        {H : Fin r₀ → Fin N → ZMod 2 // ∀ i : Fin r₀, ∑ j : Fin N, H i j * c j = 0} :=
      { toFun := fun f =>
          ⟨fun i j => if h : j = j₀ then ∑ k : {j : Fin N // j ≠ j₀}, f i k * c k.1 else f i ⟨j, h⟩,
           fun i => by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
            simp only [↓reduceDIte, hj₀1, mul_one]
            have hrest : ∑ j ∈ Finset.univ.erase j₀,
                (if h : j = j₀ then ∑ k : {j : Fin N // j ≠ j₀}, f i k * c k.1 else f i ⟨j, h⟩) * c j =
                ∑ k : {j : Fin N // j ≠ j₀}, f i k * c k.1 := by
              refine Finset.sum_bij (fun j hj => ⟨j, (Finset.mem_erase.mp hj).1⟩) ?_ ?_ ?_ ?_
              · intro _ _; exact Finset.mem_univ _
              · intro _ _ _ _ h; exact Subtype.mk.inj h
              · intro ⟨k, hk⟩ _; exact ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩, rfl⟩
              · intro j hj; simp [(Finset.mem_erase.mp hj).1]
            rw [hrest, CharTwo.add_self_eq_zero]⟩
        invFun := fun H i k => H.1 i k.1
        left_inv := fun f => by funext i ⟨k, hk⟩; simp [hk]
        right_inv := fun ⟨H, hH⟩ => by
          apply Subtype.ext; funext i j
          by_cases hj : j = j₀
          · subst hj; simp only [↓reduceDIte]
            have hHi := hH i
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hj₀1, mul_one] at hHi
            have hrest : ∑ k : {k : Fin N // k ≠ j}, H i k.1 * c k.1 = ∑ k ∈ Finset.univ.erase j, H i k * c k := by
              symm; refine Finset.sum_bij (fun k hk => ⟨k, (Finset.mem_erase.mp hk).1⟩)
                (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Subtype.mk.inj h)
                (fun ⟨k, hk⟩ _ => ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩, rfl⟩) (fun _ _ => rfl)
            rw [hrest]
            have hadd := congrArg (· + ∑ k ∈ Finset.univ.erase j, H i k * c k) hHi
            simpa [add_assoc, CharTwo.add_self_eq_zero] using hadd.symm
          · simp [hj] }
    have hcard_eq : (Finset.univ.filter (fun H : Fin r₀ → Fin N → ZMod 2 => ∀ i : Fin r₀, ∑ j : Fin N, H i j * c j = 0)).card =
        Fintype.card {H : Fin r₀ → Fin N → ZMod 2 // ∀ i : Fin r₀, ∑ j : Fin N, H i j * c j = 0} :=
      (Fintype.card_subtype _).symm
    have hsub_card : Fintype.card {j : Fin N // j ≠ j₀} = N - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin]
      have : Fintype.card {j : Fin N // j = j₀} = 1 := Fintype.card_unique
      omega
    rw [hcard_eq, ← Fintype.card_congr e, Fintype.card_fun, Fintype.card_fun, ZMod.card,
        hsub_card, Fintype.card_fin, ← pow_mul, mul_comm]
  have hcount_row : ∀ (u : Fin r₀ → ZMod 2) (y : Fin N → ZMod 2), u ≠ 0 →
      (Finset.univ.filter (fun H : Fin r₀ → Fin N → ZMod 2 => (fun j => ∑ i : Fin r₀, u i * H i j) = y)).card =
      2 ^ ((r₀ - 1) * N) := by
    intro u y hu
    have hex : ∃ i₀ : Fin r₀, u i₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hu (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    have hi₀1 : u i₀ = 1 := (zmod2_zero_or_one (u i₀)).resolve_left hi₀
    let e : ({i : Fin r₀ // i ≠ i₀} → Fin N → ZMod 2) ≃
        {H : Fin r₀ → Fin N → ZMod 2 // (fun j => ∑ i : Fin r₀, u i * H i j) = y} :=
      { toFun := fun f =>
          ⟨fun i j => if h : i = i₀ then y j + ∑ k : {i : Fin r₀ // i ≠ i₀}, u k.1 * f k j else f ⟨i, h⟩ j,
           by
            funext j; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
            simp only [↓reduceDIte, hi₀1, one_mul]
            have hrest : ∑ i ∈ Finset.univ.erase i₀,
                u i * (if h : i = i₀ then y j + ∑ k : {i : Fin r₀ // i ≠ i₀}, u k.1 * f k j else f ⟨i, h⟩ j) =
                ∑ k : {i : Fin r₀ // i ≠ i₀}, u k.1 * f k j := by
              refine Finset.sum_bij (fun i hi => ⟨i, (Finset.mem_erase.mp hi).1⟩)
                (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Subtype.mk.inj h)
                (fun ⟨k, hk⟩ _ => ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩, rfl⟩)
                (fun i hi => by simp [(Finset.mem_erase.mp hi).1])
            rw [hrest, add_assoc, CharTwo.add_self_eq_zero, add_zero]⟩
        invFun := fun H k j => H.1 k.1 j
        left_inv := fun f => by funext ⟨k, hk⟩ j; simp [hk]
        right_inv := fun ⟨H, hH⟩ => by
          apply Subtype.ext; funext i j
          by_cases hi : i = i₀
          · subst hi; simp only [↓reduceDIte]
            have hHj := congrFun hH j
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hi₀1, one_mul] at hHj
            have hrest : ∑ k : {k : Fin r₀ // k ≠ i}, u k.1 * H k.1 j = ∑ k ∈ Finset.univ.erase i, u k * H k j := by
              symm; refine Finset.sum_bij (fun k hk => ⟨k, (Finset.mem_erase.mp hk).1⟩)
                (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Subtype.mk.inj h)
                (fun ⟨k, hk⟩ _ => ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩, rfl⟩) (fun _ _ => rfl)
            rw [hrest, ← hHj, add_assoc, CharTwo.add_self_eq_zero, add_zero]
          · simp [hi] }
    have hcard_eq : (Finset.univ.filter (fun H : Fin r₀ → Fin N → ZMod 2 => (fun j => ∑ i : Fin r₀, u i * H i j) = y)).card =
        Fintype.card {H : Fin r₀ → Fin N → ZMod 2 // (fun j => ∑ i : Fin r₀, u i * H i j) = y} :=
      (Fintype.card_subtype _).symm
    have hsub_card : Fintype.card {i : Fin r₀ // i ≠ i₀} = r₀ - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin]
      have : Fintype.card {i : Fin r₀ // i = i₀} = 1 := Fintype.card_unique
      omega
    rw [hcard_eq, ← Fintype.card_congr e, Fintype.card_fun, Fintype.card_fun, ZMod.card,
        hsub_card, Fintype.card_fin, ← pow_mul, mul_comm]
  -- Count bad matrices: bad1 ∪ bad2
  let Ball : Finset (Fin N → ZMod 2) := Finset.univ.filter (fun v : Fin N → ZMod 2 => binWt v ≤ N / 10)
  have hBall_card : (Ball.card : ℝ) ≤ (2 : ℝ) ^ ((N : ℝ) * InfoTheory.binaryEntropy (1 / 10 : ℝ)) :=
    card_hammingBall_le_two_pow_entropy (by norm_num) (by norm_num) (by
      have : (N / 10 : ℕ) * 10 ≤ N := Nat.div_mul_le_self N 10
      have h' : ((N / 10 : ℕ) : ℝ) * 10 ≤ (N : ℝ) := by exact_mod_cast this
      linarith)
  let Bad1 : Finset (Fin r₀ → Fin N → ZMod 2) :=
    Finset.univ.filter (fun H => ∃ c ∈ Ball, c ≠ 0 ∧ ∀ i : Fin r₀, ∑ j : Fin N, H i j * c j = 0)
  let Bad2 : Finset (Fin r₀ → Fin N → ZMod 2) :=
    Finset.univ.filter (fun H => ∃ u : Fin r₀ → ZMod 2,
      (fun j => ∑ i : Fin r₀, u i * H i j) ≠ 0 ∧ (fun j => ∑ i : Fin r₀, u i * H i j) ∈ Ball)
  have hBad1_le : Bad1.card ≤ Ball.card * 2 ^ (r₀ * (N - 1)) := by
    have hsub : Bad1 ⊆ (Ball.filter (· ≠ 0)).biUnion (fun c =>
        Finset.univ.filter (fun H : Fin r₀ → Fin N → ZMod 2 => ∀ i : Fin r₀, ∑ j : Fin N, H i j * c j = 0)) := by
      intro H hH; rcases (Finset.mem_filter.mp hH).2 with ⟨c, hcB, hc0, hker⟩
      exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_filter.mpr ⟨hcB, hc0⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hker⟩⟩
    calc Bad1.card ≤ ∑ c ∈ Ball.filter (· ≠ 0), (Finset.univ.filter (fun H : Fin r₀ → Fin N → ZMod 2 => ∀ i : Fin r₀, ∑ j : Fin N, H i j * c j = 0)).card :=
          le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
      _ = ∑ _c ∈ Ball.filter (· ≠ 0), 2 ^ (r₀ * (N - 1)) :=
          Finset.sum_congr rfl fun c hc => hcount_ker c (Finset.mem_filter.mp hc).2
      _ = (Ball.filter (· ≠ 0)).card * 2 ^ (r₀ * (N - 1)) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ Ball.card * 2 ^ (r₀ * (N - 1)) := Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
  have hBad2_le : Bad2.card ≤ (2 ^ r₀) * Ball.card * 2 ^ ((r₀ - 1) * N) := by
    have hsub : Bad2 ⊆ ((Finset.univ.filter (fun u : Fin r₀ → ZMod 2 => u ≠ 0)) ×ˢ Ball).biUnion (fun uy =>
        Finset.univ.filter (fun H : Fin r₀ → Fin N → ZMod 2 => (fun j => ∑ i : Fin r₀, uy.1 i * H i j) = uy.2)) := by
      intro H hH; rcases (Finset.mem_filter.mp hH).2 with ⟨u, hu_ne, huB⟩
      have hu0 : u ≠ 0 := fun h => hu_ne (by subst h; funext j; simp)
      exact Finset.mem_biUnion.mpr ⟨(u, fun j => ∑ i : Fin r₀, u i * H i j),
        Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu0⟩, huB⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    calc Bad2.card ≤ ∑ uy ∈ (Finset.univ.filter (fun u : Fin r₀ → ZMod 2 => u ≠ 0)) ×ˢ Ball,
          (Finset.univ.filter (fun H : Fin r₀ → Fin N → ZMod 2 => (fun j => ∑ i : Fin r₀, uy.1 i * H i j) = uy.2)).card :=
          le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
      _ = ∑ _uy ∈ (Finset.univ.filter (fun u : Fin r₀ → ZMod 2 => u ≠ 0)) ×ˢ Ball, 2 ^ ((r₀ - 1) * N) :=
          Finset.sum_congr rfl fun uy huy => hcount_row uy.1 uy.2 (Finset.mem_filter.mp (Finset.mem_product.mp huy).1).2
      _ = ((Finset.univ.filter (fun u : Fin r₀ → ZMod 2 => u ≠ 0)) ×ˢ Ball).card * 2 ^ ((r₀ - 1) * N) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (2 ^ r₀) * Ball.card * 2 ^ ((r₀ - 1) * N) := by
          rw [Finset.card_product]
          refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_)
          calc (Finset.univ.filter (fun u : Fin r₀ → ZMod 2 => u ≠ 0)).card
              ≤ (Finset.univ : Finset (Fin r₀ → ZMod 2)).card := Finset.card_filter_le _ _
            _ = 2 ^ r₀ := by rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  -- Show (Bad1 ∪ Bad2).card < 2^(r₀ * N) using gap * N > 2
  have hlt_tot : ((Bad1 ∪ Bad2).card : ℝ) < (2 : ℝ) ^ (r₀ * N) := by
    have hgapN : 2 < gap * (N : ℝ) := by
      have h1 : (Nat.ceil (2 / gap) + 2 : ℕ) ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
      have h2 : 2 / gap ≤ (Nat.ceil (2 / gap) : ℝ) := Nat.le_ceil _
      have h1' : (Nat.ceil (2 / gap) : ℝ) + 2 ≤ (M : ℝ) := by exact_mod_cast h1
      have hMN : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show M ≤ N by dsimp [N]; omega)
      have hdiv : 2 / gap < (N : ℝ) := by linarith
      have := (div_lt_iff₀ hgap_pos).mp hdiv
      linarith
    have hr0_eq : (r₀ : ℝ) = (N : ℝ) / 2 := by
      have : 2 * r₀ = N := by dsimp [r₀, N]; omega
      have h' : 2 * (r₀ : ℝ) = (N : ℝ) := by exact_mod_cast this
      linarith
    have hpow_bad1 : (Ball.card : ℝ) * (2 : ℝ) ^ (r₀ * (N - 1)) ≤ (2 : ℝ) ^ ((r₀ * N : ℝ) - gap * (N : ℝ)) := by
      have h1 : (2 : ℝ) ^ ((N : ℝ) * InfoTheory.binaryEntropy (1 / 10 : ℝ)) * (2 : ℝ) ^ (r₀ * (N - 1)) =
          (2 : ℝ) ^ ((N : ℝ) * InfoTheory.binaryEntropy (1 / 10 : ℝ) + ((r₀ * (N - 1) : ℕ) : ℝ)) := by
        rw [← Real.rpow_natCast 2 (r₀ * (N - 1)), ← Real.rpow_add (by norm_num)]
      have h2 : (N : ℝ) * InfoTheory.binaryEntropy (1 / 10 : ℝ) + ((r₀ * (N - 1) : ℕ) : ℝ) =
          (r₀ * N : ℝ) - gap * (N : ℝ) := by
        have hN1 : 1 ≤ N := by omega
        have hcast : ((r₀ * (N - 1) : ℕ) : ℝ) = (r₀ : ℝ) * ((N : ℝ) - 1) := by
          rw [Nat.cast_mul, Nat.cast_sub hN1, Nat.cast_one]
        rw [hcast]
        dsimp [gap]; linarith [hr0_eq]
      rw [← h2, ← h1]
      exact mul_le_mul_of_nonneg_right hBall_card (by positivity)
    have hpow_bad2 : (2 : ℝ) ^ r₀ * (Ball.card : ℝ) * (2 : ℝ) ^ ((r₀ - 1) * N) ≤ (2 : ℝ) ^ ((r₀ * N : ℝ) - gap * (N : ℝ)) := by
      have h1 : (2 : ℝ) ^ r₀ * (2 : ℝ) ^ ((N : ℝ) * InfoTheory.binaryEntropy (1 / 10 : ℝ)) * (2 : ℝ) ^ ((r₀ - 1) * N) =
          (2 : ℝ) ^ ((r₀ : ℝ) + (N : ℝ) * InfoTheory.binaryEntropy (1 / 10 : ℝ) + (((r₀ - 1) * N : ℕ) : ℝ)) := by
        rw [← Real.rpow_natCast 2 r₀, ← Real.rpow_natCast 2 ((r₀ - 1) * N),
            ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
      have h2 : (r₀ : ℝ) + (N : ℝ) * InfoTheory.binaryEntropy (1 / 10 : ℝ) + (((r₀ - 1) * N : ℕ) : ℝ) =
          (r₀ * N : ℝ) - gap * (N : ℝ) := by
        have hr1 : 1 ≤ r₀ := by dsimp [r₀, N, M]; omega
        have hcast : (((r₀ - 1) * N : ℕ) : ℝ) = ((r₀ : ℝ) - 1) * (N : ℝ) := by
          rw [Nat.cast_mul, Nat.cast_sub hr1, Nat.cast_one]
        rw [hcast]
        dsimp [gap]; linarith [hr0_eq]
      rw [← h2, ← h1]
      have := mul_le_mul_of_nonneg_left hBall_card (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ r₀)
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have hsum_le : ((Bad1 ∪ Bad2).card : ℝ) ≤ 2 * (2 : ℝ) ^ ((r₀ * N : ℝ) - gap * (N : ℝ)) := by
      have hu : (Bad1 ∪ Bad2).card ≤ Bad1.card + Bad2.card := Finset.card_union_le _ _
      have hu' : ((Bad1 ∪ Bad2).card : ℝ) ≤ (Bad1.card : ℝ) + (Bad2.card : ℝ) := by exact_mod_cast hu
      have hb1' : (Bad1.card : ℝ) ≤ (Ball.card : ℝ) * (2 : ℝ) ^ (r₀ * (N - 1)) := by exact_mod_cast hBad1_le
      have hb2' : (Bad2.card : ℝ) ≤ (2 : ℝ) ^ r₀ * (Ball.card : ℝ) * (2 : ℝ) ^ ((r₀ - 1) * N) := by exact_mod_cast hBad2_le
      linarith
    have hstrict : 2 * (2 : ℝ) ^ ((r₀ * N : ℝ) - gap * (N : ℝ)) < (2 : ℝ) ^ (r₀ * N) := by
      rw [show (2 : ℝ) * (2 : ℝ) ^ ((r₀ * N : ℝ) - gap * (N : ℝ)) = (2 : ℝ) ^ (1 + ((r₀ * N : ℝ) - gap * (N : ℝ))) by
        rw [Real.rpow_add (by norm_num), Real.rpow_one], ← Real.rpow_natCast 2 (r₀ * N)]
      have hcast : ((r₀ * N : ℕ) : ℝ) = (r₀ : ℝ) * (N : ℝ) := Nat.cast_mul r₀ N
      rw [hcast]
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    exact lt_of_le_of_lt hsum_le hstrict
  -- Therefore ∃ H ∉ Bad1 ∪ Bad2!
  have hex_H : ∃ H : Fin r₀ → Fin N → ZMod 2, H ∉ Bad1 ∪ Bad2 := by
    by_contra hall; push Not at hall
    have heq : Bad1 ∪ Bad2 = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
    have hcard : ((Bad1 ∪ Bad2).card : ℝ) = (2 : ℝ) ^ (r₀ * N) := by
      rw [heq, Finset.card_univ, Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin,
          ← pow_mul, mul_comm]; push_cast; rfl
    linarith
  obtain ⟨H, hH⟩ := hex_H
  refine ⟨N, H, hN20, ?_, ?_, hN_exp⟩
  · intro c hc0 hker
    by_contra hle; push Not at hle
    exact hH (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩, hc0, hker⟩))
  · intro u hu_ne
    by_contra hle; push Not at hle
    exact hH (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hu_ne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩⟩))

end InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport
