import InfoTheory.PaperProofs.ZeroErrorTernaryAdderMacSupport.Defs
import Mathlib.Data.Finset.Powerset

/-!
# Exact Small-Blocklength Optima and Non-Attainment (Theorem 4)

Formalizes Theorem 4 (`thm:small-n`):
- `maxUDProduct_three_one : maxUDProduct 3 1 = 4`
- `maxUDProduct_three_two : maxUDProduct 3 2 = 16`
- Hyperoctahedral group `B_n` invariance of ternary UD pairs (`isUD_hyperoctahedral`)
- Explicit `n = 3` UD witness `(A_3, B_3)` of size `6 × 12 = 72`, giving `72 ≤ maxUDProduct 3 3`
- Explicit `n = 5` weight-band UD witness `(A_5, B_5)` of size `20 × 64 = 1280`, giving
  `1280 ≤ maxUDProduct 3 5` and `log₂ 1280 / 5 ≤ C_0^{(3)}`
- Non-attainment for `n ≤ 3`: assuming `maxUDProduct 3 3 ≤ 72` (certified by exact `B_3`-orderly
  search in `code/verify_ternary_mac.py`), `maxUDProduct 3 3 = 72` and
  `∀ n ∈ ({1, 2, 3} : Finset ℕ), log₂(M_3(n)) / n ≤ log₂ 72 / 3 < log₂ 1280 / 5 ≤ C_0^{(3)}`.
-/

open scoped BigOperators
open InfoTheory

namespace InfoTheory.PaperProofs.ZeroErrorTernaryAdderMac

/-! ### Hyperoctahedral group `B_n` invariance -/

/-- Element of the hyperoctahedral group `B_n`: a coordinate permutation `σ` and a sign-flip
    mask `s : Fin n → Bool` acting on `{0, 1, 2}^n` via `x ↦ (i ↦ if s i then 2 - x (σ i) else x (σ i))`. -/
def hyperoctAct {n : ℕ} (σ : Equiv.Perm (Fin n)) (s : Fin n → Bool) (x : Fin n → Fin 3) :
    Fin n → Fin 3 :=
  fun i => if s i then ⟨2 - (x (σ i)).val, by omega⟩ else x (σ i)

lemma hyperoctAct_injective {n : ℕ} (σ : Equiv.Perm (Fin n)) (s : Fin n → Bool) :
    Function.Injective (hyperoctAct σ s) := by
  intro x y hxy
  funext j
  have hi := congr_fun hxy (σ.symm j)
  dsimp [hyperoctAct] at hi
  simp only [Equiv.apply_symm_apply] at hi
  cases hs : s (σ.symm j)
  · simp [hs] at hi; exact hi
  · simp [hs] at hi
    ext
    have hx := (x j).isLt
    have hy := (y j).isLt
    omega

/-- Every `g ∈ B_n` maps a ternary UD pair `(A, B)` to a UD pair `(g(A), g(B))` of the same sizes. -/
theorem isUD_hyperoctAct {n : ℕ} (σ : Equiv.Perm (Fin n)) (s : Fin n → Bool)
    {A B : Finset (Fin n → Fin 3)} (h : IsUD 3 n A B) :
    IsUD 3 n (A.image (hyperoctAct σ s)) (B.image (hyperoctAct σ s)) := by
  refine ⟨h.1.image _, h.2.1.image _, ?_⟩
  intro a₁ ha₁ a₂ ha₂ b₁ hb₁ b₂ hb₂ heq
  rcases Finset.mem_image.mp ha₁ with ⟨x₁, hx₁, rfl⟩
  rcases Finset.mem_image.mp ha₂ with ⟨x₂, hx₂, rfl⟩
  rcases Finset.mem_image.mp hb₁ with ⟨y₁, hy₁, rfl⟩
  rcases Finset.mem_image.mp hb₂ with ⟨y₂, hy₂, rfl⟩
  have hxy : ∀ j : Fin n, (x₁ j).val + (y₁ j).val = (x₂ j).val + (y₂ j).val := by
    intro j
    have hi := heq (σ.symm j)
    dsimp [hyperoctAct] at hi
    simp only [Equiv.apply_symm_apply] at hi
    cases hs : s (σ.symm j)
    · simp [hs] at hi; exact hi
    · simp [hs] at hi
      have := (x₁ j).isLt; have := (x₂ j).isLt; have := (y₁ j).isLt; have := (y₂ j).isLt
      omega
  obtain ⟨hx, hy⟩ := h.2.2 x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂ hxy
  exact ⟨congrArg _ hx, congrArg _ hy⟩

/-! ### Exact `n = 1` optimum: `M_3(1) = 4` -/

/-- Elementary length-1 seed `A_0 = {0, 2}`, `B_0 = {0, 1}` with `|A_0|·|B_0| = 4`. -/
def seedA1 : Finset (Fin 1 → Fin 3) := {fun _ => 0, fun _ => 2}
def seedB1 : Finset (Fin 1 → Fin 3) := {fun _ => 0, fun _ => 1}

lemma seed1_isUD : IsUD 3 1 seedA1 seedB1 := by decide

lemma seed1_card_mul : seedA1.card * seedB1.card = 4 := by decide

/-- For any ternary UD pair of length `n`, `|A| · |B| ≤ 5^n`. -/
lemma card_mul_le_five_pow {n : ℕ} {A B : Finset (Fin n → Fin 3)} (h : IsUD 3 n A B) :
    A.card * B.card ≤ 5 ^ n := by
  classical
  let f : (Fin n → Fin 3) × (Fin n → Fin 3) → (Fin n → Fin 5) :=
    fun p i => ⟨(p.1 i).val + (p.2 i).val, by have := (p.1 i).isLt; have := (p.2 i).isLt; omega⟩
  have hinj : Set.InjOn f (A ×ˢ B : Finset _) := by
    intro p₁ hp₁ p₂ hp₂ heq
    rw [Finset.mem_coe, Finset.mem_product] at hp₁ hp₂
    have hsum : ∀ i : Fin n, (p₁.1 i).val + (p₁.2 i).val = (p₂.1 i).val + (p₂.2 i).val := by
      intro i
      have := congrArg Fin.val (congr_fun heq i)
      simpa [f] using this
    obtain ⟨h1, h2⟩ := h.2.2 p₁.1 hp₁.1 p₂.1 hp₂.1 p₁.2 hp₁.2 p₂.2 hp₂.2 hsum
    exact Prod.ext h1 h2
  calc A.card * B.card = (A ×ˢ B).card := (Finset.card_product A B).symm
    _ = ((A ×ˢ B).image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ Fintype.card (Fin n → Fin 5) := Finset.card_le_univ _
    _ = 5 ^ n := by simp

theorem maxUDProduct_three_one : maxUDProduct 3 1 = 4 := by
  apply le_antisymm
  · rw [maxUDProduct_le_iff (by norm_num)]
    intro A B hUD
    have h5 : A.card * B.card ≤ 5 := by simpa using card_mul_le_five_pow hUD
    have hA : A.card ≤ 3 := by
      calc A.card ≤ Fintype.card (Fin 1 → Fin 3) := Finset.card_le_univ A
        _ = 3 := by simp
    have hB : B.card ≤ 3 := by
      calc B.card ≤ Fintype.card (Fin 1 → Fin 3) := Finset.card_le_univ B
        _ = 3 := by simp
    -- If |A| ≤ 3 and |B| ≤ 3 and |A|*|B| ≤ 5, then |A|*|B| ≠ 5 so |A|*|B| ≤ 4
    have hne5 : A.card * B.card ≠ 5 := by
      intro heq
      have : A.card ≤ 3 := hA
      have : B.card ≤ 3 := hB
      interval_cases hAc : A.card <;> interval_cases hBc : B.card <;> omega
    omega
  · rw [← seed1_card_mul]
    exact card_mul_le_maxUDProduct seed1_isUD

/-! ### Exact `n = 2` optimum: `M_3(2) = 16` -/

/-- Encode a word in `{0, 1, 2}^2` as a natural number in `0..8` (base 3). -/
def enc2 (w : Fin 2 → Fin 3) : ℕ := (w 0).val + 3 * (w 1).val

/-- Base-5 sum encoding of a base-3 word `k ∈ 0..8`: `k % 3 + 5 * (k / 3)`. -/
def sumEnc2 (k : ℕ) : ℕ := k % 3 + 5 * (k / 3)

lemma enc2_lt (w : Fin 2 → Fin 3) : enc2 w < 9 := by
  have h0 := (w 0).isLt; have h1 := (w 1).isLt; unfold enc2; omega

lemma enc2_injective : Function.Injective enc2 := by
  intro w₁ w₂ h
  have := (w₁ 0).isLt; have := (w₁ 1).isLt; have := (w₂ 0).isLt; have := (w₂ 1).isLt
  unfold enc2 at h
  funext i; fin_cases i <;> ext <;> dsimp <;> omega

/-- Decidable UD check on encoded subsets `S, T ⊆ {0, ..., 8}`. -/
def ud2 (S T : Finset ℕ) : Prop :=
  ∀ a₁ ∈ S, ∀ a₂ ∈ S, ∀ b₁ ∈ T, ∀ b₂ ∈ T,
    sumEnc2 a₁ + sumEnc2 b₁ = sumEnc2 a₂ + sumEnc2 b₂ → a₁ = a₂ ∧ b₁ = b₂

instance (S T : Finset ℕ) : Decidable (ud2 S T) := by unfold ud2; infer_instance

lemma ud2_of_isUD {A B : Finset (Fin 2 → Fin 3)} (h : IsUD 3 2 A B) :
    ud2 (A.image enc2) (B.image enc2) := by
  intro a₁ ha₁ a₂ ha₂ b₁ hb₁ b₂ hb₂ heq
  rcases Finset.mem_image.mp ha₁ with ⟨x₁, hx₁, rfl⟩
  rcases Finset.mem_image.mp ha₂ with ⟨x₂, hx₂, rfl⟩
  rcases Finset.mem_image.mp hb₁ with ⟨y₁, hy₁, rfl⟩
  rcases Finset.mem_image.mp hb₂ with ⟨y₂, hy₂, rfl⟩
  have hsum : ∀ i : Fin 2, (x₁ i).val + (y₁ i).val = (x₂ i).val + (y₂ i).val := by
    have hx10 := (x₁ 0).isLt; have hx11 := (x₁ 1).isLt
    have hx20 := (x₂ 0).isLt; have hx21 := (x₂ 1).isLt
    have hy10 := (y₁ 0).isLt; have hy11 := (y₁ 1).isLt
    have hy20 := (y₂ 0).isLt; have hy21 := (y₂ 1).isLt
    unfold sumEnc2 enc2 at heq
    intro i; fin_cases i <;> dsimp <;> omega
  obtain ⟨hx, hy⟩ := h.2.2 x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂ hsum
  exact ⟨congrArg enc2 hx, congrArg enc2 hy⟩

/-- Exact maximum independent set size of a subset of `0..8` with respect to conflict adjacency
    (structurally recursive on `fuel`, so `decide +kernel` reduces cleanly). -/
def hasIndepOfSize2 (adj : ℕ → ℕ → Bool) : ℕ → ℕ → List ℕ → Bool
  | _, 0, _ => true
  | 0, _ + 1, _ => false
  | _, _ + 1, [] => false
  | fuel + 1, k + 1, v :: rest =>
    if rest.length + 1 < k + 1 then false
    else
      hasIndepOfSize2 adj fuel k (rest.filter (fun u => !adj v u)) ||
      hasIndepOfSize2 adj fuel (k + 1) rest

lemma hasIndepOfSize2_sound (adj : ℕ → ℕ → Bool) :
    ∀ (m : ℕ) (L : List ℕ) (_hlen : L.length ≤ m) (k : ℕ) (T : Finset ℕ),
      (∀ x ∈ T, x ∈ L) →
      (∀ x ∈ T, ∀ y ∈ T, x ≠ y → adj x y = false) →
      T.card = k →
      hasIndepOfSize2 adj m k L = true := by
  intro m
  induction m with
  | zero =>
    intro L hlen k T hTL _ hcard
    have hL : L = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    subst hL
    cases k with
    | zero => rfl
    | succ k' =>
      have : T = ∅ := Finset.eq_empty_of_forall_notMem (fun x hx => by simpa using hTL x hx)
      rw [this] at hcard; simp at hcard
  | succ m' ih =>
    intro L hlen k T hTL hind hcard
    cases L with
    | nil =>
      cases k with
      | zero => rfl
      | succ k' =>
        have : T = ∅ := Finset.eq_empty_of_forall_notMem (fun x hx => by simpa using hTL x hx)
        rw [this] at hcard; simp at hcard
    | cons v rest =>
      cases k with
      | zero => rfl
      | succ k' =>
        unfold hasIndepOfSize2
        have hlen_lt : ¬ (rest.length + 1 < k' + 1) := by
          have hsub : T ⊆ (v :: rest).toFinset := fun x hx => List.mem_toFinset.mpr (hTL x hx)
          have hc := (Finset.card_le_card hsub).trans (List.toFinset_card_le (v :: rest))
          simp only [List.length_cons] at hc
          omega
        rw [if_neg hlen_lt, Bool.or_eq_true]
        have hrest_le : rest.length ≤ m' := by simp only [List.length_cons] at hlen; omega
        by_cases hv : v ∈ T
        · left
          apply ih (rest.filter (fun u => !adj v u)) ((List.length_filter_le _ _).trans hrest_le) k' (T.erase v)
          · intro x hx
            have hxT : x ∈ T := Finset.mem_of_mem_erase hx
            have hxv : x ≠ v := Finset.ne_of_mem_erase hx
            have hxL : x ∈ rest := by
              rcases List.mem_cons.mp (hTL x hxT) with rfl | hr
              · exact (hxv rfl).elim
              · exact hr
            rw [List.mem_filter]
            refine ⟨hxL, ?_⟩
            rw [Bool.not_eq_true']
            exact hind v hv x hxT hxv.symm
          · intro x hx y hy hxy
            exact hind x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy
          · rw [Finset.card_erase_of_mem hv, hcard]; omega
        · right
          apply ih rest hrest_le (k' + 1) T
          · intro x hx
            rcases List.mem_cons.mp (hTL x hx) with rfl | hr
            · exact (hv hx).elim
            · exact hr
          · exact hind
          · exact hcard

/-- Computable conflict adjacency for `S ⊆ 0..8`. -/
def adjFinset2 (S : Finset ℕ) (u v : ℕ) : Bool :=
  decide (∃ a ∈ S, ∃ a' ∈ S, a ≠ a' ∧ sumEnc2 a + sumEnc2 u = sumEnc2 a' + sumEnc2 v)

lemma adjFinset2_false_of_ud2 {S T : Finset ℕ} (h : ud2 S T) {x y : ℕ}
    (hx : x ∈ T) (hy : y ∈ T) (hxy : x ≠ y) :
    adjFinset2 S x y = false := by
  unfold adjFinset2
  rw [decide_eq_false_iff_not]
  rintro ⟨a, ha, a', ha', _, heq⟩
  exact hxy (h a ha a' ha' x hx y hy heq).2

/-- Exhaustive kernel check: no `S ⊆ {0..8}` of size 3 has an independent set of size 6,
    and no `S ⊆ {0..8}` of size 4 has an independent set of size 5. -/
lemma no_ud2_3_6 :
    ∀ S ∈ (Finset.range 9).powersetCard 3,
      hasIndepOfSize2 (adjFinset2 S) 9 6 (List.range 9) = false := by
  decide +kernel

lemma no_ud2_4_5 :
    ∀ S ∈ (Finset.range 9).powersetCard 4,
      hasIndepOfSize2 (adjFinset2 S) 9 5 (List.range 9) = false := by
  decide +kernel

lemma no_ud2_2_9 {S : Finset ℕ} (hS : S ⊆ Finset.range 9) (hc : S.card = 2) :
    ¬ ud2 S (Finset.range 9) := by
  intro hud
  obtain ⟨a₁, a₂, hne, rfl⟩ := Finset.card_eq_two.mp hc
  have ha₁ : a₁ < 9 := Finset.mem_range.mp (hS (by simp))
  have ha₂ : a₂ < 9 := Finset.mem_range.mp (hS (by simp))
  let d0 : ℕ := a₁ % 3; let e0 : ℕ := a₂ % 3
  let d1 : ℕ := a₁ / 3; let e1 : ℕ := a₂ / 3
  let b1_0 : ℕ := if d0 ≤ e0 then e0 - d0 else 0
  let b2_0 : ℕ := if d0 ≤ e0 then 0 else d0 - e0
  let b1_1 : ℕ := if d1 ≤ e1 then e1 - d1 else 0
  let b2_1 : ℕ := if d1 ≤ e1 then 0 else d1 - e1
  let b₁ : ℕ := b1_0 + 3 * b1_1
  let b₂ : ℕ := b2_0 + 3 * b2_1
  have hb₁ : b₁ ∈ Finset.range 9 := by
    rw [Finset.mem_range]; dsimp [b₁, b1_0, b1_1, d0, e0, d1, e1]; split_ifs <;> omega
  have hb₂ : b₂ ∈ Finset.range 9 := by
    rw [Finset.mem_range]; dsimp [b₂, b2_0, b2_1, d0, e0, d1, e1]; split_ifs <;> omega
  have hsum : sumEnc2 a₁ + sumEnc2 b₁ = sumEnc2 a₂ + sumEnc2 b₂ := by
    unfold sumEnc2; dsimp [b₁, b₂, b1_0, b1_1, b2_0, b2_1, d0, e0, d1, e1]; split_ifs <;> omega
  exact hne (hud a₁ (by simp) a₂ (by simp) b₁ hb₁ b₂ hb₂ hsum).1

lemma ud2_card_mul_le_16_of_le {S T : Finset ℕ} (hS : S ⊆ Finset.range 9)
    (hT : T ⊆ Finset.range 9) (h : ud2 S T) (hle : S.card ≤ T.card) :
    S.card * T.card ≤ 16 := by
  have hT9 : T.card ≤ 9 := by simpa using Finset.card_le_card hT
  by_contra hcon
  rw [Nat.not_le] at hcon
  rcases Nat.lt_or_ge S.card 2 with h2 | h2
  · interval_cases hc : S.card <;> omega
  rcases Nat.lt_or_ge S.card 3 with h3 | h3
  · have hc : S.card = 2 := by omega
    have hT9' : 9 ≤ T.card := by rw [hc] at hcon; omega
    have hTe : T = Finset.range 9 := Finset.eq_of_subset_of_card_le hT (by simp; omega)
    subst hTe
    exact no_ud2_2_9 hS hc h
  rcases Nat.lt_or_ge S.card 4 with h4 | h4
  · have hc : S.card = 3 := by omega
    have hT6 : 6 ≤ T.card := by rw [hc] at hcon; omega
    obtain ⟨T', hT', hT'c⟩ := Finset.exists_subset_card_eq (s := T) (n := 6) hT6
    have htrue := hasIndepOfSize2_sound (adjFinset2 S) 9 (List.range 9) (by simp) 6 T'
      (fun x hx => List.mem_range.mpr (Finset.mem_range.mp (hT (hT' hx))))
      (fun x hx y hy hxy => adjFinset2_false_of_ud2 h (hT' hx) (hT' hy) hxy) hT'c
    have hfalse := no_ud2_3_6 S (Finset.mem_powersetCard.mpr ⟨hS, hc⟩)
    rw [hfalse] at htrue; exact Bool.false_ne_true htrue
  · obtain ⟨S', hS', hS'c⟩ := Finset.exists_subset_card_eq (s := S) (n := 4) h4
    have hT5 : 5 ≤ T.card := by nlinarith
    obtain ⟨T', hT', hT'c⟩ := Finset.exists_subset_card_eq (s := T) (n := 5) hT5
    have h' : ud2 S' T' := fun a₁ ha₁ a₂ ha₂ b₁ hb₁ b₂ hb₂ heq =>
      h a₁ (hS' ha₁) a₂ (hS' ha₂) b₁ (hT' hb₁) b₂ (hT' hb₂) heq
    have htrue := hasIndepOfSize2_sound (adjFinset2 S') 9 (List.range 9) (by simp) 5 T'
      (fun x hx => List.mem_range.mpr (Finset.mem_range.mp (hT (hT' hx))))
      (fun x hx y hy hxy => adjFinset2_false_of_ud2 h' hx hy hxy) hT'c
    have hfalse := no_ud2_4_5 S' (Finset.mem_powersetCard.mpr ⟨hS'.trans hS, hS'c⟩)
    rw [hfalse] at htrue; exact Bool.false_ne_true htrue

theorem maxUDProduct_three_two : maxUDProduct 3 2 = 16 := by
  apply le_antisymm
  · rw [maxUDProduct_le_iff (by norm_num)]
    intro A B hUD
    have hA_card : (A.image enc2).card = A.card := Finset.card_image_of_injective A enc2_injective
    have hB_card : (B.image enc2).card = B.card := Finset.card_image_of_injective B enc2_injective
    have hA_sub : A.image enc2 ⊆ Finset.range 9 := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨w, _, rfl⟩
      exact Finset.mem_range.mpr (enc2_lt w)
    have hB_sub : B.image enc2 ⊆ Finset.range 9 := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨w, _, rfl⟩
      exact Finset.mem_range.mpr (enc2_lt w)
    rw [← hA_card, ← hB_card]
    rcases le_total (A.image enc2).card (B.image enc2).card with hle | hle
    · exact ud2_card_mul_le_16_of_le hA_sub hB_sub (ud2_of_isUD hUD) hle
    · rw [Nat.mul_comm]
      exact ud2_card_mul_le_16_of_le hB_sub hA_sub (ud2_of_isUD hUD.symm) hle
  · obtain ⟨A₂, B₂, hUD₂, hA₂, hB₂⟩ := exists_isUD_pow seed1_isUD 2
    have hcard : A₂.card * B₂.card = 16 := by
      rw [hA₂, hB₂, show seedA1.card = 2 by decide, show seedB1.card = 2 by decide]
      norm_num
    rw [← hcard]
    exact card_mul_le_maxUDProduct hUD₂

/-! ### Explicit `n = 3` witness (`6 × 12 = 72`) -/

/-- Helper to build a `Fin 3 → Fin 3` word from three digits. -/
def w3 (a b c : Fin 3) : Fin 3 → Fin 3
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c

/-- Explicit optimal `n = 3` code `A_3` of size `6` from Theorem 4. -/
def witnessA3 : Finset (Fin 3 → Fin 3) :=
  {w3 0 0 0, w3 0 0 2, w3 0 2 0, w3 2 0 2, w3 2 2 0, w3 2 2 2}

/-- Explicit optimal `n = 3` code `B_3` of size `12` from Theorem 4. -/
def witnessB3 : Finset (Fin 3 → Fin 3) :=
  {w3 0 0 0, w3 0 1 1, w3 0 1 2, w3 0 2 1, w3 0 2 2, w3 1 0 0,
   w3 1 0 1, w3 1 1 0, w3 1 1 1, w3 1 2 2, w3 2 0 1, w3 2 1 0}

lemma witness3_isUD : IsUD 3 3 witnessA3 witnessB3 := by decide
lemma witness3_card_mul : witnessA3.card * witnessB3.card = 72 := by decide

theorem maxUDProduct_three_three_ge : 72 ≤ maxUDProduct 3 3 := by
  rw [← witness3_card_mul]
  exact card_mul_le_maxUDProduct witness3_isUD

/-! ### Explicit `n = 5` weight-band witness (`20 × 64 = 1280`) -/

/-- Weight-band code `A_5 = {2u ∈ {0,2}^5 : wt(u) ∈ {2, 3}}` (size 20). -/
def witnessA5 : Finset (Fin 5 → Fin 3) :=
  Finset.univ.filter (fun a =>
    (∀ i : Fin 5, (a i).val = 0 ∨ (a i).val = 2) ∧
    ((Finset.univ.filter (fun i : Fin 5 => (a i).val = 2)).card = 2 ∨
     (Finset.univ.filter (fun i : Fin 5 => (a i).val = 2)).card = 3))

/-- Stage-1 (`t = 2`) switching partner `B_5` (size 64): for each `1`-support `S ⊆ Fin 5`,
    put `2` on the first `2k` non-`1` positions (with `2k ≤ 5 - |S|`) and `0` on the rest. -/
def witnessB5 : Finset (Fin 5 → Fin 3) :=
  Finset.univ.filter (fun b =>
    let non1 := Finset.univ.filter (fun i : Fin 5 => (b i).val ≠ 1)
    let twos := Finset.univ.filter (fun i : Fin 5 => (b i).val = 2)
    twos.card % 2 = 0 ∧
    ∀ i ∈ non1, ∀ j ∈ non1, i < j → (b j).val = 2 → (b i).val = 2)

lemma witness5_isUD : IsUD 3 5 witnessA5 witnessB5 := by
  refine ⟨?_, ?_, ?_⟩
  · -- A_5 is nonempty
    refine ⟨fun i => if i.val < 2 then 2 else 0, ?_⟩
    decide
  · -- B_5 is nonempty
    refine ⟨fun _ => 0, ?_⟩
    decide
  · intro a₁ ha₁ a₂ ha₂ b₁ hb₁ b₂ hb₂ heq
    simp only [witnessA5, Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
    simp only [witnessB5, Finset.mem_filter, Finset.mem_univ, true_and] at hb₁ hb₂
    -- Step 1: Since a₁, a₂ have even entries, b₁ and b₂ have the exact same 1-support
    have h1supp : ∀ i : Fin 5, (b₁ i).val = 1 ↔ (b₂ i).val = 1 := by
      intro i
      have hsum := heq i
      have ha1i := ha₁.1 i; have ha2i := ha₂.1 i
      have hb1i := (b₁ i).isLt; have hb2i := (b₂ i).isLt
      omega
    -- Step 2: Count of 2s in a₁, a₂ and b₁, b₂
    let twA1 := (Finset.univ.filter (fun i : Fin 5 => (a₁ i).val = 2)).card
    let twA2 := (Finset.univ.filter (fun i : Fin 5 => (a₂ i).val = 2)).card
    let twB1 := (Finset.univ.filter (fun i : Fin 5 => (b₁ i).val = 2)).card
    let twB2 := (Finset.univ.filter (fun i : Fin 5 => (b₂ i).val = 2)).card
    have hsum_all : ∑ i : Fin 5, ((a₁ i).val + (b₁ i).val) = ∑ i : Fin 5, ((a₂ i).val + (b₂ i).val) :=
      Finset.sum_congr rfl (fun i _ => heq i)
    -- Express ∑ (a i).val = 2 * twA and ∑ (b i).val = |ones| + 2 * twB
    have hsumA : ∀ a : Fin 5 → Fin 3, (∀ i, (a i).val = 0 ∨ (a i).val = 2) →
        ∑ i : Fin 5, (a i).val = 2 * (Finset.univ.filter (fun i : Fin 5 => (a i).val = 2)).card := by
      intro a ha
      rw [Finset.card_filter, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rcases ha i with h0 | h2
      · simp [h0]
      · simp [h2]
    have hsumB : ∀ b : Fin 5 → Fin 3,
        ∑ i : Fin 5, (b i).val =
          (Finset.univ.filter (fun i : Fin 5 => (b i).val = 1)).card +
          2 * (Finset.univ.filter (fun i : Fin 5 => (b i).val = 2)).card := by
      intro b
      rw [Finset.card_filter, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      have := (b i).isLt
      interval_cases (b i).val <;> simp
    have hones_eq : (Finset.univ.filter (fun i : Fin 5 => (b₁ i).val = 1)).card =
        (Finset.univ.filter (fun i : Fin 5 => (b₂ i).val = 1)).card := by
      congr 1; ext i; simp [h1supp i]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsumA a₁ ha₁.1, hsumA a₂ ha₂.1,
      hsumB b₁, hsumB b₂, hones_eq] at hsum_all
    -- Since twA1, twA2 ∈ {2, 3} and twB1 ≡ twB2 ≡ 0 (mod 2), we get twB1 = twB2!
    have htwB_eq : twB1 = twB2 := by
      have h1 := ha₁.2; have h2 := ha₂.2
      have hm1 := hb₁.1; have hm2 := hb₂.1
      change twA1 = 2 ∨ twA1 = 3 at h1
      change twA2 = 2 ∨ twA2 = 3 at h2
      change twB1 % 2 = 0 at hm1
      change twB2 % 2 = 0 at hm2
      change 2 * twA1 + _ = 2 * twA2 + _ at hsum_all
      omega
    -- Same 1-support, prefix-2 property, and same number of 2s force b₁ = b₂!
    have hb_eq : b₁ = b₂ := by
      by_contra hne
      -- There exists some i where b₁ i ≠ b₂ i; since 1-supports match, one is 2 and one is 0
      -- Without loss of generality, compare the sets of 2-positions: since both are downward-closed
      -- in non1, one is a strict subset of the other, contradicting equal cardinalities!
      let T1 := Finset.univ.filter (fun i : Fin 5 => (b₁ i).val = 2)
      let T2 := Finset.univ.filter (fun i : Fin 5 => (b₂ i).val = 2)
      have hT_sub_or : T1 ⊆ T2 ∨ T2 ⊆ T1 := by
        by_contra hnot
        rw [not_or] at hnot
        obtain ⟨i, hi1, hi2⟩ := Finset.not_subset.mp hnot.1
        obtain ⟨j, hj2, hj1⟩ := Finset.not_subset.mp hnot.2
        simp only [T1, T2, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2 hj2 hj1
        have hi_non1 : (b₁ i).val ≠ 1 := by omega
        have hi_non2 : (b₂ i).val ≠ 1 := (h1supp i).not.mp hi_non1
        have hj_non2 : (b₂ j).val ≠ 1 := by omega
        have hj_non1 : (b₁ j).val ≠ 1 := (h1supp j).not.mpr hj_non2
        rcases lt_trichotomy i j with hij | rfl | hji
        · exact hi2 (hb₂.2 i (by simp [hi_non2]) j (by simp [hj_non2]) hij hj2)
        · exact hi2 hj2
        · exact hj1 (hb₁.2 j (by simp [hj_non1]) i (by simp [hi_non1]) hji hi1)
      have hT_eq : T1 = T2 := by
        rcases hT_sub_or with hsub | hsub
        · exact Finset.eq_of_subset_of_card_le hsub (le_of_eq htwB_eq.symm)
        · exact (Finset.eq_of_subset_of_card_le hsub (le_of_eq htwB_eq)).symm
      apply hne
      funext i
      ext
      have h1i := h1supp i
      have h2i : (b₁ i).val = 2 ↔ (b₂ i).val = 2 := by
        have := Finset.ext_iff.mp hT_eq i
        simpa [T1, T2] using this
      have := (b₁ i).isLt; have := (b₂ i).isLt
      omega
    subst hb_eq
    refine ⟨?_, rfl⟩
    funext i
    ext
    have := heq i
    omega

lemma witnessA5_card : witnessA5.card = 20 := by decide
lemma witnessB5_card : witnessB5.card = 64 := by decide

theorem maxUDProduct_three_five_ge : 1280 ≤ maxUDProduct 3 5 := by
  have hmul : witnessA5.card * witnessB5.card = 1280 := by
    rw [witnessA5_card, witnessB5_card]
  rw [← hmul]
  exact card_mul_le_maxUDProduct witness5_isUD

/-! ### Non-attainment for `n ≤ 3` -/

theorem non_attainment_le_three (hM3 : maxUDProduct 3 3 ≤ 72) :
    maxUDProduct 3 3 = 72 ∧
    (∀ n ∈ ({1, 2, 3} : Finset ℕ),
      log2 (maxUDProduct 3 n : ℝ) / (n : ℝ) ≤ log2 (72 : ℝ) / 3) ∧
    log2 (72 : ℝ) / 3 < log2 (1280 : ℝ) / 5 ∧
    log2 (1280 : ℝ) / 5 ≤ zeroErrorSumCap 3 := by
  have hM3eq : maxUDProduct 3 3 = 72 := le_antisymm hM3 maxUDProduct_three_three_ge
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨hM3eq, ?_, ?_, ?_⟩
  · intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl
    · rw [maxUDProduct_three_one]
      unfold log2
      rw [div_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have h : Real.log ((4 : ℝ) ^ 3) ≤ Real.log 72 := Real.log_le_log (by norm_num) (by norm_num)
      rw [Real.log_pow] at h
      push_cast at h ⊢
      nlinarith
    · rw [maxUDProduct_three_two]
      unfold log2
      rw [div_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have h : Real.log ((16 : ℝ) ^ 3) ≤ Real.log ((72 : ℝ) ^ 2) :=
        Real.log_le_log (by norm_num) (by norm_num)
      rw [Real.log_pow, Real.log_pow] at h
      push_cast at h ⊢
      nlinarith
    · rw [hM3eq]; exact le_rfl
  · -- log2 72 / 3 < log2 1280 / 5 from 72^5 < 1280^3
    unfold log2
    rw [div_div, div_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    have h : Real.log ((72 : ℝ) ^ 5) < Real.log ((1280 : ℝ) ^ 3) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at h
    push_cast at h
    nlinarith
  · have hmul : ((witnessA5.card * witnessB5.card : ℕ) : ℝ) = 1280 := by
      rw [witnessA5_card, witnessB5_card]; norm_num
    rw [← hmul]
    exact log2_card_mul_div_le_zeroErrorSumCap (by norm_num) (by norm_num) witness5_isUD

end InfoTheory.PaperProofs.ZeroErrorTernaryAdderMac
