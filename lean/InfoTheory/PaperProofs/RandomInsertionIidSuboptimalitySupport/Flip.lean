import InfoTheory.PaperProofs.RandomInsertionIidSuboptimalitySupport.Positions
import InfoTheory.PaperProofs.RandomInsertionIidSuboptimalitySupport.Chernoff

/-! # Lemma 4, Steps 2 and 4: constant sign and the flip injection. -/

noncomputable section
open scoped Classical
open Finset Real

namespace InfoTheory.PaperProofs.RandomInsertionIidSuboptimality

variable {m : ℕ}

theorem Lc_congr {j : ℕ} {g g' : Fin m → Option Bool}
    (hg : ∀ s : Fin m, s.val < j → ell (g s) = ell (g' s)) : Lc j g = Lc j g' := by
  unfold Lc; refine sum_congr rfl fun s _ => ?_
  by_cases hs : s.val < j
  · rw [if_pos hs, if_pos hs, hg s hs]
  · rw [if_neg hs, if_neg hs]

/-- **Step 2**: two histories that never meet up to `k` keep a constant order. -/
theorem const_sign {k : ℕ} (hk : k ≤ m) {g g' : Fin m → Option Bool}
    (hn : ∀ j, 1 ≤ j → j ≤ k → Lc j g ≠ Lc j g') (h1 : Lc 1 g < Lc 1 g') :
    ∀ j, 1 ≤ j → j ≤ k → Lc j g < Lc j g' := by
  intro j hj1 hjk
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact h1
    · have a := ih hj (by omega)
      have hjm : j < m := by omega
      rw [Lc_succ j hjm] at *
      rw [Lc_succ j hjm]
      have := ell_le_two (g ⟨j, hjm⟩)
      have := one_le_ell (g' ⟨j, hjm⟩)
      have hne := hn (j + 1) (by omega) hjk
      rw [Lc_succ j hjm, Lc_succ j hjm] at hne
      omega

/-- The partner site in a pair. -/
def partner (j : ℕ) : ℕ := if j % 2 = 0 then j + 1 else j - 1

theorem partner_div (j : ℕ) : partner j / 2 = j / 2 := by unfold partner; split_ifs <;> omega
theorem partner_partner (j : ℕ) : partner (partner j) = j := by
  unfold partner; split_ifs <;> omega

/-- Flip (swap the two sites of) every pair in `S`. -/
def flipS (S : Finset ℕ) (g : Fin m → Option Bool) : Fin m → Option Bool := fun j =>
  if j.val / 2 ∈ S then g ⟨partner j.val % m, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)⟩
  else g j

theorem flipS_of_not_mem {S : Finset ℕ} (g : Fin m → Option Bool) {j : Fin m}
    (hj : j.val / 2 ∉ S) : flipS S g j = g j := by
  unfold flipS; rw [if_neg hj]

theorem flipS_insert {S : Finset ℕ} {i : ℕ} (hi : i ∉ S) (him : 2 * i + 1 < m)
    (g : Fin m → Option Bool) : flipS (insert i S) g = flipS {i} (flipS S g) := by
  funext j
  simp only [flipS]
  by_cases h1 : j.val / 2 = i
  · have hpj : partner j.val < m := by unfold partner; split_ifs <;> omega
    have e : partner j.val % m = partner j.val := Nat.mod_eq_of_lt hpj
    rw [if_pos (by simp [h1]), if_pos (by simp [h1])]
    rw [if_neg (show ¬ (partner j.val % m / 2 ∈ S) by rw [e, partner_div, h1]; exact hi)]
  · rw [if_neg (show j.val / 2 ∉ ({i} : Finset ℕ) by simp [h1])]
    have c : (j.val / 2 ∈ insert i S) ↔ j.val / 2 ∈ S := by simp [h1]
    simp only [c]

/-- A single flip is a transposition. -/
theorem flipS_single {i : ℕ} (hi : 2 * i + 1 < m) (g : Fin m → Option Bool) :
    flipS {i} g = g ∘ Equiv.swap (⟨2 * i, by omega⟩ : Fin m) ⟨2 * i + 1, hi⟩ := by
  funext j
  simp only [flipS, Function.comp]
  by_cases h1 : j.val / 2 = i
  · rw [if_pos (by simp [h1])]
    congr 1
    have : j.val = 2 * i ∨ j.val = 2 * i + 1 := by omega
    rcases this with e | e
    · have hj : j = ⟨2 * i, by omega⟩ := Fin.ext e
      rw [hj, Equiv.swap_apply_left]
      ext; simp only [partner]; rw [if_pos (by omega)]; exact Nat.mod_eq_of_lt hi
    · have hj : j = ⟨2 * i + 1, hi⟩ := Fin.ext e
      rw [hj, Equiv.swap_apply_right]
      ext; simp only [partner]; rw [if_neg (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
  · rw [if_neg (by simp [h1])]
    congr 1
    rw [Equiv.swap_apply_of_ne_of_ne] <;>
      (intro e; apply h1; rw [e]; simp only [Fin.val_mk]; omega)

/-- Cumulative lengths under a transposition of a pair. -/
theorem Lc_swap {i : ℕ} (hi : 2 * i + 1 < m) (g : Fin m → Option Bool) (j : ℕ) :
    Lc j (g ∘ Equiv.swap (⟨2 * i, by omega⟩ : Fin m) ⟨2 * i + 1, hi⟩) + (if j = 2 * i + 1 then
      ell (g ⟨2 * i, by omega⟩) else 0) =
      Lc j g + (if j = 2 * i + 1 then ell (g ⟨2 * i + 1, hi⟩) else 0) := by
  set σ := Equiv.swap (⟨2 * i, by omega⟩ : Fin m) ⟨2 * i + 1, hi⟩
  by_cases hj : j = 2 * i + 1
  · subst hj
    rw [if_pos rfl, if_pos rfl, Lc_succ (2 * i) (by omega), Lc_succ (2 * i) (by omega)]
    have : Lc (2 * i) (g ∘ σ) = Lc (2 * i) g := Lc_congr fun s hs => by
      simp only [Function.comp, σ]
      rw [Equiv.swap_apply_of_ne_of_ne] <;> intro e <;> rw [e] at hs <;> simp at hs
    rw [this]
    simp only [Function.comp, σ, Equiv.swap_apply_left]
    ring
  · rw [if_neg hj, if_neg hj]
    unfold Lc
    refine Fintype.sum_equiv σ _ _ (fun s => ?_)
    simp only [Function.comp]
    have hc : s.val < j ↔ (σ s).val < j := by
      by_cases a : s = ⟨2 * i, by omega⟩
      · subst a; simp only [σ, Equiv.swap_apply_left, Fin.val_mk]; omega
      · by_cases b : s = ⟨2 * i + 1, hi⟩
        · subst b; simp only [σ, Equiv.swap_apply_right, Fin.val_mk]; omega
        · simp only [σ]; rw [Equiv.swap_apply_of_ne_of_ne a b]
    by_cases c : s.val < j
    · rw [if_pos c, if_pos (hc.1 c)]
    · rw [if_neg c, if_neg (fun h => c (hc.2 h))]

theorem getElem_ofFn_eq {α : Type*} (g : Fin m → α) {t : ℕ} (ht : t < m) :
    (List.ofFn g)[t]? = some (g ⟨t, ht⟩) := by simp [ht]

/-- Unpacking the pair pattern. -/
theorem onPair_iff (Q : PairPat) (x : Fin m → Bool) (g : Fin m → Option Bool) {i : ℕ}
    (hi : 2 * i + 1 < m) :
    onPair Q x g i ↔ Q (x ⟨2 * i + 1, hi⟩) (g ⟨2 * i, by omega⟩) (g ⟨2 * i + 1, hi⟩) := by
  unfold onPair
  rw [getElem_ofFn_eq x hi, getElem_ofFn_eq g hi, getElem_ofFn_eq g (show 2 * i < m by omega)]
  simp

theorem suf_succ {j : ℕ} (hj : j < m) (x : Fin m → Bool) (g : Fin m → Option Bool) :
    suf j x g = x ⟨j, hj⟩ :: ((g ⟨j, hj⟩).toList ++ suf (j + 1) x g) := by
  unfold suf
  rw [List.drop_eq_getElem_cons (l := List.ofFn x) (by simpa using hj),
    List.drop_eq_getElem_cons (l := List.ofFn g) (by simpa using hj)]
  simp [emitL]

theorem pre_congr {j : ℕ} (x : Fin m → Bool) {g g' : Fin m → Option Bool}
    (hg : ∀ s : Fin m, s.val < j → g s = g' s) : pre j x g = pre j x g' := by
  unfold pre; congr 1
  apply List.ext_getElem (by simp)
  intro t h1 h2
  simp only [List.getElem_take, List.getElem_ofFn]
  exact hg _ (by simp at h1; exact h1.1)

theorem suf_congr {j : ℕ} (x : Fin m → Bool) {g g' : Fin m → Option Bool}
    (hg : ∀ s : Fin m, j ≤ s.val → g s = g' s) : suf j x g = suf j x g' := by
  unfold suf; congr 1
  apply List.ext_getElem (by simp)
  intro t h1 h2
  simp only [List.getElem_drop, List.getElem_ofFn]
  exact hg _ (by simp)

/-- A flip of a pair with pattern `(1,2)` or `(2,1)` and inserted bit equal to the second input
bit does not change the output. -/
theorem out_swap {i : ℕ} (hi : 2 * i + 1 < m) (x : Fin m → Bool) (g : Fin m → Option Bool)
    (hpat : onPair pat12 x g i ∨ onPair pat21 x g i) :
    out x (g ∘ Equiv.swap (⟨2 * i, by omega⟩ : Fin m) ⟨2 * i + 1, hi⟩) = out x g := by
  set σ := Equiv.swap (⟨2 * i, by omega⟩ : Fin m) ⟨2 * i + 1, hi⟩
  have e : ∀ g' : Fin m → Option Bool, out x g' = pre (2 * i) x g' ++
      (x ⟨2 * i, by omega⟩ :: ((g' ⟨2 * i, by omega⟩).toList ++ (x ⟨2 * i + 1, hi⟩ ::
        ((g' ⟨2 * i + 1, hi⟩).toList ++ suf (2 * i + 2) x g')))) := by
    intro g'
    rw [out_eq_pre_suf (2 * i), suf_succ (by omega), suf_succ hi]
  rw [e, e]
  have hpre : pre (2 * i) x (g ∘ σ) = pre (2 * i) x g := pre_congr x fun s hs => by
    simp only [Function.comp, σ]
    rw [Equiv.swap_apply_of_ne_of_ne] <;> intro h <;> rw [h] at hs <;> simp at hs
  have hsuf : suf (2 * i + 2) x (g ∘ σ) = suf (2 * i + 2) x g := suf_congr x fun s hs => by
    simp only [Function.comp, σ]
    rw [Equiv.swap_apply_of_ne_of_ne] <;> intro h <;> rw [h] at hs <;> simp at hs
  rw [hpre, hsuf]
  simp only [Function.comp, σ, Equiv.swap_apply_left, Equiv.swap_apply_right]
  rcases hpat with h | h <;> rw [onPair_iff _ x g hi] at h <;> obtain ⟨h1, h2⟩ := h <;>
    simp [h1, h2]

/-- The flipped history. -/
theorem flip_props (Q : PairPat) (hQ : Q = pat12 ∨ Q = pat21) {d : ℕ} (hd : 2 * d ≤ m)
    (x : Fin m → Bool) (g : Fin m → Option Bool) :
    ∀ S ⊆ (range d).filter (onPair Q x g),
      out x (flipS S g) = out x g ∧
        ∀ j, (Q = pat12 → Lc j g ≤ Lc j (flipS S g)) ∧ (Q = pat21 → Lc j (flipS S g) ≤ Lc j g) := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    have : flipS (∅ : Finset ℕ) g = g := funext fun j => flipS_of_not_mem g (by simp)
    rw [this]; exact ⟨rfl, fun j => ⟨fun _ => le_rfl, fun _ => le_rfl⟩⟩
  | insert i S hi ih =>
    intro hsub
    obtain ⟨ho, hl⟩ := ih ((subset_insert i S).trans hsub)
    have hiE := hsub (mem_insert_self i S)
    rw [mem_filter, mem_range] at hiE
    have hi2 : 2 * i + 1 < m := by omega
    have hsame : ∀ t : Fin m, t.val / 2 = i → flipS S g t = g t :=
      fun t ht => flipS_of_not_mem g (by rw [ht]; exact hi)
    have hpat : onPair Q x (flipS S g) i := by
      rw [onPair_iff _ _ _ hi2, hsame _ (by simp <;> omega), hsame _ (by simp <;> omega)]
      exact (onPair_iff _ _ _ hi2).1 hiE.2
    rw [flipS_insert hi hi2, flipS_single hi2]
    refine ⟨?_, fun j => ⟨fun hQ12 => ?_, fun hQ21 => ?_⟩⟩
    · rw [out_swap hi2 x _ (by rcases hQ with rfl | rfl; exact Or.inl hpat; exact Or.inr hpat), ho]
    · have key := Lc_swap hi2 (flipS S g) j
      rw [onPair_iff _ _ _ hi2, hQ12] at hpat
      obtain ⟨p1, p2⟩ := hpat
      rw [p1, p2] at key
      have := (hl j).1 hQ12
      by_cases hj : j = 2 * i + 1
      · rw [if_pos hj, if_pos hj] at key; simp only [ell, Option.toList_none,
          Option.toList_some, List.length_nil, List.length_singleton] at key; omega
      · rw [if_neg hj, if_neg hj] at key; omega
    · have key := Lc_swap hi2 (flipS S g) j
      rw [onPair_iff _ _ _ hi2, hQ21] at hpat
      obtain ⟨p1, p2⟩ := hpat
      rw [p1, p2] at key
      have := (hl j).2 hQ21
      by_cases hj : j = 2 * i + 1
      · rw [if_pos hj, if_pos hj] at key; simp only [ell, Option.toList_none,
          Option.toList_some, List.length_nil, List.length_singleton] at key; omega
      · rw [if_neg hj, if_neg hj] at key; omega

/-- The history whose first `k` sites have mask `α` (inserted bits `0`) and the rest `none`. -/
def ext {k : ℕ} (α : Fin k → Bool) : Fin m → Option Bool := fun i =>
  if hi : i.val < k then (if α ⟨i.val, hi⟩ then none else some false) else none

/-- Mask of the first `k` sites. -/
def rmask {k : ℕ} (hk : k ≤ m) (g : Fin m → Option Bool) : Fin k → Bool :=
  fun i => (g (Fin.castLE hk i)).isNone

theorem ell_eq_isNone (s : Option Bool) : ell s = if s.isNone then 1 else 2 := by
  cases s <;> simp [ell]

theorem Lc_ext_rmask {k : ℕ} (hk : k ≤ m) (g : Fin m → Option Bool) {j : ℕ} (hj : j ≤ k) :
    Lc j (ext (m := m) (rmask hk g)) = Lc j g := by
  refine Lc_congr fun s hs => ?_
  unfold ext rmask
  rw [dif_pos (by omega), ell_eq_isNone, ell_eq_isNone]
  have : Fin.castLE hk ⟨s.val, by omega⟩ = s := Fin.ext rfl
  rw [this]
  cases g s <;> simp

/-- The test equations `ys[L^α_i] = x_i`, `1 ≤ i < k`. -/
def testE {k : ℕ} (α : Fin k → Bool) (x : Fin m → Bool) (ys : List Bool) : Prop :=
  ∀ i, 1 ≤ i → i < k → ys[Lc i (ext (m := m) α)]? = (List.ofFn x)[i]?

/-- Never meeting `g` up to `k`. -/
def nonmeet {k : ℕ} (α : Fin k → Bool) (g : Fin m → Option Bool) : Prop :=
  ∀ j, 1 ≤ j → j ≤ k → Lc j (ext (m := m) α) ≠ Lc j g

/-- `𝒩(x, ys, A)`: the number of masks on `k` sites that never meet `g` and pass the test. -/
def calN (k : ℕ) (x : Fin m → Bool) (ys : List Bool) (g : Fin m → Option Bool) : ℝ :=
  ∑ α : Fin k → Bool, if nonmeet α g ∧ testE α x ys then 1 else 0

/-- **Step 4**: if `g'` never meets `g`, both are consistent with the same prefix, and `g'` is
ahead (resp. behind), then `𝒩 ≥ 2^{C₁₂}` (resp. `2^{C₂₁}`). -/
theorem calN_ge (Q : PairPat) (hQ : Q = pat12 ∨ Q = pat21) {k d : ℕ} (hk : 2 * k ≤ m)
    (hd : 2 * d ≤ k) (x : Fin m → Bool) (g g' : Fin m → Option Bool)
    (hπ : (out x g').take m = (out x g).take m)
    (hord : ∀ j, 1 ≤ j → j ≤ k → (Q = pat12 → Lc j g < Lc j g') ∧ (Q = pat21 → Lc j g' < Lc j g)) :
    (2 : ℝ) ^ cnt Q d x g' ≤ calN k x ((out x g).take m) g := by
  have hkm : k ≤ m := by omega
  set E := (range d).filter (onPair Q x g')
  have hcard : (2 : ℝ) ^ cnt Q d x g' = (E.powerset.card : ℝ) := by
    rw [card_powerset]; push_cast; rfl
  rw [hcard]
  unfold calN
  rw [Finset.sum_boole]
  norm_cast
  refine card_le_card_of_injOn (fun S => rmask hkm (flipS S g')) ?_ ?_
  · intro S hS
    rw [mem_coe, mem_powerset] at hS
    obtain ⟨ho, hl⟩ := flip_props Q hQ (by omega) x g' S hS
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq]
    refine ⟨fun j hj1 hjk => ?_, fun i hi1 hik => ?_⟩
    · rw [Lc_ext_rmask hkm _ hjk]
      rcases hQ with rfl | rfl
      · have a := (hl j).1 rfl; have b := (hord j hj1 hjk).1 rfl; omega
      · have a := (hl j).2 rfl; have b := (hord j hj1 hjk).2 rfl; omega
    · rw [Lc_ext_rmask hkm _ (by omega), ← hπ, ← ho]
      have hlt : Lc i (flipS S g') < m := by have := Lc_le_two_mul i (flipS S g'); omega
      rw [List.getElem?_take_of_lt hlt, out_get_genuine x (flipS S g') ⟨i, by omega⟩,
        getElem_ofFn_eq x (show i < m by omega)]
  · intro S hS S' hS' heq
    rw [mem_coe, mem_powerset] at hS hS'
    have hval : ∀ (T : Finset ℕ) (i : ℕ) (hi2 : 2 * i + 1 < m),
        flipS T g' ⟨2 * i, by omega⟩ =
          if i ∈ T then g' ⟨2 * i + 1, hi2⟩ else g' ⟨2 * i, by omega⟩ := by
      intro T i hi2
      simp only [flipS, Fin.val_mk, show 2 * i / 2 = i by omega]
      by_cases hT : i ∈ T
      · rw [if_pos hT, if_pos hT]
        congr 1; ext; simp only [partner]; rw [if_pos (by omega)]; exact Nat.mod_eq_of_lt hi2
      · rw [if_neg hT, if_neg hT]
    ext i
    by_cases hiE : i ∈ E
    · have hi' := mem_filter.1 hiE
      rw [mem_range] at hi'
      have hi2 : 2 * i + 1 < m := by omega
      have h2k : 2 * i < k := by omega
      have hfun : rmask hkm (flipS S g') ⟨2 * i, h2k⟩ = rmask hkm (flipS S' g') ⟨2 * i, h2k⟩ :=
        congrFun heq _
      simp only [rmask] at hfun
      have hc : Fin.castLE hkm ⟨2 * i, h2k⟩ = ⟨2 * i, by omega⟩ := Fin.ext rfl
      rw [hc, hval S i hi2, hval S' i hi2] at hfun
      have hpat := (onPair_iff _ _ _ hi2).1 hi'.2
      rcases hQ with rfl | rfl <;> obtain ⟨p1, p2⟩ := hpat <;> rw [p1, p2] at hfun <;>
        by_cases a : i ∈ S <;> by_cases b : i ∈ S' <;> simp [a, b] at hfun ⊢
    · exact ⟨fun h => absurd (hS h) hiE, fun h => absurd (hS' h) hiE⟩

end InfoTheory.PaperProofs.RandomInsertionIidSuboptimality
