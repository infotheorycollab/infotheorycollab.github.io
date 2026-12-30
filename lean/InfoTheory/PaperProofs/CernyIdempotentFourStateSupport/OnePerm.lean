import InfoTheory.PaperProofs.CernyRankTwo
import InfoTheory.PaperProofs.CernyIdempotentFourStateSupport.BoolMat

/-!
# One Arbitrary Permutation Plus Simple Idempotents (Theorem 1)

Formalizes Theorem 1 (`thm:one-perm`) of the paper:
1. Exact Boolean rank formula `L_r(A) = n - r + w_r(D) - 1` for all `1 ≤ r ≤ n`.
2. Synchronization criterion `HasPosCol (bmPow D (schwarzBound n))` and `rt(A) = n - 2 + w_1(D)`.
3. Černý bound `rt(A) ≤ (n - 1)^2` and, for `n ≥ 3`, exact extremal uniqueness of `C_n`
   (including the converse `rt(C_n) = (n - 1)^2`).
-/

namespace InfoTheory.PaperProofs.CernyIdempotentFourStateSupport.OnePerm

open InfoTheory.Problems.CernyConjecture
open InfoTheory.PaperProofs.CernyRankTwo
open InfoTheory.PaperProofs.CernyIdempotentFourStateSupport.BoolMat

/-- A map `g : Fin n → Fin n` is a simple idempotent `e_{u → v}` if `u ≠ v`, `g u = v`,
    and `g z = z` for all `z ≠ u`. -/
def IsSimpleIdempotent {n : ℕ} (g : Fin n → Fin n) : Prop :=
  ∃ u v : Fin n, u ≠ v ∧ g u = v ∧ ∀ z : Fin n, z ≠ u → g z = z

/-- The concrete simple idempotent `e_{u → v}`. -/
def simpleIdemp {n : ℕ} (u v : Fin n) : Fin n → Fin n :=
  fun z => if z = u then v else z

/-- A channel `f : Fin n → Fin k → Fin n` belongs to the one-permutation + simple-idempotent
    class with distinguished permutation `a` (realized by letter `aIdx`) if every letter is
    either `a` or a simple idempotent. -/
structure OnePermSimpleIdemp {n k : ℕ} (f : Fin n → Fin k → Fin n) where
  a : Equiv.Perm (Fin n)
  aIdx : Fin k
  ha : ∀ s : Fin n, f s aIdx = a s
  hletters : ∀ x : Fin k, (∀ s, f s x = a s) ∨ IsSimpleIdempotent (fun s => f s x)

/-- Permutation Boolean matrix `P_{x, y} = 1 ↔ a x = y`. -/
def permMat {n : ℕ} (a : Equiv.Perm (Fin n)) : BoolMat n :=
  fun x y => decide (a x = y)

/-- Single-step reflexive merge matrix: `M_{x, y} = 1` iff `x = y` or some simple idempotent
    letter maps `x ↦ y`. -/
noncomputable def mergeStepMat {n k : ℕ} (f : Fin n → Fin k → Fin n) : BoolMat n :=
  fun x y =>
    @decide (x = y ∨ ∃ idx : Fin k, IsSimpleIdempotent (fun s => f s idx) ∧ f x idx = y)
      (Classical.propDecidable _)

/-- Reflexive-transitive closure `B := (mergeStepMat f)^n` of the simple-idempotent digraph. -/
noncomputable def mergeClosureMat {n k : ℕ} (f : Fin n → Fin k → Fin n) : BoolMat n :=
  bmPow (mergeStepMat f) n

/-- The product Boolean matrix `D := B * P`. -/
noncomputable def prodMat {n k : ℕ} (f : Fin n → Fin k → Fin n) (a : Equiv.Perm (Fin n)) :
    BoolMat n :=
  bmMul (mergeClosureMat f) (permMat a)

/-- Boolean preimage `M⁻¹(S) = {x | ∃ y ∈ S, M x y = true}`. -/
def bmPreimage {n : ℕ} (M : BoolMat n) (S : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun x => ∃ y ∈ S, M x y = true

lemma simpleIdemp_not_bijective {n : ℕ} {g : Fin n → Fin n} (hg : IsSimpleIdempotent g) :
    ¬ Function.Bijective g := by
  obtain ⟨u, v, huv, hgu, hfix⟩ := hg
  intro hbij
  have hgv : g v = v := hfix v huv.symm
  exact huv (hbij.1 (hgu.trans hgv.symm))

lemma simpleIdemp_card_image_ge {n : ℕ} {g : Fin n → Fin n} (hg : IsSimpleIdempotent g)
    (S : Finset (Fin n)) : S.card ≤ (S.image g).card + 1 := by
  classical
  obtain ⟨u, v, _, _, hfix⟩ := hg
  have hsub : S.erase u ⊆ S.image g := by
    intro z hz
    rw [Finset.mem_erase] at hz
    exact Finset.mem_image.mpr ⟨z, hz.2, hfix z hz.1⟩
  have h1 := Finset.card_le_card hsub
  have h2 : S.card ≤ (S.erase u).card + 1 := by
    by_cases hu : u ∈ S
    · rw [Finset.card_erase_of_mem hu]; have := Finset.card_pos.mpr ⟨u, hu⟩; omega
    · rw [Finset.erase_eq_of_notMem hu]; omega
  omega

lemma mergeStepMat_refl {n k : ℕ} (f : Fin n → Fin k → Fin n) (x : Fin n) :
    mergeStepMat f x x = true := by
  simp [mergeStepMat]

lemma bmPow_refl_mono {n : ℕ} {M : BoolMat n} (hrefl : ∀ x, M x x = true)
    {a b : ℕ} (hab : a ≤ b) (x y : Fin n) (h : bmPow M a x y = true) :
    bmPow M b x y = true := by
  have hEq : b = a + (b - a) := by omega
  rw [hEq, bmPow_add, bmMul_apply]
  refine ⟨y, h, ?_⟩
  induction (b - a) with
  | zero => simp [bmPow_zero, bmId_apply]
  | succ r ih => rw [bmPow_succ, bmMul_apply]; exact ⟨y, ih, hrefl y⟩

lemma mergeClosureMat_iff_reachable {n k : ℕ} (f : Fin n → Fin k → Fin n) (x y : Fin n) :
    mergeClosureMat f x y = true ↔ Reachable (mergeStepMat f) x y := by
  constructor
  · intro h; exact ⟨n, h⟩
  · intro h
    obtain ⟨d, hd, hpow⟩ := reachable_le_sub_one h
    exact bmPow_refl_mono (mergeStepMat_refl f) (by omega) x y hpow

lemma mergeClosureMat_refl {n k : ℕ} (f : Fin n → Fin k → Fin n) (x : Fin n) :
    mergeClosureMat f x x = true :=
  (mergeClosureMat_iff_reachable f x x).mpr ⟨0, by simp [bmPow_zero, bmId_apply]⟩

lemma mergeClosureMat_trans {n k : ℕ} (f : Fin n → Fin k → Fin n) {x y z : Fin n}
    (h1 : mergeClosureMat f x y = true) (h2 : mergeClosureMat f y z = true) :
    mergeClosureMat f x z = true := by
  rw [mergeClosureMat_iff_reachable] at h1 h2 ⊢
  obtain ⟨d1, hd1⟩ := h1
  obtain ⟨d2, hd2⟩ := h2
  exact ⟨d1 + d2, by rw [bmPow_add, bmMul_apply]; exact ⟨y, hd1, hd2⟩⟩

lemma mergeClosureMat_mul_self {n k : ℕ} (f : Fin n → Fin k → Fin n) :
    bmMul (mergeClosureMat f) (mergeClosureMat f) = mergeClosureMat f := by
  funext x z
  apply Bool.eq_iff_iff.mpr
  rw [bmMul_apply]
  constructor
  · rintro ⟨y, h1, h2⟩; exact mergeClosureMat_trans f h1 h2
  · intro h; exact ⟨z, h, mergeClosureMat_refl f z⟩

lemma prodMat_hasNoZeroRow {n k : ℕ} (f : Fin n → Fin k → Fin n) (a : Equiv.Perm (Fin n)) :
    HasNoZeroRow (prodMat f a) := by
  intro x
  refine ⟨a x, (bmMul_apply _ _ _ _).mpr ⟨x, mergeClosureMat_refl f x, ?_⟩⟩
  simp [permMat]

/-- **Greedy Backward Expansion Lemma:** For any subset `S ⊆ Fin n`, there exists a word `u`
    of simple idempotents of length `|B⁻¹(S)| - |S|` such that `u.foldl f x ∈ S ↔ x ∈ B⁻¹(S)`. -/
lemma exists_greedy_merge_word {n k : ℕ} (f : Fin n → Fin k → Fin n) (S : Finset (Fin n)) :
    ∃ u : List (Fin k),
      (∀ idx ∈ u, IsSimpleIdempotent (fun s => f s idx)) ∧
      u.length = (bmPreimage (mergeClosureMat f) S).card - S.card ∧
      ∀ x : Fin n, u.foldl f x ∈ S ↔ x ∈ bmPreimage (mergeClosureMat f) S := by
  classical
  -- Strong induction on `d = |B⁻¹(S)| - |S|`
  have hsub : S ⊆ bmPreimage (mergeClosureMat f) S := by
    intro x hx
    simp only [bmPreimage, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨x, hx, mergeClosureMat_refl f x⟩
  suffices ∀ d : ℕ, ∀ S : Finset (Fin n),
      (bmPreimage (mergeClosureMat f) S).card - S.card = d →
      ∃ u : List (Fin k),
        (∀ idx ∈ u, IsSimpleIdempotent (fun s => f s idx)) ∧
        u.length = d ∧
        ∀ x : Fin n, u.foldl f x ∈ S ↔ x ∈ bmPreimage (mergeClosureMat f) S by
    exact this _ S rfl
  intro d
  induction d with
  | zero =>
    intro S hd
    have hsubS : S ⊆ bmPreimage (mergeClosureMat f) S := by
      intro x hx
      simp only [bmPreimage, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨x, hx, mergeClosureMat_refl f x⟩
    have hEq : S = bmPreimage (mergeClosureMat f) S :=
      Finset.eq_of_subset_of_card_le hsubS (by omega)
    refine ⟨[], (fun _ h => by cases h), rfl, fun x => ?_⟩
    rw [List.foldl_nil, ← hEq]
  | succ d ih =>
    intro S hd
    have hsubS : S ⊆ bmPreimage (mergeClosureMat f) S := by
      intro x hx
      simp only [bmPreimage, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨x, hx, mergeClosureMat_refl f x⟩
    have hne : S ≠ bmPreimage (mergeClosureMat f) S := by
      intro hEq; rw [← hEq] at hd; omega
    obtain ⟨x0, hx0_pre, hx0_not⟩ : ∃ x0, x0 ∈ bmPreimage (mergeClosureMat f) S ∧ x0 ∉ S := by
      by_contra h; push Not at h
      exact hne (Finset.Subset.antisymm hsubS h)
    simp only [bmPreimage, Finset.mem_filter, Finset.mem_univ, true_and] at hx0_pre
    obtain ⟨y0, hy0, hreach⟩ := hx0_pre
    rw [mergeClosureMat_iff_reachable] at hreach
    -- Find a single-step merge edge `x' → y'` with `x' ∉ S` and `y' ∈ S`
    have hedge : ∃ x' y' : Fin n, x' ∉ S ∧ y' ∈ S ∧ mergeStepMat f x' y' = true := by
      have hex : ∃ t, ∃ y ∈ S, bmPow (mergeStepMat f) t x0 y = true := by
        obtain ⟨t, ht⟩ := hreach; exact ⟨t, y0, hy0, ht⟩
      set t := Nat.find hex
      obtain ⟨y', hy', hpow⟩ := Nat.find_spec hex
      change bmPow (mergeStepMat f) t x0 y' = true at hpow
      have ht_pos : 1 ≤ t := by
        by_contra h0
        have ht0 : t = 0 := by omega
        rw [ht0, bmPow_zero, bmId_apply] at hpow
        exact hx0_not (hpow ▸ hy')
      have hEq : t = (t - 1) + 1 := by omega
      rw [hEq, bmPow_succ, bmMul_apply] at hpow
      obtain ⟨x', hx'pow, hx'y'⟩ := hpow
      have hx'not : x' ∉ S := fun hx' => Nat.find_min hex (by omega) ⟨x', hx', hx'pow⟩
      exact ⟨x', y', hx'not, hy', hx'y'⟩
    obtain ⟨x', y', hx'not, hy'S, hstep⟩ := hedge
    -- Extract the simple idempotent letter `idx` mapping `x' ↦ y'`
    have hne_xy : x' ≠ y' := fun h => hx'not (h ▸ hy'S)
    simp only [mergeStepMat, decide_eq_true_eq] at hstep
    obtain ⟨idx, hsimp, hfx'⟩ := hstep.resolve_left hne_xy
    obtain ⟨u0, v0, huv0, hfu0, hfix0⟩ := hsimp
    have hx'eq : x' = u0 := by
      by_contra hne'
      exact hne_xy ((hfix0 x' hne').symm.trans hfx')
    rcases hx'eq with rfl
    have hy'eq : y' = v0 := hfx'.symm.trans hfu0
    rcases hy'eq with rfl
    -- Define `S1 := insert x' S`
    let S1 := insert x' S
    have hpre_eq : bmPreimage (mergeClosureMat f) S1 = bmPreimage (mergeClosureMat f) S := by
      ext z
      simp only [bmPreimage, Finset.mem_filter, Finset.mem_univ, true_and, S1, Finset.mem_insert]
      constructor
      · rintro ⟨w, hwu | hwS, hzw⟩
        · rw [hwu] at hzw
          have huv_cl : mergeClosureMat f x' y' = true := by
            rw [mergeClosureMat_iff_reachable]
            refine ⟨1, ?_⟩
            rw [bmPow_one]
            simp only [mergeStepMat, decide_eq_true_eq]
            right; exact ⟨idx, ⟨x', y', huv0, hfu0, hfix0⟩, hfu0⟩
          exact ⟨y', hy'S, mergeClosureMat_trans f hzw huv_cl⟩
        · exact ⟨w, hwS, hzw⟩
      · rintro ⟨w, hwS, hzw⟩; exact ⟨w, Or.inr hwS, hzw⟩
    have hS1_card : S1.card = S.card + 1 := Finset.card_insert_of_notMem hx'not
    have hsub_card : S.card < (bmPreimage (mergeClosureMat f) S).card := by
      have := Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hsubS, hne⟩); omega
    obtain ⟨u1, hu1_simp, hu1_len, hu1_pre⟩ :=
      ih S1 (by rw [hpre_eq, hS1_card, ← Nat.sub_sub, hd, Nat.add_sub_cancel])
    refine ⟨u1 ++ [idx], ?_, by simp [hu1_len], fun x => ?_⟩
    · intro j hj
      rw [List.mem_append, List.mem_singleton] at hj
      rcases hj with hj | rfl
      · exact hu1_simp j hj
      · exact ⟨x', y', huv0, hfu0, hfix0⟩
    · rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ← hpre_eq, ← hu1_pre]
      set q := u1.foldl f x
      by_cases hqu : q = x'
      · rw [hqu, hfx']; simp only [S1, Finset.mem_insert, true_or, iff_true]; exact hy'S
      · simp [S1, hfix0 q hqu, hqu]

/-- **Theorem 1(1), lower bound:** Every word `w` of rank `|imgSet f w| ≤ r` uses at least
    `n - r` merge letters and has `T + 1` covering all rows of `D^(T+1)` by `|imgSet f w| ≤ r`
    columns, where `T` is the number of permutation-letter occurrences in `w`. -/
theorem one_perm_lower_bound {n k : ℕ} {f : Fin n → Fin k → Fin n}
    (h : OnePermSimpleIdemp f) {w : List (Fin k)} {r : ℕ} (hr : (imgSet f w).card ≤ r) :
    ∃ T : ℕ, ∃ Y : Finset (Fin n),
      Y.card ≤ r ∧
      RowCoveredBy (bmPow (prodMat f h.a) (T + 1)) Y ∧
      n - r + T ≤ w.length := by
  classical
  -- Track `T` (number of non-merge letters, i.e., `a`-letters) and `M` (number of merge letters)
  let isMerge : Fin k → Bool := fun x =>
    @decide (IsSimpleIdempotent (fun s => f s x)) (Classical.propDecidable _)
  let T := w.countP (fun x => !isMerge x)
  let M := w.countP isMerge
  have hTM : T + M = w.length := by
    have hlen := List.length_eq_countP_add_countP (p := isMerge) (l := w)
    have hceq : (fun a => decide (¬ isMerge a = true)) = (fun x => !isMerge x) :=
      funext fun x => by cases isMerge x <;> rfl
    rw [hceq] at hlen
    dsimp only [T, M]; omega
  -- Rank drop bound: `n - |imgSet f w| ≤ M`
  have hM_ge : n - (imgSet f w).card ≤ M := by
    suffices ∀ u : List (Fin k), n ≤ (imgSet f u).card + u.countP isMerge by
      have := this w; omega
    intro u
    induction u using List.reverseRecOn with
    | nil =>
      have : imgSet f [] = Finset.univ := by ext q; simp [imgSet]
      simp [this]
    | append_singleton u x ih =>
      rw [List.countP_append, List.countP_singleton]
      have h1 : imgSet f (u ++ [x]) = (imgSet f u).image (fun s => f s x) := by
        simpa [List.foldl] using imgSet_append f u [x]
      rw [h1]
      rcases h.hletters x with ha | hsimp
      · -- Permutation preserves cardinality
        have hEq : ((imgSet f u).image fun s => f s x).card = (imgSet f u).card := by
          have : (fun s => f s x) = h.a := funext ha
          rw [this, Finset.card_image_of_injective _ h.a.injective]
        rw [hEq]; omega
      · -- Simple idempotent drops cardinality by at most 1
        have hm : isMerge x = true := by simp [isMerge, hsimp]
        rw [hm]
        simp only [↓reduceIte]
        have hdrop := simpleIdemp_card_image_ge hsimp (imgSet f u)
        omega
  -- Trajectory bound: for every `s`, `(D^T * B)_{s, w.foldl f s} = true`
  have htraj : ∀ u : List (Fin k), ∀ s : Fin n,
      bmMul (bmPow (prodMat f h.a) (u.countP (fun x => !isMerge x))) (mergeClosureMat f)
        s (u.foldl f s) = true := by
    intro u
    induction u using List.reverseRecOn with
    | nil =>
      intro s
      simp only [List.countP_nil, bmPow_zero, bmId_mul, List.foldl_nil]
      exact mergeClosureMat_refl f s
    | append_singleton u x ih =>
      intro s
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.countP_append,
        List.countP_singleton]
      set q := u.foldl f s
      set t := u.countP (fun y => !isMerge y)
      have hih := ih s
      rcases h.hletters x with ha | hsimp
      · -- `x` is permutation `a`, so `isMerge x = false`
        have hm : isMerge x = false := by
          simp only [isMerge, decide_eq_false_iff_not]
          intro hs
          have : (fun s => f s x) = h.a := funext ha
          rw [this] at hs
          exact simpleIdemp_not_bijective hs h.a.bijective
        rw [hm]
        simp only [Bool.not_false, ↓reduceIte, ha q]
        rw [bmPow_succ, bmMul_apply]
        refine ⟨h.a q, ?_, mergeClosureMat_refl f (h.a q)⟩
        rw [bmMul_apply] at hih
        obtain ⟨z, htz, hzq⟩ := hih
        rw [bmMul_apply]
        refine ⟨z, htz, ?_⟩
        rw [prodMat, bmMul_apply]
        exact ⟨q, hzq, by simp [permMat]⟩
      · -- `x` is a simple idempotent, so `isMerge x = true`
        have hm : isMerge x = true := by simp [isMerge, hsimp]
        rw [hm]
        simp only [Bool.not_true, ↓reduceIte, add_zero]
        rw [bmMul_apply] at hih ⊢
        obtain ⟨z, htz, hzq⟩ := hih
        refine ⟨z, htz, mergeClosureMat_trans f hzq ?_⟩
        rw [mergeClosureMat_iff_reachable]
        refine ⟨1, ?_⟩
        rw [bmPow_one]
        simp only [mergeStepMat, decide_eq_true_eq]
        right; exact ⟨x, hsimp, rfl⟩
  -- Multiply on the right by `P`: `D^{T+1}_{s, a (w.foldl f s)} = true`
  refine ⟨T, (imgSet f w).image h.a, ?_, ?_, by omega⟩
  · exact Finset.card_image_le.trans hr
  · intro s
    refine ⟨h.a (w.foldl f s), Finset.mem_image.mpr ⟨w.foldl f s, (mem_imgSet f).mpr ⟨s, rfl⟩, rfl⟩, ?_⟩
    have ht := htraj w s
    rw [bmMul_apply] at ht
    obtain ⟨z, htz, hzq⟩ := ht
    rw [bmPow_succ, bmMul_apply]
    refine ⟨z, htz, ?_⟩
    rw [prodMat, bmMul_apply]
    exact ⟨w.foldl f s, hzq, by simp [permMat]⟩

/-- **Theorem 1(1), upper bound:** If `1 ≤ k` and `Y` covers all rows of `D^k`, then there
    exists a word `w` of length `n - |Y| + k - 1` with `imgSet f w ⊆ Y.image a⁻¹`
    (hence `|imgSet f w| ≤ |Y|`). -/
theorem one_perm_upper_bound {n k : ℕ} {f : Fin n → Fin k → Fin n}
    (h : OnePermSimpleIdemp f) {m : ℕ} (hm : 1 ≤ m) {Y : Finset (Fin n)}
    (hcov : RowCoveredBy (bmPow (prodMat f h.a) m) Y) :
    ∃ w : List (Fin k),
      (imgSet f w).card ≤ Y.card ∧
      w.length = n - Y.card + (m - 1) := by
  classical
  -- Backward induction over `T` stages: given `S`, produce word `w` of length
  -- `|(D^T * B)⁻¹(S)| - |S| + T` with `∀ x, w.foldl f x ∈ S ↔ x ∈ (D^T * B)⁻¹(S)`.
  have hstage : ∀ (T : ℕ) (S : Finset (Fin n)),
      ∃ w : List (Fin k),
        w.length = (bmPreimage (bmMul (bmPow (prodMat f h.a) T) (mergeClosureMat f)) S).card - S.card + T ∧
        ∀ x : Fin n, w.foldl f x ∈ S ↔
          x ∈ bmPreimage (bmMul (bmPow (prodMat f h.a) T) (mergeClosureMat f)) S := by
    intro T
    induction T with
    | zero =>
      intro S
      simp only [bmPow_zero, bmId_mul, add_zero]
      obtain ⟨u, _, hlen, hpre⟩ := exists_greedy_merge_word f S
      exact ⟨u, hlen, hpre⟩
    | succ T ih =>
      intro S
      obtain ⟨u0, _, hu0_len, hu0_pre⟩ := exists_greedy_merge_word f S
      let S' := bmPreimage (mergeClosureMat f) S
      let S1 := S'.image h.a.symm
      have hS1_card : S1.card = S'.card := Finset.card_image_of_injective _ h.a.symm.injective
      obtain ⟨w1, hw1_len, hw1_pre⟩ := ih S1
      -- Check preimage identity: `(D^T * B)⁻¹(S1) = (D^{T+1} * B)⁻¹(S)`
      have hpre_eq :
          bmPreimage (bmMul (bmPow (prodMat f h.a) T) (mergeClosureMat f)) S1 =
          bmPreimage (bmMul (bmPow (prodMat f h.a) (T + 1)) (mergeClosureMat f)) S := by
        ext x
        simp only [bmPreimage, Finset.mem_filter, Finset.mem_univ, true_and, S1, Finset.mem_image,
          S', bmMul_apply]
        constructor
        · rintro ⟨q, ⟨z, ⟨y, hyS, hzy⟩, rfl⟩, w, hTw, hwq⟩
          refine ⟨y, hyS, z, ?_, hzy⟩
          rw [bmPow_succ, bmMul_apply]
          refine ⟨w, hTw, ?_⟩
          rw [prodMat, bmMul_apply]
          exact ⟨h.a.symm z, hwq, by simp [permMat]⟩
        · rintro ⟨y, hyS, z, hT1z, hzy⟩
          rw [bmPow_succ, bmMul_apply] at hT1z
          obtain ⟨w, hTw, hDz⟩ := hT1z
          rw [prodMat, bmMul_apply] at hDz
          obtain ⟨q, hwq, hqz⟩ := hDz
          simp only [permMat, decide_eq_true_eq] at hqz
          refine ⟨q, ⟨z, ⟨y, hyS, hzy⟩, by rw [← hqz, Equiv.symm_apply_apply]⟩, w, hTw, hwq⟩
      have hsub1 : S.card ≤ S'.card := Finset.card_le_card (fun z hz => by
        simp only [S', bmPreimage, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨z, hz, mergeClosureMat_refl f z⟩)
      have hsub2 : S'.card ≤ (bmPreimage (bmMul (bmPow (prodMat f h.a) (T + 1)) (mergeClosureMat f)) S).card := by
        rw [← hpre_eq, ← hS1_card]
        -- Since `D^T * B` has no zero row? Actually `S1 ⊆ (D^T * B)⁻¹(S1)` is false, wait:
        -- `|S1| ≤ |(D^T * B)⁻¹(S1)|` holds because `w1.foldl f` maps `(D^T * B)⁻¹(S1)` onto `S1`?
        -- Even simpler: `|S1| = |S'| ≤ |(D^T * B)⁻¹(S1)|` because `D^T * B ≥ P^T` is a bijection on rows!
        have hinj : Function.Injective (fun s => (h.a.symm^[T]) s) :=
          (h.a.symm.injective).iterate T
        have hmaps : ∀ z ∈ S1, (h.a.symm^[T]) z ∈
            bmPreimage (bmMul (bmPow (prodMat f h.a) T) (mergeClosureMat f)) S1 := by
          intro z hz
          simp only [bmPreimage, Finset.mem_filter, Finset.mem_univ, true_and, bmMul_apply]
          refine ⟨z, hz, z, ?_, mergeClosureMat_refl f z⟩
          -- `bmPow D T (a⁻¹^T z) z = true`
          have hP : ∀ (t : ℕ) (q : Fin n), bmPow (prodMat f h.a) t ((h.a.symm^[t]) q) q = true := by
            intro t
            induction t with
            | zero => intro q; simp [bmPow_zero, bmId_apply]
            | succ t iht =>
              intro q
              rw [bmPow_succ, bmMul_apply]
              refine ⟨h.a.symm q, ?_, ?_⟩
              · rw [Function.iterate_succ_apply]; exact iht (h.a.symm q)
              · rw [prodMat, bmMul_apply]
                exact ⟨h.a.symm q, mergeClosureMat_refl f _, by simp [permMat]⟩
          exact hP T z
        have := Finset.card_le_card_of_injOn (fun s => (h.a.symm^[T]) s)
          (s := S1) (t := bmPreimage (bmMul (bmPow (prodMat f h.a) T) (mergeClosureMat f)) S1)
          hmaps hinj.injOn
        exact this
      refine ⟨w1 ++ [h.aIdx] ++ u0, ?_, fun x => ?_⟩
      · simp only [List.length_append, List.length_singleton, hw1_len, hu0_len, hpre_eq, hS1_card]
        dsimp only [S'] at hsub1 hsub2 ⊢
        omega
      · rw [List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil, h.ha, hu0_pre]
        rw [← hpre_eq, ← hw1_pre]
        simp only [S1, S', Finset.mem_image]
        constructor
        · intro hmem
          exact ⟨h.a (w1.foldl f x), hmem, Equiv.symm_apply_apply _ _⟩
        · rintro ⟨z, hz, hEq⟩
          have : h.a (w1.foldl f x) = z := by rw [← hEq, Equiv.apply_symm_apply]
          rwa [this]
  -- Apply `hstage` with `T = m - 1` and `S0 = Y.image a.symm`
  let S0 := Y.image h.a.symm
  have hS0_card : S0.card = Y.card := Finset.card_image_of_injective _ h.a.symm.injective
  obtain ⟨w, hw_len, hw_pre⟩ := hstage (m - 1) S0
  -- Show `(D^{m-1} * B)⁻¹(S0) = univ`
  have huniv : bmPreimage (bmMul (bmPow (prodMat f h.a) (m - 1)) (mergeClosureMat f)) S0 = Finset.univ := by
    ext x
    simp only [bmPreimage, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, S0,
      Finset.mem_image, bmMul_apply]
    obtain ⟨y, hyY, hxy⟩ := hcov x
    have hmEq : m = (m - 1) + 1 := by omega
    rw [hmEq, bmPow_succ, bmMul_apply] at hxy
    obtain ⟨z, hxz, hzy⟩ := hxy
    rw [prodMat, bmMul_apply] at hzy
    obtain ⟨q, hzq, hqy⟩ := hzy
    simp only [permMat, decide_eq_true_eq] at hqy
    exact ⟨q, ⟨y, hyY, by rw [← hqy, Equiv.symm_apply_apply]⟩, z, hxz, hzq⟩
  refine ⟨w, ?_, ?_⟩
  · have hsub : imgSet f w ⊆ S0 := by
      intro q hq
      rcases (mem_imgSet f).mp hq with ⟨s, rfl⟩
      exact (hw_pre s).mpr (huniv ▸ Finset.mem_univ s)
    exact (Finset.card_le_card hsub).trans (le_of_eq hS0_card)
  · rw [hw_len, huniv, Finset.card_univ, Fintype.card_fin, hS0_card]

/-- **Theorem 1(2) & (3), Černý bound:** For `n ≥ 2`, `f` is synchronizing iff
    `HasPosCol (bmPow (prodMat f h.a) (schwarzBound n))`, in which case
    `∃ w, IsResetSequence f w ∧ w.length ≤ (n - 1)^2`. -/
theorem sync_iff_posCol_schwarz {n k : ℕ} (hn : 2 ≤ n) {f : Fin n → Fin k → Fin n}
    (h : OnePermSimpleIdemp f) :
    (∃ w : List (Fin k), IsResetSequence f w) ↔
      HasPosCol (bmPow (prodMat f h.a) (schwarzBound n)) := by
  constructor
  · rintro ⟨w, hw⟩
    have hcard : (imgSet f w).card ≤ 1 := (isReset_iff_card_le_one f).mp hw
    obtain ⟨T, Y, hYcard, hcov, _⟩ := one_perm_lower_bound h hcard
    have hYnonempty : Y.Nonempty := by
      obtain ⟨y, hy, _⟩ := hcov ⟨0, by omega⟩
      exact ⟨y, hy⟩
    have hY1 : Y.card = 1 := le_antisymm hYcard (Finset.card_pos.mpr hYnonempty)
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hY1
    have hpos : HasPosCol (bmPow (prodMat f h.a) (T + 1)) := by
      refine ⟨v, fun u => ?_⟩
      obtain ⟨y, hy, huy⟩ := hcov u
      rw [Finset.mem_singleton] at hy; exact hy ▸ huy
    obtain ⟨m, _, hmle, v', hv'⟩ :=
      posColExp_le hn (prodMat_hasNoZeroRow f h.a) ⟨T + 1, by omega, hpos⟩
    exact ⟨v', posCol_mono (prodMat_hasNoZeroRow f h.a) hv' hmle⟩
  · rintro ⟨v, hv⟩
    have hsch : 1 ≤ schwarzBound n := by unfold schwarzBound; omega
    have hcov : RowCoveredBy (bmPow (prodMat f h.a) (schwarzBound n)) {v} := fun u =>
      ⟨v, Finset.mem_singleton_self v, hv u⟩
    obtain ⟨w, hcard, _⟩ := one_perm_upper_bound h hsch hcov
    rw [Finset.card_singleton] at hcard
    exact ⟨w, (isReset_iff_card_le_one f).mpr hcard⟩

/-- **Theorem 1(3), Černý bound for one permutation + arbitrary simple idempotents.** -/
theorem cerny_of_one_perm_simple_idemp {n k : ℕ} {f : Fin n → Fin k → Fin n}
    (h : OnePermSimpleIdemp f) (hsync : ∃ w : List (Fin k), IsResetSequence f w) :
    ∃ w : List (Fin k), IsResetSequence f w ∧ w.length ≤ (n - 1) ^ 2 := by
  by_cases hn : n < 2
  · refine ⟨[], fun s t => Fin.ext (by omega), Nat.zero_le _⟩
  have hn2 : 2 ≤ n := by omega
  obtain ⟨v, hv⟩ := (sync_iff_posCol_schwarz hn2 h).mp hsync
  have hsch : 1 ≤ schwarzBound n := by unfold schwarzBound; omega
  have hcov : RowCoveredBy (bmPow (prodMat f h.a) (schwarzBound n)) {v} := fun u =>
    ⟨v, Finset.mem_singleton_self v, hv u⟩
  obtain ⟨w, hcard, hlen⟩ := one_perm_upper_bound h hsch hcov
  rw [Finset.card_singleton] at hcard hlen
  refine ⟨w, (isReset_iff_card_le_one f).mpr hcard, ?_⟩
  have hEq := add_schwarzBound_eq_sq hn2
  omega

/-- Helper: if `n ≥ 3` and a permutation `a` on `Fin n` has no cycle of length `1 ≤ s ≤ n - 2`,
    then `a` is a single `n`-cycle (i.e., `∀ x y, ∃ t < n, a^[t] x = y`). -/
lemma single_cycle_of_no_short_cycle {n : ℕ} (hn : 3 ≤ n) (a : Equiv.Perm (Fin n))
    (hno : ∀ s, 1 ≤ s → s ≤ n - 2 → ∀ x : Fin n, a^[s] x ≠ x) :
    ∀ x y : Fin n, ∃ t < n, (a^[t]) x = y := by
  intro x
  -- Show `Finset.univ.image (fun t : Fin n => a^[t.1] x) = Finset.univ` by injectivity
  have hinj : Function.Injective (fun t : Fin n => (a^[t.1]) x) := by
    intro i j hij
    by_contra hne
    wlog hlt : i.1 < j.1 generalizing i j
    · exact this hij.symm (Ne.symm hne) (by omega)
    have hfix : (a^[j.1 - i.1]) x = x := by
      have h1 : (a^[i.1]) ((a^[j.1 - i.1]) x) = (a^[i.1]) x := by
        rw [← Function.iterate_add_apply, show i.1 + (j.1 - i.1) = j.1 by omega]
        exact hij.symm
      exact (a.injective.iterate i.1) h1
    by_cases hle : j.1 - i.1 ≤ n - 2
    · exact hno (j.1 - i.1) (by omega) hle x hfix
    · -- `j.1 - i.1 = n - 1`, so `i.1 = 0, j.1 = n - 1`, meaning `a^[n - 1] x = x`
      -- Then the orbit of `x` has size `n - 1`, so the remaining vertex `z` is a fixed point (`s = 1 ≤ n - 2`)!
      have hlen : j.1 - i.1 = n - 1 := by omega
      have horb : (Finset.univ.image (fun t : Fin (n - 1) => (a^[t.1]) x)).card ≤ n - 1 := by
        calc _ ≤ (Finset.univ : Finset (Fin (n - 1))).card := Finset.card_image_le
          _ = n - 1 := by simp
      have hnotuniv : Finset.univ.image (fun t : Fin (n - 1) => (a^[t.1]) x) ≠ Finset.univ := by
        intro hEq; rw [hEq] at horb; simp at horb; omega
      obtain ⟨z, hz⟩ : ∃ z : Fin n, z ∉ Finset.univ.image (fun t : Fin (n - 1) => (a^[t.1]) x) := by
        by_contra hall; push_neg at hall
        exact hnotuniv (Finset.eq_univ_iff_forall.mpr hall)
      -- `a` maps the orbit of `x` (which has size `≤ n - 1` and is closed under `a` since `a^[n-1] x = x`) into itself
      have horb_closed : ∀ y ∈ Finset.univ.image (fun t : Fin (n - 1) => (a^[t.1]) x),
          a y ∈ Finset.univ.image (fun t : Fin (n - 1) => (a^[t.1]) x) := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨t, _, rfl⟩
        rw [← Function.iterate_succ_apply' a t.1 x]
        by_cases ht : t.1 + 1 < n - 1
        · exact Finset.mem_image.mpr ⟨⟨t.1 + 1, ht⟩, Finset.mem_univ _, rfl⟩
        · have htEq : t.1 + 1 = n - 1 := by omega
          have hfix' : (a^[n - 1]) x = x := hlen ▸ hfix
          rw [Nat.succ_eq_add_one, htEq, hfix']
          exact Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
      -- Since `a` is injective on `Fin n` and maps the orbit into itself, `a z ∉ orbit`
      have haz_not : a z ∉ Finset.univ.image (fun t : Fin (n - 1) => (a^[t.1]) x) := by
        intro hmem
        -- Bijection on the orbit implies `a z = a y` for some `y ∈ orbit`
        have hbij_orb : Finset.univ.image (fun t : Fin (n - 1) => (a^[t.1]) x) =
            (Finset.univ.image (fun t : Fin (n - 1) => (a^[t.1]) x)).image a := by
          symm
          apply Finset.eq_of_subset_of_card_le
          · intro w hw
            rcases Finset.mem_image.mp hw with ⟨y, hy, rfl⟩
            exact horb_closed y hy
          · rw [Finset.card_image_of_injective _ a.injective]
        rw [hbij_orb] at hmem
        rcases Finset.mem_image.mp hmem with ⟨y, hy, hyz⟩
        exact hz (a.injective hyz ▸ hy)
      -- Moreover `|orbit| = n - 1` (since `i ↦ a^[i] x` is injective on `Fin (n - 1)` by `hno`)
      have horb_inj : Function.Injective (fun t : Fin (n - 1) => (a^[t.1]) x) := by
        intro p q hpq
        by_contra hne'
        wlog hlt' : p.1 < q.1 generalizing p q
        · exact this hpq.symm (Ne.symm hne') (by omega)
        have hfix' : (a^[q.1 - p.1]) x = x := by
          have h1 : (a^[p.1]) ((a^[q.1 - p.1]) x) = (a^[p.1]) x := by
            rw [← Function.iterate_add_apply, show p.1 + (q.1 - p.1) = q.1 by omega]
            exact hpq.symm
          exact (a.injective.iterate p.1) h1
        exact hno (q.1 - p.1) (by omega) (by omega) x hfix'
      have horb_card : (Finset.univ.image (fun t : Fin (n - 1) => (a^[t.1]) x)).card = n - 1 := by
        rw [Finset.card_image_of_injective _ horb_inj]; simp
      -- So `z` is the UNIQUE element outside the orbit, forcing `a z = z`!
      have haz_eq : a z = z := by
        by_contra hne'
        have hsub : insert z (insert (a z) (Finset.univ.image (fun t : Fin (n - 1) => (a^[t.1]) x))) ⊆ Finset.univ :=
          Finset.subset_univ _
        have hc := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (by simp [Ne.symm hne', hz]),
          Finset.card_insert_of_notMem haz_not, horb_card] at hc
        simp at hc; omega
      exact hno 1 (by omega) (by omega) z (by simpa using haz_eq)
  have hsurj : Function.Surjective (fun t : Fin n => (a^[t.1]) x) :=
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩).2
  intro y
  obtain ⟨t, ht⟩ := hsurj y
  exact ⟨t.1, t.2, ht⟩

/-- **Theorem 1(3), uniqueness of `C_n` (forward direction):**
    For `n ≥ 3`, if `rt(A) = (n - 1)^2` (i.e., no reset word has length `< (n - 1)^2`),
    then `a` is a single `n`-cycle and there exists a unique `p : Fin n` such that every
    simple idempotent letter in `f` is `e_{p → a p}`. -/
theorem extremal_implies_cerny_cycle {n k : ℕ} (hn : 3 ≤ n) {f : Fin n → Fin k → Fin n}
    (h : OnePermSimpleIdemp f)
    (hsync : ∃ w : List (Fin k), IsResetSequence f w)
    (hext : ∀ w : List (Fin k), IsResetSequence f w → (n - 1) ^ 2 ≤ w.length) :
    (∀ x y : Fin n, ∃ t < n, (h.a^[t]) x = y) ∧
    ∃ p : Fin n,
      (∃ idx : Fin k, ∀ z : Fin n, f z idx = simpleIdemp p (h.a p) z) ∧
      ∀ idx : Fin k, IsSimpleIdempotent (fun s => f s idx) →
        ∀ z : Fin n, f z idx = simpleIdemp p (h.a p) z := by
  classical
  have hn2 : 2 ≤ n := by omega
  set D := prodMat f h.a
  have hDnz : HasNoZeroRow D := prodMat_hasNoZeroRow f h.a
  have hDpos : ∃ m ≥ 1, HasPosCol (bmPow D m) :=
    ⟨schwarzBound n, by unfold schwarzBound; omega, (sync_iff_posCol_schwarz hn2 h).mp hsync⟩
  -- Helper: no power `m < schwarzBound n` has an all-ones column
  have hno_short_pos : ∀ m, 1 ≤ m → m < schwarzBound n → ¬ HasPosCol (bmPow D m) := by
    intro m hm1 hmlt ⟨v, hv⟩
    have hcov : RowCoveredBy (bmPow D m) {v} := fun u => ⟨v, Finset.mem_singleton_self v, hv u⟩
    obtain ⟨w, hcard, hlen⟩ := one_perm_upper_bound h hm1 hcov
    rw [Finset.card_singleton] at hcard hlen
    have hge := hext w ((isReset_iff_card_le_one f).mpr hcard)
    have hEq := add_schwarzBound_eq_sq hn2
    omega
  -- By Lemma 1(2), `D` must be strongly connected
  have hDsc : IsStronglyConnected D := by
    by_contra hred
    obtain ⟨m, hm1, hmlt, hpos⟩ := posColExp_lt_of_reducible hn hred hDnz hDpos
    exact hno_short_pos m hm1 hmlt hpos
  -- By Lemma 1(3), `D` has no directed cycle of length `1 ≤ s ≤ n - 2`
  have hDno_cycle : ∀ s, 1 ≤ s → s ≤ n - 2 → ∀ x : Fin n, bmPow D s x x = false := by
    intro s hs1 hsn x
    by_contra htrue
    have hx : bmPow D s x x = true := by cases hval : bmPow D s x x <;> simp_all
    obtain ⟨m, hm1, hmlt, hpos⟩ := posColExp_lt_of_short_cycle hn hDsc hDnz hDpos hs1 hsn ⟨x, hx⟩
    exact hno_short_pos m hm1 hmlt hpos
  -- Since `P ≤ D`, `bmPow D s x (a^[s] x) = true` for all `s, x`
  have hP_le_D : ∀ s x, bmPow D s x ((h.a^[s]) x) = true := by
    intro s
    induction s with
    | zero => intro x; simp [bmPow_zero, bmId_apply]
    | succ s ih =>
      intro x
      rw [bmPow_succ, bmMul_apply]
      refine ⟨(h.a^[s]) x, ih x, ?_⟩
      dsimp only [D]
      rw [prodMat, bmMul_apply]
      exact ⟨(h.a^[s]) x, mergeClosureMat_refl f _, by simp [permMat, Function.iterate_succ_apply']⟩
  -- Hence `a` has no cycle of length `1 ≤ s ≤ n - 2`, so `a` is a single `n`-cycle
  have hcycle : ∀ x y : Fin n, ∃ t < n, (h.a^[t]) x = y := by
    apply single_cycle_of_no_short_cycle hn h.a
    intro s hs1 hsn x hfix
    have h1 := hP_le_D s x
    rw [hfix, hDno_cycle s hs1 hsn x] at h1
    exact absurd h1 (by decide)
  -- Also `a^[n] x = x` for all `x` (since `a` is a single `n`-cycle)
  have hcycle_ord : ∀ x : Fin n, (h.a^[n]) x = x := by
    intro x
    -- `t ↦ a^[t] x` on `Fin n` is surjective hence bijective, so `a^[n] x = a^[r] x` for some `r < n`
    obtain ⟨r, hr, hEq⟩ := hcycle x ((h.a^[n]) x)
    by_cases hr0 : r = 0
    · simpa [hr0] using hEq.symm
    · exfalso
      have hfix : (h.a^[n - r]) x = x := by
        have h1 : (h.a^[r]) ((h.a^[n - r]) x) = (h.a^[r]) x := by
          rw [← Function.iterate_add_apply, show r + (n - r) = n by omega, ← hEq]
        exact (h.a.injective.iterate r) h1
      by_cases hle : n - r ≤ n - 2
      · have h1 := hP_le_D (n - r) x
        rw [hfix, hDno_cycle (n - r) (by omega) hle x] at h1
        exact absurd h1 (by decide)
      · -- `n - r = n - 1`, so `r = 1` and `a^[n-1] x = x`; impossible since `t ↦ a^[t] x` is bijective on `Fin n`
        have hr1 : r = 1 := by omega
        have hinj : Function.Injective (fun t : Fin n => (h.a^[t.1]) x) := by
          have hsurj : Function.Surjective (fun t : Fin n => (h.a^[t.1]) x) := fun y =>
            let ⟨t, ht, hty⟩ := hcycle x y; ⟨⟨t, ht⟩, hty⟩
          exact ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, rfl⟩).1
        have h0n : (⟨0, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
          hinj (by simpa [hr1] using hfix.symm)
        simp [Fin.ext_iff] at h0n; omega
  -- Every simple idempotent `e_{u → v}` must have `v = a u`
  have hstep_one : ∀ idx : Fin k, IsSimpleIdempotent (fun s => f s idx) →
      ∃ p : Fin n, ∀ z : Fin n, f z idx = simpleIdemp p (h.a p) z := by
    intro idx hsimp
    obtain ⟨u, v, huv, hfu, hfix⟩ := hsimp
    obtain ⟨d, hd, hdv⟩ := hcycle u v
    have hd_pos : 1 ≤ d := by
      by_contra h0; have hd0 : d = 0 := by omega
      rw [hd0] at hdv; exact huv hdv
    -- `D` has edge `u → a v = a^[d+1] u`
    have hDuv : D u (h.a v) = true := by
      dsimp only [D]
      rw [prodMat, bmMul_apply]
      refine ⟨v, ?_, by simp [permMat]⟩
      rw [mergeClosureMat_iff_reachable]
      refine ⟨1, ?_⟩
      rw [bmPow_one]
      simp only [mergeStepMat, decide_eq_true_eq]
      right; exact ⟨idx, ⟨u, v, huv, hfu, hfix⟩, hfu⟩
    -- Followed by `n - d - 1` steps of `a` gives a cycle of length `n - d` in `D`
    have hcy_nd : bmPow D (n - d) u u = true := by
      have hEq : n - d = 1 + (n - d - 1) := by omega
      rw [hEq, bmPow_add, bmPow_one, bmMul_apply]
      refine ⟨h.a v, hDuv, ?_⟩
      have hreach := hP_le_D (n - d - 1) (h.a v)
      have hdest : (h.a^[n - d - 1]) (h.a v) = u := by
        rw [← hdv, ← Function.iterate_succ_apply' h.a d u, Nat.succ_eq_add_one,
          ← Function.iterate_add_apply, show (n - d - 1) + (d + 1) = n by omega, hcycle_ord u]
      rwa [hdest] at hreach
    have hd_eq1 : d = 1 := by
      by_contra hne1
      have hle : n - d ≤ n - 2 := by omega
      rw [hDno_cycle (n - d) (by omega) hle u] at hcy_nd
      exact absurd hcy_nd (by decide)
    rw [hd_eq1] at hdv
    simp only [Function.iterate_one] at hdv
    subst hdv
    refine ⟨u, fun z => ?_⟩
    unfold simpleIdemp
    split_ifs with hzu
    · rw [hzu]; exact hfu
    · exact hfix z hzu
  -- At least one simple idempotent must exist (otherwise all letters are bijections)
  obtain ⟨idx0, hidx0_simp⟩ : ∃ idx : Fin k, IsSimpleIdempotent (fun s => f s idx) := by
    by_contra hnone
    push_neg at hnone
    have hinj : ∀ x : Fin k, Function.Injective (fun s => f s x) := by
      intro x
      rcases h.hletters x with ha | hsimp
      · have : (fun s => f s x) = h.a := funext ha
        rw [this]; exact h.a.injective
      · exact absurd hsimp (hnone x)
    have hfold : ∀ (w : List (Fin k)) s t, w.foldl f s = w.foldl f t → s = t := by
      intro w; induction w with
      | nil => intro s t hst; simpa using hst
      | cons a w ih => intro s t hst; exact hinj a (ih _ _ hst)
    obtain ⟨w, hw⟩ := hsync
    have := hfold w ⟨0, by omega⟩ ⟨1, by omega⟩ (hw _ _)
    simp [Fin.ext_iff] at this
  obtain ⟨p0, hp0⟩ := hstep_one idx0 hidx0_simp
  refine ⟨hcycle, p0, ⟨idx0, hp0⟩, ?_⟩
  -- Suppose another simple idempotent `e_{q → a q}` has `q ≠ p0`; build the short reset word
  -- `w := [idx0] ++ a^r ++ [idx1] ++ (a^{n-1} ++ [idx1])^{n-3}` of length ≤ (n - 1)^2 - 1!
  intro idx1 hidx1_simp
  obtain ⟨q0, hq0⟩ := hstep_one idx1 hidx1_simp
  by_cases hpq : q0 = p0
  · subst hpq; exact hq0
  · exfalso
    -- Find `r < n - 1` such that `a^[r + 1] p0 = q0` (i.e., `a^[r] (a p0) = q0`, so `a^[r] p0 = a⁻¹ q0`)
    obtain ⟨r, hr_lt, hr_eq⟩ := hcycle (h.a p0) q0
    have hr_le : r ≤ n - 2 := by
      by_contra hgt
      have hrEq : r = n - 1 := by omega
      rw [hrEq] at hr_eq
      have h1 : (h.a^[n]) p0 = q0 := by
        have hEq : (h.a^[n]) p0 = (h.a^[n - 1 + 1]) p0 := by congr 1; omega
        rw [hEq, Function.iterate_add_apply, Function.iterate_one]
        exact hr_eq
      rw [hcycle_ord p0] at h1
      exact hpq h1.symm
    -- Helper for iterating a list `m` times
    let rep : ℕ → List (Fin k) → List (Fin k) := fun m l => (List.replicate m l).flatten
    have hrep_len : ∀ m l, (rep m l).length = m * l.length := by
      intro m l; simp [rep]
    let stepBlock : List (Fin k) := List.replicate (n - 1) h.aIdx ++ [idx1]
    let w : List (Fin k) := [idx0] ++ List.replicate r h.aIdx ++ [idx1] ++ rep (n - 3) stepBlock
    -- Helper: action of `List.replicate t h.aIdx` is `h.a^[t]`
    have hrep_a : ∀ (t : ℕ) (s : Fin n), (List.replicate t h.aIdx).foldl f s = (h.a^[t]) s := by
      intro t
      induction t with
      | zero => intro s; rfl
      | succ t ih =>
        intro s
        rw [List.replicate_succ, List.foldl_cons, h.ha, ih, Function.iterate_succ_apply]
    -- Helper: `a^[n - 1] = a.symm`
    have ha_pred : ∀ s : Fin n, (h.a^[n - 1]) s = h.a.symm s := by
      intro s
      apply h.a.injective
      rw [Equiv.apply_symm_apply, ← Function.iterate_succ_apply' h.a (n - 1) s,
        Nat.succ_eq_add_one, show n - 1 + 1 = n by omega, hcycle_ord s]
    -- Show `∀ t < n - 1, (h.a.symm^[t]) q0 ∉ imgSet f w`?
    -- Track the image after `[idx0] ++ a^r ++ [idx1] ++ rep m stepBlock`:
    -- it misses `(h.a.symm^[j]) q0` for all `0 ≤ j ≤ m + 1` (for `m ≤ n - 3`)!
    have hmiss_init : ∀ j ≤ 1, (h.a.symm^[j]) q0 ∉ imgSet f ([idx0] ++ List.replicate r h.aIdx ++ [idx1]) := by
      intro j hj hmem
      rcases (mem_imgSet f).mp hmem with ⟨s, hs⟩
      rw [List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.foldl_cons, List.foldl_nil, hrep_a, hp0, hq0] at hs
      have hap0_ne : h.a p0 ≠ p0 := by
        intro heq
        have hP1 := hP_le_D 1 p0
        simp only [Function.iterate_one] at hP1
        rw [heq, hDno_cycle 1 (by omega) (by omega) p0] at hP1
        exact absurd hP1 (by decide)
      have hne_p0 : simpleIdemp p0 (h.a p0) s ≠ p0 := by
        unfold simpleIdemp; split_ifs with h1
        · exact hap0_ne
        · exact h1
      have haq0_ne : h.a q0 ≠ q0 := by
        intro heq
        have hP1 := hP_le_D 1 q0
        simp only [Function.iterate_one] at hP1
        rw [heq, hDno_cycle 1 (by omega) (by omega) q0] at hP1
        exact absurd hP1 (by decide)
      have hne_q0 : ∀ z, simpleIdemp q0 (h.a q0) z ≠ q0 := by
        intro z; unfold simpleIdemp; split_ifs with h1
        · exact haq0_ne
        · exact h1
      by_cases hj0 : j = 0
      · subst hj0; simp only [Function.iterate_zero, id_eq] at hs
        exact hne_q0 _ hs
      · have hj1 : j = 1 := by omega
        subst hj1; simp only [Function.iterate_one] at hs
        have hne_two : h.a q0 ≠ h.a.symm q0 := by
          intro heq
          have h3 : (h.a^[2]) q0 = q0 := by
            have := congrArg h.a heq
            rw [Equiv.apply_symm_apply] at this
            simpa [Function.iterate_succ_apply'] using this
          have hsurj : Function.Surjective (fun t : Fin n => (h.a^[t.1]) q0) := fun y =>
            let ⟨t, ht, hty⟩ := hcycle q0 y; ⟨⟨t, ht⟩, hty⟩
          have hinj := ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, rfl⟩).1
          have h02 : (⟨0, by omega⟩ : Fin n) = ⟨2, by omega⟩ := hinj (by simpa using h3.symm)
          simp [Fin.ext_iff] at h02
        have hx_eq : (h.a^[r]) (simpleIdemp p0 (h.a p0) s) = h.a.symm q0 := by
          set x0 := (h.a^[r]) (simpleIdemp p0 (h.a p0) s)
          change simpleIdemp q0 (h.a q0) x0 = h.a.symm q0 at hs
          unfold simpleIdemp at hs; split_ifs at hs with h1
          · exact absurd hs hne_two
          · exact hs
        -- Applying `h.a` gives `h.a^[r] (h.a (simpleIdemp p0 (h.a p0) s)) = q0 = h.a^[r] (h.a p0)`
        have h1 : (h.a^[r]) (h.a (simpleIdemp p0 (h.a p0) s)) = (h.a^[r]) (h.a p0) := by
          rw [hr_eq, ← Function.iterate_succ_apply, Function.iterate_succ_apply', hx_eq,
            Equiv.apply_symm_apply]
        have h2 : simpleIdemp p0 (h.a p0) s = p0 :=
          h.a.injective ((h.a.injective.iterate r) h1)
        exact hne_p0 h2
    -- Helper: `a^[t] (a.symm^[t] x) = x`
    have hinv_a : ∀ t (x : Fin n), (h.a^[t]) ((h.a.symm^[t]) x) = x := by
      intro t; induction t with
      | zero => intro x; rfl
      | succ t iht =>
        intro x
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply', Equiv.apply_symm_apply, iht]
    -- Inductive step: `rep m stepBlock` shifts the missing block and adds `q0`!
    have hmiss : ∀ m ≤ n - 3, ∀ j ≤ m + 1,
        (h.a.symm^[j]) q0 ∉ imgSet f ([idx0] ++ List.replicate r h.aIdx ++ [idx1] ++ rep m stepBlock) := by
      intro m
      induction m with
      | zero => intro _ j hj; simpa [rep] using hmiss_init j hj
      | succ m ih =>
        intro hm j hj hmem
        have hrep_succ : rep (m + 1) stepBlock = rep m stepBlock ++ stepBlock := by
          simp [rep, List.replicate_succ']
        rw [hrep_succ, ← List.append_assoc, imgSet_append] at hmem
        rcases Finset.mem_image.mp hmem with ⟨z, hz, hstep_z⟩
        simp only [stepBlock, List.foldl_append, List.foldl_cons, List.foldl_nil, hrep_a,
          ha_pred, hq0] at hstep_z
        have haq0_ne : h.a q0 ≠ q0 := by
          intro heq
          have hP1 := hP_le_D 1 q0; simp only [Function.iterate_one] at hP1
          rw [heq, hDno_cycle 1 (by omega) (by omega) q0] at hP1
          exact absurd hP1 (by decide)
        by_cases hj0 : j = 0
        · subst hj0; simp only [Function.iterate_zero, id_eq] at hstep_z
          unfold simpleIdemp at hstep_z; split_ifs at hstep_z with h1
          · exact haq0_ne hstep_z
          · exact h1 hstep_z
        · have hne_aq : h.a q0 ≠ (h.a.symm^[j]) q0 := by
            intro heq
            have hpow2 : (h.a^[j + 1]) q0 = q0 := by
              have := congrArg (h.a^[j]) heq
              rw [hinv_a, ← Function.iterate_succ_apply] at this
              exact this
            have hsurj : Function.Surjective (fun t : Fin n => (h.a^[t.1]) q0) := fun y =>
              let ⟨t, ht, hty⟩ := hcycle q0 y; ⟨⟨t, ht⟩, hty⟩
            have hinj := ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, rfl⟩).1
            have h0j : (⟨0, by omega⟩ : Fin n) = ⟨j + 1, by omega⟩ := hinj (by simpa using hpow2.symm)
            simp [Fin.ext_iff] at h0j
          have hzq : h.a.symm z = (h.a.symm^[j]) q0 := by
            unfold simpleIdemp at hstep_z; split_ifs at hstep_z with h1
            · exact absurd hstep_z hne_aq
            · exact hstep_z
          have hz_eq : z = (h.a.symm^[j - 1]) q0 := by
            have h1 : h.a.symm z = h.a.symm ((h.a.symm^[j - 1]) q0) := by
              rw [hzq, ← Function.iterate_succ_apply' h.a.symm (j - 1) q0,
                Nat.succ_eq_add_one, show j - 1 + 1 = j by omega]
            exact h.a.symm.injective h1
          exact ih (by omega) (j - 1) (by omega) (hz_eq ▸ hz)
    -- Therefore `imgSet f w` misses the `n - 1` distinct states `(a.symm^[j]) q0` for `j < n - 1`
    let missed : Finset (Fin n) := Finset.univ.image (fun j : Fin (n - 1) => (h.a.symm^[j.1]) q0)
    have hmissed_card : missed.card = n - 1 := by
      have hinj : Function.Injective (fun j : Fin (n - 1) => (h.a.symm^[j.1]) q0) := by
        intro i j hij
        have hsurj : Function.Surjective (fun t : Fin n => (h.a^[t.1]) q0) := fun y =>
          let ⟨t, ht, hty⟩ := hcycle q0 y; ⟨⟨t, ht⟩, hty⟩
        have hinj_a := ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, rfl⟩).1
        have h1 : (h.a^[j.1]) q0 = (h.a^[i.1]) q0 := by
          have := congrArg (h.a^[i.1 + j.1]) hij
          have hL : (h.a^[i.1 + j.1]) ((h.a.symm^[i.1]) q0) = (h.a^[j.1]) q0 := by
            rw [Nat.add_comm i.1 j.1, Function.iterate_add_apply, hinv_a]
          have hR : (h.a^[i.1 + j.1]) ((h.a.symm^[j.1]) q0) = (h.a^[i.1]) q0 := by
            rw [Function.iterate_add_apply, hinv_a]
          rw [hL, hR] at this
          exact this
        have hEq := hinj_a (a₁ := ⟨j.1, by omega⟩) (a₂ := ⟨i.1, by omega⟩) h1
        ext; exact (congrArg Fin.val hEq).symm
      rw [Finset.card_image_of_injective _ hinj]; simp
    have hdisj : Disjoint (imgSet f w) missed := by
      rw [Finset.disjoint_right]
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨j, _, rfl⟩
      exact hmiss (n - 3) le_rfl j.1 (by omega)
    have hcard_le1 : (imgSet f w).card ≤ 1 := by
      have hunion := Finset.card_le_univ (imgSet f w ∪ missed)
      rw [Finset.card_union_of_disjoint hdisj, hmissed_card, Fintype.card_fin] at hunion
      omega
    have hw_reset : IsResetSequence f w := (isReset_iff_card_le_one f).mpr hcard_le1
    have hw_len : w.length ≤ (n - 1) ^ 2 - 1 := by
      simp only [w, stepBlock, List.length_append, List.length_singleton, List.length_replicate,
        hrep_len]
      have hrZ : (r : ℤ) ≤ (n : ℤ) - 2 := by omega
      have hsq : 1 ≤ (n - 1) ^ 2 := by
        have h2 : 2 ≤ n - 1 := by omega
        nlinarith
      zify [show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega, hsq]
      nlinarith
    have hge := hext w hw_reset
    have hsq : 1 ≤ (n - 1) ^ 2 := by
      have h2 : 2 ≤ n - 1 := by omega
      nlinarith
    omega

/-- **Theorem 1(3), converse (`rt(C_n) = (n - 1)^2`):**
    If `n ≥ 2`, `a` is a single `n`-cycle, and every simple idempotent letter in `f` is
    `e_{p → a p}` for a single fixed `p`, then every reset word has length at least `(n - 1)^2`. -/
theorem cerny_cycle_rt_ge {n k : ℕ} (hn : 2 ≤ n) {f : Fin n → Fin k → Fin n}
    (h : OnePermSimpleIdemp f)
    (hcycle : ∀ x y : Fin n, ∃ t < n, (h.a^[t]) x = y)
    (p : Fin n)
    (huniq : ∀ idx : Fin k, IsSimpleIdempotent (fun s => f s idx) →
      ∀ z : Fin n, f z idx = simpleIdemp p (h.a p) z) :
    ∀ w : List (Fin k), IsResetSequence f w → (n - 1) ^ 2 ≤ w.length := by
  classical
  -- Use `one_perm_lower_bound`: any reset word `w` gives `T` with `HasPosCol (D^{T+1})` and `n - 1 + T ≤ w.length`.
  -- So it suffices to prove `∀ m ≥ 1, HasPosCol (D^m) → schwarzBound n ≤ m`!
  suffices hD_lb : ∀ m ≥ 1, HasPosCol (bmPow (prodMat f h.a) m) → schwarzBound n ≤ m by
    intro w hw
    obtain ⟨T, Y, hYcard, hcov, hlen⟩ := one_perm_lower_bound h ((isReset_iff_card_le_one f).mp hw)
    have hYne : Y.Nonempty := by obtain ⟨y, hy, _⟩ := hcov ⟨0, by omega⟩; exact ⟨y, hy⟩
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (le_antisymm hYcard (Finset.card_pos.mpr hYne))
    have hpos : HasPosCol (bmPow (prodMat f h.a) (T + 1)) := ⟨v, fun u => by
      obtain ⟨y, hy, huy⟩ := hcov u; rw [Finset.mem_singleton] at hy; exact hy ▸ huy⟩
    have hm := hD_lb (T + 1) (by omega) hpos
    have hEq := add_schwarzBound_eq_sq hn
    omega
  -- Characterize `D = prodMat f h.a`: `D x y = true → y = a x ∨ (x = p ∧ y = a (a p))`
  have hD_edges : ∀ x y : Fin n, prodMat f h.a x y = true →
      y = h.a x ∨ (x = p ∧ y = h.a (h.a p)) := by
    intro x y hxy
    rw [prodMat, bmMul_apply] at hxy
    obtain ⟨z, hxz, hzy⟩ := hxy
    simp only [permMat, decide_eq_true_eq] at hzy
    subst hzy
    -- `mergeClosureMat f x z = true → z = x ∨ (x = p ∧ z = a p)`
    have hB : mergeClosureMat f x z = true → z = x ∨ (x = p ∧ z = h.a p) := by
      intro hcl
      rw [mergeClosureMat_iff_reachable] at hcl
      obtain ⟨t, ht⟩ := hcl
      clear hxz
      induction t generalizing x with
      | zero => rw [bmPow_zero, bmId_apply] at ht; left; exact ht.symm
      | succ t iht =>
        rw [bmPow_succ', bmMul_apply] at ht
        obtain ⟨u, hxu, huz⟩ := ht
        simp only [mergeStepMat, decide_eq_true_eq] at hxu
        rcases hxu with rfl | ⟨idx, hsimp, rfl⟩
        · exact iht x huz
        · rw [huniq idx hsimp x] at huz
          unfold simpleIdemp at huz
          split_ifs at huz with hxp
          · subst x
            rcases iht (h.a p) huz with rfl | ⟨hap, _⟩
            · right; exact ⟨rfl, rfl⟩
            · exfalso
              -- `p = h.a p` contradicts `hcycle` for `n ≥ 2`!
              have hfix : ∀ r, (h.a^[r]) p = p := by
                intro r; induction r with
                | zero => rfl
                | succ r ihr => rw [Function.iterate_succ_apply', ihr]; exact hap
              obtain ⟨t, _, ht⟩ := hcycle p ⟨(p.1 + 1) % n, Nat.mod_lt _ (by omega)⟩
              rw [hfix t] at ht
              have hval : p.1 = (p.1 + 1) % n := congrArg Fin.val ht
              have hp2 := p.2
              by_cases hp1 : p.1 + 1 < n
              · rw [Nat.mod_eq_of_lt hp1] at hval; omega
              · have : p.1 + 1 = n := by omega
                rw [this, Nat.mod_self] at hval; omega
          · exact iht x huz
    rcases hB hxz with rfl | ⟨rfl, rfl⟩
    · left; rfl
    · right; exact ⟨rfl, rfl⟩
  -- For any `v : Fin n`, track the backward reachability set `N_k := {u | bmPow D k u v = true}`.
  -- Define an arc `arc x len := {a^[j] x | j < len}`.
  -- By induction on `k`, there exist `x_k : Fin n`, `len_k : ℕ`, `wait_k : ℕ` (distance from `x_k`
  -- backward to `a (a p)`) such that `N_k ⊆ arc x_k len_k` and:
  -- wait: even simpler! Track `pos : ℕ` = `a`-index of `x_k` relative to `a (a p)`!
  -- Specifically, `x_k = (a^[pos_k]) (a (a p))` (with `pos_k < n`).
  -- At `k = 0`: `N_0 = {v} = arc v 1` (`len = 1`).
  -- At each step `k → k + 1`: `N_{k+1} ⊆ D⁻¹(arc x len)`:
  --   - If `x = a (a p)` (so `pos = 0`), then `D⁻¹(arc (a (a p)) len) ⊆ arc p (len + 1)`
  --     (since `a⁻¹(arc (a (a p)) len) = arc (a p) len`, and `p` is right before `a p`!).
  --     Note `p = a^[n - 2] (a (a p))`!
  --   - If `x ≠ a (a p)` (so `pos ≥ 1`), then `a (a p) ∈ arc x len` ONLY IF `a p ∈ arc x len` too
  --     (because `x ≠ a (a p)` means the element immediately preceding `a (a p)` on the cycle,
  --     which is `a p`, is ALSO in `arc x len` whenever `a (a p) ∈ arc x len`!).
  --     WAIT A SECOND! CHECK THAT!
  --     If `arc x len = {x, a x, ..., a^[len-1] x}` and `x ≠ a (a p)`:
  --     If `a (a p) ∈ arc x len`, then `a (a p) = a^[j] x` for some `1 ≤ j < len` (since `j = 0` would give `x = a (a p)`!).
  --     Then `a p = a^[j - 1] x ∈ arc x len`, so `p = a⁻¹(a p) ∈ a⁻¹(arc x len)` ALREADY!
  --     Therefore `D⁻¹(arc x len) ⊆ a⁻¹(arc x len) = arc (a⁻¹ x) len` with NO SIZE INCREASE!
  --     AND `pos` decreases by `1` (`pos → pos - 1`)!
  -- OH!! WHAT A GORGEOUS 15-LINE INVARIANT!!
  -- Let's verify the arithmetic of `(len, pos)`!
  -- Invariant: `∀ k, ∃ pos < n, ∃ len ≥ 1, (∀ u, bmPow D k u v = true → ∃ j < len, u = (h.a^[j]) ((h.a^[pos]) (h.a (h.a p)))) ∧`
  --   `((len - 1) * (n - 1) + (n - 1 - pos) ?` wait:
  --   At `k = 0`: `len = 1`, `pos` arbitrary (`0 ≤ pos ≤ n - 1`).
  --   Potential `Φ(len, pos) := if len = 1 then 0 else 1 + (len - 2) * (n - 1) + (n - 2 - pos)`!
  --   Check `Φ` at each step `k → k + 1`:
  --   - From `len = 1, pos = 0` → `len' = 2, pos' = n - 2`: `Φ(2, n - 2) = 1 + 0 + 0 = 1 ≤ 0 + 1`!
  --   - From `len = 1, pos ≥ 1` → `len' = 1, pos' = pos - 1`: `Φ = 0 ≤ 0 + 1`!
  --   - From `len ≥ 2, pos ≥ 1` → `len' = len, pos' = pos - 1`: `Φ` increases by `1` (since `pos ≤ n - 2` is maintained)!
  --   - From `len ≥ 2, pos = 0` → `len' = len + 1, pos' = n - 2`:
  --     `Φ(len + 1, n - 2) = 1 + (len - 1) * (n - 1) + 0 = 1 + (len - 2) * (n - 1) + (n - 2) + 1 = Φ(len, 0) + 1`!
  --   SO `Φ(len, pos) ≤ k` ALWAYS (and `len ≥ 2 → pos ≤ n - 2`)!
  --   And when `N_k = univ`, we MUST have `len ≥ n`!
  --   Then `k ≥ Φ(len, pos) ≥ 1 + (n - 2) * (n - 1) + 0 = schwarzBound n`!
  -- THAT IS LITERALLY A 15-LINE PROOF!
  intro m hm ⟨v, hv⟩
  have hcycle_ord : ∀ x : Fin n, (h.a^[n]) x = x := by
    intro x
    have hsurj : Function.Surjective (fun t : Fin n => (h.a^[t.1]) x) := fun y =>
      let ⟨t, ht, hty⟩ := hcycle x y; ⟨⟨t, ht⟩, hty⟩
    have hinj := ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, rfl⟩).1
    obtain ⟨r, hr, hEq⟩ := hcycle x ((h.a^[n]) x)
    by_cases hr0 : r = 0
    · simpa [hr0] using hEq.symm
    · exfalso
      -- `a^[n] x = a^[r] x` with `0 < r < n` implies `a^[n - r] x = x` with `0 < n - r < n`,
      -- contradicting injectivity of `t ↦ a^[t] x` on `Fin n`!
      have hfix : (h.a^[n - r]) x = x := by
        have h1 : (h.a^[r]) ((h.a^[n - r]) x) = (h.a^[r]) x := by
          rw [← Function.iterate_add_apply, show r + (n - r) = n by omega, ← hEq]
        exact (h.a.injective.iterate r) h1
      have h0 := hinj (a₁ := ⟨0, by omega⟩) (a₂ := ⟨n - r, by omega⟩) (by simpa using hfix.symm)
      simp [Fin.ext_iff] at h0; omega
  let base : Fin n := h.a (h.a p)
  have hbase_shift : (h.a^[n - 2]) base = p := by
    have h2 : base = (h.a^[2]) p := rfl
    rw [h2, ← Function.iterate_add_apply, show (n - 2) + 2 = n by omega, hcycle_ord p]
  -- Prove the arc invariant by induction on `k`
  have harc : ∀ k : ℕ, ∃ pos < n, ∃ len ≥ 1,
      (2 ≤ len → pos ≤ n - 2) ∧
      (∀ u : Fin n, bmPow (prodMat f h.a) k u v = true →
        ∃ j < len, u = (h.a^[j]) ((h.a^[pos]) base)) ∧
      (if len = 1 then 0 else 1 + (len - 2) * (n - 1) + (n - 2 - pos)) ≤ k := by
    intro k
    induction k with
    | zero =>
      obtain ⟨pos, hpos, hEq⟩ := hcycle base v
      refine ⟨pos, hpos, 1, le_rfl, fun h2 => by omega, ?_, by simp⟩
      intro u hu
      rw [bmPow_zero, bmId_apply] at hu
      exact ⟨0, by omega, by simpa [hEq] using hu⟩
    | succ k ih =>
      obtain ⟨pos, hpos, len, hlen1, hpos_le, hcov, hpot⟩ := ih
      by_cases hpos0 : pos = 0
      · -- `pos = 0`: `len' = len + 1`, `pos' = n - 2`
        subst hpos0
        refine ⟨n - 2, by omega, len + 1, by omega, fun _ => le_rfl, ?_, ?_⟩
        · intro u hu
          rw [bmPow_succ', bmMul_apply] at hu
          obtain ⟨w, hDuw, hwv⟩ := hu
          obtain ⟨j, hj, rfl⟩ := hcov w hwv
          simp only [Function.iterate_zero, id_eq] at hDuw
          rcases hD_edges u _ hDuw with h1 | ⟨rfl, _⟩
          · -- `a u = a^[j] base`: since `a p = a^[n-1] base`, `u = a^[j + 1] p`
            refine ⟨j + 1, by omega, ?_⟩
            apply h.a.injective
            rw [← h1, hbase_shift, ← Function.iterate_succ_apply' h.a (j + 1) p, Nat.succ_eq_add_one]
            have h2 : (h.a^[j + 2]) p = (h.a^[j]) base := by
              dsimp only [base]
              rw [show j + 2 = j + 1 + 1 by omega, Function.iterate_succ_apply,
                Function.iterate_succ_apply]
            exact h2.symm
          · exact ⟨0, by omega, by simp [hbase_shift]⟩
        · split_ifs with h1
          · omega
          · by_cases hl1 : len = 1
            · subst hl1; simp
            · rw [if_neg hl1] at hpot
              have : 2 ≤ len := by omega
              have hEq : 1 + (len + 1 - 2) * (n - 1) + (n - 2 - (n - 2)) =
                  (1 + (len - 2) * (n - 1) + (n - 2 - 0)) + 1 := by
                have hsub : len + 1 - 2 = (len - 2) + 1 := by omega
                rw [hsub, add_mul, one_mul]; omega
              omega
      · -- `pos ≥ 1`: `len' = len`, `pos' = pos - 1`
        refine ⟨pos - 1, by omega, len, hlen1, fun h2 => by have := hpos_le h2; omega, ?_, ?_⟩
        · intro u hu
          rw [bmPow_succ', bmMul_apply] at hu
          obtain ⟨w, hDuw, hwv⟩ := hu
          obtain ⟨j, hj, rfl⟩ := hcov w hwv
          rcases hD_edges u _ hDuw with h1 | ⟨rfl, h2⟩
          · refine ⟨j, hj, ?_⟩
            apply h.a.injective
            rw [← h1, ← Function.iterate_succ_apply' h.a j,
              Function.iterate_succ_apply,
              ← Function.iterate_succ_apply' h.a (pos - 1), Nat.succ_eq_add_one,
              show pos - 1 + 1 = pos by omega]
          · -- `h.a^[j] (h.a^[pos] base) = base` with `pos ≥ 1`, so `j + pos` is a multiple of `n`,
            -- hence `j ≥ 1` (since `0 < pos < n`), and `p = a^[j - 1] (a^[pos - 1] base)`!
            have hj_pos : 1 ≤ j := by
              by_contra hj0
              have hjEq : j = 0 := by omega
              rw [hjEq, Function.iterate_zero, id_eq] at h2
              have hsurj : Function.Surjective (fun t : Fin n => (h.a^[t.1]) base) := fun y =>
                let ⟨t, ht, hty⟩ := hcycle base y; ⟨⟨t, ht⟩, hty⟩
              have hinj := ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, rfl⟩).1
              have h0p := hinj (a₁ := ⟨pos, hpos⟩) (a₂ := ⟨0, by omega⟩) (by simpa using h2)
              simp [Fin.ext_iff] at h0p; omega
            refine ⟨j - 1, by omega, ?_⟩
            apply h.a.injective; apply h.a.injective
            show base = h.a (h.a ((h.a^[j - 1]) ((h.a^[pos - 1]) base)))
            rw [← Function.iterate_succ_apply' h.a (j - 1), Nat.succ_eq_add_one,
              show j - 1 + 1 = j by omega,
              ← Function.iterate_succ_apply' h.a j, Function.iterate_succ_apply,
              ← Function.iterate_succ_apply' h.a (pos - 1), Nat.succ_eq_add_one,
              show pos - 1 + 1 = pos by omega]
            exact h2.symm
        · split_ifs with hl1
          · omega
          · have h2 : 2 ≤ len := by omega
            have hle := hpos_le h2
            rw [if_neg hl1] at hpot
            omega
  obtain ⟨pos, _, len, hlen1, hpos_le, hcov, hpot⟩ := harc m
  -- Since `∀ u, bmPow D m u v = true`, `Finset.univ ⊆ (Finset.range len).image ...`, so `n ≤ len`
  have hlen_ge : n ≤ len := by
    have hsub : (Finset.univ : Finset (Fin n)) ⊆
        (Finset.range len).image (fun j => (h.a^[j]) ((h.a^[pos]) base)) := by
      intro u _
      obtain ⟨j, hj, rfl⟩ := hcov u (hv u)
      exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
    calc n = (Finset.univ : Finset (Fin n)).card := by simp
      _ ≤ ((Finset.range len).image (fun j => (h.a^[j]) ((h.a^[pos]) base))).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.range len).card := Finset.card_image_le
      _ = len := Finset.card_range len
  have hlne1 : len ≠ 1 := by omega
  rw [if_neg hlne1] at hpot
  unfold schwarzBound
  have hmul : (n - 2) * (n - 1) ≤ (len - 2) * (n - 1) := Nat.mul_le_mul_right (n - 1) (by omega)
  have hcomm : (n - 1) * (n - 2) = (n - 2) * (n - 1) := Nat.mul_comm _ _
  omega

end InfoTheory.PaperProofs.CernyIdempotentFourStateSupport.OnePerm
