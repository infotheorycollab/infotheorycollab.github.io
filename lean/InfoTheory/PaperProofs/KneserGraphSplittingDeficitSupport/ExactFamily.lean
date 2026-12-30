import InfoTheory.PaperProofs.KneserGraphSplittingDeficitSupport.Finite
import InfoTheory.PaperProofs.KneserGraphSplittingDeficitSupport.Baseline
import InfoTheory.PaperProofs.KneserGraphSplittingDeficitSupport.UpperBound

/-!
# Exact imperfection ratio of `KG(3k+1, k)`

* `known_upper`: `imp(KG(n,k)) ≤ min(k - 1 + 1/k, n/(2k))` (Füredi–Kahn–Seymour, and the
  Gerke–McDiarmid bound `imp ≤ χ_f/2`, a cited input).
* `exact_3k1`: for every `k ≥ 4`, `imp(KG(3k+1,k)) = (3k+1)/(2k)`.  The witness is the
  circulant of the cyclic translates of `S_k = {0,…,k-3} ∪ {k-1, -2} ⊆ ℤ_{3k+1}`, which is
  triangle-free with independence number `k`.
* `exact_lift`: the same value for `KG(q(3k+1), qk)`, `q ≥ 1`.
* `exact_3k_mult4`: `imp(KG(12q,4q)) = 3/2`, given the certified `α, ω` of the `ℤ_12` witness.
-/

open InfoTheory InfoTheory.Known
open InfoTheory.PaperProofs.WitsenhausenForestSubadditivity
  (KneserVertices kneserGraph fractionalChromatic)
open InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse (kneserGraph_nonempty)
open scoped BigOperators

namespace InfoTheory.PaperProofs.KneserGraphSplittingDeficit

/-! ## Known upper bound -/

/-- **Proposition (known upper bound).** `imp(KG(n,k)) ≤ min(k - 1 + 1/k, n/(2k))`. -/
theorem known_upper (hGM : GMFractionalBound) {n k : ℕ} (hk : 0 < k) (hn : 2 * k ≤ n) :
    impRatio (kneserGraph n k) ≤ min ((k : ℝ) - 1 + 1 / k) ((n : ℝ) / (2 * k)) := by
  refine le_min ((impRatio_kneser_le hk hn).trans (min_le_left _ _)) ?_
  have h := hGM _ (kneserGraph n k) (kneser_has_edge hk hn)
  rw [fractionalChromatic_kneser hk hn] at h
  refine h.trans (le_of_eq ?_)
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  field_simp

/-! ## Two counting lemmas -/

/-- A set of integers whose pairwise distances lie in `[0, k-1] ∪ {k+1}` has at most `k`
elements. -/
theorem card_le_of_int_gaps {k : ℕ} (hk : 2 ≤ k) (X : Finset ℤ)
    (h : ∀ x ∈ X, ∀ y ∈ X, x < y → y - x ≤ (k : ℤ) - 1 ∨ y - x = (k : ℤ) + 1) :
    X.card ≤ k := by
  rcases X.eq_empty_or_nonempty with rfl | hne
  · simp
  set m := X.min' hne with hmdef
  set M := X.max' hne with hMdef
  have hm : ∀ x ∈ X, m ≤ x := fun x hx => X.min'_le x hx
  have hM : ∀ x ∈ X, x ≤ M := fun x hx => X.le_max' x hx
  have hmX : m ∈ X := X.min'_mem hne
  have hMX : M ∈ X := X.max'_mem hne
  by_cases hspan : M - m ≤ (k : ℤ) - 1
  · have hsub : X ⊆ Finset.Icc m (m + k - 1) := fun x hx =>
      Finset.mem_Icc.2 ⟨hm x hx, by linarith [hM x hx]⟩
    calc X.card ≤ (Finset.Icc m (m + k - 1)).card := Finset.card_le_card hsub
      _ = k := by rw [Int.card_Icc]; omega
  · have hlt : m < M := by omega
    have hMm : M - m = (k : ℤ) + 1 := by
      rcases h m hmX M hMX hlt with h1 | h1
      · omega
      · exact h1
    have hsub : X ⊆ {m, M} ∪ Finset.Icc (m + 2) (m + k - 1) := by
      intro x hx
      have h1 := hm x hx
      have h2 := hM x hx
      rcases eq_or_lt_of_le h1 with e | e
      · simp [← e]
      rcases eq_or_lt_of_le h2 with f | f
      · simp [f]
      have g1 := h m hmX x hx e
      have g2 := h x hx M hMX f
      refine Finset.mem_union_right _ (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
    calc X.card ≤ ({m, M} ∪ Finset.Icc (m + 2) (m + k - 1)).card := Finset.card_le_card hsub
      _ ≤ ({m, M} : Finset ℤ).card + (Finset.Icc (m + 2) (m + k - 1)).card :=
          Finset.card_union_le _ _
      _ ≤ 2 + (k - 2) := by
          gcongr
          · exact Finset.card_le_two
          · rw [Int.card_Icc]; omega
      _ = k := by omega

/-- The allowed cyclic differences for `n = 3k + 1`: the values of `S_k - S_k`. -/
def Allowed (k v : ℕ) : Prop :=
  v ≤ k - 1 ∨ v = k + 1 ∨ v = 2 * k ∨ (2 * k + 2 ≤ v ∧ v ≤ 3 * k)

theorem card_le_four_nat (a b c d : ℕ) : ({a, b, c, d} : Finset ℕ).card ≤ 4 := by
  refine (Finset.card_insert_le _ _).trans ?_
  refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
  refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
  simp

/-- **Key counting lemma.** A set `P ⊆ [0, 3k]` containing `0` whose pairwise differences are
all allowed has at most `k` elements. -/
theorem card_le_of_allowed {k : ℕ} (hk : 4 ≤ k) (P : Finset ℕ) (h0 : 0 ∈ P)
    (hle : ∀ p ∈ P, p ≤ 3 * k)
    (hP : ∀ p ∈ P, ∀ q ∈ P, p < q → Allowed k (q - p)) : P.card ≤ k := by
  have hA : ∀ p ∈ P, 0 < p → Allowed k p := fun p hp hp0 => by
    simpa using hP 0 h0 p hp hp0
  unfold Allowed at hP hA
  by_cases hA1 : k + 1 ∈ P ∧ 2 * k ∈ P
  · -- `P ⊆ {0, k-1, k+1, 2k, 2k+2}`, not containing both `k-1` and `2k+2`
    obtain ⟨h1, h2⟩ := hA1
    have key : ∀ z ∈ P, z = 0 ∨ z = k - 1 ∨ z = k + 1 ∨ z = 2 * k ∨ z = 2 * k + 2 := by
      intro z hz
      have := hA z hz; have := hle z hz
      have := hP z hz (k + 1) h1; have := hP (k + 1) h1 z hz
      have := hP z hz (2 * k) h2; have := hP (2 * k) h2 z hz
      omega
    have hnot : ¬ (k - 1 ∈ P ∧ 2 * k + 2 ∈ P) := fun ⟨a, b⟩ => by
      have := hP (k - 1) a (2 * k + 2) b (by omega); omega
    by_cases hm : k - 1 ∈ P
    · have hs : P ⊆ {0, k - 1, k + 1, 2 * k} := fun z hz => by
        rcases key z hz with e | e | e | e | e <;> subst e <;> simp_all
      exact (Finset.card_le_card hs).trans ((card_le_four_nat _ _ _ _).trans (by omega))
    · have hs : P ⊆ {0, k + 1, 2 * k, 2 * k + 2} := fun z hz => by
        rcases key z hz with e | e | e | e | e <;> subst e <;> simp_all
      exact (Finset.card_le_card hs).trans ((card_le_four_nat _ _ _ _).trans (by omega))
  by_cases hA2 : k + 1 ∈ P ∧ 2 * k + 2 ∈ P
  · obtain ⟨h1, h2⟩ := hA2
    have h3 : 2 * k ∉ P := fun h => hA1 ⟨h1, h⟩
    have key : ∀ z ∈ P, z = 0 ∨ z = 2 ∨ z = k + 1 ∨ z = 2 * k ∨ z = 2 * k + 2 := by
      intro z hz
      have := hA z hz; have := hle z hz
      have := hP z hz (k + 1) h1; have := hP (k + 1) h1 z hz
      have := hP z hz (2 * k + 2) h2; have := hP (2 * k + 2) h2 z hz
      omega
    have hs : P ⊆ {0, 2, k + 1, 2 * k + 2} := fun z hz => by
      rcases key z hz with e | e | e | e | e <;> subst e <;> simp_all
    exact (Finset.card_le_card hs).trans ((card_le_four_nat _ _ _ _).trans (by omega))
  by_cases hA3 : k - 1 ∈ P ∧ 2 * k ∈ P
  · obtain ⟨h1, h2⟩ := hA3
    have h3 : k + 1 ∉ P := fun h => hA1 ⟨h, h2⟩
    have key : ∀ z ∈ P, z = 0 ∨ z = k - 1 ∨ z = 2 * k ∨ z = 3 * k - 1 ∨ z = k + 1 := by
      intro z hz
      have := hA z hz; have := hle z hz
      have := hP z hz (k - 1) h1; have := hP (k - 1) h1 z hz
      have := hP z hz (2 * k) h2; have := hP (2 * k) h2 z hz
      omega
    have hs : P ⊆ {0, k - 1, 2 * k, 3 * k - 1} := fun z hz => by
      rcases key z hz with e | e | e | e | e <;> subst e <;> simp_all
    exact (Finset.card_le_card hs).trans ((card_le_four_nat _ _ _ _).trans (by omega))
  -- generic case: unroll the circle at `k + 1`
  let f : ℕ → ℤ := fun p => if p ≤ k + 1 then (p : ℤ) else (p : ℤ) - (3 * k + 1)
  have hinj : Set.InjOn f P := by
    intro p hp q hq hpq
    simp only [f] at hpq
    have := hle p hp; have := hle q hq
    split_ifs at hpq <;> omega
  rw [← Finset.card_image_of_injOn hinj]
  apply card_le_of_int_gaps (by omega)
  intro x hx y hy hxy
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy
  have e1 : ¬ (p = k + 1 ∧ q = 2 * k) := fun ⟨a, b⟩ => hA1 ⟨a ▸ hp, b ▸ hq⟩
  have e2 : ¬ (q = k + 1 ∧ p = 2 * k) := fun ⟨a, b⟩ => hA1 ⟨a ▸ hq, b ▸ hp⟩
  have e3 : ¬ (p = k + 1 ∧ q = 2 * k + 2) := fun ⟨a, b⟩ => hA2 ⟨a ▸ hp, b ▸ hq⟩
  have e4 : ¬ (q = k + 1 ∧ p = 2 * k + 2) := fun ⟨a, b⟩ => hA2 ⟨a ▸ hq, b ▸ hp⟩
  have e5 : ¬ (p = k - 1 ∧ q = 2 * k) := fun ⟨a, b⟩ => hA3 ⟨a ▸ hp, b ▸ hq⟩
  have e6 : ¬ (q = k - 1 ∧ p = 2 * k) := fun ⟨a, b⟩ => hA3 ⟨a ▸ hq, b ▸ hp⟩
  have := hle p hp; have := hle q hq
  have hp0 : p = 0 ∨ (p ≤ k - 1 ∨ p = k + 1 ∨ p = 2 * k ∨ (2 * k + 2 ≤ p ∧ p ≤ 3 * k)) := by
    rcases Nat.eq_zero_or_pos p with h | h
    · exact Or.inl h
    · exact Or.inr (hA p hp h)
  have hq0 : q = 0 ∨ (q ≤ k - 1 ∨ q = k + 1 ∨ q = 2 * k ∨ (2 * k + 2 ≤ q ∧ q ≤ 3 * k)) := by
    rcases Nat.eq_zero_or_pos q with h | h
    · exact Or.inl h
    · exact Or.inr (hA q hq h)
  have hpq := hP p hp q hq
  have hqp := hP q hq p hp
  simp only [f] at hxy ⊢
  split_ifs at hxy ⊢ <;> omega

/-! ## The circulant witness in `ℤ_{3k+1}` -/

section Family

variable {k : ℕ}

theorem val_sub_eq {n : ℕ} [NeZero n] (x y : ZMod n) :
    (x - y).val = if y.val ≤ x.val then x.val - y.val else x.val + n - y.val := by
  split_ifs with h
  · exact ZMod.val_sub h
  · have hxy : x - y = -(y - x) := by ring
    have hne : y - x ≠ 0 := by
      intro h0
      have : y = x := by linear_combination h0
      rw [this] at h; exact h le_rfl
    rw [hxy, ZMod.neg_val, if_neg hne, ZMod.val_sub (by omega)]
    have := ZMod.val_lt y
    omega

theorem val_natCast_of_lt {n a : ℕ} (h : a < n) : ((a : ℕ) : ZMod n).val = a := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt h]

/-- The integer representatives `{0, …, k-3} ∪ {k-1, 3k-1}` of `S_k`. -/
def famE (k : ℕ) : Finset ℕ := insert (k - 1) (insert (3 * k - 1) (Finset.range (k - 2)))

/-- `S_k = {0, …, k-3} ∪ {k-1, -2} ⊆ ℤ_{3k+1}`. -/
def famS (k : ℕ) : Finset (ZMod (3 * k + 1)) :=
  (famE k).image fun i : ℕ => ((i : ℕ) : ZMod (3 * k + 1))

theorem mem_famE {k i : ℕ} : i ∈ famE k ↔ i < k - 2 ∨ i = k - 1 ∨ i = 3 * k - 1 := by
  simp only [famE, Finset.mem_insert, Finset.mem_range]
  tauto

theorem famE_lt (hk : 4 ≤ k) {i : ℕ} (hi : i ∈ famE k) : i < 3 * k + 1 := by
  rcases mem_famE.1 hi with h | h | h <;> omega

theorem famS_card (hk : 4 ≤ k) : (famS k).card = k := by
  rw [famS, Finset.card_image_of_injOn]
  · rw [famE, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_range]
    · omega
    · simp only [Finset.mem_range]; omega
    · simp only [Finset.mem_insert, Finset.mem_range]; omega
  · intro i hi j hj hij
    have := congrArg ZMod.val hij
    simp only at this
    rwa [val_natCast_of_lt (famE_lt hk hi), val_natCast_of_lt (famE_lt hk hj)] at this

/-- Every difference of `S_k` is allowed. -/
theorem allowed_of_mem_diffSet (hk : 4 ≤ k) {d : ZMod (3 * k + 1)}
    (hd : d ∈ diffSet (famS k)) : Allowed k d.val := by
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.1 hd
  rw [Finset.mem_product] at hab
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hab.1
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hab.2
  have hi' := mem_famE.1 hi
  have hj' := mem_famE.1 hj
  simp only
  rw [val_sub_eq, val_natCast_of_lt (famE_lt hk hi), val_natCast_of_lt (famE_lt hk hj)]
  unfold Allowed
  split_ifs <;> omega

/-- Every allowed value is a difference of `S_k`. -/
theorem mem_diffSet_of_allowed (hk : 4 ≤ k) {v : ℕ} (hv : Allowed k v) (hv3 : v ≤ 3 * k) :
    (v : ZMod (3 * k + 1)) ∈ diffSet (famS k) := by
  have pick : ∀ i j : ℕ, i ∈ famE k → j ∈ famE k →
      (if j ≤ i then i - j else i + (3 * k + 1) - j) = v →
      (v : ZMod (3 * k + 1)) ∈ diffSet (famS k) := by
    intro i j hi hj he
    refine Finset.mem_image.2 ⟨⟨(i : ZMod (3 * k + 1)), (j : ZMod (3 * k + 1))⟩,
      Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hi, Finset.mem_image_of_mem _ hj⟩, ?_⟩
    apply ZMod.val_injective
    simp only
    rw [val_sub_eq, val_natCast_of_lt (famE_lt hk hi), val_natCast_of_lt (famE_lt hk hj),
      val_natCast_of_lt (by omega), he]
  unfold Allowed at hv
  rcases hv with h | h | h | h
  · by_cases h1 : v ≤ k - 3
    · exact pick v 0 (mem_famE.2 (Or.inl (by omega))) (mem_famE.2 (Or.inl (by omega)))
        (by split_ifs <;> omega)
    by_cases h2 : v = k - 2
    · exact pick (k - 1) 1 (mem_famE.2 (Or.inr (Or.inl rfl))) (mem_famE.2 (Or.inl (by omega)))
        (by split_ifs <;> omega)
    · exact pick (k - 1) 0 (mem_famE.2 (Or.inr (Or.inl rfl))) (mem_famE.2 (Or.inl (by omega)))
        (by split_ifs <;> omega)
  · exact pick (k - 1) (3 * k - 1) (mem_famE.2 (Or.inr (Or.inl rfl)))
      (mem_famE.2 (Or.inr (Or.inr rfl))) (by split_ifs <;> omega)
  · exact pick (3 * k - 1) (k - 1) (mem_famE.2 (Or.inr (Or.inr rfl)))
      (mem_famE.2 (Or.inr (Or.inl rfl))) (by split_ifs <;> omega)
  · by_cases h1 : 3 * k + 1 - v ≤ k - 3
    · exact pick 0 (3 * k + 1 - v) (mem_famE.2 (Or.inl (by omega)))
        (mem_famE.2 (Or.inl (by omega))) (by split_ifs <;> omega)
    by_cases h2 : 3 * k + 1 - v = k - 2
    · exact pick 1 (k - 1) (mem_famE.2 (Or.inl (by omega))) (mem_famE.2 (Or.inr (Or.inl rfl)))
        (by split_ifs <;> omega)
    · exact pick 0 (k - 1) (mem_famE.2 (Or.inl (by omega))) (mem_famE.2 (Or.inr (Or.inl rfl)))
        (by split_ifs <;> omega)

theorem not_allowed_of_adj (hk : 4 ≤ k) {x y : ZMod (3 * k + 1)}
    (h : (circulant (famS k)).Adj x y) : ¬ Allowed k (y - x).val := by
  intro ha
  apply h.2
  have := mem_diffSet_of_allowed hk ha (by have := ZMod.val_lt (y - x); omega)
  rwa [ZMod.natCast_zmod_val] at this

/-- The witness circulant is triangle-free. -/
theorem famS_clique_le (hk : 4 ≤ k) (K : Finset (ZMod (3 * k + 1)))
    (hK : (circulant (famS k)).IsClique (K : Set (ZMod (3 * k + 1)))) : K.card ≤ 2 := by
  by_contra hc
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.1 (by omega : 2 < K.card)
  have a1 := not_allowed_of_adj hk (hK hx hy hxy)
  have a2 := not_allowed_of_adj hk (hK hx hz hxz)
  have a3 := not_allowed_of_adj hk (hK hy hz hyz)
  have hxy' : x.val ≠ y.val := fun e => hxy (ZMod.val_injective _ e)
  have hxz' : x.val ≠ z.val := fun e => hxz (ZMod.val_injective _ e)
  have hyz' : y.val ≠ z.val := fun e => hyz (ZMod.val_injective _ e)
  have := ZMod.val_lt x; have := ZMod.val_lt y; have := ZMod.val_lt z
  rw [val_sub_eq] at a1 a2 a3
  unfold Allowed at a1 a2 a3
  split_ifs at a1 a2 a3 <;> omega

/-- The witness circulant has independence number at most `k`. -/
theorem famS_indep_le (hk : 4 ≤ k) (T : Finset (ZMod (3 * k + 1)))
    (hT : IsIndepSet (circulant (famS k)) T) : T.card ≤ k := by
  rcases T.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  have hall : ∀ s ∈ T, ∀ t ∈ T, s ≠ t → Allowed k (t - s).val := by
    intro s hs t ht hst
    by_contra hna
    apply hT s hs t ht
    refine ⟨hst, fun hd => hna (allowed_of_mem_diffSet hk hd)⟩
  let g : ZMod (3 * k + 1) → ℕ := fun t => (t - x₀).val
  have hginj : Set.InjOn g T := by
    intro s _ t _ hst
    have : s - x₀ = t - x₀ := ZMod.val_injective _ hst
    linear_combination this
  rw [← Finset.card_image_of_injOn hginj]
  apply card_le_of_allowed hk
  · exact Finset.mem_image.2 ⟨x₀, hx₀, by simp [g]⟩
  · intro p hp
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hp
    have := ZMod.val_lt (t - x₀); simp only [g]; omega
  · intro p hp q hq hpq
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hq
    have hst : s ≠ t := by rintro rfl; exact lt_irrefl _ hpq
    have h := hall s hs t ht hst
    have e : t - s = (t - x₀) - (s - x₀) := by ring
    rw [e, val_sub_eq, if_pos hpq.le] at h
    exact h

/-- The cyclic translates of `S_k` are pairwise distinct. -/
theorem famS_translate_injective (hk : 4 ≤ k) : Function.Injective (translate (famS k)) := by
  intro i j hij
  have hsum : ∀ u : ZMod (3 * k + 1),
      ∑ x ∈ translate (famS k) u, x = ∑ s ∈ famS k, s + (k : ZMod (3 * k + 1)) * u := by
    intro u
    rw [translate, Finset.sum_image (fun a _ b _ h => add_right_cancel h),
      Finset.sum_add_distrib, Finset.sum_const, famS_card hk, nsmul_eq_mul]
  have h1 := hsum i
  rw [hij, hsum j] at h1
  have hk' : (k : ZMod (3 * k + 1)) * (i - j) = 0 := by linear_combination -h1
  have hn : ((3 * k + 1 : ℕ) : ZMod (3 * k + 1)) = 0 := ZMod.natCast_self _
  push_cast at hn
  linear_combination (i - j) * hn - 3 * hk'

/-! ## The exact value -/

/-- **Theorem (exact value at `n = 3k + 1`).** For every `k ≥ 4`,
`imp(KG(3k+1,k)) = (3k+1)/(2k)`. -/
theorem exact_3k1 (hGM : GMFractionalBound) (hk : 4 ≤ k) :
    impRatio (kneserGraph (3 * k + 1) k) = ((3 * k + 1 : ℕ) : ℝ) / (2 * k) := by
  have hk0 : 0 < k := by omega
  apply le_antisymm
  · exact (known_upper hGM hk0 (by omega)).trans (min_le_right _ _)
  · obtain ⟨h1, h2⟩ := circulant_lower_bound (famS k) (k := k) (a := k) (w := 2) hk0
      (famS_card hk) (famS_translate_injective hk) hk0 (by norm_num) (famS_indep_le hk)
      (famS_clique_le hk)
    refine le_trans (le_of_eq ?_) (h1.trans h2)
    push_cast
    ring

/-- The splitting-deficit form: `Δ(KG(3k+1,k)) = log₂((3k+1)/(2k))`. -/
theorem exact_3k1_deficit (hS : SimonyiImperfectionIdentity) (hGM : GMFractionalBound)
    (hk : 4 ≤ k) :
    splittingDeficit (kneserGraph (3 * k + 1) k) = log2 (((3 * k + 1 : ℕ) : ℝ) / (2 * k)) := by
  haveI := kneserGraph_nonempty (n := 3 * k + 1) (k := k) (by omega)
  rw [splittingDeficit_eq hS, exact_3k1 hGM hk]

/-- A proper colouring of any graph on `ZMod m` by residues. -/
def residueColoring {m : ℕ} [NeZero m] (J : SimpleGraph (ZMod m)) : J.Coloring (Fin m) :=
  coloringOfFun (fun v => ⟨v.val, ZMod.val_lt v⟩) fun u v huv h =>
    J.ne_of_adj huv (ZMod.val_injective _ (congrArg Fin.val h))

/-- **Corollary (lifted family).** For `k ≥ 4` and `q ≥ 1`,
`imp(KG(q(3k+1), qk)) = (3k+1)/(2k)`. -/
theorem exact_lift (hGM : GMFractionalBound) (hk : 4 ≤ k) {q : ℕ} (hq : 1 ≤ q) :
    impRatio (kneserGraph (q * (3 * k + 1)) (q * k)) = ((3 * k + 1 : ℕ) : ℝ) / (2 * k) := by
  have hk0 : 0 < k := by omega
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  apply le_antisymm
  · have hn : 2 * (q * k) ≤ q * (3 * k + 1) := by
      rw [show 2 * (q * k) = q * (2 * k) by ring]; exact Nat.mul_le_mul_left q (by omega)
    refine (known_upper hGM (Nat.mul_pos (by omega) hk0) hn).trans ((min_le_right _ _).trans
      (le_of_eq ?_))
    push_cast
    field_simp
  · obtain ⟨h1, -⟩ := circulant_lower_bound (famS k) (k := k) (a := k) (w := 2) hk0
      (famS_card hk) (famS_translate_injective hk) hk0 (by norm_num) (famS_indep_le hk)
      (famS_clique_le hk)
    have e1 : q * k / k = q := Nat.mul_div_cancel q hk0
    have e2 : q * k % k = 0 := by simp
    have e := impRatio_le_of_lift hk0 (by nlinarith)
      (circulantEmbedding (famS k) hk0 (famS_card hk) (famS_translate_injective hk))
      (residueColoring _) (n := q * (3 * k + 1)) (k := q * k) (by rw [e1, e2]; linarith)
    calc ((3 * k + 1 : ℕ) : ℝ) / (2 * k) = ((3 * k + 1 : ℕ) : ℝ) / ((k : ℕ) * (2 : ℕ)) := by
          push_cast; ring
      _ ≤ _ := h1
      _ ≤ _ := e

end Family

/-- **Corollary (`n = 3k`, `4 ∣ k`).** Given the certified `α(J_S) ≤ 4` and `ω(J_S) ≤ 2` of the
`ℤ_12` witness `S = {0,1,5,6}`, `imp(KG(12q, 4q)) = 3/2` for every `q ≥ 1`. -/
theorem exact_3k_mult4 (hGM : GMFractionalBound)
    (hα : ∀ T : Finset (ZMod 12), IsIndepSet (circulant S12) T → T.card ≤ 4)
    (hω : ∀ K : Finset (ZMod 12), (circulant S12).IsClique (K : Set (ZMod 12)) → K.card ≤ 2)
    {q : ℕ} (hq : 1 ≤ q) :
    impRatio (kneserGraph (12 * q) (4 * q)) = 3 / 2 := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  apply le_antisymm
  · refine (known_upper hGM (by omega) (by omega)).trans ((min_le_right _ _).trans
      (le_of_eq ?_))
    push_cast
    field_simp
    ring
  · obtain ⟨h1, -⟩ := circulant_lower_bound S12 (k := 4) (by norm_num) (by decide)
      translates_injective.2.2.2.2.1 (by norm_num) (by norm_num) hα hω
    have e := impRatio_le_of_lift (by norm_num) (by omega)
      (circulantEmbedding S12 (k := 4) (by norm_num) (by decide)
        translates_injective.2.2.2.2.1)
      (residueColoring _) (n := 12 * q) (k := 4 * q) (by omega)
    norm_num at h1
    exact h1.trans e

end InfoTheory.PaperProofs.KneserGraphSplittingDeficit
