import InfoTheory.PaperProofs.KneserGraphSplittingDeficitSupport.ExactFamily

/-!
# Exact imperfection ratio of `KG(3k+c, k)` for `k ≥ 2c + 2`

* `card_le_of_goodGaps`: a set of integers whose pairwise differences avoid
  `{k, 2k+c} ∪ [k+c+1, 2k-1]` and are at most `2k+2c` has at most `k` elements
  (`c ≥ 1`, `k ≥ 2c+2`).
* `exact_3kc`: for `c ≥ 1` and `k ≥ 2c+2`, `imp(KG(3k+c,k)) = (3k+c)/(2k)`.  The witness is the
  circulant of the cyclic translates of `S_{k,c} = ([0,k-1] ∖ {k-1-c}) ∪ {-(c+1)} ⊆ ℤ_{3k+c}`,
  which is triangle-free with independence number `k`.
* `exact_3kc_lift`: the same value for `KG(q(3k+c), qk)`, `q ≥ 1`.
-/

open InfoTheory InfoTheory.Known
open InfoTheory.PaperProofs.WitsenhausenForestSubadditivity
  (KneserVertices kneserGraph fractionalChromatic)
open InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse (kneserGraph_nonempty)
open scoped BigOperators

namespace InfoTheory.PaperProofs.KneserGraphSplittingDeficit

/-! ## The integer counting lemma -/

/-- An injection of a finite set of integers into `[lo, hi]` bounds its size. -/
theorem card_le_of_injOn_Icc (X : Finset ℤ) (φ : ℤ → ℤ) (lo hi : ℤ)
    (hinj : Set.InjOn φ X) (hmap : ∀ x ∈ X, lo ≤ φ x ∧ φ x ≤ hi) :
    X.card ≤ (hi + 1 - lo).toNat := by
  have hsub : X.image φ ⊆ Finset.Icc lo hi := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    exact Finset.mem_Icc.2 (hmap x hx)
  have := Finset.card_le_card hsub
  rwa [Finset.card_image_of_injOn hinj, Int.card_Icc] at this

/-- Admissible integer differences for `n = 3k + c` (unrolled at a far arc). -/
def GoodGap (k c : ℕ) (d : ℤ) : Prop :=
  d ≤ 2 * k + 2 * c ∧ d ≠ k ∧ d ≠ 2 * k + c ∧ (d ≤ k + c ∨ 2 * k ≤ d)

/-- **Integer counting lemma.** If `c ≥ 1`, `k ≥ 2c+2`, and all pairwise differences of a finite
set `X ⊆ ℤ` are admissible, then `|X| ≤ k`. -/
theorem card_le_of_goodGaps {k c : ℕ} (hc : 1 ≤ c) (hk : 2 * c + 2 ≤ k) (X : Finset ℤ)
    (h : ∀ x ∈ X, ∀ y ∈ X, x < y → GoodGap k c (y - x)) : X.card ≤ k := by
  classical
  rcases X.eq_empty_or_nonempty with rfl | hne
  · simp
  set m := X.min' hne with hmdef
  set M := X.max' hne with hMdef
  have hm : ∀ x ∈ X, m ≤ x := fun x hx => X.min'_le x hx
  have hM : ∀ x ∈ X, x ≤ M := fun x hx => X.le_max' x hx
  have hmX : m ∈ X := X.min'_mem hne
  have hMX : M ∈ X := X.max'_mem hne
  unfold GoodGap at h
  by_cases hd : M - m ≤ k + c
  · -- all points within an arc of length `k + c`: pair `y` with `y - k`
    have := card_le_of_injOn_Icc X (fun y => if y - m < k then y - m else y - m - k) 0 (k - 1)
      (by
        intro x hx y hy hxy
        try simp only at hxy
        have := hm x hx; have := hm y hy; have := hM x hx; have := hM y hy
        rcases lt_trichotomy x y with hlt | heq | hgt
        · have := h x hx y hy hlt; split_ifs at hxy <;> omega
        · exact heq
        · have := h y hy x hx hgt; split_ifs at hxy <;> omega)
      (by
        intro x hx
        have := hm x hx; have := hM x hx
        try simp only
        split_ifs <;> omega)
    omega
  -- the diameter is at least `2k`
  have hmM : m < M := by omega
  have hD := h m hmX M hMX hmM
  -- every point lies in one of three blocks
  have hreg : ∀ x ∈ X, (x - m ≤ M - m - 2 * k) ∨
      (k + (M - m - 2 * k) - c ≤ x - m ∧ x - m ≤ k + c ∧ x - m ≠ k ∧ x - m ≠ M - m - k) ∨
      (2 * k ≤ x - m) := by
    intro x hx
    have h1 := hm x hx; have h2 := hM x hx
    rcases eq_or_lt_of_le h1 with e | e
    · left; rw [← e]; omega
    rcases eq_or_lt_of_le h2 with f | f
    · right; right; rw [f]; omega
    have g1 := h m hmX x hx e
    have g2 := h x hx M hMX f
    omega
  have hxm : ∀ x ∈ X, 0 ≤ x - m ∧ x - m ≤ M - m := fun x hx => ⟨by linarith [hm x hx],
    by linarith [hM x hx]⟩
  by_cases ht : M - m < 2 * k + c
  · -- `t < c`: blocks map to `[t-c, c]` and `[c+1, c+1+t]`
    have := card_le_of_injOn_Icc X
      (fun y => if y - m ≤ M - m - 2 * k then y - m else if y - m < 2 * k then y - m - k
        else y - m - 2 * k + c + 1) (M - m - 2 * k - c) (M - m - 2 * k + c + 1)
      (by
        intro x hx y hy hxy
        try simp only at hxy
        have rx := hreg x hx; have ry := hreg y hy
        have := hxm x hx; have := hxm y hy
        rcases lt_trichotomy x y with hlt | heq | hgt
        · have := h x hx y hy hlt; split_ifs at hxy <;> omega
        · exact heq
        · have := h y hy x hx hgt; split_ifs at hxy <;> omega)
      (by
        intro x hx
        have rx := hreg x hx; have := hxm x hx
        try simp only
        split_ifs <;> omega)
    omega
  · -- `t > c`: blocks map into `[0, t+1]`, the middle block shifted by one after the
    -- first right-block point
    have htc : 2 * k + c < M - m := by omega
    let ε : ℤ → ℤ := fun y =>
      if ∃ z ∈ X, 2 * k + (M - m - 2 * k) - c - 1 ≤ z - m ∧ z < y + k then 1 else 0
    have hε : ∀ y, ε y = 0 ∨ ε y = 1 := fun y => by
      simp only [ε]; split_ifs <;> simp
    have hε1 : ∀ y, ε y = 1 → ∃ z ∈ X, 2 * k + (M - m - 2 * k) - c - 1 ≤ z - m ∧ z < y + k :=
      fun y hy => by
        simp only [ε] at hy
        split_ifs at hy with hh
        · exact hh
        · simp at hy
    have hε0 : ∀ y, ε y = 0 → ∀ z ∈ X, 2 * k + (M - m - 2 * k) - c - 1 ≤ z - m →
        y + k ≤ z := fun y hy z hz h1 => by
      simp only [ε] at hy
      split_ifs at hy with hh
      · simp at hy
      · by_contra h2
        exact hh ⟨z, hz, h1, by omega⟩
    set φ : ℤ → ℤ := fun y => if y - m ≤ M - m - 2 * k then y - m
      else if y - m < 2 * k then y - m - k + ε y else y - m - 2 * k + 1 with hφ
    have key : ∀ x ∈ X, ∀ y ∈ X, x < y → φ x ≠ φ y := by
      intro x hx y hy hlt heq
      simp only [hφ] at heq
      have rx := hreg x hx; have ry := hreg y hy
      have := hxm x hx; have := hxm y hy
      have hxy := h x hx y hy hlt
      have ex := hε x; have ey := hε y
      split_ifs at heq
      all_goals first
        | omega
        | (obtain ⟨z, hz, hz1, hz2⟩ := hε1 y (by rcases ey with e | e <;> omega)
           have := hxm z hz
           have := h x hx z hz (by omega)
           omega)
        | (obtain ⟨z, hz, hz1, hz2⟩ := hε1 x (by rcases ex with e | e <;> rcases ey with e' | e' <;> omega)
           have ey0 : ε y = 0 := by rcases ey with e | e <;> omega
           have := hε0 y ey0 z hz hz1
           omega)
        | (have ex0 : ε x = 0 := by rcases ex with e | e <;> omega
           have := hε0 x ex0 y hy (by omega)
           omega)
    have := card_le_of_injOn_Icc X φ 0 (M - m - 2 * k + 1)
      (by
        intro x hx y hy hxy
        rcases lt_trichotomy x y with hlt | heq | hgt
        · exact absurd hxy (key x hx y hy hlt)
        · exact heq
        · exact absurd hxy.symm (key y hy x hx hgt))
      (by
        intro x hx
        have rx := hreg x hx; have := hxm x hx; have := hε x
        simp only [hφ]; split_ifs <;> omega)
    omega

/-! ## The cyclic reduction -/

/-- The allowed cyclic differences for `n = 3k + c`: the values of `S_{k,c} - S_{k,c}`. -/
def AllowedC (k c v : ℕ) : Prop :=
  v ≤ k - 1 ∨ (k + 1 ≤ v ∧ v ≤ k + c) ∨ (2 * k ≤ v ∧ v ≤ 2 * k + c - 1) ∨
    (2 * k + c + 1 ≤ v ∧ v ≤ 3 * k + c - 1)

/-- **Cyclic counting lemma.** A set `P ⊆ [0, 3k+c-1]` containing `0` whose pairwise
differences are all allowed has at most `k` elements (`c ≥ 1`, `k ≥ 2c+2`). -/
theorem card_le_of_allowedC {k c : ℕ} (hc : 1 ≤ c) (hk : 2 * c + 2 ≤ k) (P : Finset ℕ)
    (h0 : 0 ∈ P) (hle : ∀ p ∈ P, p ≤ 3 * k + c - 1)
    (hP : ∀ p ∈ P, ∀ q ∈ P, p < q → AllowedC k c (q - p)) : P.card ≤ k := by
  have hA : ∀ p ∈ P, 0 < p → AllowedC k c p := fun p hp hp0 => by
    simpa using hP 0 h0 p hp hp0
  unfold AllowedC at hP hA
  let f : ℕ → ℤ := fun p => if p ≤ k + c then (p : ℤ) else (p : ℤ) - (3 * k + c)
  have hinj : Set.InjOn f P := by
    intro p hp q hq hpq
    simp only [f] at hpq
    have := hle p hp; have := hle q hq
    split_ifs at hpq <;> omega
  rw [← Finset.card_image_of_injOn hinj]
  apply card_le_of_goodGaps hc hk
  intro x hx y hy hxy
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy
  have := hle p hp; have := hle q hq
  have hp0 : p = 0 ∨ (p ≤ k - 1 ∨ (k + 1 ≤ p ∧ p ≤ k + c) ∨ (2 * k ≤ p ∧ p ≤ 2 * k + c - 1) ∨
      (2 * k + c + 1 ≤ p ∧ p ≤ 3 * k + c - 1)) := by
    rcases Nat.eq_zero_or_pos p with h | h
    · exact Or.inl h
    · exact Or.inr (hA p hp h)
  have hq0 : q = 0 ∨ (q ≤ k - 1 ∨ (k + 1 ≤ q ∧ q ≤ k + c) ∨ (2 * k ≤ q ∧ q ≤ 2 * k + c - 1) ∨
      (2 * k + c + 1 ≤ q ∧ q ≤ 3 * k + c - 1)) := by
    rcases Nat.eq_zero_or_pos q with h | h
    · exact Or.inl h
    · exact Or.inr (hA q hq h)
  have hpq := hP p hp q hq
  have hqp := hP q hq p hp
  unfold GoodGap
  simp only [f] at hxy ⊢
  split_ifs at hxy ⊢ <;> omega

/-! ## The circulant witness in `ℤ_{3k+c}` -/

section FamilyC

variable {k c : ℕ}

/-- The integer representatives `([0, k-1] ∖ {k-1-c}) ∪ {3k-1}` of `S_{k,c}`. -/
def famEc (k c : ℕ) : Finset ℕ := insert (3 * k - 1) ((Finset.range k).erase (k - 1 - c))

/-- `S_{k,c} = ([0,k-1] ∖ {k-1-c}) ∪ {-(c+1)} ⊆ ℤ_{3k+c}`. -/
def famSc (k c : ℕ) [NeZero (3 * k + c)] : Finset (ZMod (3 * k + c)) :=
  (famEc k c).image fun i : ℕ => ((i : ℕ) : ZMod (3 * k + c))

theorem mem_famEc {i : ℕ} : i ∈ famEc k c ↔ i = 3 * k - 1 ∨ (i < k ∧ i ≠ k - 1 - c) := by
  simp only [famEc, Finset.mem_insert, Finset.mem_erase, Finset.mem_range]
  tauto

theorem famEc_lt (hc : 1 ≤ c) (hk : 2 * c + 2 ≤ k) {i : ℕ} (hi : i ∈ famEc k c) :
    i < 3 * k + c := by
  rcases mem_famEc.1 hi with h | h <;> omega

theorem famSc_card [NeZero (3 * k + c)] (hc : 1 ≤ c) (hk : 2 * c + 2 ≤ k) :
    (famSc k c).card = k := by
  rw [famSc, Finset.card_image_of_injOn]
  · rw [famEc, Finset.card_insert_of_notMem, Finset.card_erase_of_mem, Finset.card_range]
    · omega
    · simp only [Finset.mem_range]; omega
    · simp only [Finset.mem_erase, Finset.mem_range]; omega
  · intro i hi j hj hij
    have := congrArg ZMod.val hij
    simp only at this
    rwa [val_natCast_of_lt (famEc_lt hc hk hi), val_natCast_of_lt (famEc_lt hc hk hj)] at this

/-- Every difference of `S_{k,c}` is allowed. -/
theorem allowedC_of_mem_diffSet [NeZero (3 * k + c)] (hc : 1 ≤ c) (hk : 2 * c + 2 ≤ k)
    {d : ZMod (3 * k + c)} (hd : d ∈ diffSet (famSc k c)) : AllowedC k c d.val := by
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.1 hd
  rw [Finset.mem_product] at hab
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hab.1
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hab.2
  have hi' := mem_famEc.1 hi
  have hj' := mem_famEc.1 hj
  simp only
  rw [val_sub_eq, val_natCast_of_lt (famEc_lt hc hk hi), val_natCast_of_lt (famEc_lt hc hk hj)]
  unfold AllowedC
  split_ifs <;> omega

/-- Every allowed value is a difference of `S_{k,c}`. -/
theorem mem_diffSet_of_allowedC [NeZero (3 * k + c)] (hc : 1 ≤ c) (hk : 2 * c + 2 ≤ k)
    {v : ℕ} (hv : AllowedC k c v) (hv3 : v < 3 * k + c) :
    (v : ZMod (3 * k + c)) ∈ diffSet (famSc k c) := by
  have pick : ∀ i j : ℕ, i ∈ famEc k c → j ∈ famEc k c →
      (if j ≤ i then i - j else i + (3 * k + c) - j) = v →
      (v : ZMod (3 * k + c)) ∈ diffSet (famSc k c) := by
    intro i j hi hj he
    refine Finset.mem_image.2 ⟨⟨(i : ZMod (3 * k + c)), (j : ZMod (3 * k + c))⟩,
      Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hi, Finset.mem_image_of_mem _ hj⟩, ?_⟩
    apply ZMod.val_injective
    simp only
    rw [val_sub_eq, val_natCast_of_lt (famEc_lt hc hk hi), val_natCast_of_lt (famEc_lt hc hk hj),
      val_natCast_of_lt hv3, he]
  have mem1 : ∀ i, i < k → i ≠ k - 1 - c → i ∈ famEc k c := fun i h1 h2 =>
    mem_famEc.2 (Or.inr ⟨h1, h2⟩)
  have memz : 3 * k - 1 ∈ famEc k c := mem_famEc.2 (Or.inl rfl)
  unfold AllowedC at hv
  rcases hv with h | h | h | h
  · by_cases h1 : v = k - 1 - c
    · exact pick (v + 1) 1 (mem1 _ (by omega) (by omega)) (mem1 _ (by omega) (by omega))
        (by split_ifs <;> omega)
    · exact pick v 0 (mem1 _ (by omega) h1) (mem1 _ (by omega) (by omega))
        (by split_ifs <;> omega)
  · exact pick (v - c - 1) (3 * k - 1) (mem1 _ (by omega) (by omega)) memz
      (by split_ifs <;> omega)
  · exact pick (3 * k - 1) (3 * k - 1 - v) memz (mem1 _ (by omega) (by omega))
      (by split_ifs <;> omega)
  · by_cases h1 : 3 * k + c - v = k - 1 - c
    · exact pick 1 (3 * k + c - v + 1) (mem1 _ (by omega) (by omega))
        (mem1 _ (by omega) (by omega)) (by split_ifs <;> omega)
    · exact pick 0 (3 * k + c - v) (mem1 _ (by omega) (by omega)) (mem1 _ (by omega) h1)
        (by split_ifs <;> omega)

theorem not_allowedC_of_adj [NeZero (3 * k + c)] (hc : 1 ≤ c) (hk : 2 * c + 2 ≤ k)
    {x y : ZMod (3 * k + c)} (h : (circulant (famSc k c)).Adj x y) :
    ¬ AllowedC k c (y - x).val := by
  intro ha
  apply h.2
  have := mem_diffSet_of_allowedC hc hk ha (ZMod.val_lt (y - x))
  rwa [ZMod.natCast_zmod_val] at this

/-- The witness circulant is triangle-free. -/
theorem famSc_clique_le [NeZero (3 * k + c)] (hc : 1 ≤ c) (hk : 2 * c + 2 ≤ k)
    (K : Finset (ZMod (3 * k + c)))
    (hK : (circulant (famSc k c)).IsClique (K : Set (ZMod (3 * k + c)))) : K.card ≤ 2 := by
  by_contra hcard
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.1 (by omega : 2 < K.card)
  have a1 := not_allowedC_of_adj hc hk (hK hx hy hxy)
  have a2 := not_allowedC_of_adj hc hk (hK hx hz hxz)
  have a3 := not_allowedC_of_adj hc hk (hK hy hz hyz)
  have hxy' : x.val ≠ y.val := fun e => hxy (ZMod.val_injective _ e)
  have hxz' : x.val ≠ z.val := fun e => hxz (ZMod.val_injective _ e)
  have hyz' : y.val ≠ z.val := fun e => hyz (ZMod.val_injective _ e)
  have := ZMod.val_lt x; have := ZMod.val_lt y; have := ZMod.val_lt z
  rw [val_sub_eq] at a1 a2 a3
  unfold AllowedC at a1 a2 a3
  split_ifs at a1 a2 a3 <;> omega

/-- The witness circulant has independence number at most `k`. -/
theorem famSc_indep_le [NeZero (3 * k + c)] (hc : 1 ≤ c) (hk : 2 * c + 2 ≤ k)
    (T : Finset (ZMod (3 * k + c)))
    (hT : IsIndepSet (circulant (famSc k c)) T) : T.card ≤ k := by
  rcases T.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  have hall : ∀ s ∈ T, ∀ t ∈ T, s ≠ t → AllowedC k c (t - s).val := by
    intro s hs t ht hst
    by_contra hna
    apply hT s hs t ht
    refine ⟨hst, fun hd => hna (allowedC_of_mem_diffSet hc hk hd)⟩
  let g : ZMod (3 * k + c) → ℕ := fun t => (t - x₀).val
  have hginj : Set.InjOn g T := by
    intro s _ t _ hst
    have : s - x₀ = t - x₀ := ZMod.val_injective _ hst
    linear_combination this
  rw [← Finset.card_image_of_injOn hginj]
  apply card_le_of_allowedC hc hk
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

/-- The cyclic translates of `S_{k,c}` are pairwise distinct. -/
theorem famSc_translate_injective [NeZero (3 * k + c)] (hc : 1 ≤ c) (hk : 2 * c + 2 ≤ k) :
    Function.Injective (translate (famSc k c)) := by
  intro i j hij
  set u := i - j with hu
  -- `S + u = S`
  have hplus : ∀ s ∈ famSc k c, s + u ∈ famSc k c := by
    intro s hs
    have : s + i ∈ translate (famSc k c) j := by
      rw [← hij]; exact Finset.mem_image_of_mem _ hs
    obtain ⟨s', hs', he⟩ := Finset.mem_image.1 this
    have : s + u = s' := by rw [hu]; linear_combination -he
    rw [this]; exact hs'
  have hminus : ∀ s ∈ famSc k c, s - u ∈ famSc k c := by
    intro s hs
    have : s + j ∈ translate (famSc k c) i := by
      rw [hij]; exact Finset.mem_image_of_mem _ hs
    obtain ⟨s', hs', he⟩ := Finset.mem_image.1 this
    have : s - u = s' := by rw [hu]; linear_combination -he
    rw [this]; exact hs'
  -- `k` is not a difference
  have hk_not : ¬ ((k : ZMod (3 * k + c)) ∈ diffSet (famSc k c)) := by
    intro hd
    have := allowedC_of_mem_diffSet hc hk hd
    rw [val_natCast_of_lt (by omega)] at this
    unfold AllowedC at this
    omega
  have h1 : ¬ AllowedC k c ((k : ZMod (3 * k + c)) + u).val := by
    intro ha
    have hd := mem_diffSet_of_allowedC hc hk ha (ZMod.val_lt _)
    rw [ZMod.natCast_zmod_val] at hd
    obtain ⟨⟨a, b⟩, hab, he⟩ := Finset.mem_image.1 hd
    rw [Finset.mem_product] at hab
    apply hk_not
    refine Finset.mem_image.2 ⟨⟨a - u, b⟩, Finset.mem_product.2 ⟨hminus a hab.1, hab.2⟩, ?_⟩
    simp only at he ⊢
    linear_combination he
  have h2 : ¬ AllowedC k c ((k : ZMod (3 * k + c)) - u).val := by
    intro ha
    have hd := mem_diffSet_of_allowedC hc hk ha (ZMod.val_lt _)
    rw [ZMod.natCast_zmod_val] at hd
    obtain ⟨⟨a, b⟩, hab, he⟩ := Finset.mem_image.1 hd
    rw [Finset.mem_product] at hab
    apply hk_not
    refine Finset.mem_image.2 ⟨⟨a + u, b⟩, Finset.mem_product.2 ⟨hplus a hab.1, hab.2⟩, ?_⟩
    simp only at he ⊢
    linear_combination he
  have hkval : ((k : ZMod (3 * k + c))).val = k := val_natCast_of_lt (by omega)
  have hv := ZMod.val_lt u
  have e1 : ((k : ZMod (3 * k + c)) + u).val =
      if k + u.val < 3 * k + c then k + u.val else k + u.val - (3 * k + c) := by
    rw [ZMod.val_add, hkval]
    split_ifs with hh
    · exact Nat.mod_eq_of_lt hh
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [e1] at h1
  rw [val_sub_eq, hkval] at h2
  unfold AllowedC at h1 h2
  have hu0 : u.val = 0 := by split_ifs at h1 h2 <;> omega
  have : u = 0 := by rw [← ZMod.val_eq_zero]; exact hu0
  rw [hu] at this
  linear_combination this

end FamilyC

/-! ## The exact value -/

/-- **Theorem (exact value for `3k < n < 7k/2`).** For `c ≥ 1` and `k ≥ 2c + 2`,
`imp(KG(3k+c,k)) = (3k+c)/(2k)`. -/
theorem exact_3kc (hGM : GMFractionalBound) {k c : ℕ} (hc : 1 ≤ c) (hk : 2 * c + 2 ≤ k) :
    impRatio (kneserGraph (3 * k + c) k) = ((3 * k + c : ℕ) : ℝ) / (2 * k) := by
  haveI : NeZero (3 * k + c) := ⟨by omega⟩
  have hk0 : 0 < k := by omega
  apply le_antisymm
  · exact (known_upper hGM hk0 (by omega)).trans (min_le_right _ _)
  · obtain ⟨h1, h2⟩ := circulant_lower_bound (famSc k c) (k := k) (a := k) (w := 2) hk0
      (famSc_card hc hk) (famSc_translate_injective hc hk) hk0 (by norm_num)
      (famSc_indep_le hc hk) (famSc_clique_le hc hk)
    refine le_trans (le_of_eq ?_) (h1.trans h2)
    push_cast
    ring

/-- The splitting-deficit form: `Δ(KG(3k+c,k)) = log₂((3k+c)/(2k))`. -/
theorem exact_3kc_deficit (hS : SimonyiImperfectionIdentity) (hGM : GMFractionalBound)
    {k c : ℕ} (hc : 1 ≤ c) (hk : 2 * c + 2 ≤ k) :
    splittingDeficit (kneserGraph (3 * k + c) k) = log2 (((3 * k + c : ℕ) : ℝ) / (2 * k)) := by
  haveI := kneserGraph_nonempty (n := 3 * k + c) (k := k) (by omega)
  rw [splittingDeficit_eq hS, exact_3kc hGM hc hk]

/-- **Corollary (lifted family).** For `c ≥ 1`, `k ≥ 2c + 2` and `q ≥ 1`,
`imp(KG(q(3k+c), qk)) = (3k+c)/(2k)`. -/
theorem exact_3kc_lift (hGM : GMFractionalBound) {k c q : ℕ} (hc : 1 ≤ c) (hk : 2 * c + 2 ≤ k)
    (hq : 1 ≤ q) :
    impRatio (kneserGraph (q * (3 * k + c)) (q * k)) = ((3 * k + c : ℕ) : ℝ) / (2 * k) := by
  haveI : NeZero (3 * k + c) := ⟨by omega⟩
  have hk0 : 0 < k := by omega
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  apply le_antisymm
  · have hn : 2 * (q * k) ≤ q * (3 * k + c) := by
      rw [show 2 * (q * k) = q * (2 * k) by ring]; exact Nat.mul_le_mul_left q (by omega)
    refine (known_upper hGM (Nat.mul_pos (by omega) hk0) hn).trans ((min_le_right _ _).trans
      (le_of_eq ?_))
    push_cast
    field_simp
  · obtain ⟨h1, -⟩ := circulant_lower_bound (famSc k c) (k := k) (a := k) (w := 2) hk0
      (famSc_card hc hk) (famSc_translate_injective hc hk) hk0 (by norm_num)
      (famSc_indep_le hc hk) (famSc_clique_le hc hk)
    have e1 : q * k / k = q := Nat.mul_div_cancel q hk0
    have e2 : q * k % k = 0 := by simp
    have e := impRatio_le_of_lift hk0 (by nlinarith)
      (circulantEmbedding (famSc k c) hk0 (famSc_card hc hk) (famSc_translate_injective hc hk))
      (residueColoring _) (n := q * (3 * k + c)) (k := q * k) (by rw [e1, e2]; linarith)
    calc ((3 * k + c : ℕ) : ℝ) / (2 * k) = ((3 * k + c : ℕ) : ℝ) / ((k : ℕ) * (2 : ℕ)) := by
          push_cast; ring
      _ ≤ _ := h1
      _ ≤ _ := e

/-- The case `c = 1` recovers `exact_3k1`. -/
theorem exact_3kc_one (hGM : GMFractionalBound) {k : ℕ} (hk : 4 ≤ k) :
    impRatio (kneserGraph (3 * k + 1) k) = ((3 * k + 1 : ℕ) : ℝ) / (2 * k) :=
  exact_3kc hGM le_rfl hk

/-- **Theorem (range form).** For `k ≥ 4` and `3k < n ≤ 7k/2 - 1`,
`imp(KG(n,k)) = n/(2k)`. -/
theorem exact_range (hGM : GMFractionalBound) {n k : ℕ} (hk : 4 ≤ k) (h1 : 3 * k < n)
    (h2 : 2 * n + 2 ≤ 7 * k) :
    impRatio (kneserGraph n k) = (n : ℝ) / (2 * k) := by
  obtain ⟨c, rfl⟩ : ∃ c, n = 3 * k + c := ⟨n - 3 * k, by omega⟩
  exact exact_3kc hGM (by omega) (by omega)

/-- The splitting-deficit form of `exact_range`. -/
theorem exact_range_deficit (hS : SimonyiImperfectionIdentity) (hGM : GMFractionalBound)
    {n k : ℕ} (hk : 4 ≤ k) (h1 : 3 * k < n) (h2 : 2 * n + 2 ≤ 7 * k) :
    splittingDeficit (kneserGraph n k) = log2 ((n : ℝ) / (2 * k)) := by
  haveI := kneserGraph_nonempty (n := n) (k := k) (by omega)
  rw [splittingDeficit_eq hS, exact_range hGM hk h1 h2]

end InfoTheory.PaperProofs.KneserGraphSplittingDeficit
