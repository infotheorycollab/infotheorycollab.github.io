import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.SmallEpsBobWasteBlocks

open scoped BigOperators Classical

/-!
# World-1 Minority Sum Lower Bound (Theorem 3, Step 2)

Applies Lemma 8 (`stopped_prefix_mutualInfo_le` and `stopped_prefix_minority_sum_ge`) on each
conditioning fiber of `world1BobView strat off L r tStar tBob`, and averages via concavity of
`p ↦ h₂(p) + p`, connecting `lemma7_avg_world1_mi` directly to the minority-sum term in
`bob_waste_good_blocks_lower`.
-/

namespace InfoTheory.PaperProofs.InteractiveCodingBecCapacity

/-- Reconstruct the full length-`T` tree-protocol path from Bob's tree `y` and Alice's `T / 2`
path bits `b : Fin (T / 2) → Bool`. -/
def pathFromAliceBits {T : ℕ} (hTev : Even T) (y : TreeInput T 1) (b : Fin (T / 2) → Bool) :
    (k : ℕ) → k ≤ T → Fin k → Bool
  | 0, _, i => Fin.elim0 i
  | k + 1, hk, i =>
    let prev := pathFromAliceBits hTev y b k (Nat.le_of_succ_le hk)
    if hlt : i.val < k then prev ⟨i.val, hlt⟩
    else if hev : k % 2 = 0 then
      b ⟨k / 2, by obtain ⟨m, rfl⟩ := hTev; omega⟩
    else
      y.labels ⟨⟨⟨k, by omega⟩, by dsimp; omega⟩, prev⟩

/-- `pathFromAliceBits` at any prefix length `k` agrees with `(treeProtocol T).prefix x y k`
when `b = alicePathBits hTev (x, y)`. -/
theorem pathFromAliceBits_eq_prefix {T : ℕ} (hTev : Even T) (x : TreeInput T 0) (y : TreeInput T 1) :
    ∀ (k : ℕ) (hk : k ≤ T),
      pathFromAliceBits hTev y (alicePathBits hTev (x, y)) k hk = (treeProtocol T).prefix x y k hk := by
  intro k; induction k with
  | zero => intro _; funext i; exact Fin.elim0 i
  | succ k ih =>
    intro hk; funext i
    unfold pathFromAliceBits
    by_cases hlt : i.val < k
    · rw [dif_pos hlt, ih (Nat.le_of_succ_le hk)]
      exact ((treeProtocol T).prefix_castLE x y (Nat.le_succ k) hk ⟨i.val, hlt⟩).symm
    · rw [dif_neg hlt]
      have hik : i.val = k := by have := i.isLt; omega
      have htr : (treeProtocol T).prefix x y (k + 1) hk i = (treeProtocol T).transcript x y ⟨k, hk⟩ := by
        have h1 := ((treeProtocol T).prefix_castLE x y hk le_rfl i).symm
        exact h1.trans (congrArg ((treeProtocol T).transcript x y) (Fin.ext hik))
      rw [htr]
      by_cases hev : k % 2 = 0
      · rw [dif_pos hev]; unfold alicePathBits
        exact congrArg ((treeProtocol T).transcript x y) (Fin.ext (by dsimp only; omega))
      · rw [dif_neg hev, ih (Nat.le_of_succ_le hk)]
        rw [(treeProtocol T).transcript_step x y ⟨k, hk⟩]
        have heq : (fun j : Fin k => (treeProtocol T).transcript x y (Fin.castLE (Nat.le_of_succ_le hk) j)) =
            (treeProtocol T).prefix x y k (Nat.le_of_succ_le hk) := by
          funext j; exact (treeProtocol T).prefix_castLE x y (Nat.le_of_succ_le hk) le_rfl j
        rw [heq]; simp only [treeProtocol, hev, show k % 2 = 1 by omega, ↓reduceIte, ↓reduceDIte]; rfl

/-- `pathFromAliceBits hTev y b (2 * j) _` depends only on `bitPrefix b j _`. -/
theorem pathFromAliceBits_depends_on_prefix {T : ℕ} (hTev : Even T) (y : TreeInput T 1)
    (b1 b2 : Fin (T / 2) → Bool) (j : ℕ) (hj : j ≤ T / 2)
    (hpref : bitPrefix b1 j hj = bitPrefix b2 j hj) :
    ∀ (k : ℕ) (hk : k ≤ T), k ≤ 2 * j →
      pathFromAliceBits hTev y b1 k hk = pathFromAliceBits hTev y b2 k hk := by
  intro k; induction k with
  | zero => intro _ _; funext i; exact Fin.elim0 i
  | succ k ih =>
    intro hk hkle; funext i
    unfold pathFromAliceBits
    by_cases hlt : i.val < k
    · rw [dif_pos hlt, dif_pos hlt, ih (Nat.le_of_succ_le hk) (by omega)]
    · rw [dif_neg hlt, dif_neg hlt]
      by_cases hev : k % 2 = 0
      · rw [dif_pos hev, dif_pos hev]
        have hk2 : k / 2 < j := by omega
        exact congrFun hpref ⟨k / 2, hk2⟩
      · rw [dif_neg hev, dif_neg hev, ih (Nat.le_of_succ_le hk) (by omega)]

/-- On a fixed erasure mask `e1`, `tStar ≤ tBob`, Bob tree `y`, and transcript `π` before `tBob`,
compute the stopping time `K_w(b) : Fin (T / 2 + 1)` directly from Alice's path bits `b` and `π`. -/
noncomputable def cutStopLenOfBits {T N : ℕ} (hTev : Even T)
    (strat : OrderedStrategy (TreeInput T 0) (TreeInput T 1) T N)
    (e1 : Fin N → Bool) (tStar tBob : Fin N) (hle : tStar.val ≤ tBob.val)
    (y : TreeInput T 1) (π : DeliveredBefore e1 tBob.val → Bool)
    (b : Fin (T / 2) → Bool) : Fin (T / 2 + 1) :=
  let s := strat.noiseless e1
  let πu : (u : ℕ) → u ≤ tStar.val → DeliveredBefore e1 u → Bool :=
    fun _ hu d => π ⟨d.1, lt_of_lt_of_le d.2 (le_trans hu hle)⟩
  let S := (Finset.univ : Finset (Fin T)).filter fun k =>
    k.val % 2 = 1 ∧ ∀ u : ℕ, ∀ hu : u ≤ tStar.val,
      ¬ bitCondEntropy s k u (pathFromAliceBits hTev y b k.val k.isLt.le) (πu u hu) ≤ theta0
  let m0 := if h : S.Nonempty then (S.min' h).val else T + 1
  ⟨min ((m0 + 1) / 2) (T / 2), Nat.lt_succ_of_le (min_le_right _ _)⟩

/-- `cutStopLenOfBits` agrees with `cutStopLen` whenever `transcriptBefore (strat.noiseless e1) tBob.val (x, y) = π`. -/
theorem cutStopLenOfBits_eq_cutStopLen {T N : ℕ} (hTev : Even T)
    (strat : OrderedStrategy (TreeInput T 0) (TreeInput T 1) T N)
    (e1 : Fin N → Bool) (tStar tBob : Fin N) (hle : tStar.val ≤ tBob.val)
    (x : TreeInput T 0) (y : TreeInput T 1) (π : DeliveredBefore e1 tBob.val → Bool)
    (htr : transcriptBefore (strat.noiseless e1) tBob.val (x, y) = π) :
    cutStopLenOfBits hTev strat e1 tStar tBob hle y π (alicePathBits hTev (x, y)) =
    cutStopLen strat e1 tStar (x, y) := by
  apply Fin.ext
  unfold cutStopLenOfBits cutStopLen cutIdx; dsimp only
  congr 2; congr 1
  have hSet : ((Finset.univ : Finset (Fin T)).filter fun k =>
        k.val % 2 = 1 ∧ ∀ u : ℕ, ∀ hu : u ≤ tStar.val,
          ¬ bitCondEntropy (strat.noiseless e1) k u (pathFromAliceBits hTev y (alicePathBits hTev (x, y)) k.val k.isLt.le)
              (fun d => π ⟨d.1, lt_of_lt_of_le d.2 (le_trans hu hle)⟩) ≤ theta0) =
      ((Finset.univ : Finset (Fin T)).filter fun k =>
        k.val % 2 = 1 ∧ tStar.val < hitLowSlot (strat.noiseless e1) k (x, y)) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    apply and_congr_right; intro _
    rw [pathFromAliceBits_eq_prefix hTev x y k.val k.isLt.le]
    have htr_u : ∀ (u : ℕ) (hu : u ≤ tStar.val),
        (fun d : DeliveredBefore e1 u => π ⟨d.1, lt_of_lt_of_le d.2 (le_trans hu hle)⟩) =
        transcriptBefore (strat.noiseless e1) u (x, y) := by
      intro u hu; funext d; rw [← htr]; rfl
    unfold hitLowSlot; dsimp only
    split_ifs with hne
    · constructor
      · intro hall; by_contra hle'; push Not at hle'
        have hmem := Finset.mem_filter.mp (Finset.min'_mem _ hne)
        have h := hall _ hle'
        rw [htr_u _ hle'] at h; exact h hmem.2
      · intro hlt u hu hle0
        rw [htr_u u hu] at hle0
        have hmem : u ∈ (Finset.range (N + 1)).filter (fun u =>
            bitCondEntropy (strat.noiseless e1) k u ((treeProtocol T).prefix x y k.val k.isLt.le)
              (transcriptBefore (strat.noiseless e1) u (x, y)) ≤ theta0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle0⟩
        have hmin := Finset.min'_le _ u hmem
        omega
    · constructor
      · intro _; have := tStar.isLt; omega
      · intro _ u hu hle0
        rw [htr_u u hu] at hle0
        exact hne ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle0⟩⟩
  rw [hSet]

/-- `cutStopLenOfBits` is a prefix stopping time (`IsPrefixStoppingTime`) on `Fin (T / 2) → Bool`! -/
theorem cutStopLenOfBits_isPrefixStoppingTime {T N : ℕ} (hTev : Even T)
    (strat : OrderedStrategy (TreeInput T 0) (TreeInput T 1) T N)
    (e1 : Fin N → Bool) (tStar tBob : Fin N) (hle : tStar.val ≤ tBob.val)
    (y : TreeInput T 1) (π : DeliveredBefore e1 tBob.val → Bool) :
    IsPrefixStoppingTime (cutStopLenOfBits hTev strat e1 tStar tBob hle y π) := by
  intro j hj b1 b2 hpref
  let s := strat.noiseless e1
  let πu : (u : ℕ) → u ≤ tStar.val → DeliveredBefore e1 u → Bool :=
    fun _ hu d => π ⟨d.1, lt_of_lt_of_le d.2 (le_trans hu hle)⟩
  let P_pred (b : Fin (T / 2) → Bool) (k : Fin T) : Prop :=
    k.val % 2 = 1 ∧ ∀ u : ℕ, ∀ hu : u ≤ tStar.val,
      ¬ bitCondEntropy s k u (pathFromAliceBits hTev y b k.val k.isLt.le) (πu u hu) ≤ theta0
  -- Key characterization: `j < (cutStopLenOfBits ... b).val ↔ j < T / 2 ∧ ∀ k : Fin T, k.val < 2 * j → ¬ P_pred b k`!
  have hchar : ∀ b : Fin (T / 2) → Bool,
      j < (cutStopLenOfBits hTev strat e1 tStar tBob hle y π b).val ↔
      j < T / 2 ∧ ∀ k : Fin T, k.val < 2 * j → ¬ P_pred b k := by
    intro b; unfold cutStopLenOfBits; dsimp only
    rw [lt_min_iff]
    set S := (Finset.univ : Finset (Fin T)).filter (P_pred b)
    by_cases hS : S.Nonempty
    · rw [dif_pos hS]
      have hmin_mem : S.min' hS ∈ S := Finset.min'_mem S hS
      have hmin_odd : (S.min' hS).val % 2 = 1 := (Finset.mem_filter.mp hmin_mem).2.1
      constructor
      · rintro ⟨h1, h2⟩; refine ⟨h2, fun k hk hPk => ?_⟩
        have hle_k : (S.min' hS).val ≤ k.val := Finset.min'_le S k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPk⟩)
        omega
      · rintro ⟨h2, hall⟩; refine ⟨?_, h2⟩
        have hge : 2 * j ≤ (S.min' hS).val := by
          by_contra hlt; push Not at hlt
          exact hall (S.min' hS) hlt (Finset.mem_filter.mp hmin_mem).2
        omega
    · rw [dif_neg hS]
      have hno : ∀ k : Fin T, ¬ P_pred b k := fun k hk => hS ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
      constructor
      · rintro ⟨_, h2⟩; exact ⟨h2, fun k _ => hno k⟩
      · rintro ⟨h2, _⟩; exact ⟨by omega, h2⟩
  rw [hchar b1, hchar b2]
  apply and_congr_right; intro _
  apply forall_congr'; intro k; apply imp_congr_right; intro hk
  have hpath := pathFromAliceBits_depends_on_prefix hTev y b1 b2 j hj hpref k.val k.isLt.le hk.le
  dsimp only [P_pred]; rw [hpath]

/-- `cutStopLen strat (maskW0 off L r e) tStar xy = cutStopLen strat (maskW1 off L r e tStar) tStar xy`
because `maskW0` and `maskW1` agree on all slots `< tStar`. -/
theorem cutStopLen_maskW0_eq_maskW1 {T N : ℕ}
    (strat : OrderedStrategy (TreeInput T 0) (TreeInput T 1) T N)
    (off L r : ℕ) (e : Fin N → Bool) (tStar : Fin N) (xy : TreeInput T 0 × TreeInput T 1) :
    cutStopLen strat (maskW0 off L r e) tStar xy = cutStopLen strat (maskW1 off L r e tStar) tStar xy := by
  have hagree : ∀ t : Fin N, t.val < tStar.val → maskW0 off L r e t = maskW1 off L r e tStar t := by
    intro t ht; unfold maskW0 maskW1
    have hne : t ≠ tStar := fun h => by subst h; exact lt_irrefl _ ht
    simp [hne]
  suffices hcut : cutIdx strat (maskW0 off L r e) tStar xy = cutIdx strat (maskW1 off L r e tStar) tStar xy by
    apply Fin.ext; unfold cutStopLen; dsimp only; rw [hcut]
  have hS_eq : ((Finset.univ : Finset (Fin T)).filter fun k =>
        k.val % 2 = 1 ∧ tStar.val < hitLowSlot (strat.noiseless (maskW0 off L r e)) k xy) =
      ((Finset.univ : Finset (Fin T)).filter fun k =>
        k.val % 2 = 1 ∧ tStar.val < hitLowSlot (strat.noiseless (maskW1 off L r e tStar)) k xy) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    apply and_congr_right; intro _
    have hbit : ∀ u ≤ tStar.val,
        bitCondEntropy (strat.noiseless (maskW0 off L r e)) k u ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
          (transcriptBefore (strat.noiseless (maskW0 off L r e)) u xy) =
        bitCondEntropy (strat.noiseless (maskW1 off L r e tStar)) k u ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le)
          (transcriptBefore (strat.noiseless (maskW1 off L r e tStar)) u xy) :=
      fun u hu => bitCondEntropy_eq_of_mask_eq_lt strat (maskW0 off L r e) (maskW1 off L r e tStar)
        tStar.val tStar.isLt.le hagree k u hu xy
    rw [lt_hitLowSlot_iff _ _ _ tStar.isLt.le, lt_hitLowSlot_iff _ _ _ tStar.isLt.le]
    exact ⟨fun h u hu => by rw [← hbit u hu]; exact h u hu,
           fun h u hu => by rw [hbit u hu]; exact h u hu⟩
  unfold cutIdx; dsimp only; rw [hS_eq]

/-- Projection of an erasure mask onto slots outside block `r`. -/
def maskOutside {N : ℕ} (off L r : ℕ) (e : Fin N → Bool) :
    {t : Fin N // ¬ inBlock off L r t} → Bool :=
  fun t => e t.1

/-- Conditioning `H(A | B, C)` on `C = c` splits as `∑ c, P(C = c) * H(A | B, C = c)`. -/
theorem condEntropy_triple_split {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
    [Nonempty Ω] [Nonempty α] (P : ProbDist Ω) (fA : Ω → α) (fB : Ω → β) (fC : Ω → γ) :
    condEntropy (P.map fun x => (fA x, (fB x, fC x))) =
    ∑ c : γ, (P.map fC).pmf c *
      condEntropy ((condDist (P.map fun x => (x, fC x)) c).map fun x => (fA x, fB x)) := by
  rw [condEntropy_eq_expect, probDist_map_snd]; unfold distExpect
  rw [Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl; intro c _
  by_cases hpc : 0 < (P.map fC).pmf c
  · rw [condEntropy_eq_expect]; rw [probDist_map_snd]; unfold distExpect; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro b _
    have hnum_c : ∀ x : Ω, (P.map fun x' => (x', fC x')).pmf (x, c) = if fC x = c then P.pmf x else 0 := by
      intro x; simp only [ProbDist.map]
      trans (∑ x', if x' = x then (if fC x = c then P.pmf x else 0) else 0)
      · apply Finset.sum_congr rfl; intro x' _
        by_cases h1 : x' = x
        · subst h1; by_cases h2 : fC x' = c
          · have hp : (x', fC x') = (x', c) := Prod.ext rfl h2
            rw [if_pos hp, if_pos rfl, if_pos h2]
          · have hp : (x', fC x') ≠ (x', c) := fun hh => h2 (congrArg Prod.snd hh)
            rw [if_neg hp, if_pos rfl, if_neg h2]
        · rw [if_neg (fun hh => h1 (congrArg Prod.fst hh)), if_neg h1]
      · rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
    have hmarg : ((P.map fun x => (fB x, fC x)).pmf (b, c)) =
        (P.map fC).pmf c * (((condDist (P.map fun x => (x, fC x)) c).map fB).pmf b) := by
      have hm1 : (P.map fun x => (fB x, fC x)).pmf (b, c) =
          ∑ x, if (fB x, fC x) = (b, c) then P.pmf x else 0 := by
        simp only [ProbDist.map]; apply Finset.sum_congr rfl; intro x _; split_ifs <;> rfl
      have hm2 : ((condDist (P.map fun x => (x, fC x)) c).map fB).pmf b =
          ∑ x, if fB x = b then (condDist (P.map fun x => (x, fC x)) c).pmf x else 0 := by simp only [ProbDist.map]
      rw [hm1, hm2, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro x _
      by_cases hfb : fB x = b
      · rw [if_pos hfb, condDist_pmf _ (by rw [probDist_map_snd]; exact hpc), probDist_map_snd, hnum_c x]
        by_cases hfc : fC x = c
        · rw [if_pos (Prod.ext hfb hfc), if_pos hfc, mul_div_cancel₀ _ hpc.ne']
        · rw [if_neg (fun hh => hfc (congrArg Prod.snd hh)), if_neg hfc, zero_div, mul_zero]
      · rw [if_neg (fun hh => hfb (congrArg Prod.fst hh)), if_neg hfb, mul_zero]
    rw [← mul_assoc, ← hmarg]
    by_cases hpbc : 0 < (P.map fun x => (fB x, fC x)).pmf (b, c)
    · have hpb_pos : 0 < ((condDist (P.map fun x => (x, fC x)) c).map fB).pmf b := by
        rw [hmarg] at hpbc; exact pos_of_mul_pos_right hpbc hpc.le
      apply congrArg (((P.map fun x => (fB x, fC x)).pmf (b, c)) * ·)
      apply congrArg shannonEntropy; apply probDist_eq_of_pmf'; intro a
      rw [condDist_pmf _ (by rw [probDist_map_snd]; exact hpbc),
          condDist_pmf _ (by rw [probDist_map_snd]; exact hpb_pos),
          probDist_map_snd, probDist_map_snd, hmarg]
      have hnum_ab : (((condDist (P.map fun x => (x, fC x)) c).map fun x => (fA x, fB x)).pmf (a, b)) * (P.map fC).pmf c =
          (P.map fun x => (fA x, (fB x, fC x))).pmf (a, (b, c)) := by
        have hm3 : ((condDist (P.map fun x => (x, fC x)) c).map fun x => (fA x, fB x)).pmf (a, b) =
            ∑ x, if (fA x, fB x) = (a, b) then (condDist (P.map fun x => (x, fC x)) c).pmf x else 0 := by
          simp only [ProbDist.map]
        have hm4 : (P.map fun x => (fA x, (fB x, fC x))).pmf (a, (b, c)) =
            ∑ x, if (fA x, (fB x, fC x)) = (a, (b, c)) then P.pmf x else 0 := by
          simp only [ProbDist.map]; apply Finset.sum_congr rfl; intro x _; split_ifs <;> rfl
        rw [hm3, hm4, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro x _
        by_cases hab : (fA x, fB x) = (a, b)
        · rw [if_pos hab, condDist_pmf _ (by rw [probDist_map_snd]; exact hpc), probDist_map_snd, hnum_c x]
          by_cases hfc : fC x = c
          · have h3 : (fA x, (fB x, fC x)) = (a, (b, c)) :=
              Prod.ext (congrArg (fun p : α × β => p.1) hab) (Prod.ext (congrArg (fun p : α × β => p.2) hab) hfc)
            rw [if_pos hfc, div_mul_cancel₀ _ hpc.ne', if_pos h3]
          · have h3 : (fA x, (fB x, fC x)) ≠ (a, (b, c)) :=
              fun hh => hfc (congrArg (fun q : α × (β × γ) => q.2.2) hh)
            rw [if_neg hfc, zero_div, zero_mul, if_neg h3]
        · have h3 : (fA x, (fB x, fC x)) ≠ (a, (b, c)) :=
            fun hh => hab (Prod.ext (congrArg (fun q : α × (β × γ) => q.1) hh) (congrArg (fun q : α × (β × γ) => q.2.1) hh))
          rw [if_neg hab, zero_mul, if_neg h3]
      rw [← hnum_ab]; field_simp [hpc.ne', hpb_pos.ne']
    · have h0 : (P.map fun x => (fB x, fC x)).pmf (b, c) = 0 :=
        le_antisymm (not_lt.mp hpbc) (ProbDist.nonneg _ _)
      rw [h0, zero_mul, zero_mul]
  · have h0 : (P.map fC).pmf c = 0 := le_antisymm (not_lt.mp hpc) (ProbDist.nonneg _ _)
    rw [h0, zero_mul]; apply Finset.sum_eq_zero; intro b _
    have h0bc : (P.map fun x => (fB x, fC x)).pmf (b, c) = 0 := by
      apply le_antisymm _ (ProbDist.nonneg _ _); rw [← h0]; simp only [ProbDist.map]
      apply Finset.sum_le_sum; intro x _
      by_cases h1 : (fB x, fC x) = (b, c)
      · rw [if_pos h1, if_pos (congrArg Prod.snd h1)]
      · rw [if_neg h1]; split_ifs; exact P.nonneg _; exact le_rfl
    rw [h0bc, zero_mul]

/-- Law of total expectation for `condDist` along any function `g : Ω → γ`. -/
theorem distExpect_condDist_total {Ω γ : Type*} [Fintype Ω] [Fintype γ] [Nonempty Ω]
    (P : ProbDist Ω) (g : Ω → γ) (f : Ω → ℝ) :
    distExpect P f =
    ∑ w : γ, (P.map g).pmf w * distExpect (condDist (P.map fun x => (x, g x)) w) f := by
  unfold distExpect
  trans (∑ w, ∑ x, if g x = w then P.pmf x * f x else 0)
  · rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro x _
    symm; exact (Finset.sum_eq_single (g x) (fun w' _ hw' => if_neg (Ne.symm hw')) (fun h => (h (Finset.mem_univ _)).elim)).trans (if_pos rfl)
  · apply Finset.sum_congr rfl; intro w _
    by_cases hpos : 0 < (P.map g).pmf w
    · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _
      rw [condDist_pmf _ (by rw [probDist_map_snd]; exact hpos), probDist_map_snd]
      have hnum : (P.map fun x' => (x', g x')).pmf (x, w) = if g x = w then P.pmf x else 0 := by
        simp only [ProbDist.map]
        trans (∑ x', if x' = x then (if g x = w then P.pmf x else 0) else 0)
        · apply Finset.sum_congr rfl; intro x' _
          by_cases h1 : x' = x
          · subst h1; by_cases h2 : g x' = w
            · have hp : (x', g x') = (x', w) := Prod.ext rfl h2
              rw [if_pos hp, if_pos rfl, if_pos h2]
            · have hp : (x', g x') ≠ (x', w) := fun hh => h2 (congrArg Prod.snd hh)
              rw [if_neg hp, if_pos rfl, if_neg h2]
          · rw [if_neg (fun hh => h1 (congrArg Prod.fst hh)), if_neg h1]
        · exact (Finset.sum_eq_single x (fun x' _ hne => if_neg hne) (fun h => (h (Finset.mem_univ _)).elim)).trans (if_pos rfl)
      rw [hnum, ← mul_assoc, mul_div_cancel₀ _ hpos.ne']; split_ifs <;> ring
    · have h0 : (P.map g).pmf w = 0 := le_antisymm (not_lt.mp hpos) (ProbDist.nonneg _ _)
      rw [h0, zero_mul]; apply Finset.sum_eq_zero; intro x _
      split_ifs with hgw
      · have hx0 : P.pmf x = 0 := by
          have hle := Finset.single_le_sum (f := fun x' => if g x' = w then P.pmf x' else 0)
            (fun x' _ => by split_ifs; exact P.nonneg _; exact le_rfl) (Finset.mem_univ x)
          rw [if_pos hgw] at hle
          have hmap : (P.map g).pmf w = ∑ x', if g x' = w then P.pmf x' else 0 := by
            simp only [ProbDist.map]
          linarith [P.nonneg x]
        rw [hx0, zero_mul]
      · rfl

set_option maxHeartbeats 800000 in
/-- **Single `(r, tStar, tBob)` World-1 martingale lower bound (Theorem 3, Step 2).**
Applies Lemma 8 on every conditioning fiber of `world1BobView strat off L r tStar tBob`,
yielding `p ∈ [0, 1]` with `I(U_{tStar}^{(1)}; P_{odd, < m₀}^{(1)} | W_Bob^{(1)}) ≤ h₂(p) + p`
and `(2 / 5) * p ≤ E_{World 1}[min(aliceMinoritySumBefore, 1)]`. -/
theorem world1_minority_sum_lower_single {T N : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hTev : Even T) (off L r : ℕ)
    (strat : OrderedStrategy (TreeInput T 0) (TreeInput T 1) T N)
    (tStar tBob : Fin N) (htStar_in : inBlock off L r tStar) (hlt : tStar.val ≤ tBob.val) :
    let P := jointLaw T N ε hε0.le hε1.le
    ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧
      (condEntropy (P.map fun xye =>
          (strat.send xye.1.1 xye.1.2 tStar
            (strat.run xye.1.1 xye.1.2 (maskW0 off L r xye.2) tStar.val tStar.isLt.le),
           world1BobView strat off L r tStar tBob xye)) -
       condEntropy (P.map fun xye =>
          (strat.send xye.1.1 xye.1.2 tStar
            (strat.run xye.1.1 xye.1.2 (maskW0 off L r xye.2) tStar.val tStar.isLt.le),
           (stoppedPrefixOf (fun _ => cutStopLen strat (maskW0 off L r xye.2) tStar xye.1) (alicePathBits hTev xye.1),
            world1BobView strat off L r tStar tBob xye)))) ≤
        binaryEntropy p + p ∧
      (2 / 5 : ℝ) * p ≤
        maskExpect ε hε0.le hε1.le (fun e =>
          distExpect (treeLaw T) (fun xy =>
            min (aliceMinoritySumBefore strat (maskW1 off L r e tStar) tStar tBob.val xy) 1)) := by
  intro P
  let W1 := world1BobView strat off L r tStar tBob
  let U : (TreeInput T 0 × TreeInput T 1) × (Fin N → Bool) → Bool := fun xye =>
    strat.send xye.1.1 xye.1.2 tStar (strat.run xye.1.1 xye.1.2 (maskW0 off L r xye.2) tStar.val tStar.isLt.le)
  let Bstop : (TreeInput T 0 × TreeInput T 1) × (Fin N → Bool) → StoppedPrefix (T / 2) := fun xye =>
    stoppedPrefixOf (fun _ => cutStopLen strat (maskW0 off L r xye.2) tStar xye.1) (alicePathBits hTev xye.1)
  have hcond_split := condEntropy_triple_split P U Bstop W1
  -- Helper: total expectation of `P` conditioned on `W1`:
  have htot_P : ∀ f : (TreeInput T 0 × TreeInput T 1) × (Fin N → Bool) → ℝ,
      distExpect P f = ∑ w, (P.map W1).pmf w * distExpect (condDist (P.map fun xye => (xye, W1 xye)) w) f :=
    fun f => distExpect_condDist_total P W1 f
  -- For each fiber `w` with `0 < (P.map W1).pmf w`, construct `pw ∈ [0, 1]` via Lemma 8!
  have hfiber : ∀ w, 0 < (P.map W1).pmf w →
      ∃ pw : ℝ, 0 ≤ pw ∧ pw ≤ 1 ∧
        shannonEntropy (condDist (P.map fun xye => (U xye, W1 xye)) w) -
          condEntropy ((condDist (P.map fun xye => (xye, W1 xye)) w).map fun xye => (U xye, Bstop xye)) ≤
          binaryEntropy pw + pw ∧
        (2 / 5 : ℝ) * pw ≤
          distExpect (condDist (P.map fun xye => (xye, W1 xye)) w) (fun xye =>
            min (aliceMinoritySumBefore strat (maskW1 off L r xye.2 tStar) tStar tBob.val xye.1) 1) := by
    intro w hpos
    obtain ⟨xye0, hxye0⟩ : ∃ xye0, W1 xye0 = w := by
      by_contra hno; push Not at hno
      have h0 : (P.map W1).pmf w = 0 := by
        simp only [ProbDist.map]; apply Finset.sum_eq_zero; intro xye _; simp [hno xye]
      linarith
    set y := xye0.1.2
    set e1 := maskW1 off L r xye0.2 tStar
    set s1 := strat.noiseless e1
    set π := transcriptBefore s1 tBob.val xye0.1
    set Pw := condDist (P.map fun xye => (xye, W1 xye)) w
    have hW1_eq : ∀ xye, W1 xye = w ↔
        xye.1.2 = y ∧ maskOutside off L r xye.2 = maskOutside off L r xye0.2 ∧ transcriptBefore s1 tBob.val xye.1 = π := by
      intro xye; constructor
      · intro hW
        have heq := hW.trans hxye0.symm
        have hy : xye.1.2 = y := congrArg (fun q => q.1.1) heq
        have hout : maskOutside off L r xye.2 = maskOutside off L r xye0.2 := congrArg (fun q => q.1.2) heq
        have he1 : maskW1 off L r xye.2 tStar = e1 := by
          funext t; dsimp only [e1, maskW1]
          by_cases h1 : t = tStar
          · rw [if_pos h1, if_pos h1]
          · rw [if_neg h1, if_neg h1]
            by_cases h2 : inBlock off L r t
            · rw [if_pos h2, if_pos h2]
            · rw [if_neg h2, if_neg h2]; exact congrFun hout ⟨t, h2⟩
        have hhb : (fun u : Fin tBob.val => heardBob strat (xye.1, e1) ⟨u.val, lt_trans u.isLt tBob.isLt⟩) =
            (fun u : Fin tBob.val => heardBob strat (xye0.1, e1) ⟨u.val, lt_trans u.isLt tBob.isLt⟩) := by
          have h := congrArg Prod.snd heq; dsimp only [W1, world1BobView] at h; rw [he1] at h; exact h
        exact ⟨hy, hout, transcriptBefore_of_bobView strat e1 tBob xye.1 xye0.1 hy
          (fun u => congrFun hhb u)⟩
      · rintro ⟨hy, hout, htr⟩
        have he1 : maskW1 off L r xye.2 tStar = e1 := by
          funext t; dsimp only [e1, maskW1]
          by_cases h1 : t = tStar
          · rw [if_pos h1, if_pos h1]
          · rw [if_neg h1, if_neg h1]
            by_cases h2 : inBlock off L r t
            · rw [if_pos h2, if_pos h2]
            · rw [if_neg h2, if_neg h2]; exact congrFun hout ⟨t, h2⟩
        rw [← hxye0]; apply Prod.ext
        · exact Prod.ext hy hout
        · funext u; dsimp only [W1, world1BobView]; rw [he1]
          set v : Fin N := ⟨u.val, lt_trans u.isLt tBob.isLt⟩
          unfold heardBob heard
          by_cases hs : strat.schedule v = true
          · simp [hs]
          · have hsF : strat.schedule v = false := Bool.eq_false_iff.mpr hs
            simp only [Fin.castLE_refl, hsF, Bool.false_eq_true, ↓reduceIte]
            have h1 := strat.run_castLE xye.1.1 xye.1.2 e1 v.isLt le_rfl (Fin.last v.val)
            have h2 := strat.run_castLE xye0.1.1 xye0.1.2 e1 v.isLt le_rfl (Fin.last v.val)
            have hcast : Fin.castLE v.isLt (Fin.last v.val) = v := Fin.ext rfl
            rw [hcast] at h1 h2; rw [h1, h2, strat.run_last, strat.run_last]
            by_cases hev : e1 v = true
            · simp [hev]
            · have hevF : e1 v = false := Bool.eq_false_iff.mpr hev
              simp only [hevF, Bool.false_eq_true, ↓reduceIte]
              rw [send_eq_noiseless_transcript strat e1 xye.1 v hevF,
                  send_eq_noiseless_transcript strat e1 xye0.1 v hevF]
              exact congrArg some (congrFun htr ⟨⟨v, hevF⟩, u.isLt⟩)
    -- Rectangle for `(Fin.elim0, π)` at `tBob`:
    obtain ⟨Aw, Bw, hrectw⟩ := simultaneous_prefix_finset_rect_bw s1 (Nat.zero_le T) Fin.elim0 π
    have hxy0_in : xye0.1.1 ∈ Aw ∧ y ∈ Bw :=
      (hrectw xye0.1.1 y).mp (Prod.ext (funext fun i => Fin.elim0 i) rfl)
    have hAw_ne : Aw.Nonempty := ⟨xye0.1.1, hxy0_in.1⟩
    set Px := uniformOn Aw hAw_ne
    -- Marginal of `Pw` on `xye.1.1` is `Px = uniformOn Aw hAw_ne`!
    have hPw_fst : Pw.map (fun xye => xye.1.1) = Px := by
      apply probDist_eq_of_pmf'; intro x
      simp only [ProbDist.map]
      -- Define `Mout := ∑ e, if maskOutside off L r e = maskOutside off L r xye0.2 then iidDist (bernoulli ε) e else 0`:
      set maskD := Bridge.iidDist (ProbDist.bernoulli ε hε0.le hε1.le) N
      set Mout : ℝ := ∑ e : Fin N → Bool,
        if maskOutside off L r e = maskOutside off L r xye0.2 then maskD.pmf e else 0
      have hMout_pos : 0 < Mout := by
        have hpos_e : 0 < maskD.pmf xye0.2 := by
          simp only [maskD, Bridge.iidDist, ProbDist.bernoulli]; apply Finset.prod_pos; intro i _; split_ifs <;> linarith
        have hle := Finset.single_le_sum
          (f := fun e => if maskOutside off L r e = maskOutside off L r xye0.2 then maskD.pmf e else 0)
          (fun e _ => by split_ifs; exact maskD.nonneg _; exact le_rfl)
          (Finset.mem_univ xye0.2)
        rw [if_pos rfl] at hle; exact lt_of_lt_of_le hpos_e hle
      have hC_pos : (0 : ℝ) < (Fintype.card (TreeInput T 0) * Fintype.card (TreeInput T 1) : ℝ) := by positivity
      have hA_pos : (0 : ℝ) < (Aw.card : ℝ) := by exact_mod_cast hAw_ne.card_pos
      have hden : (P.map W1).pmf w =
          (Aw.card : ℝ) / (Fintype.card (TreeInput T 0) * Fintype.card (TreeInput T 1) : ℝ) * Mout := by
        simp only [ProbDist.map, P, jointLaw, ProbDist.prod, treeLaw, ProbDist.uniform]
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        trans (∑ x' : TreeInput T 0, if x' ∈ Aw then
            ∑ y' : TreeInput T 1, if y' = y then
              ∑ e : Fin N → Bool, if maskOutside off L r e = maskOutside off L r xye0.2 then
                1 / (Fintype.card (TreeInput T 0) : ℝ) * (1 / (Fintype.card (TreeInput T 1) : ℝ)) *
                  maskD.pmf e
              else 0 else 0 else 0)
        · apply Finset.sum_congr rfl; intro x' _
          by_cases hx' : x' ∈ Aw
          · rw [if_pos hx']; apply Finset.sum_congr rfl; intro y' _
            by_cases hy' : y' = y
            · rw [if_pos hy']; apply Finset.sum_congr rfl; intro e _
              have htr' : transcriptBefore s1 tBob.val (x', y') = π := by
                rw [hy']; exact (Prod.ext_iff.mp ((hrectw x' y).mpr ⟨hx', hxy0_in.2⟩)).2
              by_cases he : maskOutside off L r e = maskOutside off L r xye0.2
              · rw [if_pos ((hW1_eq ((x', y'), e)).mpr ⟨hy', he, htr'⟩), if_pos he]
              · rw [if_neg (fun h => he ((hW1_eq ((x', y'), e)).mp h).2.1), if_neg he]
            · rw [if_neg hy']; apply Finset.sum_eq_zero; intro e _
              rw [if_neg (fun h => hy' ((hW1_eq ((x', y'), e)).mp h).1)]
          · rw [if_neg hx']; apply Finset.sum_eq_zero; intro y' _
            apply Finset.sum_eq_zero; intro e _
            rw [if_neg (fun h => by
              have hm := (hW1_eq ((x', y'), e)).mp h
              have htr' : transcriptBefore s1 tBob.val (x', y) = π := hm.1 ▸ hm.2.2
              exact hx' ((hrectw x' y).mp (Prod.ext (funext fun i => Fin.elim0 i) htr')).1)]
        · simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          have hfac : ∀ x' ∈ Aw, (∑ e : Fin N → Bool, if maskOutside off L r e = maskOutside off L r xye0.2 then
                1 / (Fintype.card (TreeInput T 0) : ℝ) * (1 / (Fintype.card (TreeInput T 1) : ℝ)) *
                  maskD.pmf e else 0) =
              1 / (Fintype.card (TreeInput T 0) * Fintype.card (TreeInput T 1) : ℝ) * Mout := by
            intro x' _; dsimp only [Mout]; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro e _
            split_ifs <;> ring
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_congr rfl hfac, Finset.sum_const, nsmul_eq_mul]; ring
      have hnum_x : (∑ xye, if xye.1.1 = x then Pw.pmf xye else 0) =
          (if x ∈ Aw then 1 / (Fintype.card (TreeInput T 0) * Fintype.card (TreeInput T 1) : ℝ) * Mout else 0) /
          (P.map W1).pmf w := by
        trans ((∑ xye, if xye.1.1 = x ∧ W1 xye = w then P.pmf xye else 0) / (P.map W1).pmf w)
        · rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro xye _
          by_cases hx1 : xye.1.1 = x
          · rw [if_pos hx1, condDist_pmf _ (by rw [probDist_map_snd]; exact hpos), probDist_map_snd]
            congr 1; simp only [ProbDist.map]
            trans (∑ xye', if xye' = xye then (if xye.1.1 = x ∧ W1 xye = w then P.pmf xye else 0) else 0)
            · apply Finset.sum_congr rfl; intro xye' _
              by_cases h1 : xye' = xye
              · subst h1; by_cases h2 : W1 xye' = w
                · have hp : (xye', W1 xye') = (xye', w) := Prod.ext rfl h2
                  rw [if_pos hp, if_pos rfl, if_pos ⟨hx1, h2⟩]
                · have hp : (xye', W1 xye') ≠ (xye', w) := fun hh => h2 (congrArg Prod.snd hh)
                  rw [if_neg hp, if_pos rfl, if_neg (fun hh => h2 hh.2)]
              · rw [if_neg (fun hh => h1 (congrArg Prod.fst hh)), if_neg h1]
            · rw [Finset.sum_eq_single xye]
              · rw [if_pos rfl]
              · intro xye' _ hne; exact if_neg hne
              · intro h; exact (h (Finset.mem_univ _)).elim
          · rw [if_neg hx1, if_neg (fun hh => hx1 hh.1), zero_div]
        · congr 1; simp only [P, jointLaw, ProbDist.prod, treeLaw, ProbDist.uniform]
          rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
          trans (∑ x' : TreeInput T 0, if x' = x then
              if x ∈ Aw then
                ∑ y' : TreeInput T 1, if y' = y then
                  ∑ e : Fin N → Bool, if maskOutside off L r e = maskOutside off L r xye0.2 then
                    1 / (Fintype.card (TreeInput T 0) : ℝ) * (1 / (Fintype.card (TreeInput T 1) : ℝ)) *
                      maskD.pmf e
                  else 0 else 0 else 0 else 0)
          · apply Finset.sum_congr rfl; intro x' _
            by_cases hx' : x' = x
            · subst hx'; rw [if_pos rfl]
              by_cases hxAw : x' ∈ Aw
              · rw [if_pos hxAw]; apply Finset.sum_congr rfl; intro y' _
                by_cases hy' : y' = y
                · rw [if_pos hy']; apply Finset.sum_congr rfl; intro e _
                  have htr' : transcriptBefore s1 tBob.val (x', y') = π := by
                    rw [hy']; exact (Prod.ext_iff.mp ((hrectw x' y).mpr ⟨hxAw, hxy0_in.2⟩)).2
                  by_cases he : maskOutside off L r e = maskOutside off L r xye0.2
                  · rw [if_pos ⟨rfl, (hW1_eq ((x', y'), e)).mpr ⟨hy', he, htr'⟩⟩, if_pos he]
                  · rw [if_neg (fun h => he ((hW1_eq ((x', y'), e)).mp h.2).2.1), if_neg he]
                · rw [if_neg hy']; apply Finset.sum_eq_zero; intro e _
                  rw [if_neg (fun h => hy' ((hW1_eq ((x', y'), e)).mp h.2).1)]
              · rw [if_neg hxAw]; apply Finset.sum_eq_zero; intro y' _
                apply Finset.sum_eq_zero; intro e _
                rw [if_neg (fun h => by
                  have hm := (hW1_eq ((x', y'), e)).mp h.2
                  have htr' : transcriptBefore s1 tBob.val (x', y) = π := hm.1 ▸ hm.2.2
                  exact hxAw ((hrectw x' y).mp (Prod.ext (funext fun i => Fin.elim0 i) htr')).1)]
            · rw [if_neg hx']; apply Finset.sum_eq_zero; intro y' _
              apply Finset.sum_eq_zero; intro e _; rw [if_neg (fun h => hx' h.1)]
          · simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            by_cases hxAw : x ∈ Aw
            · rw [if_pos hxAw, if_pos hxAw]; dsimp only [Mout]; rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro e _; split_ifs <;> ring
            · rw [if_neg hxAw, if_neg hxAw]
      have hnum_x' : (∑ xye, if xye.1.1 = x then Pw.pmf xye else 0) = Px.pmf x := by
        rw [hnum_x, hden]; dsimp only [Px, uniformOn]
        by_cases hxAw : x ∈ Aw
        · rw [if_pos hxAw, if_pos hxAw]; field_simp [hC_pos.ne', hA_pos.ne', hMout_pos.ne']
        · rw [if_neg hxAw, if_neg hxAw, zero_div]
      exact (by convert hnum_x')
    -- Define `K_w` and `J` on `Fin (T / 2) → Bool`:
    let K_w := cutStopLenOfBits hTev strat e1 tStar tBob hlt y π
    let uOfX : TreeInput T 0 → Bool := fun x => U ((x, y), xye0.2)
    let J : ProbDist ((Fin (T / 2) → Bool) × Bool) := Px.map fun x => (alicePathBits hTev (x, y), uOfX x)
    have hPw_supp : ∀ xye, Pw.pmf xye ≠ 0 → W1 xye = w := by
      intro xye hne; by_contra hnw; apply hne
      rw [condDist_pmf _ (by rw [probDist_map_snd]; exact hpos)]
      have hnum : (P.map fun xye' => (xye', W1 xye')).pmf (xye, w) = 0 := by
        simp only [ProbDist.map]; apply Finset.sum_eq_zero; intro xye' _; split_ifs with h
        · exfalso; have h1 : xye' = xye := congrArg Prod.fst h; subst h1; exact hnw (congrArg Prod.snd h)
        · rfl
      rw [hnum, zero_div]
    -- On `W1 xye = w`, `U xye = uOfX xye.1.1` and `Bstop xye = stoppedPrefixOf K_w (alicePathBits hTev (xye.1.1, y))`:
    have hUB_on_w : ∀ xye, W1 xye = w →
        U xye = uOfX xye.1.1 ∧ Bstop xye = stoppedPrefixOf K_w (alicePathBits hTev (xye.1.1, y)) := by
      intro xye hW
      have ⟨hy, hout, htr⟩ := (hW1_eq xye).mp hW
      have hm0_eq : maskW0 off L r xye.2 = maskW0 off L r xye0.2 := by
        funext t; unfold maskW0
        by_cases h1 : inBlock off L r t
        · simp [h1]
        · have := congrFun hout ⟨t, h1⟩; simp [h1, maskOutside] at this ⊢; exact this
      have hm1_eq : maskW1 off L r xye.2 tStar = e1 := by
        funext t; dsimp only [e1, maskW1]
        by_cases h1 : t = tStar
        · rw [if_pos h1, if_pos h1]
        · rw [if_neg h1, if_neg h1]
          by_cases h2 : inBlock off L r t
          · rw [if_pos h2, if_pos h2]
          · rw [if_neg h2, if_neg h2]; exact congrFun hout ⟨t, h2⟩
      constructor
      · dsimp only [U, uOfX]; rw [hy, hm0_eq]
      · dsimp only [Bstop]; rw [cutStopLen_maskW0_eq_maskW1, hm1_eq]
        have hxy_eq : xye.1 = (xye.1.1, y) := Prod.ext rfl hy
        rw [hxy_eq]
        have hKeq : cutStopLen strat e1 tStar (xye.1.1, y) = K_w (alicePathBits hTev (xye.1.1, y)) :=
          (cutStopLenOfBits_eq_cutStopLen hTev strat e1 tStar tBob hlt xye.1.1 y π (hxy_eq ▸ htr)).symm
        have hsp_eq : ∀ (k₁ k₂ : Fin (T / 2 + 1)) (h : k₁ = k₂) (b : Fin (T / 2) → Bool),
            (⟨k₁, bitPrefix b k₁.val (Nat.le_of_lt_succ k₁.isLt)⟩ : StoppedPrefix (T / 2)) =
            ⟨k₂, bitPrefix b k₂.val (Nat.le_of_lt_succ k₂.isLt)⟩ := fun _ _ h _ => by subst h; rfl
        exact hsp_eq _ _ hKeq _
    -- Apply Lemma 8 to `J` and `K_w`!
    have hL8_mi := stopped_prefix_mutualInfo_le J K_w
    have hL8_min := stopped_prefix_minority_sum_ge J.fst K_w (cutStopLenOfBits_isPrefixStoppingTime hTev strat e1 tStar tBob hlt y π)
    set pw := distProb J.fst (fun b => stoppedPrefixOf K_w b ≠ stoppedPrefixOf K_w (greedyMapSeq J.fst))
    have hpw0 : 0 ≤ pw := distExpect_nonneg _ fun _ => by split_ifs <;> norm_num
    have hpw1 : pw ≤ 1 := (distExpect_mono _ fun _ => by split_ifs <;> norm_num).trans (distExpect_const _ 1).le
    refine ⟨pw, hpw0, hpw1, ?_, ?_⟩
    · -- Match MI in `hL8_mi` with `shannonEntropy (condDist (U | W1) w) - condEntropy (Pw.map (U, Bstop))`!
      have hPw_UB : Pw.map (fun xye => (U xye, Bstop xye)) =
          J.map (fun bz => (bz.2, stoppedPrefixOf K_w bz.1)) := by
        rw [show J.map (fun bz => (bz.2, stoppedPrefixOf K_w bz.1)) =
            Px.map (fun x => (uOfX x, stoppedPrefixOf K_w (alicePathBits hTev (x, y)))) by rw [probDist_map_map]; rfl]
        rw [← hPw_fst, probDist_map_map]
        apply probDist_eq_of_pmf'; intro q; simp only [ProbDist.map, Function.comp_def]
        apply Finset.sum_congr rfl; intro xye _
        by_cases h0 : Pw.pmf xye = 0
        · simp [h0]
        · have ⟨h1, h2⟩ := hUB_on_w xye (hPw_supp xye h0)
          by_cases hq : (U xye, Bstop xye) = q
          · rw [if_pos hq, if_pos (by rw [← h1, ← h2]; exact hq)]
          · rw [if_neg hq, if_neg (by rw [← h1, ← h2]; exact hq)]
      have hU_dist : condDist (P.map fun xye => (U xye, W1 xye)) w = (J.map fun bz => (stoppedPrefixOf K_w bz.1, bz.2)).snd := by
        rw [probDist_map_snd]
        have h1 : (Pw.map (fun xye => (U xye, Bstop xye))).fst = J.map Prod.snd := by
          rw [hPw_UB, probDist_map_fst, probDist_map_map]
        rw [← h1, probDist_map_fst]
        apply probDist_eq_of_pmf'; intro u
        rw [condDist_pmf _ (by rw [probDist_map_snd]; exact hpos), probDist_map_snd]
        have hmap_l : (P.map fun xye => (U xye, W1 xye)).pmf (u, w) =
            ∑ xye, if (U xye, W1 xye) = (u, w) then P.pmf xye else 0 := by
          simp only [ProbDist.map]; apply Finset.sum_congr rfl; intro xye _; split_ifs <;> rfl
        have hmap_r : (Pw.map U).pmf u = ∑ xye, if U xye = u then Pw.pmf xye else 0 := by
          simp only [ProbDist.map]; apply Finset.sum_congr rfl; intro xye _; split_ifs <;> rfl
        rw [hmap_l, hmap_r, Finset.sum_div]; apply Finset.sum_congr rfl; intro xye _
        by_cases hu : U xye = u
        · rw [if_pos hu, condDist_pmf _ (by rw [probDist_map_snd]; exact hpos), probDist_map_snd]
          have hnum : (P.map fun xye' => (xye', W1 xye')).pmf (xye, w) = if W1 xye = w then P.pmf xye else 0 := by
            simp only [ProbDist.map]
            trans (∑ xye', if xye' = xye then (if W1 xye = w then P.pmf xye else 0) else 0)
            · apply Finset.sum_congr rfl; intro xye' _
              by_cases h1 : xye' = xye
              · subst h1; by_cases h2 : W1 xye' = w
                · have hp : (xye', W1 xye') = (xye', w) := Prod.ext rfl h2
                  rw [if_pos hp, if_pos rfl, if_pos h2]
                · have hp : (xye', W1 xye') ≠ (xye', w) := fun hh => h2 (congrArg Prod.snd hh)
                  rw [if_neg hp, if_pos rfl, if_neg h2]
              · rw [if_neg (fun hh => h1 (congrArg Prod.fst hh)), if_neg h1]
            · rw [Finset.sum_eq_single xye]
              · rw [if_pos rfl]
              · intro xye' _ hne; exact if_neg hne
              · intro h; exact (h (Finset.mem_univ _)).elim
          rw [hnum]
          by_cases hW : W1 xye = w
          · rw [if_pos (Prod.ext hu hW), if_pos hW]
          · rw [if_neg (fun hh => hW (congrArg Prod.snd hh)), if_neg hW]
        · rw [if_neg (fun hh => hu (congrArg Prod.fst hh)), if_neg hu, zero_div]
      have hmi_eq : mutualInfo (J.map fun bz => (stoppedPrefixOf K_w bz.1, bz.2)) =
          shannonEntropy (condDist (P.map fun xye => (U xye, W1 xye)) w) -
          condEntropy (Pw.map fun xye => (U xye, Bstop xye)) := by
        have hswap_mi : ∀ {α β : Type} [Fintype α] [Fintype β] (Q : ProbDist (α × β)),
            mutualInfo Q = mutualInfo (Q.map Prod.swap) := by
          intro α β _ _ Q
          unfold mutualInfo
          have hfst : (Q.map Prod.swap).fst = Q.snd := by
            apply probDist_eq_of_pmf'; intro b
            simp only [ProbDist.fst, ProbDist.snd, ProbDist.map]
            apply Finset.sum_congr rfl; intro a _
            rw [Fintype.sum_prod_type]
            trans (∑ a', ∑ b', if (a', b') = (a, b) then Q.pmf (a', b') else 0)
            · apply Finset.sum_congr rfl; intro a' _; apply Finset.sum_congr rfl; intro b' _
              simp [Prod.swap, Prod.ext_iff, and_comm]
            · exact (Finset.sum_eq_single a (fun a' _ ha' => Finset.sum_eq_zero fun b' _ => if_neg (fun hh => ha' (congrArg Prod.fst hh))) (fun h => (h (Finset.mem_univ _)).elim)).trans
                ((Finset.sum_eq_single b (fun b' _ hb' => if_neg (fun hh => hb' (congrArg Prod.snd hh))) (fun h => (h (Finset.mem_univ _)).elim)).trans (if_pos rfl))
          have hsnd : (Q.map Prod.swap).snd = Q.fst := by
            apply probDist_eq_of_pmf'; intro a
            simp only [ProbDist.fst, ProbDist.snd, ProbDist.map]
            apply Finset.sum_congr rfl; intro b _
            rw [Fintype.sum_prod_type]
            trans (∑ a', ∑ b', if (a', b') = (a, b) then Q.pmf (a', b') else 0)
            · apply Finset.sum_congr rfl; intro a' _; apply Finset.sum_congr rfl; intro b' _
              simp [Prod.swap, Prod.ext_iff, and_comm]
            · exact (Finset.sum_eq_single a (fun a' _ ha' => Finset.sum_eq_zero fun b' _ => if_neg (fun hh => ha' (congrArg Prod.fst hh))) (fun h => (h (Finset.mem_univ _)).elim)).trans
                ((Finset.sum_eq_single b (fun b' _ hb' => if_neg (fun hh => hb' (congrArg Prod.snd hh))) (fun h => (h (Finset.mem_univ _)).elim)).trans (if_pos rfl))
          have hH : shannonEntropy (Q.map Prod.swap) = shannonEntropy Q := by
            unfold shannonEntropy; rw [← Equiv.sum_comp (Equiv.prodComm α β)]
            apply Finset.sum_congr rfl; intro p _
            congr 1; simp only [ProbDist.map, Equiv.prodComm_apply]
            trans (∑ q, if q = p then Q.pmf q else 0)
            · apply Finset.sum_congr rfl; intro q _
              by_cases hqp : q = p
              · subst hqp; rw [if_pos rfl, if_pos rfl]
              · rw [if_neg (fun hh => hqp (Prod.swap_injective hh)), if_neg hqp]
            · rw [Finset.sum_eq_single p (fun q _ hne => if_neg hne) (fun h => (h (Finset.mem_univ _)).elim), if_pos rfl]
          rw [hfst, hsnd, hH]; ring
        have hmi_sub : ∀ {α β : Type} [Fintype α] [Fintype β] (Q : ProbDist (α × β)),
            mutualInfo Q = shannonEntropy Q.fst - condEntropy Q := fun _ => by unfold mutualInfo condEntropy; ring
        rw [hswap_mi, hmi_sub, hU_dist, hPw_UB]
        congr 1
        · rw [probDist_map_fst, probDist_map_snd, probDist_map_map]; rfl
        · rw [probDist_map_map]; rfl
      linarith [hL8_mi, hmi_eq]
    · -- Match `distExpect J.fst (min (stoppedMinoritySum J.fst K_w) 1)` with `distExpect Pw (min aliceMinoritySumBefore 1)`!
      have hJfst : J.fst = Px.map (fun x => alicePathBits hTev (x, y)) := by
        dsimp only [J]; rw [probDist_map_fst]
      have hsum_eq : ∀ x ∈ Aw,
          stoppedMinoritySum J.fst K_w (alicePathBits hTev (x, y)) =
          aliceMinoritySumBefore strat e1 tStar tBob.val (x, y) := by
        intro x hxAw
        have htr_xy : transcriptBefore s1 tBob.val (x, y) = π :=
          (Prod.ext_iff.mp ((hrectw x y).mpr ⟨hxAw, hxy0_in.2⟩)).2
        have hK_eq : K_w (alicePathBits hTev (x, y)) = cutStopLen strat e1 tStar (x, y) :=
          cutStopLenOfBits_eq_cutStopLen hTev strat e1 tStar tBob hlt x y π htr_xy
        unfold stoppedMinoritySum aliceMinoritySumBefore
        -- Biject `j : Fin (T / 2)` with `m : {m : Fin T // m.val % 2 = 0}` via `j ↦ ⟨2 * j, _⟩`!
        let eqvJ : Fin (T / 2) ≃ {m : Fin T // m.val % 2 = 0} :=
          { toFun := fun j => ⟨⟨2 * j.val, by obtain ⟨k, rfl⟩ := hTev; have := j.isLt; omega⟩, by dsimp; omega⟩
            invFun := fun m => ⟨m.1.val / 2, by obtain ⟨k, rfl⟩ := hTev; have := m.1.isLt; omega⟩
            left_inv := fun j => Fin.ext (by dsimp; omega)
            right_inv := fun m => Subtype.ext (Fin.ext (by have := m.2; dsimp; omega)) }
        rw [← Equiv.sum_comp eqvJ]
        apply Finset.sum_congr rfl; intro j _
        set m : Fin T := (eqvJ j).1
        have hm_val : m.val = 2 * j.val := rfl
        have hm_even : m.val % 2 = 0 := (eqvJ j).2
        -- First check the indicator: `j.val < (K_w ...).val ↔ 2 * j.val < cutIdx strat e1 tStar (x, y)`!
        have hind_iff : j.val < (K_w (alicePathBits hTev (x, y))).val ↔ m.val < cutIdx strat e1 tStar (x, y) := by
          rw [hK_eq]; unfold cutStopLen; dsimp only; rw [lt_min_iff]
          have hj_lt : j.val < T / 2 := j.isLt
          have hcut_odd_or_top : cutIdx strat e1 tStar (x, y) % 2 = 1 ∨ cutIdx strat e1 tStar (x, y) = T + 1 := by
            unfold cutIdx; dsimp only; split_ifs with hne
            · left; exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2.1
            · right; rfl
          rcases hcut_odd_or_top with hodd | htop
          · constructor
            · intro h; omega
            · intro h; exact ⟨by omega, hj_lt⟩
          · rw [htop]; constructor
            · intro _; obtain ⟨k, rfl⟩ := hTev; omega
            · intro _; exact ⟨by obtain ⟨k, rfl⟩ := hTev; omega, hj_lt⟩
        by_cases hj : j.val < (K_w (alicePathBits hTev (x, y))).val
        · rw [if_pos hj, if_pos (hind_iff.mp hj)]
          -- Show `condBitProb J.fst j (bitPrefix (alicePathBits (x, y)) j) true = bitCondProb s1 m tBob.val (prefix m) π`!
          set pref := bitPrefix (alicePathBits hTev (x, y)) j.val j.isLt.le
          set vm := (treeProtocol T).prefix x y m.val m.isLt.le
          obtain ⟨Am, Bm, hrectm⟩ := simultaneous_prefix_finset_rect_bw s1 m.isLt.le vm π
          have hxy_m : x ∈ Am ∧ y ∈ Bm := (hrectm x y).mp (Prod.ext rfl htr_xy)
          have hAm_ne : Am.Nonempty := ⟨x, hxy_m.1⟩
          have hBm_ne : Bm.Nonempty := ⟨y, hxy_m.2⟩
          have hAm_eq : ∀ x' : TreeInput T 0, x' ∈ Am ↔ x' ∈ Aw ∧ bitPrefix (alicePathBits hTev (x', y)) j.val j.isLt.le = pref := by
            intro x'; constructor
            · intro hxm
              have hvp := (hrectm x' y).mpr ⟨hxm, hxy_m.2⟩
              have hxAw' : x' ∈ Aw := ((hrectw x' y).mp (Prod.ext (funext fun i => Fin.elim0 i) (Prod.ext_iff.mp hvp).2)).1
              refine ⟨hxAw', funext fun i => ?_⟩
              dsimp only [pref, bitPrefix, alicePathBits]
              have h2i : 2 * i.val < m.val := by have := i.isLt; omega
              have h1 := ((treeProtocol T).prefix_castLE x' y m.isLt.le le_rfl ⟨2 * i.val, h2i⟩).symm
              have h2 := ((treeProtocol T).prefix_castLE x y m.isLt.le le_rfl ⟨2 * i.val, h2i⟩).symm
              exact h1.symm.trans ((congrFun (Prod.ext_iff.mp hvp).1 ⟨2 * i.val, h2i⟩).trans h2)
            · rintro ⟨hxAw', hpref'⟩
              have htr' : transcriptBefore s1 tBob.val (x', y) = π :=
                (Prod.ext_iff.mp ((hrectw x' y).mpr ⟨hxAw', hxy0_in.2⟩)).2
              have hvm' : (treeProtocol T).prefix x' y m.val m.isLt.le = vm := by
                dsimp only [vm]
                rw [← pathFromAliceBits_eq_prefix hTev x' y m.val m.isLt.le,
                    ← pathFromAliceBits_eq_prefix hTev x y m.val m.isLt.le]
                exact pathFromAliceBits_depends_on_prefix hTev y _ _ j.val j.isLt.le hpref' m.val m.isLt.le (by omega)
              exact ((hrectm x' y).mp (Prod.ext hvm' htr')).1
          have hcd_m := condDist_treeLaw_fst s1 m.val m.isLt.le tBob.val vm π Am Bm hAm_ne hBm_ne hrectm
            (fun x' : TreeInput T 0 => x'.labels ⟨⟨m, hm_even⟩, vm⟩)
          have hprob_eq : condBitProb J.fst j pref true = bitCondProb s1 m tBob.val vm π := by
            -- Compute `condBitProb J.fst j pref true = |{x' ∈ Am | x'.labels ⟨m, vm⟩ = true}| / |Am|`!
            have hden_eq : (∑ b : Fin (T / 2) → Bool, if bitPrefix b j.val j.isLt.le = pref then J.fst.pmf b else 0) =
                (Am.card : ℝ) / (Aw.card : ℝ) := by
              rw [hJfst]; simp only [ProbDist.map, Px, uniformOn]
              trans (∑ x' : TreeInput T 0, if x' ∈ Am then (1 : ℝ) / (Aw.card : ℝ) else 0)
              · trans (∑ x' : TreeInput T 0, ∑ b : Fin (T / 2) → Bool,
                    if b = alicePathBits hTev (x', y) then (if bitPrefix b j.val j.isLt.le = pref then
                      if x' ∈ Aw then (1 : ℝ) / (Aw.card : ℝ) else 0 else 0) else 0)
                · rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro b _
                  by_cases hp : bitPrefix b j.val j.isLt.le = pref
                  · rw [if_pos hp]; apply Finset.sum_congr rfl; intro x' _
                    by_cases hb : alicePathBits hTev (x', y) = b
                    · rw [if_pos hb, if_pos hb.symm, if_pos hp]; convert rfl
                    · rw [if_neg hb, if_neg (fun h => hb h.symm)]
                  · rw [if_neg hp]; symm; apply Finset.sum_eq_zero; intro x' _
                    split_ifs <;> simp
                · apply Finset.sum_congr rfl; intro x' _
                  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
                  by_cases hxm : x' ∈ Am
                  · have ⟨hxAw', hpref'⟩ := (hAm_eq x').mp hxm
                    rw [if_pos hpref', if_pos hxAw', if_pos hxm]
                  · rw [if_neg hxm]
                    by_cases hpref' : bitPrefix (alicePathBits hTev (x', y)) j.val j.isLt.le = pref
                    · rw [if_pos hpref', if_neg (fun h => hxm ((hAm_eq x').mpr ⟨h, hpref'⟩))]
                    · rw [if_neg hpref']
              · rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
            have hnum_eq : (∑ b : Fin (T / 2) → Bool, if bitPrefix b j.val j.isLt.le = pref ∧ b j = true then J.fst.pmf b else 0) =
                ((uniformOn Am hAm_ne).map (fun x' : TreeInput T 0 => x'.labels ⟨⟨m, hm_even⟩, vm⟩)).pmf true *
                ((Am.card : ℝ) / (Aw.card : ℝ)) := by
              rw [hJfst]; simp only [ProbDist.map, Px, uniformOn, Finset.sum_mul]
              trans (∑ x' : TreeInput T 0, if x' ∈ Am ∧ x'.labels ⟨⟨m, hm_even⟩, vm⟩ = true then (1 : ℝ) / (Aw.card : ℝ) else 0)
              · trans (∑ x' : TreeInput T 0, ∑ b : Fin (T / 2) → Bool,
                    if b = alicePathBits hTev (x', y) then (if bitPrefix b j.val j.isLt.le = pref ∧ b j = true then
                      if x' ∈ Aw then (1 : ℝ) / (Aw.card : ℝ) else 0 else 0) else 0)
                · rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro b _
                  by_cases hp : bitPrefix b j.val j.isLt.le = pref ∧ b j = true
                  · rw [if_pos hp]; apply Finset.sum_congr rfl; intro x' _
                    by_cases hb : alicePathBits hTev (x', y) = b
                    · rw [if_pos hb, if_pos hb.symm, if_pos hp]; convert rfl
                    · rw [if_neg hb, if_neg (fun h => hb h.symm)]
                  · rw [if_neg hp]; symm; apply Finset.sum_eq_zero; intro x' _
                    split_ifs <;> simp
                · apply Finset.sum_congr rfl; intro x' _
                  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
                  by_cases hxm : x' ∈ Am
                  · have ⟨hxAw', hpref'⟩ := (hAm_eq x').mp hxm
                    have hlbl : alicePathBits hTev (x', y) j = x'.labels ⟨⟨m, hm_even⟩, vm⟩ := by
                      dsimp only [alicePathBits]
                      have hvm' : (treeProtocol T).prefix x' y m.val m.isLt.le = vm :=
                        (Prod.ext_iff.mp ((hrectm x' y).mpr ⟨hxm, hxy_m.2⟩)).1
                      rw [show (⟨2 * j.val, _⟩ : Fin T) = m from Fin.ext rfl, (treeProtocol T).transcript_step x' y m]
                      have heq : (fun i : Fin m.val => (treeProtocol T).transcript x' y (Fin.castLE m.isLt.le i)) = vm := by
                        funext i; exact ((treeProtocol T).prefix_castLE x' y m.isLt.le le_rfl i).trans (congrFun hvm' i)
                      rw [heq]; simp only [treeProtocol, hm_even, ↓reduceIte, ↓reduceDIte]; rfl
                    by_cases htr_b : x'.labels ⟨⟨m, hm_even⟩, vm⟩ = true
                    · rw [if_pos ⟨hpref', hlbl.trans htr_b⟩, if_pos hxAw', if_pos ⟨hxm, htr_b⟩]
                    · rw [if_neg (fun h => htr_b (hlbl.symm.trans h.2)), if_neg (fun h => htr_b h.2)]
                  · by_cases hc : bitPrefix (alicePathBits hTev (x', y)) j.val j.isLt.le = pref ∧ alicePathBits hTev (x', y) j = true
                    · rw [if_pos hc, if_neg (fun h => hxm ((hAm_eq x').mpr ⟨h, hc.1⟩)), if_neg (fun h => hxm h.1)]
                    · rw [if_neg hc, if_neg (fun h => hxm h.1)]
              · apply Finset.sum_congr rfl; intro x' _
                have hAm_ne0 : (Am.card : ℝ) ≠ 0 := by exact_mod_cast hAm_ne.card_pos.ne'
                have hAw_ne0 : (Aw.card : ℝ) ≠ 0 := by exact_mod_cast hAw_ne.card_pos.ne'
                by_cases hxm : x' ∈ Am <;> by_cases htr_b : x'.labels ⟨⟨m, hm_even⟩, vm⟩ = true
                · rw [if_pos ⟨hxm, htr_b⟩, if_pos htr_b, if_pos hxm]; field_simp [hAm_ne0, hAw_ne0]
                · rw [if_neg (fun h => htr_b h.2), if_neg htr_b, zero_mul]
                · rw [if_neg (fun h => hxm h.1), if_pos htr_b, if_neg hxm, zero_mul]
                · rw [if_neg (fun h => hxm h.1), if_neg htr_b, zero_mul]
            have hden_pos : (0 : ℝ) < (Am.card : ℝ) / (Aw.card : ℝ) :=
              div_pos (by exact_mod_cast hAm_ne.card_pos) (by exact_mod_cast hAw_ne.card_pos)
            unfold condBitProb; dsimp only; rw [hden_eq, if_pos hden_pos, hnum_eq, mul_div_cancel_right₀ _ hden_pos.ne']
            -- Now match `((uniformOn Am).map ...).pmf true` with `bitCondProb s1 m tBob.val vm π` via `hcd_m`!
            unfold bitCondProb; rw [← hcd_m]
            have hpos_m : 0 < ((treeLaw T).map fun xy' =>
                ((treeProtocol T).prefix xy'.1 xy'.2 m.val m.isLt.le, transcriptBefore s1 tBob.val xy')).pmf (vm, π) := by
              simp only [ProbDist.map]
              have htl : 0 < (treeLaw T).pmf (x, y) := by simp only [treeLaw, ProbDist.prod, ProbDist.uniform]; positivity
              have hle := Finset.single_le_sum
                (f := fun xy' => if ((treeProtocol T).prefix xy'.1 xy'.2 m.val m.isLt.le, transcriptBefore s1 tBob.val xy') = (vm, π)
                  then (treeLaw T).pmf xy' else 0)
                (fun xy' _ => by split_ifs; exact (treeLaw T).nonneg _; exact le_rfl) (Finset.mem_univ (x, y))
              have hcond : ((treeProtocol T).prefix (x, y).1 (x, y).2 m.val m.isLt.le, transcriptBefore s1 tBob.val (x, y)) = (vm, π) :=
                Prod.ext rfl htr_xy
              rw [if_pos hcond] at hle; exact lt_of_lt_of_le htl (by convert hle)
            rw [condDist_pmf _ (by rw [probDist_map_snd]; exact hpos_m),
                condDist_pmf _ (by rw [probDist_map_snd]; exact hpos_m), probDist_map_snd, probDist_map_snd]
            congr 1; simp only [ProbDist.map]; apply Finset.sum_congr rfl; intro xy' _
            by_cases hvp : ((treeProtocol T).prefix xy'.1 xy'.2 m.val m.isLt.le, transcriptBefore s1 tBob.val xy') = (vm, π)
            · have hvm' : (treeProtocol T).prefix xy'.1 xy'.2 m.val m.isLt.le = vm := congrArg Prod.fst hvp
              have hlbl : (treeProtocol T).transcript xy'.1 xy'.2 m = xy'.1.labels ⟨⟨m, hm_even⟩, vm⟩ := by
                rw [(treeProtocol T).transcript_step xy'.1 xy'.2 m]
                have heq : (fun i : Fin m.val => (treeProtocol T).transcript xy'.1 xy'.2 (Fin.castLE m.isLt.le i)) = vm := by
                  funext i; exact ((treeProtocol T).prefix_castLE xy'.1 xy'.2 m.isLt.le le_rfl i).trans (congrFun hvm' i)
                rw [heq]; simp only [treeProtocol, hm_even, ↓reduceIte, ↓reduceDIte]; rfl
              by_cases hc : xy'.1.labels ⟨⟨m, hm_even⟩, vm⟩ = true
              · rw [if_pos (Prod.ext hc hvp), if_pos (Prod.ext (hlbl.trans hc) hvp)]
              · rw [if_neg (fun hh => hc (congrArg Prod.fst hh)),
                    if_neg (fun hh => hc (hlbl.symm.trans (congrArg Prod.fst hh)))]
            · rw [if_neg (fun hh => hvp (congrArg Prod.snd hh)),
                  if_neg (fun hh => hvp (congrArg Prod.snd hh))]
          have hfalse_eq : condBitProb J.fst j pref false = 1 - bitCondProb s1 m tBob.val vm π := by
            linarith [condBitProb_add J.fst j pref, hprob_eq]
          unfold condBitMinProb bitMinProb; rw [hprob_eq, hfalse_eq, htr_xy]
        · rw [if_neg hj, if_neg (fun h => hj (hind_iff.mpr h))]
      -- Rewrite `distExpect J.fst ... = distExpect Pw ...`!
      have hexp_eq : distExpect J.fst (fun b => min (stoppedMinoritySum J.fst K_w b) 1) =
          distExpect Pw (fun xye => min (aliceMinoritySumBefore strat (maskW1 off L r xye.2 tStar) tStar tBob.val xye.1) 1) := by
        rw [hJfst, distExpect_map, ← hPw_fst, distExpect_map]; unfold distExpect
        apply Finset.sum_congr rfl; intro xye _
        by_cases h0 : Pw.pmf xye = 0
        · simp [h0]
        · have ⟨hy, hout, htr⟩ := (hW1_eq xye).mp (hPw_supp xye h0)
          have hxAw : xye.1.1 ∈ Aw := ((hrectw xye.1.1 y).mp (Prod.ext (funext fun i => Fin.elim0 i) (hy ▸ htr))).1
          have hm1_eq : maskW1 off L r xye.2 tStar = e1 := by
            funext t; dsimp only [e1, maskW1]
            by_cases h1 : t = tStar
            · rw [if_pos h1, if_pos h1]
            · rw [if_neg h1, if_neg h1]
              by_cases h2 : inBlock off L r t
              · rw [if_pos h2, if_pos h2]
              · rw [if_neg h2, if_neg h2]; exact congrFun hout ⟨t, h2⟩
          have hxy_eq : xye.1 = (xye.1.1, y) := Prod.ext rfl hy
          dsimp only; rw [hPw_fst, ← hJfst, hsum_eq xye.1.1 hxAw, hm1_eq, hxy_eq]
      linarith [hL8_min, hexp_eq]
  -- Choose `pw w` for each `w` (defaulting to `0` if `(P.map W1).pmf w = 0`) and average via `binaryEntropy_concaveOn`!
  let pwFn : _ → ℝ := fun w => if h : 0 < (P.map W1).pmf w then (hfiber w h).choose else 0
  have hpw_mem : ∀ w, 0 ≤ pwFn w ∧ pwFn w ≤ 1 := fun w => by
    dsimp only [pwFn]; split_ifs with h
    · exact ⟨(hfiber w h).choose_spec.1, (hfiber w h).choose_spec.2.1⟩
    · exact ⟨le_rfl, zero_le_one⟩
  set p := ∑ w, (P.map W1).pmf w * pwFn w
  have hp0 : 0 ≤ p := Finset.sum_nonneg fun w _ => mul_nonneg (ProbDist.nonneg _ _) (hpw_mem w).1
  have hp1 : p ≤ 1 := by
    calc p ≤ ∑ w, (P.map W1).pmf w * 1 := Finset.sum_le_sum fun w _ =>
            mul_le_mul_of_nonneg_left (hpw_mem w).2 (ProbDist.nonneg _ _)
      _ = 1 := by simp only [mul_one]; exact (P.map W1).sum_one
  refine ⟨p, hp0, hp1, ?_, ?_⟩
  · -- Average the MI bound and apply Jensen (`binaryEntropy_concaveOn`)!
    have hH1 : condEntropy (P.map fun xye => (U xye, W1 xye)) =
        ∑ w, (P.map W1).pmf w * shannonEntropy (condDist (P.map fun xye => (U xye, W1 xye)) w) := by
      rw [condEntropy_eq_expect, probDist_map_snd]; rfl
    have hH2 := hcond_split
    have hsum_mi : condEntropy (P.map fun xye => (U xye, W1 xye)) -
        condEntropy (P.map fun xye => (U xye, (Bstop xye, W1 xye))) ≤
        ∑ w, (P.map W1).pmf w * (binaryEntropy (pwFn w) + pwFn w) := by
      rw [hH1, hH2, ← Finset.sum_sub_distrib]; apply Finset.sum_le_sum; intro w _
      rw [← mul_sub]
      by_cases hpos : 0 < (P.map W1).pmf w
      · apply mul_le_mul_of_nonneg_left _ (ProbDist.nonneg _ _)
        dsimp only [pwFn]; rw [dif_pos hpos]; exact (hfiber w hpos).choose_spec.2.2.1
      · have h0 : (P.map W1).pmf w = 0 := le_antisymm (not_lt.mp hpos) (ProbDist.nonneg _ _)
        simp [h0]
    have hj := binaryEntropy_concaveOn.le_map_sum (t := Finset.univ)
      (w := fun w => (P.map W1).pmf w) (p := pwFn)
      (fun w _ => ProbDist.nonneg _ _) (P.map W1).sum_one (fun w _ => hpw_mem w)
    simp only [smul_eq_mul] at hj
    have hsplit : ∑ w, (P.map W1).pmf w * (binaryEntropy (pwFn w) + pwFn w) =
        (∑ w, (P.map W1).pmf w * binaryEntropy (pwFn w)) + p := by
      simp_rw [mul_add, Finset.sum_add_distrib]; rfl
    linarith [hsum_mi, hj, hsplit]
  · -- Average the `(2/5) * pw` bound!
    have hexp_P : maskExpect ε hε0.le hε1.le (fun e => distExpect (treeLaw T) (fun xy =>
          min (aliceMinoritySumBefore strat (maskW1 off L r e tStar) tStar tBob.val xy) 1)) =
        distExpect P (fun xye =>
          min (aliceMinoritySumBefore strat (maskW1 off L r xye.2 tStar) tStar tBob.val xye.1) 1) := by
      unfold maskExpect distExpect P jointLaw ProbDist.prod
      rw [Fintype.sum_prod_type, Finset.sum_comm]; apply Finset.sum_congr rfl; intro e _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro xy _; ring
    rw [hexp_P, htot_P, Finset.mul_sum]
    apply Finset.sum_le_sum; intro w _
    by_cases hpos : 0 < (P.map W1).pmf w
    · rw [mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ (ProbDist.nonneg _ _)
      dsimp only [pwFn]; rw [dif_pos hpos]; exact (hfiber w hpos).choose_spec.2.2.2
    · have h0 : (P.map W1).pmf w = 0 := le_antisymm (not_lt.mp hpos) (ProbDist.nonneg _ _)
      simp [h0]

/-- **Averaged World-1 minority sum lower bound (Theorem 3, Step 2).**
Averages `world1_minority_sum_lower_single` over all `r ∈ goodBlocksSafe` and `tStar ∈ firstHalfAlice r`
via concavity of `p ↦ h₂(p) + p`, matching the RHS of `lemma7_avg_world1_mi` on the left and the
minority-sum average in `bob_waste_good_blocks_lower` on the right. -/
theorem world1_minority_sum_lower {T N : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hTev : Even T) (off L K : ℕ) (hLeven : Even L) (hL : 2 ≤ L)
    (hK : off + 2 * L * K ≤ N)
    (strat : OrderedStrategy (TreeInput T 0) (TreeInput T 1) T N)
    (tBobOf : Fin K → Fin N)
    (htBobOf : ∀ r ∈ goodBlocksSafe strat.schedule off L K hK, inSecondHalf off L r.val (tBobOf r))
    (hK'_pos : 0 < (goodBlocksSafe strat.schedule off L K hK).card) :
    let P := jointLaw T N ε hε0.le hε1.le
    let R' := goodBlocksSafe strat.schedule off L K hK
    ∃ bar_p : ℝ, 0 ≤ bar_p ∧ bar_p ≤ 1 ∧
      ((1 / (R'.card : ℝ)) * ∑ r ∈ R', (2 / (L : ℝ)) * ∑ tStar ∈ firstHalfAlice strat.schedule off L r.val,
        (condEntropy (P.map fun xye =>
            (strat.send xye.1.1 xye.1.2 tStar
              (strat.run xye.1.1 xye.1.2 (maskW0 off L r.val xye.2) tStar.val tStar.isLt.le),
             world1BobView strat off L r.val tStar (tBobOf r) xye)) -
         condEntropy (P.map fun xye =>
            (strat.send xye.1.1 xye.1.2 tStar
              (strat.run xye.1.1 xye.1.2 (maskW0 off L r.val xye.2) tStar.val tStar.isLt.le),
             (stoppedPrefixOf (fun _ => cutStopLen strat (maskW0 off L r.val xye.2) tStar xye.1) (alicePathBits hTev xye.1),
              world1BobView strat off L r.val tStar (tBobOf r) xye))))) ≤
        binaryEntropy bar_p + bar_p ∧
      (2 / 5 : ℝ) * bar_p ≤
        (1 / (R'.card : ℝ)) * ∑ r ∈ R', (2 / (L : ℝ)) * ∑ tStar ∈ firstHalfAlice strat.schedule off L r.val,
          maskExpect ε hε0.le hε1.le (fun e =>
            distExpect (treeLaw T) (fun xy =>
              min (aliceMinoritySumBefore strat (maskW1 off L r.val e tStar) tStar (tBobOf r).val xy) 1)) := by
  intro P R'
  have hK'_r : (0 : ℝ) < (R'.card : ℝ) := by exact_mod_cast hK'_pos
  have hL_r : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hcard_half : ∀ r ∈ R', ((firstHalfAlice strat.schedule off L r.val).card : ℝ) = (L : ℝ) / 2 := by
    intro r hr
    have hc := firstHalfAlice_card strat.schedule off L K hLeven hL hK (Finset.mem_filter.mp hr).1
    obtain ⟨m, rfl⟩ := hLeven
    have : (m + m) / 2 = m := by omega
    rw [hc, this]; push_cast; ring
  let S_all := R'.sigma (fun r => firstHalfAlice strat.schedule off L r.val)
  have hS_card : (S_all.card : ℝ) = (R'.card : ℝ) * ((L : ℝ) / 2) := by
    rw [Finset.card_sigma, Nat.cast_sum]
    trans (∑ r ∈ R', ((L : ℝ) / 2))
    · exact Finset.sum_congr rfl fun r hr => hcard_half r hr
    · rw [Finset.sum_const, nsmul_eq_mul]
  have hS_pos : (0 : ℝ) < (S_all.card : ℝ) := by rw [hS_card]; positivity
  -- Extract `p_rt` for every `(r, tStar) ∈ S_all`:
  have hsingle : ∀ q ∈ S_all,
      ∃ p_rt : ℝ, 0 ≤ p_rt ∧ p_rt ≤ 1 ∧
        (condEntropy (P.map fun xye =>
            (strat.send xye.1.1 xye.1.2 q.2
              (strat.run xye.1.1 xye.1.2 (maskW0 off L q.1.val xye.2) q.2.val q.2.isLt.le),
             world1BobView strat off L q.1.val q.2 (tBobOf q.1) xye)) -
         condEntropy (P.map fun xye =>
            (strat.send xye.1.1 xye.1.2 q.2
              (strat.run xye.1.1 xye.1.2 (maskW0 off L q.1.val xye.2) q.2.val q.2.isLt.le),
             (stoppedPrefixOf (fun _ => cutStopLen strat (maskW0 off L q.1.val xye.2) q.2 xye.1) (alicePathBits hTev xye.1),
              world1BobView strat off L q.1.val q.2 (tBobOf q.1) xye)))) ≤
          binaryEntropy p_rt + p_rt ∧
        (2 / 5 : ℝ) * p_rt ≤
          maskExpect ε hε0.le hε1.le (fun e =>
            distExpect (treeLaw T) (fun xy =>
              min (aliceMinoritySumBefore strat (maskW1 off L q.1.val e q.2) q.2 (tBobOf q.1).val xy) 1)) := by
    intro ⟨r, tStar⟩ hmem
    have ⟨hr, htStar⟩ := Finset.mem_sigma.mp hmem
    dsimp only at htStar
    have htStar_in : inBlock off L r.val tStar := by
      unfold firstHalfAlice at htStar
      have hm := (Finset.mem_filter.mp htStar).2.1; unfold inFirstHalf at hm; unfold inBlock; omega
    have hlt : tStar.val ≤ (tBobOf r).val := by
      unfold firstHalfAlice at htStar
      have h1 := (Finset.mem_filter.mp htStar).2.1; have h2 := htBobOf r hr
      unfold inFirstHalf at h1; unfold inSecondHalf at h2; omega
    exact world1_minority_sum_lower_single hε0 hε1 hTev off L r.val strat tStar (tBobOf r) htStar_in hlt
  let pFn : (Σ _ : Fin K, Fin N) → ℝ := fun q => if h : q ∈ S_all then (hsingle q h).choose else 0
  have hp_mem : ∀ q ∈ S_all, 0 ≤ pFn q ∧ pFn q ≤ 1 := fun q hq => by
    dsimp only [pFn]; rw [dif_pos hq]; exact ⟨(hsingle q hq).choose_spec.1, (hsingle q hq).choose_spec.2.1⟩
  set bar_p := (1 / (S_all.card : ℝ)) * ∑ q ∈ S_all, pFn q
  have hbp0 : 0 ≤ bar_p := mul_nonneg (by positivity) (Finset.sum_nonneg fun q hq => (hp_mem q hq).1)
  have hbp1 : bar_p ≤ 1 := by
    calc bar_p ≤ (1 / (S_all.card : ℝ)) * ∑ _q ∈ S_all, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q hq => (hp_mem q hq).2) (by positivity)
      _ = 1 := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, one_div_mul_cancel hS_pos.ne']
  have havg_eq : ∀ f : (Σ _ : Fin K, Fin N) → ℝ,
      (1 / (R'.card : ℝ)) * ∑ r ∈ R', (2 / (L : ℝ)) * ∑ tStar ∈ firstHalfAlice strat.schedule off L r.val, f ⟨r, tStar⟩ =
      (1 / (S_all.card : ℝ)) * ∑ q ∈ S_all, f q := by
    intro f; rw [Finset.sum_sigma, ← Finset.mul_sum, ← mul_assoc, hS_card]; congr 1; field_simp [hK'_r.ne', hL_r.ne']
  refine ⟨bar_p, hbp0, hbp1, ?_, ?_⟩
  · rw [havg_eq (fun q =>
        condEntropy (P.map fun xye =>
            (strat.send xye.1.1 xye.1.2 q.2
              (strat.run xye.1.1 xye.1.2 (maskW0 off L q.1.val xye.2) q.2.val q.2.isLt.le),
             world1BobView strat off L q.1.val q.2 (tBobOf q.1) xye)) -
         condEntropy (P.map fun xye =>
            (strat.send xye.1.1 xye.1.2 q.2
              (strat.run xye.1.1 xye.1.2 (maskW0 off L q.1.val xye.2) q.2.val q.2.isLt.le),
             (stoppedPrefixOf (fun _ => cutStopLen strat (maskW0 off L q.1.val xye.2) q.2 xye.1) (alicePathBits hTev xye.1),
              world1BobView strat off L q.1.val q.2 (tBobOf q.1) xye))))]
    have hj := binaryEntropy_concaveOn.le_map_sum (t := S_all)
      (w := fun _ => (1 : ℝ) / (S_all.card : ℝ)) (p := pFn)
      (fun _ _ => by positivity)
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div, div_self hS_pos.ne'])
      hp_mem
    simp only [smul_eq_mul] at hj
    rw [← Finset.mul_sum, ← Finset.mul_sum] at hj
    have hsum_le : (1 / (S_all.card : ℝ)) * ∑ q ∈ S_all,
          (condEntropy (P.map fun xye =>
              (strat.send xye.1.1 xye.1.2 q.2
                (strat.run xye.1.1 xye.1.2 (maskW0 off L q.1.val xye.2) q.2.val q.2.isLt.le),
               world1BobView strat off L q.1.val q.2 (tBobOf q.1) xye)) -
           condEntropy (P.map fun xye =>
              (strat.send xye.1.1 xye.1.2 q.2
                (strat.run xye.1.1 xye.1.2 (maskW0 off L q.1.val xye.2) q.2.val q.2.isLt.le),
               (stoppedPrefixOf (fun _ => cutStopLen strat (maskW0 off L q.1.val xye.2) q.2 xye.1) (alicePathBits hTev xye.1),
                world1BobView strat off L q.1.val q.2 (tBobOf q.1) xye)))) ≤
        (1 / (S_all.card : ℝ)) * ∑ q ∈ S_all, (binaryEntropy (pFn q) + pFn q) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum; intro q hq
      dsimp only [pFn]; rw [dif_pos hq]; exact (hsingle q hq).choose_spec.2.2.1
    rw [Finset.sum_add_distrib, mul_add] at hsum_le
    linarith [hsum_le, hj]
  · rw [havg_eq (fun q =>
        maskExpect ε hε0.le hε1.le (fun e =>
          distExpect (treeLaw T) (fun xy =>
            min (aliceMinoritySumBefore strat (maskW1 off L q.1.val e q.2) q.2 (tBobOf q.1).val xy) 1)))]
    dsimp only [bar_p]; rw [mul_left_comm, Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum; intro q hq
    dsimp only [pFn]; rw [dif_pos hq]; exact (hsingle q hq).choose_spec.2.2.2

end InfoTheory.PaperProofs.InteractiveCodingBecCapacity
