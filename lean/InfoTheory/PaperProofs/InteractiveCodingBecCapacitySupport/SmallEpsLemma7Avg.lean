import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.SmallEpsLemma7

open Filter Set
open scoped BigOperators Classical Topology

namespace InfoTheory.PaperProofs.InteractiveCodingBecCapacity

/-! ### Lemma 7 (Averaged World-0 Lower Bound & Transfer to World 1, `lem:causality` eq. (451)–(452)) -/

/-- Exact block-`r` slot set `B_r = {t : Fin N | inBlock off L r t}`. -/
noncomputable def blockFinset {N : ℕ} (off L r : ℕ) : Finset (Fin N) :=
  Finset.univ.filter (fun t => inBlock off L r t)

theorem blockFinset_card {N : ℕ} (off L r : ℕ) (hr : blockStart off L r + 2 * L ≤ N) :
    (blockFinset (N := N) off L r).card = 2 * L := by
  let f : Fin (2 * L) → Fin N := fun j => ⟨blockStart off L r + j.val, by omega⟩
  have hinj : Function.Injective f := by
    intro a b h; exact Fin.ext (by have := congrArg Fin.val h; dsimp [f] at this; omega)
  have himg : Finset.univ.image f = blockFinset (N := N) off L r := by
    ext t
    rw [Finset.mem_image, blockFinset, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, inBlock]
    constructor
    · rintro ⟨j, rfl⟩; dsimp [f]; omega
    · rintro ⟨h1, h2⟩; exact ⟨⟨t.val - blockStart off L r, by omega⟩, Fin.ext (by dsimp [f]; omega)⟩
  rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_fin]

/-- Conditioning `maskExpect ε` on `E_in = 0` inside block `r` multiplies by `(1 - ε)^(2L)` and
replaces `e` by `maskW0 off L r e`. -/
theorem maskW0_expect_eq_ind {N : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (off L r : ℕ) (hr : blockStart off L r + 2 * L ≤ N)
    (f : (Fin N → Bool) → ℝ) :
    (1 - ε) ^ (2 * L) * maskExpect ε hε hε' (fun e => f (maskW0 off L r e)) =
    maskExpect ε hε hε' (fun e => if ∀ t : Fin N, inBlock off L r t → e t = false then f e else 0) := by
  let S : Finset (Fin N) := blockFinset off L r
  let g : ({t : Fin N // t ∉ S} → Bool) → ℝ := fun eC =>
    f (fun t => if h : t ∈ S then false else eC ⟨t, h⟩)
  have h1 : (fun e : Fin N → Bool => f (maskW0 off L r e)) =
      fun e => (1 : ℝ) * g (fun t => e t.1) := by
    funext e; rw [one_mul]; dsimp only [g]; congr 1; funext t
    unfold maskW0; by_cases h : t ∈ S
    · have hin : inBlock off L r t := (Finset.mem_filter.mp h).2
      simp [h, hin]
    · have hnin : ¬ inBlock off L r t := by simpa [S, blockFinset] using h
      simp [h, hnin]
  have h2 : (fun e : Fin N → Bool => if ∀ t : Fin N, inBlock off L r t → e t = false then f e else 0) =
      fun e => (if ∀ t : {t : Fin N // t ∈ S}, e t.1 = false then (1 : ℝ) else 0) * g (fun t => e t.1) := by
    funext e
    by_cases hall : ∀ t : Fin N, inBlock off L r t → e t = false
    · have hall' : ∀ t : {t : Fin N // t ∈ S}, e t.1 = false := fun t => hall t.1 (Finset.mem_filter.mp t.2).2
      rw [if_pos hall, if_pos hall', one_mul]; dsimp only [g]; congr 1; funext t
      by_cases h : t ∈ S
      · simp [h, hall t (Finset.mem_filter.mp h).2]
      · simp [h]
    · have hall' : ¬ ∀ t : {t : Fin N // t ∈ S}, e t.1 = false := by
        intro h; apply hall; intro t ht; exact h ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩
      rw [if_neg hall, if_neg hall', zero_mul]
  rw [h1, h2, mask_split_prob hε hε' S (fun _ => (1 : ℝ)) g,
      mask_split_prob hε hε' S (fun eS => if ∀ t, eS t = false then (1 : ℝ) else 0) g]
  have hsum1 : ∑ eS : {t : Fin N // t ∈ S} → Bool,
      (∏ t : {t : Fin N // t ∈ S}, (ProbDist.bernoulli ε hε hε').pmf (eS t)) * (1 : ℝ) = 1 := by
    simp only [mul_one]
    have hprod : ∑ eS : {t : Fin N // t ∈ S} → Bool,
        ∏ t : {t : Fin N // t ∈ S}, (ProbDist.bernoulli ε hε hε').pmf (eS t) =
        ∏ t : {t : Fin N // t ∈ S}, ∑ b : Bool, (ProbDist.bernoulli ε hε hε').pmf b :=
      (Fintype.prod_sum fun _ b => (ProbDist.bernoulli ε hε hε').pmf b).symm
    rw [hprod]; apply Finset.prod_eq_one; intro t _; exact (ProbDist.bernoulli ε hε hε').sum_one
  have hsum0 : ∑ eS : {t : Fin N // t ∈ S} → Bool,
      (∏ t : {t : Fin N // t ∈ S}, (ProbDist.bernoulli ε hε hε').pmf (eS t)) *
      (if ∀ t, eS t = false then (1 : ℝ) else 0) = (1 - ε) ^ (2 * L) := by
    rw [Finset.sum_eq_single (fun _ => false)]
    · rw [if_pos (fun _ => rfl), mul_one]
      have hp : (∏ _t : {t : Fin N // t ∈ S}, (ProbDist.bernoulli ε hε hε').pmf false) =
          ∏ _t : {t : Fin N // t ∈ S}, (1 - ε) := Finset.prod_congr rfl fun _ _ => rfl
      rw [hp, Finset.prod_const, Finset.card_univ, Fintype.card_coe, blockFinset_card off L r hr]
    · intro eS _ hne
      have hnot : ¬ ∀ t : {t : Fin N // t ∈ S}, eS t = false := fun h => hne (funext h)
      rw [if_neg hnot, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum1, hsum0, one_mul]

/-- For any nonnegative `f`, `(1 - ε)^(2L) * E[f(maskW0 r E)] ≤ E[f(E)]`. -/
theorem maskW0_expect_le {N : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (off L r : ℕ) (hr : blockStart off L r + 2 * L ≤ N)
    (f : (Fin N → Bool) → ℝ) (hf : ∀ e, 0 ≤ f e) :
    (1 - ε) ^ (2 * L) * maskExpect ε hε hε' (fun e => f (maskW0 off L r e)) ≤
    maskExpect ε hε hε' f := by
  rw [maskW0_expect_eq_ind hε hε' off L r hr f]
  exact distExpect_mono _ fun e => by split_ifs; exact le_rfl; exact hf e

/-- Conditioning `maskExpect ε` on `S_r^{(1)}(tStar)` (only `tStar` erased inside `B_r`)
multiplies by `ε * (1 - ε)^(2L - 1)` and replaces `e` by `maskW1 off L r e tStar`. -/
theorem maskW1_expect_eq_ind {N : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (off L r : ℕ) (hL : 1 ≤ L) (hr : blockStart off L r + 2 * L ≤ N)
    (tStar : Fin N) (htStar : inBlock off L r tStar)
    (f : (Fin N → Bool) → ℝ) :
    ε * (1 - ε) ^ (2 * L - 1) * maskExpect ε hε hε' (fun e => f (maskW1 off L r e tStar)) =
    maskExpect ε hε hε' (fun e =>
      if e tStar = true ∧ ∀ t : Fin N, inBlock off L r t → t ≠ tStar → e t = false then f e else 0) := by
  let S : Finset (Fin N) := blockFinset off L r
  have htS : tStar ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, htStar⟩
  let g : ({t : Fin N // t ∉ S} → Bool) → ℝ := fun eC =>
    f (fun t => if t = tStar then true else if h : t ∈ S then false else eC ⟨t, h⟩)
  have h1 : (fun e : Fin N → Bool => f (maskW1 off L r e tStar)) =
      fun e => (1 : ℝ) * g (fun t => e t.1) := by
    funext e; rw [one_mul]; dsimp only [g]; congr 1; funext t
    unfold maskW1; by_cases ht : t = tStar
    · simp [ht]
    · by_cases h : t ∈ S
      · have hin : inBlock off L r t := (Finset.mem_filter.mp h).2
        simp [ht, h, hin]
      · have hnin : ¬ inBlock off L r t := by simpa [S, blockFinset] using h
        simp [ht, h, hnin]
  let eStar : {t : Fin N // t ∈ S} → Bool := fun t => decide (t.1 = tStar)
  have h2 : (fun e : Fin N → Bool =>
        if e tStar = true ∧ ∀ t : Fin N, inBlock off L r t → t ≠ tStar → e t = false then f e else 0) =
      fun e => (if (fun t : {t : Fin N // t ∈ S} => e t.1) = eStar then (1 : ℝ) else 0) * g (fun t => e t.1) := by
    funext e
    by_cases hcond : e tStar = true ∧ ∀ t : Fin N, inBlock off L r t → t ≠ tStar → e t = false
    · have heq : (fun t : {t : Fin N // t ∈ S} => e t.1) = eStar := by
        funext t; dsimp only [eStar]
        by_cases ht : t.1 = tStar
        · simp [ht, hcond.1]
        · simp [ht, hcond.2 t.1 (Finset.mem_filter.mp t.2).2 ht]
      rw [if_pos hcond, if_pos heq, one_mul]; dsimp only [g]; congr 1; funext t
      by_cases ht : t = tStar
      · subst ht; simp [hcond.1]
      · by_cases h : t ∈ S
        · simp [ht, h, hcond.2 t (Finset.mem_filter.mp h).2 ht]
        · simp [ht, h]
    · have hne : (fun t : {t : Fin N // t ∈ S} => e t.1) ≠ eStar := by
        intro heq; apply hcond; constructor
        · have := congrFun heq ⟨tStar, htS⟩; simpa [eStar] using this
        · intro t hin hnt
          have := congrFun heq ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hin⟩⟩
          simpa [eStar, hnt] using this
      rw [if_neg hcond, if_neg hne, zero_mul]
  rw [h1, h2, mask_split_prob hε hε' S (fun _ => (1 : ℝ)) g,
      mask_split_prob hε hε' S (fun eS => if eS = eStar then (1 : ℝ) else 0) g]
  have hsum1 : ∑ eS : {t : Fin N // t ∈ S} → Bool,
      (∏ t : {t : Fin N // t ∈ S}, (ProbDist.bernoulli ε hε hε').pmf (eS t)) * (1 : ℝ) = 1 := by
    simp only [mul_one]
    have hprod : ∑ eS : {t : Fin N // t ∈ S} → Bool,
        ∏ t : {t : Fin N // t ∈ S}, (ProbDist.bernoulli ε hε hε').pmf (eS t) =
        ∏ t : {t : Fin N // t ∈ S}, ∑ b : Bool, (ProbDist.bernoulli ε hε hε').pmf b :=
      (Fintype.prod_sum fun _ b => (ProbDist.bernoulli ε hε hε').pmf b).symm
    rw [hprod]; apply Finset.prod_eq_one; intro t _; exact (ProbDist.bernoulli ε hε hε').sum_one
  have hsumStar : ∑ eS : {t : Fin N // t ∈ S} → Bool,
      (∏ t : {t : Fin N // t ∈ S}, (ProbDist.bernoulli ε hε hε').pmf (eS t)) *
      (if eS = eStar then (1 : ℝ) else 0) = ε * (1 - ε) ^ (2 * L - 1) := by
    rw [Finset.sum_eq_single eStar]
    · simp only [↓reduceIte, mul_one]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨tStar, htS⟩ : {t : Fin N // t ∈ S}))]
      have ht_pmf : (ProbDist.bernoulli ε hε hε').pmf (eStar ⟨tStar, htS⟩) = ε := by
        simp [eStar, ProbDist.bernoulli]
      rw [ht_pmf]; congr 1
      have hrest : ∀ t ∈ Finset.univ.erase (⟨tStar, htS⟩ : {t : Fin N // t ∈ S}),
          (ProbDist.bernoulli ε hε hε').pmf (eStar t) = 1 - ε := by
        intro t ht
        have hne : t.1 ≠ tStar := fun h => (Finset.ne_of_mem_erase ht) (Subtype.ext h)
        simp [eStar, hne, ProbDist.bernoulli]
      rw [Finset.prod_congr rfl hrest, Finset.prod_const]
      have hcard : (Finset.univ.erase (⟨tStar, htS⟩ : {t : Fin N // t ∈ S})).card = 2 * L - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_coe,
            blockFinset_card off L r hr]
      rw [hcard]
    · intro eS _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum1, hsumStar, one_mul]

/-- Safe good blocks: good blocks `r` where every `tStar ∈ firstHalfAlice r` has at least `L`
Alice slots strictly after it (so `no_short_window_fec` applies to `tStar`). -/
noncomputable def goodBlocksSafe {N : ℕ} (s : Fin N → Bool) (off L K : ℕ) (hK : off + 2 * L * K ≤ N) :
    Finset (Fin K) :=
  (goodBlocks s off L K hK).filter (fun r =>
    ∀ tStar ∈ firstHalfAlice s off L r.val,
      L ≤ ((aliceSlots s).filter (fun t => tStar < t)).card)

/-- At most 2 good blocks fail the `goodBlocksSafe` suffix condition (since the last 2 good blocks
together contain `L` Alice slots in their first halves). -/
theorem goodBlocksSafe_card_ge {N : ℕ} (s : Fin N → Bool) (off L K : ℕ)
    (hLeven : Even L) (hL : 2 ≤ L) (hK : off + 2 * L * K ≤ N) :
    ((goodBlocks s off L K hK).card : ℝ) - 2 ≤ ((goodBlocksSafe s off L K hK).card : ℝ) := by
  have hfail_le : ((goodBlocks s off L K hK) \ (goodBlocksSafe s off L K hK)).card ≤ 2 := by
    by_contra hgt; push Not at hgt
    set F := (goodBlocks s off L K hK) \ (goodBlocksSafe s off L K hK)
    -- Pick 3 distinct elements `r1 < r2 < r3` in `F`:
    have hcard3 : 3 ≤ F.card := hgt
    obtain ⟨r1, hr1, hr1_min⟩ : ∃ r1 ∈ F, ∀ r ∈ F, r1 ≤ r :=
      ⟨F.min' (Finset.card_pos.mp (by omega)), Finset.min'_mem F _, fun r hr => Finset.min'_le F r hr⟩
    set F1 := F.erase r1
    have hF1_pos : F1.Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hr1]; omega)
    obtain ⟨r2, hr2, hr2_min⟩ : ∃ r2 ∈ F1, ∀ r ∈ F1, r2 ≤ r :=
      ⟨F1.min' hF1_pos, Finset.min'_mem F1 _, fun r hr => Finset.min'_le F1 r hr⟩
    set F2 := F1.erase r2
    have hF2_pos : F2.Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem hr2, Finset.card_erase_of_mem hr1]; omega)
    obtain ⟨r3, hr3⟩ := hF2_pos
    have hr1_lt_r2 : r1 < r2 := lt_of_le_of_ne (hr1_min r2 (Finset.mem_of_mem_erase hr2))
      (Finset.ne_of_mem_erase hr2).symm
    have hr2_lt_r3 : r2 < r3 := lt_of_le_of_ne (hr2_min r3 (Finset.mem_of_mem_erase hr3))
      (Finset.ne_of_mem_erase hr3).symm
    have hr1_good : r1 ∈ goodBlocks s off L K hK := (Finset.mem_sdiff.mp hr1).1
    have hr2_good : r2 ∈ goodBlocks s off L K hK := (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hr2)).1
    have hr3_good : r3 ∈ goodBlocks s off L K hK :=
      (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr3))).1
    have hr1_not_safe : r1 ∉ goodBlocksSafe s off L K hK := (Finset.mem_sdiff.mp hr1).2
    -- Every `tStar ∈ firstHalfAlice r1` is strictly less than every slot in `firstHalfAlice r2 ∪ firstHalfAlice r3`!
    apply hr1_not_safe
    rw [goodBlocksSafe, Finset.mem_filter]; refine ⟨hr1_good, ?_⟩
    intro tStar htStar
    have ht1 : tStar.val < blockStart off L r1.val + L := (Finset.mem_filter.mp htStar).2.1.2
    have hsub : firstHalfAlice s off L r2.val ∪ firstHalfAlice s off L r3.val ⊆
        (aliceSlots s).filter (fun t => tStar < t) := by
      intro t ht
      rw [Finset.mem_filter, aliceSlots, Finset.mem_filter]
      rcases Finset.mem_union.mp ht with ht2 | ht3
      · have h2 := (Finset.mem_filter.mp ht2).2
        have h2a := h2.1
        unfold inFirstHalf at h2a
        refine ⟨⟨Finset.mem_univ _, h2.2⟩, ?_⟩
        show tStar.val < t.val
        have : blockStart off L r1.val + L ≤ blockStart off L r2.val := by
          unfold blockStart; have : r1.val + 1 ≤ r2.val := hr1_lt_r2; nlinarith
        omega
      · have h3 := (Finset.mem_filter.mp ht3).2
        have h3a := h3.1
        unfold inFirstHalf at h3a
        refine ⟨⟨Finset.mem_univ _, h3.2⟩, ?_⟩
        show tStar.val < t.val
        have : blockStart off L r1.val + L ≤ blockStart off L r3.val := by
          unfold blockStart; have : r1.val + 2 ≤ r3.val := by omega
          nlinarith
        omega
    have hdisj : Disjoint (firstHalfAlice s off L r2.val) (firstHalfAlice s off L r3.val) := by
      rw [Finset.disjoint_left]; intro t ht2 ht3
      have h2 := (Finset.mem_filter.mp ht2).2.1.2
      have h3 := (Finset.mem_filter.mp ht3).2.1.1
      have : blockStart off L r2.val + L ≤ blockStart off L r3.val := by
        unfold blockStart; have : r2.val + 1 ≤ r3.val := hr2_lt_r3; nlinarith
      omega
    have hcard_u : (firstHalfAlice s off L r2.val ∪ firstHalfAlice s off L r3.val).card = L := by
      rw [Finset.card_union_of_disjoint hdisj,
          firstHalfAlice_card s off L K hLeven hL hK hr2_good,
          firstHalfAlice_card s off L K hLeven hL hK hr3_good]
      obtain ⟨m, rfl⟩ := hLeven; omega
    exact hcard_u ▸ Finset.card_le_card hsub
  have hsub : goodBlocksSafe s off L K hK ⊆ goodBlocks s off L K hK := Finset.filter_subset _ _
  have hadd := Finset.card_sdiff_add_card_eq_card hsub
  have : ((goodBlocks s off L K hK).card : ℝ) =
      (((goodBlocks s off L K hK) \ (goodBlocksSafe s off L K hK)).card : ℝ) +
      ((goodBlocksSafe s off L K hK).card : ℝ) := by exact_mod_cast hadd.symm
  have hfail_r : (((goodBlocks s off L K hK) \ (goodBlocksSafe s off L K hK)).card : ℝ) ≤ 2 := by
    exact_mod_cast hfail_le
  linarith

/-- Helper: conditioning `jointLaw` on `(U, (W, E))` decomposes `condEntropy` as `maskExpect ε` of
`condEntropy` over `treeLaw T` for each fixed mask `e`. -/
theorem condEntropy_jointLaw_eq_maskExpect {T N : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    {α β : Type*} [Fintype α] [Fintype β] [Nonempty α]
    (U : (TreeInput T 0 × TreeInput T 1) → (Fin N → Bool) → α)
    (W : (TreeInput T 0 × TreeInput T 1) → (Fin N → Bool) → β) :
    condEntropy ((jointLaw T N ε hε hε').map fun xye => (U xye.1 xye.2, (W xye.1 xye.2, xye.2))) =
    maskExpect ε hε hε' (fun e => condEntropy ((treeLaw T).map fun xy => (U xy e, W xy e))) := by
  rw [condEntropy_eq_expect, probDist_map_snd, distExpect_map]
  unfold jointLaw maskExpect distExpect
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro e _
  dsimp only
  rw [condEntropy_eq_expect, probDist_map_snd, distExpect_map]
  unfold distExpect
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro xy _
  by_cases he0 : (Bridge.iidDist (ProbDist.bernoulli ε hε hε') N).pmf e = 0
  · simp [ProbDist.prod, he0]
  by_cases hxy0 : (treeLaw T).pmf xy = 0
  · simp [ProbDist.prod, hxy0]
  have he_pos : 0 < (Bridge.iidDist (ProbDist.bernoulli ε hε hε') N).pmf e :=
    lt_of_le_of_ne (ProbDist.nonneg _ _) (Ne.symm he0)
  have hxy_pos : 0 < (treeLaw T).pmf xy := lt_of_le_of_ne (ProbDist.nonneg _ _) (Ne.symm hxy0)
  have hcd_eq : condDist (((treeLaw T).prod (Bridge.iidDist (ProbDist.bernoulli ε hε hε') N)).map
        fun xye => (U xye.1 xye.2, (W xye.1 xye.2, xye.2))) (W xy e, e) =
      condDist ((treeLaw T).map fun xy' => (U xy' e, W xy' e)) (W xy e) := by
    have hpos1 : 0 < (((treeLaw T).prod (Bridge.iidDist (ProbDist.bernoulli ε hε hε') N)).map
        fun xye => (U xye.1 xye.2, (W xye.1 xye.2, xye.2))).snd.pmf (W xy e, e) := by
      rw [probDist_map_snd]; simp only [ProbDist.map, ProbDist.prod]
      have hle := Finset.single_le_sum
        (f := fun p : (TreeInput T 0 × TreeInput T 1) × (Fin N → Bool) =>
          if (W p.1 p.2, p.2) = (W xy e, e) then
            (treeLaw T).pmf p.1 * (Bridge.iidDist (ProbDist.bernoulli ε hε hε') N).pmf p.2 else 0)
        (fun p _ => by split_ifs; exact mul_nonneg (ProbDist.nonneg _ _) (ProbDist.nonneg _ _); exact le_rfl)
        (Finset.mem_univ (xy, e))
      simp only [↓reduceIte] at hle
      exact lt_of_lt_of_le (mul_pos hxy_pos he_pos) (by convert hle)
    have hpos2 : 0 < ((treeLaw T).map fun xy' => (U xy' e, W xy' e)).snd.pmf (W xy e) := by
      rw [probDist_map_snd]; simp only [ProbDist.map]
      have hle := Finset.single_le_sum
        (f := fun xy' => if W xy' e = W xy e then (treeLaw T).pmf xy' else 0)
        (fun xy' _ => by split_ifs; exact ProbDist.nonneg _ _; exact le_rfl)
        (Finset.mem_univ xy)
      simp only [↓reduceIte] at hle
      exact lt_of_lt_of_le hxy_pos hle
    apply probDist_eq_of_pmf'; intro a
    rw [condDist_pmf _ hpos1, condDist_pmf _ hpos2, probDist_map_snd, probDist_map_snd]
    have hnum : (((treeLaw T).prod (Bridge.iidDist (ProbDist.bernoulli ε hε hε') N)).map
        fun xye => (U xye.1 xye.2, (W xye.1 xye.2, xye.2))).pmf (a, (W xy e, e)) =
        ((treeLaw T).map fun xy' => (U xy' e, W xy' e)).pmf (a, W xy e) *
        (Bridge.iidDist (ProbDist.bernoulli ε hε hε') N).pmf e := by
      simp only [ProbDist.map, ProbDist.prod, Finset.sum_mul]
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro xy' _
      rw [Finset.sum_eq_single e]
      · by_cases h : (U xy' e, W xy' e) = (a, W xy e)
        · have h1 : (U xy' e, (W xy' e, e)) = (a, (W xy e, e)) := by
            rw [Prod.mk.injEq] at h ⊢; exact ⟨h.1, Prod.ext h.2 rfl⟩
          rw [if_pos h1, if_pos h]
        · have h1 : (U xy' e, (W xy' e, e)) ≠ (a, (W xy e, e)) := fun heq =>
            h (Prod.ext (congrArg (fun p : α × (β × (Fin N → Bool)) => p.1) heq)
              (congrArg (fun p : α × (β × (Fin N → Bool)) => p.2.1) heq))
          rw [if_neg h1, if_neg h, zero_mul]
      · intro e' _ hne
        have h1 : (U xy' e', (W xy' e', e')) ≠ (a, (W xy e, e)) := fun heq =>
          hne (congrArg (fun p : α × (β × (Fin N → Bool)) => p.2.2) heq)
        rw [if_neg h1]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hden : (((treeLaw T).prod (Bridge.iidDist (ProbDist.bernoulli ε hε hε') N)).map
        fun xye => (W xye.1 xye.2, xye.2)).pmf (W xy e, e) =
        ((treeLaw T).map fun xy' => W xy' e).pmf (W xy e) *
        (Bridge.iidDist (ProbDist.bernoulli ε hε hε') N).pmf e := by
      simp only [ProbDist.map, ProbDist.prod, Finset.sum_mul]
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro xy' _
      rw [Finset.sum_eq_single e]
      · by_cases h : W xy' e = W xy e
        · have h1 : (W xy' e, e) = (W xy e, e) := Prod.ext h rfl
          rw [if_pos h1, if_pos h]
        · have h1 : (W xy' e, e) ≠ (W xy e, e) := fun heq => h (congrArg Prod.fst heq)
          rw [if_neg h1, if_neg h, zero_mul]
      · intro e' _ hne
        have h1 : (W xy' e', e') ≠ (W xy e, e) := fun heq => hne (congrArg Prod.snd heq)
        rw [if_neg h1]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hnum, hden, mul_div_mul_right _ _ he0]
  dsimp only
  rw [hcd_eq]
  simp only [ProbDist.prod]
  ring

/-- For any fixed mask `e` and Alice slot `tStar`, `(Y, Y_{B, < tStar}^{(e)})` determines
`transcriptBefore (strat.noiseless e) tStar.val xy`. -/
theorem transcriptBefore_of_bobView {T N : ℕ}
    (strat : OrderedStrategy (TreeInput T 0) (TreeInput T 1) T N)
    (e : Fin N → Bool) (tStar : Fin N) (xy1 xy2 : TreeInput T 0 × TreeInput T 1)
    (hY : xy1.2 = xy2.2)
    (hB : ∀ u : Fin tStar.val,
      heardBob strat (xy1, e) ⟨u.val, lt_trans u.isLt tStar.isLt⟩ =
      heardBob strat (xy2, e) ⟨u.val, lt_trans u.isLt tStar.isLt⟩) :
    transcriptBefore (strat.noiseless e) tStar.val xy1 =
    transcriptBefore (strat.noiseless e) tStar.val xy2 := by
  funext ⟨d, hd⟩
  suffices hall : ∀ (k : ℕ) (u : Fin N) (hu : u.val < tStar.val) (he : e u = false),
      u.val = k →
      (strat.noiseless e).transcript xy1.1 xy1.2 ⟨u, he⟩ =
      (strat.noiseless e).transcript xy2.1 xy2.2 ⟨u, he⟩ by
    exact hall d.1.val d.1 hd d.2 rfl
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro u hu he huk
    by_cases hsched : strat.schedule u = false
    · -- Alice slot with `e u = false`: directly given by `heardBob` at `u`!
      have hb := hB ⟨u.val, hu⟩
      have heq1 : heardBob strat (xy1, e) u = some ((strat.noiseless e).transcript xy1.1 xy1.2 ⟨u, he⟩) := by
        unfold heardBob heard
        simp only [Fin.castLE_refl, hsched, Bool.false_eq_true, ↓reduceIte]
        have h1 := strat.run_castLE xy1.1 xy1.2 e u.isLt le_rfl (Fin.last u.val)
        have hcast : Fin.castLE u.isLt (Fin.last u.val) = u := Fin.ext rfl
        rw [hcast] at h1; rw [h1, strat.run_last, he]; simp only [Bool.false_eq_true, ↓reduceIte]
        -- `strat.send xy1.1 xy1.2 u (strat.run ...)` equals `(strat.noiseless e).transcript xy1.1 xy1.2 ⟨u, he⟩`
        have hsim := (fixed_mask_simulation strat e xy1.1 xy1.2)
        obtain ⟨tr, hfol, _⟩ := hsim
        have htr : tr = (strat.noiseless e).transcript xy1.1 xy1.2 := by
          funext d'; suffices ∀ (m : ℕ) (d' : Delivered e), d'.1.val = m → tr d' = (strat.noiseless e).transcript xy1.1 xy1.2 d' from
            this d'.1.val d' rfl
          intro m; induction m using Nat.strong_induction_on with
          | ind m ihm =>
            intro d' hd'; rw [hfol d', (strat.noiseless e).transcript_follows xy1.1 xy1.2 d']
            split_ifs <;> (congr 1; funext s; exact ihm s.1.1.val (hd' ▸ s.2) s.1 rfl)
        -- Use `OrderedStrategy.noiseless_transcript` via `run_eq_noiseless`
        have hrun_eq : strat.run xy1.1 xy1.2 e u.val u.isLt.le =
            fun i : Fin u.val => if h : e (Fin.castLE u.isLt.le i) = false then
              some ((strat.noiseless e).transcript xy1.1 xy1.2 ⟨Fin.castLE u.isLt.le i, h⟩) else none := by
          funext i
          have hci := strat.run_castLE xy1.1 xy1.2 e (by omega : i.val + 1 ≤ u.val) u.isLt.le (Fin.last i.val)
          have hcf : Fin.castLE (by omega : i.val + 1 ≤ u.val) (Fin.last i.val) = i := Fin.ext rfl
          rw [hcf] at hci; rw [hci]
          have hrl := strat.run_last xy1.1 xy1.2 e (Fin.castLE u.isLt.le i)
          dsimp only [Fin.val_castLE] at hrl; rw [hrl]
          -- By strong induction on `i.val`, this matches `(strat.noiseless e).transcript`
          by_cases hei : e (Fin.castLE u.isLt.le i) = false
          · simp only [hei, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
            congr 1
            -- Direct from `strat.noiseless e` definition:
            have hrun_tr : ∀ (m : ℕ) (v : Fin N) (hv : e v = false), v.val = m →
                strat.send xy1.1 xy1.2 v (strat.run xy1.1 xy1.2 e v.val v.isLt.le) =
                (strat.noiseless e).transcript xy1.1 xy1.2 ⟨v, hv⟩ := by
              intro m; induction m using Nat.strong_induction_on with
              | ind m ihm =>
                intro v hv hvm
                rw [(strat.noiseless e).transcript_follows xy1.1 xy1.2 ⟨v, hv⟩]
                unfold OrderedStrategy.send
                change (if strat.schedule v = true then strat.bob v xy1.2 (heard strat.schedule true v.isLt.le (strat.run xy1.1 xy1.2 e v.val v.isLt.le))
                        else strat.alice v xy1.1 (heard strat.schedule false v.isLt.le (strat.run xy1.1 xy1.2 e v.val v.isLt.le))) =
                       (if strat.schedule v = true then strat.bob v xy1.2 (heard strat.schedule true v.isLt.le (fun j => if h : e (Fin.castLE v.isLt.le j) = false then some ((strat.noiseless e).transcript xy1.1 xy1.2 ⟨Fin.castLE v.isLt.le j, h⟩) else none))
                        else strat.alice v xy1.1 (heard strat.schedule false v.isLt.le (fun j => if h : e (Fin.castLE v.isLt.le j) = false then some ((strat.noiseless e).transcript xy1.1 xy1.2 ⟨Fin.castLE v.isLt.le j, h⟩) else none)))
                have hseq : strat.run xy1.1 xy1.2 e v.val v.isLt.le =
                    fun j => if h : e (Fin.castLE v.isLt.le j) = false then
                      some ((strat.noiseless e).transcript xy1.1 xy1.2 ⟨Fin.castLE v.isLt.le j, h⟩) else none := by
                  funext j
                  have hcj := strat.run_castLE xy1.1 xy1.2 e (by omega : j.val + 1 ≤ v.val) v.isLt.le (Fin.last j.val)
                  have hcfj : Fin.castLE (by omega : j.val + 1 ≤ v.val) (Fin.last j.val) = j := Fin.ext rfl
                  rw [hcfj] at hcj; rw [hcj]
                  have hrl := strat.run_last xy1.1 xy1.2 e (Fin.castLE v.isLt.le j)
                  dsimp only [Fin.val_castLE] at hrl; rw [hrl]
                  by_cases hej : e (Fin.castLE v.isLt.le j) = false
                  · simp only [hej, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
                    exact congrArg some (ihm j.val (hvm ▸ j.isLt) (Fin.castLE v.isLt.le j) hej rfl)
                  · simp [hej]
                rw [hseq]
            exact hrun_tr i.val (Fin.castLE u.isLt.le i) hei rfl
          · simp [hei]
        rw [(strat.noiseless e).transcript_follows xy1.1 xy1.2 ⟨u, he⟩]
        unfold OrderedStrategy.send
        change some (if strat.schedule u = true then strat.bob u xy1.2 (heard strat.schedule true u.isLt.le (strat.run xy1.1 xy1.2 e u.val u.isLt.le))
                     else strat.alice u xy1.1 (heard strat.schedule false u.isLt.le (strat.run xy1.1 xy1.2 e u.val u.isLt.le))) =
               some (if strat.schedule u = true then strat.bob u xy1.2 (heard strat.schedule true u.isLt.le (fun j => if h : e (Fin.castLE u.isLt.le j) = false then some ((strat.noiseless e).transcript xy1.1 xy1.2 ⟨Fin.castLE u.isLt.le j, h⟩) else none))
                     else strat.alice u xy1.1 (heard strat.schedule false u.isLt.le (fun j => if h : e (Fin.castLE u.isLt.le j) = false then some ((strat.noiseless e).transcript xy1.1 xy1.2 ⟨Fin.castLE u.isLt.le j, h⟩) else none)))
        rw [hrun_eq]
      have heq2 : heardBob strat (xy2, e) u = some ((strat.noiseless e).transcript xy2.1 xy2.2 ⟨u, he⟩) := by
        unfold heardBob heard
        simp only [Fin.castLE_refl, hsched, Bool.false_eq_true, ↓reduceIte]
        have h1 := strat.run_castLE xy2.1 xy2.2 e u.isLt le_rfl (Fin.last u.val)
        have hcast : Fin.castLE u.isLt (Fin.last u.val) = u := Fin.ext rfl
        rw [hcast] at h1; rw [h1, strat.run_last, he]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hrun_tr : ∀ (m : ℕ) (v : Fin N) (hv : e v = false), v.val = m →
            strat.send xy2.1 xy2.2 v (strat.run xy2.1 xy2.2 e v.val v.isLt.le) =
            (strat.noiseless e).transcript xy2.1 xy2.2 ⟨v, hv⟩ := by
          intro m; induction m using Nat.strong_induction_on with
          | ind m ihm =>
            intro v hv hvm
            rw [(strat.noiseless e).transcript_follows xy2.1 xy2.2 ⟨v, hv⟩]
            unfold OrderedStrategy.send
            change (if strat.schedule v = true then strat.bob v xy2.2 (heard strat.schedule true v.isLt.le (strat.run xy2.1 xy2.2 e v.val v.isLt.le))
                    else strat.alice v xy2.1 (heard strat.schedule false v.isLt.le (strat.run xy2.1 xy2.2 e v.val v.isLt.le))) =
                   (if strat.schedule v = true then strat.bob v xy2.2 (heard strat.schedule true v.isLt.le (fun j => if h : e (Fin.castLE v.isLt.le j) = false then some ((strat.noiseless e).transcript xy2.1 xy2.2 ⟨Fin.castLE v.isLt.le j, h⟩) else none))
                    else strat.alice v xy2.1 (heard strat.schedule false v.isLt.le (fun j => if h : e (Fin.castLE v.isLt.le j) = false then some ((strat.noiseless e).transcript xy2.1 xy2.2 ⟨Fin.castLE v.isLt.le j, h⟩) else none)))
            have hseq : strat.run xy2.1 xy2.2 e v.val v.isLt.le =
                fun j => if h : e (Fin.castLE v.isLt.le j) = false then
                  some ((strat.noiseless e).transcript xy2.1 xy2.2 ⟨Fin.castLE v.isLt.le j, h⟩) else none := by
              funext j
              have hcj := strat.run_castLE xy2.1 xy2.2 e (by omega : j.val + 1 ≤ v.val) v.isLt.le (Fin.last j.val)
              have hcfj : Fin.castLE (by omega : j.val + 1 ≤ v.val) (Fin.last j.val) = j := Fin.ext rfl
              rw [hcfj] at hcj; rw [hcj]
              have hrl := strat.run_last xy2.1 xy2.2 e (Fin.castLE v.isLt.le j)
              dsimp only [Fin.val_castLE] at hrl; rw [hrl]
              by_cases hej : e (Fin.castLE v.isLt.le j) = false
              · simp only [hej, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
                exact congrArg some (ihm j.val (hvm ▸ j.isLt) (Fin.castLE v.isLt.le j) hej rfl)
              · simp [hej]
            rw [hseq]
        exact congrArg some (hrun_tr u.val u he rfl)
      have hb' : heardBob strat (xy1, e) u = heardBob strat (xy2, e) u := hb
      rw [heq1, heq2] at hb'; exact Option.some.inj hb'
    · -- Bob slot: Bob's bit depends only on `Y` and earlier delivered bits!
      have hschedT : strat.schedule u = true := Bool.eq_true_of_not_eq_false hsched
      rw [(strat.noiseless e).transcript_follows xy1.1 xy1.2 ⟨u, he⟩,
          (strat.noiseless e).transcript_follows xy2.1 xy2.2 ⟨u, he⟩]
      have hsc : (strat.noiseless e).schedule ⟨u, he⟩ = true := hschedT
      simp only [hsc, ↓reduceIte]
      have hsub : (fun s : { s : Delivered e // s.1.val < u.val } => (strat.noiseless e).transcript xy1.1 xy1.2 s.1) =
          (fun s : { s : Delivered e // s.1.val < u.val } => (strat.noiseless e).transcript xy2.1 xy2.2 s.1) := by
        funext s; exact ih s.1.1.val (huk ▸ s.2) s.1.1 (lt_trans s.2 hu) s.1.2 rfl
      rw [hsub, hY]

/-- Helper: `strat.send xy.1 xy.2 u (strat.run xy.1 xy.2 e u.val _)` equals
`(strat.noiseless e).transcript xy.1 xy.2 ⟨u, he⟩` whenever `e u = false`. -/
theorem send_eq_noiseless_transcript {T N : ℕ}
    (strat : OrderedStrategy (TreeInput T 0) (TreeInput T 1) T N)
    (e : Fin N → Bool) (xy : TreeInput T 0 × TreeInput T 1) (u : Fin N) (he : e u = false) :
    strat.send xy.1 xy.2 u (strat.run xy.1 xy.2 e u.val u.isLt.le) =
    (strat.noiseless e).transcript xy.1 xy.2 ⟨u, he⟩ := by
  suffices ∀ (m : ℕ) (v : Fin N) (hv : e v = false), v.val = m →
      strat.send xy.1 xy.2 v (strat.run xy.1 xy.2 e v.val v.isLt.le) =
      (strat.noiseless e).transcript xy.1 xy.2 ⟨v, hv⟩ from this u.val u he rfl
  intro m; induction m using Nat.strong_induction_on with
  | ind m ihm =>
    intro v hv hvm
    rw [(strat.noiseless e).transcript_follows xy.1 xy.2 ⟨v, hv⟩]
    unfold OrderedStrategy.send
    change (if strat.schedule v = true then strat.bob v xy.2 (heard strat.schedule true v.isLt.le (strat.run xy.1 xy.2 e v.val v.isLt.le))
            else strat.alice v xy.1 (heard strat.schedule false v.isLt.le (strat.run xy.1 xy.2 e v.val v.isLt.le))) =
           (if strat.schedule v = true then strat.bob v xy.2 (heard strat.schedule true v.isLt.le (fun j => if h : e (Fin.castLE v.isLt.le j) = false then some ((strat.noiseless e).transcript xy.1 xy.2 ⟨Fin.castLE v.isLt.le j, h⟩) else none))
            else strat.alice v xy.1 (heard strat.schedule false v.isLt.le (fun j => if h : e (Fin.castLE v.isLt.le j) = false then some ((strat.noiseless e).transcript xy.1 xy.2 ⟨Fin.castLE v.isLt.le j, h⟩) else none)))
    have hseq : strat.run xy.1 xy.2 e v.val v.isLt.le =
        fun j => if h : e (Fin.castLE v.isLt.le j) = false then
          some ((strat.noiseless e).transcript xy.1 xy.2 ⟨Fin.castLE v.isLt.le j, h⟩) else none := by
      funext j
      have hcj := strat.run_castLE xy.1 xy.2 e (by omega : j.val + 1 ≤ v.val) v.isLt.le (Fin.last j.val)
      have hcfj : Fin.castLE (by omega : j.val + 1 ≤ v.val) (Fin.last j.val) = j := Fin.ext rfl
      rw [hcfj] at hcj; rw [hcj]
      have hrl := strat.run_last xy.1 xy.2 e (Fin.castLE v.isLt.le j)
      dsimp only [Fin.val_castLE] at hrl; rw [hrl]
      by_cases hej : e (Fin.castLE v.isLt.le j) = false
      · simp only [hej, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
        exact congrArg some (ihm j.val (hvm ▸ j.isLt) (Fin.castLE v.isLt.le j) hej rfl)
      · simp [hej]
    rw [hseq]

private theorem probDist_pmf_le_one {α : Type*} [Fintype α] (P : ProbDist α) (a : α) :
    P.pmf a ≤ 1 :=
  (Finset.single_le_sum (fun x _ => P.nonneg x) (Finset.mem_univ a)).trans_eq P.sum_one

private theorem condEntropy_nonneg_aux {α β : Type*} [Fintype α] [Fintype β] [Nonempty α]
    (P : ProbDist (α × β)) : 0 ≤ condEntropy P := by
  rw [condEntropy_eq_expect]
  exact distExpect_nonneg _ fun _ =>
    Finset.sum_nonneg fun _ _ => Bridge.negPLogP_nonneg (probDist_pmf_le_one _ _)

private theorem condEntropy_bool_le_one {β : Type*} [Fintype β] (P : ProbDist (Bool × β)) :
    condEntropy P ≤ 1 := by
  rw [condEntropy_eq_expect]
  refine (distExpect_mono _ fun b => ?_).trans (distExpect_const _ 1).le
  rw [shannonEntropy_bool]
  exact binaryEntropy_le_one (ProbDist.nonneg _ _) (probDist_pmf_le_one _ _)

set_option maxHeartbeats 400000 in
/-- **Lemma 7, World-0 First Term (via Lemma 6 `no_short_window_fec`):**
For any fixed `j : Fin (L / 2)`, letting `tBob(r)` be any slot in `B_r^{second}`:
`∑ r ∈ goodBlocksSafe, ∑ tStar ∈ firstHalfAlice r, (1 - H(U_{tStar} | world0BobView r tStar tBob(r)))`
`≤ (1 / (1 - ε)^(2 * L)) * (L + (L + 1) * Δ / (1 - ε))`. -/
theorem world0_term1_sum_le {T N L K off : ℕ} {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hTev : Even T) (hLeven : Even L) (hL : 2 ≤ L)
    (hK : off + 2 * L * K ≤ N)
    (strat : OrderedStrategy (TreeInput T 0) (TreeInput T 1) T N)
    (herr : avgTreeError strat ε hε0.le hε1.le ≤ δ) (hδ1 : δ ≤ 1 / 2)
    (tBobOf : Fin K → Fin N)
    (htBobOf : ∀ r ∈ goodBlocksSafe strat.schedule off L K hK, inSecondHalf off L r.val (tBobOf r)) :
    let Δ := (N : ℝ) * (1 - ε) - (T : ℝ) + 2 * δ * (T : ℝ) + 2 * binaryEntropy δ
    let P := jointLaw T N ε hε0.le hε1.le
    ∑ r ∈ goodBlocksSafe strat.schedule off L K hK,
      ∑ tStar ∈ firstHalfAlice strat.schedule off L r.val,
        (1 - condEntropy (P.map fun xye =>
          (strat.send xye.1.1 xye.1.2 tStar
            (strat.run xye.1.1 xye.1.2 (maskW0 off L r.val xye.2) tStar.val tStar.isLt.le),
           world0BobView strat off L r.val tStar (tBobOf r) xye))) ≤
      (1 / (1 - ε) ^ (2 * L)) * ((L : ℝ) + ((L + 1 : ℕ) : ℝ) * Δ / (1 - ε)) := by
  intro Δ P
  have h1m_pos : 0 < 1 - ε := by linarith
  have hpow_pos : 0 < (1 - ε) ^ (2 * L) := pow_pos h1m_pos _
  by_cases hNA0 : (aliceSlots strat.schedule).card = 0
  · -- No Alice slots at all: `firstHalfAlice` is empty for every `r`, LHS = 0 ≤ RHS!
    have hlhs0 : ∑ r ∈ goodBlocksSafe strat.schedule off L K hK,
        ∑ tStar ∈ firstHalfAlice strat.schedule off L r.val,
          (1 - condEntropy (P.map fun xye =>
            (strat.send xye.1.1 xye.1.2 tStar
              (strat.run xye.1.1 xye.1.2 (maskW0 off L r.val xye.2) tStar.val tStar.isLt.le),
             world0BobView strat off L r.val tStar (tBobOf r) xye))) = 0 := by
      apply Finset.sum_eq_zero; intro r _
      apply Finset.sum_eq_zero; intro tStar htStar
      have hmem : tStar ∈ aliceSlots strat.schedule :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp htStar).2.2⟩
      have hpos : 0 < (aliceSlots strat.schedule).card := Finset.card_pos.mpr ⟨tStar, hmem⟩
      omega
    rw [hlhs0]
    have hΔ_nn : 0 ≤ Δ := by
      have hbud := global_entropy_and_offpath_budgets hε0.le hε1.le hTev strat herr hδ1
      have h1 := condEntropy_nonneg_aux ((jointLaw T N ε hε0.le hε1.le).map fun xye =>
          (heardAlice strat xye, (xye.1.1, (treeProtocol T).transcript xye.1.1 xye.1.2, erasuresOn (bobSlots strat.schedule) xye.2)))
      have h2 := condEntropy_nonneg_aux ((jointLaw T N ε hε0.le hε1.le).map fun xye =>
          (heardBob strat xye, (xye.1.2, (treeProtocol T).transcript xye.1.1 xye.1.2, erasuresOn (aliceSlots strat.schedule) xye.2)))
      linarith [hbud.1]
    exact mul_nonneg (by positivity) (add_nonneg (Nat.cast_nonneg _) (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hΔ_nn) h1m_pos.le))
  have hNA_pos : 0 < (aliceSlots strat.schedule).card := Nat.pos_of_ne_zero hNA0
  -- Invoke Lemma 6 (`no_short_window_fec`)!
  have hfec := no_short_window_fec (by omega : 1 ≤ L) hε0.le hε1 hTev strat hNA_pos herr hδ1
  dsimp only at hfec
  set NA := (aliceSlots strat.schedule).card
  set tOf := aliceSlotEnum strat.schedule
  -- Multiply `hfec` by `NA` to get:
  -- `∑ i : Fin (NA - L), (1 - H(Y_{B, t_i} | Y, E, Y_{B, < t_i}, Y_{B, t_{i+1..i+L}}) / (1 - ε)) ≤ L + (L+1)*Δ/(1-ε)`!
  have hNA_r_pos : (0 : ℝ) < (NA : ℝ) := by exact_mod_cast hNA_pos
  have hfec_sum : ∑ i : Fin (NA - L),
      (1 - condEntropy (P.map fun xye =>
        (heardBob strat xye (tOf ⟨i.val, by omega⟩),
         ((xye.1.2, xye.2),
          (fun u : Fin (tOf ⟨i.val, by omega⟩).val =>
            heardBob strat xye ⟨u.val, lt_trans u.isLt (tOf ⟨i.val, by omega⟩).isLt⟩,
           fun d : Fin L =>
            heardBob strat xye (tOf ⟨i.val + 1 + d.val, by omega⟩))))) / (1 - ε)) ≤
      (L : ℝ) + ((L + 1 : ℕ) : ℝ) * Δ / (1 - ε) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hmul : (NA : ℝ) * (1 - (L : ℝ) / (NA : ℝ) - ((L + 1 : ℕ) : ℝ) * Δ / ((NA : ℝ) * (1 - ε))) ≤
        (NA : ℝ) * ((1 / (NA : ℝ)) * ∑ i : Fin (NA - L),
          condEntropy (P.map fun xye =>
            (heardBob strat xye (tOf ⟨i.val, by omega⟩),
             ((xye.1.2, xye.2),
              (fun u : Fin (tOf ⟨i.val, by omega⟩).val =>
                heardBob strat xye ⟨u.val, lt_trans u.isLt (tOf ⟨i.val, by omega⟩).isLt⟩,
               fun d : Fin L =>
                heardBob strat xye (tOf ⟨i.val + 1 + d.val, by omega⟩))))) / (1 - ε)) :=
      mul_le_mul_of_nonneg_left hfec hNA_r_pos.le
    have hl : (NA : ℝ) * (1 - (L : ℝ) / (NA : ℝ) - ((L + 1 : ℕ) : ℝ) * Δ / ((NA : ℝ) * (1 - ε))) =
        (NA : ℝ) - (L : ℝ) - ((L + 1 : ℕ) : ℝ) * Δ / (1 - ε) := by
      field_simp [hNA_r_pos.ne', h1m_pos.ne']
    have hr : (NA : ℝ) * ((1 / (NA : ℝ)) * ∑ i : Fin (NA - L),
        condEntropy (P.map fun xye =>
          (heardBob strat xye (tOf ⟨i.val, by omega⟩),
           ((xye.1.2, xye.2),
            (fun u : Fin (tOf ⟨i.val, by omega⟩).val =>
              heardBob strat xye ⟨u.val, lt_trans u.isLt (tOf ⟨i.val, by omega⟩).isLt⟩,
             fun d : Fin L =>
              heardBob strat xye (tOf ⟨i.val + 1 + d.val, by omega⟩))))) / (1 - ε)) =
        ∑ i : Fin (NA - L),
          condEntropy (P.map fun xye =>
            (heardBob strat xye (tOf ⟨i.val, by omega⟩),
             ((xye.1.2, xye.2),
              (fun u : Fin (tOf ⟨i.val, by omega⟩).val =>
                heardBob strat xye ⟨u.val, lt_trans u.isLt (tOf ⟨i.val, by omega⟩).isLt⟩,
               fun d : Fin L =>
                heardBob strat xye (tOf ⟨i.val + 1 + d.val, by omega⟩))))) / (1 - ε) := by
      field_simp [hNA_r_pos.ne']
    rw [hl, hr] at hmul
    by_cases hLNA : L ≤ NA
    · have hcast : ((NA - L : ℕ) : ℝ) = (NA : ℝ) - (L : ℝ) := Nat.cast_sub hLNA
      linarith
    · push Not at hLNA
      have h0 : ((NA - L : ℕ) : ℝ) = 0 := by
        have : NA - L = 0 := by omega
        rw [this]; simp
      have hsum0 : ∑ i : Fin (NA - L),
          condEntropy (P.map fun xye =>
            (heardBob strat xye (tOf ⟨i.val, by omega⟩),
             ((xye.1.2, xye.2),
              (fun u : Fin (tOf ⟨i.val, by omega⟩).val =>
                heardBob strat xye ⟨u.val, lt_trans u.isLt (tOf ⟨i.val, by omega⟩).isLt⟩,
               fun d : Fin L =>
                heardBob strat xye (tOf ⟨i.val + 1 + d.val, by omega⟩))))) / (1 - ε) = 0 := by
        haveI : IsEmpty (Fin (NA - L)) := ⟨fun i => by have := i.isLt; omega⟩
        simp
      rw [h0, hsum0, sub_zero]
      have hΔ_nn : 0 ≤ Δ := by
        have hbud := global_entropy_and_offpath_budgets hε0.le hε1.le hTev strat herr hδ1
        have h1 := condEntropy_nonneg_aux ((jointLaw T N ε hε0.le hε1.le).map fun xye =>
            (heardAlice strat xye, (xye.1.1, (treeProtocol T).transcript xye.1.1 xye.1.2, erasuresOn (bobSlots strat.schedule) xye.2)))
        have h2 := condEntropy_nonneg_aux ((jointLaw T N ε hε0.le hε1.le).map fun xye =>
            (heardBob strat xye, (xye.1.2, (treeProtocol T).transcript xye.1.1 xye.1.2, erasuresOn (aliceSlots strat.schedule) xye.2)))
        linarith [hbud.1]
      exact add_nonneg (Nat.cast_nonneg _) (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hΔ_nn) h1m_pos.le)
  -- Now bound each `(r, tStar)` term by `(1 / (1 - ε)^(2L))` times the corresponding `i`-th term in `hfec_sum`!
  rw [one_div, inv_mul_eq_div, le_div_iff₀' hpow_pos]
  -- Define the `i`-th term of `hfec_sum` (for `i : Fin (NA - L)`):
  let termFEC (i : Fin (NA - L)) : ℝ :=
    1 - condEntropy (P.map fun xye =>
      (heardBob strat xye (tOf ⟨i.val, by omega⟩),
       ((xye.1.2, xye.2),
        (fun u : Fin (tOf ⟨i.val, by omega⟩).val =>
          heardBob strat xye ⟨u.val, lt_trans u.isLt (tOf ⟨i.val, by omega⟩).isLt⟩,
         fun d : Fin L =>
          heardBob strat xye (tOf ⟨i.val + 1 + d.val, by omega⟩))))) / (1 - ε)
  have htermFEC_nn : ∀ i : Fin (NA - L), 0 ≤ termFEC i := by
    intro i; dsimp only [termFEC]
    have hA : strat.schedule (tOf ⟨i.val, by omega⟩) = false :=
      (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem (aliceSlots strat.schedule) rfl ⟨i.val, by omega⟩)).2
    have hhb_none : ∀ xye : (TreeInput T 0 × TreeInput T 1) × (Fin N → Bool),
        heardBob strat xye (tOf ⟨i.val, by omega⟩) = none ↔ xye.2 (tOf ⟨i.val, by omega⟩) = true := by
      intro xye; unfold heardBob heard
      simp only [Fin.castLE_refl, hA, Bool.false_eq_true, ↓reduceIte]
      have h1 := strat.run_castLE xye.1.1 xye.1.2 xye.2 (tOf ⟨i.val, by omega⟩).isLt le_rfl (Fin.last _)
      have hcast : Fin.castLE (tOf ⟨i.val, by omega⟩).isLt (Fin.last _) = tOf ⟨i.val, by omega⟩ := Fin.ext rfl
      rw [hcast] at h1; rw [h1, strat.run_last]
      cases xye.2 (tOf ⟨i.val, by omega⟩) <;> simp
    have hle := condEntropy_optionBool_le_prob_some (P.map fun xye =>
      (heardBob strat xye (tOf ⟨i.val, by omega⟩),
       ((xye.1.2, xye.2),
        (fun u : Fin (tOf ⟨i.val, by omega⟩).val =>
          heardBob strat xye ⟨u.val, lt_trans u.isLt (tOf ⟨i.val, by omega⟩).isLt⟩,
         fun d : Fin L =>
          heardBob strat xye (tOf ⟨i.val + 1 + d.val, by omega⟩)))))
      (fun w => w.1.2 (tOf ⟨i.val, by omega⟩))
      (fun x a hpos => by
        have hex : ∃ xye, (heardBob strat xye (tOf ⟨i.val, by omega⟩),
            ((xye.1.2, xye.2),
             (fun u : Fin (tOf ⟨i.val, by omega⟩).val =>
               heardBob strat xye ⟨u.val, lt_trans u.isLt (tOf ⟨i.val, by omega⟩).isLt⟩,
              fun d : Fin L =>
               heardBob strat xye (tOf ⟨i.val + 1 + d.val, by omega⟩)))) = (x, a) := by
          by_contra hall; push Not at hall
          have h0 : (P.map fun xye =>
              (heardBob strat xye (tOf ⟨i.val, by omega⟩),
               ((xye.1.2, xye.2),
                (fun u : Fin (tOf ⟨i.val, by omega⟩).val =>
                  heardBob strat xye ⟨u.val, lt_trans u.isLt (tOf ⟨i.val, by omega⟩).isLt⟩,
                 fun d : Fin L =>
                  heardBob strat xye (tOf ⟨i.val + 1 + d.val, by omega⟩))))).pmf (x, a) = 0 := by
            simp only [ProbDist.map]; exact Finset.sum_eq_zero fun xye _ => by simp [hall xye]
          rw [h0] at hpos; exact lt_irrefl 0 hpos
        obtain ⟨xye, hxye⟩ := hex
        have hx : heardBob strat xye (tOf ⟨i.val, by omega⟩) = x := congrArg Prod.fst hxye
        have ha : xye.2 = a.1.2 := congrArg (fun p => p.2.1.2) hxye
        rw [← hx, ← ha]; exact hhb_none xye)
    rw [distExpect_map] at hle
    have hpsome : distExpect P (fun xye =>
        if xye.2 (tOf ⟨i.val, by omega⟩) = true then (0 : ℝ) else 1) = 1 - ε := by
      rw [distExpect_jointLaw_eq_maskExpect hε0.le hε1.le]
      have hconst : ∀ e : Fin N → Bool,
          distExpect (treeLaw T) (fun _ => if e (tOf ⟨i.val, by omega⟩) = true then (0 : ℝ) else 1) =
          if e (tOf ⟨i.val, by omega⟩) = true then (0 : ℝ) else 1 := fun e => distExpect_const _ _
      simp_rw [hconst]
      have hme := maskExpect_single_erased hε0.le hε1.le (tOf ⟨i.val, by omega⟩)
      have hcomp : maskExpect ε hε0.le hε1.le (fun e => if e (tOf ⟨i.val, by omega⟩) = true then (0 : ℝ) else 1) +
          maskExpect ε hε0.le hε1.le (fun e => if e (tOf ⟨i.val, by omega⟩) = true then (1 : ℝ) else 0) = 1 := by
        change distExpect (Bridge.iidDist (ProbDist.bernoulli ε hε0.le hε1.le) N)
            (fun e => if e (tOf ⟨i.val, by omega⟩) = true then (0 : ℝ) else 1) +
          distExpect (Bridge.iidDist (ProbDist.bernoulli ε hε0.le hε1.le) N)
            (fun e => if e (tOf ⟨i.val, by omega⟩) = true then (1 : ℝ) else 0) = 1
        rw [← distExpect_add]; trans (distExpect (Bridge.iidDist (ProbDist.bernoulli ε hε0.le hε1.le) N) (fun _ => (1 : ℝ)))
        · congr 1; funext e; cases e (tOf ⟨i.val, by omega⟩) <;> norm_num
        · exact distExpect_const _ 1
      linarith
    dsimp only [Function.comp_def] at hle
    rw [hpsome] at hle
    have : condEntropy (P.map fun xye =>
      (heardBob strat xye (tOf ⟨i.val, by omega⟩),
       ((xye.1.2, xye.2),
        (fun u : Fin (tOf ⟨i.val, by omega⟩).val =>
          heardBob strat xye ⟨u.val, lt_trans u.isLt (tOf ⟨i.val, by omega⟩).isLt⟩,
         fun d : Fin L =>
          heardBob strat xye (tOf ⟨i.val + 1 + d.val, by omega⟩))))) / (1 - ε) ≤ 1 :=
      (div_le_one h1m_pos).mpr hle
    linarith
  -- For each `r ∈ goodBlocksSafe` and `tStar ∈ firstHalfAlice r`, find its unique index `i : Fin (NA - L)`
  -- and show `(1 - ε)^(2L) * (1 - H(U_{tStar} | W0)) ≤ termFEC i`!
  have hpointwise : ∀ r ∈ goodBlocksSafe strat.schedule off L K hK,
      ∀ tStar ∈ firstHalfAlice strat.schedule off L r.val,
      ∃ i : Fin (NA - L), tOf ⟨i.val, by omega⟩ = tStar ∧
        (1 - ε) ^ (2 * L) * (1 - condEntropy (P.map fun xye =>
          (strat.send xye.1.1 xye.1.2 tStar
            (strat.run xye.1.1 xye.1.2 (maskW0 off L r.val xye.2) tStar.val tStar.isLt.le),
           world0BobView strat off L r.val tStar (tBobOf r) xye))) ≤ termFEC i := by
    intro r hr tStar htStar
    have hmemA : tStar ∈ aliceSlots strat.schedule :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp htStar).2.2⟩
    let emb := (aliceSlots strat.schedule).orderEmbOfFin rfl
    have hsurj : ∃ j : Fin NA, emb j = tStar := by
      have hrng := Finset.range_orderEmbOfFin (aliceSlots strat.schedule) rfl
      have : tStar ∈ Set.range emb := by
        change tStar ∈ Set.range ((aliceSlots strat.schedule).orderEmbOfFin rfl)
        rw [hrng]; exact Finset.mem_coe.mpr hmemA
      exact this
    obtain ⟨j, hj⟩ := hsurj
    have hlt_sub : j.val < NA - L := by
      have hgeL := (Finset.mem_filter.mp hr).2 tStar htStar
      have hcard_after : ((aliceSlots strat.schedule).filter (fun t => tStar < t)).card ≤ NA - 1 - j.val := by
        let g : {k : Fin NA // j.val < k.val} → Fin N := fun k => emb k.1
        have hsub_img : (aliceSlots strat.schedule).filter (fun t => tStar < t) ⊆ Finset.univ.image g := by
          intro t ht
          have htA : t ∈ aliceSlots strat.schedule := (Finset.mem_filter.mp ht).1
          have htgt : tStar < t := (Finset.mem_filter.mp ht).2
          have hrng := Finset.range_orderEmbOfFin (aliceSlots strat.schedule) rfl
          have : t ∈ Set.range emb := by
            change t ∈ Set.range ((aliceSlots strat.schedule).orderEmbOfFin rfl)
            rw [hrng]; exact Finset.mem_coe.mpr htA
          obtain ⟨k, hk⟩ := this
          have hjk : j < k := by
            by_contra hle; push Not at hle
            have hle' : emb k ≤ emb j := emb.monotone hle
            rw [hk, hj] at hle'
            exact not_lt_of_ge hle' htgt
          exact Finset.mem_image.mpr ⟨⟨k, hjk⟩, Finset.mem_univ _, hk⟩
        calc ((aliceSlots strat.schedule).filter (fun t => tStar < t)).card
            ≤ (Finset.univ.image g).card := Finset.card_le_card hsub_img
          _ ≤ (Finset.univ : Finset {k : Fin NA // j.val < k.val}).card := Finset.card_image_le
          _ = NA - 1 - j.val := by
              let f : Fin (NA - 1 - j.val) → {k : Fin NA // j.val < k.val} :=
                fun m => ⟨⟨j.val + 1 + m.val, by omega⟩, by dsimp; omega⟩
              have hbij : Function.Bijective f := by
                constructor
                · intro a b h; exact Fin.ext (by have := congrArg (fun x => x.1.val) h; dsimp [f] at this; omega)
                · intro ⟨k, hk⟩; exact ⟨⟨k.val - (j.val + 1), by omega⟩, Subtype.ext (Fin.ext (by dsimp [f]; omega))⟩
              rw [Finset.card_univ, ← Fintype.card_of_bijective hbij, Fintype.card_fin]
      omega
    refine ⟨⟨j.val, hlt_sub⟩, ?_, ?_⟩
    · exact hj
    · -- Prove `(1 - ε)^(2L) * (1 - H(U_{tStar} | W0)) ≤ termFEC ⟨j.val, hlt_sub⟩`!
      have htOf_eq : tOf ⟨j.val, by omega⟩ = tStar := hj
      -- Step A: For any fixed mask `e` with `∀ t, inBlock off L r t → e t = false`,
      -- `H(U_{tStar}(e) | Y, Y_{B, < tStar}(e), Y_{B, (tStar, tBob(r))}(e))`
      -- `≥ H(U_{tStar}(e) | Y, Y_{B, < tStar}(e), Y_{B, t_{j+1..j+L}}(e))`!
      -- Because every Alice slot in `(tStar, tBob(r))` is in `B_r`, and `B_r` has `≤ L` Alice slots total,
      -- so every Alice slot `u ∈ (tStar, tBob(r))` has index `k ∈ {j+1, ..., j+L}`!
      have hr_good : r ∈ goodBlocks strat.schedule off L K hK := (Finset.mem_filter.mp hr).1
      have hr_bound : blockStart off L r.val + 2 * L ≤ N := by
        unfold blockStart; have : r.val + 1 ≤ K := r.isLt; nlinarith
      -- Rewrite `condEntropy` of `W0` by revealing `e` (conditioning on `e` decreases `H`, so increases `1 - H`!):
      let U0 := fun (xy : TreeInput T 0 × TreeInput T 1) (e : Fin N → Bool) =>
        strat.send xy.1 xy.2 tStar (strat.run xy.1 xy.2 (maskW0 off L r.val e) tStar.val tStar.isLt.le)
      let W0_e := fun (xy : TreeInput T 0 × TreeInput T 1) (e : Fin N → Bool) =>
        world0BobView strat off L r.val tStar (tBobOf r) (xy, e)
      have hcond_e : condEntropy (P.map fun xye => (U0 xye.1 xye.2, (W0_e xye.1 xye.2, xye.2))) ≤
          condEntropy (P.map fun xye => (U0 xye.1 xye.2, W0_e xye.1 xye.2)) := by
        have h := condEntropy_map_snd_le (P.map fun xye => (U0 xye.1 xye.2, (W0_e xye.1 xye.2, xye.2))) Prod.fst
        rw [probDist_map_map] at h; exact h
      -- Rewrite LHS via `condEntropy_jointLaw_eq_maskExpect` and `maskW0_expect_le`:
      have hW0_mask : ∀ e,
          condEntropy ((treeLaw T).map fun xy => (U0 xy e, W0_e xy e)) =
          condEntropy ((treeLaw T).map fun xy =>
            (strat.send xy.1 xy.2 tStar (strat.run xy.1 xy.2 (maskW0 off L r.val e) tStar.val tStar.isLt.le),
             (xy.2, fun u : Fin (tBobOf r).val =>
               if u.val = tStar.val then none
               else heardBob strat (xy, maskW0 off L r.val e) ⟨u.val, lt_trans u.isLt (tBobOf r).isLt⟩))) := by
        intro e
        -- Drop the constant `fun t => e t.1` inside `W0_e xy e`!
        let f1 : (TreeInput T 1 × ({t : Fin N // ¬ inBlock off L r.val t} → Bool)) × (Fin (tBobOf r).val → Option Bool) →
            TreeInput T 1 × (Fin (tBobOf r).val → Option Bool) := fun p => (p.1.1, p.2)
        let f2 : TreeInput T 1 × (Fin (tBobOf r).val → Option Bool) →
            (TreeInput T 1 × ({t : Fin N // ¬ inBlock off L r.val t} → Bool)) × (Fin (tBobOf r).val → Option Bool) :=
          fun p => ((p.1, fun t => e t.1), p.2)
        have hle1 := condEntropy_map_snd_le ((treeLaw T).map fun xy => (U0 xy e, W0_e xy e)) f1
        have hle2 := condEntropy_map_snd_le ((treeLaw T).map fun xy => (U0 xy e, f1 (W0_e xy e))) f2
        rw [probDist_map_map] at hle1 hle2
        have hcomp : ((fun p : Bool × _ => (p.1, f2 p.2)) ∘ fun xy => (U0 xy e, f1 (W0_e xy e))) =
            (fun xy => (U0 xy e, W0_e xy e)) := by funext xy; rfl
        rw [hcomp] at hle2
        exact le_antisymm hle1 hle2
      -- Define `f_block(e)` for any mask `e`:
      let f_block (e : Fin N → Bool) : ℝ :=
        1 - condEntropy ((treeLaw T).map fun xy =>
          (strat.send xy.1 xy.2 tStar (strat.run xy.1 xy.2 e tStar.val tStar.isLt.le),
           (xy.2, fun u : Fin (tBobOf r).val =>
             if u.val = tStar.val then none
             else heardBob strat (xy, e) ⟨u.val, lt_trans u.isLt (tBobOf r).isLt⟩)))
      have hf_nn : ∀ e, 0 ≤ f_block e := fun e => by
        dsimp only [f_block]; linarith [condEntropy_bool_le_one ((treeLaw T).map fun xy =>
          (strat.send xy.1 xy.2 tStar (strat.run xy.1 xy.2 e tStar.val tStar.isLt.le),
           (xy.2, fun u : Fin (tBobOf r).val =>
             if u.val = tStar.val then none
             else heardBob strat (xy, e) ⟨u.val, lt_trans u.isLt (tBobOf r).isLt⟩)))]
      -- Relate `1 - condEntropy (U0, W0_e)` to `maskExpect ε (fun e => f_block (maskW0 off L r.val e))`:
      have hstep1 : 1 - condEntropy (P.map fun xye => (U0 xye.1 xye.2, W0_e xye.1 xye.2)) ≤
          maskExpect ε hε0.le hε1.le (fun e => f_block (maskW0 off L r.val e)) := by
        have h1 : 1 - condEntropy (P.map fun xye => (U0 xye.1 xye.2, (W0_e xye.1 xye.2, xye.2))) =
            maskExpect ε hε0.le hε1.le (fun e => f_block (maskW0 off L r.val e)) := by
          rw [condEntropy_jointLaw_eq_maskExpect hε0.le hε1.le U0 W0_e]
          simp_rw [hW0_mask]
          unfold maskExpect
          have h1c : (1 : ℝ) = distExpect (Bridge.iidDist (ProbDist.bernoulli ε hε0.le hε1.le) N) (fun _ => (1 : ℝ)) :=
            (distExpect_const _ 1).symm
          conv_lhs => arg 1; rw [h1c]
          change distExpect (Bridge.iidDist (ProbDist.bernoulli ε hε0.le hε1.le) N) (fun _ => (1 : ℝ)) -
              distExpect (Bridge.iidDist (ProbDist.bernoulli ε hε0.le hε1.le) N) (fun e => _) = _
          rw [← distExpect_sub]
          rfl
        linarith
      -- Apply `maskW0_expect_eq_ind` (note: on `∀ t, inBlock off L r t → e t = false`, we have `e tStar = false`!):
      have hstep2 : (1 - ε) ^ (2 * L) * maskExpect ε hε0.le hε1.le (fun e => f_block (maskW0 off L r.val e)) ≤
          maskExpect ε hε0.le hε1.le (fun e => if e tStar = false then f_block e else 0) := by
        rw [maskW0_expect_eq_ind hε0.le hε1.le off L r.val hr_bound f_block]
        apply distExpect_mono; intro e
        by_cases hall : ∀ t : Fin N, inBlock off L r.val t → e t = false
        · have ht_in : inBlock off L r.val tStar :=
            ⟨(Finset.mem_filter.mp htStar).2.1.1, by have := (Finset.mem_filter.mp htStar).2.1.2; omega⟩
          rw [if_pos hall, if_pos (hall tStar ht_in)]
        · rw [if_neg hall]; split_ifs; exact hf_nn e; exact le_rfl
      -- Now compare `maskExpect ε (fun e => if e tStar = false then f_block e else 0)` with `(1 - ε) * termFEC ⟨j.val, hlt_sub⟩`!
      -- Actually `termFEC i = 1 - (1/(1-ε)) * maskExpect ε (fun e => if e tStar = false then H(U_{tStar} | Y, Y_{B, < tStar}, Y_{B, t_{j+1..j+L}}) else 0)`,
      -- so `(1 - ε) * termFEC i = maskExpect ε (fun e => if e tStar = false then 1 - H(U_{tStar} | Y, Y_{B, < tStar}, Y_{B, t_{j+1..j+L}}) else 0)`!
      -- Wait: `1 - ε ≤ 1`, so `(1 - ε) * termFEC i ≤ termFEC i`!
      have hstep3 : maskExpect ε hε0.le hε1.le (fun e => if e tStar = false then f_block e else 0) ≤
          (1 - ε) * termFEC ⟨j.val, hlt_sub⟩ := by
        -- First rewrite `termFEC` via `condEntropy_jointLaw_eq_maskExpect`:
        have hfec_eq : (1 - ε) * termFEC ⟨j.val, hlt_sub⟩ =
            (1 - ε) - maskExpect ε hε0.le hε1.le (fun e =>
              condEntropy ((treeLaw T).map fun xy =>
                (heardBob strat (xy, e) tStar,
                 (xy.2,
                  (fun u : Fin tStar.val => heardBob strat (xy, e) ⟨u.val, lt_trans u.isLt tStar.isLt⟩,
                   fun d : Fin L => heardBob strat (xy, e) (tOf ⟨j.val + 1 + d.val, by omega⟩)))))) := by
          dsimp only [termFEC]
          rw [mul_sub, mul_one, mul_div_cancel₀ _ h1m_pos.ne']
          congr 1
          have hswap : condEntropy (P.map fun xye =>
              (heardBob strat xye (tOf ⟨j.val, by omega⟩),
               ((xye.1.2, xye.2),
                (fun u : Fin (tOf ⟨j.val, by omega⟩).val =>
                  heardBob strat xye ⟨u.val, lt_trans u.isLt (tOf ⟨j.val, by omega⟩).isLt⟩,
                 fun d : Fin L => heardBob strat xye (tOf ⟨j.val + 1 + d.val, by omega⟩))))) =
              condEntropy (P.map fun xye =>
              (heardBob strat xye tStar,
               ((xye.1.2,
                (fun u : Fin tStar.val => heardBob strat xye ⟨u.val, lt_trans u.isLt tStar.isLt⟩,
                 fun d : Fin L => heardBob strat xye (tOf ⟨j.val + 1 + d.val, by omega⟩))), xye.2))) := by
            let eqv : ((TreeInput T 1 × (Fin N → Bool)) ×
                ((Fin (tOf ⟨j.val, by omega⟩).val → Option Bool) × (Fin L → Option Bool))) ≃
                ((TreeInput T 1 × ((Fin tStar.val → Option Bool) × (Fin L → Option Bool))) ×
                  (Fin N → Bool)) :=
              { toFun := fun p => ((p.1.1, (fun u => p.2.1 ⟨u.val, by rw [htOf_eq]; exact u.isLt⟩, p.2.2)), p.1.2)
                invFun := fun p => ((p.1.1, p.2), (fun u => p.1.2.1 ⟨u.val, by rw [← htOf_eq]; exact u.isLt⟩, p.1.2.2))
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
            have he := condEntropy_map_equiv_snd (P.map fun xye =>
              (heardBob strat xye (tOf ⟨j.val, by omega⟩),
               ((xye.1.2, xye.2),
                (fun u : Fin (tOf ⟨j.val, by omega⟩).val =>
                  heardBob strat xye ⟨u.val, lt_trans u.isLt (tOf ⟨j.val, by omega⟩).isLt⟩,
                 fun d : Fin L => heardBob strat xye (tOf ⟨j.val + 1 + d.val, by omega⟩))))) eqv
            rw [probDist_map_map] at he
            rw [← he]; apply congrArg condEntropy
            have hfn : ((fun p : Option Bool × _ => (p.1, eqv p.2)) ∘ fun xye =>
                (heardBob strat xye (tOf ⟨j.val, by omega⟩),
                 ((xye.1.2, xye.2),
                  (fun u : Fin (tOf ⟨j.val, by omega⟩).val =>
                    heardBob strat xye ⟨u.val, lt_trans u.isLt (tOf ⟨j.val, by omega⟩).isLt⟩,
                   fun d : Fin L => heardBob strat xye (tOf ⟨j.val + 1 + d.val, by omega⟩))))) =
                (fun xye =>
                  (heardBob strat xye tStar,
                   ((xye.1.2,
                    (fun u : Fin tStar.val => heardBob strat xye ⟨u.val, lt_trans u.isLt tStar.isLt⟩,
                     fun d : Fin L => heardBob strat xye (tOf ⟨j.val + 1 + d.val, by omega⟩))), xye.2))) := by
              funext xye; simp only [Function.comp_def, eqv, Equiv.coe_fn_mk, htOf_eq]
            rw [hfn]
          rw [hswap]
          exact condEntropy_jointLaw_eq_maskExpect hε0.le hε1.le
            (fun xy e => heardBob strat (xy, e) tStar)
            (fun xy e => (xy.2,
              (fun u : Fin tStar.val => heardBob strat (xy, e) ⟨u.val, lt_trans u.isLt tStar.isLt⟩,
               fun d : Fin L => heardBob strat (xy, e) (tOf ⟨j.val + 1 + d.val, by omega⟩))))
        rw [hfec_eq]
        -- Also `1 - ε = maskExpect ε (fun e => if e tStar = false then 1 else 0)`!
        have h1me : 1 - ε = maskExpect ε hε0.le hε1.le (fun e => if e tStar = false then (1 : ℝ) else 0) := by
          have hme := maskExpect_single_erased hε0.le hε1.le tStar
          have hcomp : maskExpect ε hε0.le hε1.le (fun e => if e tStar = false then (1 : ℝ) else 0) +
              maskExpect ε hε0.le hε1.le (fun e => if e tStar = true then (1 : ℝ) else 0) = 1 := by
            change distExpect (Bridge.iidDist (ProbDist.bernoulli ε hε0.le hε1.le) N)
                (fun e => if e tStar = false then (1 : ℝ) else 0) +
              distExpect (Bridge.iidDist (ProbDist.bernoulli ε hε0.le hε1.le) N)
                (fun e => if e tStar = true then (1 : ℝ) else 0) = 1
            rw [← distExpect_add]; trans (distExpect (Bridge.iidDist (ProbDist.bernoulli ε hε0.le hε1.le) N) (fun _ => (1 : ℝ)))
            · congr 1; funext e; cases e tStar <;> norm_num
            · exact distExpect_const _ 1
          linarith
        rw [h1me]
        change distExpect (Bridge.iidDist (ProbDist.bernoulli ε hε0.le hε1.le) N) _ ≤
          distExpect (Bridge.iidDist (ProbDist.bernoulli ε hε0.le hε1.le) N) _ -
          distExpect (Bridge.iidDist (ProbDist.bernoulli ε hε0.le hε1.le) N) _
        rw [← distExpect_sub]
        apply distExpect_mono; intro e
        by_cases he : e tStar = false
        · rw [if_pos he, if_pos he]; dsimp only [f_block]
          -- Show `H(heardBob(tStar) | Y, Y_{B, < tStar}, Y_{B, t_{j+1..j+L}}) ≤ H(U_{tStar} | Y, Y_{B, < tBob \ {tStar}})`!
          -- First: since `e tStar = false` and `s tStar = false`, `heardBob strat (xy, e) tStar = some (U_{tStar})`!
          have hA : strat.schedule tStar = false := (Finset.mem_filter.mp htStar).2.2
          have hhb_eq : ∀ xy, heardBob strat (xy, e) tStar =
              some (strat.send xy.1 xy.2 tStar (strat.run xy.1 xy.2 e tStar.val tStar.isLt.le)) := by
            intro xy; unfold heardBob heard
            simp only [Fin.castLE_refl, hA, Bool.false_eq_true, ↓reduceIte]
            have h1 := strat.run_castLE xy.1 xy.2 e tStar.isLt le_rfl (Fin.last _)
            have hcast : Fin.castLE tStar.isLt (Fin.last _) = tStar := Fin.ext rfl
            rw [hcast] at h1; rw [h1, strat.run_last, he]; simp
          -- `condEntropy` of `some (U)` equals `condEntropy` of `U` (since `some` is injective):
          have hsome_eq : condEntropy ((treeLaw T).map fun xy =>
              (heardBob strat (xy, e) tStar,
               (xy.2,
                (fun u : Fin tStar.val => heardBob strat (xy, e) ⟨u.val, lt_trans u.isLt tStar.isLt⟩,
                 fun d : Fin L => heardBob strat (xy, e) (tOf ⟨j.val + 1 + d.val, by omega⟩))))) =
              condEntropy ((treeLaw T).map fun xy =>
              (strat.send xy.1 xy.2 tStar (strat.run xy.1 xy.2 e tStar.val tStar.isLt.le),
               (xy.2,
                (fun u : Fin tStar.val => heardBob strat (xy, e) ⟨u.val, lt_trans u.isLt tStar.isLt⟩,
                 fun d : Fin L => heardBob strat (xy, e) (tOf ⟨j.val + 1 + d.val, by omega⟩))))) := by
            simp_rw [hhb_eq]
            set Q := (treeLaw T).map fun xy =>
              (strat.send xy.1 xy.2 tStar (strat.run xy.1 xy.2 e tStar.val tStar.isLt.le),
               (xy.2,
                (fun u : Fin tStar.val => heardBob strat (xy, e) ⟨u.val, lt_trans u.isLt tStar.isLt⟩,
                 fun d : Fin L => heardBob strat (xy, e) (tOf ⟨j.val + 1 + d.val, by omega⟩))))
            have hQmap : ((treeLaw T).map fun xy =>
              (some (strat.send xy.1 xy.2 tStar (strat.run xy.1 xy.2 e tStar.val tStar.isLt.le)),
               (xy.2,
                (fun u : Fin tStar.val => heardBob strat (xy, e) ⟨u.val, lt_trans u.isLt tStar.isLt⟩,
                 fun d : Fin L => heardBob strat (xy, e) (tOf ⟨j.val + 1 + d.val, by omega⟩))))) =
                Q.map (fun p => (some p.1, p.2)) := by
              rw [probDist_map_map]; rfl
            rw [hQmap, condEntropy_eq_expect, condEntropy_eq_expect]
            have hsnd : (Q.map fun p => (some p.1, p.2)).snd = Q.snd := by
              apply probDist_eq_of_pmf'; intro b
              rw [probDist_map_snd]
              simp only [ProbDist.snd, ProbDist.map]
              rw [Fintype.sum_prod_type]
              apply Finset.sum_congr rfl; intro a _
              rw [Finset.sum_eq_single b]
              · simp
              · intro b' _ hne; simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [hsnd]; unfold distExpect
            apply Finset.sum_congr rfl; intro b _
            by_cases hb0 : Q.snd.pmf b = 0
            · simp [hb0]
            have hb_pos : 0 < Q.snd.pmf b := lt_of_le_of_ne (ProbDist.nonneg _ _) (Ne.symm hb0)
            congr 1; unfold shannonEntropy; dsimp only
            have hnone0 : (condDist (Q.map fun p => (some p.1, p.2)) b).pmf none = 0 := by
              rw [condDist_pmf _ (hsnd ▸ hb_pos)]
              have hnum0 : (Q.map fun p => (some p.1, p.2)).pmf (none, b) = 0 := by
                simp only [ProbDist.map]; exact Finset.sum_eq_zero fun p _ => by simp
              simp [hnum0]
            have hsome_pmf : ∀ x : Bool, (condDist (Q.map fun p => (some p.1, p.2)) b).pmf (some x) =
                (condDist Q b).pmf x := by
              intro x; rw [condDist_pmf _ (hsnd ▸ hb_pos), condDist_pmf _ hb_pos, hsnd]
              congr 1; simp only [ProbDist.map]
              rw [Finset.sum_eq_single (x, b)]
              · simp
              · intro p _ hne
                have hne' : (some p.1, p.2) ≠ (some x, b) := fun h =>
                  hne (Prod.ext (Option.some.inj (congrArg Prod.fst h)) (congrArg (fun q : Option Bool × _ => q.2) h))
                simp [hne']
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [Fintype.sum_option]
            simp [hnone0, negPLogP, hsome_pmf]
          rw [hsome_eq]
          -- Second: construct the deterministic map `Φ` from `(Y, Y_{B, < tStar}, Y_{B, t_{j+1..j+L}})` to
          -- `(Y, fun u : Fin (tBobOf r).val => if u.val = tStar.val then none else heardBob strat (xy, e) u)`!
          -- For any `u < tBobOf r`:
          -- - if `u < tStar`: read directly from `Y_{B, < tStar}`!
          -- - if `u = tStar`: output `none`!
          -- - if `tStar < u < tBobOf r`:
          --   - if `strat.schedule u = true` (Bob slot): `heardBob` is ALWAYS `none`!
          --   - if `strat.schedule u = false` (Alice slot): `u ∈ B_r`, and since `B_r` strictly alternates,
          --     there are at most `L` Alice slots in `B_r`, so `u = tOf (j + 1 + d)` for some `d : Fin L`!
          have hmap_ex : ∀ u : Fin (tBobOf r).val, tStar.val < u.val →
              strat.schedule ⟨u.val, lt_trans u.isLt (tBobOf r).isLt⟩ = false →
              ∃ d : Fin L, tOf ⟨j.val + 1 + d.val, by omega⟩ = ⟨u.val, lt_trans u.isLt (tBobOf r).isLt⟩ := by
            intro u hu_gt huA
            set v : Fin N := ⟨u.val, lt_trans u.isLt (tBobOf r).isLt⟩
            have hvA : v ∈ aliceSlots strat.schedule := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huA⟩
            have hrng := Finset.range_orderEmbOfFin (aliceSlots strat.schedule) rfl
            have : v ∈ Set.range emb := by
              change v ∈ Set.range ((aliceSlots strat.schedule).orderEmbOfFin rfl)
              rw [hrng]; exact Finset.mem_coe.mpr hvA
            obtain ⟨k, hk⟩ := this
            have hjk : j.val < k.val := by
              by_contra hle; push Not at hle
              have hle' : emb k ≤ emb j := emb.monotone hle
              rw [hk, hj] at hle'
              exact not_lt_of_ge hle' hu_gt
            have hkj_lt : k.val < j.val + L := by
              let mid := Finset.univ.filter (fun m : Fin NA => j.val ≤ m.val ∧ m.val ≤ k.val)
              have hmid_sub : mid.image (fun m => emb m) ⊆
                  (blockFinset (N := N) off L r.val).filter (fun w => strat.schedule w = false) := by
                intro w hw
                obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hw
                have hm' := (Finset.mem_filter.mp hm).2
                have hw_ge : tStar ≤ emb m := by
                  rw [← hj]; exact emb.monotone hm'.1
                have hw_le : emb m ≤ v := by
                  rw [← hk]; exact emb.monotone hm'.2
                have htStar_lo : blockStart off L r.val ≤ tStar.val := (Finset.mem_filter.mp htStar).2.1.1
                have hv_hi : v.val < blockStart off L r.val + 2 * L :=
                  lt_trans u.isLt (htBobOf r hr).2
                rw [Finset.mem_filter, blockFinset, Finset.mem_filter]
                refine ⟨⟨Finset.mem_univ _, ⟨le_trans htStar_lo hw_ge, lt_of_le_of_lt hw_le hv_hi⟩⟩,
                        (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem (aliceSlots strat.schedule) rfl m)).2⟩
              -- Card of Alice slots in `B_r` is `≤ L`:
              have hBr_A : ((blockFinset (N := N) off L r.val).filter (fun w => strat.schedule w = false)).card ≤ L := by
                have halt := (Finset.mem_filter.mp hr_good).2
                let proj : Fin N → ℕ := fun w => (w.val - blockStart off L r.val) / 2
                have hcard_le : ((blockFinset (N := N) off L r.val).filter (fun w => strat.schedule w = false)).card ≤
                    (Finset.range L).card := by
                  apply Finset.card_le_card_of_injOn proj
                  · intro w hw
                    have hwin := (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2
                    unfold inBlock at hwin
                    rw [Finset.mem_coe, Finset.mem_range]; dsimp [proj]; omega
                  · intro w1 hw1 w2 hw2 hproj
                    have h1in := (Finset.mem_filter.mp (Finset.mem_filter.mp hw1).1).2
                    have h2in := (Finset.mem_filter.mp (Finset.mem_filter.mp hw2).1).2
                    unfold inBlock at h1in h2in
                    have h1A := (Finset.mem_filter.mp hw1).2
                    have h2A := (Finset.mem_filter.mp hw2).2
                    have hdiv : (w1.val - blockStart off L r.val) / 2 = (w2.val - blockStart off L r.val) / 2 := hproj
                    by_contra hne
                    have hval_ne : w1.val ≠ w2.val := fun h => hne (Fin.ext h)
                    set p := (w1.val - blockStart off L r.val) / 2
                    have hp : 2 * p + 1 < 2 * L := by omega
                    have hadj := halt ⟨2 * p, by omega⟩
                    by_cases h1e : (w1.val - blockStart off L r.val) % 2 = 0
                    · have hw1_eq : (⟨blockStart off L r.val + (⟨2 * p, by omega⟩ : Fin (2 * L - 1)).val,
                          block_slot_lt hK r (by omega)⟩ : Fin N) = w1 := Fin.ext (by dsimp; omega)
                      have hw2_eq : (⟨blockStart off L r.val + (⟨2 * p, by omega⟩ : Fin (2 * L - 1)).val + 1,
                          block_slot_lt hK r (by omega)⟩ : Fin N) = w2 := Fin.ext (by dsimp; omega)
                      rw [hw1_eq, hw2_eq, h1A, h2A] at hadj; exact hadj rfl
                    · have hw2_eq : (⟨blockStart off L r.val + (⟨2 * p, by omega⟩ : Fin (2 * L - 1)).val,
                          block_slot_lt hK r (by omega)⟩ : Fin N) = w2 := Fin.ext (by dsimp; omega)
                      have hw1_eq : (⟨blockStart off L r.val + (⟨2 * p, by omega⟩ : Fin (2 * L - 1)).val + 1,
                          block_slot_lt hK r (by omega)⟩ : Fin N) = w1 := Fin.ext (by dsimp; omega)
                      rw [hw2_eq, hw1_eq, h2A, h1A] at hadj; exact hadj rfl
                simpa [Finset.card_range] using hcard_le
              have hmid_card : mid.card = k.val - j.val + 1 := by
                let g' : Fin (k.val - j.val + 1) → Fin NA := fun q => ⟨j.val + q.val, by omega⟩
                have hinj : Function.Injective g' := fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp [g'] at this; omega)
                have himg : Finset.univ.image g' = mid := by
                  ext m; simp only [Finset.mem_image, Finset.mem_univ, true_and, mid, Finset.mem_filter]
                  constructor
                  · rintro ⟨q, rfl⟩; dsimp [g']; omega
                  · rintro ⟨h1, h2⟩; exact ⟨⟨m.val - j.val, by omega⟩, Fin.ext (by dsimp [g']; omega)⟩
                rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_fin]
              have hinj_emb : Function.Injective (fun m : Fin NA => emb m) := emb.injective
              have hle_L : k.val - j.val + 1 ≤ L := by
                rw [← hmid_card, ← Finset.card_image_of_injective mid hinj_emb]
                exact (Finset.card_le_card hmid_sub).trans hBr_A
              omega
            have hklt : k.val < NA := k.isLt
            exact ⟨⟨k.val - (j.val + 1), by omega⟩, by
              have hkk : (⟨j.val + 1 + (k.val - (j.val + 1)), by omega⟩ : Fin NA) = k := Fin.ext (by dsimp; omega)
              change emb ⟨j.val + 1 + (k.val - (j.val + 1)), by omega⟩ = v
              rw [hkk, hk]⟩
          -- Define the deterministic map `Φ`:
          let Φ : TreeInput T 1 × ((Fin tStar.val → Option Bool) × (Fin L → Option Bool)) →
              TreeInput T 1 × (Fin (tBobOf r).val → Option Bool) := fun q =>
            (q.1, fun u =>
              if hlt : u.val < tStar.val then q.2.1 ⟨u.val, hlt⟩
              else if heq : u.val = tStar.val then none
              else if hA' : strat.schedule ⟨u.val, lt_trans u.isLt (tBobOf r).isLt⟩ = false then
                q.2.2 (Classical.choose (hmap_ex u (by omega) hA'))
              else none)
          have hΦ_eq : ∀ xy, Φ (xy.2,
              (fun u : Fin tStar.val => heardBob strat (xy, e) ⟨u.val, lt_trans u.isLt tStar.isLt⟩,
               fun d : Fin L => heardBob strat (xy, e) (tOf ⟨j.val + 1 + d.val, by omega⟩))) =
              (xy.2, fun u : Fin (tBobOf r).val =>
                if u.val = tStar.val then none
                else heardBob strat (xy, e) ⟨u.val, lt_trans u.isLt (tBobOf r).isLt⟩) := by
            intro xy; apply Prod.ext; · rfl
            · funext u; dsimp only [Φ]
              by_cases hlt : u.val < tStar.val
              · have hne : u.val ≠ tStar.val := by omega
                rw [dif_pos hlt, if_neg hne]
              · rw [dif_neg hlt]
                by_cases heq : u.val = tStar.val
                · rw [dif_pos heq, if_pos heq]
                · rw [dif_neg heq, if_neg heq]
                  by_cases hA' : strat.schedule ⟨u.val, lt_trans u.isLt (tBobOf r).isLt⟩ = false
                  · rw [dif_pos hA']
                    rw [Classical.choose_spec (hmap_ex u (by omega) hA')]
                  · rw [dif_neg hA']
                    have hB' : strat.schedule ⟨u.val, lt_trans u.isLt (tBobOf r).isLt⟩ = true :=
                      Bool.eq_true_of_not_eq_false hA'
                    unfold heardBob heard
                    simp [hB']
          have hdp := condEntropy_map_snd_le ((treeLaw T).map fun xy =>
            (strat.send xy.1 xy.2 tStar (strat.run xy.1 xy.2 e tStar.val tStar.isLt.le),
             (xy.2,
              (fun u : Fin tStar.val => heardBob strat (xy, e) ⟨u.val, lt_trans u.isLt tStar.isLt⟩,
               fun d : Fin L => heardBob strat (xy, e) (tOf ⟨j.val + 1 + d.val, by omega⟩))))) Φ
          rw [probDist_map_map] at hdp
          dsimp only [Function.comp_def] at hdp
          simp_rw [hΦ_eq] at hdp
          linarith
        · -- `e tStar = true`: LHS is `0`, RHS is `0 - H(none | ...) = 0`!
          rw [if_neg he, if_neg he, zero_sub]
          have hA : strat.schedule tStar = false := (Finset.mem_filter.mp htStar).2.2
          have heT : e tStar = true := Bool.eq_true_of_not_eq_false he
          have hnone : ∀ xy, heardBob strat (xy, e) tStar = none := by
            intro xy; unfold heardBob heard
            simp only [Fin.castLE_refl, hA, Bool.false_eq_true, ↓reduceIte]
            have h1 := strat.run_castLE xy.1 xy.2 e tStar.isLt le_rfl (Fin.last _)
            have hcast : Fin.castLE tStar.isLt (Fin.last _) = tStar := Fin.ext rfl
            rw [hcast] at h1; rw [h1, strat.run_last, heT]; simp
          have hH0 : condEntropy ((treeLaw T).map fun xy =>
              (heardBob strat (xy, e) tStar,
               (xy.2,
                (fun u : Fin tStar.val => heardBob strat (xy, e) ⟨u.val, lt_trans u.isLt tStar.isLt⟩,
                 fun d : Fin L => heardBob strat (xy, e) (tOf ⟨j.val + 1 + d.val, by omega⟩))))) = 0 := by
            simp_rw [hnone]
            have hle := condEntropy_optionBool_le_prob_some ((treeLaw T).map fun xy =>
              ((none : Option Bool),
               (xy.2,
                (fun u : Fin tStar.val => heardBob strat (xy, e) ⟨u.val, lt_trans u.isLt tStar.isLt⟩,
                 fun d : Fin L => heardBob strat (xy, e) (tOf ⟨j.val + 1 + d.val, by omega⟩)))))
              (fun _ => true)
              (fun x a hpos => by
                have hex : ∃ xy, ((none : Option Bool),
                    (xy.2,
                     (fun u : Fin tStar.val => heardBob strat (xy, e) ⟨u.val, lt_trans u.isLt tStar.isLt⟩,
                      fun d : Fin L => heardBob strat (xy, e) (tOf ⟨j.val + 1 + d.val, by omega⟩)))) = (x, a) := by
                  by_contra hall; push Not at hall
                  have h0 : ((treeLaw T).map fun xy => ((none : Option Bool),
                      (xy.2,
                       (fun u : Fin tStar.val => heardBob strat (xy, e) ⟨u.val, lt_trans u.isLt tStar.isLt⟩,
                        fun d : Fin L => heardBob strat (xy, e) (tOf ⟨j.val + 1 + d.val, by omega⟩))))).pmf (x, a) = 0 := by
                    simp only [ProbDist.map]; exact Finset.sum_eq_zero fun xy _ => by simp [hall xy]
                  rw [h0] at hpos; exact lt_irrefl 0 hpos
                obtain ⟨_, hxy⟩ := hex; exact ⟨fun _ => rfl, fun _ => (congrArg Prod.fst hxy).symm⟩)
            have hnn := condEntropy_nonneg_aux ((treeLaw T).map fun xy =>
              ((none : Option Bool),
               (xy.2,
                (fun u : Fin tStar.val => heardBob strat (xy, e) ⟨u.val, lt_trans u.isLt tStar.isLt⟩,
                 fun d : Fin L => heardBob strat (xy, e) (tOf ⟨j.val + 1 + d.val, by omega⟩)))))
            simp only [↓reduceIte, distExpect_const] at hle
            linarith
          rw [hH0]; norm_num
      have h1m_le1 : (1 - ε) * termFEC ⟨j.val, hlt_sub⟩ ≤ termFEC ⟨j.val, hlt_sub⟩ := by
        nlinarith [htermFEC_nn ⟨j.val, hlt_sub⟩]
      calc (1 - ε) ^ (2 * L) * (1 - condEntropy (P.map fun xye => (U0 xye.1 xye.2, W0_e xye.1 xye.2)))
          ≤ (1 - ε) ^ (2 * L) * maskExpect ε hε0.le hε1.le (fun e => f_block (maskW0 off L r.val e)) :=
            mul_le_mul_of_nonneg_left hstep1 hpow_pos.le
        _ ≤ maskExpect ε hε0.le hε1.le (fun e => if e tStar = false then f_block e else 0) := hstep2
        _ ≤ (1 - ε) * termFEC ⟨j.val, hlt_sub⟩ := hstep3
        _ ≤ termFEC ⟨j.val, hlt_sub⟩ := h1m_le1
  -- Sum `hpointwise` over all `(r, tStar)` (distinct `tStar` across blocks `r`!) and bound by `∑ i, termFEC i ≤ ...`!
  rw [Finset.mul_sum]
  let idxOf : {p : Fin K × Fin N // p.1 ∈ goodBlocksSafe strat.schedule off L K hK ∧
      p.2 ∈ firstHalfAlice strat.schedule off L p.1.val} → Fin (NA - L) :=
    fun p => Classical.choose (hpointwise p.1.1 p.2.1 p.1.2 p.2.2)
  have hidx_inj : Function.Injective idxOf := by
    intro p1 p2 heq
    have h1 := (Classical.choose_spec (hpointwise p1.1.1 p1.2.1 p1.1.2 p1.2.2)).1
    have h2 := (Classical.choose_spec (hpointwise p2.1.1 p2.2.1 p2.1.2 p2.2.2)).1
    have ht_eq : p1.1.2 = p2.1.2 :=
      h1.symm.trans ((congrArg (fun q : Fin (NA - L) => tOf ⟨q.val, by omega⟩) heq).trans h2)
    have hr_eq : p1.1.1 = p2.1.1 := by
      by_contra hne
      have h1in := (Finset.mem_filter.mp p1.2.2).2.1
      have h2in := (Finset.mem_filter.mp p2.2.2).2.1
      rw [ht_eq] at h1in
      have hval_ne : p1.1.1.val ≠ p2.1.1.val := fun h => hne (Fin.ext h)
      unfold inFirstHalf blockStart at h1in h2in
      rcases lt_or_gt_of_ne hval_ne with hlt | hgt
      · have : p1.1.1.val + 1 ≤ p2.1.1.val := hlt; nlinarith only [h1in.1, h1in.2, h2in.1, h2in.2, this]
      · have : p2.1.1.val + 1 ≤ p1.1.1.val := hgt; nlinarith only [h1in.1, h1in.2, h2in.1, h2in.2, this]
    exact Subtype.ext (Prod.ext hr_eq ht_eq)
  have hsum_le : ∑ r ∈ goodBlocksSafe strat.schedule off L K hK,
      (1 - ε) ^ (2 * L) * ∑ tStar ∈ firstHalfAlice strat.schedule off L r.val,
        (1 - condEntropy (P.map fun xye =>
          (strat.send xye.1.1 xye.1.2 tStar
            (strat.run xye.1.1 xye.1.2 (maskW0 off L r.val xye.2) tStar.val tStar.isLt.le),
           world0BobView strat off L r.val tStar (tBobOf r) xye))) ≤
      ∑ i : Fin (NA - L), termFEC i := by
    have hrew : ∑ r ∈ goodBlocksSafe strat.schedule off L K hK,
        (1 - ε) ^ (2 * L) * ∑ tStar ∈ firstHalfAlice strat.schedule off L r.val,
          (1 - condEntropy (P.map fun xye =>
            (strat.send xye.1.1 xye.1.2 tStar
              (strat.run xye.1.1 xye.1.2 (maskW0 off L r.val xye.2) tStar.val tStar.isLt.le),
             world0BobView strat off L r.val tStar (tBobOf r) xye))) =
        ∑ p : {p : Fin K × Fin N // p.1 ∈ goodBlocksSafe strat.schedule off L K hK ∧
            p.2 ∈ firstHalfAlice strat.schedule off L p.1.val},
          (1 - ε) ^ (2 * L) * (1 - condEntropy (P.map fun xye =>
            (strat.send xye.1.1 xye.1.2 p.1.2
              (strat.run xye.1.1 xye.1.2 (maskW0 off L p.1.1.val xye.2) p.1.2.val p.1.2.isLt.le),
             world0BobView strat off L p.1.1.val p.1.2 (tBobOf p.1.1) xye))) := by
      simp_rw [Finset.mul_sum]
      trans (∑ p ∈ (goodBlocksSafe strat.schedule off L K hK).sigma
          (fun r => firstHalfAlice strat.schedule off L r.val),
        (1 - ε) ^ (2 * L) * (1 - condEntropy (P.map fun xye =>
          (strat.send xye.1.1 xye.1.2 p.2
            (strat.run xye.1.1 xye.1.2 (maskW0 off L p.1.val xye.2) p.2.val p.2.isLt.le),
           world0BobView strat off L p.1.val p.2 (tBobOf p.1) xye))))
      · rw [Finset.sum_sigma]
      refine Finset.sum_bij (fun (p : Σ _ : Fin K, Fin N) hp =>
        ⟨(p.1, p.2), (Finset.mem_sigma.mp hp).1, (Finset.mem_sigma.mp hp).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ h; cases a; cases b
        have h1 := congrArg (fun x => x.1.1) h
        have h2 := congrArg (fun x => x.1.2) h
        dsimp at h1 h2; subst h1; subst h2; rfl
      · intro b _; exact ⟨⟨b.1.1, b.1.2⟩, Finset.mem_sigma.mpr ⟨b.2.1, b.2.2⟩, rfl⟩
      · intro _ _; rfl
    rw [hrew]
    calc ∑ p : {p : Fin K × Fin N // p.1 ∈ goodBlocksSafe strat.schedule off L K hK ∧
            p.2 ∈ firstHalfAlice strat.schedule off L p.1.val}, _
        ≤ ∑ p : {p : Fin K × Fin N // p.1 ∈ goodBlocksSafe strat.schedule off L K hK ∧
            p.2 ∈ firstHalfAlice strat.schedule off L p.1.val}, termFEC (idxOf p) := by
          apply Finset.sum_le_sum; intro p _
          exact (Classical.choose_spec (hpointwise p.1.1 p.2.1 p.1.2 p.2.2)).2
      _ = ∑ i ∈ Finset.univ.image idxOf, termFEC i :=
          (Finset.sum_image (fun a _ b _ h => hidx_inj h)).symm
      _ ≤ ∑ i : Fin (NA - L), termFEC i :=
          Finset.sum_le_univ_sum_of_nonneg htermFEC_nn
  exact hsum_le.trans hfec_sum

end InfoTheory.PaperProofs.InteractiveCodingBecCapacity
