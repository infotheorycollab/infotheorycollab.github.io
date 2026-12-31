import InfoTheory.PaperProofs.FrsListRecoveryRadiusTradeoffSupport.RedundancyDualR3
import InfoTheory.PaperProofs.FrsListRecoveryRadiusTradeoffSupport.DeltaBL

/-!
# Lemma 4 (`lem:2d-lift`) and Theorem 5 Parts 1–2 (`thm:ell2-and-entropic`)

Formalizes:
1. Lemma 4 (`lem:2d-lift`): Planar `ℓ = 2` bound `C_BL(2, S') ≤ m₁` (`≤ 2` for `m₁ = 3`),
   2-term dual certificate on 2D `U` with `λ_U ≥ 1`, and Unified 2D-Lift Lemma to 3D `V`.
2. Appendix B dual certificates for `(m, d₀) ∈ {(6, 3), (7, 3), (8, 3), (8, 4)}`.
3. Theorem 5(1): Exact `C_BL(2, m) = ⌊4/3 * (m - 1)⌋` for `1 ≤ m ≤ 8` over every field `F`
   (both upper bounds and field-independent lower-bound witnesses), unconditional Theorem 3(3)
   folding bound for `(2, 3)`, and self-contained `ρ*(R, 2, 3) = Φ_{2,3}(R) = 3/4 - 9/8 * R`.
4. Theorem 5(2): Computable recursion `F2_sharp` initialized at `F2_sharp(1..8) = (0,1,2,4,5,6,8,9)`,
   kernel-verified `F2_sharp 16 = 24`, `C_BL(2, 16) ≤ 24`, and `ρ*(R, 2, 4) ≥ 7/8 - 3/2 * R`.
-/

namespace InfoTheory.PaperProofs.FrsListRecoveryRadiusTradeoff

open Finset Module

/-! ### 1. Computable Sharp `ℓ = 2` Recursion `F2_sharp` -/

/-- Bottom-up table `[F2_sharp 0, F2_sharp 1, ..., F2_sharp m]`, initialized at the proved exact
values `0, 0, 1, 2, 4, 5, 6, 8, 9` for `m = 0..8`. Structurally recursive for kernel reduction. -/
def F2SharpRow : ℕ → List ℕ
  | 0 => [0]
  | 1 => [0, 0]
  | 2 => [0, 0, 1]
  | 3 => [0, 0, 1, 2]
  | 4 => [0, 0, 1, 2, 4]
  | 5 => [0, 0, 1, 2, 4, 5]
  | 6 => [0, 0, 1, 2, 4, 5, 6]
  | 7 => [0, 0, 1, 2, 4, 5, 6, 8]
  | 8 => [0, 0, 1, 2, 4, 5, 6, 8, 9]
  | m + 9 =>
    let tbl := F2SharpRow (m + 8)
    let lookup (k : ℕ) : ℕ := tbl.getD k 0
    let parts := partitionsDesc (m + 9) (m + 8)
    let val := parts.foldl (fun acc r =>
      match r with
      | [] => acc
      | r₁ :: _ =>
        if r₁ < 2 ∨ r.length < 2 then acc
        else
          let s1 := r.foldl (fun a x => a + lookup x) 0
          let p := r.length
          let c2 := conjPart r 2
          let s2 := min (lookup p + (c2 - 1)) (2 * (p - 1))
          max acc (s1 + s2)) (m + 8)
    tbl ++ [val]

/-- Sharp `ℓ = 2` recursive upper bound `F_2^♯(m)` from Theorem 5(2). -/
def F2_sharp (m : ℕ) : ℕ :=
  (F2SharpRow m).getD m 0

set_option maxRecDepth 200000 in
theorem F2_sharp_9 : F2_sharp 9 = 12 := by decide
set_option maxRecDepth 200000 in
theorem F2_sharp_10 : F2_sharp 10 = 13 := by decide
set_option maxRecDepth 200000 in
theorem F2_sharp_11 : F2_sharp 11 = 15 := by decide
set_option maxRecDepth 200000 in
theorem F2_sharp_12 : F2_sharp 12 = 17 := by decide
set_option maxRecDepth 200000 in
theorem F2_sharp_13 : F2_sharp 13 = 19 := by decide
set_option maxRecDepth 200000 in
theorem F2_sharp_14 : F2_sharp 14 = 21 := by decide
set_option maxRecDepth 200000 in
theorem F2_sharp_15 : F2_sharp 15 = 22 := by decide
set_option maxRecDepth 200000 in
theorem F2_sharp_16 : F2_sharp 16 = 24 := by decide

noncomputable section

/-! ### 2. Structural Properties of `F2_sharp` -/

lemma F2SharpRow_length (m : ℕ) : (F2SharpRow m).length = m + 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    match m with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
    | k + 8 =>
      simp only [F2SharpRow, List.length_append, List.length_singleton]
      rw [ih]

lemma F2SharpRow_getD_le (m k : ℕ) (hk : k ≤ m) :
    (F2SharpRow m).getD k 0 = F2_sharp k := by
  induction m with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | succ m ih =>
    by_cases hkm : k ≤ m
    · match m with
      | 0 => interval_cases k; rfl
      | 1 => interval_cases k <;> rfl
      | 2 => interval_cases k <;> rfl
      | 3 => interval_cases k <;> rfl
      | 4 => interval_cases k <;> rfl
      | 5 => interval_cases k <;> rfl
      | 6 => interval_cases k <;> rfl
      | 7 => interval_cases k <;> rfl
      | n + 8 =>
        dsimp only [F2SharpRow]
        rw [getD_append_left_eq _ _ _ (by rw [F2SharpRow_length]; omega)]
        exact ih hkm
    · have hkeq : k = m + 1 := by omega
      subst hkeq; rfl

lemma F2_sharp_ge_sub_one (m : ℕ) : m - 1 ≤ F2_sharp m := by
  match m with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => decide
  | k + 9 =>
    have hfold : ∀ (L : List (List ℕ)) (init : ℕ),
        init ≤ L.foldl (fun acc r =>
          match r with
          | [] => acc
          | r₁ :: _ =>
            if r₁ < 2 ∨ r.length < 2 then acc
            else
              let s1 := r.foldl (fun a x => a + (F2SharpRow (k + 8)).getD x 0) 0
              let p := r.length
              let c2 := conjPart r 2
              let s2 := min ((F2SharpRow (k + 8)).getD p 0 + (c2 - 1)) (2 * (p - 1))
              max acc (s1 + s2)) init := by
      intro L
      induction L with
      | nil => intro init; exact le_rfl
      | cons r rs ihr =>
        intro init
        dsimp only [List.foldl]
        refine le_trans ?_ (ihr _)
        cases r with
        | nil => exact le_rfl
        | cons r₁ rt =>
          dsimp only
          split_ifs
          · exact le_rfl
          · exact le_max_left _ _
    unfold F2_sharp
    dsimp only [F2SharpRow]
    have hlen : (F2SharpRow (k + 8)).length = k + 9 := F2SharpRow_length (k + 8)
    have hget := getD_append_right_eq (F2SharpRow (k + 8))
      ((partitionsDesc (k + 9) (k + 8)).foldl (fun acc r =>
        match r with
        | [] => acc
        | r₁ :: _ =>
          if r₁ < 2 ∨ r.length < 2 then acc
          else
            let s1 := r.foldl (fun a x => a + (F2SharpRow (k + 8)).getD x 0) 0
            let p := r.length
            let c2 := conjPart r 2
            let s2 := min ((F2SharpRow (k + 8)).getD p 0 + (c2 - 1)) (2 * (p - 1))
            max acc (s1 + s2)) (k + 8)) 0
    rw [hlen] at hget
    rw [hget]
    exact hfold _ (k + 8)

lemma F2_sharp_ge_partition (m : ℕ) (hm : 9 ≤ m) (r : List ℕ)
    (hr_sorted : r.Pairwise (· ≥ ·))
    (hr_pos : ∀ x ∈ r, 0 < x)
    (hr_sum : r.sum = m)
    (hr_len : 2 ≤ r.length)
    (hr_max : ∃ x ∈ r, 2 ≤ x) :
    (r.map F2_sharp).sum +
      min (F2_sharp r.length + (conjPart r 2 - 1)) (2 * (r.length - 1)) ≤ F2_sharp m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 9 := ⟨m - 9, by omega⟩
  have hr_le : ∀ x ∈ r, x ≤ k + 8 := by
    intro x hx
    have hle_sum : x ≤ r.sum := List.le_sum_of_mem hx
    -- since r.length ≥ 2 and all elements are > 0, there is another element ≥ 1
    cases r with
    | nil => simp at hx
    | cons a t =>
      cases t with
      | nil => simp at hr_len
      | cons b t' =>
        have ha : 0 < a := hr_pos a (by simp)
        have hb : 0 < b := hr_pos b (by simp)
        rcases List.mem_cons.mp hx with rfl | hx'
        · simp only [List.sum_cons] at hr_sum; omega
        · have hle_tail : x ≤ (b :: t').sum := List.le_sum_of_mem hx'
          simp only [List.sum_cons] at hr_sum hle_tail ⊢; omega
  have hr_mem : r ∈ partitionsDesc (k + 9) (k + 8) :=
    mem_partitionsDesc_of_sorted_sum r (k + 9) (k + 8) hr_sum (fun x hx => hr_pos x hx) hr_le hr_sorted
  have hr_head : ∃ r₁ rt, r = r₁ :: rt ∧ 2 ≤ r₁ := by
    cases r with
    | nil => simp at hr_len
    | cons r₁ rt =>
      refine ⟨r₁, rt, rfl, ?_⟩
      rcases hr_max with ⟨x, hx, hx2⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hx2
      · exact le_trans hx2 ((List.pairwise_cons.mp hr_sorted).1 x hx')
  rcases hr_head with ⟨r₁, rt, hr_eq, hr₁2⟩
  let step : ℕ → List ℕ → ℕ := fun acc r' =>
    match r' with
    | [] => acc
    | r₁' :: _ =>
      if r₁' < 2 ∨ r'.length < 2 then acc
      else
        let s1 := r'.foldl (fun a x => a + (F2SharpRow (k + 8)).getD x 0) 0
        let p := r'.length
        let c2 := conjPart r' 2
        let s2 := min ((F2SharpRow (k + 8)).getD p 0 + (c2 - 1)) (2 * (p - 1))
        max acc (s1 + s2)
  have hstep_mono : ∀ (a b : ℕ) (r' : List ℕ), a ≤ b → step a r' ≤ step b r' := by
    intro a b r' hab
    dsimp only [step]
    cases r' with
    | nil => exact hab
    | cons a' t' =>
      dsimp only
      split_ifs
      · exact hab
      · exact max_le_max_right _ hab
  have hfold_mono : ∀ (L : List (List ℕ)) (a b : ℕ), a ≤ b →
      L.foldl step a ≤ L.foldl step b := by
    intro L
    induction L with
    | nil => intro a b hab; exact hab
    | cons x xs ih =>
      intro a b hab
      exact ih _ _ (hstep_mono a b x hab)
  have hfold_ge_step : ∀ (L : List (List ℕ)) (init : ℕ) (r' : List ℕ), r' ∈ L →
      step 0 r' ≤ L.foldl step init := by
    intro L
    induction L with
    | nil => intro _ _ h; simp at h
    | cons x xs ih =>
      intro init r' hr'
      dsimp only [List.foldl]
      rcases List.mem_cons.mp hr' with rfl | hr'
      · have h1 : step 0 r' ≤ step init r' := hstep_mono 0 init r' (Nat.zero_le _)
        have h2 : ∀ (M : List (List ℕ)) (z : ℕ), z ≤ M.foldl step z := by
          intro M
          induction M with
          | nil => intro z; exact le_rfl
          | cons y ys ihy =>
            intro z
            dsimp only [List.foldl]
            refine le_trans ?_ (ihy _)
            dsimp only [step]
            cases y with
            | nil => exact le_rfl
            | cons y₁ yt => dsimp only; split_ifs <;> [exact le_rfl; exact le_max_left _ _]
        exact le_trans h1 (h2 xs _)
      · exact ih _ r' hr'
  have hget : F2_sharp (k + 9) = (partitionsDesc (k + 9) (k + 8)).foldl step (k + 8) := by
    unfold F2_sharp
    dsimp only [F2SharpRow]
    have hlen : (F2SharpRow (k + 8)).length = k + 9 := F2SharpRow_length (k + 8)
    rw [← hlen]
    exact getD_append_right_eq _ _ _
  rw [hget]
  refine le_trans ?_ (hfold_ge_step _ (k + 8) r hr_mem)
  have hcond : ¬ (r₁ < 2 ∨ (r₁ :: rt).length < 2) := by
    rw [← hr_eq]; omega
  have hstep_r : step 0 r =
      r.foldl (fun a x => a + (F2SharpRow (k + 8)).getD x 0) 0 +
      min ((F2SharpRow (k + 8)).getD r.length 0 + (conjPart r 2 - 1)) (2 * (r.length - 1)) := by
    conv_lhs => rw [hr_eq]
    dsimp only [step]
    rw [if_neg hcond, Nat.zero_max, ← hr_eq]
  rw [hstep_r]
  have hs1 : r.foldl (fun a x => a + (F2SharpRow (k + 8)).getD x 0) 0 = (r.map F2_sharp).sum := by
    rw [foldl_add_eq_sum]
    rw [Nat.zero_add]
    congr 1
    refine List.map_congr_left fun x hx => ?_
    exact F2SharpRow_getD_le (k + 8) x (hr_le x hx)
  have hp_le : r.length ≤ k + 8 := by
    have hsum_gt : r.length + 1 ≤ r.sum := by
      rw [hr_eq]
      simp only [List.length_cons, List.sum_cons]
      have ht_le : rt.length ≤ rt.sum := by
        have hpos_t : ∀ x ∈ rt, 1 ≤ x := fun x hx => hr_pos x (by rw [hr_eq]; simp [hx])
        clear hr_sum hr_le hr_mem hr_eq hr₁2 hcond hstep_r hs1 hget hr_sorted hr_pos hr_len hr_max
        induction rt with
        | nil => simp
        | cons a t iht =>
          simp only [List.length_cons, List.sum_cons]
          have ha := hpos_t a (by simp)
          have ht := iht (fun x hx => hpos_t x (by simp [hx]))
          omega
      omega
    omega
  rw [hs1, F2SharpRow_getD_le (k + 8) r.length hp_le]

/-! ### 3. General Helper Lemmas for `Δ_2` and Dual Certificate Lifting -/

section Helpers

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

lemma sub_mem_of_mkQ_eq {K : Submodule F V} {a b : V} (h : K.mkQ a = K.mkQ b) : a - b ∈ K :=
  (Submodule.ker_mkQ K) ▸ LinearMap.mem_ker.mpr (by rw [map_sub, h, sub_self])

lemma mkQ_eq_of_sub_mem {K : Submodule F V} {a b : V} (h : a - b ∈ K) : K.mkQ a = K.mkQ b :=
  sub_eq_zero.mp (by rw [← map_sub]; exact LinearMap.mem_ker.mp ((Submodule.ker_mkQ K).symm ▸ h))

lemma mem_of_mkQ_eq_zero {K : Submodule F V} {a : V} (h : K.mkQ a = 0) : a ∈ K :=
  (Submodule.ker_mkQ K) ▸ LinearMap.mem_ker.mpr h

lemma mkQ_eq_zero_of_mem {K : Submodule F V} {a : V} (h : a ∈ K) : K.mkQ a = 0 :=
  LinearMap.mem_ker.mp ((Submodule.ker_mkQ K).symm ▸ h)

lemma finrank_span_singleton_le_one [FiniteDimensional F V] (v : V) :
    finrank F (Submodule.span F {v}) ≤ 1 := by
  by_cases hv : v = 0
  · subst hv; rw [Submodule.span_singleton_eq_bot.mpr rfl, finrank_bot]; omega
  · rw [finrank_span_singleton hv]

/-- If `K₁ ⊓ K₂ = ⊥`, then `Δ_2(S mod K₁) + Δ_2(S mod K₂) ≤ |S|`. -/
lemma deltaEll_two_add_le_card_of_disjoint (S : Finset V) {K₁ K₂ : Submodule F V}
    (hdisj : K₁ ⊓ K₂ = ⊥) :
    deltaEll 2 S K₁ + deltaEll 2 S K₂ ≤ S.card := by
  classical
  have h1 : ∀ T₁ ⊆ S.image K₁.mkQ, T₁.card ≤ 2 →
      ∀ T₂ ⊆ S.image K₂.mkQ, T₂.card ≤ 2 →
      (∑ q ∈ T₁, (fiberCard S K₁ q - 1)) + (∑ q ∈ T₂, (fiberCard S K₂ q - 1)) ≤ S.card := by
    intro T₁ hT₁ hT₁c T₂ hT₂ hT₂c
    let A₁ := S.filter (fun p => K₁.mkQ p ∈ T₁)
    let A₂ := S.filter (fun p => K₂.mkQ p ∈ T₂)
    have hsum1 : ∑ q ∈ T₁, (fiberCard S K₁ q - 1) + T₁.card = A₁.card := by
      have hpos : ∀ q ∈ T₁, 1 ≤ fiberCard S K₁ q := by
        intro q hq
        rcases Finset.mem_image.mp (hT₁ hq) with ⟨p, hp, rfl⟩
        exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
      have h1' : ∑ q ∈ T₁, (fiberCard S K₁ q - 1) + ∑ _q ∈ T₁, 1 =
          ∑ q ∈ T₁, fiberCard S K₁ q := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q hq => Nat.sub_add_cancel (hpos q hq)
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at h1'
      rw [h1']
      have hbi : A₁ = T₁.biUnion (fun q => S.filter (fun p => K₁.mkQ p = q)) := by
        ext p; simp only [A₁, Finset.mem_filter, Finset.mem_biUnion]
        exact ⟨fun ⟨hp, hq⟩ => ⟨K₁.mkQ p, hq, hp, rfl⟩, fun ⟨q, hq, hp, heq⟩ => ⟨hp, heq ▸ hq⟩⟩
      rw [hbi, Finset.card_biUnion]
      · rfl
      · intro q₁ _ q₂ _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro p hp1 hp2
        exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
    have hsum2 : ∑ q ∈ T₂, (fiberCard S K₂ q - 1) + T₂.card = A₂.card := by
      have hpos : ∀ q ∈ T₂, 1 ≤ fiberCard S K₂ q := by
        intro q hq
        rcases Finset.mem_image.mp (hT₂ hq) with ⟨p, hp, rfl⟩
        exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
      have h2' : ∑ q ∈ T₂, (fiberCard S K₂ q - 1) + ∑ _q ∈ T₂, 1 =
          ∑ q ∈ T₂, fiberCard S K₂ q := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q hq => Nat.sub_add_cancel (hpos q hq)
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at h2'
      rw [h2']
      have hbi : A₂ = T₂.biUnion (fun q => S.filter (fun p => K₂.mkQ p = q)) := by
        ext p; simp only [A₂, Finset.mem_filter, Finset.mem_biUnion]
        exact ⟨fun ⟨hp, hq⟩ => ⟨K₂.mkQ p, hq, hp, rfl⟩, fun ⟨q, hq, hp, heq⟩ => ⟨hp, heq ▸ hq⟩⟩
      rw [hbi, Finset.card_biUnion]
      · rfl
      · intro q₁ _ q₂ _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro p hp1 hp2
        exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
    have hinter : (A₁ ∩ A₂).card ≤ T₁.card * T₂.card := by
      have hinj : Set.InjOn (fun p : V => (K₁.mkQ p, K₂.mkQ p)) (↑(A₁ ∩ A₂) : Set V) := by
        intro p _ p' _ hpp'
        have h1eq : K₁.mkQ (p - p') = 0 := by rw [map_sub, sub_eq_zero]; exact (Prod.mk.inj hpp').1
        have h2eq : K₂.mkQ (p - p') = 0 := by rw [map_sub, sub_eq_zero]; exact (Prod.mk.inj hpp').2
        have hmem : p - p' ∈ K₁ ⊓ K₂ :=
          ⟨mem_of_mkQ_eq_zero h1eq, mem_of_mkQ_eq_zero h2eq⟩
        rw [hdisj, Submodule.mem_bot] at hmem
        exact sub_eq_zero.mp hmem
      have hsub : (A₁ ∩ A₂).image (fun p => (K₁.mkQ p, K₂.mkQ p)) ⊆ T₁ ×ˢ T₂ := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
        rw [Finset.mem_inter] at hp
        exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hp.1).2, (Finset.mem_filter.mp hp.2).2⟩
      calc (A₁ ∩ A₂).card = ((A₁ ∩ A₂).image (fun p => (K₁.mkQ p, K₂.mkQ p))).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (T₁ ×ˢ T₂).card := Finset.card_le_card hsub
        _ = T₁.card * T₂.card := Finset.card_product T₁ T₂
    have hunion : (A₁ ∪ A₂).card ≤ S.card :=
      Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ S) (Finset.filter_subset _ S))
    have hcard_add : A₁.card + A₂.card = (A₁ ∪ A₂).card + (A₁ ∩ A₂).card :=
      (Finset.card_union_add_card_inter A₁ A₂).symm
    have hmul : T₁.card * T₂.card ≤ T₁.card + T₂.card := by
      interval_cases T₁.card <;> interval_cases T₂.card <;> omega
    omega
  -- Now extract attaining T₁, T₂ for deltaEll 2 S K₁ and deltaEll 2 S K₂
  have hex : ∀ K : Submodule F V,
      ∃ T ⊆ S.image K.mkQ, T.card ≤ 2 ∧ deltaEll 2 S K = ∑ q ∈ T, (fiberCard S K q - 1) := by
    intro K
    let P := (S.image K.mkQ).powerset.filter (fun T => T.card ≤ 2)
    have hPne : P.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp⟩⟩
    obtain ⟨T, hTP, hTmax⟩ := Finset.exists_max_image P (fun T => ∑ q ∈ T, (fiberCard S K q - 1)) hPne
    have hTsub : T ⊆ S.image K.mkQ := Finset.mem_powerset.mp (Finset.mem_filter.mp hTP).1
    have hTcard : T.card ≤ 2 := (Finset.mem_filter.mp hTP).2
    refine ⟨T, hTsub, hTcard, le_antisymm ?_ (le_deltaEll_of_subset T hTsub hTcard)⟩
    rw [deltaEll_le_iff]
    intro T' hT'sub hT'card
    exact hTmax T' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hT'sub, hT'card⟩)
  obtain ⟨T₁, hT₁s, hT₁c, hT₁e⟩ := hex K₁
  obtain ⟨T₂, hT₂s, hT₂c, hT₂e⟩ := hex K₂
  rw [hT₁e, hT₂e]
  exact h1 T₁ hT₁s hT₁c T₂ hT₂s hT₂c

/-- Adding a single point `q` to `S'` increases `Δ_ℓ(· mod K)` by at most `1`. -/
lemma deltaEll_insert_le (ℓ : ℕ) (S' : Finset V) (q : V) (K : Submodule F V) :
    letI := Classical.decEq V
    deltaEll ℓ (insert q S') K ≤ deltaEll ℓ S' K + 1 := by
  classical
  by_cases hqS : q ∈ S'
  · rw [Finset.insert_eq_of_mem hqS]; omega
  rw [deltaEll_le_iff]
  intro T hTsub hTcard
  let T' := T.filter (fun c => c ∈ S'.image K.mkQ)
  have hT'sub : T' ⊆ S'.image K.mkQ := fun c hc => (Finset.mem_filter.mp hc).2
  have hT'card : T'.card ≤ ℓ := le_trans (Finset.card_filter_le _ _) hTcard
  have hfib_ne : ∀ c, c ≠ K.mkQ q → fiberCard (insert q S') K c = fiberCard S' K c := by
    intro c hc
    unfold fiberCard
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hp, hpc⟩
      · exact absurd hpc.symm hc
      · exact ⟨hp, hpc⟩
    · rintro ⟨hp, hpc⟩
      exact ⟨Or.inr hp, hpc⟩
  have hfib_eq : fiberCard (insert q S') K (K.mkQ q) = fiberCard S' K (K.mkQ q) + 1 := by
    unfold fiberCard
    have : (insert q S').filter (fun p => K.mkQ p = K.mkQ q) =
        insert q (S'.filter (fun p => K.mkQ p = K.mkQ q)) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_insert]
      exact ⟨fun ⟨h, hq⟩ => h.imp id (fun hp => ⟨hp, hq⟩),
             fun h => h.elim (fun hpq => hpq ▸ ⟨Or.inl rfl, rfl⟩) (fun ⟨hp, hq⟩ => ⟨Or.inr hp, hq⟩)⟩
    rw [this, Finset.card_insert_of_notMem]
    intro hm; exact hqS (Finset.mem_filter.mp hm).1
  have hsum_le : ∑ c ∈ T, (fiberCard (insert q S') K c - 1) ≤
      ∑ c ∈ T', (fiberCard S' K c - 1) + 1 := by
    by_cases hmem : K.mkQ q ∈ T
    · rw [← Finset.add_sum_erase _ _ hmem]
      by_cases hmem' : K.mkQ q ∈ T'
      · rw [← Finset.add_sum_erase _ _ hmem']
        have herase : ∀ c ∈ T.erase (K.mkQ q), c ∈ T'.erase (K.mkQ q) := by
          intro c hc
          have hcT := Finset.mem_of_mem_erase hc
          have hcne := Finset.ne_of_mem_erase hc
          refine Finset.mem_erase.mpr ⟨hcne, Finset.mem_filter.mpr ⟨hcT, ?_⟩⟩
          rcases Finset.mem_image.mp (hTsub hcT) with ⟨p, hp, rfl⟩
          rcases Finset.mem_insert.mp hp with rfl | hp'
          · exact absurd rfl hcne
          · exact Finset.mem_image.mpr ⟨p, hp', rfl⟩
        have hsub_er : T.erase (K.mkQ q) ⊆ T'.erase (K.mkQ q) := herase
        have hsum_er : ∑ c ∈ T.erase (K.mkQ q), (fiberCard (insert q S') K c - 1) ≤
            ∑ c ∈ T'.erase (K.mkQ q), (fiberCard S' K c - 1) := by
          calc ∑ c ∈ T.erase (K.mkQ q), (fiberCard (insert q S') K c - 1)
              = ∑ c ∈ T.erase (K.mkQ q), (fiberCard S' K c - 1) := by
                refine Finset.sum_congr rfl fun c hc => ?_
                rw [hfib_ne c (Finset.ne_of_mem_erase hc)]
            _ ≤ ∑ c ∈ T'.erase (K.mkQ q), (fiberCard S' K c - 1) :=
                Finset.sum_le_sum_of_subset hsub_er
        rw [hfib_eq]
        omega
      · have hfib0 : fiberCard S' K (K.mkQ q) = 0 := by
          unfold fiberCard
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro p hp hpc
          exact hmem' (Finset.mem_filter.mpr ⟨hmem, Finset.mem_image.mpr ⟨p, hp, hpc⟩⟩)
        have hsub_er : T.erase (K.mkQ q) ⊆ T' := by
          intro c hc
          have hcT := Finset.mem_of_mem_erase hc
          have hcne := Finset.ne_of_mem_erase hc
          refine Finset.mem_filter.mpr ⟨hcT, ?_⟩
          rcases Finset.mem_image.mp (hTsub hcT) with ⟨p, hp, rfl⟩
          rcases Finset.mem_insert.mp hp with rfl | hp'
          · exact absurd rfl hcne
          · exact Finset.mem_image.mpr ⟨p, hp', rfl⟩
        have hsum_er : ∑ c ∈ T.erase (K.mkQ q), (fiberCard (insert q S') K c - 1) ≤
            ∑ c ∈ T', (fiberCard S' K c - 1) := by
          calc ∑ c ∈ T.erase (K.mkQ q), (fiberCard (insert q S') K c - 1)
              = ∑ c ∈ T.erase (K.mkQ q), (fiberCard S' K c - 1) := by
                refine Finset.sum_congr rfl fun c hc => ?_
                rw [hfib_ne c (Finset.ne_of_mem_erase hc)]
            _ ≤ ∑ c ∈ T', (fiberCard S' K c - 1) := Finset.sum_le_sum_of_subset hsub_er
        rw [hfib_eq, hfib0]
        omega
    · have hsub_T : T ⊆ T' := by
        intro c hc
        have hcne : c ≠ K.mkQ q := fun heq => hmem (heq ▸ hc)
        refine Finset.mem_filter.mpr ⟨hc, ?_⟩
        rcases Finset.mem_image.mp (hTsub hc) with ⟨p, hp, rfl⟩
        rcases Finset.mem_insert.mp hp with rfl | hp'
        · exact absurd rfl hcne
        · exact Finset.mem_image.mpr ⟨p, hp', rfl⟩
      have hsum_T : ∑ c ∈ T, (fiberCard (insert q S') K c - 1) ≤
          ∑ c ∈ T', (fiberCard S' K c - 1) := by
        calc ∑ c ∈ T, (fiberCard (insert q S') K c - 1)
            = ∑ c ∈ T, (fiberCard S' K c - 1) := by
              refine Finset.sum_congr rfl fun c hc => ?_
              rw [hfib_ne c (fun heq => hmem (heq ▸ hc))]
          _ ≤ ∑ c ∈ T', (fiberCard S' K c - 1) := Finset.sum_le_sum_of_subset hsub_T
      omega
  exact le_trans hsum_le (Nat.add_le_add_right (le_deltaEll_of_subset T' hT'sub hT'card) 1)

/-- If `S' ⊆ x₀ + U` and `q ∉ x₀ + U` and `K ≤ U`, then `Δ_ℓ(insert q S' mod K) = Δ_ℓ(S' mod K)`. -/
lemma deltaEll_insert_eq_of_le (ℓ : ℕ) (S' : Finset V) (x₀ q : V) {U K : Submodule F V}
    (hS' : ∀ p ∈ S', p - x₀ ∈ U) (hq : q - x₀ ∉ U) (hKU : K ≤ U) :
    letI := Classical.decEq V
    deltaEll ℓ (insert q S') K = deltaEll ℓ S' K := by
  classical
  have hqS : q ∉ S' := fun h => hq (hS' q h)
  have hq_not_im : K.mkQ q ∉ S'.image K.mkQ := by
    intro hm
    rcases Finset.mem_image.mp hm with ⟨p, hp, hpeq⟩
    have hdiff : q - p ∈ K := sub_mem_of_mkQ_eq hpeq.symm
    have : q - x₀ = (q - p) + (p - x₀) := by abel
    rw [this] at hq
    exact hq (U.add_mem (hKU hdiff) (hS' p hp))
  have hfib_ne : ∀ c, c ≠ K.mkQ q → fiberCard (insert q S') K c = fiberCard S' K c := by
    intro c hc
    unfold fiberCard
    congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_insert]
    exact ⟨fun ⟨h, hpc⟩ => ⟨h.resolve_left (fun hpq => hc (hpq ▸ hpc).symm), hpc⟩,
           fun ⟨hp, hpc⟩ => ⟨Or.inr hp, hpc⟩⟩
  have hfib_q : fiberCard (insert q S') K (K.mkQ q) = 1 := by
    unfold fiberCard
    have : (insert q S').filter (fun p => K.mkQ p = K.mkQ q) = {q} := by
      ext p; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | hp, hpc⟩
        · rfl
        · exfalso; exact hq_not_im (Finset.mem_image.mpr ⟨p, hp, hpc⟩)
      · rintro rfl; exact ⟨Or.inl rfl, rfl⟩
    rw [this, Finset.card_singleton]
  apply le_antisymm
  · rw [deltaEll_le_iff]
    intro T hTsub hTcard
    let T' := T.erase (K.mkQ q)
    have hT'sub : T' ⊆ S'.image K.mkQ := by
      intro c hc
      have hcT := Finset.mem_of_mem_erase hc
      have hcne := Finset.ne_of_mem_erase hc
      rcases Finset.mem_image.mp (hTsub hcT) with ⟨p, hp, rfl⟩
      rcases Finset.mem_insert.mp hp with rfl | hp'
      · exact absurd rfl hcne
      · exact Finset.mem_image.mpr ⟨p, hp', rfl⟩
    have hT'card : T'.card ≤ ℓ := le_trans (Finset.card_erase_le) hTcard
    have hsum : ∑ c ∈ T, (fiberCard (insert q S') K c - 1) = ∑ c ∈ T', (fiberCard S' K c - 1) := by
      by_cases hmem : K.mkQ q ∈ T
      · rw [← Finset.add_sum_erase _ _ hmem, hfib_q, Nat.sub_self, zero_add]
        refine Finset.sum_congr rfl fun c hc => ?_
        rw [hfib_ne c (Finset.ne_of_mem_erase hc)]
      · have hT'eq : T' = T := Finset.erase_eq_of_notMem hmem
        rw [hT'eq]
        refine Finset.sum_congr rfl fun c hc => ?_
        rw [hfib_ne c (fun heq => hmem (heq ▸ hc))]
    rw [hsum]
    exact le_deltaEll_of_subset T' hT'sub hT'card
  · rw [deltaEll_le_iff]
    intro T hTsub hTcard
    have hTsub' : T ⊆ (insert q S').image K.mkQ :=
      hTsub.trans (Finset.image_subset_image (Finset.subset_insert q S'))
    have hsum : ∑ c ∈ T, (fiberCard S' K c - 1) = ∑ c ∈ T, (fiberCard (insert q S') K c - 1) := by
      refine Finset.sum_congr rfl fun c hc => ?_
      rw [hfib_ne c (fun heq => hq_not_im (heq ▸ hTsub hc))]
    rw [hsum]
    exact le_deltaEll_of_subset T hTsub' hTcard

/-- If `S' ⊆ x₀ + U`, then `Δ_ℓ(S' mod K) = Δ_ℓ(S' mod (K ⊓ U))`. -/
lemma deltaEll_eq_inf_of_subset_coset (ℓ : ℕ) (S' : Finset V) (x₀ : V) (U K : Submodule F V)
    (hS' : ∀ p ∈ S', p - x₀ ∈ U) :
    deltaEll ℓ S' K = deltaEll ℓ S' (K ⊓ U) := by
  classical
  -- Map (V ⧸ (K ⊓ U)) → (V ⧸ K) is injective on S'.image (K ⊓ U).mkQ
  let φ : (V ⧸ (K ⊓ U)) →ₗ[F] (V ⧸ K) :=
    Submodule.mapQ (K ⊓ U) K LinearMap.id (by simp)
  have hφ_mk : ∀ v : V, φ ((K ⊓ U).mkQ v) = K.mkQ v := fun _ => rfl
  have hφ_inj : Set.InjOn φ (S'.image (K ⊓ U).mkQ : Set (V ⧸ (K ⊓ U))) := by
    intro c₁ hc₁ c₂ hc₂ heq
    rcases Finset.mem_image.mp hc₁ with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_image.mp hc₂ with ⟨p₂, hp₂, rfl⟩
    rw [hφ_mk, hφ_mk] at heq
    have hK : p₁ - p₂ ∈ K := sub_mem_of_mkQ_eq heq
    have hU : p₁ - p₂ ∈ U := by
      have : p₁ - p₂ = (p₁ - x₀) - (p₂ - x₀) := by abel
      rw [this]; exact U.sub_mem (hS' p₁ hp₁) (hS' p₂ hp₂)
    exact sub_eq_zero.mp (by rw [← map_sub]; exact (Submodule.Quotient.mk_eq_zero (K ⊓ U)).mpr ⟨hK, hU⟩)
  have hfib : ∀ c ∈ S'.image (K ⊓ U).mkQ, fiberCard S' K (φ c) = fiberCard S' (K ⊓ U) c := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨p₀, hp₀, rfl⟩
    unfold fiberCard
    congr 1; ext p
    simp only [Finset.mem_filter, hφ_mk]
    constructor
    · rintro ⟨hp, heq⟩
      refine ⟨hp, ?_⟩
      have hK : p - p₀ ∈ K := sub_mem_of_mkQ_eq heq
      have hU : p - p₀ ∈ U := by
        have : p - p₀ = (p - x₀) - (p₀ - x₀) := by abel
        rw [this]; exact U.sub_mem (hS' p hp) (hS' p₀ hp₀)
      exact sub_eq_zero.mp (by rw [← map_sub]; exact (Submodule.Quotient.mk_eq_zero (K ⊓ U)).mpr ⟨hK, hU⟩)
    · rintro ⟨hp, heq⟩
      exact ⟨hp, by rw [← hφ_mk p, ← hφ_mk p₀, heq]⟩
  apply le_antisymm
  · rw [deltaEll_le_iff]
    intro T hTsub hTcard
    -- Preimage T' in S'.image (K ⊓ U).mkQ
    let T' := (S'.image (K ⊓ U).mkQ).filter (fun c => φ c ∈ T)
    have hT'sub : T' ⊆ S'.image (K ⊓ U).mkQ := Finset.filter_subset _ _
    have hT'im : T'.image φ = T := by
      ext y
      simp only [Finset.mem_image, T', Finset.mem_filter]
      constructor
      · rintro ⟨c, ⟨_, hcT⟩, rfl⟩; exact hcT
      · intro hy
        rcases Finset.mem_image.mp (hTsub hy) with ⟨p, hp, rfl⟩
        exact ⟨(K ⊓ U).mkQ p, ⟨⟨p, hp, rfl⟩, hy⟩, rfl⟩
    have hT'card : T'.card ≤ ℓ := by
      rw [← Finset.card_image_of_injOn (hφ_inj.mono hT'sub), hT'im]
      exact hTcard
    have hsum : ∑ y ∈ T, (fiberCard S' K y - 1) = ∑ c ∈ T', (fiberCard S' (K ⊓ U) c - 1) := by
      rw [← hT'im, Finset.sum_image (hφ_inj.mono hT'sub)]
      refine Finset.sum_congr rfl fun c hc => by rw [hfib c (hT'sub hc)]
    rw [hsum]
    exact le_deltaEll_of_subset T' hT'sub hT'card
  · rw [deltaEll_le_iff]
    intro T' hT'sub hT'card
    let T := T'.image φ
    have hTsub : T ⊆ S'.image K.mkQ := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨c, hc, rfl⟩
      rcases Finset.mem_image.mp (hT'sub hc) with ⟨p, hp, rfl⟩
      exact Finset.mem_image.mpr ⟨p, hp, rfl⟩
    have hTcard : T.card ≤ ℓ := le_trans Finset.card_image_le hT'card
    have hsum : ∑ c ∈ T', (fiberCard S' (K ⊓ U) c - 1) = ∑ y ∈ T, (fiberCard S' K y - 1) := by
      rw [Finset.sum_image (hφ_inj.mono hT'sub)]
      refine Finset.sum_congr rfl fun c hc => by rw [hfib c (hT'sub hc)]
    rw [hsum]
    exact le_deltaEll_of_subset T hTsub hTcard

/-- Pulling a subset `S' ⊆ x₀ + W` back into `W` via `p ↦ ⟨p - x₀, _⟩` preserves `Δ_ℓ` under
`K ↦ K.comap W.subtype`. -/
lemma deltaEll_pullback_subspace {ℓ : ℕ} {S' : Finset V} {x₀ : V} {W K : Submodule F V}
    (hS' : ∀ p ∈ S', p - x₀ ∈ W) :
    letI := Classical.decEq V
    deltaEll ℓ S' K =
      deltaEll ℓ (S'.attach.image fun p => (⟨p.val - x₀, hS' p.val p.property⟩ : W)) (K.comap W.subtype) := by
  classical
  let S_W : Finset W := S'.attach.image fun p => ⟨p.val - x₀, hS' p.val p.property⟩
  let K_W : Submodule F W := K.comap W.subtype
  change deltaEll ℓ S' K = deltaEll ℓ S_W K_W
  rw [← deltaEll_translate ℓ S' K (-x₀)]
  let S'_tr := S'.image (· + -x₀)
  let ψ : (W ⧸ K_W) →ₗ[F] (V ⧸ K) := Submodule.mapQ K_W K W.subtype (fun _ h => h)
  have hψ_mk : ∀ w : W, ψ (K_W.mkQ w) = K.mkQ w.val := fun _ => rfl
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]; intro c hc
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective K_W c
    have hw : w.val ∈ K := mem_of_mkQ_eq_zero hc
    exact mkQ_eq_zero_of_mem (show w ∈ K_W from hw)
  have him_eq : S'_tr.image K.mkQ = (S_W.image K_W.mkQ).image ψ := by
    ext y; constructor
    · intro hy
      rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨p, hp, rfl⟩
      refine Finset.mem_image.mpr ⟨K_W.mkQ ⟨p - x₀, hS' p hp⟩,
        Finset.mem_image_of_mem _ (Finset.mem_image.mpr ⟨⟨p, hp⟩, Finset.mem_attach _ _, rfl⟩), ?_⟩
      change K.mkQ (p - x₀) = K.mkQ (p + -x₀)
      rw [sub_eq_add_neg]
    · intro hy
      rcases Finset.mem_image.mp hy with ⟨c, hc, rfl⟩
      rcases Finset.mem_image.mp hc with ⟨w, hw, rfl⟩
      rcases Finset.mem_image.mp hw with ⟨⟨p, hp⟩, _, rfl⟩
      refine Finset.mem_image.mpr ⟨p + -x₀, Finset.mem_image_of_mem _ hp, ?_⟩
      change K.mkQ (p + -x₀) = K.mkQ (p - x₀)
      rw [sub_eq_add_neg]
  have hfib_eq : ∀ c : W ⧸ K_W, fiberCard S'_tr K (ψ c) = fiberCard S_W K_W c := by
    intro c; unfold fiberCard
    have hbij : (S_W.filter (fun w => K_W.mkQ w = c)).image W.subtype =
        S'_tr.filter (fun v => K.mkQ v = ψ c) := by
      ext v; constructor
      · intro hv
        rcases Finset.mem_image.mp hv with ⟨w, hw, rfl⟩
        rcases Finset.mem_filter.mp hw with ⟨hwS, hwc⟩
        rcases Finset.mem_image.mp hwS with ⟨⟨p, hp⟩, _, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨p, hp, (sub_eq_add_neg p x₀).symm⟩, by rw [← hwc]; rfl⟩
      · intro hv
        rcases Finset.mem_filter.mp hv with ⟨hvS, hvc⟩
        rcases Finset.mem_image.mp hvS with ⟨p, hp, rfl⟩
        refine Finset.mem_image.mpr ⟨⟨p - x₀, hS' p hp⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨⟨p, hp⟩, Finset.mem_attach _ _, rfl⟩, ?_⟩,
          sub_eq_add_neg p x₀⟩
        apply hψ_inj
        change K.mkQ (p - x₀) = ψ c
        rw [sub_eq_add_neg]; exact hvc
    have hinj_sub : Function.Injective W.subtype := Subtype.val_injective
    rw [← hbij, Finset.card_image_of_injective _ hinj_sub]
  apply le_antisymm
  · rw [deltaEll_le_iff]; intro T hTsub hTcard
    rw [him_eq] at hTsub
    let T' := (S_W.image K_W.mkQ).filter (fun c => ψ c ∈ T)
    have hT'im : T'.image ψ = T := by
      ext y; constructor
      · intro hy; rcases Finset.mem_image.mp hy with ⟨c, hc, rfl⟩; exact (Finset.mem_filter.mp hc).2
      · intro hy; rcases Finset.mem_image.mp (hTsub hy) with ⟨c, hc, rfl⟩
        exact Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨hc, hy⟩, rfl⟩
    have hT'card : T'.card ≤ ℓ := by rw [← Finset.card_image_of_injective _ hψ_inj, hT'im]; exact hTcard
    rw [← hT'im, Finset.sum_image (fun a _ b _ h => hψ_inj h)]
    have hcongr : ∑ c ∈ T', (fiberCard S'_tr K (ψ c) - 1) = ∑ c ∈ T', (fiberCard S_W K_W c - 1) :=
      Finset.sum_congr rfl fun c _ => by rw [hfib_eq c]
    rw [hcongr]
    exact le_deltaEll_of_subset T' (Finset.filter_subset _ _) hT'card
  · rw [deltaEll_le_iff]; intro T' hT'sub hT'card
    have hTsub : T'.image ψ ⊆ S'_tr.image K.mkQ := by rw [him_eq]; exact Finset.image_subset_image hT'sub
    have hsum : ∑ c ∈ T', (fiberCard S_W K_W c - 1) = ∑ y ∈ T'.image ψ, (fiberCard S'_tr K y - 1) := by
      rw [Finset.sum_image (fun a _ b _ h => hψ_inj h)]
      exact Finset.sum_congr rfl fun c _ => by rw [hfib_eq c]
    rw [hsum]
    exact le_deltaEll_of_subset _ hTsub (le_trans Finset.card_image_le hT'card)

/-- General codimension-1 dual certificate lift: if `U ≤ V` has `finrank F V = finrank F U + 1`,
`S = insert q S'` with `S' ⊆ x₀ + U` and `q ∉ x₀ + U`, and `S'` has a dual certificate `D` on `U`
with weight `lam_U ≥ 1` on `U`, then shifting `1` unit from `U` to `V` gives a dual certificate for
`S` on `V` of cost `D.cost + 1` with weight `1` on `⊤ : Submodule F V`. -/
lemma lift_dual_cert_one_point [FiniteDimensional F V] {ℓ : ℕ}
    {S' : Finset V} {x₀ q : V} {U : Submodule F V}
    (hcodim : finrank F V = finrank F U + 1)
    (hS' : ∀ p ∈ S', p - x₀ ∈ U) (hq : q - x₀ ∉ U)
    (J : ℕ) (W : Fin J → Submodule F V) (lam : Fin J → ℝ)
    (hW_le : ∀ j, W j ≤ U)
    (hlam_nn : ∀ j, 0 ≤ lam j)
    (jU : Fin J) (hjU : W jU = U) (hlamU : 1 ≤ lam jU)
    (hcover : ∀ K : Submodule F V, K ≤ U →
      (deltaEll ℓ S' K : ℝ) ≤ ∑ j : Fin J, lam j * (finrank F ↥(K ⊓ W j) : ℝ)) :
    letI := Classical.decEq V
    ∃ D : DualCert F ℓ (insert q S'),
      D.J = J + 1 ∧
      D.cost = (∑ j : Fin J, lam j * (finrank F ↥(W j) : ℝ)) + 1 ∧
      ∃ jV : Fin D.J, D.U jV = ⊤ ∧ D.lam jV = 1 := by
  classical
  let W' : Fin (J + 1) → Submodule F V := Fin.snoc W ⊤
  let lam' : Fin (J + 1) → ℝ := Fin.snoc (fun j => if j = jU then lam j - 1 else lam j) 1
  have hlam'_nn : ∀ j : Fin (J + 1), 0 ≤ lam' j := by
    refine Fin.lastCases ?_ ?_
    · simp [lam']
    · intro j
      simp only [lam', Fin.snoc_castSucc]
      split_ifs with hj
      · subst hj; linarith
      · exact hlam_nn j
  have hcover' : ∀ K : Submodule F V,
      (deltaEll ℓ (insert q S') K : ℝ) ≤ ∑ j : Fin (J + 1), lam' j * (finrank F ↥(K ⊓ W' j) : ℝ) := by
    intro K
    rw [Fin.sum_univ_castSucc]
    have hsnoc1 : ∀ x : Fin J, finrank F ↥(K ⊓ W' x.castSucc) = finrank F ↥(K ⊓ W x) := fun x =>
      congrArg (fun M : Submodule F V => finrank F ↥(K ⊓ M)) (Fin.snoc_castSucc (α := fun _ => Submodule F V) ⊤ W x)
    have hsnoc2 : finrank F ↥(K ⊓ W' (Fin.last J)) = finrank F K := by
      have h1 : finrank F ↥(K ⊓ W' (Fin.last J)) = finrank F ↥(K ⊓ (⊤ : Submodule F V)) :=
        congrArg (fun M : Submodule F V => finrank F ↥(K ⊓ M)) (Fin.snoc_last (α := fun _ => Submodule F V) ⊤ W)
      rw [h1, inf_top_eq]
    simp_rw [hsnoc1, hsnoc2]
    simp only [lam', Fin.snoc_castSucc, Fin.snoc_last, one_mul]
    have hsplit : ∑ j : Fin J, (if j = jU then lam j - 1 else lam j) * (finrank F ↥(K ⊓ W j) : ℝ) =
        (∑ j : Fin J, lam j * (finrank F ↥(K ⊓ W j) : ℝ)) - (finrank F ↥(K ⊓ U) : ℝ) := by
      have h1 : ∀ j : Fin J,
          (if j = jU then lam j - 1 else lam j) * (finrank F ↥(K ⊓ W j) : ℝ) =
          lam j * (finrank F ↥(K ⊓ W j) : ℝ) -
          (if j = jU then (finrank F ↥(K ⊓ U) : ℝ) else 0) := by
        intro j; split_ifs with hj
        · subst hj; rw [hjU]; ring
        · ring
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [hsplit]
    have hinf_eq : ∀ j : Fin J, K ⊓ W j = (K ⊓ U) ⊓ W j := by
      intro j; rw [inf_assoc, inf_eq_right.mpr (hW_le j)]
    have hsum_eq : ∑ j : Fin J, lam j * (finrank F ↥(K ⊓ W j) : ℝ) =
        ∑ j : Fin J, lam j * (finrank F ↥((K ⊓ U) ⊓ W j) : ℝ) := by
      refine Finset.sum_congr rfl fun j _ => by rw [hinf_eq j]
    rw [hsum_eq]
    have hcov_inf := hcover (K ⊓ U) inf_le_right
    by_cases hKU : K ≤ U
    · rw [deltaEll_insert_eq_of_le ℓ S' x₀ q hS' hq hKU]
      have hinfK : K ⊓ U = K := inf_eq_left.mpr hKU
      rw [hinfK] at hcov_inf ⊢
      linarith
    · have hle1 : (deltaEll ℓ (insert q S') K : ℝ) ≤ (deltaEll ℓ S' K : ℝ) + 1 := by
        exact_mod_cast deltaEll_insert_le ℓ S' q K
      rw [deltaEll_eq_inf_of_subset_coset ℓ S' x₀ U K hS'] at hle1
      have hsup_top : K ⊔ U = ⊤ := by
        have hlt : finrank F U < finrank F ↥(K ⊔ U) := by
          apply Submodule.finrank_lt_finrank_of_lt
          exact lt_of_le_of_ne le_sup_right (fun h => hKU (le_sup_left.trans h.symm.le))
        have hle_top : finrank F ↥(K ⊔ U) ≤ finrank F V := Submodule.finrank_le _
        exact Submodule.eq_top_of_finrank_eq (by omega)
      have hmod := Submodule.finrank_sup_add_finrank_inf_eq K U
      rw [hsup_top, finrank_top] at hmod
      have hdim_diff : (finrank F K : ℝ) - (finrank F ↥(K ⊓ U) : ℝ) = 1 := by
        have : finrank F K = finrank F ↥(K ⊓ U) + 1 := by omega
        rw [this]; push_cast; ring
      linarith
  refine ⟨⟨J + 1, W', lam', hlam'_nn, hcover'⟩, rfl, ?_, Fin.last J, by simp [W'], by simp [lam']⟩
  unfold DualCert.cost
  rw [Fin.sum_univ_castSucc]
  have hsnoc1 : ∀ x : Fin J, finrank F ↥(W' x.castSucc) = finrank F ↥(W x) := fun x =>
    congrArg (fun M : Submodule F V => finrank F ↥M) (Fin.snoc_castSucc (α := fun _ => Submodule F V) ⊤ W x)
  have hsnoc2 : finrank F ↥(W' (Fin.last J)) = finrank F V := by
    have h1 : finrank F ↥(W' (Fin.last J)) = finrank F ↥(⊤ : Submodule F V) :=
      congrArg (fun M : Submodule F V => finrank F ↥M) (Fin.snoc_last (α := fun _ => Submodule F V) ⊤ W)
    rw [h1, finrank_top]
  simp_rw [hsnoc1, hsnoc2]
  simp only [lam', Fin.snoc_castSucc, Fin.snoc_last, one_mul]
  have hsplit : ∑ j : Fin J, (if j = jU then lam j - 1 else lam j) * (finrank F ↥(W j) : ℝ) =
      (∑ j : Fin J, lam j * (finrank F ↥(W j) : ℝ)) - (finrank F U : ℝ) := by
    have h1 : ∀ j : Fin J,
        (if j = jU then lam j - 1 else lam j) * (finrank F ↥(W j) : ℝ) =
        lam j * (finrank F ↥(W j) : ℝ) - (if j = jU then (finrank F U : ℝ) else 0) := by
      intro j; split_ifs with hj
      · subst hj; rw [hjU]; ring
      · ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [hsplit]
  have hcodim_r : (finrank F V : ℝ) = (finrank F U : ℝ) + 1 := by exact_mod_cast hcodim
  linarith

/-- If `affDim F S = 2` (or `≥ 2`), every 1D line `L` has at least 2 distinct fibers of `S mod L`,
so `Δ_2(S mod L) ≤ Δ_∞(S mod L) ≤ |S| - 2`. -/
lemma deltaEll_two_le_card_sub_two_of_affDim_ge_two [FiniteDimensional F V]
    {S : Finset V} (hd : 2 ≤ affDim F S) {L : Submodule F V} (hL : finrank F L = 1) :
    deltaEll 2 S L ≤ S.card - 2 := by
  classical
  have him : 2 ≤ (S.image L.mkQ).card := by
    by_contra hlt
    push Not at hlt
    have hcard_le1 : (S.image L.mkQ).card ≤ 1 := by omega
    have hsub : affDiffSpan F S ≤ L := by
      apply Submodule.span_le.mpr
      rintro v ⟨p, hp, q, hq, rfl⟩
      have heq : L.mkQ p = L.mkQ q :=
        Finset.card_le_one.mp hcard_le1 _ (Finset.mem_image_of_mem _ hp) _
          (Finset.mem_image_of_mem _ hq)
      exact sub_mem_of_mkQ_eq heq
    have := Submodule.finrank_mono hsub
    unfold affDim at hd; omega
  have h1 := deltaEll_le_deltaInf 2 S L
  unfold deltaInf at h1
  omega

/-- If `S ⊆ x₀ + U` with `finrank F U = 2`, `|S| ≥ 3`, and `affDim F S ≤ 1` (collinear), then
`S` admits a 2-term dual certificate on `U` of cost `|S|` with `λ_U = 1`. -/
lemma planar_collinear_dual [FiniteDimensional F V]
    {S : Finset V} {x₀ : V} {U : Submodule F V}
    (hU : finrank F U = 2) (hS : ∀ p ∈ S, p - x₀ ∈ U) (hm : 3 ≤ S.card)
    (hdim : affDim F S ≤ 1) :
    ∃ (L : Submodule F V), L ≤ U ∧
      ∃ (lamL lamU : ℝ), 0 ≤ lamL ∧ 1 ≤ lamU ∧
        lamL * (finrank F L : ℝ) + lamU * (finrank F U : ℝ) ≤ (S.card : ℝ) ∧
        ∀ K : Submodule F V, K ≤ U →
          (deltaEll 2 S K : ℝ) ≤ lamL * (finrank F ↥(K ⊓ L) : ℝ) + lamU * (finrank F ↥(K ⊓ U) : ℝ) := by
  classical
  -- Either affDim = 0 (impossible since |S| ≥ 3) or affDim = 1 so L = affDiffSpan F S ≤ U
  have hsub : affDiffSpan F S ≤ U := by
    apply Submodule.span_le.mpr
    rintro v ⟨p, hp, q, hq, rfl⟩
    have : p - q = (p - x₀) - (q - x₀) := by abel
    rw [this]; exact U.sub_mem (hS p hp) (hS q hq)
  let L := affDiffSpan F S
  have hL_dim : finrank F L ≤ 1 := hdim
  refine ⟨L, hsub, (S.card : ℝ) - 2, 1, by
    have : (3 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hm
    linarith, le_rfl, ?_, ?_⟩
  · have hLr : (finrank F L : ℝ) ≤ 1 := by exact_mod_cast hL_dim
    have hUr : (finrank F U : ℝ) = 2 := by exact_mod_cast hU
    have : (3 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hm
    rw [hUr]; nlinarith
  · intro K hKU
    rw [inf_eq_left.mpr hKU]
    by_cases hK0 : finrank F K = 0
    · have hKbot : K = ⊥ := Submodule.finrank_eq_zero.mp hK0
      subst hKbot
      have h0 : deltaEll 2 S (⊥ : Submodule F V) = 0 := by
        have := deltaEll_le_deltaInf 2 S (⊥ : Submodule F V)
        unfold deltaInf at this
        have hinj : Function.Injective (⊥ : Submodule F V).mkQ := by
          intro a b hab
          have : a - b ∈ (⊥ : Submodule F V) := sub_mem_of_mkQ_eq hab
          exact sub_eq_zero.mp ((Submodule.mem_bot F).mp this)
        rw [Finset.card_image_of_injective _ hinj] at this
        omega
      rw [h0, bot_inf_eq, finrank_bot]; simp
    · by_cases hK2 : finrank F K = 2
      · have hKUeq : K = U := Submodule.eq_of_le_of_finrank_eq (K := F) (V := V) hKU (by omega)
        rw [hKUeq]
        have hinfL : U ⊓ L = L := inf_eq_right.mpr hsub
        rw [hinfL]
        have hL1 : finrank F L = 1 := by
          by_contra hne
          have hL0 : finrank F L = 0 := by omega
          have hLbot : L = ⊥ := Submodule.finrank_eq_zero.mp hL0
          have hcard1 : S.card ≤ 1 := by
            refine Finset.card_le_one.mpr fun p hp q hq => ?_
            have : p - q ∈ L := Submodule.subset_span ⟨p, hp, q, hq, rfl⟩
            rw [hLbot, Submodule.mem_bot] at this
            exact sub_eq_zero.mp this
          omega
        have hle : (deltaEll 2 S U : ℝ) ≤ (S.card : ℝ) - 1 := by
          have : 1 ≤ S.card := by omega
          have hcast : ((S.card - 1 : ℕ) : ℝ) = (S.card : ℝ) - 1 := by rw [Nat.cast_sub this, Nat.cast_one]
          have h_r := Nat.cast_le (α := ℝ).mpr (deltaEll_le_card_sub_one 2 S U)
          linarith
        rw [hL1, hU]; push_cast; linarith
      · have hK1 : finrank F K = 1 := by
          have := Submodule.finrank_mono hKU; omega
        by_cases hKL : K = L
        · rw [hKL, inf_idem]
          have hL1 : finrank F L = 1 := hKL ▸ hK1
          have hle : (deltaEll 2 S L : ℝ) ≤ (S.card : ℝ) - 1 := by
            have h1 : 1 ≤ S.card := by omega
            have hcast : ((S.card - 1 : ℕ) : ℝ) = (S.card : ℝ) - 1 := by rw [Nat.cast_sub h1, Nat.cast_one]
            have h_r := Nat.cast_le (α := ℝ).mpr (deltaEll_le_card_sub_one 2 S L)
            linarith
          rw [hL1]; push_cast; linarith
        · -- K ⊓ L = ⊥, so all points of S lie in distinct K-cosets!
          have hdisj : K ⊓ L = ⊥ := by
            by_contra hne
            have hpos : 0 < finrank F ↥(K ⊓ L) :=
              (Module.finrank_pos_iff (R := F)).mpr (Submodule.nontrivial_iff_ne_bot.mpr hne)
            have hleK : finrank F ↥(K ⊓ L) ≤ 1 := by
              have := Submodule.finrank_mono (inf_le_left : K ⊓ L ≤ K); omega
            have hleL : finrank F ↥(K ⊓ L) ≤ finrank F L := Submodule.finrank_mono inf_le_right
            have hKeq : K ⊓ L = K := Submodule.eq_of_le_of_finrank_eq (K := F) (V := V) inf_le_left (by omega)
            have hLeq : K ⊓ L = L := Submodule.eq_of_le_of_finrank_eq (K := F) (V := V) inf_le_right (by omega)
            exact hKL (hKeq.symm.trans hLeq)
          have h0 : deltaEll 2 S K = 0 := by
            have := deltaEll_le_deltaInf 2 S K
            unfold deltaInf at this
            have hinj : Set.InjOn K.mkQ (S : Set V) := by
              intro p hp q hq heq
              have hKmem : p - q ∈ K := sub_mem_of_mkQ_eq heq
              have hLmem : p - q ∈ L := Submodule.subset_span ⟨p, hp, q, hq, rfl⟩
              have hbot : p - q ∈ (⊥ : Submodule F V) := hdisj ▸ ⟨hKmem, hLmem⟩
              exact sub_eq_zero.mp ((Submodule.mem_bot F).mp hbot)
            rw [Finset.card_image_of_injOn hinj] at this
            omega
          rw [h0, hdisj, finrank_bot, hK1]; push_cast; linarith

end Helpers

/-! ### 4. Lemma 4 (`lem:2d-lift`): Planar `ℓ = 2` Bound and Unified 2D-Lift Lemma -/

section Lemma4

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- **Lemma 4, Part 2a** (2-term dual certificate on a 2D plane `U`):
Any set `S' ⊆ x₀ + U` (`dim U = 2`, `|S'| ≥ 3`) admits a 2-term dual certificate on `U` of cost
at most `|S'|` with `λ_U ≥ 1`. (Covers both `affDim = 2` and the collinear remark `affDim ≤ 1`.) -/
theorem lemma_2d_dual_on_plane {S' : Finset V} {x₀ : V} {U : Submodule F V}
    (hU : finrank F U = 2) (hS' : ∀ p ∈ S', p - x₀ ∈ U) (hm : 3 ≤ S'.card) :
    ∃ (L₁ : Submodule F V), L₁ ≤ U ∧
      ∃ (lamL lamU : ℝ), 0 ≤ lamL ∧ 1 ≤ lamU ∧
        lamL * (finrank F L₁ : ℝ) + lamU * (finrank F U : ℝ) ≤ (S'.card : ℝ) ∧
        ∀ K : Submodule F V, K ≤ U →
          (deltaEll 2 S' K : ℝ) ≤ lamL * (finrank F ↥(K ⊓ L₁) : ℝ) + lamU * (finrank F ↥(K ⊓ U) : ℝ) := by
  classical
  by_cases hdim : affDim F S' ≤ 1
  · exact planar_collinear_dual hU hS' hm hdim
  have hd2 : 2 ≤ affDim F S' := by omega
  -- Existence of a 1D line in U maximizing Δ_2(S' mod L)
  have hex_line : ∃ L : Submodule F V, L ≤ U ∧ finrank F L = 1 := by
    have hpos : 0 < finrank F U := by omega
    have hnt : Nontrivial U := (Module.finrank_pos_iff (R := F)).mp hpos
    obtain ⟨⟨v, hvU⟩, hvne⟩ := exists_ne (0 : U)
    have hv0 : v ≠ 0 := fun h => hvne (Subtype.ext h)
    refine ⟨Submodule.span F {v}, Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvU),
      finrank_span_singleton hv0⟩
  -- Maximum value d₁ of deltaEll 2 S' L over 1D lines L ≤ U (bounded by S'.card)
  let vals1 : Set ℕ := {d | ∃ L : Submodule F V, L ≤ U ∧ finrank F L = 1 ∧ deltaEll 2 S' L = d}
  have hvals1_ne : vals1.Nonempty := by
    obtain ⟨L, hLU, hL1⟩ := hex_line
    exact ⟨deltaEll 2 S' L, L, hLU, hL1, rfl⟩
  have hvals1_bdd : BddAbove vals1 := by
    refine ⟨S'.card, ?_⟩
    rintro d ⟨L, _, _, rfl⟩
    exact le_trans (deltaEll_le_card_sub_one 2 S' L) (Nat.sub_le _ _)
  let d₁ : ℕ := sSup vals1
  have hd₁_mem : d₁ ∈ vals1 := Nat.sSup_mem hvals1_ne hvals1_bdd
  obtain ⟨L₁, hL₁U, hL₁_dim, hL₁_val⟩ := hd₁_mem
  have hd₁_ge : ∀ L : Submodule F V, L ≤ U → finrank F L = 1 → deltaEll 2 S' L ≤ d₁ := by
    intro L hLU hL1
    exact le_csSup hvals1_bdd ⟨L, hLU, hL1, rfl⟩
  -- Maximum value d₂ over 1D lines L ≤ U with L ≠ L₁
  let vals2 : Set ℕ := {d | d = 0 ∨ ∃ L : Submodule F V, L ≤ U ∧ finrank F L = 1 ∧ L ≠ L₁ ∧ deltaEll 2 S' L = d}
  have hvals2_ne : vals2.Nonempty := ⟨0, Or.inl rfl⟩
  have hvals2_bdd : BddAbove vals2 := by
    refine ⟨S'.card, ?_⟩
    rintro d (rfl | ⟨L, _, _, _, rfl⟩)
    · exact Nat.zero_le _
    · exact le_trans (deltaEll_le_card_sub_one 2 S' L) (Nat.sub_le _ _)
  let d₂ : ℕ := sSup vals2
  have hd₂_mem : d₂ ∈ vals2 := Nat.sSup_mem hvals2_ne hvals2_bdd
  have hd₂_ge : ∀ L : Submodule F V, L ≤ U → finrank F L = 1 → L ≠ L₁ → deltaEll 2 S' L ≤ d₂ := by
    intro L hLU hL1 hne
    exact le_csSup hvals2_bdd (Or.inr ⟨L, hLU, hL1, hne, rfl⟩)
  -- Key inequalities: d₂ ≤ d₁, d₁ ≤ m₁ - 2, d₁ + d₂ ≤ m₁
  have hd₁_le : d₁ ≤ S'.card - 2 := by
    rw [← hL₁_val]; exact deltaEll_two_le_card_sub_two_of_affDim_ge_two hd2 hL₁_dim
  have hd₂_le_d₁ : d₂ ≤ d₁ := by
    rcases hd₂_mem with h0 | ⟨L₂, hL₂U, hL₂1, _, hL₂v⟩
    · omega
    · rw [← hL₂v]; exact hd₁_ge L₂ hL₂U hL₂1
  have hd₁_add_d₂ : d₁ + d₂ ≤ S'.card := by
    rcases hd₂_mem with h0 | ⟨L₂, hL₂U, hL₂1, hne, hL₂v⟩
    · omega
    · have hdisj : L₁ ⊓ L₂ = ⊥ := by
        by_contra hnb
        have hpos : 0 < finrank F ↥(L₁ ⊓ L₂) :=
          (Module.finrank_pos_iff (R := F)).mpr (Submodule.nontrivial_iff_ne_bot.mpr hnb)
        have hle1 : finrank F ↥(L₁ ⊓ L₂) ≤ 1 := by
          have := Submodule.finrank_mono (inf_le_left : L₁ ⊓ L₂ ≤ L₁); omega
        have h1 : L₁ ⊓ L₂ = L₁ := Submodule.eq_of_le_of_finrank_eq (K := F) (V := V) inf_le_left (by omega)
        have h2 : L₁ ⊓ L₂ = L₂ := Submodule.eq_of_le_of_finrank_eq (K := F) (V := V) inf_le_right (by omega)
        exact hne (h2.symm.trans h1)
      rw [← hL₁_val, ← hL₂v]
      exact deltaEll_two_add_le_card_of_disjoint S' hdisj
  -- Define λ_U and λ_{L₁} as in Lemma 4
  let m₁ : ℝ := (S'.card : ℝ)
  let lamU : ℝ := max (d₂ : ℝ) (min ((m₁ - 1) / 2) (m₁ - 1 - (d₁ : ℝ)))
  let lamL : ℝ := max 0 ((d₁ : ℝ) - lamU)
  have hm₁_ge3 : (3 : ℝ) ≤ m₁ := by dsimp only [m₁]; exact_mod_cast hm
  have hd₁_r : (d₁ : ℝ) ≤ m₁ - 2 := by
    have : d₁ + 2 ≤ S'.card := by omega
    have : (d₁ : ℝ) + 2 ≤ m₁ := by dsimp only [m₁]; exact_mod_cast this
    linarith
  have hd₂_r : (d₂ : ℝ) ≤ (d₁ : ℝ) := by exact_mod_cast hd₂_le_d₁
  have hsum_r : (d₁ : ℝ) + (d₂ : ℝ) ≤ m₁ := by dsimp only [m₁]; exact_mod_cast hd₁_add_d₂
  have hlamL_nn : 0 ≤ lamL := le_max_left _ _
  have hlamU_ge1 : 1 ≤ lamU := by
    refine le_trans ?_ (le_max_right _ _)
    exact le_min (by linarith) (by linarith)
  have hcost : lamL * (finrank F L₁ : ℝ) + lamU * (finrank F U : ℝ) ≤ m₁ := by
    rw [hL₁_dim, hU]; push_cast
    dsimp only [lamL, lamU]
    rcases le_total ((d₁ : ℝ)) (max (d₂ : ℝ) (min ((m₁ - 1) / 2) (m₁ - 1 - (d₁ : ℝ)))) with hle | hge
    · rw [max_eq_left (by linarith)]
      rcases le_total (d₂ : ℝ) (min ((m₁ - 1) / 2) (m₁ - 1 - (d₁ : ℝ))) with h2 | h2
      · rw [max_eq_right h2]
        have : min ((m₁ - 1) / 2) (m₁ - 1 - (d₁ : ℝ)) ≤ (m₁ - 1) / 2 := min_le_left _ _
        linarith
      · rw [max_eq_left h2]; linarith
    · rw [max_eq_right (by linarith)]
      have hmin_le : min ((m₁ - 1) / 2) (m₁ - 1 - (d₁ : ℝ)) ≤ m₁ - 1 - (d₁ : ℝ) := min_le_right _ _
      have hmax_le : max (d₂ : ℝ) (min ((m₁ - 1) / 2) (m₁ - 1 - (d₁ : ℝ))) ≤ max (d₂ : ℝ) (m₁ - 1 - (d₁ : ℝ)) :=
        max_le_max_left _ hmin_le
      have : (d₁ : ℝ) + max (d₂ : ℝ) (m₁ - 1 - (d₁ : ℝ)) ≤ m₁ := by
        rcases max_cases (d₂ : ℝ) (m₁ - 1 - (d₁ : ℝ)) with ⟨heq, _⟩ | ⟨heq, _⟩ <;> linarith
      linarith
  refine ⟨L₁, hL₁U, lamL, lamU, hlamL_nn, hlamU_ge1, hcost, ?_⟩
  intro K hKU
  rw [inf_eq_left.mpr hKU]
  have hK_le2 : finrank F K ≤ 2 := by have := Submodule.finrank_mono hKU; omega
  interval_cases hKd : finrank F K
  · have hKbot : K = ⊥ := Submodule.finrank_eq_zero.mp hKd
    subst hKbot
    have h0 : deltaEll 2 S' (⊥ : Submodule F V) = 0 := by
      have := deltaEll_le_deltaInf 2 S' (⊥ : Submodule F V)
      unfold deltaInf at this
      have hinj : Function.Injective (⊥ : Submodule F V).mkQ := by
        intro a b hab
        exact sub_eq_zero.mp ((Submodule.mem_bot F).mp (sub_mem_of_mkQ_eq hab))
      rw [Finset.card_image_of_injective _ hinj] at this; omega
    rw [h0, bot_inf_eq, finrank_bot]; simp
  · by_cases hKL : K = L₁
    · rw [hKL, inf_idem, hL₁_val]
      have hL1r : (finrank F L₁ : ℝ) = 1 := by exact_mod_cast hL₁_dim
      rw [hL1r]; push_cast
      have : (d₁ : ℝ) - lamU ≤ lamL := le_max_right _ _
      linarith
    · have hle : deltaEll 2 S' K ≤ d₂ := hd₂_ge K hKU hKd hKL
      have hle_r : (deltaEll 2 S' K : ℝ) ≤ (d₂ : ℝ) := by exact_mod_cast hle
      have hd₂_le_lamU : (d₂ : ℝ) ≤ lamU := le_max_left _ _
      have hnn : 0 ≤ lamL * (finrank F ↥(K ⊓ L₁) : ℝ) := mul_nonneg hlamL_nn (Nat.cast_nonneg _)
      push_cast; linarith
  · have hKUeq : K = U := Submodule.eq_of_le_of_finrank_eq (K := F) (V := V) hKU (by omega)
    rw [hKUeq, inf_eq_right.mpr hL₁U, hL₁_dim]; push_cast
    have hle_m1 : (deltaEll 2 S' U : ℝ) ≤ m₁ - 1 := by
      have h1 : 1 ≤ S'.card := by omega
      have hcast : ((S'.card - 1 : ℕ) : ℝ) = m₁ - 1 := by dsimp only [m₁]; rw [Nat.cast_sub h1, Nat.cast_one]
      have hle_r : (deltaEll 2 S' U : ℝ) ≤ ((S'.card - 1 : ℕ) : ℝ) := by exact_mod_cast deltaEll_le_card_sub_one 2 S' U
      linarith
    -- Need lamL + 2 * lamU ≥ m₁ - 1
    have hcovU : m₁ - 1 ≤ lamL + 2 * lamU := by
      dsimp only [lamL, lamU]
      rcases le_total (d₁ : ℝ) ((m₁ - 1) / 2) with hhalf | hhalf
      · have hmin : min ((m₁ - 1) / 2) (m₁ - 1 - (d₁ : ℝ)) = (m₁ - 1) / 2 := min_eq_left (by linarith)
        have hlamU' : (m₁ - 1) / 2 ≤ max (d₂ : ℝ) (min ((m₁ - 1) / 2) (m₁ - 1 - (d₁ : ℝ))) :=
          le_trans (le_of_eq hmin.symm) (le_max_right _ _)
        have : 0 ≤ max 0 ((d₁ : ℝ) - max (d₂ : ℝ) (min ((m₁ - 1) / 2) (m₁ - 1 - (d₁ : ℝ)))) := le_max_left _ _
        linarith
      · have hmin : min ((m₁ - 1) / 2) (m₁ - 1 - (d₁ : ℝ)) = m₁ - 1 - (d₁ : ℝ) := min_eq_right (by linarith)
        have hlamU' : m₁ - 1 - (d₁ : ℝ) ≤ max (d₂ : ℝ) (min ((m₁ - 1) / 2) (m₁ - 1 - (d₁ : ℝ))) :=
          le_trans (le_of_eq hmin.symm) (le_max_right _ _)
        have h1 : (d₁ : ℝ) - max (d₂ : ℝ) (min ((m₁ - 1) / 2) (m₁ - 1 - (d₁ : ℝ))) ≤
            max 0 ((d₁ : ℝ) - max (d₂ : ℝ) (min ((m₁ - 1) / 2) (m₁ - 1 - (d₁ : ℝ)))) := le_max_right _ _
        linarith
    linarith

/-- **Lemma 4, Part 1** (Planar `ℓ = 2` bound):
If `S' ⊆ x₀ + U` has `dim U = 2` (equivalently `affDim F S' = 2` inside `V = U`), then
`C_BL(2, S') ≤ |S'|`, and `C_BL(2, S') ≤ 2` when `|S'| = 3`. -/
theorem lemma_2d_lift_part1 {S' : Finset V} (hV : finrank F V = 2) (hm : 3 ≤ S'.card) :
    CBL (F := F) 2 S' ≤ (S'.card : ℝ) ∧
    (S'.card = 3 → affDim F S' = 2 → CBL (F := F) 2 S' ≤ 2) := by
  classical
  constructor
  · obtain ⟨L₁, _, lamL, lamU, hlamL, hlamU, hcost, hcov⟩ :=
      lemma_2d_dual_on_plane (x₀ := 0) (U := ⊤) (by rw [finrank_top F V]; exact hV)
        (fun _ _ => Submodule.mem_top) hm
    let D : DualCert F 2 S' := {
      J := 2
      U := fun j => if j = (0 : Fin 2) then L₁ else ⊤
      lam := fun j => if j = (0 : Fin 2) then lamL else lamU
      hlam_nonneg := fun j => by fin_cases j <;> simp [hlamL, le_trans zero_le_one hlamU]
      hcover := fun K => by
        rw [Fin.sum_univ_two]
        have h0 : finrank F ↥(K ⊓ (if (0 : Fin 2) = 0 then L₁ else ⊤)) = finrank F ↥(K ⊓ L₁) :=
          congrArg (fun M : Submodule F V => finrank F ↥(K ⊓ M)) (if_pos rfl)
        have h1 : finrank F ↥(K ⊓ (if (1 : Fin 2) = 0 then L₁ else ⊤)) = finrank F ↥(K ⊓ ⊤) :=
          congrArg (fun M : Submodule F V => finrank F ↥(K ⊓ M)) (if_neg (by decide : (1 : Fin 2) ≠ 0))
        rw [h0, h1]; simp only [ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false]
        exact hcov K le_top
    }
    have hDcost : D.cost ≤ (S'.card : ℝ) := by
      unfold DualCert.cost; rw [Fin.sum_univ_two]
      have h0 : finrank F ↥(D.U 0) = finrank F L₁ := by
        change finrank F ↥(if (0 : Fin 2) = 0 then L₁ else ⊤) = finrank F L₁
        exact congrArg (fun M : Submodule F V => finrank F ↥M) (if_pos rfl)
      have h1 : finrank F ↥(D.U 1) = finrank F (⊤ : Submodule F V) := by
        change finrank F ↥(if (1 : Fin 2) = 0 then L₁ else ⊤) = finrank F (⊤ : Submodule F V)
        exact congrArg (fun M : Submodule F V => finrank F ↥M) (if_neg (by decide : (1 : Fin 2) ≠ 0))
      rw [h0, h1]; dsimp only [D]; simp only [ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false]
      exact hcost
    exact le_trans (cbl_le_of_dual D) hDcost
  · intro hm3 hd2
    let D : DualCert F 2 S' := {
      J := 1
      U := fun _ => ⊤
      lam := fun _ => 1
      hlam_nonneg := fun _ => zero_le_one
      hcover := fun K => by
        rw [Fin.sum_univ_one, one_mul, inf_top_eq]
        have hKle2 : finrank F K ≤ 2 := by have := Submodule.finrank_le K; omega
        interval_cases hKd : finrank F K
        · have hKbot : K = ⊥ := Submodule.finrank_eq_zero.mp hKd
          subst hKbot
          have h0 : deltaEll 2 S' (⊥ : Submodule F V) = 0 := by
            have := deltaEll_le_deltaInf 2 S' (⊥ : Submodule F V)
            unfold deltaInf at this
            have hinj : Function.Injective (⊥ : Submodule F V).mkQ := fun a b hab =>
              sub_eq_zero.mp ((Submodule.mem_bot F).mp (sub_mem_of_mkQ_eq hab))
            rw [Finset.card_image_of_injective _ hinj] at this; omega
          simp [h0]
        · have hle : deltaEll 2 S' K ≤ 1 := by
            have := deltaEll_two_le_card_sub_two_of_affDim_ge_two (by omega : 2 ≤ affDim F S') hKd
            omega
          exact_mod_cast hle
        · have hle : deltaEll 2 S' K ≤ 2 := by
            have := deltaEll_le_card_sub_one 2 S' K; omega
          exact_mod_cast hle
    }
    have hDcost : D.cost = 2 := by
      unfold DualCert.cost; rw [Fin.sum_univ_one]; simp [D, finrank_top, hV]
    exact hDcost ▸ cbl_le_of_dual D

/-- **Lemma 4, Part 2b** (Unified 2D-Lift Lemma):
If `dim V = 3` and `S = insert q S'` consists of `m₁ ≥ 3` points `S'` in a 2D affine plane
`x₀ + U` together with one point `q ∉ x₀ + U`, then `S` admits a 3-term dual certificate on `V`
of cost at most `m₁ + 1` with `λ_V = 1`. -/
theorem lemma_2d_lift_part2 {S' : Finset V} {x₀ q : V} {U : Submodule F V}
    (hV : finrank F V = 3) (hU : finrank F U = 2)
    (hS' : ∀ p ∈ S', p - x₀ ∈ U) (hq : q - x₀ ∉ U) (hm : 3 ≤ S'.card) :
    letI := Classical.decEq V
    ∃ D : DualCert F 2 (insert q S'),
      D.J = 3 ∧ D.cost ≤ (S'.card : ℝ) + 1 ∧
      ∃ jV : Fin D.J, D.U jV = ⊤ ∧ D.lam jV = 1 := by
  classical
  obtain ⟨L₁, hL₁U, lamL, lamU, hlamL, hlamU, hcost, hcov⟩ :=
    lemma_2d_dual_on_plane hU hS' hm
  let W : Fin 2 → Submodule F V := fun j => if j = 0 then L₁ else U
  let lam : Fin 2 → ℝ := fun j => if j = 0 then lamL else lamU
  have hlift := lift_dual_cert_one_point (ℓ := 2) (by omega : finrank F V = finrank F U + 1)
    hS' hq 2 W lam
    (fun j => by fin_cases j <;> simp [W, hL₁U])
    (fun j => by fin_cases j <;> simp [lam, hlamL, le_trans zero_le_one hlamU])
    1 (by simp [W]) (by simp [lam, hlamU])
    (fun K hKU => by
      rw [Fin.sum_univ_two]
      have h0 : finrank F ↥(K ⊓ W 0) = finrank F ↥(K ⊓ L₁) :=
        congrArg (fun M : Submodule F V => finrank F ↥(K ⊓ M)) (if_pos rfl)
      have h1 : finrank F ↥(K ⊓ W 1) = finrank F ↥(K ⊓ U) :=
        congrArg (fun M : Submodule F V => finrank F ↥(K ⊓ M)) (if_neg (by decide : (1 : Fin 2) ≠ 0))
      rw [h0, h1]; simp only [lam, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false]
      exact hcov K hKU)
  rcases hlift with ⟨D, hDJ, hDcost, jV, hjVU, hjVlam⟩
  refine ⟨D, hDJ, ?_, jV, hjVU, hjVlam⟩
  rw [hDcost, Fin.sum_univ_two]
  have h0 : finrank F ↥(W 0) = finrank F L₁ :=
    congrArg (fun M : Submodule F V => finrank F ↥M) (if_pos rfl)
  have h1 : finrank F ↥(W 1) = finrank F U :=
    congrArg (fun M : Submodule F V => finrank F ↥M) (if_neg (by decide : (1 : Fin 2) ≠ 0))
  rw [h0, h1]; simp only [lam, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false]
  linarith

end Lemma4

/-! ### 5. Appendix B Dual Certificates for `(m, d₀) ∈ {(6, 3), (7, 3), (8, 3), (8, 4)}` -/

section AppendixB

open Classical

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- Helper: if `S` has `Δ_2(S mod L) ≥ t` for a 1D line `L`, then the top two `L`-cosets contain
at least `t + 2` points of `S` (or one `L`-coset contains at least `t + 1` points). -/
lemma exists_two_fibers_of_deltaEll_two_ge {S : Finset V} {L : Submodule F V} {t : ℕ}
    (ht : 1 ≤ t) (hge : t ≤ deltaEll 2 S L) :
    ∃ (q₁ q₂ : V ⧸ L),
      (S.filter (fun p => L.mkQ p = q₁ ∨ L.mkQ p = q₂)).card ≥ t + 2 ∨
      (S.filter (fun p => L.mkQ p = q₁)).card ≥ t + 1 := by
  classical
  -- Extract attaining T ⊆ S.image L.mkQ with T.card ≤ 2
  let P := (S.image L.mkQ).powerset.filter (fun T => T.card ≤ 2)
  have hPne : P.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp⟩⟩
  obtain ⟨T, hTP, hTmax⟩ := Finset.exists_max_image P (fun T => ∑ q ∈ T, (fiberCard S L q - 1)) hPne
  have hTsub : T ⊆ S.image L.mkQ := Finset.mem_powerset.mp (Finset.mem_filter.mp hTP).1
  have hTcard : T.card ≤ 2 := (Finset.mem_filter.mp hTP).2
  have hTsum : t ≤ ∑ q ∈ T, (fiberCard S L q - 1) := by
    refine le_trans hge ?_
    rw [deltaEll_le_iff]
    intro T' hT's hT'c
    exact hTmax T' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hT's, hT'c⟩)
  interval_cases hTc : T.card
  · simp [Finset.card_eq_zero.mp hTc] at hTsum; omega
  · obtain ⟨q₁, hTeq⟩ := Finset.card_eq_one.mp hTc
    rw [hTeq, Finset.sum_singleton] at hTsum
    exact ⟨q₁, q₁, Or.inr (by unfold fiberCard at hTsum; omega)⟩
  · obtain ⟨q₁, q₂, hne, hTeq⟩ := Finset.card_eq_two.mp hTc
    rw [hTeq] at hTsum hTsub
    rw [Finset.sum_pair hne] at hTsum
    have h1 : 1 ≤ fiberCard S L q₁ := by
      rcases Finset.mem_image.mp (hTsub (Finset.mem_insert_self _ _)) with ⟨p, hp, rfl⟩
      exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
    have h2 : 1 ≤ fiberCard S L q₂ := by
      rcases Finset.mem_image.mp (hTsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) with ⟨p, hp, rfl⟩
      exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
    have hunion : (S.filter (fun p => L.mkQ p = q₁ ∨ L.mkQ p = q₂)).card =
        fiberCard S L q₁ + fiberCard S L q₂ := by
      have heq : S.filter (fun p => L.mkQ p = q₁ ∨ L.mkQ p = q₂) =
          S.filter (fun p => L.mkQ p = q₁) ∪ S.filter (fun p => L.mkQ p = q₂) := by
        ext p; simp only [Finset.mem_filter, Finset.mem_union]; tauto
      rw [heq, Finset.card_union_of_disjoint]
      · rfl
      · rw [Finset.disjoint_left]; intro p hp1 hp2
        exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
    exact ⟨q₁, q₂, Or.inl (by omega)⟩

/-- Helper: if `S` lies in `V` (`dim V = 3`, `affDim F S = 3`) and a 1D line `L` has two cosets
(or one coset) containing `≥ k` points, then either some 2D affine plane `x₀ + U` (`L ≤ U`)
contains `≥ k + 1` points of `S` (when the points are collinear or another point falls in the plane),
or the two cosets span a 2D affine plane `x₀ + U` (`L ≤ U`) containing exactly those `k` points,
all lying on two parallel `L`-lines. -/
lemma two_cosets_in_plane {S : Finset V} {L : Submodule F V} {q₁ q₂ : V ⧸ L}
    (hL : finrank F L = 1) (hV : finrank F V = 3)
    (hsub : (S.filter (fun p => L.mkQ p = q₁ ∨ L.mkQ p = q₂)).Nonempty) :
    ∃ (x₀ : V) (U : Submodule F V), L ≤ U ∧ finrank F U = 2 ∧
      ∀ p ∈ S, (L.mkQ p = q₁ ∨ L.mkQ p = q₂) → p - x₀ ∈ U := by
  classical
  obtain ⟨x₀, hx₀⟩ := hsub
  have hx₀S := (Finset.mem_filter.mp hx₀).1
  have hx₀q := (Finset.mem_filter.mp hx₀).2
  -- If there is a point x₁ in the other coset, U = L ⊔ span{x₁ - x₀} has dim 2;
  -- otherwise all points are in x₀ + L, so extend L to any 2D U ≤ V.
  by_cases hex : ∃ x₁ ∈ S, (L.mkQ x₁ = q₁ ∨ L.mkQ x₁ = q₂) ∧ x₁ - x₀ ∉ L
  · rcases hex with ⟨x₁, _, hx₁q, hnotL⟩
    let U := L ⊔ Submodule.span F {x₁ - x₀}
    have hU2 : finrank F U = 2 := by
      have hdisj : L ⊓ Submodule.span F {x₁ - x₀} = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro v ⟨hvL, hvsp⟩
        rcases Submodule.mem_span_singleton.mp hvsp with ⟨c, rfl⟩
        by_cases hc : c = 0
        · simp [hc]
        · exfalso; apply hnotL
          have := L.smul_mem c⁻¹ hvL
          rwa [inv_smul_smul₀ hc] at this
      have hmod := Submodule.finrank_sup_add_finrank_inf_eq L (Submodule.span F {x₁ - x₀})
      have hne0 : x₁ - x₀ ≠ 0 := fun h => hnotL (h ▸ L.zero_mem)
      rw [hdisj, finrank_bot, hL, finrank_span_singleton hne0] at hmod
      omega
    refine ⟨x₀, U, le_sup_left, hU2, ?_⟩
    intro p _ hpq
    by_cases hpL : L.mkQ p = L.mkQ x₀
    · exact Submodule.mem_sup_left (sub_mem_of_mkQ_eq hpL)
    · have hx₁ne : L.mkQ x₁ ≠ L.mkQ x₀ := fun h =>
        hnotL (sub_mem_of_mkQ_eq h)
      have hpeq : L.mkQ p = L.mkQ x₁ := by
        rcases hx₀q with h0 | h0 <;> rcases hx₁q with h1 | h1 <;> rcases hpq with hp | hp <;>
          simp_all
      have hdiff : p - x₁ ∈ L := sub_mem_of_mkQ_eq hpeq
      have : p - x₀ = (p - x₁) + (x₁ - x₀) := by abel
      rw [this]
      exact U.add_mem (Submodule.mem_sup_left hdiff) (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
  · push Not at hex
    -- Extend 1D L to a 2D U ≤ V (since finrank V = 3)
    have hLne : L ≠ ⊤ := fun h => by rw [h, finrank_top] at hL; omega
    obtain ⟨v, hv⟩ : ∃ v : V, v ∉ L := by
      by_contra h; push Not at h; exact hLne (Submodule.eq_top_iff'.mpr h)
    let U := L ⊔ Submodule.span F {v}
    have hU2 : finrank F U = 2 := by
      have hdisj : L ⊓ Submodule.span F {v} = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro w ⟨hwL, hwsp⟩
        rcases Submodule.mem_span_singleton.mp hwsp with ⟨c, rfl⟩
        by_cases hc : c = 0
        · simp [hc]
        · exfalso; apply hv
          have := L.smul_mem c⁻¹ hwL; rwa [inv_smul_smul₀ hc] at this
      have hmod := Submodule.finrank_sup_add_finrank_inf_eq L (Submodule.span F {v})
      have hv0 : v ≠ 0 := fun h => hv (h ▸ L.zero_mem)
      rw [hdisj, finrank_bot, hL, finrank_span_singleton hv0] at hmod
      omega
    refine ⟨x₀, U, le_sup_left, hU2, ?_⟩
    intro p hp hpq
    exact Submodule.mem_sup_left (hex p hp hpq)

/-- Helper: if `S ⊆ V`, `S' = S ∩ (x₀ + U)` lies on at most two parallel `L`-lines (`L ≤ U`),
and `|S \ S'| = 2`, then for any 1D `K ≠ L`, `Δ_2(S mod K) ≤ 2`. -/
lemma deltaEll_two_le_two_of_two_lines_plus_two {S : Finset V} {x₀ : V} {L U : Submodule F V}
    (hL : finrank F L = 1) (hLU : L ≤ U)
    {q₁ q₂ : V ⧸ L}
    (hplane : ∀ p ∈ S, p - x₀ ∈ U → L.mkQ p = q₁ ∨ L.mkQ p = q₂)
    (hout : (S.filter (fun p => p - x₀ ∉ U)).card ≤ 2)
    {K : Submodule F V} (hK : finrank F K = 1) (hKL : K ≠ L) :
    deltaEll 2 S K ≤ 2 := by
  classical
  let S' := S.filter (fun p => p - x₀ ∈ U)
  let Q := S.filter (fun p => p - x₀ ∉ U)
  have hdisjKL : K ⊓ L = ⊥ := by
    by_contra hnb
    have hpos : 0 < finrank F ↥(K ⊓ L) :=
      (Module.finrank_pos_iff (R := F)).mpr (Submodule.nontrivial_iff_ne_bot.mpr hnb)
    have hle : finrank F ↥(K ⊓ L) ≤ 1 := by
      have := Submodule.finrank_mono (inf_le_left : K ⊓ L ≤ K); omega
    have h1 : K ⊓ L = K := Submodule.eq_of_le_of_finrank_eq (K := F) (V := V) inf_le_left (by omega)
    have h2 : K ⊓ L = L := Submodule.eq_of_le_of_finrank_eq (K := F) (V := V) inf_le_right (by omega)
    exact hKL (h1.symm.trans h2)
  -- On S', each K-fiber has size ≤ 2 (at most 1 from q₁ and at most 1 from q₂)
  have hS'_fib : ∀ c : V ⧸ K, fiberCard S' K c ≤ 2 := by
    intro c
    let F1 := (S'.filter (fun p => K.mkQ p = c)).filter (fun p => L.mkQ p = q₁)
    let F2 := (S'.filter (fun p => K.mkQ p = c)).filter (fun p => L.mkQ p = q₂)
    have hsub : S'.filter (fun p => K.mkQ p = c) ⊆ F1 ∪ F2 := by
      intro p hp
      have hpS' := (Finset.mem_filter.mp hp).1
      have hpS := (Finset.mem_filter.mp hpS').1
      have hpU := (Finset.mem_filter.mp hpS').2
      rcases hplane p hpS hpU with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h2⟩)
    have hF1 : F1.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
      have haK := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
      have hbK := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
      have haL := (Finset.mem_filter.mp ha).2
      have hbL := (Finset.mem_filter.mp hb).2
      have hKmem : a - b ∈ K := sub_mem_of_mkQ_eq ((haK).trans (hbK).symm)
      have hLmem : a - b ∈ L := sub_mem_of_mkQ_eq ((haL).trans (hbL).symm)
      exact sub_eq_zero.mp ((Submodule.mem_bot F).mp (hdisjKL ▸ ⟨hKmem, hLmem⟩))
    have hF2 : F2.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
      have haK := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
      have hbK := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
      have haL := (Finset.mem_filter.mp ha).2
      have hbL := (Finset.mem_filter.mp hb).2
      have hKmem : a - b ∈ K := sub_mem_of_mkQ_eq ((haK).trans (hbK).symm)
      have hLmem : a - b ∈ L := sub_mem_of_mkQ_eq ((haL).trans (hbL).symm)
      exact sub_eq_zero.mp ((Submodule.mem_bot F).mp (hdisjKL ▸ ⟨hKmem, hLmem⟩))
    calc fiberCard S' K c ≤ (F1 ∪ F2).card := Finset.card_le_card hsub
      _ ≤ F1.card + F2.card := Finset.card_union_le F1 F2
      _ ≤ 2 := by omega
  by_cases hKU : K ≤ U
  · -- K ≤ U: Q points lie in different K-cosets from S'
    rw [deltaEll_le_iff]
    intro T hTsub hTcard
    have hfib_S : ∀ c, fiberCard S K c = fiberCard S' K c + fiberCard Q K c := by
      intro c
      unfold fiberCard
      have hpart : S.filter (fun p => K.mkQ p = c) =
          S'.filter (fun p => K.mkQ p = c) ∪ Q.filter (fun p => K.mkQ p = c) := by
        ext p; simp only [Finset.mem_filter, Finset.mem_union, S', Q]
        tauto
      rw [hpart, Finset.card_union_of_disjoint]
      rw [Finset.disjoint_left]; intro p hp1 hp2
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp2).1).2
        (Finset.mem_filter.mp (Finset.mem_filter.mp hp1).1).2
    have hdisj_fib : ∀ c, fiberCard S' K c = 0 ∨ fiberCard Q K c = 0 := by
      intro c
      by_contra h
      push Not at h
      obtain ⟨p₁, hp₁⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h.1)
      obtain ⟨p₂, hp₂⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h.2)
      have h1U := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2
      have h2U := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).2
      have h1c := (Finset.mem_filter.mp hp₁).2
      have h2c := (Finset.mem_filter.mp hp₂).2
      have hKmem : p₂ - p₁ ∈ K := sub_mem_of_mkQ_eq ((h2c).trans (h1c).symm)
      have : p₂ - x₀ = (p₂ - p₁) + (p₁ - x₀) := by abel
      exact h2U (this ▸ U.add_mem (hKU hKmem) h1U)
    have hle1 : ∀ c ∈ T, fiberCard S K c - 1 ≤ 1 := by
      intro c _
      rw [hfib_S c]
      rcases hdisj_fib c with h0 | h0
      · rw [h0, zero_add]
        have h1 : fiberCard Q K c ≤ Q.card := Finset.card_filter_le _ _
        have h2 : Q.card ≤ 2 := hout
        omega
      · rw [h0, add_zero]
        have := hS'_fib c; omega
    calc ∑ c ∈ T, (fiberCard S K c - 1) ≤ ∑ _c ∈ T, 1 := Finset.sum_le_sum hle1
      _ = T.card := by simp
      _ ≤ 2 := hTcard
  · -- K ≰ U: K ⊓ U = ⊥, so Δ_2(S' mod K) = 0; adding ≤ 2 points of Q gives Δ_2(S mod K) ≤ 2!
    have hdisjKU : K ⊓ U = ⊥ := by
      by_contra hnb
      have hpos : 0 < finrank F ↥(K ⊓ U) :=
        (Module.finrank_pos_iff (R := F)).mpr (Submodule.nontrivial_iff_ne_bot.mpr hnb)
      have hle : finrank F ↥(K ⊓ U) ≤ 1 := by
        have := Submodule.finrank_mono (inf_le_left : K ⊓ U ≤ K); omega
      have h1 : K ⊓ U = K := Submodule.eq_of_le_of_finrank_eq (K := F) (V := V) inf_le_left (by omega)
      exact hKU (h1 ▸ inf_le_right)
    have h0 : deltaEll 2 S' K = 0 := by
      rw [deltaEll_eq_inf_of_subset_coset 2 S' x₀ U K (fun p hp => (Finset.mem_filter.mp hp).2), hdisjKU]
      have := deltaEll_le_deltaInf 2 S' (⊥ : Submodule F V)
      unfold deltaInf at this
      have hinj : Function.Injective (⊥ : Submodule F V).mkQ := fun a b hab =>
        sub_eq_zero.mp ((Submodule.mem_bot F).mp (sub_mem_of_mkQ_eq hab))
      rw [Finset.card_image_of_injective _ hinj] at this; omega
    -- Induction on Q (at most 2 points)
    have hSQ : S = S' ∪ Q := by ext p; simp [S', Q]; tauto
    rw [hSQ]
    have hadd : ∀ (A B : Finset V), deltaEll 2 (A ∪ B) K ≤ deltaEll 2 A K + B.card := by
      intro A B
      induction B using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.union_insert, Finset.card_insert_of_notMem ha]
        exact le_trans (deltaEll_insert_le 2 (A ∪ s) a K) (by omega)
    exact le_trans (hadd S' Q) (by dsimp [Q]; omega)

/-- Helper: if `S` lies in `V` (`dim V = 3`, `affDim F S = 3`) and a 1D line `L` has
`Δ_2(S mod L) ≥ t` (`t ≥ 1`), then there exists a 2D affine plane `x₀ + U` (`L ≤ U`, `dim U = 2`)
containing `m₁ ≥ t + 2` points of `S` (and `m₁ < S.card`). Moreover, if `m₁ = t + 2`, then all
points of `S ∩ (x₀ + U)` lie on at most two parallel `L`-lines. -/
lemma exists_plane_of_deltaEll_two_ge {S : Finset V} {L : Submodule F V} {t : ℕ}
    (hV : finrank F V = 3) (hd : affDim F S = 3) (hL : finrank F L = 1)
    (ht : 1 ≤ t) (hge : t ≤ deltaEll 2 S L) :
    letI := Classical.decEq V
    ∃ (x₀ : V) (U : Submodule F V), L ≤ U ∧ finrank F U = 2 ∧
      t + 2 ≤ (S.filter (fun p => p - x₀ ∈ U)).card ∧
      (S.filter (fun p => p - x₀ ∈ U)).card < S.card ∧
      ((S.filter (fun p => p - x₀ ∈ U)).card = t + 2 →
        ∃ q₁ q₂ : V ⧸ L, ∀ p ∈ S, p - x₀ ∈ U → L.mkQ p = q₁ ∨ L.mkQ p = q₂) := by
  classical
  have hlt_card : ∀ (x₀ : V) (U : Submodule F V), finrank F U = 2 →
      (S.filter (fun p => p - x₀ ∈ U)).card < S.card := by
    intro x₀ U hU2
    by_contra hge_c
    have heq : S.filter (fun p => p - x₀ ∈ U) = S :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
    have hsub : affDiffSpan F S ≤ U := Submodule.span_le.mpr (by
      rintro v ⟨p, hp, q, hq, rfl⟩
      have hpU := (Finset.mem_filter.mp (heq.symm ▸ hp)).2
      have hqU := (Finset.mem_filter.mp (heq.symm ▸ hq)).2
      have : p - q = (p - x₀) - (q - x₀) := by abel
      exact this ▸ U.sub_mem hpU hqU)
    have := Submodule.finrank_mono hsub; unfold affDim at hd; omega
  obtain ⟨q₁, q₂, hfib⟩ := exists_two_fibers_of_deltaEll_two_ge ht hge
  rcases hfib with htwo | hone
  · have hsub_ne : (S.filter (fun p => L.mkQ p = q₁ ∨ L.mkQ p = q₂)).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨x₀, U, hLU, hU2, hUmem⟩ := two_cosets_in_plane hL hV hsub_ne
    have hsub_le : S.filter (fun p => L.mkQ p = q₁ ∨ L.mkQ p = q₂) ⊆ S.filter (fun p => p - x₀ ∈ U) :=
      fun p hp => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,
        hUmem p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2⟩
    have hcard_ge : t + 2 ≤ (S.filter (fun p => p - x₀ ∈ U)).card :=
      le_trans htwo (Finset.card_le_card hsub_le)
    refine ⟨x₀, U, hLU, hU2, hcard_ge, hlt_card x₀ U hU2, fun heq_c => ⟨q₁, q₂, fun p hp hpU => ?_⟩⟩
    have hset_eq : S.filter (fun p => L.mkQ p = q₁ ∨ L.mkQ p = q₂) = S.filter (fun p => p - x₀ ∈ U) :=
      Finset.eq_of_subset_of_card_le hsub_le (by omega)
    have hmem : p ∈ S.filter (fun p => L.mkQ p = q₁ ∨ L.mkQ p = q₂) :=
      hset_eq.symm ▸ Finset.mem_filter.mpr ⟨hp, hpU⟩
    exact (Finset.mem_filter.mp hmem).2
  · -- One L-coset q₁ has ≥ t + 1 points; pick x₁ ∈ S outside q₁ (exists since affDim F S = 3)
    obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < (S.filter (fun p => L.mkQ p = q₁)).card)
    have hx₀q : L.mkQ x₀ = q₁ := (Finset.mem_filter.mp hx₀).2
    have hex_out : ∃ x₁ ∈ S, L.mkQ x₁ ≠ q₁ := by
      by_contra hall; push Not at hall
      have hsub : affDiffSpan F S ≤ L := Submodule.span_le.mpr (by
        rintro v ⟨p, hp, q, hq, rfl⟩
        exact sub_mem_of_mkQ_eq ((hall p hp).trans (hall q hq).symm))
      have := Submodule.finrank_mono hsub; unfold affDim at hd; omega
    rcases hex_out with ⟨x₁, hx₁S, hx₁ne⟩
    let q₂' := L.mkQ x₁
    have htwo' : t + 2 ≤ (S.filter (fun p => L.mkQ p = q₁ ∨ L.mkQ p = q₂')).card := by
      have hsub1 : insert x₁ (S.filter (fun p => L.mkQ p = q₁)) ⊆
          S.filter (fun p => L.mkQ p = q₁ ∨ L.mkQ p = q₂') := by
        intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hp1
        · exact Finset.mem_filter.mpr ⟨hx₁S, Or.inr rfl⟩
        · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp1).1, Or.inl (Finset.mem_filter.mp hp1).2⟩
      have hx₁_not : x₁ ∉ S.filter (fun p => L.mkQ p = q₁) := fun h => hx₁ne (Finset.mem_filter.mp h).2
      have := Finset.card_le_card hsub1
      rw [Finset.card_insert_of_notMem hx₁_not] at this
      omega
    obtain ⟨y₀, U, hLU, hU2, hUmem⟩ := two_cosets_in_plane (q₁ := q₁) (q₂ := q₂') hL hV
      (Finset.card_pos.mp (by omega : 0 < (S.filter (fun p => L.mkQ p = q₁ ∨ L.mkQ p = q₂')).card))
    have hsub_le : S.filter (fun p => L.mkQ p = q₁ ∨ L.mkQ p = q₂') ⊆ S.filter (fun p => p - y₀ ∈ U) :=
      fun p hp => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,
        hUmem p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2⟩
    have hcard_ge : t + 2 ≤ (S.filter (fun p => p - y₀ ∈ U)).card :=
      le_trans htwo' (Finset.card_le_card hsub_le)
    refine ⟨y₀, U, hLU, hU2, hcard_ge, hlt_card y₀ U hU2, fun heq_c => ⟨q₁, q₂', fun p hp hpU => ?_⟩⟩
    have hset_eq : S.filter (fun p => L.mkQ p = q₁ ∨ L.mkQ p = q₂') = S.filter (fun p => p - y₀ ∈ U) :=
      Finset.eq_of_subset_of_card_le hsub_le (by omega)
    have hmem : p ∈ S.filter (fun p => L.mkQ p = q₁ ∨ L.mkQ p = q₂') :=
      hset_eq.symm ▸ Finset.mem_filter.mpr ⟨hp, hpU⟩
    exact (Finset.mem_filter.mp hmem).2

/-- Helper: if `S` has `S' = S ∩ (x₀ + U)` of cardinality `S.card - 1` (`≥ 3`), `finrank V = 3`,
`finrank U = 2`, then Lemma 4(2) gives a `DualCert F 2 S` of cost `≤ S.card` with `λ_V = 1`. -/
lemma dual_of_plane_codim_one {S : Finset V} {x₀ : V} {U : Submodule F V}
    (hV : finrank F V = 3) (hU : finrank F U = 2)
    (hcard : (S.filter (fun p => p - x₀ ∈ U)).card + 1 = S.card) (hm3 : 3 ≤ S.card - 1) :
    ∃ D : DualCert F 2 S, D.cost ≤ (S.card : ℝ) ∧ ∃ jV : Fin D.J, D.U jV = ⊤ ∧ D.lam jV = 1 := by
  classical
  let S' := S.filter (fun p => p - x₀ ∈ U)
  let Q := S.filter (fun p => p - x₀ ∉ U)
  have hQ1 : Q.card = 1 := by
    have := Finset.card_filter_add_card_filter_not (s := S) (p := fun p => p - x₀ ∈ U)
    dsimp [S', Q] at hcard ⊢; omega
  obtain ⟨q, hQeq⟩ := Finset.card_eq_one.mp hQ1
  have hqQ : q ∈ Q := hQeq.symm ▸ Finset.mem_singleton_self q
  have hqS : q ∈ S := (Finset.mem_filter.mp hqQ).1
  have hq_notU : q - x₀ ∉ U := (Finset.mem_filter.mp hqQ).2
  have hSeq : insert q S' = S := by
    ext p; simp only [Finset.mem_insert, S', Finset.mem_filter]
    constructor
    · rintro (rfl | ⟨hp, _⟩); exact hqS; exact hp
    · intro hp
      by_cases hpU : p - x₀ ∈ U
      · exact Or.inr ⟨hp, hpU⟩
      · left; exact Finset.mem_singleton.mp (hQeq ▸ Finset.mem_filter.mpr ⟨hp, hpU⟩)
  obtain ⟨D, _, hDcost, jV, hjVU, hjVlam⟩ :=
    lemma_2d_lift_part2 hV hU (fun p hp => (Finset.mem_filter.mp hp).2) hq_notU (show 3 ≤ S'.card by dsimp [S']; omega)
  let D' : DualCert F 2 S := ⟨D.J, D.U, D.lam, D.hlam_nonneg, fun K => by
    have hdeq : deltaEll 2 S K = deltaEll 2 (insert q S') K := congrArg (fun X => deltaEll 2 X K) hSeq.symm
    rw [hdeq]; exact D.hcover K⟩
  refine ⟨D', ?_, jV, hjVU, hjVlam⟩
  have hcost_eq : D'.cost = D.cost := rfl
  have hcard_r : (S'.card : ℝ) + 1 = (S.card : ℝ) := by exact_mod_cast hcard
  linarith

/-- Helper: `Δ_2(S mod ⊥) = 0`. -/
lemma deltaEll_two_bot (S : Finset V) : deltaEll 2 S (⊥ : Submodule F V) = 0 := by
  classical
  have := deltaEll_le_deltaInf 2 S (⊥ : Submodule F V)
  unfold deltaInf at this
  have hinj : Function.Injective (⊥ : Submodule F V).mkQ := fun a b hab =>
    sub_eq_zero.mp ((Submodule.mem_bot F).mp (sub_mem_of_mkQ_eq hab))
  rw [Finset.card_image_of_injective _ hinj] at this; omega

/-- Helper: if `finrank F K < affDim F S`, then `Δ_2(S mod K) ≤ S.card - 2`. -/
lemma deltaEll_two_le_card_sub_two_of_lt_affDim {S : Finset V} {K : Submodule F V}
    (hlt : finrank F K < affDim F S) : deltaEll 2 S K ≤ S.card - 2 := by
  classical
  have him : 2 ≤ (S.image K.mkQ).card := by
    by_contra hlt2; push Not at hlt2
    have hsub : affDiffSpan F S ≤ K := Submodule.span_le.mpr (by
      rintro v ⟨p, hp, q, hq, rfl⟩
      exact sub_mem_of_mkQ_eq (Finset.card_le_one.mp (by omega) _ (Finset.mem_image_of_mem _ hp) _
        (Finset.mem_image_of_mem _ hq)))
    have := Submodule.finrank_mono hsub; unfold affDim at hlt; omega
  have := deltaEll_le_deltaInf 2 S K; unfold deltaInf at this; omega

/-- **Appendix B, Item 1**: `(m, d₀) = (6, 3)` has `C_BL(2, S) ≤ 6`. -/
theorem appendix_b_6_3 {S : Finset V} (hV : finrank F V = 3) (hm : S.card = 6)
    (hd : affDim F S = 3) : CBL (F := F) 2 S ≤ 6 := by
  classical
  by_cases hall : ∀ K : Submodule F V, finrank F K = 1 → deltaEll 2 S K ≤ 2
  · let D : DualCert F 2 S := {
      J := 1, U := fun _ => ⊤, lam := fun _ => 2, hlam_nonneg := fun _ => by norm_num
      hcover := fun K => by
        rw [Fin.sum_univ_one, inf_top_eq]
        have hKle : finrank F K ≤ 3 := by have := Submodule.finrank_le K; omega
        interval_cases hKd : finrank F K
        · rw [Submodule.finrank_eq_zero.mp hKd, deltaEll_two_bot]; norm_num
        · have := hall K hKd; have h_r := Nat.cast_le (α := ℝ).mpr (this); push_cast at h_r ⊢; linarith
        · have := deltaEll_two_le_card_sub_two_of_lt_affDim (by omega : finrank F K < affDim F S)
          have h_r := Nat.cast_le (α := ℝ).mpr ((by omega : deltaEll 2 S K ≤ 4)); push_cast at h_r ⊢; linarith
        · have := deltaEll_le_card_sub_one 2 S K
          have h_r := Nat.cast_le (α := ℝ).mpr ((by omega : deltaEll 2 S K ≤ 5)); push_cast at h_r ⊢; linarith
    }
    have hcost : D.cost = 6 := by unfold DualCert.cost; rw [Fin.sum_univ_one]; simp [D, finrank_top, hV]; norm_num
    exact hcost ▸ cbl_le_of_dual D
  · push Not at hall
    obtain ⟨L, hL1, hLge3⟩ := hall
    obtain ⟨x₀, U, _, hU2, hge5, hlt6, _⟩ :=
      exists_plane_of_deltaEll_two_ge hV hd hL1 (by omega : 1 ≤ 3) hLge3
    obtain ⟨D, hDcost, _⟩ := dual_of_plane_codim_one (S := S) (x₀ := x₀) hV hU2 (by omega) (by omega)
    exact le_trans (cbl_le_of_dual D) (by rw [hm] at hDcost; norm_num at hDcost; exact hDcost)

/-- **Appendix B, Item 2**: `(m, d₀) = (7, 3)` admits a dual certificate of cost `≤ 8` with `λ_V ≥ 1`
(hence `C_BL(2, S) ≤ 8` and reusable in `(8, 4)` Case B). -/
theorem appendix_b_7_3_dual {S : Finset V} (hV : finrank F V = 3) (hm : S.card = 7)
    (hd : affDim F S = 3) :
    ∃ D : DualCert F 2 S, D.cost ≤ 8 ∧ ∃ jV : Fin D.J, D.U jV = ⊤ ∧ 1 ≤ D.lam jV := by
  classical
  by_cases hall : ∀ K : Submodule F V, finrank F K = 1 → deltaEll 2 S K ≤ 2
  · let D : DualCert F 2 S := {
      J := 1, U := fun _ => ⊤, lam := fun _ => (5 : ℝ) / 2, hlam_nonneg := fun _ => by norm_num
      hcover := fun K => by
        rw [Fin.sum_univ_one, inf_top_eq]
        have hKle : finrank F K ≤ 3 := by have := Submodule.finrank_le K; omega
        interval_cases hKd : finrank F K
        · rw [Submodule.finrank_eq_zero.mp hKd, deltaEll_two_bot]; norm_num
        · have := hall K hKd; have h_r := Nat.cast_le (α := ℝ).mpr (this); push_cast at h_r ⊢; linarith
        · have := deltaEll_two_le_card_sub_two_of_lt_affDim (by omega : finrank F K < affDim F S)
          have h_r := Nat.cast_le (α := ℝ).mpr ((by omega : deltaEll 2 S K ≤ 5)); push_cast at h_r ⊢; linarith
        · have := deltaEll_le_card_sub_one 2 S K
          have h_r := Nat.cast_le (α := ℝ).mpr ((by omega : deltaEll 2 S K ≤ 6)); push_cast at h_r ⊢; linarith
    }
    have hcost : D.cost ≤ 8 := by unfold DualCert.cost; rw [Fin.sum_univ_one]; simp [D, finrank_top, hV]; norm_num
    exact ⟨D, hcost, 0, rfl, by dsimp [D]; norm_num⟩
  · push Not at hall
    obtain ⟨L, hL1, hLge3⟩ := hall
    obtain ⟨x₀, U, hLU, hU2, hge5, hlt7, htwo_lines⟩ :=
      exists_plane_of_deltaEll_two_ge hV hd hL1 (by omega : 1 ≤ 3) hLge3
    by_cases hm6 : (S.filter (fun p => p - x₀ ∈ U)).card = 6
    · obtain ⟨D, hDcost, jV, hjVU, hjVlam⟩ := dual_of_plane_codim_one (S := S) (x₀ := x₀) hV hU2 (by omega) (by omega)
      refine ⟨D, ?_, jV, hjVU, by linarith⟩
      rw [hm] at hDcost; norm_num at hDcost; linarith
    · have hm5 : (S.filter (fun p => p - x₀ ∈ U)).card = 5 := by omega
      obtain ⟨q₁, q₂, hplane⟩ := htwo_lines hm5
      have hout : (S.filter (fun p => p - x₀ ∉ U)).card = 2 := by
        have := Finset.card_filter_add_card_filter_not (s := S) (p := fun p => p - x₀ ∈ U)
        omega
      -- Dual certificate: λ_L = 2, λ_V = 2 (cost 2 + 6 = 8, λ_V = 2 ≥ 1)
      let D : DualCert F 2 S := {
        J := 2
        U := fun j => if j = (0 : Fin 2) then L else ⊤
        lam := fun _ => 2
        hlam_nonneg := fun _ => by norm_num
        hcover := fun K => by
          rw [Fin.sum_univ_two]; have h0f : finrank F ↥(K ⊓ (if (0 : Fin 2) = 0 then L else ⊤)) = finrank F ↥(K ⊓ L) := rfl
          have h1f : finrank F ↥(K ⊓ (if (1 : Fin 2) = 0 then L else ⊤)) = finrank F K := by change finrank F ↥(K ⊓ ⊤) = finrank F K; rw [inf_top_eq]
          rw [h0f, h1f]
          have hKle : finrank F K ≤ 3 := by have := Submodule.finrank_le K; omega
          interval_cases hKd : finrank F K
          · rw [Submodule.finrank_eq_zero.mp hKd, deltaEll_two_bot]; norm_num
          · by_cases hKL : K = L
            · subst hKL
              rw [inf_idem, hL1]
              -- Δ_2(S mod L) ≤ 4: if ≥ 5, exists_plane_of_deltaEll_two_ge would give ≥ 7 points in a 2D plane (impossible!)
              have hle4 : deltaEll 2 S K ≤ 4 := by
                by_contra hgt4
                have := exists_plane_of_deltaEll_two_ge hV hd hL1 (by omega : 1 ≤ 5) (by omega)
                rcases this with ⟨_, _, _, _, hge7, hlt7', _⟩; omega
              have h_r := Nat.cast_le (α := ℝ).mpr (hle4); push_cast at h_r ⊢; linarith
            · have hle2 := deltaEll_two_le_two_of_two_lines_plus_two hL1 hLU hplane (by omega) hKd hKL
              have hnn : (0 : ℝ) ≤ 2 * (finrank F ↥(K ⊓ L) : ℝ) := by positivity
              have h_r := Nat.cast_le (α := ℝ).mpr (hle2); push_cast at h_r ⊢; linarith
          · by_cases hLK : L ≤ K
            · rw [inf_eq_right.mpr hLK, hL1]
              have := deltaEll_two_le_card_sub_two_of_lt_affDim (by omega : finrank F K < affDim F S)
              have h_r := Nat.cast_le (α := ℝ).mpr ((by omega : deltaEll 2 S K ≤ 5)); push_cast at h_r ⊢; linarith
            · -- 2D K not containing L: K' := K ⊓ U is 1D ≠ L!
              have hK'_dim : finrank F ↥(K ⊓ U) = 1 := by
                have hsup : K ⊔ U = ⊤ := by
                  have hneU : K ≠ U := fun h => hLK (h ▸ hLU)
                  have hlt : finrank F U < finrank F ↥(K ⊔ U) :=
                    Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne le_sup_right (fun h =>
                      hneU (Submodule.eq_of_le_of_finrank_eq (K := F) (V := V) (le_sup_left.trans h.symm.le) (by omega))))
                  exact Submodule.eq_top_of_finrank_eq (by have := Submodule.finrank_le (K ⊔ U); omega)
                have hmod := Submodule.finrank_sup_add_finrank_inf_eq K U
                rw [hsup, finrank_top] at hmod; omega
              have hK'_neL : K ⊓ U ≠ L := fun h => hLK (h ▸ inf_le_left)
              -- Δ_2(S mod K) ≤ Δ_2(S' mod (K ⊓ U)) + 2 ≤ 2 + 2 = 4
              let S' := S.filter (fun p => p - x₀ ∈ U)
              let Q := S.filter (fun p => p - x₀ ∉ U)
              have hSQ : S = S' ∪ Q := by ext p; simp [S', Q]; tauto
              have hadd : ∀ (A B : Finset V), deltaEll 2 (A ∪ B) K ≤ deltaEll 2 A K + B.card := by
                intro A B
                induction B using Finset.induction_on with
                | empty => simp
                | insert a s ha ih =>
                  rw [Finset.union_insert, Finset.card_insert_of_notMem ha]
                  exact le_trans (deltaEll_insert_le 2 (A ∪ s) a K) (by omega)
              have hS'_le2 : deltaEll 2 S' (K ⊓ U) ≤ 2 := by
                have := deltaEll_two_le_two_of_two_lines_plus_two (S := S') hL1 hLU
                  (fun p hp hpU => hplane p (Finset.mem_filter.mp hp).1 hpU)
                  (by
                    have he : S'.filter (fun p => p - x₀ ∉ U) = ∅ :=
                      Finset.filter_eq_empty_iff.mpr fun p hp => not_not.mpr (Finset.mem_filter.mp hp).2
                    rw [he]; simp) hK'_dim hK'_neL
                exact this
              have hle4 : deltaEll 2 S K ≤ 4 := by
                calc deltaEll 2 S K = deltaEll 2 (S' ∪ Q) K := by rw [hSQ]
                  _ ≤ deltaEll 2 S' K + Q.card := hadd S' Q
                  _ = deltaEll 2 S' (K ⊓ U) + Q.card := by
                      rw [deltaEll_eq_inf_of_subset_coset 2 S' x₀ U K (fun p hp => (Finset.mem_filter.mp hp).2)]
                  _ ≤ 4 := by dsimp [Q]; omega
              have hnn : (0 : ℝ) ≤ 2 * (finrank F ↥(K ⊓ L) : ℝ) := by positivity
              have h_r := Nat.cast_le (α := ℝ).mpr (hle4); push_cast at h_r ⊢; linarith
          · have := deltaEll_le_card_sub_one 2 S K
            have hnn : (0 : ℝ) ≤ 2 * (finrank F ↥(K ⊓ L) : ℝ) := by positivity
            have h_r := Nat.cast_le (α := ℝ).mpr ((by omega : deltaEll 2 S K ≤ 6)); push_cast at h_r ⊢; linarith
      }
      have hcost : D.cost = 8 := by
        unfold DualCert.cost; rw [Fin.sum_univ_two]
        have h0f : finrank F ↥(D.U 0) = 1 := hL1
        have h1f : finrank F ↥(D.U 1) = finrank F V := by change finrank F ↥(⊤ : Submodule F V) = finrank F V; rw [finrank_top]
        rw [h0f, h1f, hV]; dsimp only [D]; norm_num
      exact ⟨D, by linarith, 1, by change (if (1 : Fin 2) = 0 then L else ⊤) = ⊤; exact if_neg (by decide), by change (2 : ℝ) ≥ 1; norm_num⟩

/-- **Appendix B, Item 3**: `(m, d₀) = (8, 3)` has `C_BL(2, S) ≤ 9`. -/
theorem appendix_b_8_3 {S : Finset V} (hV : finrank F V = 3) (hm : S.card = 8)
    (hd : affDim F S = 3) : CBL (F := F) 2 S ≤ 9 := by
  classical
  by_cases hall : ∀ K : Submodule F V, finrank F K = 1 → deltaEll 2 S K ≤ 3
  · let D : DualCert F 2 S := {
      J := 1, U := fun _ => ⊤, lam := fun _ => 3, hlam_nonneg := fun _ => by norm_num
      hcover := fun K => by
        rw [Fin.sum_univ_one, inf_top_eq]
        have hKle : finrank F K ≤ 3 := by have := Submodule.finrank_le K; omega
        interval_cases hKd : finrank F K
        · rw [Submodule.finrank_eq_zero.mp hKd, deltaEll_two_bot]; norm_num
        · have := hall K hKd; have h_r := Nat.cast_le (α := ℝ).mpr (this); push_cast at h_r ⊢; linarith
        · have := deltaEll_two_le_card_sub_two_of_lt_affDim (by omega : finrank F K < affDim F S)
          have h_r := Nat.cast_le (α := ℝ).mpr ((by omega : deltaEll 2 S K ≤ 6)); push_cast at h_r ⊢; linarith
        · have := deltaEll_le_card_sub_one 2 S K
          have h_r := Nat.cast_le (α := ℝ).mpr ((by omega : deltaEll 2 S K ≤ 7)); push_cast at h_r ⊢; linarith
    }
    have hcost : D.cost = 9 := by unfold DualCert.cost; rw [Fin.sum_univ_one]; simp [D, finrank_top, hV]; norm_num
    exact hcost ▸ cbl_le_of_dual D
  · push Not at hall
    obtain ⟨L, hL1, hLge4⟩ := hall
    obtain ⟨x₀, U, hLU, hU2, hge6, hlt8, htwo_lines⟩ :=
      exists_plane_of_deltaEll_two_ge hV hd hL1 (by omega : 1 ≤ 4) hLge4
    by_cases hm7 : (S.filter (fun p => p - x₀ ∈ U)).card = 7
    · obtain ⟨D, hDcost, _⟩ := dual_of_plane_codim_one (S := S) (x₀ := x₀) hV hU2 (by omega) (by omega)
      exact le_trans (cbl_le_of_dual D) (by rw [hm] at hDcost; norm_num at hDcost; linarith)
    · have hm6 : (S.filter (fun p => p - x₀ ∈ U)).card = 6 := by omega
      obtain ⟨q₁, q₂, hplane⟩ := htwo_lines hm6
      have hout : (S.filter (fun p => p - x₀ ∉ U)).card = 2 := by
        have := Finset.card_filter_add_card_filter_not (s := S) (p := fun p => p - x₀ ∈ U)
        omega
      -- Dual certificate: λ_L = 3, λ_V = 2 (cost 3 + 6 = 9)
      let D : DualCert F 2 S := {
        J := 2
        U := fun j => if j = (0 : Fin 2) then L else ⊤
        lam := fun j => if j = (0 : Fin 2) then 3 else 2
        hlam_nonneg := fun j => by fin_cases j <;> norm_num
        hcover := fun K => by
          rw [Fin.sum_univ_two]; have h0f : finrank F ↥(K ⊓ (if (0 : Fin 2) = 0 then L else ⊤)) = finrank F ↥(K ⊓ L) := rfl
          have h1f : finrank F ↥(K ⊓ (if (1 : Fin 2) = 0 then L else ⊤)) = finrank F K := by change finrank F ↥(K ⊓ ⊤) = finrank F K; rw [inf_top_eq]
          rw [h0f, h1f]
          have hKle : finrank F K ≤ 3 := by have := Submodule.finrank_le K; omega
          interval_cases hKd : finrank F K
          · rw [Submodule.finrank_eq_zero.mp hKd, deltaEll_two_bot]; norm_num
          · by_cases hKL : K = L
            · subst hKL; rw [inf_idem, hL1]
              have hle5 : deltaEll 2 S K ≤ 5 := by
                by_contra hgt5
                rcases exists_plane_of_deltaEll_two_ge hV hd hL1 (by omega : 1 ≤ 6) (by omega) with
                  ⟨_, _, _, _, hge8, hlt8', _⟩; omega
              have h_r := Nat.cast_le (α := ℝ).mpr (hle5); push_cast at h_r ⊢; linarith
            · have hle2 := deltaEll_two_le_two_of_two_lines_plus_two hL1 hLU hplane (by omega) hKd hKL
              have hnn : (0 : ℝ) ≤ 3 * (finrank F ↥(K ⊓ L) : ℝ) := by positivity
              have h_r := Nat.cast_le (α := ℝ).mpr (hle2); push_cast at h_r ⊢; linarith
          · by_cases hLK : L ≤ K
            · rw [inf_eq_right.mpr hLK, hL1]
              have := deltaEll_two_le_card_sub_two_of_lt_affDim (by omega : finrank F K < affDim F S)
              have h_r := Nat.cast_le (α := ℝ).mpr ((by omega : deltaEll 2 S K ≤ 6)); push_cast at h_r ⊢; linarith
            · have hK'_dim : finrank F ↥(K ⊓ U) = 1 := by
                have hsup : K ⊔ U = ⊤ := by
                  have hneU : K ≠ U := fun h => hLK (h ▸ hLU)
                  have hlt : finrank F U < finrank F ↥(K ⊔ U) :=
                    Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne le_sup_right (fun h =>
                      hneU (Submodule.eq_of_le_of_finrank_eq (K := F) (V := V) (le_sup_left.trans h.symm.le) (by omega))))
                  exact Submodule.eq_top_of_finrank_eq (by have := Submodule.finrank_le (K ⊔ U); omega)
                have hmod := Submodule.finrank_sup_add_finrank_inf_eq K U
                rw [hsup, finrank_top] at hmod; omega
              have hK'_neL : K ⊓ U ≠ L := fun h => hLK (h ▸ inf_le_left)
              let S' := S.filter (fun p => p - x₀ ∈ U)
              let Q := S.filter (fun p => p - x₀ ∉ U)
              have hSQ : S = S' ∪ Q := by ext p; simp [S', Q]; tauto
              have hadd : ∀ (A B : Finset V), deltaEll 2 (A ∪ B) K ≤ deltaEll 2 A K + B.card := by
                intro A B
                induction B using Finset.induction_on with
                | empty => simp
                | insert a s ha ih =>
                  rw [Finset.union_insert, Finset.card_insert_of_notMem ha]
                  exact le_trans (deltaEll_insert_le 2 (A ∪ s) a K) (by omega)
              have hS'_le2 : deltaEll 2 S' (K ⊓ U) ≤ 2 :=
                deltaEll_two_le_two_of_two_lines_plus_two (S := S') hL1 hLU
                  (fun p hp hpU => hplane p (Finset.mem_filter.mp hp).1 hpU)
                  (by rw [Finset.filter_eq_empty_iff.mpr (fun p hp => not_not.mpr (Finset.mem_filter.mp hp).2)]; simp)
                  hK'_dim hK'_neL
              have hle4 : deltaEll 2 S K ≤ 4 := by
                calc deltaEll 2 S K = deltaEll 2 (S' ∪ Q) K := by rw [hSQ]
                  _ ≤ deltaEll 2 S' K + Q.card := hadd S' Q
                  _ = deltaEll 2 S' (K ⊓ U) + Q.card := by
                      rw [deltaEll_eq_inf_of_subset_coset 2 S' x₀ U K (fun p hp => (Finset.mem_filter.mp hp).2)]
                  _ ≤ 4 := by dsimp [Q]; omega
              have hnn : (0 : ℝ) ≤ 3 * (finrank F ↥(K ⊓ L) : ℝ) := by positivity
              have h_r := Nat.cast_le (α := ℝ).mpr (hle4); push_cast at h_r ⊢; linarith
          · have hKtop : K = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
            rw [hKtop, top_inf_eq, hL1]
            have := deltaEll_le_card_sub_one 2 S (⊤ : Submodule F V)
            have h_r := Nat.cast_le (α := ℝ).mpr ((by omega : deltaEll 2 S (⊤ : Submodule F V) ≤ 7)); push_cast at h_r ⊢; linarith
      }
      have hcost : D.cost = 9 := by
        unfold DualCert.cost; rw [Fin.sum_univ_two]
        have h0f : finrank F ↥(D.U 0) = 1 := hL1
        have h1f : finrank F ↥(D.U 1) = finrank F V := by change finrank F ↥(⊤ : Submodule F V) = finrank F V; rw [finrank_top]
        rw [h0f, h1f, hV]; dsimp only [D]; simp only [ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false]; norm_num
      exact hcost ▸ cbl_le_of_dual D

/-- **Appendix B, Item 4**: `(m, d₀) = (8, 4)` has `C_BL(2, S) ≤ 9`. -/
theorem appendix_b_8_4 {S : Finset V} (hV : finrank F V = 4) (hm : S.card = 8)
    (hd : affDim F S = 4) : CBL (F := F) 2 S ≤ 9 := by
  classical
  -- Helper: no 3D hyperplane can contain all 8 points (since affDim F S = 4)
  have hlt8_hyp : ∀ (x₀ : V) (W : Submodule F V), finrank F W = 3 →
      (S.filter (fun p => p - x₀ ∈ W)).card < 8 := by
    intro x₀ W hW3
    by_contra hge8
    have heq : S.filter (fun p => p - x₀ ∈ W) = S :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
    have hsub : affDiffSpan F S ≤ W := Submodule.span_le.mpr (by
      rintro v ⟨p, hp, q, hq, rfl⟩
      have hpW := (Finset.mem_filter.mp (heq.symm ▸ hp)).2
      have hqW := (Finset.mem_filter.mp (heq.symm ▸ hq)).2
      have : p - q = (p - x₀) - (q - x₀) := by abel
      exact this ▸ W.sub_mem hpW hqW)
    have := Submodule.finrank_mono hsub; unfold affDim at hd; omega
  -- Case B: some 3D affine hyperplane H = x₀ + W contains 7 points of S
  by_cases hCaseB : ∃ (x₀ : V) (W : Submodule F V), finrank F W = 3 ∧
      (S.filter (fun p => p - x₀ ∈ W)).card = 7
  · rcases hCaseB with ⟨x₀, W, hW3, hcard7⟩
    let S' := S.filter (fun p => p - x₀ ∈ W)
    let Q := S.filter (fun p => p - x₀ ∉ W)
    have hQ1 : Q.card = 1 := by
      have hcardS' : S'.card = 7 := hcard7
      have := Finset.card_filter_add_card_filter_not (s := S) (p := fun p => p - x₀ ∈ W)
      dsimp [S', Q] at hcardS' ⊢; omega
    obtain ⟨q, hQeq⟩ := Finset.card_eq_one.mp hQ1
    have hqQ : q ∈ Q := hQeq.symm ▸ Finset.mem_singleton_self q
    have hqS : q ∈ S := (Finset.mem_filter.mp hqQ).1
    have hq_notW : q - x₀ ∉ W := (Finset.mem_filter.mp hqQ).2
    have hSeq : insert q S' = S := by
      ext p; simp only [Finset.mem_insert, S', Finset.mem_filter]
      constructor
      · rintro (rfl | ⟨hp, _⟩); exact hqS; exact hp
      · intro hp
        by_cases hpW : p - x₀ ∈ W
        · exact Or.inr ⟨hp, hpW⟩
        · left; exact Finset.mem_singleton.mp (hQeq ▸ (Finset.mem_filter.mpr ⟨hp, hpW⟩ : p ∈ Q))
    -- Embed S' - x₀ into W (finrank W = 3, |S_W| = 7, affDim = 3) and apply appendix_b_7_3_dual
    let S_W : Finset W := S'.attach.image fun p =>
      ⟨p.val - x₀, (Finset.mem_filter.mp (show p.val ∈ S.filter (fun p => p - x₀ ∈ W) from p.property)).2⟩
    have hSW_card : S_W.card = 7 := by
      rw [Finset.card_image_of_injective _ (fun a b h => Subtype.ext (by
        have := congrArg Subtype.val h; dsimp at this; exact sub_left_injective this)),
        Finset.card_attach]
      exact hcard7
    have hSW_dim : affDim F S_W = 3 := by
      -- Map affDiffSpan F S_W into affDiffSpan F S via W.subtype; codim is at most 1 since S = insert q S'
      have hle3 : affDim F S_W ≤ 3 := by
        unfold affDim; have := Submodule.finrank_le (affDiffSpan F S_W); omega
      have hge3 : 3 ≤ affDim F S_W := by
        by_contra hlt3
        let A := (affDiffSpan F S_W).map W.subtype
        have hA_dim : finrank F A ≤ 2 := by
          have := LinearMap.finrank_range_of_inj (f := W.subtype.comp (affDiffSpan F S_W).subtype)
            (Subtype.val_injective.comp Subtype.val_injective)
          rw [LinearMap.range_comp, Submodule.range_subtype] at this
          dsimp [A]; unfold affDim at hlt3; omega
        have hS'_sub : ∀ p ∈ S', ∀ r ∈ S', p - r ∈ A := by
          intro p hp r hr
          refine ⟨⟨p - x₀, (Finset.mem_filter.mp hp).2⟩ - ⟨r - x₀, (Finset.mem_filter.mp hr).2⟩, ?_, ?_⟩
          · exact Submodule.subset_span ⟨_, Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨p, hp⟩),
              _, Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨r, hr⟩), rfl⟩
          · simp [sub_sub_sub_cancel_right]
        obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp (show 0 < S'.card by dsimp [S']; omega)
        have hsub : affDiffSpan F S ≤ A ⊔ Submodule.span F {q - p₀} := by
          apply Submodule.span_le.mpr
          rintro v ⟨a, ha, b, hb, rfl⟩
          rw [← hSeq] at ha hb
          rcases Finset.mem_insert.mp ha with haq | ha' <;>
            rcases Finset.mem_insert.mp hb with hbq | hb'
          · rw [haq, hbq, sub_self]; exact Submodule.zero_mem _
          · rw [haq]; have : q - b = (p₀ - b) + (q - p₀) := by abel
            rw [this]; exact Submodule.add_mem _ (Submodule.mem_sup_left (hS'_sub p₀ hp₀ b hb'))
              (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
          · rw [hbq]; have : a - q = (a - p₀) - (q - p₀) := by abel
            rw [this]; exact Submodule.sub_mem _ (Submodule.mem_sup_left (hS'_sub a ha' p₀ hp₀))
              (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
          · exact Submodule.mem_sup_left (hS'_sub a ha' b hb')
        have hsup_le : finrank F ↥(A ⊔ Submodule.span F {q - p₀}) ≤ 3 := by
          have := Submodule.finrank_sup_add_finrank_inf_eq A (Submodule.span F {q - p₀})
          have hsp : finrank F ↥(Submodule.span F {q - p₀}) ≤ 1 := finrank_span_singleton_le_one (F := F) _
          omega
        have := Submodule.finrank_mono hsub; unfold affDim at hd; omega
      omega
    obtain ⟨D_W, hDW_cost, jW, hjWU, hjWlam⟩ := appendix_b_7_3_dual hW3 hSW_card hSW_dim
    -- Pull D_W back to submodules of V contained in W, and lift via lift_dual_cert_one_point
    let U_V : Fin D_W.J → Submodule F V := fun j => (D_W.U j).map W.subtype
    have hUV_le : ∀ j, U_V j ≤ W := fun j => Submodule.map_subtype_le W (D_W.U j)
    have hUV_dim : ∀ j, finrank F ↥(U_V j) = finrank F ↥(D_W.U j) := fun j =>
      LinearEquiv.finrank_eq (Submodule.equivMapOfInjective W.subtype Subtype.val_injective (D_W.U j)).symm
    have hUV_top : U_V jW = W := by
      dsimp [U_V]; rw [hjWU, Submodule.map_top, Submodule.range_subtype]
    have hcov_W : ∀ K : Submodule F V, K ≤ W →
        (deltaEll 2 S' K : ℝ) ≤ ∑ j : Fin D_W.J, D_W.lam j * (finrank F ↥(K ⊓ U_V j) : ℝ) := by
      intro K hKW
      let K_W : Submodule F W := K.comap W.subtype
      have hdelta_eq : deltaEll 2 S' K = deltaEll 2 S_W K_W :=
        deltaEll_pullback_subspace (fun p hp => (Finset.mem_filter.mp hp).2)
      have hdim_eq : ∀ j : Fin D_W.J, finrank F ↥(K ⊓ U_V j) = finrank F ↥(K_W ⊓ D_W.U j) := by
        intro j
        have hmap : (K_W ⊓ D_W.U j).map W.subtype = K ⊓ U_V j := by
          ext v; simp only [Submodule.mem_map, Submodule.mem_inf, Submodule.mem_comap, U_V]
          constructor
          · rintro ⟨w, ⟨hwK, hwU⟩, rfl⟩; exact ⟨hwK, w, hwU, rfl⟩
          · rintro ⟨hvK, w, hwU, rfl⟩; exact ⟨w, ⟨hvK, hwU⟩, rfl⟩
        rw [← hmap]
        exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective W.subtype Subtype.val_injective _)).symm
      rw [hdelta_eq]
      simp_rw [hdim_eq]
      exact D_W.hcover K_W
    obtain ⟨D, _, hDcost, _⟩ := lift_dual_cert_one_point (ℓ := 2) (by omega : finrank F V = finrank F W + 1)
      (fun p hp => (Finset.mem_filter.mp hp).2) hq_notW D_W.J U_V D_W.lam hUV_le D_W.hlam_nonneg
      jW hUV_top hjWlam hcov_W
    let D' : DualCert F 2 S := ⟨D.J, D.U, D.lam, D.hlam_nonneg, fun K => by
    have hdeq : deltaEll 2 S K = deltaEll 2 (insert q S') K := congrArg (fun X => deltaEll 2 X K) hSeq.symm
    rw [hdeq]; exact D.hcover K⟩
    have hcost_le : D'.cost ≤ 9 := by
      change D.cost ≤ 9
      rw [hDcost]; simp_rw [hUV_dim]; unfold DualCert.cost at hDW_cost; linarith
    exact le_trans (cbl_le_of_dual D') hcost_le
  · -- Case A: no 3D affine hyperplane contains 7 points of S
    have hNo7 : ∀ (x₀ : V) (W : Submodule F V), finrank F W ≤ 3 →
        (S.filter (fun p => p - x₀ ∈ W)).card ≤ 6 := by
      intro x₀ W hWle
      by_contra hgt6; push Not at hgt6
      -- Extend W to a 3D subspace W' ≥ W
      have hexW' : ∃ W' : Submodule F V, W ≤ W' ∧ finrank F W' = 3 := by
        obtain ⟨W', hWW', hW'3⟩ : ∃ W' : Submodule F V, W ≤ W' ∧ finrank F W' = 3 := by
          -- Induct on 3 - finrank F W
          have hstep : ∀ k : ℕ, ∀ A : Submodule F V, finrank F A + k = 3 →
              ∃ W' : Submodule F V, A ≤ W' ∧ finrank F W' = 3 := by
            intro k
            induction k with
            | zero => intro A hA; exact ⟨A, le_rfl, by omega⟩
            | succ k ih =>
              intro A hA
              have hAne : A ≠ ⊤ := fun h => by rw [h, finrank_top] at hA; omega
              obtain ⟨v, hv⟩ : ∃ v : V, v ∉ A := by
                by_contra h; push Not at h; exact hAne (Submodule.eq_top_iff'.mpr h)
              let A1 := A ⊔ Submodule.span F {v}
              have hA1 : finrank F A1 = finrank F A + 1 := by
                have hdisj : A ⊓ Submodule.span F {v} = ⊥ := by
                  rw [Submodule.eq_bot_iff]; intro w ⟨hwA, hwsp⟩
                  rcases Submodule.mem_span_singleton.mp hwsp with ⟨c, rfl⟩
                  by_cases hc : c = 0; simp [hc]
                  exfalso; apply hv; have := A.smul_mem c⁻¹ hwA; rwa [inv_smul_smul₀ hc] at this
                have hmod := Submodule.finrank_sup_add_finrank_inf_eq A (Submodule.span F {v})
                have hv0 : v ≠ 0 := fun h => hv (h ▸ A.zero_mem)
                rw [hdisj, finrank_bot, finrank_span_singleton hv0] at hmod; omega
              obtain ⟨W', hA1W', hW'3⟩ := ih A1 (by omega)
              exact ⟨W', le_sup_left.trans hA1W', hW'3⟩
          exact hstep (3 - finrank F W) W (by omega)
        exact ⟨W', hWW', hW'3⟩
      rcases hexW' with ⟨W', hWW', hW'3⟩
      have hsub : S.filter (fun p => p - x₀ ∈ W) ⊆ S.filter (fun p => p - x₀ ∈ W') :=
        fun _ hp => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, hWW' (Finset.mem_filter.mp hp).2⟩
      have hge7 : 7 ≤ (S.filter (fun p => p - x₀ ∈ W')).card := le_trans (by omega) (Finset.card_le_card hsub)
      have hlt8 := hlt8_hyp x₀ W' hW'3
      exact hCaseB ⟨x₀, W', hW'3, by omega⟩
    -- Key consequence of Case A: every 2D plane U has Δ_2(S mod U) ≤ 4
    have h2D_le4 : ∀ U : Submodule F V, finrank F U = 2 → deltaEll 2 S U ≤ 4 := by
      intro U hU2
      by_contra hgt4; push Not at hgt4
      obtain ⟨q₁, q₂, hfib⟩ := exists_two_fibers_of_deltaEll_two_ge (S := S) (L := U) (by omega : 1 ≤ 5) (by omega)
      rcases hfib with h7 | h6
      · obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < (S.filter (fun p => U.mkQ p = q₁ ∨ U.mkQ p = q₂)).card)
        have hx₀q := (Finset.mem_filter.mp hx₀).2
        by_cases hex : ∃ x₁ ∈ S, (U.mkQ x₁ = q₁ ∨ U.mkQ x₁ = q₂) ∧ x₁ - x₀ ∉ U
        · rcases hex with ⟨x₁, _, hx₁q, hnotU⟩
          let W := U ⊔ Submodule.span F {x₁ - x₀}
          have hWle3 : finrank F W ≤ 3 := by
            have := Submodule.finrank_sup_add_finrank_inf_eq U (Submodule.span F {x₁ - x₀})
            have := finrank_span_singleton_le_one (F := F) (x₁ - x₀); dsimp [W]; omega
          have hsub : S.filter (fun p => U.mkQ p = q₁ ∨ U.mkQ p = q₂) ⊆ S.filter (fun p => p - x₀ ∈ W) := by
            intro p hp
            have hpS := (Finset.mem_filter.mp hp).1
            have hpq := (Finset.mem_filter.mp hp).2
            refine Finset.mem_filter.mpr ⟨hpS, ?_⟩
            by_cases hpU : U.mkQ p = U.mkQ x₀
            · exact Submodule.mem_sup_left (sub_mem_of_mkQ_eq hpU)
            · have hx₁ne : U.mkQ x₁ ≠ U.mkQ x₀ := fun h =>
                hnotU (sub_mem_of_mkQ_eq h)
              have hpeq : U.mkQ p = U.mkQ x₁ := by
                rcases hx₀q with h0 | h0 <;> rcases hx₁q with h1 | h1 <;> rcases hpq with hp' | hp' <;> simp_all
              have hdiff : p - x₁ ∈ U := sub_mem_of_mkQ_eq hpeq
              have : p - x₀ = (p - x₁) + (x₁ - x₀) := by abel
              rw [this]; exact W.add_mem (Submodule.mem_sup_left hdiff) (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
          have := hNo7 x₀ W hWle3; have := Finset.card_le_card hsub; omega
        · push Not at hex
          have hsub : S.filter (fun p => U.mkQ p = q₁ ∨ U.mkQ p = q₂) ⊆ S.filter (fun p => p - x₀ ∈ U) :=
            fun p hp => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, hex p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2⟩
          have := hNo7 x₀ U (by omega); have := Finset.card_le_card hsub; omega
      · -- 6 points in one U-coset + 1 outside point = 7 points in a ≤3D hyperplane
        obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < (S.filter (fun p => U.mkQ p = q₁)).card)
        have hx₀q : U.mkQ x₀ = q₁ := (Finset.mem_filter.mp hx₀).2
        have hex_out : ∃ x₁ ∈ S, U.mkQ x₁ ≠ q₁ := by
          by_contra hall; push Not at hall
          have hsub : S ⊆ S.filter (fun p => p - x₀ ∈ U) := fun p hp =>
            Finset.mem_filter.mpr ⟨hp, sub_mem_of_mkQ_eq ((hall p hp).trans (hx₀q).symm)⟩
          have := hNo7 x₀ U (by omega); have := Finset.card_le_card hsub; omega
        rcases hex_out with ⟨x₁, hx₁S, hx₁ne⟩
        let W := U ⊔ Submodule.span F {x₁ - x₀}
        have hWle3 : finrank F W ≤ 3 := by
          have := Submodule.finrank_sup_add_finrank_inf_eq U (Submodule.span F {x₁ - x₀})
          have := finrank_span_singleton_le_one (F := F) (x₁ - x₀); dsimp [W]; omega
        have hsub : insert x₁ (S.filter (fun p => U.mkQ p = q₁)) ⊆ S.filter (fun p => p - x₀ ∈ W) := by
          intro p hp
          rcases Finset.mem_insert.mp hp with rfl | hp1
          · exact Finset.mem_filter.mpr ⟨hx₁S, Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))⟩
          · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp1).1,
              Submodule.mem_sup_left (sub_mem_of_mkQ_eq (((Finset.mem_filter.mp hp1).2).trans (hx₀q).symm))⟩
        have hx₁_not : x₁ ∉ S.filter (fun p => U.mkQ p = q₁) := fun h => hx₁ne (Finset.mem_filter.mp h).2
        have := Finset.card_le_card hsub; rw [Finset.card_insert_of_notMem hx₁_not] at this
        have := hNo7 x₀ W hWle3; omega
    -- Subcase A1: all 1D lines have Δ_2 ≤ 2 → λ_V = 9/4
    by_cases hall1 : ∀ K : Submodule F V, finrank F K = 1 → deltaEll 2 S K ≤ 2
    · let D : DualCert F 2 S := {
        J := 1, U := fun _ => ⊤, lam := fun _ => (9 : ℝ) / 4, hlam_nonneg := fun _ => by norm_num
        hcover := fun K => by
          rw [Fin.sum_univ_one, inf_top_eq]
          have hKle : finrank F K ≤ 4 := by have := Submodule.finrank_le K; omega
          interval_cases hKd : finrank F K
          · rw [Submodule.finrank_eq_zero.mp hKd, deltaEll_two_bot]; norm_num
          · have := hall1 K hKd; have h_r := Nat.cast_le (α := ℝ).mpr (this); push_cast at h_r ⊢; linarith
          · have := h2D_le4 K hKd; have h_r := Nat.cast_le (α := ℝ).mpr (this); push_cast at h_r ⊢; linarith
          · have := deltaEll_two_le_card_sub_two_of_lt_affDim (by omega : finrank F K < affDim F S)
            have h_r := Nat.cast_le (α := ℝ).mpr ((by omega : deltaEll 2 S K ≤ 6)); push_cast at h_r ⊢; linarith
          · have := deltaEll_le_card_sub_one 2 S K
            have h_r := Nat.cast_le (α := ℝ).mpr ((by omega : deltaEll 2 S K ≤ 7)); push_cast at h_r ⊢; linarith
      }
      have hcost : D.cost = 9 := by unfold DualCert.cost; rw [Fin.sum_univ_one]; simp [D, finrank_top, hV]
      exact hcost ▸ cbl_le_of_dual D
    · -- Subcase A2: some 1D line L has Δ_2(S mod L) ≥ 3
      push Not at hall1
      obtain ⟨L, hL1, hLge3⟩ := hall1
      obtain ⟨q₁, q₂, hfib⟩ := exists_two_fibers_of_deltaEll_two_ge (by omega : 1 ≤ 3) hLge3
      -- Construct 2D plane P = x₀ + U (L ≤ U) containing ≥ 5 points on ≤ 2 L-lines
      have hplane_ex : ∃ (x₀ : V) (U : Submodule F V) (r₁ r₂ : V ⧸ L),
          L ≤ U ∧ finrank F U = 2 ∧
          (S.filter (fun p => p - x₀ ∈ U)).card = 5 ∧
          ∀ p ∈ S, p - x₀ ∈ U → L.mkQ p = r₁ ∨ L.mkQ p = r₂ := by
        -- Helper: any 2D plane x₀ + U has |S ∩ (x₀ + U)| ≤ 5 (else + 1 outside point = 7 in 3D!)
        have hle5_plane : ∀ (x₀ : V) (U : Submodule F V), finrank F U = 2 →
            (S.filter (fun p => p - x₀ ∈ U)).card ≤ 5 := by
          intro x₀ U hU2
          by_contra hgt5; push Not at hgt5
          have hex_out : ∃ x₁ ∈ S, x₁ - x₀ ∉ U := by
            by_contra hall; push Not at hall
            have hsub : S ⊆ S.filter (fun p => p - x₀ ∈ U) := fun p hp => Finset.mem_filter.mpr ⟨hp, hall p hp⟩
            have := hNo7 x₀ U (by omega); have := Finset.card_le_card hsub; omega
          rcases hex_out with ⟨x₁, hx₁S, hx₁not⟩
          let W := U ⊔ Submodule.span F {x₁ - x₀}
          have hWle3 : finrank F W ≤ 3 := by
            have := Submodule.finrank_sup_add_finrank_inf_eq U (Submodule.span F {x₁ - x₀})
            have := finrank_span_singleton_le_one (F := F) (x₁ - x₀); dsimp [W]; omega
          have hsub : insert x₁ (S.filter (fun p => p - x₀ ∈ U)) ⊆ S.filter (fun p => p - x₀ ∈ W) := by
            intro p hp; rcases Finset.mem_insert.mp hp with rfl | hp1
            · exact Finset.mem_filter.mpr ⟨hx₁S, Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))⟩
            · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp1).1, Submodule.mem_sup_left (Finset.mem_filter.mp hp1).2⟩
          have hx₁_not : x₁ ∉ S.filter (fun p => p - x₀ ∈ U) := fun h => hx₁not (Finset.mem_filter.mp h).2
          have := Finset.card_le_card hsub; rw [Finset.card_insert_of_notMem hx₁_not] at this
          have := hNo7 x₀ W hWle3; omega
        -- Helper: 5 points cannot lie on a single L-line (else + 2 others = 7 in ≤3D)
        have hno5_line : ∀ (q : V ⧸ L), (S.filter (fun p => L.mkQ p = q)).card ≤ 4 := by
          intro q; by_contra hgt4; push Not at hgt4
          obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < (S.filter (fun p => L.mkQ p = q)).card)
          have hx₀q : L.mkQ x₀ = q := (Finset.mem_filter.mp hx₀).2
          have hle6_q : (S.filter (fun p => L.mkQ p = q)).card ≤ 6 := by
            have hsubL : S.filter (fun p => L.mkQ p = q) ⊆ S.filter (fun p => p - x₀ ∈ L) :=
              fun p hp => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,
                sub_mem_of_mkQ_eq ((Finset.mem_filter.mp hp).2.trans hx₀q.symm)⟩
            exact le_trans (Finset.card_le_card hsubL) (hNo7 x₀ L (by omega))
          have hout : 2 ≤ (S.filter (fun p => L.mkQ p ≠ q)).card := by
            have := Finset.card_filter_add_card_filter_not (s := S) (p := fun p => L.mkQ p = q)
            change (S.filter (fun p => L.mkQ p = q)).card + (S.filter (fun p => L.mkQ p ≠ q)).card = S.card at this
            omega
          obtain ⟨T2, hT2sub, hT2card⟩ := Finset.exists_subset_card_eq hout
          obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hT2card
          have ha := Finset.mem_filter.mp (hT2sub (Finset.mem_insert_self a {b}))
          have hb := Finset.mem_filter.mp (hT2sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))
          let W := L ⊔ Submodule.span F {a - x₀} ⊔ Submodule.span F {b - x₀}
          have hWle3 : finrank F W ≤ 3 := by
            have h1 := Submodule.finrank_sup_add_finrank_inf_eq L (Submodule.span F {a - x₀})
            have h2 := Submodule.finrank_sup_add_finrank_inf_eq (L ⊔ Submodule.span F {a - x₀}) (Submodule.span F {b - x₀})
            have := finrank_span_singleton_le_one (F := F) (a - x₀)
            have := finrank_span_singleton_le_one (F := F) (b - x₀); dsimp [W]; omega
          have hsub : insert a (insert b (S.filter (fun p => L.mkQ p = q))) ⊆ S.filter (fun p => p - x₀ ∈ W) := by
            intro p hp
            rcases Finset.mem_insert.mp hp with rfl | hp'
            · exact Finset.mem_filter.mpr ⟨ha.1, Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))⟩
            · rcases Finset.mem_insert.mp hp' with rfl | hp''
              · exact Finset.mem_filter.mpr ⟨hb.1, Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))⟩
              · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp'').1,
                  Submodule.mem_sup_left (Submodule.mem_sup_left (sub_mem_of_mkQ_eq (((Finset.mem_filter.mp hp'').2).trans (hx₀q).symm)))⟩
          have hb_not : b ∉ S.filter (fun p => L.mkQ p = q) := fun h => hb.2 (Finset.mem_filter.mp h).2
          have ha_not : a ∉ insert b (S.filter (fun p => L.mkQ p = q)) := by
            simp only [Finset.mem_insert, Finset.mem_filter, not_or]; exact ⟨hab, fun h => ha.2 h.2⟩
          have := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem ha_not, Finset.card_insert_of_notMem hb_not] at this
          have := hNo7 x₀ W hWle3; omega
        -- Build the 2D plane from the 5 points (either two cosets ≥ 5, or 4 in q₁ + 1 outside)
        rcases hfib with h5 | h4
        · obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < (S.filter (fun p => L.mkQ p = q₁ ∨ L.mkQ p = q₂)).card)
          have hx₀q := (Finset.mem_filter.mp hx₀).2
          have hex1 : ∃ x₁ ∈ S, (L.mkQ x₁ = q₁ ∨ L.mkQ x₁ = q₂) ∧ x₁ - x₀ ∉ L := by
            by_contra hall; push Not at hall
            have hsub : S.filter (fun p => L.mkQ p = q₁ ∨ L.mkQ p = q₂) ⊆ S.filter (fun p => L.mkQ p = L.mkQ x₀) :=
              fun p hp => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,
                mkQ_eq_of_sub_mem ((hall p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2))⟩
            have := hno5_line (L.mkQ x₀); have := Finset.card_le_card hsub; omega
          rcases hex1 with ⟨x₁, _, hx₁q, hnotL⟩
          let U := L ⊔ Submodule.span F {x₁ - x₀}
          have hU2 : finrank F U = 2 := by
            have hdisj : L ⊓ Submodule.span F {x₁ - x₀} = ⊥ := by
              rw [Submodule.eq_bot_iff]; intro w ⟨hwL, hwsp⟩
              rcases Submodule.mem_span_singleton.mp hwsp with ⟨c, rfl⟩
              by_cases hc : c = 0; simp [hc]
              exfalso; apply hnotL; have := L.smul_mem c⁻¹ hwL; rwa [inv_smul_smul₀ hc] at this
            have hmod := Submodule.finrank_sup_add_finrank_inf_eq L (Submodule.span F {x₁ - x₀})
            have hne0 : x₁ - x₀ ≠ 0 := fun h => hnotL (h ▸ L.zero_mem)
            rw [hdisj, finrank_bot, hL1, finrank_span_singleton hne0] at hmod; omega
          have hsub : S.filter (fun p => L.mkQ p = q₁ ∨ L.mkQ p = q₂) ⊆ S.filter (fun p => p - x₀ ∈ U) := by
            intro p hp; refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, ?_⟩
            by_cases hpL : L.mkQ p = L.mkQ x₀
            · exact Submodule.mem_sup_left (sub_mem_of_mkQ_eq hpL)
            · have hx₁ne : L.mkQ x₁ ≠ L.mkQ x₀ := fun h => hnotL (sub_mem_of_mkQ_eq h)
              have hpeq : L.mkQ p = L.mkQ x₁ := by
                rcases hx₀q with h0 | h0 <;> rcases hx₁q with h1 | h1 <;> rcases (Finset.mem_filter.mp hp).2 with hp' | hp' <;> simp_all
              have hdiff : p - x₁ ∈ L := sub_mem_of_mkQ_eq hpeq
              have : p - x₀ = (p - x₁) + (x₁ - x₀) := by abel
              rw [this]; exact U.add_mem (Submodule.mem_sup_left hdiff) (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
          have hc5 : (S.filter (fun p => p - x₀ ∈ U)).card = 5 := by
            have := Finset.card_le_card hsub; have := hle5_plane x₀ U hU2; omega
          have heq : S.filter (fun p => L.mkQ p = q₁ ∨ L.mkQ p = q₂) = S.filter (fun p => p - x₀ ∈ U) :=
            Finset.eq_of_subset_of_card_le hsub (by omega)
          refine ⟨x₀, U, q₁, q₂, le_sup_left, hU2, hc5, fun p hp hpU => ?_⟩
          have hp' : p ∈ S.filter (fun p => L.mkQ p = q₁ ∨ L.mkQ p = q₂) := heq.symm ▸ Finset.mem_filter.mpr ⟨hp, hpU⟩
          exact (Finset.mem_filter.mp hp').2
        · obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < (S.filter (fun p => L.mkQ p = q₁)).card)
          have hx₀q : L.mkQ x₀ = q₁ := (Finset.mem_filter.mp hx₀).2
          have hex_out : ∃ x₁ ∈ S, L.mkQ x₁ ≠ q₁ := by
            by_contra hall; push Not at hall
            have hsub : S ⊆ S.filter (fun p => L.mkQ p = q₁) := fun p hp => Finset.mem_filter.mpr ⟨hp, hall p hp⟩
            have := hno5_line q₁; have := Finset.card_le_card hsub; omega
          rcases hex_out with ⟨x₁, hx₁S, hx₁ne⟩
          have hnotL : x₁ - x₀ ∉ L := fun h => hx₁ne (mkQ_eq_of_sub_mem (h) |>.trans hx₀q)
          let U := L ⊔ Submodule.span F {x₁ - x₀}
          have hU2 : finrank F U = 2 := by
            have hdisj : L ⊓ Submodule.span F {x₁ - x₀} = ⊥ := by
              rw [Submodule.eq_bot_iff]; intro w ⟨hwL, hwsp⟩
              rcases Submodule.mem_span_singleton.mp hwsp with ⟨c, rfl⟩
              by_cases hc : c = 0; simp [hc]
              exfalso; apply hnotL; have := L.smul_mem c⁻¹ hwL; rwa [inv_smul_smul₀ hc] at this
            have hmod := Submodule.finrank_sup_add_finrank_inf_eq L (Submodule.span F {x₁ - x₀})
            have hne0 : x₁ - x₀ ≠ 0 := fun h => hnotL (h ▸ L.zero_mem)
            rw [hdisj, finrank_bot, hL1, finrank_span_singleton hne0] at hmod; omega
          have hsub : insert x₁ (S.filter (fun p => L.mkQ p = q₁)) ⊆ S.filter (fun p => p - x₀ ∈ U) := by
            intro p hp; rcases Finset.mem_insert.mp hp with rfl | hp1
            · exact Finset.mem_filter.mpr ⟨hx₁S, Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))⟩
            · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp1).1,
                Submodule.mem_sup_left (sub_mem_of_mkQ_eq (((Finset.mem_filter.mp hp1).2).trans (hx₀q).symm))⟩
          have hx₁_not : x₁ ∉ S.filter (fun p => L.mkQ p = q₁) := fun h => hx₁ne (Finset.mem_filter.mp h).2
          have hge5 : 5 ≤ (S.filter (fun p => p - x₀ ∈ U)).card := by
            have := Finset.card_le_card hsub; rw [Finset.card_insert_of_notMem hx₁_not] at this; omega
          have hc5 : (S.filter (fun p => p - x₀ ∈ U)).card = 5 := le_antisymm (hle5_plane x₀ U hU2) hge5
          have heq : insert x₁ (S.filter (fun p => L.mkQ p = q₁)) = S.filter (fun p => p - x₀ ∈ U) :=
            Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_insert_of_notMem hx₁_not]; omega)
          refine ⟨x₀, U, q₁, L.mkQ x₁, le_sup_left, hU2, hc5, fun p hp hpU => ?_⟩
          rcases Finset.mem_insert.mp (heq.symm ▸ Finset.mem_filter.mpr ⟨hp, hpU⟩) with rfl | hp1
          · exact Or.inr rfl
          · exact Or.inl (Finset.mem_filter.mp hp1).2
      rcases hplane_ex with ⟨x₀, U, r₁, r₂, hLU, hU2, hS'5, hplane⟩
      let S' := S.filter (fun p => p - x₀ ∈ U)
      let Q := S.filter (fun p => p - x₀ ∉ U)
      have hQ3 : Q.card = 3 := by
        have := Finset.card_filter_add_card_filter_not (s := S) (p := fun p => p - x₀ ∈ U)
        dsimp [Q]; omega
      -- Key property of Q: for any 3D subspace W ≥ U, |Q ∩ (x₀ + W)| ≤ 1!
      have hQ_hyp : ∀ W : Submodule F V, U ≤ W → finrank F W ≤ 3 →
          (Q.filter (fun p => p - x₀ ∈ W)).card ≤ 1 := by
        intro W hUW hWle3
        have hsub : S' ∪ Q.filter (fun p => p - x₀ ∈ W) ⊆ S.filter (fun p => p - x₀ ∈ W) := by
          intro p hp
          rcases Finset.mem_union.mp hp with hp1 | hp2
          · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp1).1, hUW (Finset.mem_filter.mp hp1).2⟩
          · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp2).1).1, (Finset.mem_filter.mp hp2).2⟩
        have hdisj : Disjoint S' (Q.filter (fun p => p - x₀ ∈ W)) := by
          rw [Finset.disjoint_left]; intro p hp1 hp2
          exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp2).1).2 (Finset.mem_filter.mp hp1).2
        have := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj] at this
        have := hNo7 x₀ W hWle3; have hS'c : S'.card = 5 := hS'5; omega
      -- In particular, Q's 3 points lie in 3 distinct U-cosets!
      have hQ_distU : ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → U.mkQ a ≠ U.mkQ b := by
        intro a ha b hb hab heq
        let W := U ⊔ Submodule.span F {a - x₀}
        have hWle3 : finrank F W ≤ 3 := by
          have := Submodule.finrank_sup_add_finrank_inf_eq U (Submodule.span F {a - x₀})
          have := finrank_span_singleton_le_one (F := F) (a - x₀); dsimp [W]; omega
        have haW : a - x₀ ∈ W := Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
        have hbW : b - x₀ ∈ W := by
          have hba : b - a ∈ U := sub_mem_of_mkQ_eq heq.symm
          have : b - x₀ = (b - a) + (a - x₀) := by abel
          rw [this]; exact W.add_mem (Submodule.mem_sup_left hba) haW
        have hpair : ({a, b} : Finset V) ⊆ Q.filter (fun p => p - x₀ ∈ W) := by
          intro p hp; rcases Finset.mem_insert.mp hp with rfl | hp'
          · exact Finset.mem_filter.mpr ⟨ha, haW⟩
          · rw [Finset.mem_singleton.mp hp']; exact Finset.mem_filter.mpr ⟨hb, hbW⟩
        have := Finset.card_le_card hpair; rw [Finset.card_pair hab] at this
        have := hQ_hyp W le_sup_left hWle3; omega
      -- Dual certificate: λ_L = 1, λ_V = 2 (cost 1 + 8 = 9)
      let D : DualCert F 2 S := {
        J := 2
        U := fun j => if j = (0 : Fin 2) then L else ⊤
        lam := fun j => if j = (0 : Fin 2) then 1 else 2
        hlam_nonneg := fun j => by fin_cases j <;> norm_num
        hcover := fun K => by
          rw [Fin.sum_univ_two]; have h0f : finrank F ↥(K ⊓ (if (0 : Fin 2) = 0 then L else ⊤)) = finrank F ↥(K ⊓ L) := rfl
          have h1f : finrank F ↥(K ⊓ (if (1 : Fin 2) = 0 then L else ⊤)) = finrank F K := by change finrank F ↥(K ⊓ ⊤) = finrank F K; rw [inf_top_eq]
          rw [h0f, h1f]; simp only [ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false]
          have hKle : finrank F K ≤ 4 := by have := Submodule.finrank_le K; omega
          interval_cases hKd : finrank F K
          · rw [Submodule.finrank_eq_zero.mp hKd, deltaEll_two_bot]; simp
          · -- 1D line K
            by_cases hKL : K = L
            · subst hKL; rw [inf_idem, hL1]
              -- Q's 3 points are singletons mod L, so Δ_2(S mod L) = Δ_2(S' mod L) ≤ 3 (since S' is not collinear!)
              have hS'_le3 : deltaEll 2 S' K ≤ 3 := by
                have h2fib : 2 ≤ (S'.image K.mkQ).card := by
                  by_contra hlt2; push Not at hlt2
                  -- If all 5 points of S' lie on one K-line, adding any 2 points of Q gives 7 in ≤3D!
                  obtain ⟨a, haQ⟩ := Finset.card_pos.mp (by omega : 0 < Q.card)
                  obtain ⟨b, hbQ, hab⟩ := Finset.exists_mem_ne (by omega : 1 < Q.card) a
                  let W := K ⊔ Submodule.span F {a - x₀} ⊔ Submodule.span F {b - x₀}
                  have hWle3 : finrank F W ≤ 3 := by
                    have h1 := Submodule.finrank_sup_add_finrank_inf_eq K (Submodule.span F {a - x₀})
                    have h2 := Submodule.finrank_sup_add_finrank_inf_eq (K ⊔ Submodule.span F {a - x₀}) (Submodule.span F {b - x₀})
                    have := finrank_span_singleton_le_one (F := F) (a - x₀)
                    have := finrank_span_singleton_le_one (F := F) (b - x₀); dsimp [W]; omega
                  obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp (show 0 < S'.card by dsimp [S']; omega)
                  have hS'W : ∀ p ∈ S', p - p₀ ∈ W := fun p hp =>
                    Submodule.mem_sup_left (Submodule.mem_sup_left (sub_mem_of_mkQ_eq
                      (Finset.card_le_one.mp (by omega) _ (Finset.mem_image_of_mem _ hp) _
                        (Finset.mem_image_of_mem _ hp₀))))
                  -- Wait: shift basepoint to p₀ (p₀ - x₀ ∈ U, wait a - p₀ might not be in W; just use p₀ in W'!)
                  let W' := K ⊔ Submodule.span F {a - p₀} ⊔ Submodule.span F {b - p₀}
                  have hW'le3 : finrank F W' ≤ 3 := by
                    have h1 := Submodule.finrank_sup_add_finrank_inf_eq K (Submodule.span F {a - p₀})
                    have h2 := Submodule.finrank_sup_add_finrank_inf_eq (K ⊔ Submodule.span F {a - p₀}) (Submodule.span F {b - p₀})
                    have := finrank_span_singleton_le_one (F := F) (a - p₀)
                    have := finrank_span_singleton_le_one (F := F) (b - p₀); dsimp [W']; omega
                  have hsub : insert a (insert b S') ⊆ S.filter (fun p => p - p₀ ∈ W') := by
                    intro p hp
                    rcases Finset.mem_insert.mp hp with rfl | hp'
                    · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp haQ).1, Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))⟩
                    · rcases Finset.mem_insert.mp hp' with rfl | hp''
                      · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hbQ).1, Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))⟩
                      · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp'').1,
                          Submodule.mem_sup_left (Submodule.mem_sup_left (sub_mem_of_mkQ_eq
                            (Finset.card_le_one.mp (by omega) _ (Finset.mem_image_of_mem _ hp'') _
                              (Finset.mem_image_of_mem _ hp₀))))⟩
                  have hb_not : b ∉ S' := fun h => (Finset.mem_filter.mp hbQ).2 (Finset.mem_filter.mp h).2
                  have ha_not : a ∉ insert b S' := by
                    simp only [Finset.mem_insert, not_or]; exact ⟨hab.symm, fun h => (Finset.mem_filter.mp haQ).2 (Finset.mem_filter.mp h).2⟩
                  have := Finset.card_le_card hsub
                  rw [Finset.card_insert_of_notMem ha_not, Finset.card_insert_of_notMem hb_not] at this
                  have := hNo7 p₀ W' hW'le3; have hS'c : S'.card = 5 := hS'5; omega
                have := deltaEll_le_deltaInf 2 S' K; unfold deltaInf at this; have hS'c : S'.card = 5 := hS'5; omega
              -- Adding Q points one by one preserves Δ_2 mod K because K ≤ U and Q's points are in distinct U-cosets
              have hSeq : S = S' ∪ Q := by ext p; simp [S', Q]; tauto
              have hQ_sing : ∀ q ∈ Q, ∀ p ∈ S, K.mkQ p = K.mkQ q → p = q := by
                intro q hq p hp heq
                have hdiff : p - q ∈ U := hLU (sub_mem_of_mkQ_eq heq)
                have hpU : U.mkQ p = U.mkQ q := mkQ_eq_of_sub_mem (hdiff)
                by_cases hpQ : p ∈ Q
                · by_contra hne; exact hQ_distU p hpQ q hq hne hpU
                · exfalso
                  have hpU' : p - x₀ ∈ U := by
                    by_contra hnot; exact hpQ (Finset.mem_filter.mpr ⟨hp, hnot⟩)
                  have : q - x₀ = (p - x₀) - (p - q) := by abel
                  exact (Finset.mem_filter.mp hq).2 (this ▸ U.sub_mem hpU' hdiff)
              have hle3 : deltaEll 2 S K ≤ 3 := by
                rw [deltaEll_le_iff]; intro T hTsub hTcard
                let T' := T.filter (fun c => c ∈ S'.image K.mkQ)
                have hsum : ∑ c ∈ T, (fiberCard S K c - 1) = ∑ c ∈ T', (fiberCard S' K c - 1) := by
                  rw [← Finset.sum_filter_add_sum_filter_not T (fun c => c ∈ S'.image K.mkQ)]
                  have h2 : ∑ c ∈ T.filter (fun c => c ∉ S'.image K.mkQ), (fiberCard S K c - 1) = 0 := by
                    apply Finset.sum_eq_zero; intro c hc
                    rcases Finset.mem_image.mp (hTsub (Finset.mem_filter.mp hc).1) with ⟨p, hp, rfl⟩
                    have hpQ : p ∈ Q := by
                      by_contra hnot; exact (Finset.mem_filter.mp hc).2 (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp, by
                        by_contra hnotU; exact hnot (Finset.mem_filter.mpr ⟨hp, hnotU⟩)⟩))
                    have hfib1 : fiberCard S K (K.mkQ p) = 1 := by
                      unfold fiberCard
                      have : S.filter (fun r => K.mkQ r = K.mkQ p) = {p} := by
                        ext r; simp only [Finset.mem_filter, Finset.mem_singleton]
                        exact ⟨fun ⟨hr, hrp⟩ => hQ_sing p hpQ r hr hrp, fun h => by subst h; exact ⟨hp, rfl⟩⟩
                      rw [this, Finset.card_singleton]
                    omega
                  rw [h2, add_zero]
                  refine Finset.sum_congr rfl fun c hc => ?_
                  congr 1; unfold fiberCard; congr 1; ext p
                  simp only [Finset.mem_filter, S']
                  constructor
                  · rintro ⟨hp, hpc⟩
                    by_cases hpU : p - x₀ ∈ U
                    · exact ⟨⟨hp, hpU⟩, hpc⟩
                    · exfalso
                      rcases Finset.mem_image.mp (Finset.mem_filter.mp hc).2 with ⟨r, hr, hrc⟩
                      have heq := hQ_sing p (Finset.mem_filter.mpr ⟨hp, hpU⟩) r (Finset.mem_filter.mp hr).1 (hrc.trans hpc.symm)
                      exact hpU (heq ▸ (Finset.mem_filter.mp hr).2)
                  · rintro ⟨⟨hp, _⟩, hpc⟩; exact ⟨hp, hpc⟩
                rw [hsum]
                exact le_trans (le_deltaEll_of_subset T' (fun _ h => (Finset.mem_filter.mp h).2)
                  (le_trans (Finset.card_filter_le _ _) hTcard)) hS'_le3
              have h_r := Nat.cast_le (α := ℝ).mpr (hle3); push_cast at h_r ⊢; linarith
            · -- 1D K ≠ L: show Δ_2(S mod K) ≤ 2
              have hle2 : deltaEll 2 S K ≤ 2 := by
                by_cases hKU : K ≤ U
                · -- K ≤ U: Q's points are singletons mod K, and S' lies on two parallel L-lines
                  have hQ_sing : ∀ q ∈ Q, ∀ p ∈ S, K.mkQ p = K.mkQ q → p = q := by
                    intro q hq p hp heq
                    have hdiff : p - q ∈ U := hKU (sub_mem_of_mkQ_eq heq)
                    have hpU : U.mkQ p = U.mkQ q := mkQ_eq_of_sub_mem (hdiff)
                    by_cases hpQ : p ∈ Q
                    · by_contra hne; exact hQ_distU p hpQ q hq hne hpU
                    · exfalso
                      have hpU' : p - x₀ ∈ U := by by_contra hnot; exact hpQ (Finset.mem_filter.mpr ⟨hp, hnot⟩)
                      have : q - x₀ = (p - x₀) - (p - q) := by abel
                      exact (Finset.mem_filter.mp hq).2 (this ▸ U.sub_mem hpU' hdiff)
                  have hS'_le2 : deltaEll 2 S' K ≤ 2 :=
                    deltaEll_two_le_two_of_two_lines_plus_two (S := S') hL1 hLU
                      (fun p hp hpU => hplane p (Finset.mem_filter.mp hp).1 hpU)
                      (by
                        have he : S'.filter (fun p => p - x₀ ∉ U) = ∅ :=
                          Finset.filter_eq_empty_iff.mpr fun p hp => not_not.mpr (Finset.mem_filter.mp hp).2
                        rw [he]; simp) hKd hKL
                  rw [deltaEll_le_iff]; intro T hTsub hTcard
                  let T' := T.filter (fun c => c ∈ S'.image K.mkQ)
                  have hsum : ∑ c ∈ T, (fiberCard S K c - 1) = ∑ c ∈ T', (fiberCard S' K c - 1) := by
                    rw [← Finset.sum_filter_add_sum_filter_not T (fun c => c ∈ S'.image K.mkQ)]
                    have h2 : ∑ c ∈ T.filter (fun c => c ∉ S'.image K.mkQ), (fiberCard S K c - 1) = 0 := by
                      apply Finset.sum_eq_zero; intro c hc
                      rcases Finset.mem_image.mp (hTsub (Finset.mem_filter.mp hc).1) with ⟨p, hp, rfl⟩
                      have hpQ : p ∈ Q := by
                        by_contra hnot; exact (Finset.mem_filter.mp hc).2 (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp, by
                          by_contra hnotU; exact hnot (Finset.mem_filter.mpr ⟨hp, hnotU⟩)⟩))
                      have hfib1 : fiberCard S K (K.mkQ p) = 1 := by
                        unfold fiberCard
                        have : S.filter (fun r => K.mkQ r = K.mkQ p) = {p} := by
                          ext r; simp only [Finset.mem_filter, Finset.mem_singleton]
                          exact ⟨fun ⟨hr, hrp⟩ => hQ_sing p hpQ r hr hrp, fun h => by subst h; exact ⟨hp, rfl⟩⟩
                        rw [this, Finset.card_singleton]
                      omega
                    rw [h2, add_zero]
                    refine Finset.sum_congr rfl fun c hc => ?_
                    congr 1; unfold fiberCard; congr 1; ext p
                    simp only [Finset.mem_filter, S']
                    constructor
                    · rintro ⟨hp, hpc⟩
                      by_cases hpU : p - x₀ ∈ U
                      · exact ⟨⟨hp, hpU⟩, hpc⟩
                      · exfalso
                        rcases Finset.mem_image.mp (Finset.mem_filter.mp hc).2 with ⟨r, hr, hrc⟩
                        have heq := hQ_sing p (Finset.mem_filter.mpr ⟨hp, hpU⟩) r (Finset.mem_filter.mp hr).1 (hrc.trans hpc.symm)
                        exact hpU (heq ▸ (Finset.mem_filter.mp hr).2)
                    · rintro ⟨⟨hp, _⟩, hpc⟩; exact ⟨hp, hpc⟩
                  rw [hsum]
                  exact le_trans (le_deltaEll_of_subset T' (fun _ h => (Finset.mem_filter.mp h).2)
                    (le_trans (Finset.card_filter_le _ _) hTcard)) hS'_le2
                · -- K ≰ U: K ⊓ U = ⊥, W = K ⊔ U has dim 3, so |Q ∩ (x₀ + W)| ≤ 1!
                  have hdisjKU : K ⊓ U = ⊥ := by
                    by_contra hnb
                    have hpos : 0 < finrank F ↥(K ⊓ U) :=
                      (Module.finrank_pos_iff (R := F)).mpr (Submodule.nontrivial_iff_ne_bot.mpr hnb)
                    have hle : finrank F ↥(K ⊓ U) ≤ 1 := by
                      have := Submodule.finrank_mono (inf_le_left : K ⊓ U ≤ K); omega
                    have h1 : K ⊓ U = K := Submodule.eq_of_le_of_finrank_eq (K := F) (V := V) inf_le_left (by omega)
                    exact hKU (h1 ▸ inf_le_right)
                  let W := K ⊔ U
                  have hW3 : finrank F W ≤ 3 := by
                    have := Submodule.finrank_sup_add_finrank_inf_eq K U; dsimp [W]; omega
                  let Q_in := Q.filter (fun p => p - x₀ ∈ W)
                  let Q_out := Q.filter (fun p => p - x₀ ∉ W)
                  have hQin_le1 : Q_in.card ≤ 1 := hQ_hyp W le_sup_right hW3
                  -- Every p ∈ S' has distinct K.mkQ p (since K ⊓ U = ⊥), and Q_out cannot share a K-coset with S' (since p - q ∈ K ⟹ q - x₀ ∈ K + U = W)!
                  have hS'_inj : Set.InjOn K.mkQ (S' : Set V) := by
                    intro a ha b hb heq
                    have hK : a - b ∈ K := sub_mem_of_mkQ_eq heq
                    have hU : a - b ∈ U := by
                      have : a - b = (a - x₀) - (b - x₀) := by abel
                      rw [this]; exact U.sub_mem (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
                    exact sub_eq_zero.mp ((Submodule.mem_bot F).mp (hdisjKU ▸ ⟨hK, hU⟩))
                  have hdisj_im : Disjoint ((S' ∪ Q_in).image K.mkQ) (Q_out.image K.mkQ) := by
                    rw [Finset.disjoint_left]; intro c hc1 hc2
                    rcases Finset.mem_image.mp hc1 with ⟨a, ha, rfl⟩
                    rcases Finset.mem_image.mp hc2 with ⟨b, hb, hba⟩
                    have hK : b - a ∈ K := sub_mem_of_mkQ_eq hba
                    have haW : a - x₀ ∈ W := by
                      rcases Finset.mem_union.mp ha with ha1 | ha2
                      · exact Submodule.mem_sup_right (Finset.mem_filter.mp ha1).2
                      · exact (Finset.mem_filter.mp ha2).2
                    have : b - x₀ = (b - a) + (a - x₀) := by abel
                    exact (Finset.mem_filter.mp hb).2 (this ▸ W.add_mem (Submodule.mem_sup_left hK) haW)
                  -- Compute Δ_∞(S mod K) ≤ Δ_∞(S' ∪ Q_in mod K) + Δ_∞(Q_out mod K) ≤ Q_in.card + (Q_out.card - 1) ≤ 2!
                  have hpart : S = (S' ∪ Q_in) ∪ Q_out := by ext p; simp [S', Q, Q_in, Q_out]; tauto
                  have hinf_le2 : deltaInf S K ≤ 2 := by
                    unfold deltaInf; rw [hpart, Finset.image_union,
                        Finset.card_union_of_disjoint hdisj_im]
                    have hdisj_sets : Disjoint (S' ∪ Q_in) Q_out := by
                      rw [Finset.disjoint_left]; intro p hp1 hp2
                      rcases Finset.mem_union.mp hp1 with h1 | h2
                      · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp2).1).2 (Finset.mem_filter.mp h1).2
                      · exact (Finset.mem_filter.mp hp2).2 (Finset.mem_filter.mp h2).2
                    have hdisj_SQin : Disjoint S' Q_in := by
                      rw [Finset.disjoint_left]; intro p hp1 hp2
                      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp2).1).2 (Finset.mem_filter.mp hp1).2
                    rw [Finset.card_union_of_disjoint hdisj_sets, Finset.card_union_of_disjoint hdisj_SQin]
                    have h1 : S'.card ≤ ((S' ∪ Q_in).image K.mkQ).card := by
                      rw [← Finset.card_image_of_injOn hS'_inj]
                      exact Finset.card_le_card (Finset.image_subset_image Finset.subset_union_left)
                    have hQsplit : Q_in.card + Q_out.card = 3 := by
                      have := Finset.card_filter_add_card_filter_not (s := Q) (p := fun p => p - x₀ ∈ W)
                      dsimp [Q_in, Q_out]; omega
                    have h2 : 1 ≤ (Q_out.image K.mkQ).card := by
                      apply Finset.card_pos.mpr; apply Finset.Nonempty.image
                      exact Finset.card_pos.mp (by omega)
                    omega
                  exact le_trans (deltaEll_le_deltaInf 2 S K) hinf_le2
              have hnn : (0 : ℝ) ≤ 1 * (finrank F ↥(K ⊓ L) : ℝ) := by positivity
              have h_r := Nat.cast_le (α := ℝ).mpr (hle2); push_cast at h_r ⊢; linarith
          · -- 2D plane K: Δ_2 ≤ 4 by Case A
            have hle4 := h2D_le4 K hKd
            have hnn : (0 : ℝ) ≤ 1 * (finrank F ↥(K ⊓ L) : ℝ) := by positivity
            have h_r := Nat.cast_le (α := ℝ).mpr (hle4); push_cast at h_r ⊢; linarith
          · -- 3D hyperplane K: Δ_2 ≤ 6
            have := deltaEll_two_le_card_sub_two_of_lt_affDim (by omega : finrank F K < affDim F S)
            have hnn : (0 : ℝ) ≤ 1 * (finrank F ↥(K ⊓ L) : ℝ) := by positivity
            have h_r := Nat.cast_le (α := ℝ).mpr ((by omega : deltaEll 2 S K ≤ 6)); push_cast at h_r ⊢; linarith
          · -- 4D V: Δ_2 ≤ 7 ≤ 9
            have := deltaEll_le_card_sub_one 2 S K
            have hnn : (0 : ℝ) ≤ 1 * (finrank F ↥(K ⊓ L) : ℝ) := by positivity
            have h_r := Nat.cast_le (α := ℝ).mpr ((by omega : deltaEll 2 S K ≤ 7)); push_cast at h_r ⊢; linarith
      }
      have hcost : D.cost = 9 := by
        unfold DualCert.cost; rw [Fin.sum_univ_two]
        have h0f : finrank F ↥(D.U 0) = 1 := hL1
        have h1f : finrank F ↥(D.U 1) = finrank F V := by change finrank F ↥(⊤ : Submodule F V) = finrank F V; rw [finrank_top]
        rw [h0f, h1f, hV]; dsimp only [D]; simp only [ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false]; norm_num
      exact hcost ▸ cbl_le_of_dual D

end AppendixB

/-! ### 6. Theorem 5, Part 1: Exact `C_BL(2, 1..8)` and Self-Contained `(2, 3)` Resolution -/

section Theorem5Part1

/-- Exact formula `⌊4/3 * (m - 1)⌋` for `1 ≤ m ≤ 8` equals `F2_sharp m`. -/
lemma F2_sharp_eq_floor_four_thirds {m : ℕ} (hm1 : 1 ≤ m) (hm8 : m ≤ 8) :
    F2_sharp m = (4 * (m - 1)) / 3 := by
  interval_cases m <;> decide

/-- Helper: restrict a BL-feasible system from `V` to an arbitrary `W : Submodule F V`
satisfying `W = affDiffSpan F S`. -/
lemma cbl_le_of_subspace_bound {F : Type} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {S : Finset V} (hSne : S.Nonempty) (W : Submodule F V)
    (hW : W = affDiffSpan F S) {B : ℝ}
    (hB : ∀ (T : Finset W), T.card = S.card → affDim F T = finrank F W →
      CBL (F := F) 2 T ≤ B) :
    CBL (F := F) 2 S ≤ B := by
  classical
  obtain ⟨p₀, hp₀⟩ := hSne
  have hS_mem : ∀ p ∈ S, p - p₀ ∈ W := fun p hp =>
    hW.symm ▸ Submodule.subset_span ⟨p, hp, p₀, hp₀, rfl⟩
  let T : Finset W := S.attach.image fun p => ⟨p.val - p₀, hS_mem p.val p.property⟩
  have hT_card : T.card = S.card := by
    rw [Finset.card_image_of_injective _ (fun a b h => Subtype.ext (by
      have := congrArg Subtype.val h; dsimp at this; exact sub_left_injective this)),
      Finset.card_attach]
  have hT_dim : affDim F T = finrank F W := by
    have htop : affDiffSpan F T = ⊤ := by
      rw [eq_top_iff]; rintro ⟨v, hv⟩ _
      have hsub : affDiffSpan F S ≤ (affDiffSpan F T).map W.subtype := by
        apply Submodule.span_le.mpr
        rintro x ⟨p, hp, q, hq, rfl⟩
        refine ⟨⟨p - p₀, hS_mem p hp⟩ - ⟨q - p₀, hS_mem q hq⟩, ?_, by simp⟩
        exact Submodule.subset_span ⟨_, Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨p, hp⟩),
          _, Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨q, hq⟩), rfl⟩
      rcases hsub (hW ▸ hv) with ⟨y, hy, hyx⟩
      have hy_eq : y = ⟨v, hv⟩ := Subtype.ext hyx
      exact hy_eq ▸ hy
    unfold affDim; rw [htop]; exact finrank_top F ↥W
  have hTB : CBL (F := F) 2 T ≤ B := hB T hT_card hT_dim
  apply cbl_le_of_bound
  intro N K w hBL
  have hBL' : BLFeasible (fun i : Fin N => (K i).comap W.subtype) w := blFeasible_restrict hBL W
  have hsum_eq : ∑ i : Fin N, w i * (deltaEll 2 S (K i) : ℝ) =
      ∑ i : Fin N, w i * (deltaEll 2 T ((K i).comap W.subtype) : ℝ) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hdeq : deltaEll 2 S (K i) = deltaEll 2 T ((K i).comap W.subtype) := by
      have h := deltaEll_pullback_subspace (ℓ := 2) (S' := S) (W := W) (K := K i) hS_mem
      have hTeq : (S.attach.image fun p => (⟨p.val - p₀, hS_mem p.val p.property⟩ : W)) = T := by
        ext x; simp [T]
      rwa [hTeq] at h
    rw [hdeq]
  rw [hsum_eq]
  exact le_trans (le_cbl_of_blFeasible hBL') hTB

/-- **Theorem 5, Part 1 (Upper Bound)**:
For every field `F`, finite-dimensional `V`, and `S : Finset V` with `1 ≤ |S| ≤ 8`,
`C_BL(2, S) ≤ ⌊4/3 * (|S| - 1)⌋ = F2_sharp |S|`. -/
theorem theorem_cbl2_small_ub {F : Type} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {S : Finset V} (hm1 : 1 ≤ S.card) (hm8 : S.card ≤ 8) :
    CBL (F := F) 2 S ≤ ((4 * (S.card - 1) / 3 : ℕ) : ℝ) := by
  classical
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  apply cbl_le_of_subspace_bound hSne (affDiffSpan F S) rfl
  intro T hTcard hTdim
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  have hdim_eq : finrank F ↥(affDiffSpan F S) = affDim F T := hTdim.symm
  have hd_le : affDim F T ≤ T.card - 1 := by
    obtain ⟨t₀, ht₀⟩ := hTne
    have hsub : affDiffSpan F T ≤ Submodule.span F (((T.erase t₀).image (fun p => p - t₀) : Finset _) : Set _) := by
      apply Submodule.span_le.mpr
      rintro v ⟨p, hp, q, hq, rfl⟩
      have hmem : ∀ x ∈ T, x - t₀ ∈ Submodule.span F (((T.erase t₀).image (fun p => p - t₀) : Finset _) : Set _) := by
        intro x hx
        by_cases hxt : x = t₀
        · subst hxt; simp
        · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hxt, hx⟩)))
      have : p - q = (p - t₀) - (q - t₀) := by abel
      exact this ▸ Submodule.sub_mem _ (hmem p hp) (hmem q hq)
    calc affDim F T ≤ finrank F ↥(Submodule.span F (((T.erase t₀).image (fun p => p - t₀) : Finset _) : Set _)) :=
          Submodule.finrank_mono hsub
      _ ≤ ((T.erase t₀).image (fun p => p - t₀)).card :=
          finrank_span_finset_le_card ((T.erase t₀).image (fun p => p - t₀))
      _ ≤ (T.erase t₀).card := Finset.card_image_le
      _ = T.card - 1 := Finset.card_erase_of_mem ht₀
  -- Check d₀ = 0, d₀ = 1, d₀ = 2 FIRST
  by_cases hd0 : affDim F T = 0
  · -- Only possible when T.card = 1
    have hbot : affDiffSpan F T = ⊥ := Submodule.finrank_eq_zero.mp hd0
    have hle1 : T.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb =>
      sub_eq_zero.mp ((Submodule.mem_bot (R := F)).mp (hbot ▸ Submodule.subset_span ⟨a, ha, b, hb, rfl⟩))
    have hT1 : T.card = 1 := by omega
    have h0 : CBL (F := F) 2 T ≤ 0 := by
      apply cbl_le_of_bound; intro N K w hBL
      have hz : ∀ i, deltaEll 2 T (K i) = 0 := fun i => by have := deltaEll_le_card_sub_one 2 T (K i); omega
      simp [hz]
    exact le_trans h0 (by positivity)
  · by_cases hd1 : affDim F T = 1
    · -- d₀ = 1: single-term dual λ_⊤ = T.card - 1 gives cost T.card - 1 ≤ 4 * (T.card - 1) / 3
      let D : DualCert F 2 T := {
        J := 1, U := fun _ => ⊤, lam := fun _ => ((T.card - 1 : ℕ) : ℝ), hlam_nonneg := fun _ => Nat.cast_nonneg _
        hcover := fun K => by
          rw [Fin.sum_univ_one, inf_top_eq]
          have hKle1 : finrank F K ≤ 1 := by have := Submodule.finrank_le K; omega
          interval_cases hKd : finrank F K
          · rw [Submodule.finrank_eq_zero.mp hKd, deltaEll_two_bot]; simp
          · rw [Nat.cast_one, mul_one]; exact_mod_cast deltaEll_le_card_sub_one 2 T K
      }
      have hcost : D.cost = ((T.card - 1 : ℕ) : ℝ) := by
        unfold DualCert.cost; rw [Fin.sum_univ_one]; simp [D, finrank_top, hdim_eq, hd1]
      have hle : T.card - 1 ≤ 4 * (S.card - 1) / 3 := by omega
      exact le_trans (hcost ▸ cbl_le_of_dual D) (by exact_mod_cast hle)
    · by_cases hd2 : affDim F T = 2
      · -- d₀ = 2: Lemma 4(1) gives ≤ T.card (and ≤ 2 when T.card = 3)!
        have hm3 : 3 ≤ T.card := by omega
        have hL4 := lemma_2d_lift_part1 (F := F) (S' := T) (by omega) hm3
        by_cases hT3 : T.card = 3
        · have h2 := hL4.2 hT3 hd2
          have hval : 4 * (S.card - 1) / 3 = 2 := by omega
          rw [hval]; push_cast; exact h2
        · have hle : T.card ≤ 4 * (S.card - 1) / 3 := by
            have : 4 ≤ T.card := by omega
            omega
          exact le_trans hL4.1 (by exact_mod_cast hle)
      · -- Now affDim F T ≥ 3! Check r ≤ 2 via Theorem 3(1)
        by_cases hr2 : affRedundancy F T ≤ 2
        · have hinf := theorem_redundancy_dual_part1 (F := F) hTne (Or.inl hr2)
          have hcbl := le_trans (cbl_le_cblInf 2 T (cblInfSet_bddAbove T)) hinf
          have hred : affDim F T + affRedundancy F T = T.card - 1 := by unfold affRedundancy; omega
          -- Check d₀ + 2r ≤ 4*(m-1)/3 for all 4 ≤ m ≤ 8, d₀ ≥ 3, r ≤ 2:
          -- (m=4,d₀=3,r=0): 3≤4; (m=5,d₀=3,r=1): 5≤5; (m=5,d₀=4,r=0): 4≤5;
          -- (m=6,d₀=3,r=2): 7>6 (handled by Appendix B!); (m=6,d₀=4,r=1): 6≤6; (m=6,d₀=5,r=0): 5≤6;
          -- (m=7,d₀=4,r=2): 8≤8; (m=7,d₀=5,r=1): 7≤8; (m=7,d₀=6,r=0): 6≤8;
          -- (m=8,d₀=5,r=2): 9≤9; (m=8,d₀=6,r=1): 8≤9; (m=8,d₀=7,r=0): 7≤9!
          by_cases h63 : T.card = 6 ∧ affDim F T = 3
          · have hval : 4 * (S.card - 1) / 3 = 6 := by omega
            rw [hval]; push_cast
            exact appendix_b_6_3 (by omega) h63.1 h63.2
          · have hnat : affDim F T + 2 * affRedundancy F T ≤ 4 * (S.card - 1) / 3 := by omega
            have hreal : (affDim F T : ℝ) + 2 * (affRedundancy F T : ℝ) ≤ ((4 * (S.card - 1) / 3 : ℕ) : ℝ) := by
              exact_mod_cast hnat
            linarith
        · -- Remaining cases: 1 ≤ m ≤ 8, d₀ ≥ 3, r = m - 1 - d₀ ≥ 3 ⟹ (m, d₀) ∈ {(7, 3), (8, 3), (8, 4)}!
          have hred : affDim F T + affRedundancy F T = T.card - 1 := by unfold affRedundancy; omega
          have hcases : (T.card = 7 ∧ affDim F T = 3) ∨ (T.card = 8 ∧ affDim F T = 3) ∨ (T.card = 8 ∧ affDim F T = 4) := by
            omega
          rcases hcases with ⟨hm7, hd3⟩ | ⟨hm8', hd3⟩ | ⟨hm8', hd4⟩
          · obtain ⟨D, hDcost, _⟩ := appendix_b_7_3_dual (F := F) (S := T) (by omega) hm7 hd3
            have hval : 4 * (S.card - 1) / 3 = 8 := by omega
            rw [hval]; push_cast; exact le_trans (cbl_le_of_dual D) hDcost
          · have hval : 4 * (S.card - 1) / 3 = 9 := by omega
            rw [hval]; push_cast; exact appendix_b_8_3 (by omega) hm8' hd3
          · have hval : 4 * (S.card - 1) / 3 = 9 := by omega
            rw [hval]; push_cast; exact appendix_b_8_4 (by omega) hm8' hd4

/-- Helper: `BLFeasible` for a direct-sum decomposition `V = K₀ ⊕ K₁` with weights `w = (1, 1)`. -/
lemma blFeasible_two_disjoint {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (K₀ K₁ : Submodule F V) (hdisj : K₀ ⊓ K₁ = ⊥) :
    BLFeasible (fun j : Fin 2 => if j = 0 then K₀ else K₁) (fun _ : Fin 2 => (1 : ℝ)) := by
  refine ⟨fun _ => zero_le_one, fun U => ?_⟩
  rw [Fin.sum_univ_two]
  simp only [ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false, one_mul]
  have hinf : (K₀ ⊓ U) ⊓ (K₁ ⊓ U) = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro v ⟨⟨hv0, _⟩, ⟨hv1, _⟩⟩
    exact (Submodule.mem_bot F).mp (hdisj ▸ ⟨hv0, hv1⟩)
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq (K₀ ⊓ U) (K₁ ⊓ U)
  rw [hinf, finrank_bot, add_zero] at hmod
  have hle : finrank F ↥((K₀ ⊓ U) ⊔ (K₁ ⊓ U)) ≤ finrank F U :=
    Submodule.finrank_mono (sup_le inf_le_right inf_le_right)
  exact_mod_cast (by omega : finrank F ↥(K₀ ⊓ U) + finrank F ↥(K₁ ⊓ U) ≤ finrank F U)

set_option maxHeartbeats 800000 in
/-- **Theorem 5, Part 1 (Field-Independent Lower Bounds)**:
For every field `F` and every `1 ≤ m ≤ 8`, there exists a finite-dimensional `F`-vector space
`Fin d → F` and a set `S` of cardinality `m` with `C_BL(2, S) ≥ ⌊4/3 * (m - 1)⌋`. -/
theorem theorem_cbl2_small_lb (F : Type) [Field F] (m : ℕ) (hm1 : 1 ≤ m) (hm8 : m ≤ 8) :
    ∃ (d : ℕ) (S : Finset (Fin d → F)),
      S.card = m ∧ ((4 * (m - 1) / 3 : ℕ) : ℝ) ≤ CBL (F := F) 2 S := by
  classical
  -- Helper: standard basis vector e i in Fin d → F
  let e : ∀ {d : ℕ}, Fin d → (Fin d → F) := fun i => Pi.single i (1 : F)
  interval_cases m
  · -- m = 1: target 0
    refine ⟨1, ({0} : Finset (Fin 1 → F)), by simp, ?_⟩
    have h0 : (0 : ℝ) ≤ CBL (F := F) 2 ({0} : Finset (Fin 1 → F)) := by
      have hBL : BLFeasible (F := F) (V := Fin 1 → F)
          (Fin.elim0 : Fin 0 → Submodule F (Fin 1 → F)) (Fin.elim0 : Fin 0 → ℝ) :=
        ⟨fun i => i.elim0, fun _ => by simp⟩
      have := le_cbl_of_blFeasible (ℓ := 2) (S := ({0} : Finset (Fin 1 → F))) hBL
      simpa using this
    simpa using h0
  · -- m = 2: target 1, S = {0, e 0} in F^2, K = ⟨e 0⟩, w = 1
    let S : Finset (Fin 2 → F) := {0, e (d := 2) 0}
    have hne : (0 : Fin 2 → F) ≠ e (d := 2) 0 := fun h => by
      have h0 := congrFun h (0 : Fin 2); simp [e] at h0
    have hcard : S.card = 2 := Finset.card_pair hne
    refine ⟨2, S, hcard, ?_⟩
    let K : Submodule F (Fin 2 → F) := Submodule.span F {e (d := 2) 0}
    have hBL : BLFeasible (fun _ : Fin 1 => K) (fun _ => (1 : ℝ)) :=
      ⟨fun _ => zero_le_one, fun U => by
        simp only [Fin.sum_univ_one, one_mul]
        exact_mod_cast Submodule.finrank_mono (inf_le_right : K ⊓ U ≤ U)⟩
    have hdelta : 1 ≤ deltaEll 2 S K := by
      let T : Finset ((Fin 2 → F) ⧸ K) := {K.mkQ 0}
      have hle := le_deltaEll_of_subset (ℓ := 2) (S := S) (K := K) T
        (fun c hc => by rw [Finset.mem_singleton.mp hc]; exact Finset.mem_image_of_mem _ (by simp [S]))
        (by simp [T])
      rw [Finset.sum_singleton] at hle
      have hfib : fiberCard S K (K.mkQ 0) = 2 := by
        unfold fiberCard
        have heq : S.filter (fun p => K.mkQ p = K.mkQ 0) = S :=
          Finset.filter_true_of_mem fun p hp => by
            simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
            rcases hp with rfl | rfl
            · rfl
            · exact mkQ_eq_zero_of_mem (Submodule.subset_span (Set.mem_singleton _))
        rw [heq, hcard]
      omega
    have hle := le_cbl_of_blFeasible (ℓ := 2) (S := S) hBL
    rw [Fin.sum_univ_one, one_mul] at hle
    have h1r : (1 : ℝ) ≤ (deltaEll 2 S K : ℝ) := by exact_mod_cast hdelta
    norm_num; linarith
  · -- m = 3: target 2, S = {0, e 0, e 1} in F^3, K = ⟨e 0, e 1⟩, w = 1
    let S : Finset (Fin 3 → F) := {0, e (d := 3) 0, e (d := 3) 1}
    have h01 : (0 : Fin 3 → F) ≠ e (d := 3) 0 := fun h => by
      have h0 := congrFun h (0 : Fin 3); simp [e] at h0
    have h02 : (0 : Fin 3 → F) ≠ e (d := 3) 1 := fun h => by
      have h0 := congrFun h (1 : Fin 3); simp [e] at h0
    have h12 : e (d := 3) 0 ≠ e (d := 3) 1 := fun h => by
      have h0 := congrFun h (0 : Fin 3); simp [e] at h0
    have hcard : S.card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]
    refine ⟨3, S, hcard, ?_⟩
    let K : Submodule F (Fin 3 → F) := Submodule.span F {e (d := 3) 0, e (d := 3) 1}
    have hBL : BLFeasible (fun _ : Fin 1 => K) (fun _ => (1 : ℝ)) :=
      ⟨fun _ => zero_le_one, fun U => by
        simp only [Fin.sum_univ_one, one_mul]
        exact_mod_cast Submodule.finrank_mono (inf_le_right : K ⊓ U ≤ U)⟩
    have hdelta : 2 ≤ deltaEll 2 S K := by
      let T : Finset ((Fin 3 → F) ⧸ K) := {K.mkQ 0}
      have hle := le_deltaEll_of_subset (ℓ := 2) (S := S) (K := K) T
        (fun c hc => by rw [Finset.mem_singleton.mp hc]; exact Finset.mem_image_of_mem _ (by simp [S]))
        (by simp [T])
      rw [Finset.sum_singleton] at hle
      have hfib : fiberCard S K (K.mkQ 0) = 3 := by
        unfold fiberCard
        have heq : S.filter (fun p => K.mkQ p = K.mkQ 0) = S :=
          Finset.filter_true_of_mem fun p hp => by
            simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
            rcases hp with rfl | rfl | rfl
            · rfl
            · exact mkQ_eq_zero_of_mem (Submodule.subset_span (Set.mem_insert _ _))
            · exact mkQ_eq_zero_of_mem (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
        rw [heq, hcard]
      omega
    have hle := le_cbl_of_blFeasible (ℓ := 2) (S := S) hBL
    rw [Fin.sum_univ_one, one_mul] at hle
    have h2r : (2 : ℝ) ≤ (deltaEll 2 S K : ℝ) := by exact_mod_cast hdelta
    norm_num; linarith
  · -- m = 4: target 4, S = {0, e 0, e 1, e 0 + e 1} in F^2, K₀ = ⟨e 0⟩, K₁ = ⟨e 1⟩, w = (1, 1)
    let p0 : Fin 2 → F := 0
    let p1 : Fin 2 → F := e 0
    let p2 : Fin 2 → F := e 1
    let p3 : Fin 2 → F := e 0 + e 1
    let S : Finset (Fin 2 → F) := {p0, p1, p2, p3}
    have hcard : S.card = 4 := by
      have h01 : p0 ≠ p1 := fun h => by have := congrFun h (0 : Fin 2); simp [p0, p1, e] at this
      have h02 : p0 ≠ p2 := fun h => by have := congrFun h (1 : Fin 2); simp [p0, p2, e] at this
      have h03 : p0 ≠ p3 := fun h => by have := congrFun h (0 : Fin 2); simp [p0, p3, e] at this
      have h12 : p1 ≠ p2 := fun h => by have := congrFun h (0 : Fin 2); simp [p1, p2, e] at this
      have h13 : p1 ≠ p3 := fun h => by have := congrFun h (1 : Fin 2); simp [p1, p3, e] at this
      have h23 : p2 ≠ p3 := fun h => by have := congrFun h (0 : Fin 2); simp [p2, p3, e] at this
      simp [S, h01, h02, h03, h12, h13, h23]
    refine ⟨2, S, hcard, ?_⟩
    let K0 : Submodule F (Fin 2 → F) := Submodule.span F {e 0}
    let K1 : Submodule F (Fin 2 → F) := Submodule.span F {e 1}
    have hdisj : K0 ⊓ K1 = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro v ⟨h0, h1⟩
      rcases Submodule.mem_span_singleton.mp h0 with ⟨a, rfl⟩
      rcases Submodule.mem_span_singleton.mp h1 with ⟨b, hb⟩
      have ha : a = 0 := by simpa [e] using (congrFun hb 0).symm
      simp [ha]
    have hBL := blFeasible_two_disjoint K0 K1 hdisj
    have hd0 : 2 ≤ deltaEll 2 S K0 := by
      have him2 : (S.image K0.mkQ).card ≤ 2 := by
        have hsub : S.image K0.mkQ ⊆ {K0.mkQ p0, K0.mkQ p2} := by
          intro c hc; rcases Finset.mem_image.mp hc with ⟨x, hx, rfl⟩
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert.mpr (Or.inl (mkQ_eq_zero_of_mem (Submodule.subset_span (Set.mem_singleton _))))
          · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          · exact Finset.mem_insert_of_mem <| Finset.mem_singleton.mpr <|
            mkQ_eq_of_sub_mem ((by
              have : p3 - p2 = e 0 := by dsimp [p3, p2]; abel
              rw [this]; exact Submodule.subset_span (Set.mem_singleton _)))
        exact le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
      rw [deltaEll_eq_deltaInf_of_card_le him2]; unfold deltaInf; rw [hcard]; omega
    have hd1 : 2 ≤ deltaEll 2 S K1 := by
      have him2 : (S.image K1.mkQ).card ≤ 2 := by
        have hsub : S.image K1.mkQ ⊆ {K1.mkQ p0, K1.mkQ p1} := by
          intro c hc; rcases Finset.mem_image.mp hc with ⟨x, hx, rfl⟩
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          · exact Finset.mem_insert.mpr (Or.inl (mkQ_eq_zero_of_mem (Submodule.subset_span (Set.mem_singleton _))))
          · exact Finset.mem_insert_of_mem <| Finset.mem_singleton.mpr <|
            mkQ_eq_of_sub_mem ((by
              have : p3 - p1 = e 1 := by dsimp [p3, p1]; abel
              rw [this]; exact Submodule.subset_span (Set.mem_singleton _)))
        exact le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
      rw [deltaEll_eq_deltaInf_of_card_le him2]; unfold deltaInf; rw [hcard]; omega
    have hle := le_cbl_of_blFeasible (ℓ := 2) (S := S) hBL
    rw [Fin.sum_univ_two] at hle
    simp only [ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false, one_mul] at hle
    have h0r : (2 : ℝ) ≤ (deltaEll 2 S K0 : ℝ) := by exact_mod_cast hd0
    have h1r : (2 : ℝ) ≤ (deltaEll 2 S K1 : ℝ) := by exact_mod_cast hd1
    norm_num; linarith
  · -- m = 5: target 5, S = {0, e 0, e 1, e 0 + e 1, e 2} in F^3, K₀ = ⟨e 0⟩ (Δ₂ = 2), K₁ = ⟨e 1, e 2⟩ (Δ₂ = 3), w = (1, 1)
    let p0 : Fin 3 → F := 0
    let p1 : Fin 3 → F := e 0
    let p2 : Fin 3 → F := e 1
    let p3 : Fin 3 → F := e 0 + e 1
    let p4 : Fin 3 → F := e 2
    let S : Finset (Fin 3 → F) := {p0, p1, p2, p3, p4}
    have hcard : S.card = 5 := by
      have h01 : p0 ≠ p1 := fun h => (one_ne_zero (α := F)) (by simpa [p0, p1, e] using (congrFun h 0).symm)
      have h02 : p0 ≠ p2 := fun h => (one_ne_zero (α := F)) (by simpa [p0, p2, e] using (congrFun h 1).symm)
      have h03 : p0 ≠ p3 := fun h => (one_ne_zero (α := F)) (by simpa [p0, p3, e] using (congrFun h 0).symm)
      have h04 : p0 ≠ p4 := fun h => (one_ne_zero (α := F)) (by simpa [p0, p4, e] using (congrFun h 2).symm)
      have h12 : p1 ≠ p2 := fun h => (one_ne_zero (α := F)) (by simpa [p1, p2, e] using (congrFun h 0))
      have h13 : p1 ≠ p3 := fun h => (one_ne_zero (α := F)) (by simpa [p1, p3, e] using (congrFun h 1).symm)
      have h14 : p1 ≠ p4 := fun h => (one_ne_zero (α := F)) (by simpa [p1, p4, e] using (congrFun h 0))
      have h23 : p2 ≠ p3 := fun h => (one_ne_zero (α := F)) (by simpa [p2, p3, e] using (congrFun h 0).symm)
      have h24 : p2 ≠ p4 := fun h => (one_ne_zero (α := F)) (by simpa [p2, p4, e] using (congrFun h 1))
      have h34 : p3 ≠ p4 := fun h => (one_ne_zero (α := F)) (by simpa [p3, p4, e] using (congrFun h 0))
      simp [S, h01, h02, h03, h04, h12, h13, h14, h23, h24, h34]
    refine ⟨3, S, hcard, ?_⟩
    let K0 : Submodule F (Fin 3 → F) := Submodule.span F {e 0}
    let K1 : Submodule F (Fin 3 → F) := Submodule.span F {e 1, e 2}
    have hdisj : K0 ⊓ K1 = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro v ⟨h0, h1⟩
      rcases Submodule.mem_span_singleton.mp h0 with ⟨a, rfl⟩
      have h0v : (a • e (d := 3) 0) 0 = 0 := by
        have hsub : K1 ≤ LinearMap.ker (LinearMap.proj (R := F) (0 : Fin 3)) := by
          apply Submodule.span_le.mpr; rintro x (rfl | rfl) <;> simp [e]
        exact hsub h1
      have ha : a = 0 := by simpa [e] using h0v
      simp [ha]
    have hBL := blFeasible_two_disjoint K0 K1 hdisj
    have hd0 : 2 ≤ deltaEll 2 S K0 := by
      have hne02 : K0.mkQ p0 ≠ K0.mkQ p2 := fun h => by
        have hmem : p2 - p0 ∈ K0 := sub_mem_of_mkQ_eq h.symm
        rcases Submodule.mem_span_singleton.mp hmem with ⟨a, ha⟩
        have h1 := congrFun ha 1; simp [p2, p0, e] at h1
      let T : Finset ((Fin 3 → F) ⧸ K0) := {K0.mkQ p0, K0.mkQ p2}
      have hTsub : T ⊆ S.image K0.mkQ := by
        intro c hc; simp only [T, Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl
        · exact Finset.mem_image_of_mem _ (by simp [S])
        · exact Finset.mem_image_of_mem _ (by simp [S])
      have h01 : p0 ≠ p1 := fun h => (one_ne_zero (α := F)) (by simpa [p0, p1, e] using (congrFun h 0).symm)
      have h23 : p2 ≠ p3 := fun h => (one_ne_zero (α := F)) (by simpa [p2, p3, e] using (congrFun h 0).symm)
      have hf0 : 2 ≤ fiberCard S K0 (K0.mkQ p0) := by
        have hsub : ({p0, p1} : Finset _) ⊆ S.filter (fun p => K0.mkQ p = K0.mkQ p0) := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨by simp [S], rfl⟩
          · exact Finset.mem_filter.mpr ⟨by simp [S], mkQ_eq_zero_of_mem (Submodule.subset_span (Set.mem_singleton _))⟩
        calc 2 = ({p0, p1} : Finset _).card := (Finset.card_pair h01).symm
          _ ≤ fiberCard S K0 (K0.mkQ p0) := Finset.card_le_card hsub
      have hf2 : 2 ≤ fiberCard S K0 (K0.mkQ p2) := by
        have hsub : ({p2, p3} : Finset _) ⊆ S.filter (fun p => K0.mkQ p = K0.mkQ p2) := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨by simp [S], rfl⟩
          · exact Finset.mem_filter.mpr ⟨by simp [S], sub_eq_zero.mp (by
              rw [← map_sub]; exact mkQ_eq_zero_of_mem (by
                have : p3 - p2 = e 0 := by dsimp [p3, p2]; abel
                rw [this]; exact Submodule.subset_span (Set.mem_singleton _)))⟩
        calc 2 = ({p2, p3} : Finset _).card := (Finset.card_pair h23).symm
          _ ≤ fiberCard S K0 (K0.mkQ p2) := Finset.card_le_card hsub
      have hle := le_deltaEll_of_subset (ℓ := 2) T hTsub Finset.card_le_two
      rw [Finset.sum_pair hne02] at hle; omega
    have hd1 : 3 ≤ deltaEll 2 S K1 := by
      have him2 : (S.image K1.mkQ).card ≤ 2 := by
        have hsub : S.image K1.mkQ ⊆ {K1.mkQ p0, K1.mkQ p1} := by
          intro c hc; rcases Finset.mem_image.mp hc with ⟨x, hx, rfl⟩
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          · exact Finset.mem_insert.mpr (Or.inl (mkQ_eq_zero_of_mem (Submodule.subset_span (Set.mem_insert _ _))))
          · exact Finset.mem_insert_of_mem <| Finset.mem_singleton.mpr <|
            mkQ_eq_of_sub_mem ((by
              have : p3 - p1 = e 1 := by dsimp [p3, p1]; abel
              rw [this]; exact Submodule.subset_span (Set.mem_insert _ _)))
          · exact Finset.mem_insert.mpr (Or.inl (mkQ_eq_zero_of_mem (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))))
        exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
      rw [deltaEll_eq_deltaInf_of_card_le him2]; unfold deltaInf; rw [hcard]; omega
    have hle := le_cbl_of_blFeasible (ℓ := 2) (S := S) hBL
    rw [Fin.sum_univ_two] at hle
    simp only [ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false, one_mul] at hle
    have h0r : (2 : ℝ) ≤ (deltaEll 2 S K0 : ℝ) := by exact_mod_cast hd0
    have h1r : (3 : ℝ) ≤ (deltaEll 2 S K1 : ℝ) := by exact_mod_cast hd1
    norm_num; linarith
  · -- m = 6: target 6, S = {0, e 0, e 1, e 0 + e 1, e 2, e 0 + e 2} in F^3, K₀ = ⟨e 0⟩ (Δ₂ = 2), K₁ = ⟨e 1, e 2⟩ (Δ₂ = 4)
    let p0 : Fin 3 → F := 0
    let p1 : Fin 3 → F := e 0
    let p2 : Fin 3 → F := e 1
    let p3 : Fin 3 → F := e 0 + e 1
    let p4 : Fin 3 → F := e 2
    let p5 : Fin 3 → F := e 0 + e 2
    let S : Finset (Fin 3 → F) := {p0, p1, p2, p3, p4, p5}
    have hcard : S.card = 6 := by
      have h01 : p0 ≠ p1 := fun h => (one_ne_zero (α := F)) (by simpa [p0, p1, e] using (congrFun h 0).symm)
      have h02 : p0 ≠ p2 := fun h => (one_ne_zero (α := F)) (by simpa [p0, p2, e] using (congrFun h 1).symm)
      have h03 : p0 ≠ p3 := fun h => (one_ne_zero (α := F)) (by simpa [p0, p3, e] using (congrFun h 0).symm)
      have h04 : p0 ≠ p4 := fun h => (one_ne_zero (α := F)) (by simpa [p0, p4, e] using (congrFun h 2).symm)
      have h05 : p0 ≠ p5 := fun h => (one_ne_zero (α := F)) (by simpa [p0, p5, e] using (congrFun h 0).symm)
      have h12 : p1 ≠ p2 := fun h => (one_ne_zero (α := F)) (by simpa [p1, p2, e] using (congrFun h 0))
      have h13 : p1 ≠ p3 := fun h => (one_ne_zero (α := F)) (by simpa [p1, p3, e] using (congrFun h 1).symm)
      have h14 : p1 ≠ p4 := fun h => (one_ne_zero (α := F)) (by simpa [p1, p4, e] using (congrFun h 0))
      have h15 : p1 ≠ p5 := fun h => (one_ne_zero (α := F)) (by simpa [p1, p5, e] using (congrFun h 2).symm)
      have h23 : p2 ≠ p3 := fun h => (one_ne_zero (α := F)) (by simpa [p2, p3, e] using (congrFun h 0).symm)
      have h24 : p2 ≠ p4 := fun h => (one_ne_zero (α := F)) (by simpa [p2, p4, e] using (congrFun h 1))
      have h25 : p2 ≠ p5 := fun h => (one_ne_zero (α := F)) (by simpa [p2, p5, e] using (congrFun h 1))
      have h34 : p3 ≠ p4 := fun h => (one_ne_zero (α := F)) (by simpa [p3, p4, e] using (congrFun h 0))
      have h35 : p3 ≠ p5 := fun h => (one_ne_zero (α := F)) (by simpa [p3, p5, e] using (congrFun h 1))
      have h45 : p4 ≠ p5 := fun h => (one_ne_zero (α := F)) (by simpa [p4, p5, e] using (congrFun h 0).symm)
      simp [S, h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45]
    refine ⟨3, S, hcard, ?_⟩
    let K0 : Submodule F (Fin 3 → F) := Submodule.span F {e 0}
    let K1 : Submodule F (Fin 3 → F) := Submodule.span F {e 1, e 2}
    have hdisj : K0 ⊓ K1 = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro v ⟨h0, h1⟩
      rcases Submodule.mem_span_singleton.mp h0 with ⟨a, rfl⟩
      have h0v : (a • e (d := 3) 0) 0 = 0 := by
        have hsub : K1 ≤ LinearMap.ker (LinearMap.proj (R := F) (0 : Fin 3)) := by
          apply Submodule.span_le.mpr; rintro x (rfl | rfl) <;> simp [e]
        exact hsub h1
      have ha : a = 0 := by simpa [e] using h0v
      simp [ha]
    have hBL := blFeasible_two_disjoint K0 K1 hdisj
    have hd0 : 2 ≤ deltaEll 2 S K0 := by
      have hne02 : K0.mkQ p0 ≠ K0.mkQ p2 := fun h => by
        have hmem : p2 - p0 ∈ K0 := sub_mem_of_mkQ_eq h.symm
        rcases Submodule.mem_span_singleton.mp hmem with ⟨a, ha⟩
        have h1 := congrFun ha 1; simp [p2, p0, e] at h1
      let T : Finset ((Fin 3 → F) ⧸ K0) := {K0.mkQ p0, K0.mkQ p2}
      have hTsub : T ⊆ S.image K0.mkQ := by
        intro c hc; simp only [T, Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl
        · exact Finset.mem_image_of_mem _ (by simp [S])
        · exact Finset.mem_image_of_mem _ (by simp [S])
      have h01 : p0 ≠ p1 := fun h => (one_ne_zero (α := F)) (by simpa [p0, p1, e] using (congrFun h 0).symm)
      have h23 : p2 ≠ p3 := fun h => (one_ne_zero (α := F)) (by simpa [p2, p3, e] using (congrFun h 0).symm)
      have hf0 : 2 ≤ fiberCard S K0 (K0.mkQ p0) := by
        have hsub : ({p0, p1} : Finset _) ⊆ S.filter (fun p => K0.mkQ p = K0.mkQ p0) := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨by simp [S], rfl⟩
          · exact Finset.mem_filter.mpr ⟨by simp [S], mkQ_eq_zero_of_mem (Submodule.subset_span (Set.mem_singleton _))⟩
        calc 2 = ({p0, p1} : Finset _).card := (Finset.card_pair h01).symm
          _ ≤ fiberCard S K0 (K0.mkQ p0) := Finset.card_le_card hsub
      have hf2 : 2 ≤ fiberCard S K0 (K0.mkQ p2) := by
        have hsub : ({p2, p3} : Finset _) ⊆ S.filter (fun p => K0.mkQ p = K0.mkQ p2) := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨by simp [S], rfl⟩
          · exact Finset.mem_filter.mpr ⟨by simp [S], sub_eq_zero.mp (by
              rw [← map_sub]; exact mkQ_eq_zero_of_mem (by
                have : p3 - p2 = e 0 := by dsimp [p3, p2]; abel
                rw [this]; exact Submodule.subset_span (Set.mem_singleton _)))⟩
        calc 2 = ({p2, p3} : Finset _).card := (Finset.card_pair h23).symm
          _ ≤ fiberCard S K0 (K0.mkQ p2) := Finset.card_le_card hsub
      have hle := le_deltaEll_of_subset (ℓ := 2) T hTsub Finset.card_le_two
      rw [Finset.sum_pair hne02] at hle; omega
    have hd1 : 4 ≤ deltaEll 2 S K1 := by
      have him2 : (S.image K1.mkQ).card ≤ 2 := by
        have hsub : S.image K1.mkQ ⊆ {K1.mkQ p0, K1.mkQ p1} := by
          intro c hc; rcases Finset.mem_image.mp hc with ⟨x, hx, rfl⟩
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          · exact Finset.mem_insert.mpr (Or.inl (mkQ_eq_zero_of_mem (Submodule.subset_span (Set.mem_insert _ _))))
          · exact Finset.mem_insert_of_mem <| Finset.mem_singleton.mpr <|
            mkQ_eq_of_sub_mem ((by
              have : p3 - p1 = e 1 := by dsimp [p3, p1]; abel
              rw [this]; exact Submodule.subset_span (Set.mem_insert _ _)))
          · exact Finset.mem_insert.mpr (Or.inl (mkQ_eq_zero_of_mem (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))))
          · exact Finset.mem_insert_of_mem <| Finset.mem_singleton.mpr <|
            mkQ_eq_of_sub_mem ((by
              have : p5 - p1 = e 2 := by dsimp [p5, p1]; abel
              rw [this]; exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
        exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
      rw [deltaEll_eq_deltaInf_of_card_le him2]; unfold deltaInf; rw [hcard]; omega
    have hle := le_cbl_of_blFeasible (ℓ := 2) (S := S) hBL
    rw [Fin.sum_univ_two] at hle
    simp only [ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false, one_mul] at hle
    have h0r : (2 : ℝ) ≤ (deltaEll 2 S K0 : ℝ) := by exact_mod_cast hd0
    have h1r : (4 : ℝ) ≤ (deltaEll 2 S K1 : ℝ) := by exact_mod_cast hd1
    norm_num; linarith
  · -- m = 7: target 8, two {0,1}² squares sharing 0 in F^4, using the 4 standard axes with w = 1 each (4 * 2 = 8)
    let p0 : Fin 4 → F := 0
    let p1 : Fin 4 → F := e 0
    let p2 : Fin 4 → F := e 1
    let p3 : Fin 4 → F := e 0 + e 1
    let p4 : Fin 4 → F := e 2
    let p5 : Fin 4 → F := e 3
    let p6 : Fin 4 → F := e 2 + e 3
    let S : Finset (Fin 4 → F) := {p0, p1, p2, p3, p4, p5, p6}
    have hcard : S.card = 7 := by
      have h01 : p0 ≠ p1 := fun h => (one_ne_zero (α := F)) (by simpa [p0, p1, e] using (congrFun h 0).symm)
      have h02 : p0 ≠ p2 := fun h => (one_ne_zero (α := F)) (by simpa [p0, p2, e] using (congrFun h 1).symm)
      have h03 : p0 ≠ p3 := fun h => (one_ne_zero (α := F)) (by simpa [p0, p3, e] using (congrFun h 0).symm)
      have h04 : p0 ≠ p4 := fun h => (one_ne_zero (α := F)) (by simpa [p0, p4, e] using (congrFun h 2).symm)
      have h05 : p0 ≠ p5 := fun h => (one_ne_zero (α := F)) (by simpa [p0, p5, e] using (congrFun h 3).symm)
      have h06 : p0 ≠ p6 := fun h => (one_ne_zero (α := F)) (by simpa [p0, p6, e] using (congrFun h 2).symm)
      have h12 : p1 ≠ p2 := fun h => (one_ne_zero (α := F)) (by simpa [p1, p2, e] using (congrFun h 0))
      have h13 : p1 ≠ p3 := fun h => (one_ne_zero (α := F)) (by simpa [p1, p3, e] using (congrFun h 1).symm)
      have h14 : p1 ≠ p4 := fun h => (one_ne_zero (α := F)) (by simpa [p1, p4, e] using (congrFun h 0))
      have h15 : p1 ≠ p5 := fun h => (one_ne_zero (α := F)) (by simpa [p1, p5, e] using (congrFun h 0))
      have h16 : p1 ≠ p6 := fun h => (one_ne_zero (α := F)) (by simpa [p1, p6, e] using (congrFun h 0))
      have h23 : p2 ≠ p3 := fun h => (one_ne_zero (α := F)) (by simpa [p2, p3, e] using (congrFun h 0).symm)
      have h24 : p2 ≠ p4 := fun h => (one_ne_zero (α := F)) (by simpa [p2, p4, e] using (congrFun h 1))
      have h25 : p2 ≠ p5 := fun h => (one_ne_zero (α := F)) (by simpa [p2, p5, e] using (congrFun h 1))
      have h26 : p2 ≠ p6 := fun h => (one_ne_zero (α := F)) (by simpa [p2, p6, e] using (congrFun h 1))
      have h34 : p3 ≠ p4 := fun h => (one_ne_zero (α := F)) (by simpa [p3, p4, e] using (congrFun h 0))
      have h35 : p3 ≠ p5 := fun h => (one_ne_zero (α := F)) (by simpa [p3, p5, e] using (congrFun h 0))
      have h36 : p3 ≠ p6 := fun h => (one_ne_zero (α := F)) (by simpa [p3, p6, e] using (congrFun h 0))
      have h45 : p4 ≠ p5 := fun h => (one_ne_zero (α := F)) (by simpa [p4, p5, e] using (congrFun h 2))
      have h46 : p4 ≠ p6 := fun h => (one_ne_zero (α := F)) (by simpa [p4, p6, e] using (congrFun h 3).symm)
      have h56 : p5 ≠ p6 := fun h => (one_ne_zero (α := F)) (by simpa [p5, p6, e] using (congrFun h 2).symm)
      simp [S, h01, h02, h03, h04, h05, h06, h12, h13, h14, h15, h16, h23, h24, h25, h26, h34, h35, h36, h45, h46, h56]
    refine ⟨4, S, hcard, ?_⟩
    have hBL := blFeasible_stdAxes F 4
    have hpair_lb : ∀ (i : Fin 4) (a b c d' : Fin 4 → F),
        a ∈ S → b ∈ S → c ∈ S → d' ∈ S → a ≠ b → c ≠ d' →
        b - a = e i → d' - c = e i → c - a ∉ Submodule.span F {e i} →
        2 ≤ deltaEll 2 S (Submodule.span F {e i}) := by
      intro i a b c d' ha hb hc hd' hab hcd hba hdc hca
      let K := Submodule.span F {e i}
      have hne : K.mkQ a ≠ K.mkQ c := fun h =>
        hca (sub_mem_of_mkQ_eq h.symm)
      let T : Finset ((Fin 4 → F) ⧸ K) := {K.mkQ a, K.mkQ c}
      have hTsub : T ⊆ S.image K.mkQ := by
        intro q hq; simp only [T, Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl
        · exact Finset.mem_image_of_mem _ ha
        · exact Finset.mem_image_of_mem _ hc
      have hfa : 2 ≤ fiberCard S K (K.mkQ a) := by
        have hsub : ({a, b} : Finset _) ⊆ S.filter (fun p => K.mkQ p = K.mkQ a) := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨ha, rfl⟩
          · exact Finset.mem_filter.mpr ⟨hb, mkQ_eq_of_sub_mem ((hba ▸ Submodule.subset_span (Set.mem_singleton _)))⟩
        calc 2 = ({a, b} : Finset _).card := (Finset.card_pair hab).symm
          _ ≤ fiberCard S K (K.mkQ a) := Finset.card_le_card hsub
      have hfc : 2 ≤ fiberCard S K (K.mkQ c) := by
        have hsub : ({c, d'} : Finset _) ⊆ S.filter (fun p => K.mkQ p = K.mkQ c) := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hc, rfl⟩
          · exact Finset.mem_filter.mpr ⟨hd', mkQ_eq_of_sub_mem ((hdc ▸ Submodule.subset_span (Set.mem_singleton _)))⟩
        calc 2 = ({c, d'} : Finset _).card := (Finset.card_pair hcd).symm
          _ ≤ fiberCard S K (K.mkQ c) := Finset.card_le_card hsub
      have hle := le_deltaEll_of_subset (ℓ := 2) T hTsub Finset.card_le_two
      rw [Finset.sum_pair hne] at hle; dsimp [K] at hfa hfc hle; omega
    have hax : ∀ i : Fin 4, 2 ≤ deltaEll 2 S (Submodule.span F {Pi.single i (1 : F)}) := by
      intro i; fin_cases i
      · exact hpair_lb 0 p0 p1 p2 p3 (by simp [S]) (by simp [S]) (by simp [S]) (by simp [S])
          (fun h => (one_ne_zero (α := F)) (by simpa [p0, p1, e] using (congrFun h 0).symm))
          (fun h => (one_ne_zero (α := F)) (by simpa [p2, p3, e] using (congrFun h 0).symm))
          (by dsimp [p0, p1]; abel) (by dsimp [p2, p3]; abel)
          (fun hm => by rcases Submodule.mem_span_singleton.mp hm with ⟨a, ha⟩; have h1 := congrFun ha 1; simp [p2, p0, e] at h1)
      · exact hpair_lb 1 p0 p2 p1 p3 (by simp [S]) (by simp [S]) (by simp [S]) (by simp [S])
          (fun h => (one_ne_zero (α := F)) (by simpa [p0, p2, e] using (congrFun h 1).symm))
          (fun h => (one_ne_zero (α := F)) (by simpa [p1, p3, e] using (congrFun h 1).symm))
          (by dsimp [p0, p2]; abel) (by dsimp [p1, p3]; abel)
          (fun hm => by rcases Submodule.mem_span_singleton.mp hm with ⟨a, ha⟩; have h1 := congrFun ha 0; simp [p1, p0, e] at h1)
      · exact hpair_lb 2 p0 p4 p5 p6 (by simp [S]) (by simp [S]) (by simp [S]) (by simp [S])
          (fun h => (one_ne_zero (α := F)) (by simpa [p0, p4, e] using (congrFun h 2).symm))
          (fun h => (one_ne_zero (α := F)) (by simpa [p5, p6, e] using (congrFun h 2).symm))
          (by dsimp [p0, p4]; abel) (by dsimp [p5, p6]; abel)
          (fun hm => by rcases Submodule.mem_span_singleton.mp hm with ⟨a, ha⟩; have h1 := congrFun ha 3; simp [p5, p0, e] at h1)
      · exact hpair_lb 3 p0 p5 p4 p6 (by simp [S]) (by simp [S]) (by simp [S]) (by simp [S])
          (fun h => (one_ne_zero (α := F)) (by simpa [p0, p5, e] using (congrFun h 3).symm))
          (fun h => (one_ne_zero (α := F)) (by simpa [p4, p6, e] using (congrFun h 3).symm))
          (by dsimp [p0, p5]; abel) (by dsimp [p4, p6]; abel)
          (fun hm => by rcases Submodule.mem_span_singleton.mp hm with ⟨a, ha⟩; have h1 := congrFun ha 2; simp [p4, p0, e] at h1)
    have hle := le_cbl_of_blFeasible (ℓ := 2) (S := S) hBL
    have hsum : (8 : ℝ) ≤ ∑ i : Fin 4, (1 : ℝ) * (deltaEll 2 S (Submodule.span F {Pi.single i (1 : F)}) : ℝ) := by
      have h1 : ∀ i : Fin 4, (2 : ℝ) ≤ (1 : ℝ) * (deltaEll 2 S (Submodule.span F {Pi.single i (1 : F)}) : ℝ) := fun i => by
        rw [one_mul]; exact_mod_cast hax i
      calc (8 : ℝ) = ∑ _i : Fin 4, (2 : ℝ) := by simp; norm_num
        _ ≤ _ := Finset.sum_le_sum fun i _ => h1 i
    norm_num; linarith
  · -- m = 8: target 9, directly from theorem_redundancy_dual_cbl28_lb (5-axis witness in F^5)!
    obtain ⟨S, hcard, _, hlb⟩ := theorem_redundancy_dual_cbl28_lb F
    exact ⟨5, S, hcard, by norm_num; exact hlb⟩

/-- **Unconditional Theorem 3, Part 3**: Sharp folding parameter `s ≥ 4 + 9R / (2ε)` for `(2, 3)`. -/
theorem theorem_redundancy_dual_fold_23 {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {R ε : ℝ} (hR0 : 0 < R) (hR1 : R < 2 / 3) (hε : 0 < ε) (hε_lt : ε < Phi 2 3 R)
    {s n : ℕ} (hs13 : 13 ≤ s) (hs : 4 + 9 * R / (2 * ε) ≤ (s : ℝ))
    {γ : F} {α : Fin n → F}
    (hvalid : ValidFRS F s n (Nat.floor (R * (s : ℝ) * (n : ℝ))) γ α) :
    IsFRSListRecoverable F s n (Nat.floor (R * (s : ℝ) * (n : ℝ))) γ α (Phi 2 3 R - ε) 2 7 :=
  theorem_redundancy_dual_fold_23_of_cbl28
    (fun {V} _ _ _ S hS8 => by
      have h := theorem_cbl2_small_ub (F := F) (S := S) (by omega) (by omega)
      rw [hS8] at h; norm_num at h; exact h)
    hR0 hR1 hε hε_lt hs13 hs hvalid

/-- **Theorem 5, Part 1 (Self-Contained `(2, 3)` Resolution)**:
For every `0 < R < 2/3`, `rhoStar R 2 3 = Phi 2 3 R = 3/4 - 9/8 * R`. -/
theorem rhoStar_2_3_eq_Phi (R : ℝ) (hR0 : 0 < R) (hR1 : R < 2 / 3) :
    rhoStar R 2 3 = Phi 2 3 R ∧ Phi 2 3 R = 3 / 4 - 9 / 8 * R := by
  have hPhi : Phi 2 3 R = 3 / 4 - 9 / 8 * R := by unfold Phi; ring
  have hPhi_pos : 0 < Phi 2 3 R := by linarith
  have hPhi_lt1 : Phi 2 3 R < 1 := by linarith
  refine ⟨le_antisymm (rhoStar_le_Phi 2 3 (by omega) (by omega) R hR0 (by norm_num; exact hR1)) ?_, hPhi⟩
  have hmin : min (Phi 2 3 R) 1 = Phi 2 3 R := min_eq_left (le_of_lt hPhi_lt1)
  rw [← hmin]
  apply le_rhoStar_of_forall_lt (le_of_lt hPhi_pos)
  intro ρ hρ0 hρlt hρ1
  let ε := Phi 2 3 R - ρ
  let ε' := min ε (Phi 2 3 R / 2)
  have hε'0 : 0 < ε' := lt_min (by dsimp [ε]; linarith) (by linarith)
  have hε'_lt : ε' < Phi 2 3 R := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  refine ⟨hρ0, hρ1, max 13 (4 + Nat.ceil (9 * R / (2 * ε'))), fun s hs => ?_⟩
  refine ⟨1, fun n _ F _ _ _ γ α hvalid => ?_⟩
  have hs13 : 13 ≤ s := le_trans (le_max_left _ _) hs
  have hs_eps : (4 : ℝ) + 9 * R / (2 * ε') ≤ (s : ℝ) := by
    have h1 : 4 + Nat.ceil (9 * R / (2 * ε')) ≤ s := le_trans (le_max_right _ _) hs
    have h2 : (4 : ℝ) + (Nat.ceil (9 * R / (2 * ε')) : ℝ) ≤ (s : ℝ) := by exact_mod_cast h1
    linarith [Nat.le_ceil (9 * R / (2 * ε'))]
  have hlr := theorem_redundancy_dual_fold_23 hR0 hR1 hε'0 hε'_lt hs13 hs_eps hvalid
  intro Slist hSlist Mset hMdeg hMmiss
  refine hlr Slist hSlist Mset hMdeg fun f hf => le_trans (hMmiss f hf) ?_
  have hρ_le : ρ ≤ Phi 2 3 R - ε' := by
    have : ε' ≤ ε := min_le_left _ _; dsimp [ε] at this; linarith
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

end Theorem5Part1

/-! ### 7. Theorem 5, Part 2: `C_BL(2, m) ≤ F_2^♯(m)`, `C_BL(2, 16) ≤ 24`, and `ρ*(R, 2, 4) ≥ 7/8 - 3/2 * R` -/

section Theorem5Part2

/-- **Theorem 5, Part 2a**: For every field `F`, finite-dimensional `V`, and `S : Finset V`,
`C_BL(2, S) ≤ F2_sharp S.card`. -/
theorem theorem_cbl2_le_F2_sharp.{v} {F : Type} [Field F] :
    ∀ (m d : ℕ) {V : Type v} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
      (S : Finset V), S.card = m → finrank F V = d →
      ∀ (N : ℕ) (K : Fin N → Submodule F V) (w : Fin N → ℝ),
        BLFeasible K w →
        ∑ i : Fin N, w i * (deltaEll 2 S (K i) : ℝ) ≤ (F2_sharp m : ℝ) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih_m =>
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih_d =>
      intro V _ _ _ S hSm hVd N K w hBL
      classical
      by_cases hm0 : m = 0
      · subst hm0
        have hSe : S = ∅ := Finset.card_eq_zero.mp hSm
        subst hSe
        have hz : ∀ i, deltaEll 2 (∅ : Finset V) (K i) = 0 := fun i => by
          have := deltaEll_le_card_sub_one 2 (∅ : Finset V) (K i); simp at this; exact this
        simp [hz, F2_sharp]
      · by_cases hm8 : m ≤ 8
        · have h1 := theorem_cbl2_small_ub (F := F) (S := S) (by omega) (by omega)
          have h2 := le_cbl_of_blFeasible (ℓ := 2) (S := S) hBL
          have h3 := F2_sharp_eq_floor_four_thirds (by omega : 1 ≤ m) hm8
          rw [hSm] at h1
          have hcast : ((4 * (m - 1) / 3 : ℕ) : ℝ) = (F2_sharp m : ℝ) := by exact_mod_cast h3.symm
          linarith
        · -- m ≥ 9: apply bl_max_tight_or_single!
          have hm9 : 9 ≤ m := by omega
          have hc_nn : ∀ i : Fin N, 0 ≤ (deltaEll 2 S (K i) : ℝ) := fun i => Nat.cast_nonneg _
          have hc_bot : ∀ i : Fin N, K i = ⊥ → (deltaEll 2 S (K i) : ℝ) = 0 := fun i hi => by
            rw [hi, deltaEll_two_bot]; simp
          obtain ⟨w', hBL', hle_w', hcase⟩ := bl_max_tight_or_single K w hBL _ hc_nn hc_bot
          refine le_trans hle_w' ?_
          rcases hcase with ⟨hw'_le1, hcard_le1⟩ | ⟨W, hWne, hWtop, hWtight⟩
          · -- Single-weight case: ∑ w' i * Δ_2 ≤ m - 1 ≤ F2_sharp m
            have hle_m1 : ∑ i : Fin N, w' i * (deltaEll 2 S (K i) : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by
              let P := Finset.univ.filter fun i : Fin N => 0 < w' i
              have hsumP : ∑ i : Fin N, w' i * (deltaEll 2 S (K i) : ℝ) =
                  ∑ i ∈ P, w' i * (deltaEll 2 S (K i) : ℝ) := by
                symm; refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
                have hw0 : w' i = 0 := le_antisymm (not_lt.mp fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)) (hBL'.1 i)
                simp [hw0]
              rw [hsumP]
              rcases P.eq_empty_or_nonempty with hPe | ⟨i₀, hi₀⟩
              · rw [hPe, Finset.sum_empty]; exact Nat.cast_nonneg _
              · have hPeq : P = {i₀} := by
                  ext i; simp only [Finset.mem_singleton]
                  exact ⟨fun hi => Finset.card_le_one.mp hcard_le1 i hi i₀ hi₀, fun h => h ▸ hi₀⟩
                rw [hPeq, Finset.sum_singleton]
                have hd_le : (deltaEll 2 S (K i₀) : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by
                  exact_mod_cast (hSm ▸ deltaEll_le_card_sub_one 2 S (K i₀))
                nlinarith [hw'_le1 i₀, hBL'.1 i₀]
            exact le_trans hle_m1 (by exact_mod_cast F2_sharp_ge_sub_one m)
          · -- Tight proper subspace W: split via deltaEll_splitting at ℓ = 2!
            let X : Finset (V ⧸ W) := S.image W.mkQ
            let Sx : (V ⧸ W) → Finset V := fun x => S.filter (fun p => W.mkQ p = x)
            let H : Fin N → Submodule F (V ⧸ W) := fun i => (K i).map W.mkQ
            have hW_pos : 0 < finrank F W :=
              (Module.finrank_pos_iff (R := F)).mpr (Submodule.nontrivial_iff_ne_bot.mpr hWne)
            have hW_lt : finrank F W < d := by
              rw [← hVd]; exact Submodule.finrank_lt hWtop
            have hQ_lt : finrank F (V ⧸ W) < d := by
              have h := Submodule.finrank_quotient_add_finrank W; omega
            have hBL_W : BLFeasible (fun i => (K i).comap W.subtype) w' := blFeasible_restrict hBL' W
            have hBL_Q : BLFeasible H w' := blFeasible_quotient hBL' W hWtight
            -- Fiber sizes sum to m
            have hsum_Sx : ∑ x ∈ X, (Sx x).card = m := by
              rw [← hSm, Finset.card_eq_sum_card_fiberwise (f := W.mkQ) (t := X) (fun _ hp => Finset.mem_image_of_mem _ hp)]
            have hSx_pos : ∀ x ∈ X, 0 < (Sx x).card := fun x hx => by
              rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
              exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
            -- Check trivial cases p = 1 (all S in one W-coset) or all fibers size 1 (maxR = 1)
            by_cases hp1 : X.card ≤ 1
            · -- All points of S lie in a single W-coset: reduce dimension from d to finrank F W < d!
              obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
              have hSW_mem : ∀ p ∈ S, p - p₀ ∈ W := fun p hp =>
                sub_mem_of_mkQ_eq (Finset.card_le_one.mp hp1 _ (Finset.mem_image_of_mem _ hp) _
                  (Finset.mem_image_of_mem _ hp₀))
              let S_W : Finset W := S.attach.image fun p => ⟨p.val - p₀, hSW_mem p.val p.property⟩
              have hSW_card : S_W.card = m := by
                rw [Finset.card_image_of_injective _ (fun a b h => Subtype.ext (by
                  have := congrArg Subtype.val h; dsimp at this; exact sub_left_injective this)),
                  Finset.card_attach, hSm]
              have hdelta_eq : ∀ i : Fin N, deltaEll 2 S (K i) = deltaEll 2 S_W ((K i).comap W.subtype) := fun i =>
                deltaEll_pullback_subspace hSW_mem
              simp_rw [hdelta_eq]
              exact ih_d (finrank F W) hW_lt S_W hSW_card rfl N _ w' hBL_W
            · by_cases hmax1 : ∀ x ∈ X, (Sx x).card ≤ 1
              · -- All W-fibers have size 1: |X| = m, and Δ_2(S mod K_i) = Δ_2(X mod H_i), reducing dimension to V/W!
                have hXcard : X.card = m := by
                  have h1 : ∀ x ∈ X, (Sx x).card = 1 := fun x hx => le_antisymm (hmax1 x hx) (hSx_pos x hx)
                  rw [← hsum_Sx, Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
                have hle_Q : ∀ i : Fin N, deltaEll 2 S (K i) ≤ deltaEll 2 X (H i) := by
                  intro i
                  have hsp := (deltaEll_splitting 2 S W (K i)).1
                  have hzero1 : ∑ x ∈ X, deltaEll 2 (Sx x) (K i ⊓ W) = 0 := by
                    apply Finset.sum_eq_zero; intro x hx
                    have := deltaEll_le_card_sub_one 2 (Sx x) (K i ⊓ W); have := hmax1 x hx; omega
                  have hmaxR : X.sup (fun x => (Sx x).card) = 1 := by
                    apply le_antisymm (Finset.sup_le fun x hx => hmax1 x hx)
                    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
                    exact le_trans (hSx_pos x hx) (Finset.le_sup (f := fun x => (Sx x).card) hx)
                  rw [hzero1, zero_add, hmaxR] at hsp
                  have hmin : min 2 1 = 1 := rfl
                  rw [hmin, Finset.Icc_self, Finset.sum_singleton] at hsp
                  have hfilt : X.filter (fun x => 1 ≤ (Sx x).card) = X :=
                    Finset.filter_true_of_mem fun x hx => hSx_pos x hx
                  change deltaEll 2 S (K i) ≤ deltaEll 2 (X.filter (fun x => 1 ≤ (Sx x).card)) (H i) at hsp
                  rwa [hfilt] at hsp
                calc ∑ i : Fin N, w' i * (deltaEll 2 S (K i) : ℝ)
                    ≤ ∑ i : Fin N, w' i * (deltaEll 2 X (H i) : ℝ) :=
                      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hle_Q i)) (hBL'.1 i)
                  _ ≤ (F2_sharp m : ℝ) := ih_d (finrank F (V ⧸ W)) hQ_lt X hXcard rfl N H w' hBL_Q
              · -- Genuine nontrivial partition: p = |X| ≥ 2 and maxR ≥ 2 (so every r_x < m and p < m)!
                push Not at hp1 hmax1
                rcases hmax1 with ⟨x₀, hx₀X, hx₀2⟩
                have hSx_lt : ∀ x ∈ X, (Sx x).card < m := by
                  intro x hx
                  obtain ⟨y, hyX, hxy⟩ := Finset.exists_mem_ne (by omega : 1 < X.card) x
                  have hle : (Sx x).card + (Sx y).card ≤ ∑ z ∈ X, (Sx z).card := by
                    rw [← Finset.add_sum_erase _ _ hx]
                    have hy_er : y ∈ X.erase x := Finset.mem_erase.mpr ⟨hxy, hyX⟩
                    have := Finset.single_le_sum (fun z _ => Nat.zero_le ((Sx z).card)) hy_er
                    omega
                  have := hSx_pos y hyX; omega
                have hp_lt : X.card < m := by
                  have h1 : ∀ z ∈ X.erase x₀, 1 ≤ (Sx z).card := fun z hz => hSx_pos z (Finset.mem_of_mem_erase hz)
                  have h2 : ∑ z ∈ X, (Sx z).card = (Sx x₀).card + ∑ z ∈ X.erase x₀, (Sx z).card :=
                    (Finset.add_sum_erase _ _ hx₀X).symm
                  have h3 : (X.erase x₀).card ≤ ∑ z ∈ X.erase x₀, (Sx z).card := by
                    calc (X.erase x₀).card = ∑ _z ∈ X.erase x₀, 1 := by simp
                      _ ≤ _ := Finset.sum_le_sum h1
                  rw [Finset.card_erase_of_mem hx₀X] at h3; omega
                -- Bound each Sx x by F2_sharp (Sx x).card via ih_m!
                have hterm1 : ∑ x ∈ X, ∑ i : Fin N, w' i * (deltaEll 2 (Sx x) (K i ⊓ W) : ℝ) ≤
                    ∑ x ∈ X, (F2_sharp (Sx x).card : ℝ) := by
                  refine Finset.sum_le_sum fun x hx => ?_
                  obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp (hSx_pos x hx)
                  have hSx_mem : ∀ p ∈ Sx x, p - p₀ ∈ W := fun p hp =>
                    sub_mem_of_mkQ_eq ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hp₀).2.symm)
                  let SxW : Finset W := (Sx x).attach.image fun p => ⟨p.val - p₀, hSx_mem p.val p.property⟩
                  have hSxW_card : SxW.card = (Sx x).card := by
                    rw [Finset.card_image_of_injective _ (fun a b h => Subtype.ext (by
                      have := congrArg Subtype.val h; dsimp at this; exact sub_left_injective this)),
                      Finset.card_attach]
                  have hdeq : ∀ i : Fin N, deltaEll 2 (Sx x) (K i ⊓ W) = deltaEll 2 SxW ((K i).comap W.subtype) := by
                    intro i
                    rw [← deltaEll_eq_inf_of_subset_coset 2 (Sx x) p₀ W (K i) hSx_mem]
                    exact deltaEll_pullback_subspace hSx_mem
                  simp_rw [hdeq]
                  exact ih_m (Sx x).card (hSx_lt x hx) (finrank F W) SxW hSxW_card rfl N _ w' hBL_W
                -- Bound both quotient terms:
                -- (a) ∑ w' i * Δ_2(X mod H_i) ≤ F2_sharp |X|, and ∑ w' i * Δ_1(X₂ mod H_i) ≤ |X₂| - 1
                let X2 := X.filter (fun x => 2 ≤ (Sx x).card)
                have hQ_a : ∑ i : Fin N, w' i * ((deltaEll 2 X (H i) + deltaEll 1 X2 (H i) : ℕ) : ℝ) ≤
                    (F2_sharp X.card : ℝ) + ((X2.card - 1 : ℕ) : ℝ) := by
                  simp_rw [Nat.cast_add, mul_add, Finset.sum_add_distrib]
                  have h1 : ∑ i : Fin N, w' i * (deltaEll 2 X (H i) : ℝ) ≤ (F2_sharp X.card : ℝ) :=
                    ih_m X.card hp_lt (finrank F (V ⧸ W)) X rfl rfl N H w' hBL_Q
                  have h2 : ∑ i : Fin N, w' i * (deltaEll 1 X2 (H i) : ℝ) ≤ ((X2.card - 1 : ℕ) : ℝ) := by
                    have h := theorem_delta_bl_bound 1 (by omega) X2 H w' hBL_Q
                    rwa [F_rec_one] at h
                  linarith
                -- (b) ∑ w' i * (2 * Δ_1(X mod H_i)) ≤ 2 * (|X| - 1)
                have hQ_b : ∑ i : Fin N, w' i * ((2 * deltaEll 1 X (H i) : ℕ) : ℝ) ≤
                    ((2 * (X.card - 1) : ℕ) : ℝ) := by
                  have h1 := theorem_delta_bl_bound 1 (by omega) X H w' hBL_Q
                  rw [F_rec_one] at h1
                  have hrew : ∑ i : Fin N, w' i * ((2 * deltaEll 1 X (H i) : ℕ) : ℝ) =
                      2 * ∑ i : Fin N, w' i * (deltaEll 1 X (H i) : ℝ) := by
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by push_cast; ring
                  rw [hrew]; push_cast; linarith
                -- Combine via deltaEll_splitting (both parts)
                have hmaxR2 : 2 ≤ X.sup (fun x => (Sx x).card) :=
                  le_trans hx₀2 (Finset.le_sup (f := fun x => (Sx x).card) hx₀X)
                have hbound_a : ∑ i : Fin N, w' i * (deltaEll 2 S (K i) : ℝ) ≤
                    ∑ x ∈ X, (F2_sharp (Sx x).card : ℝ) + ((F2_sharp X.card + (X2.card - 1) : ℕ) : ℝ) := by
                  have hsp : ∀ i : Fin N, (deltaEll 2 S (K i) : ℝ) ≤
                      ∑ x ∈ X, (deltaEll 2 (Sx x) (K i ⊓ W) : ℝ) + ((deltaEll 2 X (H i) + deltaEll 1 X2 (H i) : ℕ) : ℝ) := by
                    intro i
                    have h := (deltaEll_splitting 2 S W (K i)).1
                    have hmin2 : min 2 (X.sup (fun x => (Sx x).card)) = 2 := min_eq_left hmaxR2
                    rw [hmin2] at h
                    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
                    rw [hIcc, Finset.sum_pair (by omega : (1 : ℕ) ≠ 2)] at h
                    have hfilt1 : X.filter (fun x => 1 ≤ (Sx x).card) = X :=
                      Finset.filter_true_of_mem fun x hx => hSx_pos x hx
                    rw [hfilt1] at h
                    exact_mod_cast h
                  calc ∑ i : Fin N, w' i * (deltaEll 2 S (K i) : ℝ)
                      ≤ ∑ i : Fin N, w' i * (∑ x ∈ X, (deltaEll 2 (Sx x) (K i ⊓ W) : ℝ) +
                          ((deltaEll 2 X (H i) + deltaEll 1 X2 (H i) : ℕ) : ℝ)) :=
                        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hsp i) (hBL'.1 i)
                    _ = (∑ x ∈ X, ∑ i : Fin N, w' i * (deltaEll 2 (Sx x) (K i ⊓ W) : ℝ)) +
                        ∑ i : Fin N, w' i * ((deltaEll 2 X (H i) + deltaEll 1 X2 (H i) : ℕ) : ℝ) := by
                        simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
                        rw [Finset.sum_comm]
                    _ ≤ ∑ x ∈ X, (F2_sharp (Sx x).card : ℝ) + ((F2_sharp X.card + (X2.card - 1) : ℕ) : ℝ) := by
                        rw [Nat.cast_add]; linarith
                have hbound_b : ∑ i : Fin N, w' i * (deltaEll 2 S (K i) : ℝ) ≤
                    ∑ x ∈ X, (F2_sharp (Sx x).card : ℝ) + ((2 * (X.card - 1) : ℕ) : ℝ) := by
                  have hsp : ∀ i : Fin N, (deltaEll 2 S (K i) : ℝ) ≤
                      ∑ x ∈ X, (deltaEll 2 (Sx x) (K i ⊓ W) : ℝ) + ((2 * deltaEll 1 X (H i) : ℕ) : ℝ) := fun i => by
                    exact_mod_cast (deltaEll_splitting 2 S W (K i)).2
                  calc ∑ i : Fin N, w' i * (deltaEll 2 S (K i) : ℝ)
                      ≤ ∑ i : Fin N, w' i * (∑ x ∈ X, (deltaEll 2 (Sx x) (K i ⊓ W) : ℝ) +
                          ((2 * deltaEll 1 X (H i) : ℕ) : ℝ)) :=
                        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hsp i) (hBL'.1 i)
                    _ = (∑ x ∈ X, ∑ i : Fin N, w' i * (deltaEll 2 (Sx x) (K i ⊓ W) : ℝ)) +
                        ∑ i : Fin N, w' i * ((2 * deltaEll 1 X (H i) : ℕ) : ℝ) := by
                        simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
                        rw [Finset.sum_comm]
                    _ ≤ ∑ x ∈ X, (F2_sharp (Sx x).card : ℝ) + ((2 * (X.card - 1) : ℕ) : ℝ) := by linarith
                -- Sort fiber sizes into a descending list r and apply F2_sharp_ge_partition!
                let r : List ℕ := (X.toList.map fun x => (Sx x).card).mergeSort (· ≥ ·)
                have hr_perm : r.Perm (X.toList.map fun x => (Sx x).card) := List.mergeSort_perm _ _
                have hr_sorted : r.Pairwise (· ≥ ·) := List.pairwise_mergeSort' (· ≥ ·) _
                have hr_pos : ∀ y ∈ r, 0 < y := fun y hy => by
                  rcases List.mem_map.mp (hr_perm.subset hy) with ⟨x, hx, rfl⟩
                  exact hSx_pos x (Finset.mem_toList.mp hx)
                have hr_sum : r.sum = m := by
                  rw [hr_perm.sum_eq, sum_map_toList]; exact hsum_Sx
                have hr_len : r.length = X.card := by
                  rw [hr_perm.length_eq, List.length_map, Finset.length_toList]
                have hr_max : ∃ y ∈ r, 2 ≤ y :=
                  ⟨(Sx x₀).card, hr_perm.symm.subset (List.mem_map.mpr ⟨x₀, Finset.mem_toList.mpr hx₀X, rfl⟩), hx₀2⟩
                have hr_c2 : conjPart r 2 = X2.card := by
                  unfold conjPart
                  rw [hr_perm.countP_eq, List.countP_map]
                  have : (X.toList.countP (fun x => decide (2 ≤ (Sx x).card))) = X2.card := by
                    rw [List.countP_eq_length_filter]
                    have hnd : X.toList.Nodup := Finset.nodup_toList X
                    have htoFin : (X.toList.filter (fun x => decide (2 ≤ (Sx x).card))).toFinset = X2 := by
                      ext x; simp [X2]
                    rw [← htoFin, List.toFinset_card_of_nodup (hnd.filter _)]
                  exact this
                have hr_Fsum : (r.map F2_sharp).sum = ∑ x ∈ X, F2_sharp (Sx x).card := by
                  rw [(hr_perm.map F2_sharp).sum_eq, List.map_map, ← sum_map_toList]; rfl
                have hpart := F2_sharp_ge_partition m hm9 r hr_sorted hr_pos hr_sum (by omega) hr_max
                rw [hr_Fsum, hr_len, hr_c2] at hpart
                have hmin_le : ∑ i : Fin N, w' i * (deltaEll 2 S (K i) : ℝ) ≤
                    ((∑ x ∈ X, F2_sharp (Sx x).card + min (F2_sharp X.card + (X2.card - 1)) (2 * (X.card - 1)) : ℕ) : ℝ) := by
                  rw [Nat.cast_add, Nat.cast_sum]
                  rcases le_total (F2_sharp X.card + (X2.card - 1)) (2 * (X.card - 1)) with hle | hle
                  · rw [min_eq_left hle]; exact hbound_a
                  · rw [min_eq_right hle]; exact hbound_b
                exact le_trans hmin_le (by exact_mod_cast hpart)

/-- **Theorem 5, Part 2b**: `C_BL(2, S) ≤ 24` for every `16`-element set `S` over any field. -/
theorem theorem_cbl2_16_le_24 {F : Type} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {S : Finset V} (hS : S.card = 16) :
    CBL (F := F) 2 S ≤ 24 := by
  apply cbl_le_of_bound; intro N K w hBL
  have h := theorem_cbl2_le_F2_sharp (F := F) 16 (finrank F V) S hS rfl N K w hBL
  rw [F2_sharp_16] at h; norm_num at h ⊢; exact h

/-- **Theorem 5, Part 2c**: For every `0 < R < 3/4`, `ρ*(R, 2, 4) ≥ 7/8 - 3/2 * R`. -/
theorem theorem_rhoStar_2_4_comb_lb (R : ℝ) (hR0 : 0 < R) (hR1 : R < 3 / 4) :
    7 / 8 - 3 / 2 * R ≤ rhoStar R 2 4 := by
  by_cases hpos : 0 ≤ 7 / 8 - 3 / 2 * R
  · have hmin : min (7 / 8 - 3 / 2 * R) 1 = 7 / 8 - 3 / 2 * R := min_eq_left (by linarith)
    rw [← hmin]
    apply le_rhoStar_of_forall_lt hpos
    intro ρ hρ0 hρlt hρ1
    let ε := (7 / 8 - 3 / 2 * R) - ρ
    have hε : 0 < ε := by dsimp [ε]; linarith
    refine ⟨hρ0, hρ1, max 15 (14 + Nat.ceil (21 * R / ε)), fun s hs => ?_⟩
    refine ⟨1, fun n _ F _ _ _ γ α hvalid => ?_⟩
    have hs15 : 15 ≤ s := le_trans (le_max_left _ _) hs
    have hsr : 14 + 21 * R / ε ≤ (s : ℝ) := by
      have h1 : 14 + Nat.ceil (21 * R / ε) ≤ s := le_trans (le_max_right _ _) hs
      have h2 : (14 : ℝ) + (Nat.ceil (21 * R / ε) : ℝ) ≤ (s : ℝ) := by exact_mod_cast h1
      linarith [Nat.le_ceil (21 * R / ε)]
    have hk_le : ((Nat.floor (R * (s : ℝ) * (n : ℝ)) : ℕ) : ℝ) ≤ R * (s : ℝ) * (n : ℝ) :=
      Nat.floor_le (by positivity)
    have hρ : ρ ≤ 1 - ((2 : ℝ) + 24 * R * (s : ℝ) / ((s + 2 - 16 : ℕ) : ℝ)) / (16 : ℝ) := by
      have hden_eq : ((s + 2 - 16 : ℕ) : ℝ) = (s : ℝ) - 14 := by
        rw [Nat.cast_sub (by omega : 16 ≤ s + 2), Nat.cast_add]; push_cast; ring
      rw [hden_eq]
      have hs14 : (0 : ℝ) < (s : ℝ) - 14 := by
        have h15 : (15 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs15
        linarith
      have h21 : 21 * R / ((s : ℝ) - 14) ≤ ε := by
        rw [div_le_iff₀ hs14]
        have h1 : 21 * R / ε ≤ (s : ℝ) - 14 := by linarith
        linarith [(div_le_iff₀ hε).mp h1]
      have heq : 1 - (2 + 24 * R * (s : ℝ) / ((s : ℝ) - 14)) / 16 =
          7 / 8 - 3 / 2 * R - 21 * R / ((s : ℝ) - 14) := by
        field_simp [ne_of_gt hs14]; ring
      dsimp [ε] at h21; linarith
    exact frs_list_recoverable_of_cbl_bound hvalid (by omega) (by omega) (by omega) R hk_le
      24 (by norm_num)
      (fun S hSdeg p₀ hp₀ hScard N K w hBL => by
        letI : FiniteDimensional F (Polynomial.degreeLT F (Nat.floor (R * (s : ℝ) * (n : ℝ)))) :=
          finiteDimensional_degreeLT F _
        letI : FiniteDimensional F (affDiffSpan F S) :=
          Submodule.finiteDimensional_of_le (affDiffSpan_le_degreeLT hSdeg)
        let T := S.attach.image fun f => (⟨f.val - p₀, Submodule.subset_span ⟨f.val, f.property, p₀, hp₀, rfl⟩⟩ : affDiffSpan F S)
        have hTcard : T.card = 16 := by
          rw [Finset.card_image_of_injective _ (fun a b h => Subtype.ext (by
            have := congrArg Subtype.val h; dsimp at this; exact sub_left_injective this)),
            Finset.card_attach, hScard]; norm_num
        exact le_trans (le_cbl_of_blFeasible hBL) (theorem_cbl2_16_le_24 hTcard))
      ρ hρ
  · have h0 : (0 : ℝ) ≤ rhoStar R 2 4 := by
      have hmin : min (0 : ℝ) 1 = 0 := by norm_num
      rw [← hmin]; apply le_rhoStar_of_forall_lt le_rfl; intro ρ hρ0 hρlt _; linarith
    linarith

end Theorem5Part2

end

end InfoTheory.PaperProofs.FrsListRecoveryRadiusTradeoff


