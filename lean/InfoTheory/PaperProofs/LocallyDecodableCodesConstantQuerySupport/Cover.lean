import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.Quotient

noncomputable section
open scoped Classical BigOperators
namespace InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
open Finset

variable {k n q : ℕ}

/- Adapted from Ldc3QueryBlocklengthBoundsSupport/LinearHash. -/
set_option maxHeartbeats 1600000 in
open Classical in
/-- **Lemma 5, Part 2 (Augmented-Entropy Pair Cover)**:
    Given `g_1, ..., g_n ∈ F_2^k` (`n ≥ 1`), `τ, γ > 0`, and `k > 1/τ + 2 log_2(2n) / γ`,
    there exist a subspace `W ⊆ F_2^k` of dimension `≤ 1/τ` with every nonzero coset in `F_2^k / W`
    occurring `< τ n` times, a coordinate `i : Fin k` whose standard basis vector `e_i` has nonzero
    projection `b` in `F_2^k / W`, and a set `S ⊆ Fin n` with `|S| < γ n / 2` such that among
    `j ∉ S`, no projected label equals `b` and no two projected labels sum to `b`. -/
theorem lem_linear_cover {k n : ℕ} (hn : 0 < n) (g : Fin n → (Fin k → ZMod 2))
    {τ γ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ)
    (hk : 1 / τ + 2 * Real.logb 2 (2 * n) / γ < (k : ℝ)) :
    ∃ (W : Submodule (ZMod 2) (Fin k → ZMod 2)) (i : Fin k) (S : Finset (Fin n)),
      (Module.finrank (ZMod 2) W : ℝ) ≤ 1 / τ ∧
      (∀ v : (Fin k → ZMod 2) ⧸ W, v ≠ 0 →
        ((Finset.univ.filter fun j : Fin n => Submodule.Quotient.mk (g j) = v).card : ℝ) < τ * n) ∧
      (Submodule.Quotient.mk (Pi.single i (1 : ZMod 2)) : (Fin k → ZMod 2) ⧸ W) ≠ 0 ∧
      (S.card : ℝ) < γ * n / 2 ∧
      (∀ j : Fin n, j ∉ S →
        (Submodule.Quotient.mk (g j) : (Fin k → ZMod 2) ⧸ W) ≠
        Submodule.Quotient.mk (Pi.single i (1 : ZMod 2))) ∧
      (∀ j1 j2 : Fin n, j1 ∉ S → j2 ∉ S →
        (Submodule.Quotient.mk (g j1) : (Fin k → ZMod 2) ⧸ W) +
        Submodule.Quotient.mk (g j2) ≠
        Submodule.Quotient.mk (Pi.single i (1 : ZMod 2))) := by
  obtain ⟨W, hWdim, hWlight⟩ := lem_linear_quotient hn g hτ
  let V0 := (Fin k → ZMod 2) ⧸ W
  set d := Module.finrank (ZMod 2) V0
  have hd_eq : d + Module.finrank (ZMod 2) W = k := by
    have h := Submodule.finrank_quotient_add_finrank W
    simpa [V0, d, Module.finrank_pi] using h
  have hd_gt : 2 * Real.logb 2 (2 * n) / γ < (d : ℝ) := by
    have hkd : (d : ℝ) + (Module.finrank (ZMod 2) W : ℝ) = (k : ℝ) := by exact_mod_cast hd_eq
    linarith
  have hlog_pos : 0 < Real.logb 2 (2 * n) := by
    apply Real.logb_pos (by norm_num)
    have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    linarith
  have hd_pos : 0 < d := by
    have : (0 : ℝ) < (d : ℝ) := lt_trans (by positivity) hd_gt
    exact_mod_cast this
  -- Extract a basis of V0 from the projected standard basis vectors
  let projE : Fin k → V0 := fun i => Submodule.Quotient.mk (Pi.single i (1 : ZMod 2))
  have hspan_top : Submodule.span (ZMod 2) (Set.range projE) = ⊤ := by
    rw [eq_top_iff]; intro v _
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective W v
    have hx : x = ∑ i : Fin k, x i • Pi.single i (1 : ZMod 2) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    change Submodule.mkQ W x ∈ Submodule.span (ZMod 2) (Set.range projE)
    rw [hx, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨s, hs_sub, hs_span, hs_ind⟩ := exists_linearIndependent (ZMod 2) (Set.range projE)
  have hs_top : Submodule.span (ZMod 2) s = ⊤ := hs_span.trans hspan_top
  let B0 : Module.Basis s (ZMod 2) V0 := Module.Basis.mk hs_ind (by simpa [Subtype.range_coe] using le_of_eq hs_top.symm)
  have hcard_s : Fintype.card s = d := by
    have := Module.finrank_eq_card_basis B0
    omega
  let es : Fin d ≃ s := (Fintype.equivFinOfCardEq hcard_s).symm
  let B : Module.Basis (Fin d) (ZMod 2) V0 := B0.reindex es.symm
  have hB_in_range : ∀ r : Fin d, ∃ i : Fin k, projE i = B r := by
    intro r
    have hmem : (es r : V0) ∈ Set.range projE := hs_sub (es r).2
    rcases hmem with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    simpa [B, B0, Module.Basis.reindex_apply, Equiv.symm_symm] using hi
  -- Augmented positions Fin n ⊕ Fin n (card 2n)
  let L : Fin n ⊕ Fin n → (Fin d → ZMod 2) := fun p =>
    match p with
    | Sum.inl j => B.repr (Submodule.Quotient.mk (g j))
    | Sum.inr _ => 0
  let a : (Fin d → ZMod 2) → ℕ := fun u =>
    (Finset.univ.filter fun p : Fin n ⊕ Fin n => L p = u).card
  -- For each r : Fin d, define the cover set S_r ⊆ Fin n and count C_r
  let S_of (r : Fin d) : Finset (Fin n) :=
    Finset.univ.filter fun j : Fin n =>
      let u := L (Sum.inl j)
      let u0 := Function.update u r 0
      if a u0 < a (u0 + Pi.single r 1) then u r = 0 else u r = 1
  -- Key property 1: S_of r covers 1- and 2-position representations of B r
  have hS_no1 : ∀ (r : Fin d) (j : Fin n), j ∉ S_of r →
      (Submodule.Quotient.mk (g j) : V0) ≠ B r := by
    intro r j hj heq
    apply hj
    simp only [S_of, Finset.mem_filter, Finset.mem_univ, true_and]
    have hL : L (Sum.inl j) = Pi.single r 1 := by
      simp only [L, heq, B.repr_self]; ext t; simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
    have hu0 : Function.update (L (Sum.inl j)) r 0 = 0 := by
      rw [hL]; ext t; by_cases htr : t = r <;> simp [htr, Pi.single_apply]
    have ha0 : n ≤ a 0 := by
      have hsub : (Finset.univ.image (Sum.inr : Fin n → Fin n ⊕ Fin n)) ⊆
          Finset.univ.filter fun p : Fin n ⊕ Fin n => L p = 0 := by
        intro p hp; rcases Finset.mem_image.mp hp with ⟨j', _, rfl⟩
        simp [L]
      calc n = (Finset.univ.image (Sum.inr : Fin n → Fin n ⊕ Fin n)).card := by
            rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
        _ ≤ a 0 := Finset.card_le_card hsub
    have ha1 : a (Pi.single r 1) ≤ n := by
      have hsub : (Finset.univ.filter fun p : Fin n ⊕ Fin n => L p = Pi.single r 1) ⊆
          Finset.univ.image (Sum.inl : Fin n → Fin n ⊕ Fin n) := by
        intro p hp
        rcases p with j' | j'
        · exact Finset.mem_image.mpr ⟨j', Finset.mem_univ j', rfl⟩
        · exfalso
          have h0 := (Finset.mem_filter.mp hp).2
          have := congr_fun h0 r
          simp [L, Pi.single_apply] at this
      calc a (Pi.single r 1) ≤ (Finset.univ.image (Sum.inl : Fin n → Fin n ⊕ Fin n)).card :=
            Finset.card_le_card hsub
        _ = n := by rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
    have hnotlt : ¬ (a 0 < a (0 + Pi.single r 1)) := by rw [zero_add]; omega
    rw [hu0, if_neg hnotlt, hL, Pi.single_eq_same]
  have hS_no2 : ∀ (r : Fin d) (j1 j2 : Fin n), j1 ∉ S_of r → j2 ∉ S_of r →
      (Submodule.Quotient.mk (g j1) : V0) + Submodule.Quotient.mk (g j2) ≠ B r := by
    intro r j1 j2 hj1 hj2 heq
    have hsumL : L (Sum.inl j1) + L (Sum.inl j2) = Pi.single r 1 := by
      have hrepr : B.repr ((Submodule.Quotient.mk (g j1) : V0) + Submodule.Quotient.mk (g j2)) =
          B.repr (B r) := congr_arg B.repr heq
      rw [map_add, B.repr_self] at hrepr
      ext t
      have ht := Finsupp.ext_iff.mp hrepr t
      simpa [L, Finsupp.single_apply, Pi.single_apply, eq_comm] using ht
    have hu0_eq : Function.update (L (Sum.inl j1)) r 0 = Function.update (L (Sum.inl j2)) r 0 := by
      ext t
      by_cases htr : t = r
      · simp [htr]
      · simp only [Function.update_of_ne htr]
        have ht := congr_fun hsumL t
        simp only [Pi.add_apply, Pi.single_eq_of_ne htr] at ht
        -- In ZMod 2, a + b = 0 ↔ a = b
        rcases zmod2_cases (L (Sum.inl j1) t) with h1 | h1 <;>
          rcases zmod2_cases (L (Sum.inl j2) t) with h2 | h2 <;> simp [h1, h2] at ht ⊢
    have hr_sum : L (Sum.inl j1) r + L (Sum.inl j2) r = 1 := by
      simpa [Pi.single_eq_same] using congr_fun hsumL r
    simp only [S_of, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
    rw [← hu0_eq] at hj2
    split_ifs at hj1 hj2 with hlt
    · rcases zmod2_cases (L (Sum.inl j1) r) with h1 | h1 <;>
        rcases zmod2_cases (L (Sum.inl j2) r) with h2 | h2 <;> simp [h1, h2] at hj1 hj2 hr_sum
    · rcases zmod2_cases (L (Sum.inl j1) r) with h1 | h1 <;>
        rcases zmod2_cases (L (Sum.inl j2) r) with h2 | h2 <;> simp [h1, h2] at hj1 hj2 hr_sum
  -- Key property 2: |S_of r| = ∑_{u : u r = 0} min (a u) (a (u + e_r))
  let U0 (r : Fin d) : Finset (Fin d → ZMod 2) := Finset.univ.filter fun u => u r = 0
  have hS_card : ∀ r : Fin d,
      (S_of r).card = ∑ u ∈ U0 r, min (a u) (a (u + Pi.single r 1)) := by
    intro r
    have hsplit : (S_of r).card = ∑ u ∈ U0 r,
        (Finset.univ.filter fun j : Fin n =>
          Function.update (L (Sum.inl j)) r 0 = u ∧
          (if a u < a (u + Pi.single r 1) then L (Sum.inl j) r = 0 else L (Sum.inl j) r = 1)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext j
        simp only [S_of, U0, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => ⟨Function.update (L (Sum.inl j)) r 0, by simp, rfl, h⟩,
               fun ⟨u, _, hu, h⟩ => hu ▸ h⟩
      · intro u1 _ u2 _ hne
        exact Finset.disjoint_filter.mpr fun j _ h1 h2 => hne (h1.1.symm.trans h2.1)
    rw [hsplit]
    apply Finset.sum_congr rfl; intro u hu
    have hur : u r = 0 := (Finset.mem_filter.mp hu).2
    -- Helper: for any v ≠ 0, physical count equals augmented count a v
    have hphys : ∀ v : Fin d → ZMod 2, v ≠ 0 →
        (Finset.univ.filter fun j : Fin n => L (Sum.inl j) = v).card = a v := by
      intro v hv
      simp only [a]
      have hcard_img := Finset.card_image_of_injective
        (Finset.univ.filter fun j : Fin n => L (Sum.inl j) = v)
        (Sum.inl_injective (α := Fin n) (β := Fin n))
      rw [← hcard_img]
      congr 1; ext p
      rcases p with j | j
      · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Sum.inl.injEq]
        exact ⟨fun ⟨j', hj', heq⟩ => heq ▸ hj', fun h => ⟨j, h, rfl⟩⟩
      · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          reduceCtorEq, and_false, exists_false, false_iff]
        intro h; exact hv h.symm
    by_cases hlt : a u < a (u + Pi.single r 1)
    · simp_rw [if_pos hlt]
      rw [min_eq_left hlt.le]
      have hu_ne : u ≠ 0 := by
        intro hu0; subst hu0
        have ha0 : n ≤ a 0 := by
          have hsub : (Finset.univ.image (Sum.inr : Fin n → Fin n ⊕ Fin n)) ⊆
              Finset.univ.filter fun p : Fin n ⊕ Fin n => L p = 0 := by
            intro p hp; rcases Finset.mem_image.mp hp with ⟨j', _, rfl⟩; simp [L]
          calc n = (Finset.univ.image (Sum.inr : Fin n → Fin n ⊕ Fin n)).card := by
                rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
            _ ≤ a 0 := Finset.card_le_card hsub
        have ha1 : a (0 + Pi.single r 1) ≤ n := by
          have hsub : (Finset.univ.filter fun p : Fin n ⊕ Fin n => L p = 0 + Pi.single r 1) ⊆
              Finset.univ.image (Sum.inl : Fin n → Fin n ⊕ Fin n) := by
            intro p hp
            rcases p with j' | j'
            · exact Finset.mem_image.mpr ⟨j', Finset.mem_univ j', rfl⟩
            · exfalso; have h0 := (Finset.mem_filter.mp hp).2
              have := congr_fun h0 r; simp [L, Pi.single_apply] at this
          calc a (0 + Pi.single r 1) ≤ (Finset.univ.image (Sum.inl : Fin n → Fin n ⊕ Fin n)).card :=
                Finset.card_le_card hsub
            _ = n := by rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
        omega
      rw [← hphys u hu_ne]
      congr 1; ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hup, hjr⟩
        ext t
        by_cases htr : t = r
        · rw [htr, hjr, hur]
        · have := congr_fun hup t; simpa [Function.update_of_ne htr] using this
      · intro heq; rw [heq]; refine ⟨?_, hur⟩
        ext t; by_cases htr : t = r <;> simp [htr, hur]
    · simp_rw [if_neg hlt]
      rw [min_eq_right (le_of_not_gt hlt)]
      have hu1_ne : u + Pi.single r 1 ≠ 0 := by
        intro h; have := congr_fun h r; simp [hur, Pi.single_eq_same] at this
      rw [← hphys (u + Pi.single r 1) hu1_ne]
      congr 1; ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hup, hjr⟩
        ext t
        by_cases htr : t = r
        · simp [htr, hjr, hur, Pi.single_eq_same]
        · have := congr_fun hup t; simp [Function.update_of_ne htr, Pi.single_eq_of_ne htr] at this ⊢; exact this
      · intro heq; rw [heq]
        refine ⟨?_, by simp [hur, Pi.single_eq_same]⟩
        ext t; by_cases htr : t = r <;> simp [htr, hur, Pi.single_eq_of_ne]
  -- Key property 3: Entropy upper bound (S_of r).card ≤ n * H_2(L_r | L_{-r})
  have hCard_ent : ∀ r : Fin d,
      ((S_of r).card : ℝ) ≤
        (n : ℝ) * unifCondEntropyBit (fun p => decide (L p r = 1))
          (fun p => Function.update (L p) r 0) := by
    intro r
    have h2n_pos : (0 : ℝ) < (2 * n : ℝ) := by positivity
    have hcard_alpha : Fintype.card (Fin n ⊕ Fin n) = 2 * n := by simp; omega
    -- Compute H_2(L_r | L_{-r}) as weighted average of binEntBit
    let Lr : Fin n ⊕ Fin n → Bool := fun p => decide (L p r = 1)
    let Lrest : Fin n ⊕ Fin n → (Fin d → ZMod 2) := fun p => Function.update (L p) r 0
    have hcond_bin : unifCondEntropyBit Lr Lrest =
        ∑ u ∈ U0 r,
          (((a u + a (u + Pi.single r 1) : ℕ) : ℝ) / (2 * n : ℝ)) *
          binEntBit ((a u : ℝ) / ((a u + a (u + Pi.single r 1) : ℕ) : ℝ)) := by
      unfold unifCondEntropyBit unifEntropyBit
      rw [Fintype.sum_prod_type]
      simp only [hcard_alpha, Nat.cast_mul, Nat.cast_ofNat]
      -- For u ∉ U0 r, Lrest p = u is impossible!
      have hrest_zero : ∀ u : Fin d → ZMod 2, u ∉ U0 r →
          (Finset.univ.filter fun p : Fin n ⊕ Fin n => Lrest p = u).card = 0 := by
        intro u hu
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro p _ heq
        apply hu; simp only [U0, Finset.mem_filter, Finset.mem_univ, true_and]
        have := congr_fun heq r; simp [Lrest] at this; exact this.symm
      have hrest_eq : ∀ u ∈ U0 r,
          (Finset.univ.filter fun p : Fin n ⊕ Fin n => Lrest p = u).card = a u + a (u + Pi.single r 1) := by
        intro u hu
        have hur : u r = 0 := (Finset.mem_filter.mp hu).2
        have hdisj : Disjoint (Finset.univ.filter fun p : Fin n ⊕ Fin n => L p = u)
            (Finset.univ.filter fun p : Fin n ⊕ Fin n => L p = u + Pi.single r 1) := by
          apply Finset.disjoint_filter.mpr; intro p _ h1 h2
          have := congr_fun (h1.symm.trans h2) r; simp [hur, Pi.single_eq_same] at this
        rw [← Finset.card_union_of_disjoint hdisj]
        congr 1; ext p
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro heq
          rcases zmod2_cases (L p r) with hz | hz
          · left; ext t; by_cases htr : t = r
            · simp [htr, hur, hz]
            · have := congr_fun heq t; simpa [Lrest, Function.update_of_ne htr] using this
          · right; ext t; by_cases htr : t = r
            · simp [htr, hur, hz, Pi.single_eq_same]
            · have := congr_fun heq t; simpa [Lrest, Function.update_of_ne htr, Pi.single_eq_of_ne htr] using this
        · simp only [Lrest]
          rintro (h | h) <;> rw [h] <;> ext t <;> by_cases htr : t = r <;> simp [htr, hur, Pi.single_eq_of_ne]
      have hpair_false : ∀ u ∈ U0 r,
          (Finset.univ.filter fun p : Fin n ⊕ Fin n => (Lr p, Lrest p) = (false, u)).card = a u := by
        intro u hu
        have hur : u r = 0 := (Finset.mem_filter.mp hu).2
        congr 1; ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, Lr, Lrest, decide_eq_false_iff_not]
        constructor
        · rintro ⟨hneq, hup⟩
          ext t; by_cases htr : t = r
          · rw [htr, hur]; rcases zmod2_cases (L p r) with hz | hz <;> simp [hz] at hneq ⊢
          · have := congr_fun hup t; simpa [Function.update_of_ne htr] using this
        · intro h; rw [h]; refine ⟨by simp [hur], ?_⟩
          ext t; by_cases htr : t = r <;> simp [htr, hur]
      have hpair_true : ∀ u ∈ U0 r,
          (Finset.univ.filter fun p : Fin n ⊕ Fin n => (Lr p, Lrest p) = (true, u)).card = a (u + Pi.single r 1) := by
        intro u hu
        have hur : u r = 0 := (Finset.mem_filter.mp hu).2
        congr 1; ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, Lr, Lrest, decide_eq_true_eq]
        constructor
        · rintro ⟨heq, hup⟩
          ext t; by_cases htr : t = r
          · simp [htr, heq, hur, Pi.single_eq_same]
          · have := congr_fun hup t; simpa [Function.update_of_ne htr, Pi.single_eq_of_ne htr] using this
        · intro h; rw [h]; refine ⟨by simp [hur, Pi.single_eq_same], ?_⟩
          ext t; by_cases htr : t = r <;> simp [htr, hur, Pi.single_eq_of_ne]
      -- Simplify sums over Bool and restrict u to U0 r
      rw [Fintype.sum_bool, sub_neg_eq_add, neg_add_eq_sub, ← Finset.sum_add_distrib]
      have hrestrict1 : ∀ f : (Fin d → ZMod 2) → ℝ, (∀ u ∉ U0 r, f u = 0) →
          ∑ u : Fin d → ZMod 2, f u = ∑ u ∈ U0 r, f u := by
        intro f hf
        rw [← Finset.sum_subset (Finset.subset_univ (U0 r))]
        intro u _ hu; exact hf u hu
      have hpair_zero : ∀ (b : Bool) (u : Fin d → ZMod 2), u ∉ U0 r →
          (Finset.univ.filter fun p : Fin n ⊕ Fin n => (Lr p, Lrest p) = (b, u)).card = 0 := by
        intro b u hu
        have hsub : (Finset.univ.filter fun p : Fin n ⊕ Fin n => (Lr p, Lrest p) = (b, u)) ⊆
            (Finset.univ.filter fun p : Fin n ⊕ Fin n => Lrest p = u) := fun p hp => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hp ⊢; exact hp.2
        have := Finset.card_le_card hsub; have := hrest_zero u hu; omega
      rw [hrestrict1 _ (fun u hu => by rw [hrest_zero u hu]; simp),
          hrestrict1 _ (fun u hu => by rw [hpair_zero true u hu, hpair_zero false u hu]; simp),
          ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro u hu
      rw [hrest_eq u hu, hpair_true u hu, hpair_false u hu]
      set c0 := a u
      set c1 := a (u + Pi.single r 1)
      by_cases hc : c0 + c1 = 0
      · have h0 : c0 = 0 := by omega
        have h1 : c1 = 0 := by omega
        simp [h0, h1, binEntBit]
      · have hcp : (0 : ℝ) < ((c0 + c1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)
        have hsum_c : ((c0 + c1 : ℕ) : ℝ) = (c0 : ℝ) + (c1 : ℝ) := Nat.cast_add c0 c1
        have hcp' : (c0 : ℝ) + (c1 : ℝ) ≠ 0 := by rw [← hsum_c]; exact hcp.ne'
        have h1sub : 1 - (c0 : ℝ) / ((c0 + c1 : ℕ) : ℝ) = (c1 : ℝ) / ((c0 + c1 : ℕ) : ℝ) := by
          rw [hsum_c]; field_simp [hcp']; ring
        unfold binEntBit
        rw [h1sub]
        have hterm0 : ((c0 : ℝ) / (2 * n : ℝ)) * Real.logb 2 ((c0 : ℝ) / (2 * n : ℝ)) =
            ((c0 : ℝ) / (2 * n : ℝ)) * Real.logb 2 ((c0 : ℝ) / ((c0 + c1 : ℕ) : ℝ)) +
            ((c0 : ℝ) / (2 * n : ℝ)) * Real.logb 2 (((c0 + c1 : ℕ) : ℝ) / (2 * n : ℝ)) := by
          by_cases hc0 : c0 = 0
          · simp [hc0]
          · have hc0p : (0 : ℝ) < (c0 : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc0)
            rw [Real.logb_div hc0p.ne' h2n_pos.ne', Real.logb_div hc0p.ne' hcp.ne',
                Real.logb_div hcp.ne' h2n_pos.ne']; ring
        have hterm1 : ((c1 : ℝ) / (2 * n : ℝ)) * Real.logb 2 ((c1 : ℝ) / (2 * n : ℝ)) =
            ((c1 : ℝ) / (2 * n : ℝ)) * Real.logb 2 ((c1 : ℝ) / ((c0 + c1 : ℕ) : ℝ)) +
            ((c1 : ℝ) / (2 * n : ℝ)) * Real.logb 2 (((c0 + c1 : ℕ) : ℝ) / (2 * n : ℝ)) := by
          by_cases hc1 : c1 = 0
          · simp [hc1]
          · have hc1p : (0 : ℝ) < (c1 : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc1)
            rw [Real.logb_div hc1p.ne' h2n_pos.ne', Real.logb_div hc1p.ne' hcp.ne',
                Real.logb_div hcp.ne' h2n_pos.ne']; ring
        rw [hterm0, hterm1, hsum_c]
        field_simp [hcp.ne', h2n_pos.ne']
        ring
    rw [hS_card r, Nat.cast_sum, hcond_bin, Finset.mul_sum]
    apply Finset.sum_le_sum; intro u _
    set c0 := a u
    set c1 := a (u + Pi.single r 1)
    by_cases hc : c0 + c1 = 0
    · have h0 : c0 = 0 := by omega
      have h1 : c1 = 0 := by omega
      simp [h0, h1, binEntBit]
    · have hcp : (0 : ℝ) < ((c0 + c1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)
      have ht0 : 0 ≤ (c0 : ℝ) / ((c0 + c1 : ℕ) : ℝ) := by positivity
      have ht1 : (c0 : ℝ) / ((c0 + c1 : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one hcp]; exact_mod_cast Nat.le_add_right c0 c1
      have hbin := binEntBit_ge_two_min ht0 ht1
      have hmin_eq : 2 * min ((c0 : ℝ) / ((c0 + c1 : ℕ) : ℝ)) (1 - (c0 : ℝ) / ((c0 + c1 : ℕ) : ℝ)) =
          2 * (min c0 c1 : ℝ) / ((c0 + c1 : ℕ) : ℝ) := by
        have hcp' : (c0 : ℝ) + (c1 : ℝ) ≠ 0 := by rw [← Nat.cast_add]; exact hcp.ne'
        have h1sub : 1 - (c0 : ℝ) / ((c0 + c1 : ℕ) : ℝ) = (c1 : ℝ) / ((c0 + c1 : ℕ) : ℝ) := by
          rw [Nat.cast_add]; field_simp [hcp']; ring
        rw [h1sub, min_div_div_right hcp.le, ← Nat.cast_min, mul_div_assoc]
      rw [hmin_eq] at hbin
      have hcoef : (n : ℝ) * (((c0 + c1 : ℕ) : ℝ) / (2 * n : ℝ)) = ((c0 + c1 : ℕ) : ℝ) / 2 := by
        have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
        field_simp [hn']
      rw [← mul_assoc, hcoef]
      have h1 := mul_le_mul_of_nonneg_left hbin (by positivity : (0 : ℝ) ≤ ((c0 + c1 : ℕ) : ℝ) / 2)
      have hlhs : ((c0 + c1 : ℕ) : ℝ) / 2 * (2 * (min c0 c1 : ℝ) / ((c0 + c1 : ℕ) : ℝ)) =
          (min c0 c1 : ℝ) := by
        field_simp [hcp.ne']
      rw [hlhs] at h1
      simpa only [Nat.cast_min] using h1
  -- Sum over r : Fin d using conditioning monotonicity + chain rule
  have hα_pos : 0 < Fintype.card (Fin n ⊕ Fin n) := by simp; omega
  have hsum_S : ∑ r : Fin d, ((S_of r).card : ℝ) ≤ (n : ℝ) * Real.logb 2 (2 * n) := by
    calc ∑ r : Fin d, ((S_of r).card : ℝ)
        ≤ ∑ r : Fin d, (n : ℝ) *
            unifCondEntropyBit (fun p => decide (L p r = 1)) (fun p => Function.update (L p) r 0) :=
          Finset.sum_le_sum fun r _ => hCard_ent r
      _ = (n : ℝ) * ∑ r : Fin d,
            unifCondEntropyBit (fun p => decide (L p r = 1)) (fun p => Function.update (L p) r 0) := by
          rw [Finset.mul_sum]
      _ ≤ (n : ℝ) * unifEntropyBit L :=
          mul_le_mul_of_nonneg_left (unifCondEntropyBit_sum_update_le hα_pos L) (Nat.cast_nonneg n)
      _ ≤ (n : ℝ) * Real.logb 2 (2 * n) := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
          have hle := unifEntropyBit_le_logb_card hα_pos L
          have hcard : (Fintype.card (Fin n ⊕ Fin n) : ℝ) = 2 * n := by simp; ring
          rwa [hcard] at hle
  -- Pigeonhole: some r : Fin d has (S_of r).card < γ * n / 2
  have hsum_lt : ∑ r : Fin d, ((S_of r).card : ℝ) < ∑ _r : Fin d, (γ * n / 2) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 : (n : ℝ) * Real.logb 2 (2 * n) < (d : ℝ) * (γ * n / 2) := by
      have h2 := (div_lt_iff₀ hγ).mp hd_gt
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      nlinarith
    linarith
  obtain ⟨r, _, hr_lt⟩ := Finset.exists_lt_of_sum_lt hsum_lt
  obtain ⟨i, hi⟩ := hB_in_range r
  refine ⟨W, i, S_of r, hWdim, hWlight, ?_, hr_lt, ?_, ?_⟩
  · change projE i ≠ 0; rw [hi]; exact B.ne_zero r
  · intro j hj; change Submodule.Quotient.mk (g j) ≠ projE i; rw [hi]; exact hS_no1 r j hj
  · intro j1 j2 hj1 hj2; change Submodule.Quotient.mk (g j1) + Submodule.Quotient.mk (g j2) ≠ projE i; rw [hi]; exact hS_no2 r j1 j2 hj1 hj2


open Lean in
run_cmd do
  for nm in #[``lem_linear_cover] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
end
