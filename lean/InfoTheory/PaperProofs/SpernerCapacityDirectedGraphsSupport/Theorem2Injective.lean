import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.Theorem2Overlapping

/-! Exact disjoint-alphabet array probabilities and upper bounds for Theorem 2. -/

noncomputable section

open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

open InfoTheory InfoTheory.Problems.SpernerCapacityDirectedGraphs

/-! ### Disjoint-alphabet counting -/

private def blockIndicator (P : Prop) : ℝ := @ite ℝ P (Classical.propDecidable P) 1 0

private theorem blockIndicator_eq_if (P : Prop) [Decidable P] :
    blockIndicator P = if P then 1 else 0 := by
  by_cases h : P <;> simp only [blockIndicator, h, ite_true, ite_false]

private theorem sum_independent_block_indicators {P A R : Type*}
    [Fintype P] [DecidableEq P] [Fintype A] [Fintype R] [DecidableEq R]
    (Q : P → A → Prop) :
    (∑ x : (P → A) × (R → Bool), blockIndicator (∀ p, Q p (x.1 p))) =
      (∏ p : P, ∑ v : A, blockIndicator (Q p v)) * (2 : ℝ) ^ Fintype.card R := by
  have hprod (a : P → A) : blockIndicator (∀ p, Q p (a p)) =
      ∏ p : P, blockIndicator (Q p (a p)) := by
    dsimp only [blockIndicator]
    by_cases h : ∀ p, Q p (a p)
    · rw [if_pos h, Finset.prod_eq_one (fun p _ => if_pos (h p))]
    · obtain ⟨p, hp⟩ := not_forall.mp h
      rw [if_neg h]
      exact (Finset.prod_eq_zero (Finset.mem_univ p) (if_neg hp)).symm
  calc
    _ = (∑ a : P → A, blockIndicator (∀ p, Q p (a p))) * (2 : ℝ) ^ Fintype.card R := by
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      change (∑ _ : R → Bool, blockIndicator (∀ p, Q p (a p))) = _
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_bool,
        Nat.cast_pow, Nat.cast_ofNat]
      exact mul_comm _ _
    _ = _ := by simp only [hprod, Fintype.prod_sum]

private theorem signed_block_count {k : ℕ} (hk : 1 ≤ k) (sgn : Fin k → Bool) :
    (∑ v : Fin k → Bool, blockIndicator ((∃ i : Fin k, v i = sgn i) ∧ (∃ i : Fin k, v i ≠ sgn i))) =
      (2 : ℝ) ^ k - 2 := by
  simp only [blockIndicator_eq_if]
  let nsgn : Fin k → Bool := fun i => !sgn i
  have hne_s : sgn ≠ nsgn := fun h => by
    have := congrFun h ⟨0, by omega⟩
    cases h0 : sgn ⟨0, by omega⟩ <;> simp [nsgn, h0] at this
  have hfilt : (Finset.univ.filter (fun v : Fin k → Bool =>
      (∃ i : Fin k, v i = sgn i) ∧ (∃ i : Fin k, v i ≠ sgn i))) =
      Finset.univ \ {sgn, nsgn} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_insert,
      Finset.mem_singleton, not_or]
    constructor
    · rintro ⟨⟨i₁, h1⟩, ⟨i₂, h2⟩⟩
      refine ⟨fun hv => h2 (by rw [hv]), fun hv => ?_⟩
      rw [hv] at h1
      cases hs : sgn i₁ <;> simp [nsgn, hs] at h1
    · rintro ⟨h1, h2⟩
      constructor
      · by_contra hall
        push_neg at hall
        exact h2 (funext fun i => by
          have hi := hall i
          cases hv : v i <;> cases hs : sgn i <;> simp_all [nsgn])
      · by_contra hall
        push_neg at hall
        exact h1 (funext hall)
  rw [Finset.sum_boole, hfilt, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_pair hne_s,
    Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have h2le : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  rw [Nat.cast_sub h2le, Nat.cast_pow, Nat.cast_ofNat]

/-- The unordered tournament edge tested at a row pair and a coordinate. -/
def arrayEdgeOf {n m k : ℕ} (f : Fin m → Fin k → Fin n)
    (hf_inj : ∀ i : Fin k, Function.Injective (fun r : Fin m => f r i))
    (x : {q : Fin m × Fin m // q.1 < q.2} × Fin k) :
    {e : Fin n × Fin n // e.1 < e.2} :=
  edgeBit (f x.1.1.1 x.2) (f x.1.1.2 x.2) (fun h => ne_of_lt x.1.2 (hf_inj x.2 h))

/-- Distinct tests in a disjoint-alphabet array use distinct unordered edges. -/
theorem disjoint_array_edge_injective {n m k : ℕ} (f : Fin m → Fin k → Fin n)
    (hf_inj : ∀ i : Fin k, Function.Injective (fun r : Fin m => f r i))
    (hf_disj : ∀ i₁ i₂ : Fin k, i₁ ≠ i₂ → ∀ r₁ r₂ : Fin m, f r₁ i₁ ≠ f r₂ i₂) :
    Function.Injective (arrayEdgeOf f hf_inj) := by
  rintro ⟨p₁, i₁⟩ ⟨p₂, i₂⟩ heq
  have hval := congrArg Subtype.val heq
  have hpair : (f p₁.1.1 i₁ = f p₂.1.1 i₂ ∧ f p₁.1.2 i₁ = f p₂.1.2 i₂) ∨
      (f p₁.1.1 i₁ = f p₂.1.2 i₂ ∧ f p₁.1.2 i₁ = f p₂.1.1 i₂) := by
    unfold arrayEdgeOf edgeBit at hval
    split_ifs at hval with h1 h2 h2
    · left; exact Prod.mk.inj hval
    · right; exact Prod.mk.inj hval
    · right; have h := Prod.mk.inj hval; exact ⟨h.2, h.1⟩
    · left; have h := Prod.mk.inj hval; exact ⟨h.2, h.1⟩
  have hi : i₁ = i₂ := by
    by_contra hne
    rcases hpair with ⟨ha, _⟩ | ⟨ha, _⟩ <;> exact hf_disj i₁ i₂ hne _ _ ha
  subst hi
  rcases hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact Prod.ext (Subtype.ext (Prod.ext (hf_inj i₁ ha) (hf_inj i₁ hb))) rfl
  · exfalso
    have h1 := hf_inj i₁ ha; have h2 := hf_inj i₁ hb
    have := p₁.2; rw [h1, h2] at this; exact lt_asymm this p₂.2

/-- A row pair in increasing order is the unique representative of its two-set. -/
theorem card_increasingRowPairs (m : ℕ) :
    Fintype.card {q : Fin m × Fin m // q.1 < q.2} = m.choose 2 := by
  have hbij : Fintype.card {q : Fin m × Fin m // q.1 < q.2} = ((Finset.univ : Finset (Fin m)).powersetCard 2).card := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun q _ => {q.1.1, q.1.2}) ?_ ?_ ?_
    · intro q _
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt q.2)⟩
    · intro q₁ _ q₂ _ heq
      have h1 : q₁.1.1 ∈ ({q₂.1.1, q₂.1.2} : Finset (Fin m)) := heq ▸ Finset.mem_insert_self _ _
      have h2 : q₁.1.2 ∈ ({q₂.1.1, q₂.1.2} : Finset (Fin m)) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with ha | ha <;> rcases h2 with hb | hb
      · exfalso; have := q₁.2; rw [ha, hb] at this; exact lt_irrefl _ this
      · exact Subtype.ext (Prod.ext ha hb)
      · exfalso; have := q₁.2; rw [ha, hb] at this; exact lt_asymm this q₂.2
      · exfalso; have := q₁.2; rw [ha, hb] at this; exact lt_irrefl _ this
    · intro s hs
      rcases Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2 with ⟨a, b, hab, rfl⟩
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨⟨(a, b), hlt⟩, Finset.mem_univ _, rfl⟩
      · exact ⟨⟨(b, a), hgt⟩, Finset.mem_univ _, Finset.pair_comm b a⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

set_option maxHeartbeats 2000000 in
/-- Exact success probability of a single disjoint-alphabet injective `m × k` array is `p_k^{C(m, 2)}`. -/
theorem disjoint_array_prob_eq {n m k : ℕ} (hk : 2 ≤ k)
    (f : Fin m → Fin k → Fin n)
    (hf_inj : ∀ i : Fin k, Function.Injective (fun r : Fin m => f r i))
    (hf_disj : ∀ i₁ i₂ : Fin k, i₁ ≠ i₂ → ∀ r₁ r₂ : Fin m, f r₁ i₁ ≠ f r₂ i₂) :
    randomTournamentProb n (fun ori =>
      ∀ r₁ r₂ : Fin m, r₁ ≠ r₂ → ∃ i : Fin k, (tournamentOfBits n ori).edge (f r₁ i) (f r₂ i)) =
      (pkParam k) ^ (m.choose 2) := by
  -- Every unordered row pair `p = (r₁, r₂)` (`r₁ < r₂`) uses `k` distinct edge bits
  -- `e(p, i) = edgeBit (f r₁ i) (f r₂ i)`, and across all `(p, i)` these `k * C(m, 2)` bits are
  -- pairwise distinct! So the `C(m, 2)` row-pair events are independent, each with probability `p_k`.
  rw [randomTournamentProb_eq_boolProb]
  have hev : (fun ori : TournamentBits n =>
      ∀ r₁ r₂ : Fin m, r₁ ≠ r₂ → ∃ i : Fin k, (tournamentOfBits n ori).edge (f r₁ i) (f r₂ i)) =
      (fun ori : TournamentBits n =>
        ∀ p : { q : Fin m × Fin m // q.1 < q.2 },
          nonconstTest (arrayRowPairTest f hf_inj p.1.1 p.1.2 p.2) ori) := by
    funext ori; exact propext (array_sperner_iff_tests f hf_inj ori)
  rw [hev]
  -- Map `({q : Fin m × Fin m // q.1 < q.2} × Fin k) → {e : Fin n × Fin n // e.1 < e.2}` injectively!
  let edgeOf := arrayEdgeOf f hf_inj
  have hedgeOf_inj : Function.Injective edgeOf := disjoint_array_edge_injective f hf_inj hf_disj
  -- Partition `E := {e : Fin n × Fin n // e.1 < e.2}` into `Set.range edgeOf` and its complement!
  let E := { e : Fin n × Fin n // e.1 < e.2 }
  let P := { q : Fin m × Fin m // q.1 < q.2 }
  let usedE : Finset E := Finset.univ.image edgeOf
  let restE : Finset E := Finset.univ \ usedE
  let eSplit : E ≃ (P × Fin k) ⊕ restE :=
    { toFun := fun e =>
        if h : e ∈ usedE then Sum.inl (Classical.choose (Finset.mem_image.mp h))
        else Sum.inr ⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩
      invFun := fun s => match s with
        | Sum.inl x => edgeOf x
        | Sum.inr y => y.1
      left_inv := fun e => by
        dsimp
        split_ifs with h
        · exact (Classical.choose_spec (Finset.mem_image.mp h)).2
        · rfl
      right_inv := fun s => by
        cases s with
        | inl x =>
          have hmem : edgeOf x ∈ usedE := Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
          simp only [hmem, dite_true]
          exact congrArg Sum.inl (hedgeOf_inj (Classical.choose_spec (Finset.mem_image.mp hmem)).2)
        | inr y =>
          have hnot : y.1 ∉ usedE := (Finset.mem_sdiff.mp y.2).2
          simp [hnot] }
  -- Count orientations in `(P → Fin k → Bool) × (restE → Bool)` satisfying all row-pair tests!
  let eBits : (E → Bool) ≃ (P → Fin k → Bool) × (restE → Bool) :=
    (Equiv.arrowCongr eSplit (Equiv.refl Bool)).trans
      ((Equiv.sumArrowEquivProdArrow (P × Fin k) restE Bool).trans
        (Equiv.prodCongr (Equiv.curry P (Fin k) Bool) (Equiv.refl _)))
  have hiff : ∀ (ω : E → Bool),
      (∀ p : P, nonconstTest (arrayRowPairTest f hf_inj p.1.1 p.1.2 p.2) ω) ↔
      (∀ p : P, (∃ i : Fin k, (eBits ω).1 p i = decide (f p.1.1 i < f p.1.2 i)) ∧
                (∃ i : Fin k, (eBits ω).1 p i ≠ decide (f p.1.1 i < f p.1.2 i))) := by
    intro ω
    apply forall_congr'; intro p
    have hev_i : ∀ i : Fin k, (eBits ω).1 p i = ω (edgeOf (p, i)) := fun i => by
      simp [eBits, eSplit]
    constructor
    · rintro ⟨⟨s₁, hs₁, h1⟩, ⟨s₂, hs₂, h2⟩⟩
      rcases Finset.mem_image.mp hs₁ with ⟨i₁, _, rfl⟩
      rcases Finset.mem_image.mp hs₂ with ⟨i₂, _, rfl⟩
      exact ⟨⟨i₁, by rw [hev_i]; exact h1⟩, ⟨i₂, by rw [hev_i]; exact h2⟩⟩
    · rintro ⟨⟨i₁, h1⟩, ⟨i₂, h2⟩⟩
      refine ⟨⟨(_, _), Finset.mem_image.mpr ⟨i₁, Finset.mem_univ _, rfl⟩, ?_⟩,
        ⟨(_, _), Finset.mem_image.mpr ⟨i₂, Finset.mem_univ _, rfl⟩, ?_⟩⟩
      · change ω (edgeOf (p, i₁)) = _
        rw [← hev_i]
        exact h1
      · change ω (edgeOf (p, i₂)) ≠ _
        rw [← hev_i]
        exact h2
  let succeeds (ω : E → Bool) : Prop :=
    ∀ p : P, nonconstTest (arrayRowPairTest f hf_inj p.1.1 p.1.2 p.2) ω
  letI : DecidableEq E := Classical.decEq E
  let edgeInd (ω : E → Bool) : ℝ := blockIndicator (succeeds ω)
  unfold boolProb boolExpect
  change (∑ ω : E → Bool, edgeInd ω) / (2 : ℝ) ^ Fintype.card E = _
  have hsum_equiv := Equiv.sum_comp eBits.symm edgeInd
  rw [← hsum_equiv]
  have hsum_eq : ∑ z : (P → Fin k → Bool) × (restE → Bool), edgeInd (eBits.symm z) =
      (∏ p : P, ((2 : ℝ) ^ k - 2)) * (2 : ℝ) ^ Fintype.card restE := by
    let sign (p : P) (i : Fin k) := decide (f p.1.1 i < f p.1.2 i)
    let Q (p : P) (v : Fin k → Bool) : Prop := (∃ i, v i = sign p i) ∧ (∃ i, v i ≠ sign p i)
    calc
      _ = ∑ z : (P → Fin k → Bool) × (restE → Bool), blockIndicator (∀ p, Q p (z.1 p)) := by
        apply Finset.sum_congr rfl
        intro z _
        unfold edgeInd succeeds
        have h := hiff (eBits.symm z)
        rw [Equiv.apply_symm_apply] at h
        exact congrArg blockIndicator (propext h)
      _ = (∏ p : P, ∑ v : Fin k → Bool, blockIndicator (Q p v)) * (2 : ℝ) ^ Fintype.card restE :=
        sum_independent_block_indicators Q
      _ = _ := by
        congr 1
        exact Finset.prod_congr rfl (fun p _ => signed_block_count (by omega) (sign p))
  rw [hsum_eq]
  have hcardE : Fintype.card E = Fintype.card P * k + Fintype.card restE := by
    rw [Fintype.card_congr eSplit, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have hcardP : Fintype.card P = m.choose 2 := card_increasingRowPairs m
  rw [hcardE, pow_add, mul_div_mul_right _ _ (by positivity), Finset.prod_const,
    Finset.card_univ, hcardP, mul_comm (m.choose 2) k, pow_mul, ← div_pow]
  congr 1
  unfold pkParam
  have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
  rw [sub_div, div_self h2k]
  congr 1
  rw [div_eq_mul_inv, ← zpow_natCast, ← zpow_neg, ← zpow_one_add₀ (by norm_num)]
  congr 1 <;> omega

/-- Disjoint-alphabet upper bound on `d_k(T_n)`:
    `P[d_k(T_n) ≥ m] ≤ n^{k m} * p_k^{C(m, 2)}`. -/
theorem disjointInjectiveSpernerMax_upper_prob_le {n m k : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) :
    randomTournamentProb n (fun ori => m ≤ disjointInjectiveSpernerMax (tournamentOfBits n ori) k) ≤
      (n : ℝ) ^ (k * m) * (pkParam k) ^ (m.choose 2) := by
  let DisjArr := (Finset.univ : Finset (Fin m → Fin k → Fin n)).filter (fun f =>
    (∀ i : Fin k, Function.Injective (fun r : Fin m => f r i)) ∧
    (∀ i₁ i₂ : Fin k, i₁ ≠ i₂ → ∀ r₁ r₂ : Fin m, f r₁ i₁ ≠ f r₂ i₂))
  have hcover : (Finset.univ.filter (fun ori : TournamentBits n =>
      m ≤ disjointInjectiveSpernerMax (tournamentOfBits n ori) k)) ⊆
      DisjArr.biUnion (fun f =>
        Finset.univ.filter (fun ori : TournamentBits n =>
          ∀ r₁ r₂ : Fin m, r₁ ≠ r₂ → ∃ i : Fin k, (tournamentOfBits n ori).edge (f r₁ i) (f r₂ i))) := by
    intro ori hori
    have hge : m ≤ disjointInjectiveSpernerMax (tournamentOfBits n ori) k := (Finset.mem_filter.mp hori).2
    have hne_u : (Finset.univ : Finset (Finset (Fin k → Fin n))).Nonempty := ⟨∅, Finset.mem_univ _⟩
    obtain ⟨C, _, hCeq⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Finset (Fin k → Fin n))) hne_u
      (fun C' : Finset (Fin k → Fin n) =>
        if IsDisjointInjectiveSpernerCode (tournamentOfBits n ori) k C' then C'.card else 0)
    have hCdisj : IsDisjointInjectiveSpernerCode (tournamentOfBits n ori) k C := by
      by_contra hnot
      have h0 : disjointInjectiveSpernerMax (tournamentOfBits n ori) k = 0 := by
        unfold disjointInjectiveSpernerMax; rw [hCeq, if_neg hnot]
      omega
    have hCcard : m ≤ C.card := by
      have : disjointInjectiveSpernerMax (tournamentOfBits n ori) k = C.card := by
        unfold disjointInjectiveSpernerMax; rw [hCeq, if_pos hCdisj]
      omega
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hCcard
    let eS : Fin m ≃ S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hScard])).symm
    let f : Fin m → Fin k → Fin n := fun r i => (eS r).1 i
    have hfinj : ∀ i : Fin k, Function.Injective (fun r : Fin m => f r i) := fun i r₁ r₂ heq =>
      eS.injective (Subtype.ext (hCdisj.1.2 i (eS r₁).1 (hSsub (eS r₁).2) (eS r₂).1 (hSsub (eS r₂).2) heq))
    have hfdisj : ∀ i₁ i₂ : Fin k, i₁ ≠ i₂ → ∀ r₁ r₂ : Fin m, f r₁ i₁ ≠ f r₂ i₂ :=
      fun i₁ i₂ hne r₁ r₂ => hCdisj.2 i₁ i₂ hne (eS r₁).1 (hSsub (eS r₁).2) (eS r₂).1 (hSsub (eS r₂).2)
    refine Finset.mem_biUnion.mpr ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfinj, hfdisj⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r₁ r₂ hr => ?_⟩⟩
    exact hCdisj.1.1 (eS r₁).1 (hSsub (eS r₁).2) (eS r₂).1 (hSsub (eS r₂).2)
      (fun h => hr (eS.injective (Subtype.ext h)))
  have hunion : randomTournamentProb n (fun ori => m ≤ disjointInjectiveSpernerMax (tournamentOfBits n ori) k) ≤
      ∑ f ∈ DisjArr, randomTournamentProb n (fun ori =>
        ∀ r₁ r₂ : Fin m, r₁ ≠ r₂ → ∃ i : Fin k, (tournamentOfBits n ori).edge (f r₁ i) (f r₂ i)) := by
    apply probability_le_sum_of_cover
    intro ori hori
    obtain ⟨f, hf, hs⟩ := Finset.mem_biUnion.mp (hcover (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hori⟩))
    exact ⟨f, hf, (Finset.mem_filter.mp hs).2⟩
  refine hunion.trans ?_
  have hterm : ∀ f ∈ DisjArr,
      randomTournamentProb n (fun ori =>
        ∀ r₁ r₂ : Fin m, r₁ ≠ r₂ → ∃ i : Fin k, (tournamentOfBits n ori).edge (f r₁ i) (f r₂ i)) =
      (pkParam k) ^ (m.choose 2) := fun f hf =>
    disjoint_array_prob_eq hk f (Finset.mem_filter.mp hf).2.1 (Finset.mem_filter.mp hf).2.2
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (pkParam_pos hk).le _)
  have hcard : DisjArr.card ≤ n ^ (k * m) := by
    refine (Finset.card_le_univ _).trans_eq ?_
    simp [Fintype.card_fun, Fintype.card_fin, ← pow_mul, mul_comm]
  exact_mod_cast hcard

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
