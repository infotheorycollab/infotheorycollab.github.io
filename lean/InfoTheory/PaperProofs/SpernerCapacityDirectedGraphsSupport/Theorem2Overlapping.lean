import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.HeteroFinnerLemma

/-! Finite overlapping-alphabet bounds and shared array definitions for Theorems 2 and 5. -/

noncomputable section

open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

open InfoTheory InfoTheory.Problems.SpernerCapacityDirectedGraphs

/-! ### Helper lemmas connecting `randomTournamentProb` and `boolProb` -/

theorem randomTournamentProb_eq_boolProb (n : ℕ) (P : TournamentBits n → Prop) :
    randomTournamentProb n P = boolProb { p : Fin n × Fin n // p.1 < p.2 } P := by
  unfold randomTournamentProb boolProb boolExpect
  rw [Finset.sum_boole]
  congr 1
  · congr 1
    apply congrArg Finset.card
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  · have hcard : Fintype.card (TournamentBits n) = 2 ^ Fintype.card { p : Fin n × Fin n // p.1 < p.2 } := by
      change Fintype.card ({ p : Fin n × Fin n // p.1 < p.2 } → Bool) = _
      rw [Fintype.card_fun, Fintype.card_bool]
    exact_mod_cast hcard

theorem probability_le_sum_of_cover {n : ℕ} {ι : Type*} (s : Finset ι)
    (P : TournamentBits n → Prop) (Q : ι → TournamentBits n → Prop)
    (hcover : ∀ ω, P ω → ∃ i ∈ s, Q i ω) :
    randomTournamentProb n P ≤ ∑ i ∈ s, randomTournamentProb n (Q i) := by
  unfold randomTournamentProb
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hsub : (Finset.univ.filter P) ⊆ s.biUnion (fun i => Finset.univ.filter (Q i)) := by
    intro ω hω
    obtain ⟨i, hi, hQi⟩ := hcover ω (Finset.mem_filter.mp hω).2
    exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQi⟩⟩
  exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le

/-- Canonical unordered edge bit for a pair `(u, v)` with `u ≠ v`. -/
def edgeBit {n : ℕ} (u v : Fin n) (hne : u ≠ v) : { p : Fin n × Fin n // p.1 < p.2 } :=
  if h : u < v then ⟨(u, v), h⟩ else ⟨(v, u), lt_of_le_of_ne (not_lt.mp h) hne.symm⟩

theorem edgeBit_comm {n : ℕ} (u v : Fin n) (hne : u ≠ v) :
    edgeBit u v hne = edgeBit v u hne.symm := by
  unfold edgeBit
  by_cases h : u < v
  · have h' : ¬ v < u := not_lt.mpr h.le
    simp [h, h']
  · have h' : v < u := lt_of_le_of_ne (not_lt.mp h) hne.symm
    simp [h, h']

private theorem edgeBit_right_injective {n : ℕ} {u v w : Fin n}
    (hv : u ≠ v) (hw : u ≠ w) (h : edgeBit u v hv = edgeBit u w hw) : v = w := by
  by_cases hu : u < v <;> by_cases hu' : u < w
  · simp only [edgeBit, hu, hu', dite_true, Subtype.mk.injEq, Prod.mk.injEq] at h
    exact h.2
  · simp only [edgeBit, hu, hu', dite_true, dite_false, Subtype.mk.injEq, Prod.mk.injEq] at h
    exact (hw h.1).elim
  · simp only [edgeBit, hu, hu', dite_true, dite_false, Subtype.mk.injEq, Prod.mk.injEq] at h
    exact (hv h.1.symm).elim
  · simp only [edgeBit, hu, hu', dite_false, Subtype.mk.injEq, Prod.mk.injEq] at h
    exact h.1

theorem tournamentOfBits_edge_iff_edgeBit {n : ℕ} (ori : TournamentBits n)
    {u v : Fin n} (hne : u ≠ v) :
    (tournamentOfBits n ori).edge u v ↔ ori (edgeBit u v hne) = decide (u < v) := by
  unfold edgeBit tournamentOfBits
  by_cases h : u < v
  · simp [h]
  · have hgt : v < u := lt_of_le_of_ne (not_lt.mp h) hne.symm
    simp [h, hgt]

/-- Signed-bit test for row pair `(r₁, r₂)` (`r₁ < r₂`) of an `m × k` column-injective array `f`. -/
def arrayRowPairTest {n m k : ℕ} (f : Fin m → Fin k → Fin n)
    (hf_inj : ∀ i : Fin k, Function.Injective (fun r : Fin m => f r i))
    (r₁ r₂ : Fin m) (hr : r₁ < r₂) : Finset ({ p : Fin n × Fin n // p.1 < p.2 } × Bool) :=
  Finset.univ.image (fun i : Fin k =>
    let hne : f r₁ i ≠ f r₂ i := fun h => ne_of_lt hr (hf_inj i h)
    (edgeBit (f r₁ i) (f r₂ i) hne, decide (f r₁ i < f r₂ i)))

theorem array_sperner_iff_tests {n m k : ℕ} (f : Fin m → Fin k → Fin n)
    (hf_inj : ∀ i : Fin k, Function.Injective (fun r : Fin m => f r i))
    (ori : TournamentBits n) :
    (∀ r₁ r₂ : Fin m, r₁ ≠ r₂ → ∃ i : Fin k, (tournamentOfBits n ori).edge (f r₁ i) (f r₂ i)) ↔
    (∀ p : { q : Fin m × Fin m // q.1 < q.2 },
      nonconstTest (arrayRowPairTest f hf_inj p.1.1 p.1.2 p.2) ori) := by
  constructor
  · intro hsperner ⟨⟨r₁, r₂⟩, hr⟩
    obtain ⟨i₁, hi₁⟩ := hsperner r₁ r₂ (ne_of_lt hr)
    obtain ⟨i₂, hi₂⟩ := hsperner r₂ r₁ (ne_of_lt hr).symm
    have hne1 : f r₁ i₁ ≠ f r₂ i₁ := fun h => ne_of_lt hr (hf_inj i₁ h)
    have hne2 : f r₁ i₂ ≠ f r₂ i₂ := fun h => ne_of_lt hr (hf_inj i₂ h)
    refine ⟨⟨(edgeBit (f r₁ i₁) (f r₂ i₁) hne1, decide (f r₁ i₁ < f r₂ i₁)),
        Finset.mem_image.mpr ⟨i₁, Finset.mem_univ _, rfl⟩,
        (tournamentOfBits_edge_iff_edgeBit ori hne1).mp hi₁⟩,
      ⟨(edgeBit (f r₁ i₂) (f r₂ i₂) hne2, decide (f r₁ i₂ < f r₂ i₂)),
        Finset.mem_image.mpr ⟨i₂, Finset.mem_univ _, rfl⟩, ?_⟩⟩
    intro heq
    have h12 : (tournamentOfBits n ori).edge (f r₁ i₂) (f r₂ i₂) :=
      (tournamentOfBits_edge_iff_edgeBit ori hne2).mpr heq
    exact (isTournament_tournamentOfBits n ori).1 _ _ h12 hi₂
  · intro htests r₁ r₂ hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rcases (htests ⟨(r₁, r₂), hlt⟩).1 with ⟨s, hs, hval⟩
      rcases Finset.mem_image.mp hs with ⟨i, _, rfl⟩
      have hnei : f r₁ i ≠ f r₂ i := fun h => hne (hf_inj i h)
      exact ⟨i, (tournamentOfBits_edge_iff_edgeBit ori hnei).mpr hval⟩
    · rcases (htests ⟨(r₂, r₁), hgt⟩).2 with ⟨s, hs, hval⟩
      rcases Finset.mem_image.mp hs with ⟨i, _, rfl⟩
      have hne_i : f r₂ i ≠ f r₁ i := fun h => ne_of_lt hgt (hf_inj i h)
      have hnot : ¬ (tournamentOfBits n ori).edge (f r₂ i) (f r₁ i) := fun h =>
        hval ((tournamentOfBits_edge_iff_edgeBit ori hne_i).mp h)
      exact ⟨i, ((isTournament_tournamentOfBits n ori).2 (f r₂ i) (f r₁ i) hne_i).resolve_left hnot⟩

/-! ### Part 2a: Overlapping-alphabet probability bound via Lemma 1 (Eq. (12) of `main.tex`) -/

set_option maxHeartbeats 2000000 in
/-- **Overlapping-Alphabet Single-Array Probability Bound (Eq. (12) of `main.tex`):**
    For any `k ≥ 2` and any `m`-row injective array `f : Fin m → Fin k → Fin n` whose
    column symbol union `U` has size `b = U.card`,
    `P[f is a T_n-Sperner code] ≤ exp(-(λ_k * b / (2 k)) * (m - 1 - k * C(k, 2)))`. -/
theorem overlapping_array_prob_le {n m k : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    (f : Fin m → Fin k → Fin n)
    (hf_inj : ∀ i : Fin k, Function.Injective (fun r : Fin m => f r i)) :
    let U : Finset (Fin n) := (Finset.univ : Finset (Fin m × Fin k)).image (fun p => f p.1 p.2)
    let b : ℕ := U.card
    randomTournamentProb n (fun ori =>
      ∀ r₁ r₂ : Fin m, r₁ ≠ r₂ → ∃ i : Fin k, (tournamentOfBits n ori).edge (f r₁ i) (f r₂ i)) ≤
      Real.exp (-(lambdaK k * (b : ℝ) / (2 * (k : ℝ))) *
        ((m : ℝ) - 1 - (k : ℝ) * (k.choose 2 : ℝ))) := by
  intro U b
  rw [randomTournamentProb_eq_boolProb]
  have hev : (fun ori : TournamentBits n =>
      ∀ r₁ r₂ : Fin m, r₁ ≠ r₂ → ∃ i : Fin k, (tournamentOfBits n ori).edge (f r₁ i) (f r₂ i)) =
      (fun ori : TournamentBits n =>
        ∀ p : { q : Fin m × Fin m // q.1 < q.2 },
          nonconstTest (arrayRowPairTest f hf_inj p.1.1 p.1.2 p.2) ori) := by
    funext ori; exact propext (array_sperner_iff_tests f hf_inj ori)
  rw [hev]
  let T : { q : Fin m × Fin m // q.1 < q.2 } → Finset ({ p : Fin n × Fin n // p.1 < p.2 } × Bool) :=
    fun p => arrayRowPairTest f hf_inj p.1.1 p.1.2 p.2
  have hcard : ∀ p, (T p).card ≤ k := fun p =>
    Finset.card_image_le.trans (by simp)
  have hdeg : ∀ e : { p : Fin n × Fin n // p.1 < p.2 },
      (Finset.univ.filter (fun p : { q : Fin m × Fin m // q.1 < q.2 } => ∃ s : Bool, (e, s) ∈ T p)).card ≤ k := by
    intro e
    have hex_col : ∀ p : { q : Fin m × Fin m // q.1 < q.2 },
        (∃ s : Bool, (e, s) ∈ T p) →
        ∃ i : Fin k, (f p.1.1 i = e.1.1 ∧ f p.1.2 i = e.1.2) ∨ (f p.1.1 i = e.1.2 ∧ f p.1.2 i = e.1.1) := by
      rintro p ⟨s, hs⟩
      rcases Finset.mem_image.mp hs with ⟨i, _, hi⟩
      have he_eq : edgeBit (f p.1.1 i) (f p.1.2 i) _ = e := (Prod.mk.inj hi).1
      refine ⟨i, ?_⟩
      unfold edgeBit at he_eq
      split_ifs at he_eq with hlt
      · left; exact Prod.mk.inj (congrArg Subtype.val he_eq)
      · right; have h := Prod.mk.inj (congrArg Subtype.val he_eq); exact ⟨h.2, h.1⟩
    let S_e := Finset.univ.filter (fun p : { q : Fin m × Fin m // q.1 < q.2 } => ∃ s : Bool, (e, s) ∈ T p)
    have hle : S_e.card ≤ (Finset.univ : Finset (Fin k)).card := by
      refine Finset.card_le_card_of_injOn
        (fun p => if hp : ∃ s : Bool, (e, s) ∈ T p then Classical.choose (hex_col p hp) else ⟨0, by omega⟩)
        (fun _ _ => Finset.mem_univ _) ?_
      intro p₁ hp₁ p₂ hp₂ heq
      have h1 := (Finset.mem_filter.mp hp₁).2
      have h2 := (Finset.mem_filter.mp hp₂).2
      simp only [h1, h2, dite_true] at heq
      set i := Classical.choose (hex_col p₁ h1)
      have hc1 := Classical.choose_spec (hex_col p₁ h1)
      have hc2 : (f p₂.1.1 i = e.1.1 ∧ f p₂.1.2 i = e.1.2) ∨ (f p₂.1.1 i = e.1.2 ∧ f p₂.1.2 i = e.1.1) := by
        rw [heq]; exact Classical.choose_spec (hex_col p₂ h2)
      rcases hc1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases hc2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
      · exact Subtype.ext (Prod.ext (hf_inj i (h1a.trans h2a.symm)) (hf_inj i (h1b.trans h2b.symm)))
      · exfalso
        have hr1 : p₁.1.1 = p₂.1.2 := hf_inj i (h1a.trans h2b.symm)
        have hr2 : p₁.1.2 = p₂.1.1 := hf_inj i (h1b.trans h2a.symm)
        have := p₁.2; rw [hr1, hr2] at this; exact lt_asymm this p₂.2
      · exfalso
        have hr1 : p₁.1.1 = p₂.1.2 := hf_inj i (h1a.trans h2b.symm)
        have hr2 : p₁.1.2 = p₂.1.1 := hf_inj i (h1b.trans h2a.symm)
        have := p₁.2; rw [hr1, hr2] at this; exact lt_asymm this p₂.2
      · exact Subtype.ext (Prod.ext (hf_inj i (h1a.trans h2a.symm)) (hf_inj i (h1b.trans h2b.symm)))
    change S_e.card ≤ k
    simpa only [Finset.card_univ, Fintype.card_fin] using hle
  have hL1 := lemma1_hetero_finner hk T hcard (by
    intro e
    convert hdeg e using 2
    ext p <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and])
  set rem := Finset.univ.filter (fun p : { q : Fin m × Fin m // q.1 < q.2 } => ¬ isAutomaticTest (T p))
  set usedBits := Finset.univ.filter (fun e : { p : Fin n × Fin n // p.1 < p.2 } =>
    ∃ p ∈ rem, ∃ s : Bool, (e, s) ∈ T p)
  set allBits := Finset.univ.filter (fun e : { p : Fin n × Fin n // p.1 < p.2 } =>
    ∃ p : { q : Fin m × Fin m // q.1 < q.2 }, ∃ s : Bool, (e, s) ∈ T p)
  set auto := Finset.univ.filter (fun p : { q : Fin m × Fin m // q.1 < q.2 } => isAutomaticTest (T p))
  -- Step 1: `b * (m - 1) ≤ 2 * allBits.card`.
  have hall_lb : b * (m - 1) ≤ 2 * allBits.card := by
    have hdeg_u : ∀ u ∈ U, m - 1 ≤ (allBits.filter (fun e => e.1.1 = u ∨ e.1.2 = u)).card := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨⟨r₀, i₀⟩, _, rfl⟩
      have hcard_sub : Fintype.card { r : Fin m // r ≠ r₀ } = m - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
      rw [← hcard_sub, ← Finset.card_univ]
      refine Finset.card_le_card_of_injOn
        (fun r : { r : Fin m // r ≠ r₀ } =>
          edgeBit (f r₀ i₀) (f r.1 i₀) (fun h => r.2 (hf_inj i₀ h.symm)))
        ?_ ?_
      · intro r _
        let er := edgeBit (f r₀ i₀) (f r.1 i₀) (fun h => r.2 (hf_inj i₀ h.symm))
        change er ∈ allBits.filter (fun e => e.1.1 = f r₀ i₀ ∨ e.1.2 = f r₀ i₀)
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        all_goals dsimp only [er]
        · rcases lt_or_gt_of_ne r.2 with hlt | hgt
          · refine ⟨⟨(r.1, r₀), hlt⟩, decide (f r.1 i₀ < f r₀ i₀), ?_⟩
            rw [edgeBit_comm]
            exact Finset.mem_image.mpr ⟨i₀, Finset.mem_univ _, rfl⟩
          · refine ⟨⟨(r₀, r.1), hgt⟩, decide (f r₀ i₀ < f r.1 i₀), ?_⟩
            exact Finset.mem_image.mpr ⟨i₀, Finset.mem_univ _, rfl⟩
        · unfold edgeBit
          split_ifs <;> simp
      · intro r₁ _ r₂ _ heq
        apply Subtype.ext
        apply hf_inj i₀
        dsimp only at heq
        have h₁ : f r₀ i₀ ≠ f r₁.1 i₀ := fun h => r₁.2 (hf_inj i₀ h.symm)
        have h₂ : f r₀ i₀ ≠ f r₂.1 i₀ := fun h => r₂.2 (hf_inj i₀ h.symm)
        exact edgeBit_right_injective h₁ h₂ heq
    have hsum_ge : b * (m - 1) ≤ ∑ u ∈ U, (allBits.filter (fun e => e.1.1 = u ∨ e.1.2 = u)).card := by
      calc b * (m - 1) = ∑ _u ∈ U, (m - 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ u ∈ U, (allBits.filter (fun e => e.1.1 = u ∨ e.1.2 = u)).card :=
            Finset.sum_le_sum hdeg_u
    have hsum_le : ∑ u ∈ U, (allBits.filter (fun e => e.1.1 = u ∨ e.1.2 = u)).card ≤ 2 * allBits.card := by
      have hrew : ∀ u ∈ U, (allBits.filter (fun e => e.1.1 = u ∨ e.1.2 = u)).card =
          ∑ e ∈ allBits, if (e.1.1 = u ∨ e.1.2 = u) then 1 else 0 := fun u _ => by
        rw [Finset.card_filter]
      rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
      calc ∑ e ∈ allBits, ∑ u ∈ U, (if (e.1.1 = u ∨ e.1.2 = u) then 1 else 0)
          ≤ ∑ _e ∈ allBits, 2 := by
            apply Finset.sum_le_sum; intro e _
            rw [← Finset.card_filter]
            have hsub : U.filter (fun u => e.1.1 = u ∨ e.1.2 = u) ⊆ {e.1.1, e.1.2} := by
              intro u hu
              rcases (Finset.mem_filter.mp hu).2 with h1 | h2
              · exact Finset.mem_insert.mpr (Or.inl h1.symm)
              · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h2.symm))
            exact (Finset.card_le_card hsub).trans Finset.card_le_two
        _ = 2 * allBits.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    exact hsum_ge.trans hsum_le
  -- Step 2: `2 * auto.card ≤ m * k.choose 2`.
  have hauto_ub : 2 * auto.card ≤ m * k.choose 2 := by
    -- Every automatic test `p = (r₁, r₂)` has two columns `i₁ < i₂` with
    -- `f r₁ i₁ = f r₂ i₂` and `f r₂ i₁ = f r₁ i₂`.
    -- Map `(p, side) ∈ auto ×ˢ Fin 2` to `(colPair, row) ∈ {c : Fin k × Fin k // c.1 < c.2} × Fin m`!
    have hex_cols : ∀ p ∈ auto,
        ∃ c : { q : Fin k × Fin k // q.1 < q.2 },
          f p.1.1 c.1.1 = f p.1.2 c.1.2 ∧ f p.1.2 c.1.1 = f p.1.1 c.1.2 := by
      intro p hp
      obtain ⟨e, ht, hf⟩ := (Finset.mem_filter.mp hp).2
      rcases Finset.mem_image.mp ht with ⟨j₁, _, hj₁⟩
      rcases Finset.mem_image.mp hf with ⟨j₂, _, hj₂⟩
      have he1 : edgeBit (f p.1.1 j₁) (f p.1.2 j₁) _ = e := (Prod.mk.inj hj₁).1
      have he2 : edgeBit (f p.1.1 j₂) (f p.1.2 j₂) _ = e := (Prod.mk.inj hj₂).1
      have hs1 : f p.1.1 j₁ < f p.1.2 j₁ := of_decide_eq_true (Prod.mk.inj hj₁).2
      have hs2 : ¬ f p.1.1 j₂ < f p.1.2 j₂ := of_decide_eq_false (Prod.mk.inj hj₂).2
      have hne_j : j₁ ≠ j₂ := fun h => by subst h; exact hs2 hs1
      have hswap : f p.1.1 j₁ = f p.1.2 j₂ ∧ f p.1.2 j₁ = f p.1.1 j₂ := by
        have h12 := he1.trans he2.symm
        unfold edgeBit at h12
        rw [dif_pos hs1, dif_neg hs2] at h12
        have hpair := Prod.mk.inj (congrArg Subtype.val h12)
        exact ⟨hpair.1, hpair.2⟩
      rcases lt_or_gt_of_ne hne_j with hlt | hgt
      · exact ⟨⟨(j₁, j₂), hlt⟩, hswap⟩
      · exact ⟨⟨(j₂, j₁), hgt⟩, ⟨hswap.2.symm, hswap.1.symm⟩⟩
    have hcard_cols : Fintype.card { q : Fin k × Fin k // q.1 < q.2 } = k.choose 2 := by
      have hbij : Fintype.card { q : Fin k × Fin k // q.1 < q.2 } =
          ((Finset.univ : Finset (Fin k)).powersetCard 2).card := by
        rw [← Finset.card_univ]
        refine Finset.card_bij (fun q _ => {q.1.1, q.1.2}) ?_ ?_ ?_
        · intro q _
          exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt q.2)⟩
        · intro q₁ _ q₂ _ heq
          have h1 : q₁.1.1 ∈ ({q₂.1.1, q₂.1.2} : Finset (Fin k)) := heq ▸ Finset.mem_insert_self _ _
          have h2 : q₁.1.2 ∈ ({q₂.1.1, q₂.1.2} : Finset (Fin k)) :=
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
    have hle : (auto ×ˢ (Finset.univ : Finset (Fin 2))).card ≤
        (Finset.univ : Finset (Fin m × { q : Fin k × Fin k // q.1 < q.2 })).card := by
      refine Finset.card_le_card_of_injOn
        (fun x =>
          if hx : x.1 ∈ auto then
            let c := Classical.choose (hex_cols x.1 hx)
            (if x.2 = 0 then x.1.1.1 else x.1.1.2, c)
          else (⟨0, hm⟩, ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by change (0 : ℕ) < 1; omega⟩))
        (fun _ _ => Finset.mem_univ _) ?_
      intro x₁ hx₁ x₂ hx₂ heq
      have h1 : x₁.1 ∈ auto := (Finset.mem_product.mp hx₁).1
      have h2 : x₂.1 ∈ auto := (Finset.mem_product.mp hx₂).1
      simp only [h1, h2, dite_true] at heq
      have hc_eq : Classical.choose (hex_cols x₁.1 h1) = Classical.choose (hex_cols x₂.1 h2) :=
        (Prod.mk.inj heq).2
      have hr_eq : (if x₁.2 = 0 then x₁.1.1.1 else x₁.1.1.2) =
          (if x₂.2 = 0 then x₂.1.1.1 else x₂.1.1.2) := (Prod.mk.inj heq).1
      set c := Classical.choose (hex_cols x₁.1 h1)
      have hs1 := Classical.choose_spec (hex_cols x₁.1 h1)
      have hs2 : f x₂.1.1.1 c.1.1 = f x₂.1.1.2 c.1.2 ∧ f x₂.1.1.2 c.1.1 = f x₂.1.1.1 c.1.2 := by
        rw [hc_eq]; exact Classical.choose_spec (hex_cols x₂.1 h2)
      rcases x₁ with ⟨p₁, s₁⟩; rcases x₂ with ⟨p₂, s₂⟩
      by_cases hSide1 : s₁ = 0 <;> by_cases hSide2 : s₂ = 0 <;>
        simp only [hSide1, hSide2, ite_true, ite_false] at hr_eq
      · have hp2 : p₁.1.2 = p₂.1.2 := hf_inj c.1.2
          (hs1.1.symm.trans ((congrArg (fun r => f r c.1.1) hr_eq).trans hs2.1))
        exact Prod.ext (Subtype.ext (Prod.ext hr_eq hp2)) (hSide1.trans hSide2.symm)
      · exfalso
        have hp2 : p₁.1.2 = p₂.1.1 := hf_inj c.1.2
          (hs1.1.symm.trans ((congrArg (fun r => f r c.1.1) hr_eq).trans hs2.2))
        have hlt := p₁.2
        rw [hr_eq, hp2] at hlt
        exact lt_asymm hlt p₂.2
      · exfalso
        have hp1 : p₁.1.1 = p₂.1.2 := hf_inj c.1.2
          (hs1.2.symm.trans ((congrArg (fun r => f r c.1.1) hr_eq).trans hs2.1))
        have hlt := p₁.2
        rw [hp1, hr_eq] at hlt
        exact lt_asymm hlt p₂.2
      · have hp1 : p₁.1.1 = p₂.1.1 := hf_inj c.1.2
          (hs1.2.symm.trans ((congrArg (fun r => f r c.1.1) hr_eq).trans hs2.2))
        have hSide : s₁ = s₂ := by
          apply Fin.ext
          have h1 := Fin.val_ne_of_ne hSide1
          have h2 := Fin.val_ne_of_ne hSide2
          have hlt1 := s₁.isLt
          have hlt2 := s₂.isLt
          omega
        exact Prod.ext (Subtype.ext (Prod.ext hp1 hr_eq)) hSide
    simp only [Finset.card_product, Finset.card_univ, Fintype.card_fin, Fintype.card_prod, hcard_cols] at hle
    linarith
  -- Step 3: `allBits.card ≤ usedBits.card + k * auto.card`.
  have hdiff : allBits.card ≤ usedBits.card + k * auto.card := by
    have hsub : allBits ⊆ usedBits ∪ auto.biUnion (fun p => (T p).image Prod.fst) := by
      intro e he
      rcases (Finset.mem_filter.mp he).2 with ⟨p, s, hs⟩
      by_cases hp : isAutomaticTest (T p)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, Finset.mem_image.mpr ⟨(e, s), hs, rfl⟩⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, s, hs⟩)
    calc allBits.card
        ≤ (usedBits ∪ auto.biUnion (fun p => (T p).image Prod.fst)).card := Finset.card_le_card hsub
      _ ≤ usedBits.card + (auto.biUnion (fun p => (T p).image Prod.fst)).card := Finset.card_union_le _ _
      _ ≤ usedBits.card + ∑ p ∈ auto, ((T p).image Prod.fst).card :=
          Nat.add_le_add_left Finset.card_biUnion_le _
      _ ≤ usedBits.card + ∑ _p ∈ auto, k :=
          Nat.add_le_add_left (Finset.sum_le_sum fun p _ => Finset.card_image_le.trans (hcard p)) _
      _ = usedBits.card + k * auto.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  -- Step 4: `m ≤ b` (since column `0` is injective).
  have hm_le_b : m ≤ b := by
    have hsub : (Finset.univ : Finset (Fin m)).image (fun r => f r ⟨0, by omega⟩) ⊆ U := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨r, _, rfl⟩
      exact Finset.mem_image.mpr ⟨(r, ⟨0, by omega⟩), Finset.mem_univ _, rfl⟩
    have hcard_col0 : ((Finset.univ : Finset (Fin m)).image (fun r => f r ⟨0, by omega⟩)).card = m := by
      rw [Finset.card_image_of_injective _ (hf_inj ⟨0, by omega⟩), Finset.card_univ, Fintype.card_fin]
    rw [← hcard_col0]; exact Finset.card_le_card hsub
  -- Combine Steps 1–4: `(b / 2) * (m - 1 - k * C(k, 2)) ≤ usedBits.card`!
  have hv_lb : ((b : ℝ) / 2) * ((m : ℝ) - 1 - (k : ℝ) * (k.choose 2 : ℝ)) ≤ (usedBits.card : ℝ) := by
    have h1 : (b : ℝ) * ((m : ℝ) - 1) ≤ 2 * (allBits.card : ℝ) := by
      have : ((b * (m - 1) : ℕ) : ℝ) ≤ ((2 * allBits.card : ℕ) : ℝ) := by exact_mod_cast hall_lb
      rw [Nat.cast_mul, Nat.cast_sub hm, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at this
      exact this
    have h2 : 2 * (auto.card : ℝ) ≤ (m : ℝ) * (k.choose 2 : ℝ) := by exact_mod_cast hauto_ub
    have h3 : (allBits.card : ℝ) ≤ (usedBits.card : ℝ) + (k : ℝ) * (auto.card : ℝ) := by exact_mod_cast hdiff
    have h4 : (m : ℝ) ≤ (b : ℝ) := by exact_mod_cast hm_le_b
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) * (k.choose 2 : ℝ) := by positivity
    nlinarith
  -- Finish from `hL1`: `p_k^{usedBits.card / k} = exp(-lambdaK k * usedBits.card / k)`.
  have hL1' : boolProb { p : Fin n × Fin n // p.1 < p.2 }
      (fun ω => ∀ p : { q : Fin m × Fin m // q.1 < q.2 }, nonconstTest (T p) ω) ≤
        (pkParam k) ^ ((usedBits.card : ℝ) / (k : ℝ)) := by
    convert hL1 using 5 <;> ext e <;>
      simp only [usedBits, rem, Finset.mem_filter, Finset.mem_univ, true_and]
  refine hL1'.trans ?_
  rw [Real.rpow_def_of_pos (pkParam_pos hk)]
  apply Real.exp_le_exp.mpr
  have hlam_pos : 0 < lambdaK k := by
    unfold lambdaK; rw [neg_pos]; exact Real.log_neg (pkParam_pos hk) (pkParam_lt_one hk)
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hrew : Real.log (pkParam k) * ((usedBits.card : ℝ) / (k : ℝ)) =
      -(lambdaK k / (k : ℝ)) * (usedBits.card : ℝ) := by
    unfold lambdaK; ring
  rw [hrew]
  have hmul := mul_le_mul_of_nonneg_left hv_lb (div_nonneg hlam_pos.le hkpos.le)
  calc
    _ ≤ -(lambdaK k / (k : ℝ)) * ((b : ℝ) / 2 * ((m : ℝ) - 1 - (k : ℝ) * (k.choose 2 : ℝ))) := by
      simpa only [neg_mul] using neg_le_neg hmul
    _ = _ := by ring

/-! ### Part 1a: Disjoint-alphabet upper bound (`d_k(T_n)` and `A_k(T_n)` union bounds) -/

/-- Union bound for `A_k(T_n) ≥ m` via `overlapping_array_prob_le` (Eq. (13) of `main.tex`):
    `P[A_k(T_n) ≥ m] ≤ ∑_{b = m}^{min(n, k m)} exp(b * (ln n + k ln(k m) - (λ_k / (2 k)) (m - 1 - k C(k, 2))))`. -/
theorem injectiveSpernerMax_upper_prob_le {n m k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) (hm : 1 ≤ m) :
    randomTournamentProb n (fun ori => m ≤ injectiveSpernerMax (tournamentOfBits n ori) k) ≤
      ∑ b ∈ Finset.Icc m (min n (k * m)),
        Real.exp ((b : ℝ) * (Real.log (n : ℝ) + (k : ℝ) * Real.log ((k * m : ℕ) : ℝ) -
          (lambdaK k / (2 * (k : ℝ))) * ((m : ℝ) - 1 - (k : ℝ) * (k.choose 2 : ℝ)))) := by
  -- Every `ori` with `m ≤ A_k(T_n)` admits an `m × k` column-injective array `f` that is Sperner!
  -- Group such arrays by `b = |(image f)| ∈ [m, min(n, k m)]`.
  -- For each `b`, there are at most `n^b` choices of the `b`-element support `U` (in fact `C(n, b) ≤ n^b`),
  -- and at most `b^{k m}` arrays `Fin m → Fin k → U`!
  let GoodArr (b : ℕ) :=
    (Finset.univ : Finset (Fin m → Fin k → Fin n)).filter (fun f =>
      (∀ i : Fin k, Function.Injective (fun r : Fin m => f r i)) ∧
      ((Finset.univ : Finset (Fin m × Fin k)).image (fun p => f p.1 p.2)).card = b)
  have hcard_GoodArr : ∀ b ∈ Finset.Icc m (min n (k * m)),
      ((GoodArr b).card : ℝ) ≤ (n : ℝ) ^ b * (b : ℝ) ^ (k * m) := by
    intro b hb
    have hbm : m ≤ b := (Finset.mem_Icc.mp hb).1
    have hbn : b ≤ n := le_trans (Finset.mem_Icc.mp hb).2 (min_le_left _ _)
    -- Map each `f ∈ GoodArr b` to `(U, f)` where `U` has size `b`, and for each `U` of size `b`,
    -- there are `b^{k m}` functions `Fin m → Fin k → U`.
    have hsub : GoodArr b ⊆ ((Finset.univ : Finset (Fin n)).powersetCard b).biUnion (fun U =>
        (Finset.univ : Finset (Fin m → Fin k → U)).image (fun g r i => (g r i).1)) := by
      intro f hf
      set U := (Finset.univ : Finset (Fin m × Fin k)).image (fun p => f p.1 p.2)
      have hUcard : U.card = b := (Finset.mem_filter.mp hf).2.2
      refine Finset.mem_biUnion.mpr ⟨U, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hUcard⟩, ?_⟩
      refine Finset.mem_image.mpr ⟨fun r i => ⟨f r i, Finset.mem_image.mpr ⟨(r, i), Finset.mem_univ _, rfl⟩⟩,
        Finset.mem_univ _, rfl⟩
    have hnat : (GoodArr b).card ≤ n.choose b * b ^ (k * m) := by
      calc (GoodArr b).card
          ≤ (((Finset.univ : Finset (Fin n)).powersetCard b).biUnion (fun U =>
              (Finset.univ : Finset (Fin m → Fin k → U)).image (fun g r i => (g r i).1))).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard b,
              ((Finset.univ : Finset (Fin m → Fin k → U)).image (fun g r i => (g r i).1)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard b, b ^ (k * m) := by
            apply Finset.sum_le_sum; intro U hU
            have hUc : U.card = b := (Finset.mem_powersetCard.mp hU).2
            refine Finset.card_image_le.trans ?_
            simp [Fintype.card_fun, Fintype.card_coe, hUc, ← pow_mul, mul_comm]
        _ = n.choose b * b ^ (k * m) := by
            rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hcho : n.choose b ≤ n ^ b := by
      calc n.choose b ≤ n.descFactorial b := Nat.choose_le_descFactorial n b
        _ ≤ n ^ b := Nat.descFactorial_le_pow n b
    have hnat2 : (GoodArr b).card ≤ n ^ b * b ^ (k * m) := hnat.trans (Nat.mul_le_mul_right _ hcho)
    exact_mod_cast hnat2
  -- Cover `{ori : m ≤ A_k(T_n)}` by `⋃_{b ∈ [m, min(n, km)]} ⋃_{f ∈ GoodArr b} {f succeeds}`.
  have hcover : (Finset.univ.filter (fun ori : TournamentBits n =>
      m ≤ injectiveSpernerMax (tournamentOfBits n ori) k)) ⊆
      (Finset.Icc m (min n (k * m))).biUnion (fun b =>
        (GoodArr b).biUnion (fun f =>
          Finset.univ.filter (fun ori : TournamentBits n =>
            ∀ r₁ r₂ : Fin m, r₁ ≠ r₂ → ∃ i : Fin k, (tournamentOfBits n ori).edge (f r₁ i) (f r₂ i)))) := by
    intro ori hori
    have hge : m ≤ injectiveSpernerMax (tournamentOfBits n ori) k := (Finset.mem_filter.mp hori).2
    have hne_u : (Finset.univ : Finset (Finset (Fin k → Fin n))).Nonempty := ⟨∅, Finset.mem_univ _⟩
    obtain ⟨C, _, hCeq⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Finset (Fin k → Fin n))) hne_u
      (fun C' : Finset (Fin k → Fin n) => if IsInjectiveSpernerCode (tournamentOfBits n ori) k C' then C'.card else 0)
    have hCinj : IsInjectiveSpernerCode (tournamentOfBits n ori) k C := by
      by_contra hnot
      have h0 : injectiveSpernerMax (tournamentOfBits n ori) k = 0 := by
        unfold injectiveSpernerMax; rw [hCeq, if_neg hnot]
      omega
    have hCcard : m ≤ C.card := by
      have : injectiveSpernerMax (tournamentOfBits n ori) k = C.card := by
        unfold injectiveSpernerMax; rw [hCeq, if_pos hCinj]
      omega
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hCcard
    let eS : Fin m ≃ S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hScard])).symm
    let f : Fin m → Fin k → Fin n := fun r i => (eS r).1 i
    have hfinj : ∀ i : Fin k, Function.Injective (fun r : Fin m => f r i) := fun i r₁ r₂ heq =>
      eS.injective (Subtype.ext (hCinj.2 i (eS r₁).1 (hSsub (eS r₁).2) (eS r₂).1 (hSsub (eS r₂).2) heq))
    set b := ((Finset.univ : Finset (Fin m × Fin k)).image (fun p => f p.1 p.2)).card
    have hb_ge : m ≤ b := by
      have hsub0 : (Finset.univ : Finset (Fin m)).image (fun r => f r ⟨0, by omega⟩) ⊆
          (Finset.univ : Finset (Fin m × Fin k)).image (fun p => f p.1 p.2) := by
        intro u hu; rcases Finset.mem_image.mp hu with ⟨r, _, rfl⟩
        exact Finset.mem_image.mpr ⟨(r, ⟨0, by omega⟩), Finset.mem_univ _, rfl⟩
      have hc0 : ((Finset.univ : Finset (Fin m)).image (fun r => f r ⟨0, by omega⟩)).card = m := by
        rw [Finset.card_image_of_injective _ (hfinj ⟨0, by omega⟩), Finset.card_univ, Fintype.card_fin]
      rw [← hc0]; exact Finset.card_le_card hsub0
    have hb_le_n : b ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    have hb_le_km : b ≤ k * m := by
      refine Finset.card_image_le.trans ?_
      simp [mul_comm]
    refine Finset.mem_biUnion.mpr ⟨b, Finset.mem_Icc.mpr ⟨hb_ge, le_min hb_le_n hb_le_km⟩,
      Finset.mem_biUnion.mpr ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfinj, rfl⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r₁ r₂ hr => ?_⟩⟩⟩
    exact hCinj.1 (eS r₁).1 (hSsub (eS r₁).2) (eS r₂).1 (hSsub (eS r₂).2)
      (fun h => hr (eS.injective (Subtype.ext h)))
  -- Apply union bound + `overlapping_array_prob_le`!
  have hunion : randomTournamentProb n (fun ori => m ≤ injectiveSpernerMax (tournamentOfBits n ori) k) ≤
      ∑ b ∈ Finset.Icc m (min n (k * m)), ∑ f ∈ GoodArr b,
        randomTournamentProb n (fun ori =>
          ∀ r₁ r₂ : Fin m, r₁ ≠ r₂ → ∃ i : Fin k, (tournamentOfBits n ori).edge (f r₁ i) (f r₂ i)) := by
    let arrSucceeds (f : Fin m → Fin k → Fin n) (ori : TournamentBits n) : Prop :=
      ∀ r₁ r₂ : Fin m, r₁ ≠ r₂ → ∃ i : Fin k, (tournamentOfBits n ori).edge (f r₁ i) (f r₂ i)
    refine (probability_le_sum_of_cover (Finset.Icc m (min n (k * m))) _
      (fun b ori => ∃ f ∈ GoodArr b, arrSucceeds f ori) ?_).trans
      (Finset.sum_le_sum (fun b _ => probability_le_sum_of_cover (GoodArr b) _ arrSucceeds (fun _ h => h)))
    intro ori hori
    obtain ⟨b, hb, h⟩ := Finset.mem_biUnion.mp (hcover (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hori⟩))
    obtain ⟨f, hf, hs⟩ := Finset.mem_biUnion.mp h
    exact ⟨b, hb, f, hf, (Finset.mem_filter.mp hs).2⟩
  refine hunion.trans (Finset.sum_le_sum fun b hb => ?_)
  have hbm : m ≤ b := (Finset.mem_Icc.mp hb).1
  have hb_km : b ≤ k * m := le_trans (Finset.mem_Icc.mp hb).2 (min_le_right _ _)
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hkmpos : (0 : ℝ) < ((k * m : ℕ) : ℝ) := by exact_mod_cast (show 0 < k * m by nlinarith)
  calc ∑ f ∈ GoodArr b, randomTournamentProb n (fun ori =>
          ∀ r₁ r₂ : Fin m, r₁ ≠ r₂ → ∃ i : Fin k, (tournamentOfBits n ori).edge (f r₁ i) (f r₂ i))
      ≤ ∑ _f ∈ GoodArr b, Real.exp (-(lambdaK k * (b : ℝ) / (2 * (k : ℝ))) *
          ((m : ℝ) - 1 - (k : ℝ) * (k.choose 2 : ℝ))) := by
        apply Finset.sum_le_sum; intro f hf
        have hfinj := (Finset.mem_filter.mp hf).2.1
        have hfb := (Finset.mem_filter.mp hf).2.2
        have h1 := overlapping_array_prob_le hk hm f hfinj
        dsimp only at h1
        rwa [hfb] at h1
    _ = ((GoodArr b).card : ℝ) * Real.exp (-(lambdaK k * (b : ℝ) / (2 * (k : ℝ))) *
          ((m : ℝ) - 1 - (k : ℝ) * (k.choose 2 : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((n : ℝ) ^ b * (b : ℝ) ^ (k * m)) * Real.exp (-(lambdaK k * (b : ℝ) / (2 * (k : ℝ))) *
          ((m : ℝ) - 1 - (k : ℝ) * (k.choose 2 : ℝ))) :=
        mul_le_mul_of_nonneg_right (hcard_GoodArr b hb) (Real.exp_pos _).le
    _ ≤ Real.exp ((b : ℝ) * (Real.log (n : ℝ) + (k : ℝ) * Real.log ((k * m : ℕ) : ℝ))) *
          Real.exp (-(lambdaK k * (b : ℝ) / (2 * (k : ℝ))) *
          ((m : ℝ) - 1 - (k : ℝ) * (k.choose 2 : ℝ))) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        have h1 : (n : ℝ) ^ b = Real.exp ((b : ℝ) * Real.log (n : ℝ)) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hnpos, mul_comm]
        have h2 : (b : ℝ) ^ (k * m) ≤ Real.exp ((b : ℝ) * ((k : ℝ) * Real.log ((k * m : ℕ) : ℝ))) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hbpos]
          apply Real.exp_le_exp.mpr
          have hlog : Real.log (b : ℝ) ≤ Real.log ((k * m : ℕ) : ℝ) :=
            Real.log_le_log hbpos (by exact_mod_cast hb_km)
          have hkm_le : ((k * m : ℕ) : ℝ) ≤ (b : ℝ) * (k : ℝ) := by
            rw [Nat.cast_mul, mul_comm (b : ℝ) (k : ℝ)]
            exact mul_le_mul_of_nonneg_left (by exact_mod_cast hbm) (Nat.cast_nonneg _)
          have hlog_nn : 0 ≤ Real.log ((k * m : ℕ) : ℝ) :=
            Real.log_nonneg (by exact_mod_cast (show 1 ≤ k * m by nlinarith))
          calc Real.log (b : ℝ) * ((k * m : ℕ) : ℝ)
              ≤ Real.log ((k * m : ℕ) : ℝ) * ((k * m : ℕ) : ℝ) :=
                mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg _)
            _ ≤ Real.log ((k * m : ℕ) : ℝ) * ((b : ℝ) * (k : ℝ)) :=
                mul_le_mul_of_nonneg_left hkm_le hlog_nn
            _ = (b : ℝ) * ((k : ℝ) * Real.log ((k * m : ℕ) : ℝ)) := by ring
        rw [h1, mul_add, Real.exp_add]
        exact mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    _ = Real.exp ((b : ℝ) * (Real.log (n : ℝ) + (k : ℝ) * Real.log ((k * m : ℕ) : ℝ) -
          (lambdaK k / (2 * (k : ℝ))) * ((m : ℝ) - 1 - (k : ℝ) * (k.choose 2 : ℝ)))) := by
        rw [← Real.exp_add]; congr 1; ring

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
