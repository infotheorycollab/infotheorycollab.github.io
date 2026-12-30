import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.TwoErasurePart2b

/-!
# Compactness of `mutualInfoCurve`, `lowerBoundary` Properties, and Lemma 2 (`lem:blackwell`)

Proves:
1. `mutualInfoCurve_isCompact`: `mutualInfoCurve PX W` is compact (continuous image of
   `Channel X (Fin (|X| + 2))`).
2. `lowerBoundary_attained`, `lowerBoundary_props`, `lowerBoundary_supporting_slope`:
   `ℓ(t) = lowerBoundary PX W t` is attained on `[0, H(PX)]`, convex, nondecreasing,
   `1`-Lipschitz, with `ℓ(0) = 0`, `ℓ(H(PX)) = I(X; Y)`, and monotone supporting slopes
   `leftSlope PX W t ∈ [0, 1]`.
3. **Lemma 2 (`blackwell_contact_set_nesting`)**: One-dimensional Blackwell contact-set
   nesting for `X ~ Bern(p)` (`0 < p < 1`) and arbitrary finite channel `W : Channel Bool Y`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Problems.FourSourceEntropyCharacterization

noncomputable section

namespace InfoTheory.PaperProofs.FourSourceEntropyBinning

/-! ### 1. Continuity of `negPLogP` and Compactness of `mutualInfoCurve` -/

lemma continuous_negPLogP : Continuous negPLogP := by
  have h0 : Continuous (fun x : ℝ => -(max x 0 * Real.log (max x 0)) / Real.log 2) := by
    have hmax : Continuous (fun x : ℝ => max x (0 : ℝ)) := continuous_id.max continuous_const
    exact ((Real.continuous_mul_log.comp hmax).neg).div_const _
  refine h0.congr fun x => ?_
  unfold negPLogP log2
  by_cases hx : x ≤ 0
  · rw [if_pos hx, max_eq_right hx]; simp
  · rw [if_neg hx, max_eq_left (le_of_not_ge hx)]; ring

/-- `mutualInfoCurve PX W` is compact in `ℝ × ℝ`. -/
lemma mutualInfoCurve_isCompact {X Y : Type} [Fintype X] [Fintype Y]
    (PX : ProbDist X) (W : Channel X Y) :
    IsCompact (mutualInfoCurve PX W) := by
  classical
  let N := Fintype.card X + 2
  let S : Set (X → Fin N → ℝ) :=
    { M | (∀ x u, 0 ≤ M x u) ∧ (∀ x, ∑ u : Fin N, M x u = 1) }
  have hS_compact : IsCompact S := by
    have hclosed : IsClosed S := by
      have h1 : IsClosed { M : X → Fin N → ℝ | ∀ x u, 0 ≤ M x u } := by
        simp only [Set.setOf_forall]
        exact isClosed_iInter fun x => isClosed_iInter fun u =>
          isClosed_le continuous_const ((continuous_apply u).comp (continuous_apply x))
      have h2 : IsClosed { M : X → Fin N → ℝ | ∀ x, ∑ u : Fin N, M x u = 1 } := by
        simp only [Set.setOf_forall]
        exact isClosed_iInter fun x => isClosed_eq (by fun_prop) continuous_const
      exact h1.inter h2
    have hsub : S ⊆ Set.pi Set.univ (fun _ => Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1)) := by
      intro M ⟨hnn, hsum⟩ x _ u _
      refine ⟨hnn x u, ?_⟩
      have := Finset.single_le_sum (fun v _ => hnn x v) (Finset.mem_univ u)
      linarith [hsum x]
    exact (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub
  let Φ : (X → Fin N → ℝ) → ℝ × ℝ := fun M =>
    let pU : Fin N → ℝ := fun u => ∑ x : X, PX.pmf x * M x u
    let pUX : Fin N × X → ℝ := fun p => PX.pmf p.2 * M p.2 p.1
    let pUY : Fin N × Y → ℝ := fun p => ∑ x : X, PX.pmf x * (W x).pmf p.2 * M x p.1
    (shannonEntropy PX + (∑ u : Fin N, negPLogP (pU u)) - (∑ p : Fin N × X, negPLogP (pUX p)),
     shannonEntropy (pushforward PX W) + (∑ u : Fin N, negPLogP (pU u)) - (∑ p : Fin N × Y, negPLogP (pUY p)))
  have hΦ_cont : Continuous Φ := by
    have hpU : ∀ u : Fin N, Continuous (fun M : X → Fin N → ℝ => ∑ x : X, PX.pmf x * M x u) := fun u => by fun_prop
    have hpUX : ∀ p : Fin N × X, Continuous (fun M : X → Fin N → ℝ => PX.pmf p.2 * M p.2 p.1) := fun p => by fun_prop
    have hpUY : ∀ p : Fin N × Y, Continuous (fun M : X → Fin N → ℝ => ∑ x : X, PX.pmf x * (W x).pmf p.2 * M x p.1) := fun p => by fun_prop
    have hsum_cont : ∀ {ι : Type} [Fintype ι] {f : ι → (X → Fin N → ℝ) → ℝ},
        (∀ i, Continuous (f i)) → Continuous (fun M => ∑ i : ι, f i M) := by
      intro ι _ f hf
      induction (Finset.univ : Finset ι) using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert a s ha ih =>
        have : (fun M => ∑ i ∈ insert a s, f i M) = fun M => f a M + ∑ i ∈ s, f i M := by
          funext M; exact Finset.sum_insert ha
        rw [this]; exact (hf a).add ih
    refine Continuous.prodMk ?_ ?_
    · exact (continuous_const.add (hsum_cont fun u => continuous_negPLogP.comp (hpU u))).sub
        (hsum_cont fun p => continuous_negPLogP.comp (hpUX p))
    · exact (continuous_const.add (hsum_cont fun u => continuous_negPLogP.comp (hpU u))).sub
        (hsum_cont fun p => continuous_negPLogP.comp (hpUY p))
  -- Identify mutualInfoCurve PX W = Φ '' S!
  have hΦ_eq : ∀ (Q : Channel X (Fin N)),
      let J := coupleAux (jointOfChannel PX W) Q
      Φ (fun x u => (Q x).pmf u) =
        (mutualInfo (J.map (fun t => (t.1, t.2.1))), mutualInfo (J.map (fun t => (t.1, t.2.2)))) := by
    intro Q J
    have hUX : ∀ u x, (J.map (fun t => (t.1, t.2.1))).pmf (u, x) = PX.pmf x * (Q x).pmf u := fun u x => by
      dsimp only [ProbDist.map, J, coupleAux, jointOfChannel]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
      · dsimp only; rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
        · dsimp only; simp only [↓reduceIte, ← Finset.sum_mul, ← Finset.mul_sum, (W x).sum_one, mul_one]
        · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro u' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hUY : ∀ u y, (J.map (fun t => (t.1, t.2.2))).pmf (u, y) = ∑ x : X, PX.pmf x * (W x).pmf y * (Q x).pmf u := fun u y => by
      dsimp only [ProbDist.map, J, coupleAux, jointOfChannel]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
      · dsimp only; rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single y]
        · simp
        · intro y' _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro u' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hU : ∀ u, (J.map (fun t => (t.1, t.2.1))).fst.pmf u = ∑ x : X, PX.pmf x * (Q x).pmf u := fun u => by
      dsimp only [ProbDist.fst]; refine Finset.sum_congr rfl fun x _ => hUX u x
    have hU2 : (J.map (fun t => (t.1, t.2.2))).fst = (J.map (fun t => (t.1, t.2.1))).fst := by
      rw [fst_eq_map, fst_eq_map, InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]; rfl
    have hX : (J.map (fun t => (t.1, t.2.1))).snd = PX := by
      apply ProbDist.ext_pmf; funext x; dsimp only [ProbDist.snd]
      simp_rw [hUX, ← Finset.mul_sum, (Q x).sum_one, mul_one]
    have hY : (J.map (fun t => (t.1, t.2.2))).snd = pushforward PX W := by
      apply ProbDist.ext_pmf; funext y; dsimp only [ProbDist.snd, pushforward, jointOfChannel]
      simp_rw [hUY]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.mul_sum, (Q x).sum_one, mul_one]
    ext
    · dsimp only [Φ]
      rw [mutualInfo_eq_shannon_sub_cond', condEntropy, hX]
      unfold shannonEntropy; simp_rw [hU, hUX]; ring
    · dsimp only [Φ]
      rw [mutualInfo_eq_shannon_sub_cond', condEntropy, hU2, hY]
      unfold shannonEntropy; simp_rw [hU, hUY]; ring
  have hset_eq : mutualInfoCurve PX W = Φ '' S := by
    ext ⟨t, u⟩; constructor
    · intro hmem
      obtain ⟨Q, hQ⟩ := mutualInfoCurve_card_bound PX W hmem
      refine ⟨fun x v => (Q x).pmf v, ⟨fun x v => (Q x).nonneg v, fun x => (Q x).sum_one⟩, ?_⟩
      rw [hΦ_eq Q, ← hQ]
    · rintro ⟨M, ⟨hnn, hsum⟩, hEq⟩
      let Q : Channel X (Fin N) := fun x => ⟨M x, hnn x, hsum x⟩
      refine ⟨Fin N, inferInstance, Q, ?_⟩
      rw [← hEq, hΦ_eq Q]
  rw [hset_eq]
  exact hS_compact.image hΦ_cont

/-! ### 2. `lowerBoundary` Attainment, Convexity, 1-Lipschitz, and Monotone Supporting Slopes -/

/-- For every `t ∈ [0, H(PX)]`, `(t, lowerBoundary PX W t) ∈ mutualInfoCurve PX W` and it minimizes `u`. -/
lemma lowerBoundary_attained {X Y : Type} [Fintype X] [Fintype Y]
    (PX : ProbDist X) (W : Channel X Y) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ shannonEntropy PX) :
    (t, lowerBoundary PX W t) ∈ mutualInfoCurve PX W ∧
    ∀ u : ℝ, (t, u) ∈ mutualInfoCurve PX W → lowerBoundary PX W t ≤ u := by
  classical
  have hcomp := mutualInfoCurve_isCompact PX W
  have hcvx := mutualInfoCurve_convex PX W
  have h0 := zero_mem_mutualInfoCurve PX W
  have htop := top_mem_mutualInfoCurve PX W
  -- Nonempty fiber at t via convex combination of (0, 0) and (H(PX), I(X; Y))!
  have hne : { u : ℝ | (t, u) ∈ mutualInfoCurve PX W }.Nonempty := by
    by_cases hL : shannonEntropy PX = 0
    · have ht : t = 0 := le_antisymm (by linarith) ht0
      subst ht; exact ⟨0, h0⟩
    · have hL_pos : 0 < shannonEntropy PX := lt_of_le_of_ne (InfoTheory.Bridge.shannonEntropy_nonneg PX) (Ne.symm hL)
      let α := t / shannonEntropy PX
      have hα0 : 0 ≤ α := div_nonneg ht0 hL_pos.le
      have hα1 : α ≤ 1 := (div_le_one hL_pos).mpr ht1
      have hmem := hcvx h0 htop (sub_nonneg.mpr hα1) hα0 (by ring)
      refine ⟨(1 - α) * 0 + α * mutualInfo (jointOfChannel PX W), ?_⟩
      have hfst : (1 - α) * 0 + α * shannonEntropy PX = t := by
        dsimp only [α]; field_simp [hL_pos.ne']; ring
      rw [← hfst]; exact hmem
  have hbdd : BddBelow { u : ℝ | (t, u) ∈ mutualInfoCurve PX W } :=
    ⟨0, fun u hu => (mutualInfoCurve_bounds PX W hu).2.2.1⟩
  have hclosed : IsClosed { u : ℝ | (t, u) ∈ mutualInfoCurve PX W } :=
    hcomp.isClosed.preimage (continuous_const.prodMk continuous_id)
  exact ⟨hclosed.csInf_mem hne hbdd, fun u hu => csInf_le hbdd hu⟩

/-- Basic properties of `lowerBoundary PX W`: endpoints, convexity, monotonicity, `1`-Lipschitz. -/
lemma lowerBoundary_props {X Y : Type} [Fintype X] [Fintype Y]
    (PX : ProbDist X) (W : Channel X Y) :
    let L := shannonEntropy PX
    let ℓ := lowerBoundary PX W
    ℓ 0 = 0 ∧
    ℓ L = mutualInfo (jointOfChannel PX W) ∧
    ConvexOn ℝ (Set.Icc 0 L) ℓ ∧
    MonotoneOn ℓ (Set.Icc 0 L) ∧
    (∀ t₁ ∈ Set.Icc 0 L, ∀ t₂ ∈ Set.Icc 0 L, t₁ ≤ t₂ → ℓ t₂ - ℓ t₁ ≤ t₂ - t₁) := by
  classical
  intro L ℓ
  have hL_nn : 0 ≤ L := InfoTheory.Bridge.shannonEntropy_nonneg PX
  have h0 : ℓ 0 = 0 := by
    have ⟨hm, hmin⟩ := lowerBoundary_attained PX W le_rfl hL_nn
    exact le_antisymm (hmin 0 (zero_mem_mutualInfoCurve PX W)) (mutualInfoCurve_bounds PX W hm).2.2.1
  have hL_eq : ℓ L = mutualInfo (jointOfChannel PX W) := by
    have ⟨hm, hmin⟩ := lowerBoundary_attained PX W hL_nn le_rfl
    apply le_antisymm (hmin _ (top_mem_mutualInfoCurve PX W))
    -- If (L, u) ∈ mutualInfoCurve PX W, then H(X | U) = 0, so I(X; Y | U) ≤ H(X | U) = 0 ⇒ I(U; Y) = I(X; Y)!
    rcases hm with ⟨U, _, Q, heq⟩
    rcases Prod.mk.inj heq with ⟨hIX, hIY⟩
    let J := coupleAux (jointOfChannel PX W) Q
    have hHX_U : condEntropy (J.map (fun t => (t.2.1, t.1))) = 0 := by
      have h1 : mutualInfo (J.map (fun t => (t.1, t.2.1))) =
          L - condEntropy (J.map (fun t => (t.2.1, t.1))) := by
        rw [mutualInfo_comm', mutualInfo_eq_shannon_sub_cond']
        have hsw : (J.map (fun t => (t.1, t.2.1))).map Prod.swap = J.map (fun t => (t.2.1, t.1)) := by
          rw [InfoTheory.Bridge.map_comp_eq]; rfl
        have hfst : (J.map (fun t => (t.2.1, t.1))).fst = PX := by
          rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]
          trans (J.map Prod.snd).map Prod.fst
          · rw [InfoTheory.Bridge.map_comp_eq]; rfl
          · rw [coupleAux_marg]; exact (fst_eq_map _).symm.trans (jointOfChannel_fst PX W)
        rw [hsw, hfst]
      linarith
    -- I(U; Y) + I(X; Y | U) = I(U, X; Y) = I(X; Y) (since U - X - Y), and I(X; Y | U) ≤ H(X | U) = 0!
    -- Equivalently: H(Y | U) - H(Y | X) = H(Y | U) - H(Y | X, U) = I(X; Y | U) ≤ H(X | U) = 0!
    have hmc := coupleAux_isMarkovChain (jointOfChannel PX W) Q
    unfold IsMarkovChain at hmc
    have hHY_UX : condEntropy (J.map (fun t => (t.2.2, (t.1, t.2.1)))) =
        condEntropy (J.map (fun t => (t.2.2, t.2.1))) := by
      rw [condMutualInfo_comm', condMutualInfo_eq_condEntropy_sub'] at hmc
      simp only [InfoTheory.Bridge.map_comp_eq, Function.comp_def] at hmc
      linarith
    have hI_UX : condEntropy (J.map (fun t => (t.2.2, t.1))) - condEntropy (J.map (fun t => (t.2.2, (t.1, t.2.1)))) ≤
        condEntropy (J.map (fun t => (t.2.1, t.1))) := by
      -- I(Y; X | U) = I(X; Y | U) = H(X | U) - H(X | Y, U) ≤ H(X | U)!
      let R := J.map (fun t => (t.2.2, t.2.1, t.1))
      have h1 : condMutualInfo R = condEntropy (J.map (fun t => (t.2.2, t.1))) -
          condEntropy (J.map (fun t => (t.2.2, (t.2.1, t.1)))) := by
        rw [condMutualInfo_eq_condEntropy_sub']
        simp only [R, InfoTheory.Bridge.map_comp_eq, Function.comp_def]
      have h2 : condMutualInfo R = condEntropy (J.map (fun t => (t.2.1, t.1))) -
          condEntropy (J.map (fun t => (t.2.1, (t.2.2, t.1)))) := by
        rw [condMutualInfo_comm', condMutualInfo_eq_condEntropy_sub']
        simp only [R, InfoTheory.Bridge.map_comp_eq, Function.comp_def]
      have hsw : condEntropy (J.map (fun t => (t.2.2, (t.2.1, t.1)))) =
          condEntropy (J.map (fun t => (t.2.2, (t.1, t.2.1)))) := by
        have h := condEntropy_map_prodCongr (J.map (fun t => (t.2.2, (t.2.1, t.1)))) (Equiv.refl Y) (Equiv.prodComm X U)
        rw [InfoTheory.Bridge.map_comp_eq] at h; exact h.symm
      have hnn := condEntropy_nonneg (J.map (fun t => (t.2.1, (t.2.2, t.1))))
      linarith
    have hIY_eq : mutualInfo (J.map (fun t => (t.1, t.2.2))) =
        shannonEntropy (pushforward PX W) - condEntropy (J.map (fun t => (t.2.2, t.1))) := by
      rw [mutualInfo_comm', mutualInfo_eq_shannon_sub_cond']
      have hsw : (J.map (fun t => (t.1, t.2.2))).map Prod.swap = J.map (fun t => (t.2.2, t.1)) := by
        rw [InfoTheory.Bridge.map_comp_eq]; rfl
      have hfst : (J.map (fun t => (t.2.2, t.1))).fst = pushforward PX W := by
        rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]
        trans (J.map Prod.snd).map Prod.snd
        · rw [InfoTheory.Bridge.map_comp_eq]; rfl
        · rw [coupleAux_marg]; exact (snd_eq_map _).symm
      rw [hsw, hfst]
    have hIXY_eq : mutualInfo (jointOfChannel PX W) =
        shannonEntropy (pushforward PX W) - condEntropy (J.map (fun t => (t.2.2, t.2.1))) := by
      rw [mutualInfo_comm', mutualInfo_eq_shannon_sub_cond']
      have hm1 : J.map (fun t => (t.2.2, t.2.1)) = (jointOfChannel PX W).map Prod.swap := by
        trans (J.map Prod.snd).map Prod.swap
        · rw [InfoTheory.Bridge.map_comp_eq]; rfl
        · rw [coupleAux_marg]
      have hfst : ((jointOfChannel PX W).map Prod.swap).fst = pushforward PX W := by
        rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]; exact (snd_eq_map _).symm
      rw [hm1, hfst]
    linarith
  have hcvx : ConvexOn ℝ (Set.Icc 0 L) ℓ := by
    refine ⟨convex_Icc 0 L, fun t₁ ht₁ t₂ ht₂ a b ha hb hab => ?_⟩
    have hm1 := (lowerBoundary_attained PX W ht₁.1 ht₁.2).1
    have hm2 := (lowerBoundary_attained PX W ht₂.1 ht₂.2).1
    have hcomb := mutualInfoCurve_convex PX W hm1 hm2 ha hb hab
    have ht_mem : a * t₁ + b * t₂ ∈ Set.Icc 0 L := convex_Icc 0 L ht₁ ht₂ ha hb hab
    exact (lowerBoundary_attained PX W ht_mem.1 ht_mem.2).2 _ hcomb
  -- Monotone and 1-Lipschitz!
  have hmono : MonotoneOn ℓ (Set.Icc 0 L) := by
    intro t₁ ht₁ t₂ ht₂ hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · by_cases ht10 : t₁ = 0
      · subst ht10; rw [h0]; exact (mutualInfoCurve_bounds PX W (lowerBoundary_attained PX W ht₂.1 ht₂.2).1).2.2.1
      · have ht1_pos : 0 < t₁ := lt_of_le_of_ne ht₁.1 (Ne.symm ht10)
        have ht2_pos : 0 < t₂ := lt_trans ht1_pos hlt
        let α := t₁ / t₂
        have hα0 : 0 ≤ α := div_nonneg ht₁.1 ht2_pos.le
        have hα1 : α ≤ 1 := (div_le_one ht2_pos).mpr hle
        have ht1_eq : (1 - α) * 0 + α * t₂ = t₁ := by dsimp only [α]; field_simp [ht2_pos.ne']; ring
        have hle_cvx := hcvx.2 ⟨le_rfl, hL_nn⟩ ht₂ (sub_nonneg.mpr hα1) hα0 (by ring)
        simp only [smul_eq_mul] at hle_cvx
        rw [ht1_eq, h0, mul_zero, zero_add] at hle_cvx
        have hℓ2_nn : 0 ≤ ℓ t₂ := (mutualInfoCurve_bounds PX W (lowerBoundary_attained PX W ht₂.1 ht₂.2).1).2.2.1
        nlinarith
  have hlip : ∀ t₁ ∈ Set.Icc 0 L, ∀ t₂ ∈ Set.Icc 0 L, t₁ ≤ t₂ → ℓ t₂ - ℓ t₁ ≤ t₂ - t₁ := by
    intro t₁ ht₁ t₂ ht₂ hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · linarith
    · -- Any (t₁, ℓ(t₁)) ∈ K can be mixed with (L, I(X;Y)) ∈ K, or even simpler:
      -- for any t₁ < t₂ ≤ L, (ℓ(t₂) - ℓ(t₁))/(t₂ - t₁) ≤ (ℓ(L) - ℓ(t₁))/(L - t₁) ≤ 1!
      -- Wait: if t₂ = L, ℓ(L) - ℓ(t₁) = I(X; Y) - I(U₁; Y) = I(X; Y | U₁) ≤ H(X | U₁) = L - t₁!
      have htop_lip : ∀ t ∈ Set.Icc 0 L, ℓ L - ℓ t ≤ L - t := by
        intro t ht
        rcases (lowerBoundary_attained PX W ht.1 ht.2).1 with ⟨U, _, Q, heq⟩
        rcases Prod.mk.inj heq with ⟨hIX, hIY⟩
        let J := coupleAux (jointOfChannel PX W) Q
        -- I(X; Y) - I(U; Y) = H(Y | U) - H(Y | X) = H(Y | U) - H(Y | X, U) = I(X; Y | U) ≤ H(X | U) = L - I(U; X)!
        have hmc := coupleAux_isMarkovChain (jointOfChannel PX W) Q
        unfold IsMarkovChain at hmc
        have hHY_UX : condEntropy (J.map (fun t => (t.2.2, (t.1, t.2.1)))) =
            condEntropy (J.map (fun t => (t.2.2, t.2.1))) := by
          rw [condMutualInfo_comm', condMutualInfo_eq_condEntropy_sub'] at hmc
          simp only [InfoTheory.Bridge.map_comp_eq, Function.comp_def] at hmc
          linarith
        have hI_UX : condEntropy (J.map (fun t => (t.2.2, t.1))) - condEntropy (J.map (fun t => (t.2.2, (t.1, t.2.1)))) ≤
            condEntropy (J.map (fun t => (t.2.1, t.1))) := by
          let R := J.map (fun t => (t.2.2, t.2.1, t.1))
          have h1 : condMutualInfo R = condEntropy (J.map (fun t => (t.2.2, t.1))) -
              condEntropy (J.map (fun t => (t.2.2, (t.2.1, t.1)))) := by
            rw [condMutualInfo_eq_condEntropy_sub']
            simp only [R, InfoTheory.Bridge.map_comp_eq, Function.comp_def]
          have h2 : condMutualInfo R = condEntropy (J.map (fun t => (t.2.1, t.1))) -
              condEntropy (J.map (fun t => (t.2.1, (t.2.2, t.1)))) := by
            rw [condMutualInfo_comm', condMutualInfo_eq_condEntropy_sub']
            simp only [R, InfoTheory.Bridge.map_comp_eq, Function.comp_def]
          have hsw : condEntropy (J.map (fun t => (t.2.2, (t.2.1, t.1)))) =
              condEntropy (J.map (fun t => (t.2.2, (t.1, t.2.1)))) := by
            have h := condEntropy_map_prodCongr (J.map (fun t => (t.2.2, (t.2.1, t.1)))) (Equiv.refl Y) (Equiv.prodComm X U)
            rw [InfoTheory.Bridge.map_comp_eq] at h; exact h.symm
          linarith [condEntropy_nonneg (J.map (fun t => (t.2.1, (t.2.2, t.1))))]
        have hIX_eq : mutualInfo (J.map (fun t => (t.1, t.2.1))) =
            L - condEntropy (J.map (fun t => (t.2.1, t.1))) := by
          rw [mutualInfo_comm', mutualInfo_eq_shannon_sub_cond']
          have hsw : (J.map (fun t => (t.1, t.2.1))).map Prod.swap = J.map (fun t => (t.2.1, t.1)) := by
            rw [InfoTheory.Bridge.map_comp_eq]; rfl
          have hfst : (J.map (fun t => (t.2.1, t.1))).fst = PX := by
            rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]
            trans (J.map Prod.snd).map Prod.fst
            · rw [InfoTheory.Bridge.map_comp_eq]; rfl
            · rw [coupleAux_marg]; exact (fst_eq_map _).symm.trans (jointOfChannel_fst PX W)
          rw [hsw, hfst]
        have hIY_eq : mutualInfo (J.map (fun t => (t.1, t.2.2))) =
            shannonEntropy (pushforward PX W) - condEntropy (J.map (fun t => (t.2.2, t.1))) := by
          rw [mutualInfo_comm', mutualInfo_eq_shannon_sub_cond']
          have hsw : (J.map (fun t => (t.1, t.2.2))).map Prod.swap = J.map (fun t => (t.2.2, t.1)) := by
            rw [InfoTheory.Bridge.map_comp_eq]; rfl
          have hfst : (J.map (fun t => (t.2.2, t.1))).fst = pushforward PX W := by
            rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]
            trans (J.map Prod.snd).map Prod.snd
            · rw [InfoTheory.Bridge.map_comp_eq]; rfl
            · rw [coupleAux_marg]; exact (snd_eq_map _).symm
          rw [hsw, hfst]
        have hIXY_eq : mutualInfo (jointOfChannel PX W) =
            shannonEntropy (pushforward PX W) - condEntropy (J.map (fun t => (t.2.2, t.2.1))) := by
          rw [mutualInfo_comm', mutualInfo_eq_shannon_sub_cond']
          have hm1 : J.map (fun t => (t.2.2, t.2.1)) = (jointOfChannel PX W).map Prod.swap := by
            trans (J.map Prod.snd).map Prod.swap
            · rw [InfoTheory.Bridge.map_comp_eq]; rfl
            · rw [coupleAux_marg]
          have hfst : ((jointOfChannel PX W).map Prod.swap).fst = pushforward PX W := by
            rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]; exact (snd_eq_map _).symm
          rw [hm1, hfst]
        rw [hL_eq]; linarith
      have hsec := hcvx.secant_mono ht₁ ht₂ ⟨hL_nn, le_rfl⟩ (ne_of_gt hlt)
      by_cases ht2L : t₂ = L
      · subst ht2L; exact htop_lip t₁ ht₁
      · have h2L : t₂ < L := lt_of_le_of_ne ht₂.2 ht2L
        have h1L : t₁ < L := lt_trans hlt h2L
        have hsec2 := hcvx.secant_mono ht₁ ht₂ ⟨hL_nn, le_rfl⟩ (ne_of_gt hlt) (ne_of_gt h1L) h2L.le
        -- secant_mono gives (ℓ t₂ - ℓ t₁)/(t₂ - t₁) ≤ (ℓ L - ℓ t₁)/(L - t₁) ≤ 1!
        have hle1 : (ℓ L - ℓ t₁) / (L - t₁) ≤ 1 := (div_le_one (by linarith)).mpr (htop_lip t₁ ht₁)
        have hle2 : (ℓ t₂ - ℓ t₁) / (t₂ - t₁) ≤ 1 := le_trans hsec2 hle1
        exact (div_le_one (by linarith)).mp hle2
  exact ⟨h0, hL_eq, hcvx, hmono, hlip⟩

/-- Left supporting slope of `lowerBoundary PX W` at `t ∈ [0, H(PX)]`. -/
def leftSlope {X Y : Type} [Fintype X] [Fintype Y]
    (PX : ProbDist X) (W : Channel X Y) (t : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else sSup { r : ℝ | ∃ s ∈ Set.Ico (0 : ℝ) t, r = (lowerBoundary PX W t - lowerBoundary PX W s) / (t - s) }

/-- `leftSlope PX W t ∈ [0, 1]`, is monotone on `[0, H(PX)]`, and supports `mutualInfoCurve PX W` at `t`. -/
lemma leftSlope_props {X Y : Type} [Fintype X] [Fintype Y]
    (PX : ProbDist X) (W : Channel X Y) :
    let L := shannonEntropy PX
    let ℓ := lowerBoundary PX W
    let q := leftSlope PX W
    (∀ t ∈ Set.Icc 0 L, q t ∈ Set.Icc (0 : ℝ) 1) ∧
    MonotoneOn q (Set.Icc 0 L) ∧
    (∀ t ∈ Set.Icc 0 L, ∀ p ∈ mutualInfoCurve PX W, ℓ t - q t * t ≤ p.2 - q t * p.1) := by
  intro L ℓ q
  obtain ⟨h0, hL, hcvx, hmono, hlip⟩ := lowerBoundary_props PX W
  have hS_ne : ∀ t, 0 < t →
      { r : ℝ | ∃ s ∈ Set.Ico (0 : ℝ) t, r = (ℓ t - ℓ s) / (t - s) }.Nonempty := fun t ht =>
    ⟨(ℓ t - ℓ 0) / (t - 0), 0, ⟨le_rfl, ht⟩, rfl⟩
  have hS_bdd : ∀ t ∈ Set.Icc 0 L,
      ∀ r ∈ { r : ℝ | ∃ s ∈ Set.Ico (0 : ℝ) t, r = (ℓ t - ℓ s) / (t - s) }, 0 ≤ r ∧ r ≤ 1 := by
    rintro t ht r ⟨s, ⟨hs0, hst⟩, rfl⟩
    have hs_mem : s ∈ Set.Icc 0 L := ⟨hs0, le_trans hst.le ht.2⟩
    refine ⟨div_nonneg (sub_nonneg.mpr (hmono hs_mem ht hst.le)) (by linarith),
      (div_le_one (by linarith)).mpr (hlip s hs_mem t ht hst.le)⟩
  have hq_mem : ∀ t ∈ Set.Icc 0 L, q t ∈ Set.Icc (0 : ℝ) 1 := by
    intro t ht; dsimp only [q, leftSlope]
    by_cases ht0 : t ≤ 0
    · rw [if_pos ht0]; exact ⟨le_rfl, zero_le_one⟩
    · rw [if_neg ht0]
      have htp : 0 < t := lt_of_not_ge ht0
      have hne := hS_ne t htp
      have hbdd : BddAbove { r : ℝ | ∃ s ∈ Set.Ico (0 : ℝ) t, r = (ℓ t - ℓ s) / (t - s) } :=
        ⟨1, fun r hr => (hS_bdd t ht r hr).2⟩
      obtain ⟨r₀, hr₀⟩ := hS_ne t htp
      exact ⟨le_trans (hS_bdd t ht r₀ hr₀).1 (le_csSup hbdd hr₀),
        csSup_le (hS_ne t htp) fun r hr => (hS_bdd t ht r hr).2⟩
  have hq_mono : MonotoneOn q (Set.Icc 0 L) := by
    intro t₁ ht₁ t₂ ht₂ hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · by_cases ht10 : t₁ ≤ 0
      · dsimp only [q, leftSlope]; rw [if_pos ht10]
        exact (hq_mem t₂ ht₂).1
      · have ht1p : 0 < t₁ := lt_of_not_ge ht10
        have ht2p : 0 < t₂ := lt_trans ht1p hlt
        dsimp only [q, leftSlope]; rw [if_neg ht10, if_neg (not_le.mpr ht2p)]
        have hbdd2 : BddAbove { r : ℝ | ∃ s ∈ Set.Ico (0 : ℝ) t₂, r = (ℓ t₂ - ℓ s) / (t₂ - s) } :=
          ⟨1, fun r hr => (hS_bdd t₂ ht₂ r hr).2⟩
        refine csSup_le (hS_ne t₁ ht1p) ?_
        rintro r ⟨s, ⟨hs0, hst1⟩, rfl⟩
        have hs_mem : s ∈ Set.Icc 0 L := ⟨hs0, le_trans hst1.le ht₁.2⟩
        have hsec := hcvx.secant_mono hs_mem ht₁ ht₂ (ne_of_gt hst1) (ne_of_gt (lt_trans hst1 hlt)) hle
        exact le_trans hsec (le_csSup hbdd2 ⟨s, ⟨hs0, lt_trans hst1 hlt⟩, rfl⟩)
  have hq_supp : ∀ t ∈ Set.Icc 0 L, ∀ p ∈ mutualInfoCurve PX W, ℓ t - q t * t ≤ p.2 - q t * p.1 := by
    intro t ht ⟨t', u'⟩ hp
    have hbd := mutualInfoCurve_bounds PX W hp
    have ht'_mem : t' ∈ Set.Icc 0 L := ⟨hbd.1, hbd.2.1⟩
    have hℓ_le : ℓ t' ≤ u' := (lowerBoundary_attained PX W ht'_mem.1 ht'_mem.2).2 u' hp
    suffices h : ℓ t - q t * t ≤ ℓ t' - q t * t' by linarith
    rcases lt_trichotomy t' t with hlt | rfl | hgt
    · -- t' < t: (ℓ t - ℓ t') / (t - t') ≤ q t!
      have htp : 0 < t := lt_of_le_of_lt ht'_mem.1 hlt
      have hle_q : (ℓ t - ℓ t') / (t - t') ≤ q t := by
        dsimp only [q, leftSlope]; rw [if_neg (not_le.mpr htp)]
        have hbdd : BddAbove { r : ℝ | ∃ s ∈ Set.Ico (0 : ℝ) t, r = (ℓ t - ℓ s) / (t - s) } :=
          ⟨1, fun r hr => (hS_bdd t ht r hr).2⟩
        exact le_csSup hbdd ⟨t', ⟨ht'_mem.1, hlt⟩, rfl⟩
      have := (div_le_iff₀ (by linarith : 0 < t - t')).mp hle_q
      linarith
    · linarith
    · -- t < t': q t ≤ (ℓ t' - ℓ t) / (t' - t)!
      have hq_le : q t ≤ (ℓ t' - ℓ t) / (t' - t) := by
        dsimp only [q, leftSlope]
        by_cases ht0 : t ≤ 0
        · rw [if_pos ht0]
          exact div_nonneg (sub_nonneg.mpr (hmono ht ht'_mem hgt.le)) (by linarith)
        · rw [if_neg ht0]
          have htp : 0 < t := lt_of_not_ge ht0
          refine csSup_le (hS_ne t htp) ?_
          rintro r ⟨s, ⟨hs0, hst⟩, rfl⟩
          have hs_mem : s ∈ Set.Icc 0 L := ⟨hs0, le_trans hst.le ht.2⟩
          -- For s < t < t', convexity gives (ℓ t - ℓ s)/(t - s) ≤ (ℓ t' - ℓ t)/(t' - t)!
          have h1 := hcvx.secant_mono hs_mem ht ht'_mem (ne_of_gt hst) (ne_of_gt (lt_trans hst hgt)) hgt.le
          have h2 := hcvx.secant_mono ht hs_mem ht'_mem (ne_of_lt hst) (ne_of_gt hgt) (le_trans hst.le hgt.le)
          have hsym : (ℓ s - ℓ t) / (s - t) = (ℓ t - ℓ s) / (t - s) := by
            rw [← neg_sub (ℓ t) (ℓ s), ← neg_sub t s, neg_div_neg_eq]
          rw [hsym] at h2; exact h2
      have := (le_div_iff₀ (by linarith : 0 < t' - t)).mp hq_le
      linarith
  exact ⟨hq_mem, hq_mono, hq_supp⟩

/-! ### 3. Connecting Binary `FourPointLaw` to `binaryDq` and `mutualInfoCurve` -/

/-- A `FourPointLaw p` (`0 < p < 1`) induces a channel `Q : Channel Bool (Fin 4)` on `X ~ Bern(p)`
    with `I(U; X) = h₂(p) - ∑ i, μ.w i * h₂(μ.x i)` and `I(U; Y) = H(PX W) - ∑ i, μ.w i * H(bern(μ.x i) W)`. -/
private lemma fourPointLaw_to_channel {Y : Type} [Fintype Y]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (W : Channel Bool Y) (μ : FourPointLaw p) :
    let PX := bernDist p hp0.le hp1.le
    ∃ Q : Channel Bool (Fin 4),
      let J := coupleAux (jointOfChannel PX W) Q
      (∀ i, (J.map Prod.fst).pmf i = μ.w i) ∧
      (∀ i, (J.map (fun t => (t.1, t.2.1))).pmf (i, true) = μ.w i * μ.x i) ∧
      (∀ i, (J.map (fun t => (t.1, t.2.1))).pmf (i, false) = μ.w i * (1 - μ.x i)) ∧
      mutualInfo (J.map (fun t => (t.1, t.2.1))) = binaryEntropy p - ∑ i : Fin 4, μ.w i * binaryEntropy (μ.x i) ∧
      mutualInfo (J.map (fun t => (t.1, t.2.2))) =
        shannonEntropy (pushforward PX W) -
        ∑ i : Fin 4, μ.w i * shannonEntropy (pushforward (bernDist (μ.x i) (μ.x_mem i).1 (μ.x_mem i).2) W) := by
  classical
  intro PX
  let P0 : ProbDist (Bool × (∀ _ : Fin 1, Y)) := (jointOfChannel PX W).map (fun xy => (xy.1, fun _ => xy.2))
  have hP0_fst : P0.fst = PX := by
    dsimp only [P0]; rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]
    change (jointOfChannel PX W).map Prod.fst = PX
    rw [← fst_eq_map]; exact jointOfChannel_fst PX W
  let post : Fin 4 → ProbDist Bool := fun i => bernDist (μ.x i) (μ.x_mem i).1 (μ.x_mem i).2
  have havg : ∀ x : Bool, ∑ i : Fin 4, μ.w i * (post i).pmf x = P0.fst.pmf x := fun x => by
    rw [hP0_fst]; cases x
    · dsimp only [post, PX, bernDist]; simp only [Bool.false_eq_true, ↓reduceIte]
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, μ.w_sum, μ.mean_eq]
    · dsimp only [post, PX, bernDist]; simp only [↓reduceIte]; exact μ.mean_eq
  obtain ⟨Q, hHX, hHY⟩ := exists_source_channel_of_convex_decomp P0 μ.w μ.w_nn μ.w_sum post havg
  -- Actually build Q explicitly so we also have the exact joint pmf formulas!
  let Qexp : Channel Bool (Fin 4) := fun x =>
    { pmf := fun i => if x then μ.w i * μ.x i / p else μ.w i * (1 - μ.x i) / (1 - p)
      nonneg := fun i => by
        cases x
        · exact div_nonneg (mul_nonneg (μ.w_nn i) (sub_nonneg.mpr (μ.x_mem i).2)) (by linarith)
        · exact div_nonneg (mul_nonneg (μ.w_nn i) (μ.x_mem i).1) hp0.le
      sum_one := by
        cases x
        · simp only [Bool.false_eq_true, ↓reduceIte, ← Finset.sum_div]
          have : ∑ i : Fin 4, μ.w i * (1 - μ.x i) = 1 - p := by
            simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, μ.w_sum, μ.mean_eq]
          rw [this, div_self (by linarith : (1 : ℝ) - p ≠ 0)]
        · simp only [↓reduceIte, ← Finset.sum_div, μ.mean_eq, div_self hp0.ne'] }
  have h1mp : (1 : ℝ) - p ≠ 0 := by linarith
  have hmargU : ∀ i, ((coupleAux (jointOfChannel PX W) Qexp).map Prod.fst).pmf i = μ.w i := fun i => by
    dsimp only [ProbDist.map, coupleAux, jointOfChannel, PX, Qexp, bernDist]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
    · dsimp only; rw [Fintype.sum_prod_type, Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true, ← Finset.sum_mul, ← Finset.mul_sum, (W true).sum_one, (W false).sum_one, mul_one]
      field_simp [hp0.ne', h1mp]; ring
    · intro i' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hjointT : ∀ i, ((coupleAux (jointOfChannel PX W) Qexp).map (fun t => (t.1, t.2.1))).pmf (i, true) = μ.w i * μ.x i := fun i => by
    dsimp only [ProbDist.map, coupleAux, jointOfChannel, PX, Qexp, bernDist]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
    · dsimp only; rw [Fintype.sum_prod_type, Finset.sum_eq_single true]
      · dsimp only; simp only [↓reduceIte, ← Finset.sum_mul, ← Finset.mul_sum, (W true).sum_one, mul_one]
        field_simp [hp0.ne']
      · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro i' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hjointF : ∀ i, ((coupleAux (jointOfChannel PX W) Qexp).map (fun t => (t.1, t.2.1))).pmf (i, false) = μ.w i * (1 - μ.x i) := fun i => by
    dsimp only [ProbDist.map, coupleAux, jointOfChannel, PX, Qexp, bernDist]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
    · dsimp only; rw [Fintype.sum_prod_type, Finset.sum_eq_single false]
      · dsimp only; simp only [↓reduceIte, Bool.false_eq_true, ← Finset.sum_mul, ← Finset.mul_sum, (W false).sum_one, mul_one]
        field_simp [h1mp]
      · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro i' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨Qexp, hmargU, hjointT, hjointF, ?_, ?_⟩
  · -- I(U; X) = h₂(p) - ∑ i, μ.w i * h₂(μ.x i)
    rw [mutualInfo_comm', mutualInfo_eq_shannon_sub_cond']
    have hsw : ((coupleAux (jointOfChannel PX W) Qexp).map (fun t => (t.1, t.2.1))).map Prod.swap =
        (coupleAux (jointOfChannel PX W) Qexp).map (fun t => (t.2.1, t.1)) := by
      rw [InfoTheory.Bridge.map_comp_eq]; rfl
    have hfst : ((coupleAux (jointOfChannel PX W) Qexp).map (fun t => (t.2.1, t.1))).fst = PX := by
      rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]
      trans ((coupleAux (jointOfChannel PX W) Qexp).map Prod.snd).map Prod.fst
      · rw [InfoTheory.Bridge.map_comp_eq]; rfl
      · rw [coupleAux_marg]; exact (fst_eq_map _).symm.trans (jointOfChannel_fst PX W)
    rw [hsw, hfst, shannonEntropy_bernDist p hp0.le hp1.le]
    obtain ⟨sl, hsl, hsum⟩ := condEntropy_eq_sum_slice_joint ((coupleAux (jointOfChannel PX W) Qexp).map (fun t => (t.2.1, t.1)))
    have hsnd : ∀ i, ((coupleAux (jointOfChannel PX W) Qexp).map (fun t => (t.2.1, t.1))).snd.pmf i = μ.w i := fun i => by
      rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]; exact hmargU i
    rw [hsum]; congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsnd i]
    by_cases hw : 0 < μ.w i
    · congr 1; rw [← shannonEntropy_bernDist (μ.x i) (μ.x_mem i).1 (μ.x_mem i).2]
      congr 1; apply ProbDist.ext_pmf; funext b
      rw [hsl i b (by rwa [hsnd i]), hsnd i]
      have hpmf : ((coupleAux (jointOfChannel PX W) Qexp).map (fun t => (t.2.1, t.1))).pmf (b, i) =
          ((coupleAux (jointOfChannel PX W) Qexp).map (fun t => (t.1, t.2.1))).pmf (i, b) := by
        dsimp only [ProbDist.map]; refine Finset.sum_congr rfl fun t _ => ?_
        by_cases h : t.1 = i ∧ t.2.1 = b
        · simp [h]
        · have h1 : ¬(t.2.1 = b ∧ t.1 = i) := fun ⟨hb, hi⟩ => h ⟨hi, hb⟩
          simp [Prod.mk.injEq, h, h1]
      rw [hpmf]; cases b
      · rw [hjointF i]; dsimp only [bernDist]; simp only [Bool.false_eq_true, ↓reduceIte]; field_simp [hw.ne']
      · rw [hjointT i]; dsimp only [bernDist]; simp only [↓reduceIte]; field_simp [hw.ne']
    · have hw0 : μ.w i = 0 := le_antisymm (not_lt.mp hw) (μ.w_nn i)
      simp [hw0]
  · -- I(U; Y) = H(PX W) - ∑ i, μ.w i * H(bern(μ.x i) W)
    rw [mutualInfo_comm', mutualInfo_eq_shannon_sub_cond']
    have hsw : ((coupleAux (jointOfChannel PX W) Qexp).map (fun t => (t.1, t.2.2))).map Prod.swap =
        (coupleAux (jointOfChannel PX W) Qexp).map (fun t => (t.2.2, t.1)) := by
      rw [InfoTheory.Bridge.map_comp_eq]; rfl
    have hfst : ((coupleAux (jointOfChannel PX W) Qexp).map (fun t => (t.2.2, t.1))).fst = pushforward PX W := by
      rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]
      trans ((coupleAux (jointOfChannel PX W) Qexp).map Prod.snd).map Prod.snd
      · rw [InfoTheory.Bridge.map_comp_eq]; rfl
      · rw [coupleAux_marg]; exact (snd_eq_map _).symm
    rw [hsw, hfst]
    obtain ⟨sl, hsl, hsum⟩ := condEntropy_eq_sum_slice_joint ((coupleAux (jointOfChannel PX W) Qexp).map (fun t => (t.2.2, t.1)))
    have hsnd : ∀ i, ((coupleAux (jointOfChannel PX W) Qexp).map (fun t => (t.2.2, t.1))).snd.pmf i = μ.w i := fun i => by
      rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]; exact hmargU i
    rw [hsum]; congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsnd i]
    by_cases hw : 0 < μ.w i
    · congr 1; congr 1; apply ProbDist.ext_pmf; funext y
      rw [hsl i y (by rwa [hsnd i]), hsnd i]
      have hpmf : ((coupleAux (jointOfChannel PX W) Qexp).map (fun t => (t.2.2, t.1))).pmf (y, i) =
          μ.w i * (pushforward (bernDist (μ.x i) (μ.x_mem i).1 (μ.x_mem i).2) W).pmf y := by
        dsimp only [ProbDist.map, coupleAux, jointOfChannel, PX, Qexp, pushforward, ProbDist.snd, bernDist]
        rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
        · dsimp only; rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool]
          have hT : ∑ y' : Y, (if (y', i) = (y, i) then p * (W true).pmf y' * (μ.w i * μ.x i / p) else 0) =
              μ.w i * μ.x i * (W true).pmf y := by
            rw [Finset.sum_eq_single y]
            · simp only [↓reduceIte]; field_simp [hp0.ne']
            · intro y' _ hne; simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hF : ∑ y' : Y, (if (y', i) = (y, i) then (1 - p) * (W false).pmf y' * (μ.w i * (1 - μ.x i) / (1 - p)) else 0) =
              μ.w i * (1 - μ.x i) * (W false).pmf y := by
            rw [Finset.sum_eq_single y]
            · simp only [↓reduceIte]; field_simp [h1mp]
            · intro y' _ hne; simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          simp only [↓reduceIte, Bool.false_eq_true] at hT hF ⊢
          rw [hT, hF]; ring
        · intro i' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hpmf]; field_simp [hw.ne']
    · have hw0 : μ.w i = 0 := le_antisymm (not_lt.mp hw) (μ.w_nn i)
      simp [hw0]

/-! ### 4. Supporting Contact Set & Secant-Line Bracket for Binary `X ~ Bern(p)` -/

/-- For a concave function `g` on `[0, 1]` and `0 ≤ u < v ≤ 1`, the secant line through `(u, g u)` and `(v, g v)`
    lies BELOW `g` on `[u, v]` and ABOVE `g` on `[0, u] ∪ [v, 1]`. -/
private lemma concaveOn_secant_bounds {g : ℝ → ℝ} (hg : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) g)
    {u v x : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) (huv : u < v)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    let L : ℝ → ℝ := fun z => g u + (g v - g u) / (v - u) * (z - u)
    (u ≤ x → x ≤ v → L x ≤ g x) ∧
    (x ≤ u ∨ v ≤ x → g x ≤ L x) := by
  intro L
  have hd : 0 < v - u := by linarith
  constructor
  · intro hux hxv
    let α := (x - u) / (v - u)
    have hα0 : 0 ≤ α := div_nonneg (by linarith) hd.le
    have hα1 : α ≤ 1 := (div_le_one hd).mpr (by linarith)
    have hx_eq : (1 - α) * u + α * v = x := by dsimp only [α]; field_simp [hd.ne']; ring
    have h1 := hg.2 hu hv (sub_nonneg.mpr hα1) hα0 (by ring)
    simp only [smul_eq_mul] at h1
    rw [hx_eq] at h1
    have hL : L x = (1 - α) * g u + α * g v := by dsimp only [L, α]; field_simp [hd.ne']; ring
    rw [hL]; exact h1
  · rintro (hxu | hvx)
    · by_cases hEq : x = u
      · subst hEq; dsimp only [L]; ring_nf; exact le_rfl
      · have hlt : x < u := lt_of_le_of_ne hxu hEq
        have hdv : 0 < v - x := by linarith
        let α := (u - x) / (v - x)
        have hα0 : 0 ≤ α := div_nonneg (by linarith) hdv.le
        have hα1 : α ≤ 1 := (div_le_one hdv).mpr (by linarith)
        have hu_eq : (1 - α) * x + α * v = u := by dsimp only [α]; field_simp [hdv.ne']; ring
        have h1 := hg.2 hx hv (sub_nonneg.mpr hα1) hα0 (by ring)
        simp only [smul_eq_mul] at h1
        rw [hu_eq] at h1
        have h1m : 1 - α = (v - u) / (v - x) := by dsimp only [α]; field_simp [hdv.ne']; ring
        rw [h1m] at h1
        have hmul := mul_le_mul_of_nonneg_left h1 hdv.le
        have hLHS : (v - x) * ((v - u) / (v - x) * g x + α * g v) = (v - u) * g x + (u - x) * g v := by
          dsimp only [α]; field_simp [hdv.ne']
        rw [hLHS] at hmul
        have hL : (v - u) * L x = (v - u) * g u + (g v - g u) * (x - u) := by
          dsimp only [L]; field_simp [hd.ne']
        nlinarith
    · by_cases hEq : x = v
      · subst hEq; dsimp only [L]; field_simp [hd.ne']; ring_nf; exact le_rfl
      · have hlt : v < x := lt_of_le_of_ne hvx (Ne.symm hEq)
        have hdx : 0 < x - u := by linarith
        let α := (v - u) / (x - u)
        have hα0 : 0 ≤ α := div_nonneg hd.le hdx.le
        have hα1 : α ≤ 1 := (div_le_one hdx).mpr (by linarith)
        have hv_eq : (1 - α) * u + α * x = v := by dsimp only [α]; field_simp [hdx.ne']; ring
        have h1 := hg.2 hu hx (sub_nonneg.mpr hα1) hα0 (by ring)
        simp only [smul_eq_mul] at h1
        rw [hv_eq] at h1
        have h1m : 1 - α = (x - v) / (x - u) := by dsimp only [α]; field_simp [hdx.ne']; ring
        rw [h1m] at h1
        have hmul := mul_le_mul_of_nonneg_left h1 hdx.le
        have hLHS : (x - u) * ((x - v) / (x - u) * g u + α * g x) = (x - v) * g u + (v - u) * g x := by
          dsimp only [α]; field_simp [hdx.ne']
        rw [hLHS] at hmul
        have hL : (v - u) * L x = (v - u) * g u + (g v - g u) * (x - u) := by
          dsimp only [L]; field_simp [hd.ne']
        nlinarith

/-- Structure packaging the contact-set extreme points `(bL, aL, aR, bR)` and supporting line `A_q`
    of `concDq W q` at `p ∈ (0, 1)`. -/
private structure ContactQuad {Y : Type} [Fintype Y] (W : Channel Bool Y) (p q : ℝ) where
  α : ℝ
  β : ℝ
  bL : ℝ
  aL : ℝ
  aR : ℝ
  bR : ℝ
  hbL_mem : bL ∈ Set.Icc (0 : ℝ) 1
  haL_mem : aL ∈ Set.Icc (0 : ℝ) 1
  haR_mem : aR ∈ Set.Icc (0 : ℝ) 1
  hbR_mem : bR ∈ Set.Icc (0 : ℝ) 1
  hord : bL ≤ aL ∧ aL ≤ p ∧ p ≤ aR ∧ aR ≤ bR
  hline_ge : ∀ x ∈ Set.Icc (0 : ℝ) 1, binaryDq W q x ≤ α + β * x
  hline_p : α + β * p = concDq W q p
  hcontact : binaryDq W q bL = α + β * bL ∧ binaryDq W q aL = α + β * aL ∧
             binaryDq W q aR = α + β * aR ∧ binaryDq W q bR = α + β * bR
  hS_sub : ∀ x ∈ Set.Icc (0 : ℝ) 1, binaryDq W q x = α + β * x →
    (bL ≤ x ∧ x ≤ bR) ∧ (x ≤ aL ∨ aR ≤ x)

private lemma exists_contactQuad {Y : Type} [Fintype Y] (W : Channel Bool Y)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (q : ℝ) :
    Nonempty (ContactQuad W p q) := by
  obtain ⟨β, hline_s⟩ := exists_supporting_line_concave (concaveOn_concDq W q) hp0 hp1
  let α : ℝ := concDq W q p - β * p
  have hline_ge_conc : ∀ x ∈ Set.Icc (0 : ℝ) 1, concDq W q x ≤ α + β * x := fun x hx => by
    dsimp only [α]; linarith [hline_s x hx]
  have hline_p : α + β * p = concDq W q p := by dsimp only [α]; ring
  have hline_ge : ∀ x ∈ Set.Icc (0 : ℝ) 1, binaryDq W q x ≤ α + β * x := fun x hx =>
    le_trans (binaryDq_le_concDq W q hx) (hline_ge_conc x hx)
  let S : Set ℝ := { x ∈ Set.Icc (0 : ℝ) 1 | binaryDq W q x = α + β * x }
  have hS_closed : IsClosed S := by
    have hcont : ContinuousOn (fun x => binaryDq W q x - (α + β * x)) (Set.Icc 0 1) :=
      (continuousOn_binaryDq W q).sub (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
    have hpre : S = Set.Icc (0 : ℝ) 1 ∩ (fun x => binaryDq W q x - (α + β * x)) ⁻¹' {0} := by
      ext x; simp [S, sub_eq_zero]
    rw [hpre]
    exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hS_comp : IsCompact S := isCompact_Icc.of_isClosed_subset hS_closed (fun _ hx => hx.1)
  -- S⁻ = S ∩ [0, p] and S⁺ = S ∩ [p, 1] are nonempty by concDq_attained!
  obtain ⟨x₁, x₂, θ, hx₁, hx₂, ⟨hθ0, hθ1⟩, hcomb, hval⟩ := concDq_attained W q ⟨hp0.le, hp1.le⟩
  have hx1_S : x₁ ∈ S ∨ θ = 1 := by
    by_cases h1 : θ = 1
    · exact Or.inr h1
    · left; refine ⟨hx₁, le_antisymm (hline_ge x₁ hx₁) ?_⟩
      have h1' := hline_ge x₁ hx₁; have h2' := hline_ge x₂ hx₂
      have hlin : (1 - θ) * (α + β * x₁) + θ * (α + β * x₂) = α + β * p := by rw [← hcomb]; ring
      nlinarith [lt_of_le_of_ne hθ1 h1]
  have hx2_S : x₂ ∈ S ∨ θ = 0 := by
    by_cases h0 : θ = 0
    · exact Or.inr h0
    · left; refine ⟨hx₂, le_antisymm (hline_ge x₂ hx₂) ?_⟩
      have ha := hline_ge x₁ hx₁; have hb := hline_ge x₂ hx₂
      have hlin : (1 - θ) * (α + β * x₁) + θ * (α + β * x₂) = α + β * p := by rw [← hcomb]; ring
      nlinarith [lt_of_le_of_ne hθ0 (Ne.symm h0)]
  have hSm_ne : (S ∩ Set.Icc 0 p).Nonempty := by
    by_cases h0 : θ = 0
    · have hx1_eq : x₁ = p := by rw [h0] at hcomb; linarith
      have hpS : p ∈ S := ⟨⟨hp0.le, hp1.le⟩, by rw [h0] at hval; simp only [sub_zero, one_mul, zero_mul, add_zero] at hval; rw [← hx1_eq, hval, hx1_eq, hline_p]⟩
      exact ⟨p, hpS, hp0.le, le_rfl⟩
    · by_cases h1 : θ = 1
      · have hx2_eq : x₂ = p := by rw [h1] at hcomb; linarith
        have hpS : p ∈ S := ⟨⟨hp0.le, hp1.le⟩, by rw [h1] at hval; simp only [sub_self, zero_mul, one_mul, zero_add] at hval; rw [← hx2_eq, hval, hx2_eq, hline_p]⟩
        exact ⟨p, hpS, hp0.le, le_rfl⟩
      · have h1S : x₁ ∈ S := hx1_S.resolve_right h1
        have h2S : x₂ ∈ S := hx2_S.resolve_right h0
        rcases le_total x₁ x₂ with hle | hle
        · exact ⟨x₁, h1S, hx₁.1, by nlinarith⟩
        · exact ⟨x₂, h2S, hx₂.1, by nlinarith⟩
  have hSp_ne : (S ∩ Set.Icc p 1).Nonempty := by
    by_cases h0 : θ = 0
    · have hx1_eq : x₁ = p := by rw [h0] at hcomb; linarith
      have hpS : p ∈ S := ⟨⟨hp0.le, hp1.le⟩, by rw [h0] at hval; simp only [sub_zero, one_mul, zero_mul, add_zero] at hval; rw [← hx1_eq, hval, hx1_eq, hline_p]⟩
      exact ⟨p, hpS, le_rfl, hp1.le⟩
    · by_cases h1 : θ = 1
      · have hx2_eq : x₂ = p := by rw [h1] at hcomb; linarith
        have hpS : p ∈ S := ⟨⟨hp0.le, hp1.le⟩, by rw [h1] at hval; simp only [sub_self, zero_mul, one_mul, zero_add] at hval; rw [← hx2_eq, hval, hx2_eq, hline_p]⟩
        exact ⟨p, hpS, le_rfl, hp1.le⟩
      · have h1S : x₁ ∈ S := hx1_S.resolve_right h1
        have h2S : x₂ ∈ S := hx2_S.resolve_right h0
        rcases le_total x₁ x₂ with hle | hle
        · exact ⟨x₂, h2S, by nlinarith, hx₂.2⟩
        · exact ⟨x₁, h1S, by nlinarith, hx₁.2⟩
  have hSm_comp : IsCompact (S ∩ Set.Icc 0 p) := hS_comp.inter_right isClosed_Icc
  have hSp_comp : IsCompact (S ∩ Set.Icc p 1) := hS_comp.inter_right isClosed_Icc
  obtain ⟨bL, hbL_in, hbL_min⟩ := hSm_comp.exists_isMinOn hSm_ne continuousOn_id
  obtain ⟨aL, haL_in, haL_max⟩ := hSm_comp.exists_isMaxOn hSm_ne continuousOn_id
  obtain ⟨aR, haR_in, haR_min⟩ := hSp_comp.exists_isMinOn hSp_ne continuousOn_id
  obtain ⟨bR, hbR_in, hbR_max⟩ := hSp_comp.exists_isMaxOn hSp_ne continuousOn_id
  refine ⟨{
    α := α, β := β, bL := bL, aL := aL, aR := aR, bR := bR
    hbL_mem := hbL_in.1.1, haL_mem := haL_in.1.1, haR_mem := haR_in.1.1, hbR_mem := hbR_in.1.1
    hord := ⟨hbL_min haL_in, haL_in.2.2, haR_in.2.1, hbR_max haR_in⟩
    hline_ge := hline_ge, hline_p := hline_p
    hcontact := ⟨hbL_in.1.2, haL_in.1.2, haR_in.1.2, hbR_in.1.2⟩
    hS_sub := fun x hx hxeq => by
      rcases le_total x p with hle | hle
      · have hin : x ∈ S ∩ Set.Icc 0 p := ⟨⟨hx, hxeq⟩, hx.1, hle⟩
        exact ⟨⟨hbL_min hin, le_trans hle (le_trans haR_in.2.1 (hbR_max haR_in))⟩, Or.inl (haL_max hin)⟩
      · have hin : x ∈ S ∩ Set.Icc p 1 := ⟨⟨hx, hxeq⟩, hle, hx.2⟩
        exact ⟨⟨le_trans (le_trans (hbL_min haL_in) haL_in.2.2) hle, hbR_max hin⟩, Or.inr (haR_min hin)⟩ }⟩

lemma condMutualInfo_eq_zero_of_factor {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist (α × β × γ)) (f : α → γ → ℝ) (g : γ → β → ℝ)
    (hf : ∀ a c, 0 ≤ f a c) (hg : ∀ c b, 0 ≤ g c b)
    (hP : ∀ a b c, P.pmf (a, b, c) = f a c * g c b) :
    condMutualInfo P = 0 := by
  classical
  have hneβ : Nonempty β := by
    by_contra h
    have h0 : ∑ t : α × β × γ, P.pmf t = 0 :=
      Finset.sum_eq_zero fun t _ => (h ⟨t.2.1⟩).elim
    linarith [P.sum_one]
  let b0 : β := Classical.arbitrary β
  let G : γ → ℝ := fun c => ∑ b : β, g c b
  have hG_nn : ∀ c, 0 ≤ G c := fun c => Finset.sum_nonneg fun b _ => hg c b
  let Q : Channel γ β := fun c =>
    if h : 0 < G c then
      { pmf := fun b => g c b / G c
        nonneg := fun b => div_nonneg (hg c b) h.le
        sum_one := by rw [← Finset.sum_div, div_self h.ne'] }
    else
      { pmf := fun b => if b = b0 then 1 else 0
        nonneg := fun b => by split_ifs <;> norm_num
        sum_one := by rw [Finset.sum_eq_single b0] <;> simp }
  let PAC : ProbDist (γ × (∀ _ : Fin 1, α)) := P.map (fun t => (t.2.2, fun _ => t.1))
  have hcp : (coupleAux PAC Q).map (fun t => (t.2.2 0, t.1, t.2.1)) = P := by
    apply ProbDist.ext_pmf; funext ⟨a, b, c⟩
    dsimp only [ProbDist.map, coupleAux, PAC]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single b]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single c]
      · let e1 : (Fin 1 → α) ≃ α :=
          { toFun := fun u => u 0, invFun := fun x _ => x
            left_inv := fun u => funext fun i => by fin_cases i; rfl
            right_inv := fun _ => rfl }
        rw [Fintype.sum_equiv e1 _ (fun a' => if (a', b, c) = (a, b, c) then
            (∑ t : α × β × γ, if (t.2.2, fun _ : Fin 1 => t.1) = (c, fun _ => a') then P.pmf t else 0) * (Q c).pmf b else 0)
            (fun u => by
              have hu : (fun _ : Fin 1 => u 0) = u := funext fun i => by fin_cases i; rfl
              dsimp only [e1, Equiv.coe_fn_mk]
              split_ifs <;> simp [hu])]
        rw [Finset.sum_eq_single a]
        · simp only [↓reduceIte]
          have hsumAC : (∑ t : α × β × γ, if (t.2.2, fun _ : Fin 1 => t.1) = (c, fun _ => a) then P.pmf t else 0) =
              f a c * G c := by
            rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
            · rw [Fintype.sum_prod_type]
              trans ∑ b' : β, ∑ c' : γ, if c' = c then P.pmf (a, b', c') else 0
              · refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun c' _ => ?_
                by_cases hc : c' = c <;> simp [hc]
              · simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
                simp_rw [hP, ← Finset.mul_sum]; rfl
            · intro a' _ hne; exact Finset.sum_eq_zero fun _ _ => by
                have hne' : (fun _ : Fin 1 => a') ≠ (fun _ : Fin 1 => a) := fun hh => hne (congrFun hh 0)
                simp [hne']
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hsumAC, hP]
          dsimp only [Q]
          by_cases hpos : 0 < G c
          · rw [dif_pos hpos]; dsimp only; field_simp [hpos.ne']
          · rw [dif_neg hpos]; dsimp only
            have hG0 : G c = 0 := le_antisymm (not_lt.mp hpos) (hG_nn c)
            have hgb0 : g c b = 0 := by
              have hle : g c b ≤ G c := Finset.single_le_sum (fun b' _ => hg c b') (Finset.mem_univ b)
              linarith [hg c b]
            simp [hG0, hgb0]
        · intro a' _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro c' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro b' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hm := coupleAux_isMarkovChain PAC Q
  unfold IsMarkovChain at hm
  rw [← hcp]
  have h1 : (coupleAux PAC Q).map (fun t => (t.2.2 0, t.1, t.2.1)) =
      (((coupleAux PAC Q).map (fun t => (t.1, t.2.2, t.2.1))).map (fun t => (t.1, t.2.1 0, t.2.2))).map (fun t => (t.2.1, t.1, t.2.2)) := by
    rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]; rfl
  rw [h1, condMutualInfo_comm', InfoTheory.Bridge.map_comp_eq]
  have h1' : (((coupleAux PAC Q).map (fun t => (t.1, t.2.2, t.2.1))).map (fun t => (t.1, t.2.1 0, t.2.2))).map
      ((fun t => (t.2.1, t.1, t.2.2)) ∘ fun t => (t.2.1, t.1, t.2.2)) =
      ((coupleAux PAC Q).map (fun t => (t.1, t.2.2, t.2.1))).map (fun t => (t.1, t.2.1 0, t.2.2)) := by
    apply ProbDist.ext_pmf; funext t; dsimp only [ProbDist.map, Function.comp_apply]
    rw [Finset.sum_eq_single t]
    · simp
    · intro x _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1']
  apply le_antisymm _ (InfoTheory.Bridge.condMutualInfo_nonneg _)
  have hle := condMutualInfo_map_snd_le' ((coupleAux PAC Q).map (fun t => (t.1, t.2.2, t.2.1))) (fun u => u 0)
  linarith

private lemma markovChain_marginals {p : ℝ} {r₀ : ℕ} (hr0 : 0 < r₀)
    (μ : Fin r₀ → FourPointLaw p)
    (ker : ∀ (s : ℕ) (hs : s + 1 < r₀), MeanPreservingKernel (μ ⟨s, by omega⟩) (μ ⟨s + 1, hs⟩)) :
    let chainPmf : (Fin r₀ → Fin 4) → ℝ := fun u =>
      (μ ⟨0, hr0⟩).w (u ⟨0, hr0⟩) *
        ∏ s : Fin (r₀ - 1), (ker s.1 (by omega)).K (u ⟨s.1, by omega⟩) (u ⟨s.1 + 1, by omega⟩)
    let lastIdx : Fin r₀ := ⟨r₀ - 1, by omega⟩
    (∀ (k : Fin r₀) (i : Fin 4),
      (∑ u : Fin r₀ → Fin 4, if u k = i then chainPmf u else 0) = (μ k).w i) ∧
    (∀ (k : Fin r₀) (i : Fin 4),
      (∑ u : Fin r₀ → Fin 4, if u k = i then chainPmf u * (μ lastIdx).x (u lastIdx) else 0) =
      (μ k).w i * (μ k).x i) := by
  intro chainPmf lastIdx
  have hker_congr : ∀ {a b : ℕ} (ha : a + 1 < r₀) (hb : b + 1 < r₀) (hab : a = b) {x₁ x₂ y₁ y₂ : Fin 4},
      x₁ = x₂ → y₁ = y₂ → (ker a ha).K x₁ y₁ = (ker b hb).K x₂ y₂ := by
    rintro a _ ha hb rfl x₁ _ y₁ _ rfl rfl; rfl
  have hprefix : ∀ (m : ℕ) (hm : m < r₀) (i : Fin 4),
      (∑ v : Fin (m + 1) → Fin 4,
        if v ⟨m, by omega⟩ = i then
          (μ ⟨0, hr0⟩).w (v ⟨0, by omega⟩) *
            ∏ s : Fin m, (ker s.1 (by omega)).K (v ⟨s.1, by omega⟩) (v ⟨s.1 + 1, by omega⟩)
        else 0) = (μ ⟨m, hm⟩).w i := by
    intro m
    induction m with
    | zero =>
      intro hm i
      let e0 : (Fin 1 → Fin 4) ≃ Fin 4 :=
        { toFun := fun v => v 0, invFun := fun a _ => a
          left_inv := fun v => funext fun j => by fin_cases j; rfl
          right_inv := fun _ => rfl }
      rw [Fintype.sum_equiv e0 _ (fun a => if a = i then (μ ⟨0, hr0⟩).w a else 0)
        (fun v => by simp [e0])]
      rw [Finset.sum_eq_single i]
      · simp
      · intro a _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    | succ m ih =>
      intro hm i
      let eSplit : (Fin (m + 2) → Fin 4) ≃ ((Fin (m + 1) → Fin 4) × Fin 4) :=
        { toFun := fun v => (fun j => v j.castSucc, v ⟨m + 1, by omega⟩)
          invFun := fun p j => if h : j.1 < m + 1 then p.1 ⟨j.1, h⟩ else p.2
          left_inv := fun v => funext fun j => by
            by_cases h : j.1 < m + 1
            · simp [h]
            · have hj : j = ⟨m + 1, by omega⟩ := by ext; dsimp only; have := j.isLt; omega
              simp [h, hj]
          right_inv := fun ⟨v, a⟩ => Prod.ext (funext fun j => by simp [j.2]) (by simp) }
      rw [Fintype.sum_equiv eSplit _ (fun p =>
        if p.2 = i then
          ((μ ⟨0, hr0⟩).w (p.1 ⟨0, by omega⟩) *
            ∏ s : Fin m, (ker s.1 (by omega)).K (p.1 ⟨s.1, by omega⟩) (p.1 ⟨s.1 + 1, by omega⟩)) *
            (ker m hm).K (p.1 ⟨m, by omega⟩) p.2
        else 0) (fun v => by
          simp only [eSplit, Equiv.coe_fn_mk]
          by_cases h : v ⟨m + 1, by omega⟩ = i
          · simp only [h, ↓reduceIte, Fin.prod_univ_castSucc, Fin.val_castSucc, Fin.val_last, Fin.castSucc_mk, mul_assoc]
          · simp [h])]
      rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single i]
      · simp only [↓reduceIte]
        trans ∑ j : Fin 4,
          (∑ v : Fin (m + 1) → Fin 4,
            if v ⟨m, by omega⟩ = j then
              (μ ⟨0, hr0⟩).w (v ⟨0, by omega⟩) *
                ∏ s : Fin m, (ker s.1 (by omega)).K (v ⟨s.1, by omega⟩) (v ⟨s.1 + 1, by omega⟩)
            else 0) * (ker m hm).K j i
        · simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_eq_single (v ⟨m, by omega⟩)]
          · simp
          · intro j _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp_rw [ih (by omega)]
          exact (ker m hm).push_w i
      · intro a _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hsuffix : ∀ (d : ℕ) (k : ℕ) (hk : k + d + 1 = r₀) (i : Fin 4),
      (∑ w : Fin d → Fin 4,
        ∏ s : Fin d, (ker (k + s.1) (by omega)).K
          (if h : s.1 = 0 then i else w ⟨s.1 - 1, by omega⟩)
          (w s)) = 1 ∧
      (0 < (μ ⟨k, by omega⟩).w i →
        (∑ w : Fin d → Fin 4,
          (∏ s : Fin d, (ker (k + s.1) (by omega)).K
            (if h : s.1 = 0 then i else w ⟨s.1 - 1, by omega⟩)
            (w s)) *
          (μ lastIdx).x (if h : d = 0 then i else w ⟨d - 1, by omega⟩)) =
        (μ ⟨k, by omega⟩).x i) := by
    intro d
    induction d with
    | zero =>
      intro k hk i
      have hk_last : (⟨k, by omega⟩ : Fin r₀) = lastIdx := by ext; dsimp [lastIdx]; omega
      constructor
      · simp
      · intro _; simp [hk_last]
    | succ d ih =>
      intro k hk i
      let eSplit : (Fin (d + 1) → Fin 4) ≃ (Fin 4 × (Fin d → Fin 4)) :=
        { toFun := fun w => (w 0, fun j => w j.succ)
          invFun := fun p j => if h : j.1 = 0 then p.1 else p.2 ⟨j.1 - 1, by have := j.isLt; omega⟩
          left_inv := fun w => funext fun j => by
            by_cases h : j.1 = 0
            · have hj : j = 0 := by ext; exact h
              simp [h, hj]
            · simp [h]; congr 1; ext; dsimp only; have := j.isLt; omega
          right_inv := fun ⟨a, w⟩ => Prod.ext (by simp) (funext fun j => by simp) }
      have hprod_split : ∀ w : Fin (d + 1) → Fin 4,
          (∏ s : Fin (d + 1), (ker (k + s.1) (by omega)).K
            (if h : s.1 = 0 then i else w ⟨s.1 - 1, by omega⟩) (w s)) =
          (ker k (by omega)).K i (w 0) *
          (∏ s : Fin d, (ker ((k + 1) + s.1) (by omega)).K
            (if h : s.1 = 0 then w 0 else (fun j : Fin d => w j.succ) ⟨s.1 - 1, by omega⟩)
            (w s.succ)) := fun w => by
        rw [Fin.prod_univ_succ]
        refine congrArg ((ker k (by omega)).K i (w 0) * ·) (Finset.prod_congr rfl fun s _ => ?_)
        have h2 : ¬s.succ.1 = 0 := by simp [Fin.val_succ]
        rw [dif_neg h2]
        by_cases hs0 : s.1 = 0
        · rw [dif_pos hs0]
          exact hker_congr _ _ (by simp [Fin.val_succ]; omega)
            (congrArg w (by ext; simp [Fin.val_succ]; omega)) rfl
        · rw [dif_neg hs0]
          exact hker_congr _ _ (by simp [Fin.val_succ]; omega)
            (congrArg w (by ext; simp [Fin.val_succ]; omega)) rfl
      constructor
      · rw [Fintype.sum_equiv eSplit _ (fun p =>
          (ker k (by omega)).K i p.1 *
          ∏ s : Fin d, (ker ((k + 1) + s.1) (by omega)).K
            (if h : s.1 = 0 then p.1 else p.2 ⟨s.1 - 1, by omega⟩) (p.2 s))
          (fun w => hprod_split w)]
        rw [Fintype.sum_prod_type]
        simp_rw [← Finset.mul_sum, (ih (k + 1) (by omega) _).1, mul_one]
        exact (ker k (by omega)).K_sum i
      · intro hwi
        rw [Fintype.sum_equiv eSplit _ (fun p =>
          (ker k (by omega)).K i p.1 *
          ((∏ s : Fin d, (ker ((k + 1) + s.1) (by omega)).K
            (if h : s.1 = 0 then p.1 else p.2 ⟨s.1 - 1, by omega⟩) (p.2 s)) *
           (μ lastIdx).x (if h : d = 0 then p.1 else p.2 ⟨d - 1, by omega⟩)))
          (fun w => by
            dsimp only [eSplit, Equiv.coe_fn_mk]
            rw [hprod_split w, mul_assoc]
            congr 2; congr 1
            by_cases hd : d = 0
            · subst hd; simp
            · rw [dif_neg (Nat.succ_ne_zero d), dif_neg hd]
              congr 1; ext; simp [Fin.val_succ]; omega)]
        rw [Fintype.sum_prod_type]
        trans ∑ j : Fin 4, (ker k (by omega)).K i j * (μ ⟨k + 1, by omega⟩).x j
        · refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only; rw [← Finset.mul_sum]
          by_cases hK : (ker k (by omega)).K i j = 0
          · simp [hK]
          · have hK_pos : 0 < (ker k (by omega)).K i j :=
              lt_of_le_of_ne ((ker k (by omega)).K_nn i j) (Ne.symm hK)
            have hwj : 0 < (μ ⟨k + 1, by omega⟩).w j := by
              rw [← (ker k (by omega)).push_w j]
              have hle := Finset.single_le_sum
                (fun i' _ => mul_nonneg ((μ ⟨k, by omega⟩).w_nn i') ((ker k (by omega)).K_nn i' j))
                (Finset.mem_univ i)
              linarith [mul_pos hwi hK_pos]
            rw [(ih (k + 1) (by omega) j).2 hwj]
        · exact (ker k (by omega)).martingale i hwi
  have hcombine : ∀ (k : Fin r₀) (i : Fin 4),
      (∑ u : Fin r₀ → Fin 4, if u k = i then chainPmf u else 0) = (μ k).w i ∧
      (∑ u : Fin r₀ → Fin 4, if u k = i then chainPmf u * (μ lastIdx).x (u lastIdx) else 0) = (μ k).w i * (μ k).x i := by
    intro k i
    let d := r₀ - 1 - k.1
    have hkd : k.1 + d + 1 = r₀ := by omega
    let eAll : (Fin r₀ → Fin 4) ≃ ((Fin (k.1 + 1) → Fin 4) × (Fin d → Fin 4)) :=
      { toFun := fun u => (fun j => u ⟨j.1, by omega⟩, fun j => u ⟨k.1 + 1 + j.1, by omega⟩)
        invFun := fun p j => if h : j.1 < k.1 + 1 then p.1 ⟨j.1, h⟩ else p.2 ⟨j.1 - (k.1 + 1), by have := j.2; omega⟩
        left_inv := fun u => funext fun j => by
          by_cases h : j.1 < k.1 + 1
          · simp [h]
          · simp [h]; congr 1; ext; dsimp only; have := j.isLt; omega
        right_inv := fun ⟨v, w⟩ => Prod.ext
          (funext fun j => by simp [j.2])
          (funext fun j => by
            have h : ¬(k.1 + 1 + j.1 < k.1 + 1) := by omega
            simp [h]) }
    have hchain_split : ∀ u : Fin r₀ → Fin 4,
        chainPmf u =
        ((μ ⟨0, hr0⟩).w (u ⟨0, hr0⟩) *
          ∏ s : Fin k.1, (ker s.1 (by omega)).K (u ⟨s.1, by omega⟩) (u ⟨s.1 + 1, by omega⟩)) *
        (∏ s : Fin d, (ker (k.1 + s.1) (by omega)).K
          (if h : s.1 = 0 then u k else u ⟨k.1 + 1 + (s.1 - 1), by omega⟩)
          (u ⟨k.1 + 1 + s.1, by omega⟩)) := fun u => by
      dsimp only [chainPmf]; rw [mul_assoc]; congr 1
      let eP : Fin (r₀ - 1) ≃ Fin k.1 ⊕ Fin d :=
        { toFun := fun s => if h : s.1 < k.1 then Sum.inl ⟨s.1, h⟩ else Sum.inr ⟨s.1 - k.1, by have := s.isLt; omega⟩
          invFun := fun x => match x with
            | Sum.inl s => ⟨s.1, by omega⟩
            | Sum.inr s => ⟨k.1 + s.1, by omega⟩
          left_inv := fun s => by
            by_cases h : s.1 < k.1
            · simp [h]
            · simp only [h, ↓reduceDIte]; ext; dsimp only; omega
          right_inv := fun x => by cases x with
            | inl s => simp [s.2]
            | inr s =>
              dsimp only
              have h : ¬(k.1 + s.1 < k.1) := by omega
              rw [dif_neg h]
              congr 1; ext; dsimp only; omega }
      rw [Fintype.prod_equiv eP
        (fun s : Fin (r₀ - 1) => (ker s.1 (by omega)).K (u ⟨s.1, by omega⟩) (u ⟨s.1 + 1, by omega⟩))
        (fun x => match x with
        | Sum.inl s => (ker s.1 (by omega)).K (u ⟨s.1, by omega⟩) (u ⟨s.1 + 1, by omega⟩)
        | Sum.inr s => (ker (k.1 + s.1) (by omega)).K
            (if h : s.1 = 0 then u k else u ⟨k.1 + 1 + (s.1 - 1), by omega⟩)
            (u ⟨k.1 + 1 + s.1, by omega⟩))
        (fun s => by
          dsimp only [eP, Equiv.coe_fn_mk]
          by_cases h : s.1 < k.1
          · rw [dif_pos h]
          · rw [dif_neg h]; dsimp only
            by_cases hs : s.1 - k.1 = 0
            · rw [dif_pos hs]
              exact hker_congr _ _ (by omega)
                (congrArg u (by ext; dsimp only; omega))
                (congrArg u (by ext; dsimp only; omega))
            · rw [dif_neg hs]
              exact hker_congr _ _ (by omega)
                (congrArg u (by ext; dsimp only; omega))
                (congrArg u (by ext; dsimp only; omega)))]
      rw [Fintype.prod_sum_type]
    constructor
    · rw [Fintype.sum_equiv eAll _ (fun p =>
        if p.1 ⟨k.1, by omega⟩ = i then
          ((μ ⟨0, hr0⟩).w (p.1 ⟨0, by omega⟩) *
            ∏ s : Fin k.1, (ker s.1 (by omega)).K (p.1 ⟨s.1, by omega⟩) (p.1 ⟨s.1 + 1, by omega⟩)) *
          (∏ s : Fin d, (ker (k.1 + s.1) (by omega)).K
            (if h : s.1 = 0 then i else p.2 ⟨s.1 - 1, by omega⟩) (p.2 s))
        else 0) (fun u => by
          dsimp only [eAll, Equiv.coe_fn_mk]
          by_cases h : u k = i
          · have h' : u ⟨k.1, by omega⟩ = i := h
            rw [if_pos h, if_pos h', hchain_split u, h]
          · have h' : u ⟨k.1, by omega⟩ ≠ i := h
            rw [if_neg h, if_neg h'])]
      rw [Fintype.sum_prod_type]
      trans ∑ v : Fin (k.1 + 1) → Fin 4,
        if v ⟨k.1, by omega⟩ = i then
          (μ ⟨0, hr0⟩).w (v ⟨0, by omega⟩) *
            ∏ s : Fin k.1, (ker s.1 (by omega)).K (v ⟨s.1, by omega⟩) (v ⟨s.1 + 1, by omega⟩)
        else 0
      · refine Finset.sum_congr rfl fun v _ => ?_
        by_cases h : v ⟨k.1, by omega⟩ = i
        · simp only [h, ↓reduceIte, ← Finset.mul_sum, (hsuffix d k.1 hkd i).1, mul_one]
        · simp [h]
      · exact hprefix k.1 k.2 i
    · rw [Fintype.sum_equiv eAll _ (fun p =>
        if p.1 ⟨k.1, by omega⟩ = i then
          ((μ ⟨0, hr0⟩).w (p.1 ⟨0, by omega⟩) *
            ∏ s : Fin k.1, (ker s.1 (by omega)).K (p.1 ⟨s.1, by omega⟩) (p.1 ⟨s.1 + 1, by omega⟩)) *
          ((∏ s : Fin d, (ker (k.1 + s.1) (by omega)).K
            (if h : s.1 = 0 then i else p.2 ⟨s.1 - 1, by omega⟩) (p.2 s)) *
           (μ lastIdx).x (if h : d = 0 then i else p.2 ⟨d - 1, by omega⟩))
        else 0) (fun u => by
          dsimp only [eAll, Equiv.coe_fn_mk]
          by_cases h : u k = i
          · have h' : u ⟨k.1, by omega⟩ = i := h
            rw [if_pos h, if_pos h', hchain_split u, h, mul_assoc]
            congr 2; congr 1
            by_cases hd : d = 0
            · rw [dif_pos hd]
              have hk_last : lastIdx = k := by ext; dsimp [lastIdx]; omega
              rw [hk_last, h]
            · rw [dif_neg hd]; congr 1; ext; dsimp [lastIdx]; omega
          · have h' : u ⟨k.1, by omega⟩ ≠ i := h
            rw [if_neg h, if_neg h'])]
      rw [Fintype.sum_prod_type]
      by_cases hwi : 0 < (μ k).w i
      · trans (∑ v : Fin (k.1 + 1) → Fin 4,
          if v ⟨k.1, by omega⟩ = i then
            (μ ⟨0, hr0⟩).w (v ⟨0, by omega⟩) *
              ∏ s : Fin k.1, (ker s.1 (by omega)).K (v ⟨s.1, by omega⟩) (v ⟨s.1 + 1, by omega⟩)
          else 0) * (μ k).x i
        · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun v _ => ?_
          by_cases h : v ⟨k.1, by omega⟩ = i
          · simp only [h, ↓reduceIte, ← Finset.mul_sum, (hsuffix d k.1 hkd i).2 hwi]
          · simp [h]
        · rw [hprefix k.1 k.2 i]
      · have hw0 : (μ k).w i = 0 := le_antisymm (not_lt.mp hwi) ((μ k).w_nn i)
        rw [hw0, zero_mul]
        have hsum0 : ∑ v : Fin (k.1 + 1) → Fin 4,
            (if v ⟨k.1, by omega⟩ = i then
              (μ ⟨0, hr0⟩).w (v ⟨0, by omega⟩) *
                ∏ s : Fin k.1, (ker s.1 (by omega)).K (v ⟨s.1, by omega⟩) (v ⟨s.1 + 1, by omega⟩)
            else 0) = 0 := (hprefix k.1 k.2 i).trans hw0
        refine Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun w _ => ?_
        by_cases h : v ⟨k.1, by omega⟩ = i
        · rw [if_pos h]
          have hnn : ∀ v' : Fin (k.1 + 1) → Fin 4, 0 ≤ (if v' ⟨k.1, by omega⟩ = i then
              (μ ⟨0, hr0⟩).w (v' ⟨0, by omega⟩) *
                ∏ s : Fin k.1, (ker s.1 (by omega)).K (v' ⟨s.1, by omega⟩) (v' ⟨s.1 + 1, by omega⟩)
            else 0) := fun v' => by
            split_ifs
            · exact mul_nonneg ((μ _).w_nn _) (Finset.prod_nonneg fun _ _ => (ker _ _).K_nn _ _)
            · exact le_rfl
          have hv0 : (μ ⟨0, hr0⟩).w (v ⟨0, by omega⟩) *
              ∏ s : Fin k.1, (ker s.1 (by omega)).K (v ⟨s.1, by omega⟩) (v ⟨s.1 + 1, by omega⟩) = 0 := by
            have := (Finset.sum_eq_zero_iff_of_nonneg (fun v' _ => hnn v')).mp hsum0 v (Finset.mem_univ v)
            rwa [if_pos h] at this
          rw [hv0, zero_mul]
        · rw [if_neg h]
  exact ⟨fun k i => (hcombine k i).1, fun k i => (hcombine k i).2⟩

/-- **Lemma 2 (`lem:blackwell`)**: One-dimensional Blackwell contact-set nesting.
    For `X ~ Bern(p)` (`0 < p < 1`), any finite channel `W : Channel Bool Y`, and any strictly
    increasing sequence `0 = σ_0 < σ_1 < ... < σ_{r₀+1} = H(X)`, there exists a `NestedChain`
    `U_0 - U_1 - ... - U_{r₀+1} - X` with `|U_k| ≤ 4` (`1 ≤ k ≤ r₀`) such that
    `I(U_k; X) = σ_k` and `I(U_k; Y) = lowerBoundary (bernDist p) W (σ_k)` simultaneously
    for all `0 ≤ k ≤ r₀ + 1`. -/
theorem blackwell_contact_set_nesting {Y : Type} [Fintype Y]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (W : Channel Bool Y)
    {r₀ : ℕ} (σ : Fin (r₀ + 2) → ℝ)
    (hσ0 : σ 0 = 0)
    (hσL : σ (Fin.last (r₀ + 1)) = shannonEntropy (bernDist p hp0.le hp1.le))
    (hσ_inc : StrictMono σ) :
    let PX := bernDist p hp0.le hp1.le
    let P0 : ProbDist (Bool × (∀ _ : Fin 1, Y)) := (jointOfChannel PX W).map (fun xy => (xy.1, fun _ => xy.2))
    ∃ C : NestedChain P0 r₀,
      (∀ s : Fin r₀, Fintype.card (C.U s) ≤ 4) ∧
      (∀ k : Fin (r₀ + 2),
        mutualInfo (C.joint.map (fun t => (C.stageVal k t, t.2.1))) = σ k ∧
        mutualInfo (C.joint.map (fun t => (C.stageVal k t, t.2.2 0))) = lowerBoundary PX W (σ k)) := by
  classical
  intro PX P0
  let L := shannonEntropy PX
  let ℓ := lowerBoundary PX W
  have hL_eq : L = binaryEntropy p := shannonEntropy_bernDist p hp0.le hp1.le
  obtain ⟨hℓ0, hℓL, _, _, _⟩ := lowerBoundary_props PX W
  obtain ⟨hq_mem, hq_mono, hq_supp⟩ := leftSlope_props PX W
  -- Handle r₀ = 0 trivially (only stages 0 = const and 1 = X)!
  by_cases hr0 : r₀ = 0
  · subst hr0
    let joint0 : ProbDist ((Fin 0 → Fin 4) × Bool × (∀ _ : Fin 1, Y)) :=
      P0.map (fun xy => (Fin.elim0, xy))
    let C0 : NestedChain P0 0 :=
      { U := fun _ => Fin 4
        instFin := fun _ => inferInstance
        joint := joint0
        margXY := by
          dsimp only [joint0]; rw [InfoTheory.Bridge.map_comp_eq]
          apply ProbDist.ext_pmf; funext xy; dsimp only [ProbDist.map]
          rw [Finset.sum_eq_single xy]
          · simp
          · intro a _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        markovY := by
          unfold IsMarkovChain; rw [InfoTheory.Bridge.map_comp_eq, condMutualInfo_eq_condEntropy_sub',
            InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
          have h0 : ∀ {β : Type} [Fintype β] (R : ProbDist ((Fin 0 → Fin 4) × β)), condEntropy R = 0 := fun R => by
            apply le_antisymm _ (condEntropy_nonneg _)
            calc condEntropy R ≤ shannonEntropy R.fst := condEntropy_le_shannonEntropy R
              _ ≤ log2 (Fintype.card (Fin 0 → Fin 4) : ℝ) := shannonEntropy_le_log2_card _
              _ = 0 := by simp [log2]
          rw [h0, h0, sub_zero]
        markovStep := fun s => Fin.elim0 s }
    refine ⟨C0, fun s => Fin.elim0 s, fun k => ?_⟩
    fin_cases k
    · -- k = 0: stageVal 0 = const, σ 0 = 0, ℓ 0 = 0
      change mutualInfo (C0.joint.map (fun t => (C0.stageVal 0 t, t.2.1))) = σ 0 ∧
             mutualInfo (C0.joint.map (fun t => (C0.stageVal 0 t, t.2.2 0))) = lowerBoundary PX W (σ 0)
      rw [hσ0, hℓ0]
      have hmi0 : ∀ {β : Type} [Fintype β] (g : (Bool × (∀ _ : Fin 1, Y)) → β),
          mutualInfo (C0.joint.map (fun t => (C0.stageVal 0 t, g t.2))) = 0 := fun g => by
        apply le_antisymm _ (InfoTheory.Bridge.mutualInfo_nonneg _)
        rw [mutualInfo_eq_shannon_sub_cond']
        haveI : Unique (C0.stageType 0) := by unfold NestedChain.stageType; simp; infer_instance
        have h1 : shannonEntropy (C0.joint.map (fun t => (C0.stageVal 0 t, g t.2))).fst = 0 := by
          apply le_antisymm _ (InfoTheory.Bridge.shannonEntropy_nonneg _)
          calc _ ≤ log2 (Fintype.card (C0.stageType 0) : ℝ) := shannonEntropy_le_log2_card _
            _ = 0 := by rw [Fintype.card_unique]; simp [log2]
        linarith [condEntropy_nonneg (C0.joint.map (fun t => (C0.stageVal 0 t, g t.2)))]
      exact ⟨hmi0 Prod.fst, hmi0 (fun xy => xy.2 0)⟩
    · -- k = 1: stageVal 1 = X, σ 1 = L, ℓ L = I(X; Y)
      change mutualInfo (C0.joint.map (fun t => (C0.stageVal 1 t, t.2.1))) = σ (Fin.last 1) ∧
             mutualInfo (C0.joint.map (fun t => (C0.stageVal 1 t, t.2.2 0))) = lowerBoundary PX W (σ (Fin.last 1))
      rw [hσL, hℓL]
      let eX : C0.stageType 1 ≃ Bool := Equiv.cast (by unfold NestedChain.stageType; simp)
      have hmi : ∀ {β : Type} [Fintype β] (g : (Bool × (∀ _ : Fin 1, Y)) → β),
          mutualInfo (C0.joint.map (fun t => (C0.stageVal 1 t, g t.2))) =
          mutualInfo (P0.map (fun xy => (xy.1, g xy))) := fun g => by
        have h1 : C0.joint.map (fun t => (C0.stageVal 1 t, g t.2)) =
            (P0.map (fun xy => (xy.1, g xy))).map (fun p => (eX.symm p.1, p.2)) := by
          change joint0.map (fun t => (C0.stageVal 1 t, g t.2)) = _
          dsimp only [joint0]; rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
          have hfn : ((fun t => (C0.stageVal 1 t, g t.2)) ∘ fun xy => (Fin.elim0, xy)) =
              ((fun p => (eX.symm p.1, p.2)) ∘ fun xy => (xy.1, g xy)) := by
            funext xy; dsimp only [Function.comp_apply]; refine Prod.ext ?_ rfl
            have : eX (C0.stageVal 1 (Fin.elim0, xy)) = xy.1 := by
              dsimp only [eX, NestedChain.stageVal]
              simp only [Fin.val_one, one_ne_zero, ↓reduceDIte, show ¬(1 ≤ 0) by omega,
                Equiv.cast_apply, eq_mpr_eq_cast]
              exact eq_of_heq ((cast_heq _ _).trans (cast_heq _ _))
            rw [← this, eX.symm_apply_apply]
          rw [hfn]; dsimp only [P0]; rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
        rw [h1, mutualInfo_comm', mutualInfo_eq_shannon_sub_cond',
          mutualInfo_comm', mutualInfo_eq_shannon_sub_cond']
        have hsw : ((P0.map (fun xy => (xy.1, g xy))).map (fun p => (eX.symm p.1, p.2))).map Prod.swap =
            ((P0.map (fun xy => (xy.1, g xy))).map Prod.swap).map (fun p => (p.1, eX.symm p.2)) := by
          rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
          symm; rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]; rfl
        have hce := condEntropy_map_prodCongr ((P0.map (fun xy => (xy.1, g xy))).map Prod.swap) (Equiv.refl _) eX.symm
        dsimp only [Equiv.refl_apply] at hce
        rw [hsw, hce]
        congr 1; rw [fst_eq_map, fst_eq_map]; simp only [InfoTheory.Bridge.map_comp_eq, Function.comp_def]
      rw [hmi Prod.fst, hmi (fun xy => xy.2 0)]
      constructor
      · have hm : P0.map (fun xy => (xy.1, xy.1)) = PX.map (fun x => (x, x)) := by
          dsimp only [P0]; rw [InfoTheory.Bridge.map_comp_eq]
          trans ((jointOfChannel PX W).map Prod.fst).map (fun x => (x, x))
          · rw [InfoTheory.Bridge.map_comp_eq]; rfl
          · rw [← fst_eq_map, jointOfChannel_fst]
        rw [hm, mutualInfo_eq_shannon_sub_cond', condEntropy_self_eq_zero, sub_zero]
        rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]; exact congrArg shannonEntropy (map_id_eq PX)
      · have hm : P0.map (fun xy => (xy.1, xy.2 0)) = jointOfChannel PX W := by
          dsimp only [P0]; rw [InfoTheory.Bridge.map_comp_eq]
          apply ProbDist.ext_pmf; funext xy; dsimp only [ProbDist.map]
          rw [Finset.sum_eq_single xy]
          · simp
          · intro a _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hm]
  -- Now r₀ ≥ 1!
  have hr0_pos : 0 < r₀ := Nat.pos_of_ne_zero hr0
  -- For each s : Fin r₀, let σ_s := σ ⟨s.1 + 1, ...⟩ ∈ (0, L), q_s := leftSlope PX W σ_s ∈ [0, 1],
  -- and pick ContactQuad W p q_s!
  let idx : Fin r₀ → Fin (r₀ + 2) := fun s => ⟨s.1 + 1, by omega⟩
  have hσ_mem : ∀ s : Fin r₀, σ (idx s) ∈ Set.Icc 0 L := fun s => by
    constructor
    · rw [← hσ0]; exact (hσ_inc (show (0 : Fin (r₀ + 2)) < idx s from Nat.succ_pos _)).le
    · dsimp only [L]; rw [← hσL]; exact (hσ_inc (show idx s < Fin.last (r₀ + 1) from Nat.succ_lt_succ s.isLt)).le
  let qSeq : Fin r₀ → ℝ := fun s => leftSlope PX W (σ (idx s))
  have hq_inc : Monotone qSeq := fun s₁ s₂ hle => by
    refine hq_mono (hσ_mem s₁) (hσ_mem s₂) ?_
    exact hσ_inc.monotone (show idx s₁ ≤ idx s₂ from Nat.succ_le_succ hle)
  have hcq_ex : ∀ s : Fin r₀, Nonempty (ContactQuad W p (qSeq s)) := fun s => exists_contactQuad W hp0 hp1 (qSeq s)
  let cq : (s : Fin r₀) → ContactQuad W p (qSeq s) := fun s => Classical.choice (hcq_ex s)
  -- For each s : Fin r₀, show I(μ_nar; X) ≤ σ(idx s) ≤ I(μ_wid; X), hence ∃ θ_s ∈ [0, 1] hitting σ(idx s) and ℓ(σ(idx s))!
  have hstep_law : ∀ s : Fin r₀,
      ∃ θ : ℝ, ∃ hθ0 : 0 ≤ θ, ∃ hθ1 : θ ≤ 1,
        let c := cq s
        let μ := taggedFourPoint c.aL c.aR c.bL c.bR θ c.haL_mem c.haR_mem c.hbL_mem c.hbR_mem
          c.hord.2.1 c.hord.2.2.1 (le_trans c.hord.1 c.hord.2.1) (le_trans c.hord.2.2.1 c.hord.2.2.2) hθ0 hθ1
        binaryEntropy p - ∑ i : Fin 4, μ.w i * binaryEntropy (μ.x i) = σ (idx s) ∧
        shannonEntropy (pushforward PX W) -
          ∑ i : Fin 4, μ.w i * shannonEntropy (pushforward (bernDist (μ.x i) (μ.x_mem i).1 (μ.x_mem i).2) W) =
          ℓ (σ (idx s)) := by
    intro s
    let c := cq s
    let q := qSeq s
    let σs := σ (idx s)
    -- Step A: concDq W q p = H(PX W) - q h₂(p) - (ℓ σs - q σs)!
    have hconc_val : concDq W q p = shannonEntropy (pushforward PX W) - q * binaryEntropy p - (ℓ σs - q * σs) := by
      apply le_antisymm
      · -- concDq W q p = ∑ w_i D_q(x_i) for a 2-point law attaining concDq, which gives a channel in mutualInfoCurve!
        obtain ⟨x₁, x₂, α, hx₁, hx₂, ⟨hα0, hα1⟩, hcomb, hval⟩ := concDq_attained W q ⟨hp0.le, hp1.le⟩
        let μ2 : FourPointLaw p :=
          { x := ![x₁, x₂, p, p]
            w := ![1 - α, α, 0, 0]
            x_mem := fun i => by fin_cases i <;> simp [hx₁, hx₂, hp0.le, hp1.le]
            w_nn := fun i => by fin_cases i <;> simp [sub_nonneg.mpr hα1, hα0]
            w_sum := by rw [Fin.sum_univ_four]; simp
            mean_eq := by rw [Fin.sum_univ_four]; simp; linarith }
        obtain ⟨Q2, _, _, _, hIX2, hIY2⟩ := fourPointLaw_to_channel hp0 hp1 W μ2
        have hmem2 : (binaryEntropy p - ∑ i : Fin 4, μ2.w i * binaryEntropy (μ2.x i),
            shannonEntropy (pushforward PX W) - ∑ i : Fin 4, μ2.w i * shannonEntropy (pushforward (bernDist (μ2.x i) (μ2.x_mem i).1 (μ2.x_mem i).2) W)) ∈
            mutualInfoCurve PX W := ⟨Fin 4, inferInstance, Q2, Prod.ext hIX2.symm hIY2.symm⟩
        have hsup := hq_supp σs (hσ_mem s) _ hmem2
        dsimp only at hsup
        have hsum_D : ∑ i : Fin 4, μ2.w i * binaryDq W q (μ2.x i) = concDq W q p := by
          rw [Fin.sum_univ_four]; simp [μ2, hval]
        have hsum_eq : ∑ i : Fin 4, μ2.w i * binaryDq W q (μ2.x i) =
            (∑ i : Fin 4, μ2.w i * shannonEntropy (pushforward (bernDist (μ2.x i) (μ2.x_mem i).1 (μ2.x_mem i).2) W)) -
            q * (∑ i : Fin 4, μ2.w i * binaryEntropy (μ2.x i)) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [binaryDq_eq_entropy W q (μ2.x_mem i).1 (μ2.x_mem i).2]; ring
        linarith
      · -- Attain (σs, ℓ σs) by a channel Qs, decompose via source_posterior_decomp, apply sum_binaryDq_le_concDq!
        obtain ⟨Us, _, Qs, hQs⟩ := (lowerBoundary_attained PX W (hσ_mem s).1 (hσ_mem s).2).1
        rcases Prod.mk.inj hQs with ⟨hIXs, hIYs⟩
        obtain ⟨μs, posts, havg, hHXs, hHYs⟩ := source_posterior_decomp P0 Qs
        have hP0_fst : P0.fst = PX := by
          dsimp only [P0]; rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]
          change (jointOfChannel PX W).map Prod.fst = PX; rw [← fst_eq_map]; exact jointOfChannel_fst PX W
        have hxs_mem : ∀ u, (posts u).pmf true ∈ Set.Icc (0 : ℝ) 1 := fun u => by
          have h0 := (posts u).nonneg true
          have h1 : (posts u).pmf true ≤ 1 := by have hs := (posts u).sum_one; rw [Fintype.sum_bool] at hs; linarith [(posts u).nonneg false]
          exact ⟨h0, h1⟩
        have hmean : ∑ u, μs.pmf u * (posts u).pmf true = p := by
          rw [havg true, hP0_fst]; simp [PX, bernDist]
        have hsum_le := sum_binaryDq_le_concDq W q μs.pmf μs.nonneg μs.sum_one (fun u => (posts u).pmf true) hxs_mem
        rw [hmean] at hsum_le
        -- Connect H(X | U) and H(Y | U) to ∑ μs * h₂ and ∑ μs * H(post W)!
        have hpost_bern : ∀ u, posts u = bernDist ((posts u).pmf true) (hxs_mem u).1 (hxs_mem u).2 := fun u => by
          apply ProbDist.ext_pmf; funext b; cases b
          · dsimp only [bernDist]; simp only [Bool.false_eq_true, ↓reduceIte]
            have hs := (posts u).sum_one; rw [Fintype.sum_bool] at hs; linarith
          · dsimp only [bernDist]; simp only [↓reduceIte]
        have hsrcW : ∀ x, sourceChannel P0 0 x = W x := fun x => by
          apply ProbDist.ext_pmf; funext y
          have hpos : 0 < P0.fst.pmf x := by rw [hP0_fst]; cases x <;> simp [PX, bernDist] <;> linarith
          dsimp only [sourceChannel]; rw [dif_pos hpos]; dsimp only; rw [hP0_fst]
          have hpmf : (P0.map (fun t => (t.1, t.2 0))).pmf (x, y) = PX.pmf x * (W x).pmf y := by
            have hm : P0.map (fun t => (t.1, t.2 0)) = jointOfChannel PX W := by
              dsimp only [P0]; rw [InfoTheory.Bridge.map_comp_eq]
              apply ProbDist.ext_pmf; funext xy; dsimp only [ProbDist.map]
              rw [Finset.sum_eq_single xy]
              · simp
              · intro a _ hne; simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [hm]; rfl
          rw [hpmf]; have hne : PX.pmf x ≠ 0 := by cases x <;> simp [PX, bernDist] <;> linarith
          field_simp [hne]
        have hIX_dec : σs = binaryEntropy p - ∑ u, μs.pmf u * binaryEntropy ((posts u).pmf true) := by
          dsimp only [σs]; rw [hIXs, mutualInfo_comm', mutualInfo_eq_shannon_sub_cond']
          have hsw : ((coupleAux (jointOfChannel PX W) Qs).map (fun t => (t.1, t.2.1))).map Prod.swap =
              (coupleAux P0 Qs).map (fun t => (t.2.1, t.1)) := by
            rw [InfoTheory.Bridge.map_comp_eq]; apply ProbDist.ext_pmf; funext ⟨x, u⟩
            dsimp only [ProbDist.map, coupleAux, P0, jointOfChannel, Function.comp_apply, Prod.swap]
            rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
            · dsimp only; rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
              · dsimp only; simp only [↓reduceIte, ← Finset.sum_mul, ← Finset.mul_sum, (W x).sum_one, mul_one]
                symm; rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
                · dsimp only; rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
                  · dsimp only; simp only [↓reduceIte, ← Finset.sum_mul]; congr 1
                    rw [Finset.sum_comm, Fintype.sum_prod_type, Finset.sum_eq_single x]
                    · dsimp only; trans ∑ y : Y, PX.pmf x * (W x).pmf y
                      · refine Finset.sum_congr rfl fun y _ => ?_
                        rw [Finset.sum_eq_single (fun _ : Fin 1 => y)]
                        · simp
                        · intro ys _ hne; simp [Ne.symm hne]
                        · intro h; exact absurd (Finset.mem_univ _) h
                      · rw [← Finset.mul_sum, (W x).sum_one, mul_one]
                    · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hne]
                    · intro h; exact absurd (Finset.mem_univ _) h
                  · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
                  · intro h; exact absurd (Finset.mem_univ _) h
                · intro u' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro u' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hfst : ((coupleAux P0 Qs).map (fun t => (t.2.1, t.1))).fst = PX := by
            rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]
            trans ((coupleAux P0 Qs).map Prod.snd).map Prod.fst
            · rw [InfoTheory.Bridge.map_comp_eq]; rfl
            · rw [coupleAux_marg]; exact (fst_eq_map _).symm.trans hP0_fst
          rw [hsw, hfst, shannonEntropy_bernDist p hp0.le hp1.le, hHXs]
          congr 1; refine Finset.sum_congr rfl fun u _ => by
            congr 1; conv_lhs => rw [hpost_bern u, shannonEntropy_bernDist]
        have hIY_dec : ℓ σs = shannonEntropy (pushforward PX W) -
            ∑ u, μs.pmf u * shannonEntropy (pushforward (bernDist ((posts u).pmf true) (hxs_mem u).1 (hxs_mem u).2) W) := by
          dsimp only [ℓ, σs]; rw [hIYs, mutualInfo_comm', mutualInfo_eq_shannon_sub_cond']
          have hsw : ((coupleAux (jointOfChannel PX W) Qs).map (fun t => (t.1, t.2.2))).map Prod.swap =
              (coupleAux P0 Qs).map (fun t => (t.2.2 0, t.1)) := by
            rw [InfoTheory.Bridge.map_comp_eq]; apply ProbDist.ext_pmf; funext ⟨y, u⟩
            dsimp only [ProbDist.map, coupleAux, P0, jointOfChannel, Function.comp_apply, Prod.swap]
            rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
            · dsimp only; rw [Fintype.sum_prod_type]
              symm; rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
              · dsimp only; rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun x _ => ?_
                rw [Finset.sum_eq_single (fun _ : Fin 1 => y)]
                · dsimp only; simp only [↓reduceIte]
                  rw [Finset.sum_eq_single y]
                  · simp only [↓reduceIte]; congr 1
                    rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
                    · dsimp only; rw [Finset.sum_eq_single y]
                      · simp
                      · intro y' _ hne; rw [if_neg]; intro heq; exact hne (congrFun (Prod.mk.inj heq).2 0)
                      · intro h; exact absurd (Finset.mem_univ _) h
                    · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
                    · intro h; exact absurd (Finset.mem_univ _) h
                  · intro y' _ hne; simp [hne]
                  · intro h; exact absurd (Finset.mem_univ _) h
                · intro ys _ hne; rw [if_neg]; intro heq; exact hne (funext fun i => by fin_cases i; exact (Prod.mk.inj heq).1)
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro u' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro u' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hfst : ((coupleAux P0 Qs).map (fun t => (t.2.2 0, t.1))).fst = pushforward PX W := by
            rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]
            trans ((coupleAux P0 Qs).map Prod.snd).map (fun xy => xy.2 0)
            · rw [InfoTheory.Bridge.map_comp_eq]; rfl
            · rw [coupleAux_marg]; dsimp only [P0]; rw [InfoTheory.Bridge.map_comp_eq]; exact (snd_eq_map _).symm
          rw [hsw, hfst, hHYs 0]
          congr 1; refine Finset.sum_congr rfl fun u _ => by
            congr 1; congr 1; apply ProbDist.ext_pmf; funext y
            simp [pushforward, ProbDist.snd, jointOfChannel, hsrcW, ← hpost_bern u]
        have hsum_eq : ∑ u, μs.pmf u * binaryDq W q ((posts u).pmf true) =
            (∑ u, μs.pmf u * shannonEntropy (pushforward (bernDist ((posts u).pmf true) (hxs_mem u).1 (hxs_mem u).2) W)) -
            q * (∑ u, μs.pmf u * binaryEntropy ((posts u).pmf true)) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun u _ => by rw [binaryDq_eq_entropy W q (hxs_mem u).1 (hxs_mem u).2]; ring
        have hq_eq : q * σs = q * binaryEntropy p - q * ∑ u, μs.pmf u * binaryEntropy ((posts u).pmf true) := by
          rw [hIX_dec]; ring
        linarith
    -- Step B: I(μ_nar; X) ≤ σs ≤ I(μ_wid; X) via the two secant lines of concave binaryEntropy!
    let I_nar : ℝ := binaryEntropy p - (twoPointWeightL p c.aL c.aR * binaryEntropy c.aL + twoPointWeightR p c.aL c.aR * binaryEntropy c.aR)
    let I_wid : ℝ := binaryEntropy p - (twoPointWeightL p c.bL c.bR * binaryEntropy c.bL + twoPointWeightR p c.bL c.bR * binaryEntropy c.bR)
    have hbracket : I_nar ≤ σs ∧ σs ≤ I_wid := by
      -- Re-obtain Qs attaining (σs, ℓ σs) and its posterior decomposition (μs, posts)
      obtain ⟨Us, _, Qs, hQs⟩ := (lowerBoundary_attained PX W (hσ_mem s).1 (hσ_mem s).2).1
      rcases Prod.mk.inj hQs with ⟨hIXs, hIYs⟩
      obtain ⟨μs, posts, havg, hHXs, hHYs⟩ := source_posterior_decomp P0 Qs
      have hP0_fst : P0.fst = PX := by
        dsimp only [P0]; rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]
        change (jointOfChannel PX W).map Prod.fst = PX; rw [← fst_eq_map]; exact jointOfChannel_fst PX W
      have hxs_mem : ∀ u, (posts u).pmf true ∈ Set.Icc (0 : ℝ) 1 := fun u => by
        have h0 := (posts u).nonneg true
        have h1 : (posts u).pmf true ≤ 1 := by have hs := (posts u).sum_one; rw [Fintype.sum_bool] at hs; linarith [(posts u).nonneg false]
        exact ⟨h0, h1⟩
      have hmean : ∑ u, μs.pmf u * (posts u).pmf true = p := by rw [havg true, hP0_fst]; simp [PX, bernDist]
      have hpost_bern : ∀ u, posts u = bernDist ((posts u).pmf true) (hxs_mem u).1 (hxs_mem u).2 := fun u => by
        apply ProbDist.ext_pmf; funext b; cases b
        · dsimp only [bernDist]; simp only [Bool.false_eq_true, ↓reduceIte]
          have hs := (posts u).sum_one; rw [Fintype.sum_bool] at hs; linarith
        · dsimp only [bernDist]; simp only [↓reduceIte]
      have hsrcW : ∀ x, sourceChannel P0 0 x = W x := fun x => by
        apply ProbDist.ext_pmf; funext y
        have hpos : 0 < P0.fst.pmf x := by rw [hP0_fst]; cases x <;> simp [PX, bernDist] <;> linarith
        dsimp only [sourceChannel]; rw [dif_pos hpos]; dsimp only; rw [hP0_fst]
        have hpmf : (P0.map (fun t => (t.1, t.2 0))).pmf (x, y) = PX.pmf x * (W x).pmf y := by
          have hm : P0.map (fun t => (t.1, t.2 0)) = jointOfChannel PX W := by
            dsimp only [P0]; rw [InfoTheory.Bridge.map_comp_eq]
            apply ProbDist.ext_pmf; funext xy; dsimp only [ProbDist.map]
            rw [Finset.sum_eq_single xy]
            · simp
            · intro a _ hne; simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hm]; rfl
        rw [hpmf]; have hne : PX.pmf x ≠ 0 := by cases x <;> simp [PX, bernDist] <;> linarith
        field_simp [hne]
      -- Every u with μs.pmf u > 0 lies in the contact set S_q!
      have hIX_dec : σs = binaryEntropy p - ∑ u, μs.pmf u * binaryEntropy ((posts u).pmf true) := by
        dsimp only [σs]; rw [hIXs, mutualInfo_comm', mutualInfo_eq_shannon_sub_cond']
        have hsw : ((coupleAux (jointOfChannel PX W) Qs).map (fun t => (t.1, t.2.1))).map Prod.swap =
            (coupleAux P0 Qs).map (fun t => (t.2.1, t.1)) := by
          rw [InfoTheory.Bridge.map_comp_eq]; apply ProbDist.ext_pmf; funext ⟨x, u⟩
          dsimp only [ProbDist.map, coupleAux, P0, jointOfChannel, Function.comp_apply, Prod.swap]
          rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
          · dsimp only; rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
            · dsimp only; simp only [↓reduceIte, ← Finset.sum_mul, ← Finset.mul_sum, (W x).sum_one, mul_one]
              symm; rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
              · dsimp only; rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
                · dsimp only; simp only [↓reduceIte, ← Finset.sum_mul]; congr 1
                  rw [Finset.sum_comm, Fintype.sum_prod_type, Finset.sum_eq_single x]
                  · dsimp only; trans ∑ y : Y, PX.pmf x * (W x).pmf y
                    · refine Finset.sum_congr rfl fun y _ => ?_
                      rw [Finset.sum_eq_single (fun _ : Fin 1 => y)]
                      · simp
                      · intro ys _ hne; simp [Ne.symm hne]
                      · intro h; exact absurd (Finset.mem_univ _) h
                    · rw [← Finset.mul_sum, (W x).sum_one, mul_one]
                  · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hne]
                  · intro h; exact absurd (Finset.mem_univ _) h
                · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro u' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro u' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hfst : ((coupleAux P0 Qs).map (fun t => (t.2.1, t.1))).fst = PX := by
          rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]
          trans ((coupleAux P0 Qs).map Prod.snd).map Prod.fst
          · rw [InfoTheory.Bridge.map_comp_eq]; rfl
          · rw [coupleAux_marg]; exact (fst_eq_map _).symm.trans hP0_fst
        rw [hsw, hfst, shannonEntropy_bernDist p hp0.le hp1.le, hHXs]
        congr 1; refine Finset.sum_congr rfl fun u _ => by
          congr 1; conv_lhs => rw [hpost_bern u, shannonEntropy_bernDist]
      have hIY_dec : ℓ σs = shannonEntropy (pushforward PX W) -
          ∑ u, μs.pmf u * shannonEntropy (pushforward (bernDist ((posts u).pmf true) (hxs_mem u).1 (hxs_mem u).2) W) := by
        dsimp only [ℓ, σs]; rw [hIYs, mutualInfo_comm', mutualInfo_eq_shannon_sub_cond']
        have hsw : ((coupleAux (jointOfChannel PX W) Qs).map (fun t => (t.1, t.2.2))).map Prod.swap =
            (coupleAux P0 Qs).map (fun t => (t.2.2 0, t.1)) := by
          rw [InfoTheory.Bridge.map_comp_eq]; apply ProbDist.ext_pmf; funext ⟨y, u⟩
          dsimp only [ProbDist.map, coupleAux, P0, jointOfChannel, Function.comp_apply, Prod.swap]
          rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
          · dsimp only; rw [Fintype.sum_prod_type]
            symm; rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
            · dsimp only; rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.sum_eq_single (fun _ : Fin 1 => y)]
              · dsimp only; simp only [↓reduceIte]
                rw [Finset.sum_eq_single y]
                · simp only [↓reduceIte]; congr 1
                  rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
                  · dsimp only; rw [Finset.sum_eq_single y]
                    · simp
                    · intro y' _ hne; rw [if_neg]; intro heq; exact hne (congrFun (Prod.mk.inj heq).2 0)
                    · intro h; exact absurd (Finset.mem_univ _) h
                  · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
                  · intro h; exact absurd (Finset.mem_univ _) h
                · intro y' _ hne; simp [hne]
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro ys _ hne; rw [if_neg]; intro heq; exact hne (funext fun i => by fin_cases i; exact (Prod.mk.inj heq).1)
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro u' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro u' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hfst : ((coupleAux P0 Qs).map (fun t => (t.2.2 0, t.1))).fst = pushforward PX W := by
          rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]
          trans ((coupleAux P0 Qs).map Prod.snd).map (fun xy => xy.2 0)
          · rw [InfoTheory.Bridge.map_comp_eq]; rfl
          · rw [coupleAux_marg]; dsimp only [P0]; rw [InfoTheory.Bridge.map_comp_eq]; exact (snd_eq_map _).symm
        rw [hsw, hfst, hHYs 0]
        congr 1; refine Finset.sum_congr rfl fun u _ => by
          congr 1; congr 1; apply ProbDist.ext_pmf; funext y
          simp [pushforward, ProbDist.snd, jointOfChannel, hsrcW, ← hpost_bern u]
      have hsupp_S : ∀ u, 0 < μs.pmf u → binaryDq W q ((posts u).pmf true) = c.α + c.β * (posts u).pmf true := by
        intro u hu
        have hsum_eq : ∑ v, μs.pmf v * (c.α + c.β * (posts v).pmf true - binaryDq W q ((posts v).pmf true)) = 0 := by
          have hlin : ∑ v, μs.pmf v * (c.α + c.β * (posts v).pmf true) = c.α + c.β * p := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, μs.sum_one, one_mul,
              ← mul_assoc, mul_comm _ c.β, mul_assoc, ← Finset.mul_sum, hmean]
          have hD : ∑ v, μs.pmf v * binaryDq W q ((posts v).pmf true) = concDq W q p := by
            have h1 : ∑ v, μs.pmf v * binaryDq W q ((posts v).pmf true) =
                (∑ v, μs.pmf v * shannonEntropy (pushforward (bernDist ((posts v).pmf true) (hxs_mem v).1 (hxs_mem v).2) W)) -
                q * (∑ v, μs.pmf v * binaryEntropy ((posts v).pmf true)) := by
              rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun v _ => by rw [binaryDq_eq_entropy W q (hxs_mem v).1 (hxs_mem v).2]; ring
            have hq_eq : q * σs = q * binaryEntropy p - q * ∑ u, μs.pmf u * binaryEntropy ((posts u).pmf true) := by
              rw [hIX_dec]; ring
            linarith
          simp_rw [mul_sub, Finset.sum_sub_distrib, hlin, hD]
          rw [c.hline_p]; exact sub_self _
        have hnn : ∀ v ∈ Finset.univ, 0 ≤ μs.pmf v * (c.α + c.β * (posts v).pmf true - binaryDq W q ((posts v).pmf true)) :=
          fun v _ => mul_nonneg (μs.nonneg v) (sub_nonneg.mpr (c.hline_ge _ (hxs_mem v)))
        have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum_eq u (Finset.mem_univ u)
        have hdiff0 := (mul_eq_zero.mp h0).resolve_left hu.ne'
        linarith
      constructor
      · -- I_nar ≤ σs ↔ ∑ μs h₂(x) ≤ twoPointWeightL p aL aR * h₂(aL) + twoPointWeightR p aL aR * h₂(aR)
        by_cases hlt : c.aL < c.aR
        · have havg_le : ∑ u, μs.pmf u * binaryEntropy ((posts u).pmf true) ≤
              binaryEntropy c.aL + (binaryEntropy c.aR - binaryEntropy c.aL) / (c.aR - c.aL) * (p - c.aL) := by
            have hpt : ∀ u, μs.pmf u * binaryEntropy ((posts u).pmf true) ≤
                μs.pmf u * (binaryEntropy c.aL + (binaryEntropy c.aR - binaryEntropy c.aL) / (c.aR - c.aL) * ((posts u).pmf true - c.aL)) := fun u => by
              by_cases hu : 0 < μs.pmf u
              · refine mul_le_mul_of_nonneg_left ?_ hu.le
                have hsub := (c.hS_sub _ (hxs_mem u) (hsupp_S u hu)).2
                exact (concaveOn_secant_bounds strictConcaveOn_binaryEntropy.concaveOn c.haL_mem c.haR_mem hlt (hxs_mem u)).2 hsub
              · have hu0 : μs.pmf u = 0 := le_antisymm (not_lt.mp hu) (μs.nonneg u)
                simp [hu0]
            refine le_trans (Finset.sum_le_sum fun u _ => hpt u) (le_of_eq ?_)
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, μs.sum_one, one_mul]
            have h2 : ∑ u, μs.pmf u * ((binaryEntropy c.aR - binaryEntropy c.aL) / (c.aR - c.aL) * ((posts u).pmf true - c.aL)) =
                (binaryEntropy c.aR - binaryEntropy c.aL) / (c.aR - c.aL) * (p - c.aL) := by
              have : ∀ u, μs.pmf u * ((binaryEntropy c.aR - binaryEntropy c.aL) / (c.aR - c.aL) * ((posts u).pmf true - c.aL)) =
                  (binaryEntropy c.aR - binaryEntropy c.aL) / (c.aR - c.aL) * (μs.pmf u * (posts u).pmf true - μs.pmf u * c.aL) := fun u => by ring
              simp_rw [this, ← Finset.mul_sum, Finset.sum_sub_distrib, hmean, ← Finset.sum_mul, μs.sum_one, one_mul]
            rw [h2]
          have hL_eq : binaryEntropy c.aL + (binaryEntropy c.aR - binaryEntropy c.aL) / (c.aR - c.aL) * (p - c.aL) =
              twoPointWeightL p c.aL c.aR * binaryEntropy c.aL + twoPointWeightR p c.aL c.aR * binaryEntropy c.aR := by
            unfold twoPointWeightL twoPointWeightR; simp only [hlt, ↓reduceIte]
            have hd : c.aR - c.aL ≠ 0 := by linarith
            field_simp [hd]; ring
          dsimp only [I_nar]; linarith
        · have haeq : c.aL = p ∧ c.aR = p := ⟨by linarith [c.hord.2.1, c.hord.2.2.1], by linarith [c.hord.2.1, c.hord.2.2.1]⟩
          have hI0 : I_nar = 0 := by
            dsimp only [I_nar]; rw [haeq.1, haeq.2, ← add_mul, (twoPointWeights_props le_rfl le_rfl).2.2.1, one_mul, sub_self]
          rw [hI0]; exact (hσ_mem s).1
      · -- σs ≤ I_wid ↔ twoPointWeightL p bL bR * h₂(bL) + twoPointWeightR p bL bR * h₂(bR) ≤ ∑ μs h₂(x)
        by_cases hlt : c.bL < c.bR
        · have havg_ge : binaryEntropy c.bL + (binaryEntropy c.bR - binaryEntropy c.bL) / (c.bR - c.bL) * (p - c.bL) ≤
              ∑ u, μs.pmf u * binaryEntropy ((posts u).pmf true) := by
            have hpt : ∀ u, μs.pmf u * (binaryEntropy c.bL + (binaryEntropy c.bR - binaryEntropy c.bL) / (c.bR - c.bL) * ((posts u).pmf true - c.bL)) ≤
                μs.pmf u * binaryEntropy ((posts u).pmf true) := fun u => by
              by_cases hu : 0 < μs.pmf u
              · refine mul_le_mul_of_nonneg_left ?_ hu.le
                have hsub := (c.hS_sub _ (hxs_mem u) (hsupp_S u hu)).1
                exact (concaveOn_secant_bounds strictConcaveOn_binaryEntropy.concaveOn c.hbL_mem c.hbR_mem hlt (hxs_mem u)).1 hsub.1 hsub.2
              · have hu0 : μs.pmf u = 0 := le_antisymm (not_lt.mp hu) (μs.nonneg u)
                simp [hu0]
            refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun u _ => hpt u)
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, μs.sum_one, one_mul]
            have h2 : ∑ u, μs.pmf u * ((binaryEntropy c.bR - binaryEntropy c.bL) / (c.bR - c.bL) * ((posts u).pmf true - c.bL)) =
                (binaryEntropy c.bR - binaryEntropy c.bL) / (c.bR - c.bL) * (p - c.bL) := by
              have : ∀ u, μs.pmf u * ((binaryEntropy c.bR - binaryEntropy c.bL) / (c.bR - c.bL) * ((posts u).pmf true - c.bL)) =
                  (binaryEntropy c.bR - binaryEntropy c.bL) / (c.bR - c.bL) * (μs.pmf u * (posts u).pmf true - μs.pmf u * c.bL) := fun u => by ring
              simp_rw [this, ← Finset.mul_sum, Finset.sum_sub_distrib, hmean, ← Finset.sum_mul, μs.sum_one, one_mul]
            rw [h2]
          have hL_eq : binaryEntropy c.bL + (binaryEntropy c.bR - binaryEntropy c.bL) / (c.bR - c.bL) * (p - c.bL) =
              twoPointWeightL p c.bL c.bR * binaryEntropy c.bL + twoPointWeightR p c.bL c.bR * binaryEntropy c.bR := by
            unfold twoPointWeightL twoPointWeightR; simp only [hlt, ↓reduceIte]
            have hd : c.bR - c.bL ≠ 0 := by linarith
            field_simp [hd]; ring
          dsimp only [I_wid]; linarith
        · have hbeq : c.bL = p ∧ c.bR = p := ⟨by linarith [c.hord.1, c.hord.2.1, c.hord.2.2.1, c.hord.2.2.2],
            by linarith [c.hord.1, c.hord.2.1, c.hord.2.2.1, c.hord.2.2.2]⟩
          have hall_p : ∀ u, 0 < μs.pmf u → (posts u).pmf true = p := fun u hu => by
            have hsub := (c.hS_sub _ (hxs_mem u) (hsupp_S u hu)).1
            linarith [hbeq.1, hbeq.2]
          have hsum_h : ∑ u, μs.pmf u * binaryEntropy ((posts u).pmf true) = binaryEntropy p := by
            trans ∑ u, μs.pmf u * binaryEntropy p
            · refine Finset.sum_congr rfl fun u _ => by
                by_cases hu : 0 < μs.pmf u
                · rw [hall_p u hu]
                · have hu0 : μs.pmf u = 0 := le_antisymm (not_lt.mp hu) (μs.nonneg u); simp [hu0]
            · rw [← Finset.sum_mul, μs.sum_one, one_mul]
          have hI0 : I_wid = 0 := by
            dsimp only [I_wid]; rw [hbeq.1, hbeq.2, ← add_mul, (twoPointWeights_props le_rfl le_rfl).2.2.1, one_mul, sub_self]
          linarith
    -- Step C: Pick θ = (σs - I_nar) / (I_wid - I_nar) ∈ [0, 1] (or 0 if I_wid = I_nar)!
    let θ : ℝ := if h : I_nar < I_wid then (σs - I_nar) / (I_wid - I_nar) else 0
    have hθ0 : 0 ≤ θ := by
      dsimp only [θ]; split_ifs with h
      · exact div_nonneg (by linarith [hbracket.1]) (by linarith)
      · exact le_rfl
    have hθ1 : θ ≤ 1 := by
      dsimp only [θ]; split_ifs with h
      · exact (div_le_one (by linarith)).mpr (by linarith [hbracket.2])
      · exact zero_le_one
    refine ⟨θ, hθ0, hθ1, ?_, ?_⟩
    · -- I(μ_θ; X) = (1 - θ) I_nar + θ I_wid = σs!
      have hc_eq : cq s = c := rfl
      have haff : binaryEntropy p - ∑ i : Fin 4,
          (taggedFourPoint (cq s).aL (cq s).aR (cq s).bL (cq s).bR θ (cq s).haL_mem (cq s).haR_mem (cq s).hbL_mem (cq s).hbR_mem
            (cq s).hord.2.1 (cq s).hord.2.2.1 (le_trans (cq s).hord.1 (cq s).hord.2.1) (le_trans (cq s).hord.2.2.1 (cq s).hord.2.2.2) hθ0 hθ1).w i *
          binaryEntropy ((taggedFourPoint (cq s).aL (cq s).aR (cq s).bL (cq s).bR θ (cq s).haL_mem (cq s).haR_mem (cq s).hbL_mem (cq s).hbR_mem
            (cq s).hord.2.1 (cq s).hord.2.2.1 (le_trans (cq s).hord.1 (cq s).hord.2.1) (le_trans (cq s).hord.2.2.1 (cq s).hord.2.2.2) hθ0 hθ1).x i) =
          (1 - θ) * I_nar + θ * I_wid := by
        rw [Fin.sum_univ_four]; simp only [taggedFourPoint, I_nar, I_wid, hc_eq,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons]; ring
      rw [haff]; dsimp only [θ]; split_ifs with h
      · field_simp [(show I_wid - I_nar ≠ 0 by linarith)]; ring
      · have heq : I_nar = I_wid := le_antisymm (le_trans hbracket.1 hbracket.2) (not_lt.mp h)
        linarith [hbracket.1, hbracket.2]
    · -- I(μ_θ; Y) = ℓ σs because all 4 atoms of μ_θ lie in S_q, so E[D_q] = A_q(p) = concDq W q p!
      have hc_eq : cq s = c := rfl
      let μ := taggedFourPoint (cq s).aL (cq s).aR (cq s).bL (cq s).bR θ (cq s).haL_mem (cq s).haR_mem (cq s).hbL_mem (cq s).hbR_mem
        (cq s).hord.2.1 (cq s).hord.2.2.1 (le_trans (cq s).hord.1 (cq s).hord.2.1) (le_trans (cq s).hord.2.2.1 (cq s).hord.2.2.2) hθ0 hθ1
      have hD_eq : ∑ i : Fin 4, μ.w i * binaryDq W q (μ.x i) = concDq W q p := by
        have hpt : ∀ i : Fin 4, binaryDq W q (μ.x i) = c.α + c.β * μ.x i := fun i => by
          fin_cases i
          · exact c.hcontact.2.1
          · exact c.hcontact.2.2.1
          · exact c.hcontact.1
          · exact c.hcontact.2.2.2
        simp_rw [hpt, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, μ.w_sum, one_mul,
          ← mul_assoc, mul_comm _ c.β, mul_assoc, ← Finset.mul_sum, μ.mean_eq]
        exact c.hline_p
      have hD_split : ∑ i : Fin 4, μ.w i * binaryDq W q (μ.x i) =
          (∑ i : Fin 4, μ.w i * shannonEntropy (pushforward (bernDist (μ.x i) (μ.x_mem i).1 (μ.x_mem i).2) W)) -
          q * (∑ i : Fin 4, μ.w i * binaryEntropy (μ.x i)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by rw [binaryDq_eq_entropy W q (μ.x_mem i).1 (μ.x_mem i).2]; ring
      have hIX_μ : binaryEntropy p - ∑ i : Fin 4, μ.w i * binaryEntropy (μ.x i) = σs := by
        have haff : binaryEntropy p - ∑ i : Fin 4, μ.w i * binaryEntropy (μ.x i) = (1 - θ) * I_nar + θ * I_wid := by
          rw [Fin.sum_univ_four]; simp only [μ, taggedFourPoint, I_nar, I_wid, hc_eq,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
            Matrix.head_cons, Matrix.tail_cons]; ring
        rw [haff]; dsimp only [θ]; split_ifs with h
        · field_simp [(show I_wid - I_nar ≠ 0 by linarith)]; ring
        · have heq : I_nar = I_wid := le_antisymm (le_trans hbracket.1 hbracket.2) (not_lt.mp h)
          linarith [hbracket.1, hbracket.2]
      have hq_eq : q * σs = q * binaryEntropy p - q * ∑ i : Fin 4, μ.w i * binaryEntropy (μ.x i) := by
        rw [← hIX_μ]; ring
      change shannonEntropy (pushforward PX W) -
        ∑ i : Fin 4, μ.w i * shannonEntropy (pushforward (bernDist (μ.x i) (μ.x_mem i).1 (μ.x_mem i).2) W) = ℓ σs
      linarith
  choose θSeq hθ0 hθ1 hμ_all using hstep_law
  have hμ_IX : ∀ s : Fin r₀, _ := fun s => (hμ_all s).1
  have hμ_IY : ∀ s : Fin r₀, _ := fun s => (hμ_all s).2
  let μSeq : Fin r₀ → FourPointLaw p := fun s =>
    let c := cq s
    taggedFourPoint c.aL c.aR c.bL c.bR (θSeq s) c.haL_mem c.haR_mem c.hbL_mem c.hbR_mem
      c.hord.2.1 c.hord.2.2.1 (le_trans c.hord.1 c.hord.2.1) (le_trans c.hord.2.2.1 c.hord.2.2.2) (hθ0 s) (hθ1 s)
  -- Build MeanPreservingKernel between μSeq s and μSeq (s + 1) for each s : Fin (r₀ - 1)!
  have hker_ex : ∀ (s : ℕ) (hs : s + 1 < r₀),
      Nonempty (MeanPreservingKernel (μSeq ⟨s, by omega⟩) (μSeq ⟨s + 1, hs⟩)) := by
    intro s hs
    let s₁ : Fin r₀ := ⟨s, by omega⟩
    let s₂ : Fin r₀ := ⟨s + 1, hs⟩
    have hq_le : qSeq s₁ ≤ qSeq s₂ := hq_inc (show s₁ ≤ s₂ from Nat.le_succ s)
    have hσ_lt : σ (idx s₁) < σ (idx s₂) := hσ_inc (show idx s₁ < idx s₂ from Nat.succ_lt_succ (Nat.lt_succ_self s))
    rcases eq_or_lt_of_le hq_le with hq_eq | hq_lt
    · -- Same slope: cq s₁ and cq s₂ have identical contact set S_q, so identical (bL, aL, aR, bR)!
      -- Wait: cq s₁ and cq s₂ could have picked different supporting lines if concDq is not differentiable at p,
      -- NO! Even simpler: since qSeq s₁ = qSeq s₂, we can use `c := cq s₁` for BOTH or just note that
      -- if qSeq s₁ = qSeq s₂, then `exists_kernel_same_slope` applies directly once we pick cq to depend ONLY on q!
      -- Wait: `cq s` only depends on `qSeq s` by `Classical.choice (exists_contactQuad W hp0 hp1 (qSeq s))`!
      -- Because `exists_contactQuad W hp0 hp1` is a function of `q`, `qSeq s₁ = qSeq s₂` implies `cq s₁ = cq s₂`!
      have hcq_eq : ∀ {q₁ q₂ : ℝ} (h : q₁ = q₂),
          (Classical.choice (exists_contactQuad W hp0 hp1 q₁)).aL = (Classical.choice (exists_contactQuad W hp0 hp1 q₂)).aL ∧
          (Classical.choice (exists_contactQuad W hp0 hp1 q₁)).aR = (Classical.choice (exists_contactQuad W hp0 hp1 q₂)).aR ∧
          (Classical.choice (exists_contactQuad W hp0 hp1 q₁)).bL = (Classical.choice (exists_contactQuad W hp0 hp1 q₂)).bL ∧
          (Classical.choice (exists_contactQuad W hp0 hp1 q₁)).bR = (Classical.choice (exists_contactQuad W hp0 hp1 q₂)).bR := by
        rintro q₁ _ rfl; exact ⟨rfl, rfl, rfl, rfl⟩
      obtain ⟨haL, haR, hbL, hbR⟩ := hcq_eq hq_eq
      -- Since I(μ_θ; X) = (1 - θ) I_nar + θ I_wid is strictly increasing from s₁ to s₂, we MUST have θSeq s₁ ≤ θSeq s₂!
      have hθ_le : θSeq s₁ ≤ θSeq s₂ := by
        by_contra hgt; push Not at hgt
        have hI1 := hμ_IX s₁; have hI2 := hμ_IX s₂
        -- Wait: I_nar ≤ I_wid because [aL, aR] ⊆ [bL, bR], so θSeq s₁ > θSeq s₂ implies σ(idx s₁) ≥ σ(idx s₂), contradiction!
        have hnar_le_wid :
            twoPointWeightL p (cq s₁).bL (cq s₁).bR * binaryEntropy (cq s₁).bL +
            twoPointWeightR p (cq s₁).bL (cq s₁).bR * binaryEntropy (cq s₁).bR ≤
            twoPointWeightL p (cq s₁).aL (cq s₁).aR * binaryEntropy (cq s₁).aL +
            twoPointWeightR p (cq s₁).aL (cq s₁).aR * binaryEntropy (cq s₁).aR := by
          by_cases hlt : (cq s₁).bL < (cq s₁).bR
          · have haL_ge := (concaveOn_secant_bounds strictConcaveOn_binaryEntropy.concaveOn
              (cq s₁).hbL_mem (cq s₁).hbR_mem hlt (cq s₁).haL_mem).1 (cq s₁).hord.1 (le_trans (cq s₁).hord.2.1 (le_trans (cq s₁).hord.2.2.1 (cq s₁).hord.2.2.2))
            have haR_ge := (concaveOn_secant_bounds strictConcaveOn_binaryEntropy.concaveOn
              (cq s₁).hbL_mem (cq s₁).hbR_mem hlt (cq s₁).haR_mem).1 (le_trans (cq s₁).hord.1 (le_trans (cq s₁).hord.2.1 (cq s₁).hord.2.2.1)) (cq s₁).hord.2.2.2
            have hN := twoPointWeights_props (cq s₁).hord.2.1 (cq s₁).hord.2.2.1
            have hL_eq : binaryEntropy (cq s₁).bL + (binaryEntropy (cq s₁).bR - binaryEntropy (cq s₁).bL) / ((cq s₁).bR - (cq s₁).bL) * (p - (cq s₁).bL) =
                twoPointWeightL p (cq s₁).bL (cq s₁).bR * binaryEntropy (cq s₁).bL +
                twoPointWeightR p (cq s₁).bL (cq s₁).bR * binaryEntropy (cq s₁).bR := by
              unfold twoPointWeightL twoPointWeightR; simp only [hlt, ↓reduceIte]
              field_simp [(show (cq s₁).bR - (cq s₁).bL ≠ 0 by linarith)]; ring
            have hcomb := add_le_add (mul_le_mul_of_nonneg_left haL_ge hN.1) (mul_le_mul_of_nonneg_left haR_ge hN.2.1)
            have hlin : twoPointWeightL p (cq s₁).aL (cq s₁).aR * (binaryEntropy (cq s₁).bL + (binaryEntropy (cq s₁).bR - binaryEntropy (cq s₁).bL) / ((cq s₁).bR - (cq s₁).bL) * ((cq s₁).aL - (cq s₁).bL)) +
                twoPointWeightR p (cq s₁).aL (cq s₁).aR * (binaryEntropy (cq s₁).bL + (binaryEntropy (cq s₁).bR - binaryEntropy (cq s₁).bL) / ((cq s₁).bR - (cq s₁).bL) * ((cq s₁).aR - (cq s₁).bL)) =
                binaryEntropy (cq s₁).bL + (binaryEntropy (cq s₁).bR - binaryEntropy (cq s₁).bL) / ((cq s₁).bR - (cq s₁).bL) * (p - (cq s₁).bL) := by
              have h1 := hN.2.2.1; have h2 := hN.2.2.2
              calc _ = (twoPointWeightL p (cq s₁).aL (cq s₁).aR + twoPointWeightR p (cq s₁).aL (cq s₁).aR) * binaryEntropy (cq s₁).bL +
                    (binaryEntropy (cq s₁).bR - binaryEntropy (cq s₁).bL) / ((cq s₁).bR - (cq s₁).bL) *
                    ((twoPointWeightL p (cq s₁).aL (cq s₁).aR * (cq s₁).aL + twoPointWeightR p (cq s₁).aL (cq s₁).aR * (cq s₁).aR) -
                     (twoPointWeightL p (cq s₁).aL (cq s₁).aR + twoPointWeightR p (cq s₁).aL (cq s₁).aR) * (cq s₁).bL) := by ring
                _ = _ := by rw [h1, h2, one_mul, one_mul]
            linarith
          · have heq1 : (cq s₁).bL = (cq s₁).bR := le_antisymm (by linarith [(cq s₁).hord.1, (cq s₁).hord.2.1, (cq s₁).hord.2.2.1, (cq s₁).hord.2.2.2]) (not_lt.mp hlt)
            have heq2 : (cq s₁).aL = (cq s₁).bL := by linarith [(cq s₁).hord.1, (cq s₁).hord.2.1, (cq s₁).hord.2.2.1, (cq s₁).hord.2.2.2]
            have heq3 : (cq s₁).aR = (cq s₁).bL := by linarith [(cq s₁).hord.1, (cq s₁).hord.2.1, (cq s₁).hord.2.2.1, (cq s₁).hord.2.2.2]
            rw [heq2, heq3, heq1]
        rw [Fin.sum_univ_four] at hI1 hI2
        simp only [taggedFourPoint, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hI1 hI2
        rw [← haL, ← haR, ← hbL, ← hbR] at hI2
        nlinarith
      have hker := exists_kernel_same_slope (p := p) (cq s₁).haL_mem (cq s₁).haR_mem (cq s₁).hbL_mem (cq s₁).hbR_mem
        (cq s₁).hord.1 (cq s₁).hord.2.1 (cq s₁).hord.2.2.1 (cq s₁).hord.2.2.2 (hθ0 s₁) hθ_le (hθ1 s₂)
      have haL' : (cq s₂).aL = (cq s₁).aL := haL.symm
      have haR' : (cq s₂).aR = (cq s₁).aR := haR.symm
      have hbL' : (cq s₂).bL = (cq s₁).bL := hbL.symm
      have hbR' : (cq s₂).bR = (cq s₁).bR := hbR.symm
      exact hker.map fun K =>
        { K := K.K, K_nn := K.K_nn, K_sum := K.K_sum
          push_w := fun j => by
            have hK := K.push_w j
            have hR : (μSeq s₂).w j = (taggedFourPoint (cq s₁).aL (cq s₁).aR (cq s₁).bL (cq s₁).bR (θSeq s₂)
              (cq s₁).haL_mem (cq s₁).haR_mem (cq s₁).hbL_mem (cq s₁).hbR_mem
              (cq s₁).hord.2.1 (cq s₁).hord.2.2.1 (le_trans (cq s₁).hord.1 (cq s₁).hord.2.1)
              (le_trans (cq s₁).hord.2.2.1 (cq s₁).hord.2.2.2) (le_trans (hθ0 s₁) hθ_le) (hθ1 s₂)).w j := by
              fin_cases j <;> simp only [μSeq, taggedFourPoint, haL', haR', hbL', hbR']
            rw [hR]; exact hK
          martingale := fun i hw => by
            have hK := K.martingale i hw
            have hR : ∀ j, (μSeq s₂).x j = (taggedFourPoint (cq s₁).aL (cq s₁).aR (cq s₁).bL (cq s₁).bR (θSeq s₂)
              (cq s₁).haL_mem (cq s₁).haR_mem (cq s₁).hbL_mem (cq s₁).hbR_mem
              (cq s₁).hord.2.1 (cq s₁).hord.2.2.1 (le_trans (cq s₁).hord.1 (cq s₁).hord.2.1)
              (le_trans (cq s₁).hord.2.2.1 (cq s₁).hord.2.2.2) (le_trans (hθ0 s₁) hθ_le) (hθ1 s₂)).x j := fun j => by
              fin_cases j <;> simp only [μSeq, taggedFourPoint, haL', haR', hbL', hbR']
            change ∑ j, K.K i j * (μSeq s₂).x j = (μSeq s₁).x i
            simp_rw [hR]; exact hK }
    · -- Strictly increasing slope qSeq s₁ < qSeq s₂: by contact_set_exclusion, supports are nested!
      by_cases hdeg : (cq s₁).bL = p ∨ (cq s₁).bR = p
      · have hall_p : ∀ i : Fin 4, 0 < (μSeq s₁).w i → (μSeq s₁).x i = p := by
          intro i hw
          rcases hdeg with hL | hR
          · have haLp : (cq s₁).aL = p := by linarith [(cq s₁).hord.1, (cq s₁).hord.2.1]
            fin_cases i
            · simp [μSeq, taggedFourPoint, haLp]
            · by_cases hlt : (cq s₁).aL < (cq s₁).aR
              · exfalso
                have hw0 : (μSeq s₁).w 1 = 0 := by
                  change (1 - θSeq s₁) * twoPointWeightR p (cq s₁).aL (cq s₁).aR = 0
                  simp [twoPointWeightR, hlt, haLp]
                linarith [hw0, show (0 : ℝ) < (μSeq s₁).w 1 from hw]
              · have haRp : (cq s₁).aR = p := by linarith [(cq s₁).hord.2.2.1]
                simp [μSeq, taggedFourPoint, haRp]
            · simp [μSeq, taggedFourPoint, hL]
            · by_cases hlt : (cq s₁).bL < (cq s₁).bR
              · exfalso
                have hw0 : (μSeq s₁).w 3 = 0 := by
                  change θSeq s₁ * twoPointWeightR p (cq s₁).bL (cq s₁).bR = 0
                  simp [twoPointWeightR, hlt, hL]
                linarith [hw0, show (0 : ℝ) < (μSeq s₁).w 3 from hw]
              · have hbRp : (cq s₁).bR = p := by linarith [(cq s₁).hord.2.2.1, (cq s₁).hord.2.2.2]
                simp [μSeq, taggedFourPoint, hbRp]
          · have haRp : (cq s₁).aR = p := by linarith [(cq s₁).hord.2.2.1, (cq s₁).hord.2.2.2]
            fin_cases i
            · by_cases hlt : (cq s₁).aL < (cq s₁).aR
              · exfalso
                have hw0 : (μSeq s₁).w 0 = 0 := by
                  change (1 - θSeq s₁) * twoPointWeightL p (cq s₁).aL (cq s₁).aR = 0
                  unfold twoPointWeightL; rw [if_pos hlt, haRp, sub_self, zero_div, mul_zero]
                linarith [hw0, show (0 : ℝ) < (μSeq s₁).w 0 from hw]
              · have haLp : (cq s₁).aL = p := by linarith [(cq s₁).hord.2.1]
                simp [μSeq, taggedFourPoint, haLp]
            · simp [μSeq, taggedFourPoint, haRp]
            · by_cases hlt : (cq s₁).bL < (cq s₁).bR
              · exfalso
                have hw0 : (μSeq s₁).w 2 = 0 := by
                  change θSeq s₁ * twoPointWeightL p (cq s₁).bL (cq s₁).bR = 0
                  unfold twoPointWeightL; rw [if_pos hlt, hR, sub_self, zero_div, mul_zero]
                linarith [hw0, show (0 : ℝ) < (μSeq s₁).w 2 from hw]
              · have hbLp : (cq s₁).bL = p := by linarith [(cq s₁).hord.1, (cq s₁).hord.2.1]
                simp [μSeq, taggedFourPoint, hbLp]
            · simp [μSeq, taggedFourPoint, hR]
        refine ⟨{
          K := fun _ j => (μSeq s₂).w j
          K_nn := fun _ j => (μSeq s₂).w_nn j
          K_sum := fun _ => (μSeq s₂).w_sum
          push_w := fun j => by rw [← Finset.sum_mul, (μSeq s₁).w_sum, one_mul]
          martingale := fun i hw => by rw [(μSeq s₂).mean_eq, hall_p i hw] }⟩
      · push Not at hdeg
        have hbL_lt : (cq s₁).bL < p := lt_of_le_of_ne (le_trans (cq s₁).hord.1 (cq s₁).hord.2.1) hdeg.1
        have hp_lt_bR : p < (cq s₁).bR := lt_of_le_of_ne (le_trans (cq s₁).hord.2.2.1 (cq s₁).hord.2.2.2) (Ne.symm hdeg.2)
        -- By contact_set_exclusion, neither aL₂ nor aR₂ lies in (bL₁, bR₁)!
        have hexcl : ∀ x, (cq s₁).bL < x → x < (cq s₁).bR →
            binaryDq W (qSeq s₂) x < (cq s₂).α + (cq s₂).β * x := fun x hxL hxR =>
          contact_set_exclusion W hq_lt
            (Aq := fun z => (cq s₁).α + (cq s₁).β * z)
            (Aq' := fun z => (cq s₂).α + (cq s₂).β * z)
            (fun u v lam => by ring) (fun u v lam => by ring)
            (cq s₁).hline_ge (cq s₂).hline_ge
            (cq s₁).hbL_mem (cq s₁).hbR_mem (lt_trans hbL_lt hp_lt_bR)
            (cq s₁).hcontact.1 (cq s₁).hcontact.2.2.2 hxL hxR
        have haL2_le : (cq s₂).aL ≤ (cq s₁).bL := by
          by_contra hgt; push Not at hgt
          exact (ne_of_lt (hexcl (cq s₂).aL hgt (lt_of_le_of_lt (cq s₂).hord.2.1 hp_lt_bR))) (cq s₂).hcontact.2.1
        have hbR1_le : (cq s₁).bR ≤ (cq s₂).aR := by
          by_contra hlt; push Not at hlt
          exact (ne_of_lt (hexcl (cq s₂).aR (lt_of_lt_of_le hbL_lt (cq s₂).hord.2.2.1) hlt)) (cq s₂).hcontact.2.2.1
        exact exists_kernel_nested (cq s₁).haL_mem (cq s₁).haR_mem (cq s₁).hbL_mem (cq s₁).hbR_mem
          (cq s₂).haL_mem (cq s₂).haR_mem (cq s₂).hbL_mem (cq s₂).hbR_mem
          (cq s₂).hord.1 haL2_le (cq s₁).hord.1 (cq s₁).hord.2.1
          (cq s₁).hord.2.2.1 (cq s₁).hord.2.2.2 hbR1_le (cq s₂).hord.2.2.2
          (hθ0 s₁) (hθ1 s₁) (hθ0 s₂) (hθ1 s₂)
  let ker : ∀ (s : ℕ) (hs : s + 1 < r₀), MeanPreservingKernel (μSeq ⟨s, by omega⟩) (μSeq ⟨s + 1, hs⟩) :=
    fun s hs => Classical.choice (hker_ex s hs)
  -- Sample forward along ker to build joint distribution on (Fin r₀ → Fin 4) × Bool × (Fin 1 → Y)!
  let chainPmf : (Fin r₀ → Fin 4) → ℝ := fun u =>
    (μSeq ⟨0, hr0_pos⟩).w (u ⟨0, hr0_pos⟩) *
      ∏ s : Fin (r₀ - 1), (ker s.1 (by omega)).K (u ⟨s.1, by omega⟩) (u ⟨s.1 + 1, by omega⟩)
  -- Helper: forward marginal of chainPmf at coordinate k is (μSeq k).w, and conditional expectation of x_{r₀-1} given u_k is (μSeq k).x!
  -- Even cleaner: build joint with (u, x, y) directly and verify sum_one, margXY, markovY, markovStep, and stage marginals!
  have hmargs := markovChain_marginals hr0_pos μSeq ker
  have hchain_sum_one : ∑ u : Fin r₀ → Fin 4, chainPmf u = 1 := by
    trans ∑ i : Fin 4, ∑ u : Fin r₀ → Fin 4, if u ⟨0, hr0_pos⟩ = i then chainPmf u else 0
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_eq_single (u ⟨0, hr0_pos⟩)]
      · exact (if_pos rfl).symm
      · intro i _ hne; exact if_neg (Ne.symm hne)
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp_rw [show ∀ i, (∑ u : Fin r₀ → Fin 4, if u ⟨0, hr0_pos⟩ = i then chainPmf u else 0) = (μSeq ⟨0, hr0_pos⟩).w i from hmargs.1 ⟨0, hr0_pos⟩]
      exact (μSeq ⟨0, hr0_pos⟩).w_sum
  let lastIdx : Fin r₀ := ⟨r₀ - 1, by omega⟩
  have hchain_mean : ∑ u : Fin r₀ → Fin 4, chainPmf u * (μSeq lastIdx).x (u lastIdx) = p := by
    trans ∑ i : Fin 4, ∑ u : Fin r₀ → Fin 4, if u ⟨0, hr0_pos⟩ = i then chainPmf u * (μSeq lastIdx).x (u lastIdx) else 0
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_eq_single (u ⟨0, hr0_pos⟩)]
      · exact (if_pos rfl).symm
      · intro i _ hne; exact if_neg (Ne.symm hne)
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp_rw [show ∀ i, (∑ u : Fin r₀ → Fin 4, if u ⟨0, hr0_pos⟩ = i then chainPmf u * (μSeq lastIdx).x (u lastIdx) else 0) =
          (μSeq ⟨0, hr0_pos⟩).w i * (μSeq ⟨0, hr0_pos⟩).x i from hmargs.2 ⟨0, hr0_pos⟩]
      exact (μSeq ⟨0, hr0_pos⟩).mean_eq
  let jointC : ProbDist ((Fin r₀ → Fin 4) × Bool × (∀ _ : Fin 1, Y)) :=
    { pmf := fun t => chainPmf t.1 *
        (bernDist ((μSeq lastIdx).x (t.1 lastIdx)) ((μSeq lastIdx).x_mem _).1 ((μSeq lastIdx).x_mem _).2).pmf t.2.1 *
        (W t.2.1).pmf (t.2.2 0)
      nonneg := fun t => mul_nonneg (mul_nonneg (mul_nonneg ((μSeq _).w_nn _)
        (Finset.prod_nonneg fun s _ => (ker s.1 _).K_nn _ _)) ((bernDist _ _ _).nonneg _)) ((W _).nonneg _)
      sum_one := by
        rw [Fintype.sum_prod_type]
        trans ∑ u : Fin r₀ → Fin 4, chainPmf u
        · refine Finset.sum_congr rfl fun u _ => ?_
          rw [Fintype.sum_prod_type]
          trans ∑ x : Bool, chainPmf u *
              (bernDist ((μSeq lastIdx).x (u lastIdx)) ((μSeq lastIdx).x_mem _).1 ((μSeq lastIdx).x_mem _).2).pmf x
          · refine Finset.sum_congr rfl fun x _ => ?_
            trans (chainPmf u * (bernDist ((μSeq lastIdx).x (u lastIdx)) ((μSeq lastIdx).x_mem _).1 ((μSeq lastIdx).x_mem _).2).pmf x) *
                ∑ y : Fin 1 → Y, (W x).pmf (y 0)
            · rw [Finset.mul_sum]
            · let e1 : (Fin 1 → Y) ≃ Y :=
                { toFun := fun f => f 0, invFun := fun y _ => y
                  left_inv := fun f => funext fun i => by fin_cases i; rfl, right_inv := fun _ => rfl }
              have hW1 : ∑ y : Fin 1 → Y, (W x).pmf (y 0) = 1 := by
                rw [Fintype.sum_equiv e1 (fun y : Fin 1 → Y => (W x).pmf (y 0)) (fun y => (W x).pmf y) (fun _ => rfl), (W x).sum_one]
              rw [hW1, mul_one]
          · rw [← Finset.mul_sum, (bernDist _ _ _).sum_one, mul_one]
        · exact hchain_sum_one }
  have hmargXY : jointC.map Prod.snd = P0 := by
    apply ProbDist.ext_pmf; funext ⟨x, y⟩
    dsimp only [ProbDist.map, jointC, P0, jointOfChannel]
    rw [Fintype.sum_prod_type]; dsimp only
    have hL : (∑ u : Fin r₀ → Fin 4, ∑ xy : Bool × (Fin 1 → Y),
        if xy = (x, y) then chainPmf u *
          (bernDist ((μSeq lastIdx).x (u lastIdx)) ((μSeq lastIdx).x_mem _).1 ((μSeq lastIdx).x_mem _).2).pmf xy.1 *
          (W xy.1).pmf (xy.2 0) else 0) =
        PX.pmf x * (W x).pmf (y 0) := by
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [← Finset.sum_mul]
      congr 1; cases x
      · simp only [bernDist, Bool.false_eq_true, ↓reduceIte, PX, mul_sub, mul_one,
          Finset.sum_sub_distrib, hchain_sum_one, hchain_mean]
      · simp only [bernDist, ↓reduceIte, PX, hchain_mean]
    have hR : (∑ a : Bool × Y, if (a.1, fun _ : Fin 1 => a.2) = (x, y) then PX.pmf a.1 * (W a.1).pmf a.2 else 0) =
        PX.pmf x * (W x).pmf (y 0) := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
      · rw [Finset.sum_eq_single (y 0)]
        · have hy : (fun _ : Fin 1 => y 0) = y := funext fun i => by fin_cases i; rfl
          simp [hy]
        · intro y' _ hne; simp [show (fun _ : Fin 1 => y') ≠ y from fun h => hne (congrFun h 0)]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    convert hL.trans hR.symm
  have hmarkovY : IsMarkovChain (jointC.map (fun t => (t.1, t.2.1, t.2.2))) := by
    unfold IsMarkovChain
    have hmap : (jointC.map (fun t => (t.1, t.2.1, t.2.2))).map (fun t => (t.1, t.2.2, t.2.1)) =
        jointC.map (fun t => (t.1, t.2.2, t.2.1)) := by
      rw [InfoTheory.Bridge.map_comp_eq]; rfl
    rw [hmap]
    refine condMutualInfo_eq_zero_of_factor _
      (fun u x => chainPmf u * (bernDist ((μSeq lastIdx).x (u lastIdx)) ((μSeq lastIdx).x_mem _).1 ((μSeq lastIdx).x_mem _).2).pmf x)
      (fun x y => (W x).pmf (y 0))
      (fun u x => mul_nonneg (mul_nonneg ((μSeq _).w_nn _) (Finset.prod_nonneg fun _ _ => (ker _ _).K_nn _ _)) ((bernDist _ _ _).nonneg _))
      (fun x y => (W x).nonneg _)
      (fun u y x => by
        dsimp only [ProbDist.map, jointC]
        rw [Finset.sum_eq_single (u, x, y)]
        · simp
        · intro t _ hne; simp [show (t.1, t.2.2, t.2.1) ≠ (u, y, x) from fun h =>
            hne (Prod.ext (Prod.mk.inj h).1 (Prod.ext (Prod.mk.inj (Prod.mk.inj h).2).2 (Prod.mk.inj (Prod.mk.inj h).2).1))]
        · intro h; exact absurd (Finset.mem_univ _) h)
  have hmarkovStep : ∀ s : Fin r₀,
      IsMarkovChain (jointC.map (fun t =>
        ((fun k : {k : Fin r₀ // k.1 < s.1} => t.1 k.1),
         t.1 s,
         ((fun k : {k : Fin r₀ // s.1 < k.1} => t.1 k.1), t.2.1)))) := by
    intro s
    unfold IsMarkovChain
    rw [InfoTheory.Bridge.map_comp_eq]
    let d := r₀ - 1 - s.1
    -- Factor P(u_{< s}, (u_{> s}, x), u_s) = f(u_{< s}, u_s) * g(u_s, (u_{> s}, x))!
    let mkU : (∀ k : {k : Fin r₀ // k.1 < s.1}, Fin 4) → Fin 4 → (∀ k : {k : Fin r₀ // s.1 < k.1}, Fin 4) → (Fin r₀ → Fin 4) :=
      fun uL us uR j =>
        if h1 : j.1 < s.1 then uL ⟨j, h1⟩
        else if h2 : s.1 < j.1 then uR ⟨j, h2⟩
        else us
    let fL : (∀ k : {k : Fin r₀ // k.1 < s.1}, Fin 4) → Fin 4 → ℝ := fun uL us =>
      if h0 : 0 < s.1 then
        (μSeq ⟨0, hr0_pos⟩).w (uL ⟨⟨0, hr0_pos⟩, h0⟩) *
          ∏ j : Fin s.1, (ker j.1 (by omega)).K
            (uL ⟨⟨j.1, by omega⟩, j.2⟩)
            (if hj : j.1 + 1 < s.1 then uL ⟨⟨j.1 + 1, by omega⟩, hj⟩ else us)
      else (μSeq ⟨0, hr0_pos⟩).w us
    let gR : Fin 4 → ((∀ k : {k : Fin r₀ // s.1 < k.1}, Fin 4) × Bool) → ℝ := fun us p =>
      (∏ j : Fin d, (ker (s.1 + j.1) (by omega)).K
        (if hj : j.1 = 0 then us else p.1 ⟨⟨s.1 + j.1, by have := j.isLt; omega⟩, by dsimp only; omega⟩)
        (p.1 ⟨⟨s.1 + j.1 + 1, by have := j.isLt; omega⟩, by dsimp only; omega⟩)) *
      (bernDist ((μSeq lastIdx).x (if hs : s.1 < lastIdx.1 then p.1 ⟨lastIdx, hs⟩ else us))
        ((μSeq lastIdx).x_mem _).1 ((μSeq lastIdx).x_mem _).2).pmf p.2
    refine condMutualInfo_eq_zero_of_factor _ fL gR
      (fun uL us => by
        dsimp only [fL]
        split_ifs
        · exact mul_nonneg ((μSeq _).w_nn _) (Finset.prod_nonneg fun _ _ => (ker _ _).K_nn _ _)
        · exact (μSeq _).w_nn _)
      (fun us p => mul_nonneg (Finset.prod_nonneg fun _ _ => (ker _ _).K_nn _ _) ((bernDist _ _ _).nonneg _))
      (fun uL p us => by
        dsimp only [ProbDist.map, jointC, Function.comp_apply]
        rw [Fintype.sum_prod_type, Finset.sum_eq_single (mkU uL us p.1)]
        · rw [Fintype.sum_prod_type, Finset.sum_eq_single p.2]
          · have hcond : ((fun k : {k : Fin r₀ // k.1 < s.1} => mkU uL us p.1 k.1),
                ((fun k : {k : Fin r₀ // s.1 < k.1} => mkU uL us p.1 k.1), p.2),
                mkU uL us p.1 s) = (uL, p, us) := by
              refine Prod.ext (funext fun ⟨k, hk⟩ => by dsimp only [mkU]; rw [dif_pos hk])
                (Prod.ext (Prod.ext (funext fun ⟨k, hk⟩ => by dsimp only [mkU]; rw [dif_neg (by omega), dif_pos hk]) rfl)
                  (by dsimp only [mkU]; rw [dif_neg (by omega), dif_neg (by omega)]))
            simp only [hcond, ↓reduceIte]
            trans (chainPmf (mkU uL us p.1) *
                (bernDist ((μSeq lastIdx).x (mkU uL us p.1 lastIdx)) ((μSeq lastIdx).x_mem _).1 ((μSeq lastIdx).x_mem _).2).pmf p.2) *
                ∑ y : Fin 1 → Y, (W p.2).pmf (y 0)
            · rw [Finset.mul_sum]
            · let e1 : (Fin 1 → Y) ≃ Y :=
                { toFun := fun f => f 0, invFun := fun y _ => y
                  left_inv := fun f => funext fun i => by fin_cases i; rfl, right_inv := fun _ => rfl }
              have hW1 : ∑ y : Fin 1 → Y, (W p.2).pmf (y 0) = 1 := by
                rw [Fintype.sum_equiv e1 (fun y : Fin 1 → Y => (W p.2).pmf (y 0)) (fun y => (W p.2).pmf y) (fun _ => rfl), (W p.2).sum_one]
              rw [hW1, mul_one]
              -- Factor chainPmf (mkU uL us p.1) * bernDist = fL uL us * gR us p
              have hlast_eq : mkU uL us p.1 lastIdx = if hs : s.1 < lastIdx.1 then p.1 ⟨lastIdx, hs⟩ else us := by
                dsimp only [mkU]
                by_cases hs : s.1 < lastIdx.1
                · rw [dif_neg (by omega), dif_pos hs]
                · have heq : lastIdx.1 = s.1 := by dsimp only [lastIdx] at hs ⊢; have := s.isLt; omega
                  rw [dif_neg (by omega), dif_neg (by omega)]
              rw [hlast_eq]; dsimp only [gR]; rw [← mul_assoc]; congr 1
              dsimp only [chainPmf, fL]
              let eP : Fin (r₀ - 1) ≃ Fin s.1 ⊕ Fin d :=
                { toFun := fun j => if h : j.1 < s.1 then Sum.inl ⟨j.1, h⟩ else Sum.inr ⟨j.1 - s.1, by have := j.isLt; omega⟩
                  invFun := fun x => match x with
                    | Sum.inl j => ⟨j.1, by omega⟩
                    | Sum.inr j => ⟨s.1 + j.1, by omega⟩
                  left_inv := fun j => by
                    by_cases h : j.1 < s.1
                    · simp [h]
                    · simp only [h, ↓reduceDIte]; ext; dsimp only; omega
                  right_inv := fun x => by cases x with
                    | inl j => simp [j.2]
                    | inr j =>
                      dsimp only
                      have h : ¬(s.1 + j.1 < s.1) := by omega
                      rw [dif_neg h]
                      exact congrArg Sum.inr (Fin.ext (Nat.add_sub_cancel_left s.1 j.1)) }
              rw [Fintype.prod_equiv eP
                (fun j : Fin (r₀ - 1) => (ker j.1 (by omega)).K (mkU uL us p.1 ⟨j.1, by omega⟩) (mkU uL us p.1 ⟨j.1 + 1, by omega⟩))
                (fun x => match x with
                | Sum.inl j => (ker j.1 (by omega)).K (mkU uL us p.1 ⟨j.1, by omega⟩) (mkU uL us p.1 ⟨j.1 + 1, by omega⟩)
                | Sum.inr j => (ker (s.1 + j.1) (by omega)).K (mkU uL us p.1 ⟨s.1 + j.1, by omega⟩) (mkU uL us p.1 ⟨s.1 + j.1 + 1, by omega⟩))
                (fun j => by
                  dsimp only [eP, Equiv.coe_fn_mk]
                  by_cases h : j.1 < s.1
                  · rw [dif_pos h]
                  · rw [dif_neg h]; dsimp only
                    have hker_congr : ∀ {a b : ℕ} (ha : a + 1 < r₀) (hb : b + 1 < r₀) (hab : a = b) {x₁ x₂ y₁ y₂ : Fin 4},
                        x₁ = x₂ → y₁ = y₂ → (ker a ha).K x₁ y₁ = (ker b hb).K x₂ y₂ := by
                      rintro a _ ha hb rfl x₁ _ y₁ _ rfl rfl; rfl
                    exact hker_congr _ _ (by omega)
                      (congrArg (mkU uL us p.1) (by ext; dsimp only; omega))
                      (congrArg (mkU uL us p.1) (by ext; dsimp only; omega)))]
              rw [Fintype.prod_sum_type, ← mul_assoc]
              congr 1
              · by_cases h0 : 0 < s.1
                · rw [dif_pos h0]; congr 1
                  · dsimp only [mkU]; rw [dif_pos h0]
                  · refine Finset.prod_congr rfl fun j _ => ?_
                    refine congrArg₂ (ker j.1 (by omega)).K ?_ ?_
                    · dsimp only [mkU]; rw [dif_pos j.2]
                    · dsimp only [mkU]
                      by_cases hj : j.1 + 1 < s.1
                      · rw [dif_pos hj, dif_pos hj]
                      · rw [dif_neg hj, dif_neg (by omega), dif_neg hj]
                · rw [dif_neg h0]
                  have hs0 : s.1 = 0 := by omega
                  have hprod1 : ∏ j : Fin s.1, (ker j.1 (by omega)).K (mkU uL us p.1 ⟨j.1, by omega⟩) (mkU uL us p.1 ⟨j.1 + 1, by omega⟩) = 1 :=
                    Finset.prod_eq_one fun j _ => absurd j.2 (by omega)
                  rw [hprod1, mul_one]; dsimp only [mkU]; rw [dif_neg (by omega), dif_neg (by omega)]
              · refine Finset.prod_congr rfl fun j _ => ?_
                refine congrArg₂ (ker (s.1 + j.1) (by omega)).K ?_ ?_
                · dsimp only [mkU]
                  by_cases hj : j.1 = 0
                  · rw [dif_pos hj, dif_neg (by omega), dif_neg (by omega)]
                  · rw [dif_neg hj, dif_neg (by omega), dif_pos (by omega)]
                · dsimp only [mkU]; rw [dif_neg (by omega), dif_pos (by omega)]
          · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by
              simp only [ite_eq_right_iff]; intro h
              exact absurd (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).1).2 hne
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro u' _ hne; exact Finset.sum_eq_zero fun _ _ => by
            simp only [ite_eq_right_iff]
            intro h
            have heq : u' = mkU uL us p.1 := funext fun j => by
              dsimp only [mkU]
              by_cases h1 : j.1 < s.1
              · rw [dif_pos h1]; exact congrFun (Prod.mk.inj h).1 ⟨j, h1⟩
              · rw [dif_neg h1]
                by_cases h2 : s.1 < j.1
                · rw [dif_pos h2]; exact congrFun (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).1).1 ⟨j, h2⟩
                · rw [dif_neg h2]; have hjs : j = s := by ext; omega
                  rw [hjs]; exact (Prod.mk.inj (Prod.mk.inj h).2).2
            exact absurd heq hne
        · intro h; exact absurd (Finset.mem_univ _) h)
  let C : NestedChain P0 r₀ :=
    { U := fun _ => Fin 4
      instFin := fun _ => inferInstance
      joint := jointC
      margXY := hmargXY
      markovY := hmarkovY
      markovStep := hmarkovStep }
  refine ⟨C, fun _ => by simp [C], fun k => ?_⟩
  by_cases hk0 : k.1 = 0
  · have hkeq : k = 0 := by ext; exact hk0
    subst hkeq; rw [hσ0, hℓ0]
    let eU : C.stageType 0 ≃ Unit := Equiv.cast (by unfold NestedChain.stageType; simp)
    have hmi0 : ∀ {β : Type} [Fintype β] (g : (Bool × (∀ _ : Fin 1, Y)) → β),
        mutualInfo (C.joint.map (fun t => (C.stageVal 0 t, g t.2))) = 0 := fun g => by
      rw [mutualInfo_comm', mutualInfo_eq_shannon_sub_cond']
      have hsw : (C.joint.map (fun t => (C.stageVal 0 t, g t.2))).map Prod.swap =
          C.joint.map (fun t => (g t.2, C.stageVal 0 t)) := by rw [InfoTheory.Bridge.map_comp_eq]; rfl
      rw [hsw]
      have hce := condEntropy_map_prodCongr (C.joint.map (fun t => (g t.2, C.stageVal 0 t))) (Equiv.refl _) eU
      rw [InfoTheory.Bridge.map_comp_eq, condEntropy_unit] at hce
      rw [← hce, fst_eq_map, fst_eq_map]
      simp only [InfoTheory.Bridge.map_comp_eq, Function.comp_def, Equiv.refl_apply, sub_self]
    exact ⟨hmi0 Prod.fst, hmi0 (fun xy => xy.2 0)⟩
  · by_cases hkL : k.1 = r₀ + 1
    · have hkeq : k = Fin.last (r₀ + 1) := by ext; exact hkL
      subst hkeq; rw [hσL, hℓL]
      let eX : C.stageType (Fin.last (r₀ + 1)) ≃ Bool := Equiv.cast (by unfold NestedChain.stageType; simp [Fin.last])
      have hmi : ∀ {β : Type} [Fintype β] (g : (Bool × (∀ _ : Fin 1, Y)) → β),
          mutualInfo (C.joint.map (fun t => (C.stageVal (Fin.last (r₀ + 1)) t, g t.2))) =
          mutualInfo (P0.map (fun xy => (xy.1, g xy))) := fun g => by
        have h1 : C.joint.map (fun t => (C.stageVal (Fin.last (r₀ + 1)) t, g t.2)) =
            (P0.map (fun xy => (xy.1, g xy))).map (fun p => (eX.symm p.1, p.2)) := by
          trans ((C.joint.map Prod.snd).map (fun xy => (xy.1, g xy))).map (fun p => (eX.symm p.1, p.2))
          · rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]; congr 1; funext t
            dsimp only [Function.comp_apply]
            refine Prod.ext ?_ rfl
            have : eX (C.stageVal (Fin.last (r₀ + 1)) t) = t.2.1 := by
              dsimp only [eX, NestedChain.stageVal, Fin.last]
              simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
                show ¬(r₀ + 1 ≤ r₀) by omega, Equiv.cast_apply, eq_mpr_eq_cast]
              dsimp only [id]
              exact eq_of_heq (((cast_heq _ _).trans (cast_heq _ _)).trans (cast_heq _ _))
            rw [← this, eX.symm_apply_apply]
          · rw [C.margXY]
        rw [h1, mutualInfo_comm', mutualInfo_eq_shannon_sub_cond',
          mutualInfo_comm', mutualInfo_eq_shannon_sub_cond']
        have hsw : ((P0.map (fun xy => (xy.1, g xy))).map (fun p => (eX.symm p.1, p.2))).map Prod.swap =
            ((P0.map (fun xy => (xy.1, g xy))).map Prod.swap).map (fun p => (p.1, eX.symm p.2)) := by
          rw [InfoTheory.Bridge.map_comp_eq]; symm; rw [InfoTheory.Bridge.map_comp_eq]; rfl
        have hce := condEntropy_map_prodCongr ((P0.map (fun xy => (xy.1, g xy))).map Prod.swap) (Equiv.refl _) eX.symm
        dsimp only [Equiv.refl_apply] at hce
        rw [hsw, hce]
        congr 1; rw [fst_eq_map, fst_eq_map]; simp only [InfoTheory.Bridge.map_comp_eq, Function.comp_def]
      rw [hmi Prod.fst, hmi (fun xy => xy.2 0)]
      constructor
      · have hm : P0.map (fun xy => (xy.1, xy.1)) = PX.map (fun x => (x, x)) := by
          dsimp only [P0]; rw [InfoTheory.Bridge.map_comp_eq]
          trans ((jointOfChannel PX W).map Prod.fst).map (fun x => (x, x))
          · rw [InfoTheory.Bridge.map_comp_eq]; rfl
          · rw [← fst_eq_map, jointOfChannel_fst]
        rw [hm, mutualInfo_eq_shannon_sub_cond', condEntropy_self_eq_zero, sub_zero]
        rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]; exact congrArg shannonEntropy (map_id_eq PX)
      · have hm : P0.map (fun xy => (xy.1, xy.2 0)) = jointOfChannel PX W := by
          dsimp only [P0]; rw [InfoTheory.Bridge.map_comp_eq]
          apply ProbDist.ext_pmf; funext xy; dsimp only [ProbDist.map]
          rw [Finset.sum_eq_single xy]
          · simp
          · intro a _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hm]
    · -- Interior stage 1 ≤ k ≤ r₀: let s : Fin r₀ := ⟨k.1 - 1, ...⟩, so k = idx s!
      let s : Fin r₀ := ⟨k.1 - 1, by omega⟩
      have hkeq : k = idx s := by ext; dsimp [idx, s]; omega
      rw [hkeq]
      obtain ⟨Qs, _, hQ_true, hQ_false, hIXs, hIYs⟩ := fourPointLaw_to_channel hp0 hp1 W (μSeq s)
      let eU : C.stageType (idx s) ≃ Fin 4 := Equiv.cast (by unfold NestedChain.stageType C idx; simp)
      have hU_marg : C.joint.map (fun t => (eU (C.stageVal (idx s) t), t.2.1, t.2.2 0)) =
          coupleAux (jointOfChannel PX W) Qs := by
        have hval : ∀ t : (Fin r₀ → Fin 4) × Bool × (Fin 1 → Y), eU (C.stageVal (idx s) t) = t.1 s := fun t => by
          dsimp only [eU, NestedChain.stageVal, C, idx]
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
            show s.1 + 1 ≤ r₀ by omega, Nat.add_sub_cancel, Equiv.cast_apply, eq_mpr_eq_cast, Fin.eta]
          dsimp only [id]
          exact eq_of_heq (((cast_heq _ _).trans (cast_heq _ _)).trans (cast_heq _ _))
        apply ProbDist.ext_pmf; funext ⟨i, x, y⟩
        dsimp only [ProbDist.map]
        simp_rw [hval]
        dsimp only [C, jointC, coupleAux, jointOfChannel]
        rw [Fintype.sum_prod_type]
        have hL : (∑ u : Fin r₀ → Fin 4, ∑ xy : Bool × (Fin 1 → Y),
            if (u s, xy.1, xy.2 0) = (i, x, y) then
              chainPmf u *
              (bernDist ((μSeq lastIdx).x (u lastIdx)) ((μSeq lastIdx).x_mem _).1 ((μSeq lastIdx).x_mem _).2).pmf xy.1 *
              (W xy.1).pmf (xy.2 0)
            else 0) =
            (μSeq s).w i * (bernDist ((μSeq s).x i) ((μSeq s).x_mem i).1 ((μSeq s).x_mem i).2).pmf x * (W x).pmf y := by
          trans ∑ u : Fin r₀ → Fin 4, if u s = i then
              chainPmf u *
              (bernDist ((μSeq lastIdx).x (u lastIdx)) ((μSeq lastIdx).x_mem _).1 ((μSeq lastIdx).x_mem _).2).pmf x *
              (W x).pmf y
            else 0
          · refine Finset.sum_congr rfl fun u _ => ?_
            rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
            · let e1 : (Fin 1 → Y) ≃ Y :=
                { toFun := fun f => f 0, invFun := fun y' _ => y'
                  left_inv := fun f => funext fun j => by fin_cases j; rfl, right_inv := fun _ => rfl }
              dsimp only
              rw [Fintype.sum_equiv e1
                (fun y' : Fin 1 → Y => if (u s, x, y' 0) = (i, x, y) then
                  chainPmf u * (bernDist ((μSeq lastIdx).x (u lastIdx)) ((μSeq lastIdx).x_mem _).1 ((μSeq lastIdx).x_mem _).2).pmf x * (W x).pmf (y' 0) else 0)
                (fun y' => if (u s, x, y') = (i, x, y) then
                  chainPmf u * (bernDist ((μSeq lastIdx).x (u lastIdx)) ((μSeq lastIdx).x_mem _).1 ((μSeq lastIdx).x_mem _).2).pmf x * (W x).pmf y' else 0)
                (fun _ => rfl), Finset.sum_eq_single y]
              · by_cases h : u s = i <;> simp [h]
              · intro y' _ hne; simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · trans (∑ u : Fin r₀ → Fin 4, if u s = i then
                chainPmf u * (bernDist ((μSeq lastIdx).x (u lastIdx)) ((μSeq lastIdx).x_mem _).1 ((μSeq lastIdx).x_mem _).2).pmf x
              else 0) * (W x).pmf y
            · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
            · congr 1
              cases x
              · simp only [bernDist, Bool.false_eq_true, ↓reduceIte, mul_sub, mul_one]
                trans (∑ u : Fin r₀ → Fin 4, if u s = i then chainPmf u else 0) -
                  (∑ u : Fin r₀ → Fin 4, if u s = i then chainPmf u * (μSeq lastIdx).x (u lastIdx) else 0)
                · rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
                · rw [hmargs.1 s i, hmargs.2 s i]
              · simp only [bernDist, ↓reduceIte]; exact hmargs.2 s i
        have hR : PX.pmf x * (Qs x).pmf i =
            (μSeq s).w i * (bernDist ((μSeq s).x i) ((μSeq s).x_mem i).1 ((μSeq s).x_mem i).2).pmf x := by
          have hJ_ix : ((coupleAux (jointOfChannel PX W) Qs).map (fun t => (t.1, t.2.1))).pmf (i, x) =
              PX.pmf x * (Qs x).pmf i := by
            dsimp only [ProbDist.map, coupleAux, jointOfChannel]
            rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
            · rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
              · simp only [↓reduceIte, ← Finset.sum_mul, ← Finset.mul_sum, (W x).sum_one, mul_one]
              · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro i' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [← hJ_ix]; cases x
          · simp only [bernDist, Bool.false_eq_true, ↓reduceIte]; exact hQ_false i
          · simp only [bernDist, ↓reduceIte]; exact hQ_true i
        rw [hL, ← hR]; ring
      have hmi_eq : ∀ {β : Type} [Fintype β] (g : Bool × Y → β),
          mutualInfo (C.joint.map (fun t => (C.stageVal (idx s) t, g (t.2.1, t.2.2 0)))) =
          mutualInfo ((coupleAux (jointOfChannel PX W) Qs).map (fun t => (t.1, g t.2))) := fun g => by
        have h1 : (coupleAux (jointOfChannel PX W) Qs).map (fun t => (t.1, g t.2)) =
            (C.joint.map (fun t => (C.stageVal (idx s) t, g (t.2.1, t.2.2 0)))).map (fun q => (eU q.1, q.2)) := by
          rw [← hU_marg, InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]; rfl
        rw [h1, mutualInfo_comm', mutualInfo_eq_shannon_sub_cond',
          mutualInfo_comm', mutualInfo_eq_shannon_sub_cond']
        have hsw : ((C.joint.map (fun t => (C.stageVal (idx s) t, g (t.2.1, t.2.2 0)))).map (fun q => (eU q.1, q.2))).map Prod.swap =
            ((C.joint.map (fun t => (C.stageVal (idx s) t, g (t.2.1, t.2.2 0)))).map Prod.swap).map (fun q => (q.1, eU q.2)) := by
          rw [InfoTheory.Bridge.map_comp_eq]; symm; rw [InfoTheory.Bridge.map_comp_eq]; rfl
        have hce := condEntropy_map_prodCongr
          ((C.joint.map (fun t => (C.stageVal (idx s) t, g (t.2.1, t.2.2 0)))).map Prod.swap) (Equiv.refl _) eU
        dsimp only [Equiv.refl_apply] at hce
        rw [hsw, hce]
        congr 1; rw [fst_eq_map, fst_eq_map]; simp only [InfoTheory.Bridge.map_comp_eq, Function.comp_def]
      rw [hmi_eq Prod.fst, hmi_eq Prod.snd, hIXs, hIYs]
      exact ⟨hμ_IX s, hμ_IY s⟩

end InfoTheory.PaperProofs.FourSourceEntropyBinning

