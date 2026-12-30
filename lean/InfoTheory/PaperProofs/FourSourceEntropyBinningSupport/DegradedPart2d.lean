import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.FullyDegradedCollapse

/-! # Exact support and output projection of the fully degraded four-source -/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Problems.FourSourceEntropyCharacterization

noncomputable section

namespace InfoTheory.PaperProofs.FourSourceEntropyBinning

/-! ### 4. Theorem 5(a): Main Fully Degraded Characterization -/

private theorem fullyDegraded_chain_dominates {X : Type} {Y : Fin 3 → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin 3, Y j)))
    (D12 : Channel (Y 0) (Y 1)) (D23 : Channel (Y 1) (Y 2))
    (h12 : sourceChannel P 1 = compChannel (sourceChannel P 0) D12)
    (h23 : sourceChannel P 2 = compChannel (sourceChannel P 1) D23)
    (v : Fin 4 → ℝ) (hv : v ∈ kSourceRegion P) (j l : Fin 3) (hjl : j ≤ l) :
    v l.succ - sourceHYGivenX P l ≤ v j.succ - sourceHYGivenX P j := by
  have h13 := fullyDegraded_channel13 P D12 D23 h12 h23
  fin_cases j <;> fin_cases l
  all_goals first
    | exact le_rfl
    | exact degraded_dominates P (j₁ := 0) (j₂ := 1) D12 h12 v hv
    | exact degraded_dominates P (j₁ := 0) (j₂ := 2) (compChannel D12 D23) h13 v hv
    | exact degraded_dominates P (j₁ := 1) (j₂ := 2) D23 h23 v hv
    | simp only [Fin.le_iff_val_le_val] at hjl
      omega

private theorem separator_middle {X : Type} {Y : Fin 3 → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin 3, Y j)))
    (h12 : LessNoisy (sourceChannel P 0) (sourceChannel P 1))
    (h23 : LessNoisy (sourceChannel P 1) (sourceChannel P 2))
    (w : Fin 4 → ℝ) (h1 : 0 ≤ w 1) (h3 : w 3 ≤ 0) :
    (∀ j : Fin 3, w j.succ < 0 → LessNoisy (sourceChannel P 1) (sourceChannel P j)) ∧
      (∀ j : Fin 3, 0 < w j.succ → LessNoisy (sourceChannel P j) (sourceChannel P 1)) := by
  constructor
  · intro j hj
    fin_cases j
    · exact ((not_lt_of_ge h1) (show w 1 < 0 from hj)).elim
    · exact fun _ _ _ _ => le_rfl
    · exact h23
  · intro j hj
    fin_cases j
    · exact h12
    · exact fun _ _ _ _ => le_rfl
    · exact ((not_lt_of_ge h3) (show 0 < w 3 from hj)).elim

private theorem separator_first {X : Type} {Y : Fin 3 → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin 3, Y j)))
    (h12 : LessNoisy (sourceChannel P 0) (sourceChannel P 1))
    (h13 : LessNoisy (sourceChannel P 0) (sourceChannel P 2))
    (w : Fin 4 → ℝ) (h2 : w 2 ≤ 0) (h3 : w 3 ≤ 0) :
    (∀ j : Fin 3, w j.succ < 0 → LessNoisy (sourceChannel P 0) (sourceChannel P j)) ∧
      (∀ j : Fin 3, 0 < w j.succ → LessNoisy (sourceChannel P j) (sourceChannel P 0)) := by
  constructor
  · intro j _
    fin_cases j
    · exact fun _ _ _ _ => le_rfl
    · exact h12
    · exact h13
  · intro j hj
    fin_cases j
    · exact fun _ _ _ _ => le_rfl
    · exact ((not_lt_of_ge h2) (show 0 < w 2 from hj)).elim
    · exact ((not_lt_of_ge h3) (show 0 < w 3 from hj)).elim

private lemma all_output_nonpos (w : Fin 4 → ℝ)
    (h1 : w 1 ≤ 0) (h2 : w 2 ≤ 0) (h3 : w 3 ≤ 0) :
    ∀ j : Fin 3, w j.succ ≤ 0 := by
  intro j
  fin_cases j
  · exact h1
  · exact h2
  · exact h3

set_option maxHeartbeats 1500000 in
/-- **Theorem 5(a) (`fully_degraded_exact`)**:
    For a physically degraded 4-source `X - Y₁ - Y₂ - Y₃`:
    1. Every `w : Fin 4 → ℝ` with `w 0 ≤ 0` has `kSourceSupport P w` attained in `RmBounded P 1 (|X| + 1)`.
    2. Every `w : Fin 4 → ℝ` has `kSourceSupport P w` attained in `RmBounded P 2 ((|X| + 1)^2)`.
    3. `kSourceRegion P = convexHull ℝ (RmBounded P 2 ((|X| + 1)^2))` and `kSourceRegion P = convexHull ℝ (Rm P 2)`. -/
theorem fully_degraded_exact {X : Type} {Y : Fin 3 → Type}
    [Fintype X] [DecidableEq X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin 3, Y j)))
    (D12 : Channel (Y 0) (Y 1)) (D23 : Channel (Y 1) (Y 2))
    (hdeg12 : sourceChannel P 1 = compChannel (sourceChannel P 0) D12)
    (hdeg23 : sourceChannel P 2 = compChannel (sourceChannel P 1) D23) :
    (∀ w : Fin 4 → ℝ, w 0 ≤ 0 → ∃ v ∈ RmBounded P 1 (Fintype.card X + 1), dot w v = kSourceSupport P w) ∧
    (∀ w : Fin 4 → ℝ, ∃ v ∈ RmBounded P 2 ((Fintype.card X + 1) ^ 2), dot w v = kSourceSupport P w) ∧
    kSourceRegion P = convexHull ℝ (RmBounded P 2 ((Fintype.card X + 1) ^ 2)) ∧
    kSourceRegion P = convexHull ℝ (Rm P 2) := by
  classical
  have hB1 : 1 ≤ (Fintype.card X + 1) ^ 2 := Nat.succ_le_of_lt (pow_pos (Nat.succ_pos _) _)
  have hN_le : Fintype.card X + 1 ≤ (Fintype.card X + 1) ^ 2 := by nlinarith
  have hln12 : LessNoisy (sourceChannel P 0) (sourceChannel P 1) := degraded_eq_implies_lessNoisy _ _ D12 hdeg12
  have hln23 : LessNoisy (sourceChannel P 1) (sourceChannel P 2) := degraded_eq_implies_lessNoisy _ _ D23 hdeg23
  have hln13 : LessNoisy (sourceChannel P 0) (sourceChannel P 2) := fun PX U _ Q => (hln23 PX U Q).trans (hln12 PX U Q)
  have hSep (w : Fin 4 → ℝ) (h0 : 0 ≤ w 0) {Z : Type} [Fintype Z] (WZ : Channel X Z)
      (hNeg : ∀ j : Fin 3, w j.succ < 0 → LessNoisy WZ (sourceChannel P j))
      (hPos : ∀ j : Fin 3, 0 < w j.succ → LessNoisy (sourceChannel P j) WZ) :
      ∃ v ∈ RmBounded P 1 (Fintype.card X + 1), dot w v = kSourceSupport P w := by
    obtain ⟨_, U, hU, Q, hcard, hQ⟩ :=
      lessNoisy_separator_exact P w WZ (fun hn => ((not_lt_of_ge h0) hn).elim) hNeg hPos
    letI : Fintype U := hU
    haveI : Nonempty U := probDist_nonempty (Q (Classical.choice (probDist_nonempty P.fst)))
    exact ⟨_, singleAuxPoint_mem_RmBounded1 P Q hcard, hQ⟩
  have hConst (w : Fin 4 → ℝ) (h0 : 0 ≤ w 0)
      (hp : ∀ j : Fin 3, 0 ≤ w j.succ) :
      ∃ v ∈ RmBounded P 1 (Fintype.card X + 1), dot w v = kSourceSupport P w := by
    have hEmpty : Finset.univ.filter (fun j : Fin 3 => w j.succ < 0) = ∅ :=
      Finset.filter_eq_empty_iff.mpr (fun j _ => not_lt_of_ge (hp j))
    have hVal := kSourceSupport_large_pos_w0 P w (by rw [hEmpty, Finset.sum_empty]; exact h0)
    refine ⟨Fin.cases (sourceHX P) (fun j => sourceHY P j),
      RmBounded_mono_stages P (by omega) (by omega) (const_encoder_mem_RmBounded P _), ?_⟩
    rw [hVal, dot, Fin.sum_univ_succ]
    rfl
  have hw0_zero_R1 (w : Fin 4 → ℝ) (h0 : w 0 = 0) :
      ∃ v ∈ RmBounded P 1 (Fintype.card X + 1), dot w v = kSourceSupport P w := by
    have h0' : 0 ≤ w 0 := by rw [h0]
    by_cases h1 : 0 ≤ w 1 <;> by_cases h2 : 0 ≤ w 2 <;> by_cases h3 : 0 ≤ w 3
    · refine hConst w h0' (fun j => ?_)
      fin_cases j
      · exact h1
      · exact h2
      · exact h3
    · obtain ⟨hNeg, hPos⟩ := separator_middle P hln12 hln23 w h1 (le_of_not_ge h3)
      exact hSep w h0' (sourceChannel P 1) hNeg hPos
    · have hw : w = ![0, w 1, -(-w 2), w 3] := by
        funext i
        refine Fin.cases h0 (fun j => ?_) i
        fin_cases j
        · rfl
        · change w 2 = -(-w 2)
          simp
        · rfl
      rw [hw]
      exact fully_degraded_orthant_pmp P D12 D23 hdeg12 hdeg23 0 (w 1) (-w 2) (w 3)
        le_rfl h1 (by linarith) h3
    · obtain ⟨hNeg, hPos⟩ := separator_first P hln12 hln13 w (le_of_not_ge h2) (le_of_not_ge h3)
      exact hSep w h0' (sourceChannel P 0) hNeg hPos
    · exact partially_degraded_classII_prime P D23 hdeg23 w (le_of_not_ge h1) h2 h3 (Or.inl (by linarith))
    · have hw : w = ![0, -(-w 1), w 2, -(-w 3)] := by
        funext i
        refine Fin.cases h0 (fun j => ?_) i
        fin_cases j
        · change w 1 = -(-w 1)
          simp
        · rfl
        · change w 3 = -(-w 3)
          simp
      rw [hw]
      exact fully_degraded_w0_zero_mpm P hln12 hln23 (-w 1) (w 2) (-w 3)
        (by linarith) h2 (by linarith)
    · have hw : w = ![0, -(-w 1), -(-w 2), w 3] := by
        funext i
        refine Fin.cases h0 (fun j => ?_) i
        fin_cases j
        · change w 1 = -(-w 1)
          simp
        · change w 2 = -(-w 2)
          simp
        · rfl
      rw [hw]
      exact fully_degraded_w0_zero_mmp P D12 D23 hdeg12 hdeg23 (-w 1) (-w 2) (w 3)
        (by linarith) (by linarith) h3
    · have hn := all_output_nonpos w (le_of_not_ge h1) (le_of_not_ge h2) (le_of_not_ge h3)
      exact hSep w h0' (detChannel (id : X → X))
        (fun j _ => identityChannel_lessNoisy (sourceChannel P j))
        (fun j hj => ((not_lt_of_ge (hn j)) hj).elim)
  have hw0_nonpos_R1 : ∀ w : Fin 4 → ℝ, w 0 ≤ 0 →
      ∃ v ∈ RmBounded P 1 (Fintype.card X + 1), dot w v = kSourceSupport P w := by
    intro w hw0
    let u : Fin 3 → ℝ := fun j => w j.succ
    let a := -w 0
    have hw : w = Fin.cases (-a) u := by
      funext i
      exact Fin.cases (by simp [a]) (fun _ => rfl) i
    rw [hw]
    by_cases hZero : w 0 = 0
    · have ha : -a = 0 := by simp [a, hZero]
      rw [ha]
      exact hw0_zero_R1 (Fin.cases 0 u) rfl
    have ha : 0 < a := by dsimp only [a]; linarith [lt_of_le_of_ne hw0 hZero]
    let positive := Finset.univ.filter fun j => 0 < u j
    by_cases hp : positive.Nonempty
    · let j := positive.min' hp
      have hj : 0 < u j := (Finset.mem_filter.mp (Finset.min'_mem positive hp)).2
      have hdom (v : Fin 4 → ℝ) (hv : v ∈ kSourceRegion P) (l : Fin 3) (hl : 0 < u l) :
          v l.succ - sourceHYGivenX P l ≤ v j.succ - sourceHYGivenX P j :=
        fullyDegraded_chain_dominates P D12 D23 hdeg12 hdeg23 v hv j l
          (Finset.min'_le positive l (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl⟩))
      obtain ⟨v, hv, hScore⟩ := hw0_zero_R1 (Fin.cases 0 (u - Pi.single j a)) rfl
      exact RmBounded_neg_w0_dominating P ha u j hj hdom hv hScore
    · have hEmpty : positive = ∅ := Finset.not_nonempty_iff_eq_empty.mp hp
      have hVal := kSourceSupport_neg_w0_large_a0 P ha u (by
        change ∑ j ∈ positive, u j ≤ a
        rw [hEmpty, Finset.sum_empty]
        exact ha.le)
      refine ⟨Fin.cases 0 (fun j => sourceHYGivenX P j),
        RmBounded_mono_stages P (by omega) (by omega) (zero_encoder_mem_RmBounded P _), ?_⟩
      rw [hVal, dot, Fin.sum_univ_succ]
      simp
  -- Step 3: All 16 orthants attain kSourceSupport in RmBounded P 2 ((|X| + 1)^2)!
  have hall_R2 : ∀ w : Fin 4 → ℝ, ∃ v ∈ RmBounded P 2 ((Fintype.card X + 1) ^ 2), dot w v = kSourceSupport P w := by
    intro w
    by_cases hw0 : w 0 ≤ 0
    · obtain ⟨v, hv1, hatt⟩ := hw0_nonpos_R1 w hw0
      exact ⟨v, RmBounded_mono_stages P (by omega) hB1 (RmBounded_mono_cap P hN_le hv1), hatt⟩
    push Not at hw0 -- w 0 > 0
    by_cases h1 : 0 ≤ w 1 <;> by_cases h2 : 0 ≤ w 2 <;> by_cases h3 : 0 ≤ w 3
    · have hp (j : Fin 3) : 0 ≤ w j.succ := by
        fin_cases j
        · exact h1
        · exact h2
        · exact h3
      obtain ⟨v, hv, hScore⟩ := hConst w hw0.le hp
      exact ⟨v, RmBounded_mono_stages P (by omega) hB1 (RmBounded_mono_cap P hN_le hv), hScore⟩
    · obtain ⟨hNeg, hPos⟩ := separator_middle P hln12 hln23 w h1 (le_of_not_ge h3)
      obtain ⟨v, hv, hScore⟩ := hSep w hw0.le (sourceChannel P 1) hNeg hPos
      exact ⟨v, RmBounded_mono_stages P (by omega) hB1 (RmBounded_mono_cap P hN_le hv), hScore⟩
    · -- (+, -, +): fully_degraded_orthant_pmp!
      push Not at h2
      have hweq : w = ![w 0, w 1, -(-w 2), w 3] := by funext i; fin_cases i <;> simp
      rw [hweq]
      obtain ⟨v, hv1, hatt⟩ := fully_degraded_orthant_pmp P D12 D23 hdeg12 hdeg23 (w 0) (w 1) (-w 2) (w 3) hw0.le h1 (by linarith) h3
      exact ⟨v, RmBounded_mono_stages P (by omega) hB1 (RmBounded_mono_cap P hN_le hv1), hatt⟩
    · obtain ⟨hNeg, hPos⟩ := separator_first P hln12 hln13 w (le_of_not_ge h2) (le_of_not_ge h3)
      obtain ⟨v, hv, hScore⟩ := hSep w hw0.le (sourceChannel P 0) hNeg hPos
      exact ⟨v, RmBounded_mono_stages P (by omega) hB1 (RmBounded_mono_cap P hN_le hv), hScore⟩
    · -- (-, +, +): Class II'!
      push Not at h1
      obtain ⟨v, hv1, hatt⟩ := partially_degraded_classII_prime P D23 hdeg23 w h1.le h2 h3 (Or.inl (by linarith))
      exact ⟨v, RmBounded_mono_stages P (by omega) hB1 (RmBounded_mono_cap P hN_le hv1), hatt⟩
    · -- (-, +, -): Class I'!
      push Not at h1 h3
      exact partially_degraded_classI_prime P hln23 w h1.le h2 h3.le
    · -- (-, -, +): relabeled Class I via σ = ![2, 0, 1]!
      push Not at h1 h2
      let σ : Fin 3 ≃ Fin 3 :=
        { toFun := ![2, 0, 1], invFun := ![1, 2, 0],
          left_inv := fun j => by fin_cases j <;> rfl, right_inv := fun j => by fin_cases j <;> rfl }
      let P' := relabelOutputs P σ
      have hdeg' : sourceChannel P' 2 = compChannel (sourceChannel P' 1) D12 := by
        rw [relabelOutputs_sourceChannel, relabelOutputs_sourceChannel]; exact hdeg12
      obtain ⟨v', hv', hatt'⟩ := partially_degraded_classI P' D12 hdeg' (relabelVec σ w)
        (by change 0 ≤ w 3; exact h3)
        (by change w 1 ≤ 0; exact h1.le) (by change w 2 ≤ 0; exact h2.le)
      refine ⟨relabelVec σ.symm v', relabelOutputs_RmBounded P σ hv', ?_⟩
      rw [← dot_relabelVec σ w v', hatt', relabelOutputs_kSourceSupport]
    · have hn := all_output_nonpos w (le_of_not_ge h1) (le_of_not_ge h2) (le_of_not_ge h3)
      obtain ⟨v, hv, hScore⟩ := hSep w hw0.le (detChannel (id : X → X))
        (fun j _ => identityChannel_lessNoisy (sourceChannel P j))
        (fun j hj => ((not_lt_of_ge (hn j)) hj).elim)
      exact ⟨v, RmBounded_mono_stages P (by omega) hB1 (RmBounded_mono_cap P hN_le hv), hScore⟩
  -- Step 4: Hahn–Banach separation on compact convex K := convexHull ℝ (RmBounded P 2 ((|X| + 1)^2))!
  have hK_eq : kSourceRegion P = convexHull ℝ (RmBounded P 2 ((Fintype.card X + 1) ^ 2)) := by
    let K := convexHull ℝ (RmBounded P 2 ((Fintype.card X + 1) ^ 2))
    have hK_sub : K ⊆ kSourceRegion P := by
      refine convexHull_min (fun v hv => ?_) (kSourceRegion_convex P)
      rcases hv with ⟨C, c, _, hfeas, rfl⟩; exact Rm_subset_kSourceRegion P 2 ⟨C, c, hfeas, rfl⟩
    have hK_cmp : IsCompact K := convexHull_RmBounded_isCompact P 2 ((Fintype.card X + 1) ^ 2) hB1
    have hK_closed : IsClosed K := hK_cmp.isClosed
    have hK_conv : Convex ℝ K := convex_convexHull ℝ _
    refine Set.Subset.antisymm (fun x hx => ?_) hK_sub
    by_contra hxK
    obtain ⟨f, u, hfu, hfx⟩ := geometric_hahn_banach_closed_point hK_conv hK_closed hxK
    let w : Fin 4 → ℝ := fun i => f (Pi.single i 1)
    have hf_eq : ∀ v : Fin 4 → ℝ, f v = dot w v := fun v => by
      have hv : v = ∑ i : Fin 4, v i • Pi.single i (1 : ℝ) := by
        funext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv]
      rw [map_sum]; unfold dot; refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul]; ring
    obtain ⟨v, hv_mem, hv_att⟩ := hall_R2 w
    have hvK : v ∈ K := subset_convexHull ℝ _ hv_mem
    have h1 : dot w v < u := by rw [← hf_eq v]; exact hfu v hvK
    have h2 : u < dot w x := by rw [← hf_eq x]; exact hfx
    have h3 : dot w x ≤ kSourceSupport P w := dot_le_kSourceSupport P w hx
    linarith
  have hRm2_eq : kSourceRegion P = convexHull ℝ (Rm P 2) := by
    refine Set.Subset.antisymm ?_ (convexHull_min (Rm_subset_kSourceRegion P 2) (kSourceRegion_convex P))
    rw [hK_eq]
    exact convexHull_mono fun v ⟨C, c, _, hfeas, hEq⟩ => ⟨C, c, hfeas, hEq⟩
  exact ⟨hw0_nonpos_R1, hall_R2, hK_eq, hRm2_eq⟩

/-- On a fully degraded source, projecting away the input entropy makes one
binning stage sufficient for the entire output region. -/
theorem fully_degraded_output_region {X : Type} {Y : Fin 3 → Type}
    [Fintype X] [DecidableEq X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin 3, Y j)))
    (D12 : Channel (Y 0) (Y 1)) (D23 : Channel (Y 1) (Y 2))
    (hdeg12 : sourceChannel P 1 = compChannel (sourceChannel P 0) D12)
    (hdeg23 : sourceChannel P 2 = compChannel (sourceChannel P 1) D23) :
    kSourceOutRegion P =
      convexHull ℝ ((fun v : Fin 4 → ℝ => fun j : Fin 3 => v j.succ) '' Rm P 1) := by
  classical
  let project : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun v j => v j.succ
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let B := RmBounded P 1 (Fintype.card X + 1)
  let K := project '' convexHull ℝ B
  have hproject : Continuous project := continuous_pi fun j => continuous_apply j.succ
  have hK_compact : IsCompact K :=
    (convexHull_RmBounded_isCompact P 1 (Fintype.card X + 1) (by omega)).image hproject
  have hK_convex : Convex ℝ K := (convex_convexHull ℝ B).linear_image project
  have hB_sub : B ⊆ Rm P 1 := by
    rintro _ ⟨C, c, _, hcost, rfl⟩
    exact ⟨C, c, hcost, rfl⟩
  change project '' kSourceRegion P = convexHull ℝ (project '' Rm P 1)
  rw [← project.image_convexHull]
  apply Set.Subset.antisymm
  · rintro y ⟨x, hx, rfl⟩
    have hxK : project x ∈ K := by
      by_contra hxK
      obtain ⟨f, t, hf, hxt⟩ :=
        geometric_hahn_banach_closed_point hK_convex hK_compact.isClosed hxK
      let wOut : Fin 3 → ℝ := fun j => f (Pi.single j 1)
      let w : Fin 4 → ℝ := Fin.cases 0 wOut
      have hf_dot (v : Fin 4 → ℝ) : f (project v) = dot w v := by
        have hv : project v = ∑ j : Fin 3, (v j.succ) • Pi.single j (1 : ℝ) := by
          funext j
          simp [project, Finset.sum_apply, Pi.single_apply]
        rw [hv, map_sum, dot, Fin.sum_univ_succ (fun i : Fin 4 => w i * v i)]
        simp only [w, Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add, map_smul, smul_eq_mul]
        change (∑ j : Fin 3, v j.succ * wOut j) = ∑ j : Fin 3, wOut j * v j.succ
        exact Finset.sum_congr rfl fun j _ => mul_comm (v j.succ) (wOut j)
      obtain ⟨u, hu, hatt⟩ := (fully_degraded_exact P D12 D23 hdeg12 hdeg23).1 w (by simp [w])
      have huK : project u ∈ K := ⟨u, subset_convexHull ℝ B hu, rfl⟩
      have hbound := dot_le_kSourceSupport P w hx
      rw [← hf_dot] at hbound
      rw [← hf_dot] at hatt
      have hut := hf _ huK
      linarith only [hbound, hatt, hut, hxt]
    exact Set.image_mono (convexHull_mono hB_sub) hxK
  · exact Set.image_mono (convexHull_min (Rm_subset_kSourceRegion P 1) (kSourceRegion_convex P))

private def cycleOutputs : Fin 3 ≃ Fin 3 where
  toFun := ![2, 0, 1]
  invFun := ![1, 2, 0]
  left_inv := fun j => by fin_cases j <;> rfl
  right_inv := fun j => by fin_cases j <;> rfl

/-- Explicit envelope in every output sign pattern for nonnegative input weight. -/
noncomputable def fullyDegradedEnvelopeNonneg {X : Type} {Y : Fin 3 → Type}
    [Fintype X] [DecidableEq X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin 3, Y j))) (w : Fin 4 → ℝ) : ℝ := by
  classical
  let single := concaveEnvelope (linearEntropyObj P w) P.fst
  exact
    if 0 ≤ w 1 then
      if 0 ≤ w 2 then
        if 0 ≤ w 3 then w 0 * sourceHX P + ∑ j : Fin 3, w j.succ * sourceHY P j
        else single
      else if 0 ≤ w 3 then fullyDegradedPmpEnvelope P (w 0) (w 1) (-w 2) (w 3)
      else single
    else if 0 ≤ w 2 then
      if 0 ≤ w 3 then classIIPrimeEnvelope P w else classIPrimeEnvelope P w
    else if 0 ≤ w 3 then classIEnvelope (relabelOutputs P cycleOutputs) (relabelVec cycleOutputs w)
    else single

theorem fully_degraded_envelope_nonneg {X : Type} {Y : Fin 3 → Type}
    [Fintype X] [DecidableEq X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin 3, Y j)))
    (D12 : Channel (Y 0) (Y 1)) (D23 : Channel (Y 1) (Y 2))
    (h12 : sourceChannel P 1 = compChannel (sourceChannel P 0) D12)
    (h23 : sourceChannel P 2 = compChannel (sourceChannel P 1) D23)
    (w : Fin 4 → ℝ) (h0 : 0 ≤ w 0) :
    kSourceSupport P w = fullyDegradedEnvelopeNonneg P w := by
  classical
  have ln12 := degraded_eq_implies_lessNoisy _ _ D12 h12
  have ln23 := degraded_eq_implies_lessNoisy _ _ D23 h23
  have ln13 : LessNoisy (sourceChannel P 0) (sourceChannel P 2) :=
    fun PX U _ Q => (ln23 PX U Q).trans (ln12 PX U Q)
  have idLn (j : Fin 3) : LessNoisy (detChannel (id : X → X)) (sourceChannel P j) :=
    identityChannel_lessNoisy (sourceChannel P j)
  have hSep {Z : Type} [Fintype Z] (Zc : Channel X Z)
      (hn : ∀ j : Fin 3, w j.succ < 0 → LessNoisy Zc (sourceChannel P j))
      (hp : ∀ j : Fin 3, 0 < w j.succ → LessNoisy (sourceChannel P j) Zc) :
      kSourceSupport P w = concaveEnvelope (linearEntropyObj P w) P.fst := by
    exact (lessNoisy_separator_envelope_exact P w Zc
      (fun hn0 => (not_lt_of_ge h0 hn0).elim) hn hp).1
  unfold fullyDegradedEnvelopeNonneg
  by_cases h1 : 0 ≤ w 1 <;> by_cases h2 : 0 ≤ w 2 <;> by_cases h3 : 0 ≤ w 3
  · simp only [if_pos h1, if_pos h2, if_pos h3]
    refine kSourceSupport_large_pos_w0 P w ?_
    have hf : Finset.univ.filter (fun j : Fin 3 => w j.succ < 0) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_lt]
      fin_cases j <;> assumption
    rwa [hf, Finset.sum_empty]
  · simp only [if_pos h1, if_pos h2, if_neg h3]
    obtain ⟨hNeg, hPos⟩ := separator_middle P ln12 ln23 w h1 (le_of_not_ge h3)
    exact hSep (sourceChannel P 1) hNeg hPos
  · simp only [if_pos h1, if_neg h2, if_pos h3]
    have hw : ![w 0, w 1, -(-w 2), w 3] = w := by funext i; fin_cases i <;> simp
    have h := (fully_degraded_orthant_pmp_envelope P D12 D23 h12 h23
      (w 0) (w 1) (-w 2) (w 3) h0 h1 (by linarith) h3).1
    rwa [hw] at h
  · simp only [if_pos h1, if_neg h2, if_neg h3]
    obtain ⟨hNeg, hPos⟩ := separator_first P ln12 ln13 w (le_of_not_ge h2) (le_of_not_ge h3)
    exact hSep (sourceChannel P 0) hNeg hPos
  · simp only [if_neg h1, if_pos h2, if_pos h3]
    exact (partially_degraded_classII_prime_envelope P D23 h23 w (by linarith) h2 h3
      (Or.inl (by linarith))).1
  · simp only [if_neg h1, if_pos h2, if_neg h3]
    exact (partially_degraded_classI_prime_envelope P ln23 w (by linarith) h2 (by linarith)).1
  · simp only [if_neg h1, if_neg h2, if_pos h3]
    let P' := relabelOutputs P cycleOutputs
    have h' : sourceChannel P' 2 = compChannel (sourceChannel P' 1) D12 := by
      rw [relabelOutputs_sourceChannel, relabelOutputs_sourceChannel]
      exact h12
    have h := (partially_degraded_classI_envelope P' D12 h' (relabelVec cycleOutputs w)
      (by change 0 ≤ w 3; exact h3)
      (by change w 1 ≤ 0; exact le_of_not_ge h1)
      (by change w 2 ≤ 0; exact le_of_not_ge h2)).1
    rw [relabelOutputs_kSourceSupport] at h
    exact h
  · simp only [if_neg h1, if_neg h2, if_neg h3]
    have hn := all_output_nonpos w (le_of_not_ge h1) (le_of_not_ge h2) (le_of_not_ge h3)
    exact hSep (detChannel (id : X → X)) (fun j _ => idLn j)
      (fun j hj => ((not_lt_of_ge (hn j)) hj).elim)

/-- All signed weights, using the dominant positive output for negative input weight. -/
noncomputable def fullyDegradedEnvelope {X : Type} {Y : Fin 3 → Type}
    [Fintype X] [DecidableEq X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin 3, Y j))) (w : Fin 4 → ℝ) : ℝ := by
  classical
  let u := fun j : Fin 3 => w j.succ
  let positive := Finset.univ.filter fun j => 0 < u j
  exact if 0 ≤ w 0 then fullyDegradedEnvelopeNonneg P w
    else if h : positive.Nonempty then
      let j := positive.min' h
      let a := -w 0
      a * sourceHYGivenX P j + fullyDegradedEnvelopeNonneg P (Fin.cases 0 (u - Pi.single j a))
    else ∑ j, u j * sourceHYGivenX P j

/-- The explicit single or nested envelope evaluates the support throughout the fully degraded chain. -/
theorem fully_degraded_envelope_exact {X : Type} {Y : Fin 3 → Type}
    [Fintype X] [DecidableEq X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin 3, Y j)))
    (D12 : Channel (Y 0) (Y 1)) (D23 : Channel (Y 1) (Y 2))
    (h12 : sourceChannel P 1 = compChannel (sourceChannel P 0) D12)
    (h23 : sourceChannel P 2 = compChannel (sourceChannel P 1) D23)
    (w : Fin 4 → ℝ) :
    kSourceSupport P w = fullyDegradedEnvelope P w := by
  classical
  by_cases h0 : 0 ≤ w 0
  · simpa [fullyDegradedEnvelope, h0] using fully_degraded_envelope_nonneg P D12 D23 h12 h23 w h0
  let u := fun j : Fin 3 => w j.succ
  let positive := Finset.univ.filter fun j => 0 < u j
  let a := -w 0
  have ha : 0 < a := by dsimp [a]; linarith
  have hw : w = Fin.cases (-a) u := by
    funext i
    refine Fin.cases (by simp [a]) (fun j => rfl) i
  by_cases hp : positive.Nonempty
  · let j := positive.min' hp
    have hj : 0 < u j := (Finset.mem_filter.mp (Finset.min'_mem positive hp)).2
    have hdom (v : Fin 4 → ℝ) (hv : v ∈ kSourceRegion P) (l : Fin 3) (hl : 0 < u l) :
        v l.succ - sourceHYGivenX P l ≤ v j.succ - sourceHYGivenX P j :=
      fullyDegraded_chain_dominates P D12 D23 h12 h23 v hv j l
        (Finset.min'_le positive l (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl⟩))
    have hVal := kSourceSupport_neg_w0_dominating P ha u j hj hdom
    let w' : Fin 4 → ℝ := Fin.cases 0 (u - Pi.single j a)
    have hOut := fully_degraded_envelope_nonneg P D12 D23 h12 h23 w' (by simp [w'])
    calc
      kSourceSupport P w = a * sourceHYGivenX P j + kSourceSupport P w' := by rw [hw]; exact hVal
      _ = fullyDegradedEnvelope P w := by
        rw [hOut]
        simp [fullyDegradedEnvelope, h0, hp, u, a, positive, j, w']
  · have hEmpty : positive = ∅ := Finset.not_nonempty_iff_eq_empty.mp hp
    have hVal := kSourceSupport_neg_w0_large_a0 P ha u
      (by change ∑ j ∈ positive, u j ≤ a; rw [hEmpty, Finset.sum_empty]; exact ha.le)
    calc
      kSourceSupport P w = ∑ j, u j * sourceHYGivenX P j := by rw [hw]; exact hVal
      _ = fullyDegradedEnvelope P w := by simp [fullyDegradedEnvelope, h0, hp, u, positive]


/-- Theorem 5(a): full region equality, explicit support formula, and the one-stage output region. -/
theorem fully_degraded_support_exact {X : Type} {Y : Fin 3 → Type}
    [Fintype X] [DecidableEq X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin 3, Y j)))
    (D12 : Channel (Y 0) (Y 1)) (D23 : Channel (Y 1) (Y 2))
    (h12 : sourceChannel P 1 = compChannel (sourceChannel P 0) D12)
    (h23 : sourceChannel P 2 = compChannel (sourceChannel P 1) D23) :
    kSourceRegion P = convexHull ℝ (Rm P 2) ∧
    (∀ w : Fin 4 → ℝ, kSourceSupport P w = fullyDegradedEnvelope P w) ∧
    (∀ w : Fin 4 → ℝ, w 0 ≤ 0 → IsGreatest (dot w '' Rm P 1) (kSourceSupport P w)) ∧
    kSourceOutRegion P = convexHull ℝ ((fun v : Fin 4 → ℝ => fun j : Fin 3 => v j.succ) '' Rm P 1) := by
  obtain ⟨h1, _, _, h2⟩ := fully_degraded_exact P D12 D23 h12 h23
  exact ⟨h2, fully_degraded_envelope_exact P D12 D23 h12 h23,
    fun w hw => Rm_support_isGreatest_of_attained P w (h1 w hw),
    fully_degraded_output_region P D12 D23 h12 h23⟩

open Lean in
run_cmd do
  for result in #[``fully_degraded_orthant_pmp_envelope, ``fully_degraded_w0_zero_mpm,
      ``fully_degraded_w0_zero_mmp, ``fully_degraded_exact, ``fully_degraded_output_region,
      ``fully_degraded_envelope_nonneg, ``fully_degraded_envelope_exact, ``fully_degraded_support_exact] do
    let axioms ← collectAxioms result
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {result}: {axioms}"

end InfoTheory.PaperProofs.FourSourceEntropyBinning
