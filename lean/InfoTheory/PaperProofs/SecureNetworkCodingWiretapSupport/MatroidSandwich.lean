import InfoTheory.PaperProofs.SecureNetworkCodingWiretapSupport.MatroidDAG
import InfoTheory.PaperProofs.SecureNetworkCodingWiretapSupport.PenalizedFormulaAchievability

/-!
# Theorem 2: Single-Pad Two-Tap Matroid Sandwich

Formalizes Theorem 2 (`thm:matroid`) of *Secure Network Coding for General Wiretap Collections*:
For every loopless matroid `M = ([a], ρ)` of rank `r = M.totalRank ≥ 1` with
`d = dist_∞(ρ, K_a)`, `k = |P_dep(M)|`, and `L = r + 1`, the simple unit-capacity wiretap DAG
`matroidDAG M` (with two disjoint source-edge taps of size `L`) satisfies:
  `d / (14 * a) ≤ L - C_s^w(G_M) ≤ L - C_s^p(G_M) ≤ (r + 1 + 2k) * d / (1 + d)`.
In particular, `C_s^w(G_M) = L ↔ C_s^p(G_M) = L ↔ M.IsAlmostEntropic`.
-/

open scoped BigOperators
open Filter Topology Finset

namespace InfoTheory.PaperProofs.SecureNetworkCodingWiretap

open InfoTheory InfoTheory.Bridge InfoTheory.Known

private lemma ms_probDist_map_comp {β γ δ : Type} [Fintype β] [Fintype γ] [Fintype δ]
    (Q : ProbDist β) (g₁ : β → γ) (g₂ : γ → δ) : (Q.map g₁).map g₂ = Q.map (g₂ ∘ g₁) := by
  classical
  apply probDist_ext; intro d; simp only [ProbDist.map]
  have hp : ∀ c, (if g₂ c = d then ∑ b, if g₁ b = c then Q.pmf b else 0 else 0) =
      ∑ b, if g₂ c = d ∧ g₁ b = c then Q.pmf b else 0 := fun c => by by_cases h : g₂ c = d <;> simp [h]
  simp_rw [hp]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single (g₁ b)]
  · simp
  · intro c _ hc; rw [if_neg (fun h => hc h.2.symm)]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma ms_mem_inEdges_head {G : WiretapDAG} {v : Fin G.numV} {e : Fin G.numE}
    (he : e ∈ G.inEdges v) : G.head e = v := by
  unfold WiretapDAG.inEdges at he
  exact (Finset.mem_filter.mp he).2

/-! ### 1. Projection of Almost-Entropic Vectors and Attainment of `distToKm` -/

/-- Projecting an almost-entropic vector on `Fin m` along an injection `f : Fin a → Fin m`
yields an almost-entropic vector on `Fin a`. -/
lemma almostEntropic_comp_inj {a m : ℕ} {h : Finset (Fin m) → ℝ}
    (hh : InAlmostEntropicCone m h) (f : Fin a → Fin m) (hf : Function.Injective f) :
    InAlmostEntropicCone a (fun S => h (S.image f)) := by
  intro ε hε
  obtain ⟨h', ⟨k, P, hP⟩, hdist⟩ := hh ε hε
  let P' : ProbDist (Fin a → Fin k) := P.map (fun x i => x (f i))
  refine ⟨subsetEntropyVec P', ⟨k, P', fun _ => rfl⟩, fun S => ?_⟩
  have hS_eq : subsetEntropyVec P' S = h' (S.image f) := by
    rw [hP (S.image f)]
    unfold subsetEntropyVec
    let eS : ({ i : Fin m // i ∈ S.image f } → Fin k) ≃ ({ i : Fin a // i ∈ S } → Fin k) :=
      { toFun := fun g i => g ⟨f i.1, Finset.mem_image_of_mem f i.2⟩
        invFun := fun g ⟨j, hj⟩ =>
          g ⟨(Finset.mem_image.mp hj).choose, (Finset.mem_image.mp hj).choose_spec.1⟩
        left_inv := fun g => by
          funext ⟨j, hj⟩
          have hspec := (Finset.mem_image.mp hj).choose_spec.2
          exact congrArg g (Subtype.ext hspec)
        right_inv := fun g => by
          funext ⟨i, hi⟩
          have hspec := (Finset.mem_image.mp (Finset.mem_image_of_mem f hi)).choose_spec.2
          exact congrArg g (Subtype.ext (hf hspec)) }
    have hmap : (P.map (fun x (j : S.image f) => x j.1)).map eS = P'.map (fun x (i : S) => x i.1) := by
      dsimp only [P']
      rw [ms_probDist_map_comp, ms_probDist_map_comp]
      rfl
    rw [← hmap, shannonEntropy_map_equiv]
  rw [hS_eq]
  exact hdist (S.image f)

/-- `distToKm` is nonnegative and attained by some `u ∈ K_a`. -/
lemma FiniteMatroid.exists_nearest_in_Km {a : ℕ} (M : FiniteMatroid a) :
    0 ≤ M.distToKm ∧ ∃ u : Finset (Fin a) → ℝ, InAlmostEntropicCone a u ∧ supDist M.rankReal u = M.distToKm := by
  have h0_mem : InAlmostEntropicCone a (fun _ => 0) :=
    fun ε hε => ⟨fun _ => 0, zero_isEntropic a, fun _ => by simpa using hε⟩
  set R0 : ℝ := supDist M.rankReal (fun _ => 0)
  have hR0_nn : 0 ≤ R0 := supDist_nonneg _ _
  have hbdd_below : BddBelow { r : ℝ | ∃ u ∈ { h | InAlmostEntropicCone a h }, r = supDist M.rankReal u } :=
    ⟨0, by rintro _ ⟨u, _, rfl⟩; exact supDist_nonneg _ _⟩
  have hne_set : { r : ℝ | ∃ u ∈ { h | InAlmostEntropicCone a h }, r = supDist M.rankReal u }.Nonempty :=
    ⟨R0, fun _ => 0, h0_mem, rfl⟩
  have hd_nn : 0 ≤ M.distToKm := by
    unfold FiniteMatroid.distToKm distInf
    exact le_csInf hne_set (by rintro _ ⟨u, _, rfl⟩; exact supDist_nonneg _ _)
  -- Restrict to compact slice KmSlice a (M.totalRank + R0)
  have hB_nn : 0 ≤ (M.totalRank : ℝ) + R0 := by positivity
  have hcomp := isCompact_KmSlice a hB_nn
  have h0_slice : (fun _ : Finset (Fin a) => (0 : ℝ)) ∈ KmSlice a ((M.totalRank : ℝ) + R0) :=
    ⟨h0_mem, hB_nn⟩
  have hcont : ContinuousOn (fun u : Finset (Fin a) → ℝ => supDist M.rankReal u)
      (KmSlice a ((M.totalRank : ℝ) + R0)) := by
    rw [Metric.continuousOn_iff]
    intro u _ ε hε
    refine ⟨ε, hε, fun v _ hdist => ?_⟩
    rw [Real.dist_eq]
    have hsup : supDist u v < ε := by
      unfold supDist; rw [Finset.sup'_lt_iff]; intro A _
      have hA := dist_le_pi_dist u v A; rw [Real.dist_eq, dist_comm] at hA; linarith
    have h1 := supDist_triangle M.rankReal v u
    have h2 := supDist_triangle M.rankReal u v
    rw [supDist_comm v u] at h1
    rw [abs_lt]; constructor <;> linarith
  obtain ⟨uStar, huStar_slice, huStar_min⟩ := hcomp.exists_isMinOn ⟨_, h0_slice⟩ hcont
  refine ⟨hd_nn, uStar, huStar_slice.1, le_antisymm ?_ ?_⟩
  · unfold FiniteMatroid.distToKm distInf
    refine le_csInf hne_set ?_
    rintro _ ⟨u, hu, rfl⟩
    by_cases hle : supDist M.rankReal u ≤ R0
    · have hu_slice : u ∈ KmSlice a ((M.totalRank : ℝ) + R0) := by
        refine ⟨hu, ?_⟩
        have h1 := abs_sub_le_supDist M.rankReal u Finset.univ
        have h2 := (abs_le.mp (le_trans h1 hle)).1
        unfold FiniteMatroid.rankReal at h2
        unfold FiniteMatroid.totalRank
        linarith
      exact huStar_min hu_slice
    · have h1 : supDist M.rankReal uStar ≤ R0 := huStar_min h0_slice
      linarith
  · unfold FiniteMatroid.distToKm distInf
    exact csInf_le hbdd_below ⟨uStar, huStar_slice.1, rfl⟩

lemma FiniteMatroid.distToKm_eq_zero_iff {a : ℕ} (M : FiniteMatroid a) :
    M.distToKm = 0 ↔ M.IsAlmostEntropic := by
  obtain ⟨_, u, huK, hu_eq⟩ := M.exists_nearest_in_Km
  constructor
  · intro h0
    have hEq : M.rankReal = u := by
      funext S
      have h1 := abs_sub_le_supDist M.rankReal u S
      rw [hu_eq, h0] at h1
      linarith [abs_nonneg (M.rankReal S - u S), abs_eq_zero.mp (le_antisymm h1 (abs_nonneg _))]
    rw [FiniteMatroid.IsAlmostEntropic, hEq]; exact huK
  · intro hK
    have hle : M.distToKm ≤ supDist M.rankReal M.rankReal := by
      unfold FiniteMatroid.distToKm distInf
      refine csInf_le ⟨0, by rintro _ ⟨v, _, rfl⟩; exact supDist_nonneg _ _⟩ ⟨M.rankReal, hK, rfl⟩
    have h0 : supDist M.rankReal M.rankReal = 0 := by
      unfold supDist; simp
    linarith [M.exists_nearest_in_Km.1]

/-! ### 2. Limiting Almost-Entropic Vector of a Weakly Achievable Rate -/

/-- Any weakly achievable rate `R` on a wiretap DAG `G` induces a limiting almost-entropic
vector `hStar ∈ K_{1 + |E|}` with `hStar {0} = R`, `hStar {e.succ} ≤ 1`, zero relay/sink
conditional entropies, and zero tap mutual informations `miSetFn hStar {0} (edgeImg Z) = 0`. -/
lemma exists_limit_entropy_of_weaklyAchievable (G : WiretapDAG) {R : ℝ}
    (hR : WeaklyAchievable G R) :
    ∃ hStar : Finset (Fin (G.numE + 1)) → ℝ,
      InAlmostEntropicCone (G.numE + 1) hStar ∧
      hStar {0} = R ∧
      (∀ e : Fin G.numE, hStar {e.succ} ≤ 1) ∧
      (∀ e : Fin G.numE, G.tail e ≠ G.source →
        condSetFn hStar {e.succ} (edgeImg (G.inEdges (G.tail e))) = 0) ∧
      (∀ t ∈ G.sinks, condSetFn hStar {0} (edgeImg (G.inEdges t)) = 0) ∧
      (∀ Z ∈ G.wiretaps, miSetFn hStar {0} (edgeImg Z) = 0) := by
  obtain ⟨hR0, n, hn, c, herr, hleak⟩ := hR
  have hR_le_E : R ≤ (G.numE : ℝ) := weaklyAchievable_le_numE G ⟨hR0, n, hn, c, herr, hleak⟩
  let α (j : ℕ) : Fin (G.numE + 1) → Type := fun i =>
    Fin.cases (Fin (2 ^ Nat.ceil ((n j : ℝ) * R))) (fun _ => Fin (n j) → Bool) i
  letI (j : ℕ) : ∀ i, Fintype (α j i) := fun i => by refine Fin.cases ?_ ?_ i <;> infer_instance
  haveI (j : ℕ) : ∀ i, Nonempty (α j i) := fun i => by
    refine Fin.cases ?_ ?_ i
    · exact ⟨⟨0, Nat.pow_pos (by norm_num)⟩⟩
    · intro _; exact ⟨fun _ => false⟩
  let toVec (j : ℕ) : Fin (2 ^ Nat.ceil ((n j : ℝ) * R)) × Fin (c j).numRand →
      (∀ i : Fin (G.numE + 1), α j i) :=
    fun p i => Fin.cases p.1 (fun e => (c j).evalEdge p.1 p.2 e) i
  let Hraw (j : ℕ) : Finset (Fin (G.numE + 1)) → ℝ :=
    subsetEntropy ((c j).inputDist.map (toVec j))
  let hseq (j : ℕ) : Finset (Fin (G.numE + 1)) → ℝ :=
    fun S => if n j = 0 then 0 else Hraw j S / (n j : ℝ)
  have hhseq_mem : ∀ j, hseq j ∈ KmSlice (G.numE + 1) (2 * (G.numE : ℝ) + 1) := by
    intro j
    by_cases hnj : n j = 0
    · refine ⟨?_, by simp [hseq, hnj]; positivity⟩
      have : hseq j = fun _ => 0 := funext fun S => by simp [hseq, hnj]
      rw [this]; exact fun ε hε => ⟨fun _ => 0, zero_isEntropic _, fun _ => by simpa using hε⟩
    · have hnj_pos : 0 < n j := Nat.pos_of_ne_zero hnj
      have hnjR : (0 : ℝ) < (n j : ℝ) := Nat.cast_pos.mpr hnj_pos
      have hent : IsEntropicVector (G.numE + 1) (Hraw j) := wiretapCode_entropy_isEntropic (c j)
      have hKm : InAlmostEntropicCone (G.numE + 1) (hseq j) := by
        have heq : hseq j = fun S => ((n j : ℝ)⁻¹) * Hraw j S := by
          funext S; simp [hseq, hnj, div_eq_mul_inv, mul_comm]
        rw [heq]
        exact almostEntropic_smul (fun ε hε => ⟨Hraw j, hent, fun _ => by simpa using hε⟩) (by positivity)
      refine ⟨hKm, ?_⟩
      have hp := entropic_isPolymatroid hent
      have hsubadd : ∀ S : Finset (Fin (G.numE + 1)), Hraw j S ≤ ∑ i ∈ S, Hraw j {i} := by
        intro S
        induction S using Finset.induction with
        | empty => simp [hp.1]
        | insert a s ha ih =>
          rw [Finset.sum_insert ha]
          have hsm := hp.2.2 {a} s
          have hu : ({a} : Finset (Fin (G.numE + 1))) ∪ s = insert a s := Finset.singleton_union _ _
          have hi : ({a} : Finset (Fin (G.numE + 1))) ∩ s = ∅ := by
            ext x; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
            rintro rfl; exact ha
          rw [hu, hi, hp.1, add_zero] at hsm; linarith
      have hcard_bound : ∀ i : Fin (G.numE + 1), Hraw j {i} ≤ log2 (Fintype.card (α j i) : ℝ) := by
        intro i; unfold Hraw subsetEntropy
        have hle := shannonEntropy_le_log2_card (((c j).inputDist.map (toVec j)).map (fun x (k : ({i} : Finset _)) => x k.1))
        have hc : Fintype.card ((k : ({i} : Finset (Fin (G.numE + 1)))) → α j k.1) = Fintype.card (α j i) := by
          let e1 : ((k : ({i} : Finset (Fin (G.numE + 1)))) → α j k.1) ≃ α j i :=
            { toFun := fun f => f ⟨i, by simp⟩
              invFun := fun v ⟨k, hk⟩ => by have : k = i := Finset.mem_singleton.mp hk; subst this; exact v
              left_inv := fun f => by funext ⟨k, hk⟩; have : k = i := Finset.mem_singleton.mp hk; subst this; rfl
              right_inv := fun _ => rfl }
          exact Fintype.card_congr e1
        rwa [hc] at hle
      have h0_le : Hraw j {0} ≤ (n j : ℝ) * R + 1 := by
        have h1 := hcard_bound 0
        have hc : Fintype.card (α j 0) = 2 ^ Nat.ceil ((n j : ℝ) * R) := by
          change Fintype.card (Fin (2 ^ Nat.ceil ((n j : ℝ) * R))) = _; exact Fintype.card_fin _
        rw [hc] at h1
        have hlog : log2 ((2 ^ Nat.ceil ((n j : ℝ) * R) : ℕ) : ℝ) = (Nat.ceil ((n j : ℝ) * R) : ℝ) := by
          unfold log2; push_cast; rw [Real.log_pow]
          have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'; field_simp
        rw [hlog] at h1; linarith [(Nat.ceil_lt_add_one (mul_nonneg hnjR.le hR0)).le]
      have he_le : ∀ e : Fin G.numE, Hraw j {e.succ} ≤ (n j : ℝ) := by
        intro e; have h1 := hcard_bound e.succ
        have hc : Fintype.card (α j e.succ) = 2 ^ (n j) := by
          change Fintype.card (Fin (n j) → Bool) = 2 ^ (n j); simp
        rw [hc] at h1
        have hlog : log2 ((2 ^ (n j) : ℕ) : ℝ) = (n j : ℝ) := by
          unfold log2; push_cast; rw [Real.log_pow]
          have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'; field_simp
        linarith
      have huniv : Hraw j Finset.univ ≤ (n j : ℝ) * R + 1 + (G.numE : ℝ) * (n j : ℝ) := by
        have hs := hsubadd Finset.univ; rw [Fin.sum_univ_succ] at hs
        have hsum_e : ∑ e : Fin G.numE, Hraw j {e.succ} ≤ (G.numE : ℝ) * (n j : ℝ) := by
          calc _ ≤ ∑ _e : Fin G.numE, (n j : ℝ) := Finset.sum_le_sum fun e _ => he_le e
            _ = (G.numE : ℝ) * (n j : ℝ) := by simp
        linarith
      simp only [hseq, hnj, ↓reduceIte]; rw [div_le_iff₀ hnjR]
      have h1_le_nj : (1 : ℝ) ≤ (n j : ℝ) := by exact_mod_cast hnj_pos
      nlinarith
  have hcomp := isCompact_KmSlice (G.numE + 1) (by positivity : (0 : ℝ) ≤ 2 * (G.numE : ℝ) + 1)
  obtain ⟨hStar, hhStar_big, φ, hφ_mono, hφ_lim⟩ := hcomp.tendsto_subseq hhseq_mem
  have hlim_coord : ∀ S : Finset (Fin (G.numE + 1)), Tendsto (fun k => hseq (φ k) S) atTop (nhds (hStar S)) :=
    fun S => (tendsto_pi_nhds.mp hφ_lim) S
  have hn_sub : Tendsto (fun k => n (φ k)) atTop atTop := hn.comp hφ_mono.tendsto_atTop
  -- 0. hStar {0} = R
  have hStar_0 : hStar {0} = R := by
    have h0eq : ∀ j, Hraw j {0} = (Nat.ceil ((n j : ℝ) * R) : ℝ) := by
      intro j
      obtain ⟨t₀, _⟩ := G.sinks_nonempty
      have hfst := sinkJointDist_fst_entropy (c j) t₀
      have hlogK : log2 ((2 ^ Nat.ceil ((n j : ℝ) * R) : ℕ) : ℝ) = (Nat.ceil ((n j : ℝ) * R) : ℝ) := by
        unfold log2; push_cast; rw [Real.log_pow]
        have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'; field_simp
      rw [hlogK] at hfst
      have h1 : Hraw j {0} = shannonEntropy ((c j).sinkJointDist t₀).fst := by
        unfold Hraw subsetEntropy WiretapCode.sinkJointDist
        let e0 : ((i : ({0} : Finset (Fin (G.numE + 1)))) → α j i.1) ≃ Fin (2 ^ Nat.ceil ((n j : ℝ) * R)) :=
          { toFun := fun f => f ⟨0, by simp⟩
            invFun := fun m ⟨i, hi⟩ => by have : i = 0 := Finset.mem_singleton.mp hi; subst this; exact m
            left_inv := fun f => by funext ⟨i, hi⟩; have : i = 0 := Finset.mem_singleton.mp hi; subst this; rfl
            right_inv := fun _ => rfl }
        have hmap0 : (((c j).inputDist.map (toVec j)).map (fun x (i : ({0} : Finset (Fin (G.numE + 1)))) => x i.1)).map e0 =
            ((c j).inputDist.map (fun p => (p.1, fun e : G.inEdges t₀ => (c j).evalEdge p.1 p.2 e.1))).fst := by
          rw [ms_probDist_map_comp, ms_probDist_map_comp]
          apply probDist_ext; intro m
          simp only [ProbDist.map, ProbDist.fst]
          symm; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_eq_single (fun e : G.inEdges t₀ => (c j).evalEdge p.1 p.2 e.1)]
          · simp only [Prod.mk.injEq, and_true]; split_ifs <;> first | rfl | contradiction
          · intro y _ hy
            have : (p.1, fun e : G.inEdges t₀ => (c j).evalEdge p.1 p.2 e.1) ≠ (m, y) := fun h => hy (congr_arg Prod.snd h).symm
            rw [if_neg this]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [← shannonEntropy_map_equiv e0, hmap0]
      rw [h1, hfst]
    have hinv : Tendsto (fun k => (1 : ℝ) / (n (φ k) : ℝ)) atTop (nhds 0) := by
      have h1 : Tendsto (fun k => ((n (φ k) : ℝ))⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hn_sub)
      exact h1.congr fun k => (one_div _).symm
    have hlim_R : Tendsto (fun k => hseq (φ k) {0}) atTop (nhds R) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using (tendsto_const_nhds (x := R)).add hinv) ?_ ?_
      · filter_upwards [hn_sub.eventually (Filter.eventually_gt_atTop 0)] with k hk
        have hkne : n (φ k) ≠ 0 := Nat.ne_of_gt hk
        have hkR : (0 : ℝ) < (n (φ k) : ℝ) := Nat.cast_pos.mpr hk
        simp only [hseq, hkne, ↓reduceIte, h0eq]
        exact (le_div_iff₀ hkR).mpr (by rw [mul_comm]; exact Nat.le_ceil _)
      · filter_upwards [hn_sub.eventually (Filter.eventually_gt_atTop 0)] with k hk
        have hkne : n (φ k) ≠ 0 := Nat.ne_of_gt hk
        have hkR : (0 : ℝ) < (n (φ k) : ℝ) := Nat.cast_pos.mpr hk
        simp only [hseq, hkne, ↓reduceIte, h0eq]
        rw [div_le_iff₀ hkR]
        have hmul : (R + 1 / (n (φ k) : ℝ)) * (n (φ k) : ℝ) = (n (φ k) : ℝ) * R + 1 := by field_simp
        rw [← one_div, hmul]; exact (Nat.ceil_lt_add_one (mul_nonneg hkR.le hR0)).le
    exact tendsto_nhds_unique (hlim_coord {0}) hlim_R
  -- 1. hStar {e.succ} ≤ 1
  have hStar_edge : ∀ e : Fin G.numE, hStar {e.succ} ≤ 1 := by
    intro e
    have hev : ∀ᶠ k in atTop, hseq (φ k) {e.succ} ≤ 1 := by
      filter_upwards [hn_sub.eventually (Filter.eventually_gt_atTop 0)] with k hk
      have hk_ne : n (φ k) ≠ 0 := Nat.ne_of_gt hk
      have hkR : (0 : ℝ) < (n (φ k) : ℝ) := Nat.cast_pos.mpr hk
      simp only [hseq, hk_ne, ↓reduceIte]; rw [div_le_one hkR]
      unfold Hraw subsetEntropy
      have hle := shannonEntropy_le_log2_card (((c (φ k)).inputDist.map (toVec (φ k))).map
        (fun x (i : ({e.succ} : Finset _)) => x i.1))
      have hc : Fintype.card ((i : ({e.succ} : Finset (Fin (G.numE + 1)))) → α (φ k) i.1) = 2 ^ (n (φ k)) := by
        let e1 : ((i : ({e.succ} : Finset (Fin (G.numE + 1)))) → α (φ k) i.1) ≃ (Fin (n (φ k)) → Bool) :=
          { toFun := fun f => f ⟨e.succ, by simp⟩
            invFun := fun v ⟨i, hi⟩ => by have : i = e.succ := Finset.mem_singleton.mp hi; subst this; exact v
            left_inv := fun f => by funext ⟨i, hi⟩; have : i = e.succ := Finset.mem_singleton.mp hi; subst this; rfl
            right_inv := fun _ => rfl }
        rw [Fintype.card_congr e1]; simp
      rw [hc] at hle
      have hlog : log2 ((2 ^ (n (φ k)) : ℕ) : ℝ) = (n (φ k) : ℝ) := by
        unfold log2; push_cast; rw [Real.log_pow]
        have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'; field_simp
      linarith
    exact le_of_tendsto (hlim_coord {e.succ}) hev
  -- 2. Relay conditional entropies are 0
  have hStar_relay : ∀ e : Fin G.numE, G.tail e ≠ G.source →
      condSetFn hStar {e.succ} (edgeImg (G.inEdges (G.tail e))) = 0 := by
    intro e he
    have hzero : ∀ j, condSetFn (hseq j) {e.succ} (edgeImg (G.inEdges (G.tail e))) = 0 := by
      intro j
      by_cases hnj : n j = 0
      · simp [condSetFn, hseq, hnj]
      · simp only [condSetFn, hseq, hnj, ↓reduceIte]; rw [← sub_div]
        suffices hEq : Hraw j ({e.succ} ∪ edgeImg (G.inEdges (G.tail e))) =
            Hraw j (edgeImg (G.inEdges (G.tail e))) by rw [hEq, sub_self, zero_div]
        have h1 := (entropic_isPolymatroid (wiretapCode_entropy_isEntropic (c j))).2.1 _ _
          (Finset.subset_union_right (s₁ := {e.succ}) (s₂ := edgeImg (G.inEdges (G.tail e))))
        have h2 : Hraw j ({e.succ} ∪ edgeImg (G.inEdges (G.tail e))) ≤ Hraw j (edgeImg (G.inEdges (G.tail e))) := by
          unfold Hraw subsetEntropy
          let f : ((i : edgeImg (G.inEdges (G.tail e))) → α j i.1) →
              ((i : ({e.succ} ∪ edgeImg (G.inEdges (G.tail e)) : Finset (Fin (G.numE + 1)))) → α j i.1) :=
            fun y ⟨i, hi⟩ =>
              if hmem : i ∈ edgeImg (G.inEdges (G.tail e)) then y ⟨i, hmem⟩
              else
                have hi_eq : i = e.succ := by
                  rcases Finset.mem_union.mp hi with h1 | h2
                  · exact Finset.mem_singleton.mp h1
                  · exact absurd h2 hmem
                @Eq.ndrec (Fin (G.numE + 1)) e.succ (fun k => α j k) ((c j).relay e he (fun e' he' =>
                  y ⟨e'.succ, Finset.mem_image.mpr ⟨e', Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'⟩, rfl⟩⟩) : α j e.succ) i hi_eq.symm
          have hmap : (((c j).inputDist.map (toVec j)).map
              (fun x (i : edgeImg (G.inEdges (G.tail e))) => x i.1)).map f =
              ((c j).inputDist.map (toVec j)).map
                (fun x (i : ({e.succ} ∪ edgeImg (G.inEdges (G.tail e)) : Finset (Fin (G.numE + 1)))) => x i.1) := by
            rw [ms_probDist_map_comp, ms_probDist_map_comp, ms_probDist_map_comp]
            congr 1; funext p; funext ⟨i, hi⟩
            dsimp only [Function.comp_def, f]; split_ifs with hmem
            · rfl
            · have hi_eq : i = e.succ := by
                rcases Finset.mem_union.mp hi with h1 | h2
                · exact Finset.mem_singleton.mp h1
                · exact absurd h2 hmem
              subst hi_eq
              change (c j).relay e he (fun e' _ => (c j).evalEdge p.1 p.2 e') = (c j).evalEdge p.1 p.2 e
              exact (WiretapCode.evalEdge_relay (c j) p.1 p.2 e he).symm
          rw [← hmap]; exact shannonEntropy_map_le f _
        have h1' : Hraw j (edgeImg (G.inEdges (G.tail e))) ≤ Hraw j ({e.succ} ∪ edgeImg (G.inEdges (G.tail e))) := h1
        linarith
    have hlim_c : Tendsto (fun k => condSetFn (hseq (φ k)) {e.succ} (edgeImg (G.inEdges (G.tail e))))
        atTop (nhds (condSetFn hStar {e.succ} (edgeImg (G.inEdges (G.tail e))))) :=
      (hlim_coord _).sub (hlim_coord _)
    have hconst : (fun k => condSetFn (hseq (φ k)) {e.succ} (edgeImg (G.inEdges (G.tail e)))) = fun _ => 0 :=
      funext fun k => hzero (φ k)
    rw [hconst] at hlim_c; exact tendsto_nhds_unique hlim_c tendsto_const_nhds
  -- 3. Sink conditional entropies are 0 (same Fano argument as theorem1_converse)
  have hStar_sink : ∀ t ∈ G.sinks, condSetFn hStar {0} (edgeImg (G.inEdges t)) = 0 := by
    intro t ht
    have hge0 : 0 ≤ condSetFn hStar {0} (edgeImg (G.inEdges t)) := by
      unfold condSetFn; linarith [(almostEntropic_isPolymatroid hhStar_big.1).2.1 _ _ (Finset.subset_union_right (s₁ := {0}) (s₂ := edgeImg (G.inEdges t)))]
    have hle0 : condSetFn hStar {0} (edgeImg (G.inEdges t)) ≤ 0 := by
      have hstep : ∀ k, 0 < n (φ k) →
          condSetFn (hseq (φ k)) {0} (edgeImg (G.inEdges t)) ≤
            (1 : ℝ) / (n (φ k) : ℝ) + (c (φ k)).sinkErrorProb t ht * (R + 1 / (n (φ k) : ℝ)) := by
        intro k hnk
        have hnk_ne : n (φ k) ≠ 0 := Nat.ne_of_gt hnk
        have hnkR : (0 : ℝ) < (n (φ k) : ℝ) := Nat.cast_pos.mpr hnk
        simp only [condSetFn, hseq, hnk_ne, ↓reduceIte]; rw [← sub_div, div_le_iff₀ hnkR]
        have hcond_eq : Hraw (φ k) ({0} ∪ edgeImg (G.inEdges t)) - Hraw (φ k) (edgeImg (G.inEdges t)) =
            condEntropy ((c (φ k)).sinkJointDist t) := by
          unfold Hraw subsetEntropy condEntropy WiretapCode.sinkJointDist
          let eIn : ((i : edgeImg (G.inEdges t)) → α (φ k) i.1) ≃
              ({ e : Fin G.numE // e ∈ G.inEdges t } → (Fin (n (φ k)) → Bool)) :=
            { toFun := fun f e => f ⟨e.1.succ, Finset.mem_image.mpr ⟨e.1, e.2, rfl⟩⟩
              invFun := fun g ⟨i, hi⟩ =>
                Fin.cases (motive := fun i => i ∈ edgeImg (G.inEdges t) → α (φ k) i)
                  (fun hi0 => absurd hi0 (by intro hm; rcases Finset.mem_image.mp hm with ⟨e, _, heq⟩; exact Fin.succ_ne_zero e heq))
                  (fun e hi' => g ⟨e, by
                    rcases Finset.mem_image.mp hi' with ⟨e', he', heq⟩; exact (Fin.succ_injective _ heq) ▸ he'⟩) i hi
              left_inv := fun f => by funext ⟨i, hi⟩; rcases Finset.mem_image.mp hi with ⟨e, he, rfl⟩; rfl
              right_inv := fun g => by funext ⟨e, he⟩; rfl }
          let ePair : ((i : ({0} ∪ edgeImg (G.inEdges t) : Finset (Fin (G.numE + 1)))) → α (φ k) i.1) ≃
              (Fin (2 ^ Nat.ceil ((n (φ k) : ℝ) * R)) ×
               ({ e : Fin G.numE // e ∈ G.inEdges t } → (Fin (n (φ k)) → Bool))) :=
            { toFun := fun f => (f ⟨0, by simp⟩, fun e => f ⟨e.1.succ, Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨e.1, e.2, rfl⟩)⟩)
              invFun := fun q ⟨i, hi⟩ =>
                Fin.cases (fun _ => q.1) (fun e hi' => q.2 ⟨e, by
                  rcases Finset.mem_union.mp hi' with h1 | h2
                  · exact absurd (Finset.mem_singleton.mp h1) (Fin.succ_ne_zero e)
                  · rcases Finset.mem_image.mp h2 with ⟨e', he', heq⟩; exact (Fin.succ_injective _ heq) ▸ he'⟩) i hi
              left_inv := fun f => by
                funext ⟨i, hi⟩
                rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨e, rfl⟩ <;> rfl
              right_inv := fun ⟨m, g⟩ => by ext <;> rfl }
          have hmap1 : (((c (φ k)).inputDist.map (toVec (φ k))).map
              (fun x (i : ({0} ∪ edgeImg (G.inEdges t) : Finset _)) => x i.1)).map ePair =
              (c (φ k)).inputDist.map (fun p => (p.1, fun e : G.inEdges t => (c (φ k)).evalEdge p.1 p.2 e.1)) := by
            rw [ms_probDist_map_comp, ms_probDist_map_comp]; rfl
          have hmap2 : (((c (φ k)).inputDist.map (toVec (φ k))).map
              (fun x (i : edgeImg (G.inEdges t)) => x i.1)).map eIn =
              ((c (φ k)).inputDist.map (fun p => (p.1, fun e : G.inEdges t => (c (φ k)).evalEdge p.1 p.2 e.1))).snd := by
            rw [ms_probDist_map_comp, ms_probDist_map_comp]
            apply probDist_ext; intro y; simp only [ProbDist.map, ProbDist.snd]
            symm; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_eq_single p.1]
            · simp only [Prod.mk.injEq, true_and]; split_ifs <;> first | rfl | contradiction
            · intro m _ hm
              have : (p.1, fun e : G.inEdges t => (c (φ k)).evalEdge p.1 p.2 e.1) ≠ (m, y) := fun h => hm (congr_arg Prod.fst h).symm
              rw [if_neg this]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [← shannonEntropy_map_equiv ePair, hmap1, ← shannonEntropy_map_equiv eIn, hmap2]
        rw [hcond_eq]
        have hfano := wiretapCode_fano (c (φ k)) t ht
        have hlogK : log2 ((2 ^ Nat.ceil ((n (φ k) : ℝ) * R) : ℕ) : ℝ) = (Nat.ceil ((n (φ k) : ℝ) * R) : ℝ) := by
          unfold log2; push_cast; rw [Real.log_pow]
          have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'; field_simp
        rw [hlogK] at hfano
        have hceil := (Nat.ceil_lt_add_one (mul_nonneg hnkR.le hR0)).le
        have hPe0 := (c (φ k)).sinkErrorProb_nonneg t ht
        have hmul : (1 / (n (φ k) : ℝ) + (c (φ k)).sinkErrorProb t ht * (R + 1 / (n (φ k) : ℝ))) * (n (φ k) : ℝ) =
            1 + (c (φ k)).sinkErrorProb t ht * ((n (φ k) : ℝ) * R + 1) := by field_simp
        rw [hmul]; nlinarith
      have hlim_lhs : Tendsto (fun k => condSetFn (hseq (φ k)) {0} (edgeImg (G.inEdges t)))
          atTop (nhds (condSetFn hStar {0} (edgeImg (G.inEdges t)))) := (hlim_coord _).sub (hlim_coord _)
      have hinv : Tendsto (fun k => (1 : ℝ) / (n (φ k) : ℝ)) atTop (nhds 0) := by
        have h1 : Tendsto (fun k => ((n (φ k) : ℝ))⁻¹) atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hn_sub)
        exact h1.congr fun k => (one_div _).symm
      have hlim_rhs : Tendsto (fun k => (1 : ℝ) / (n (φ k) : ℝ) +
          (c (φ k)).sinkErrorProb t ht * (R + 1 / (n (φ k) : ℝ))) atTop (nhds 0) := by
        have herr_sub := (herr t ht).comp hφ_mono.tendsto_atTop
        simpa using hinv.add (herr_sub.mul ((tendsto_const_nhds (x := R)).add hinv))
      have hev : ∀ᶠ k in atTop, condSetFn (hseq (φ k)) {0} (edgeImg (G.inEdges t)) ≤
          (1 : ℝ) / (n (φ k) : ℝ) + (c (φ k)).sinkErrorProb t ht * (R + 1 / (n (φ k) : ℝ)) := by
        filter_upwards [hn_sub.eventually (Filter.eventually_gt_atTop 0)] with k hk; exact hstep k hk
      exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs hev
    exact le_antisymm hle0 hge0
  -- 4. Tap mutual informations are 0
  have hStar_tap : ∀ Z ∈ G.wiretaps, miSetFn hStar {0} (edgeImg Z) = 0 := by
    intro Z hZ
    have hmi_eq : ∀ k, 0 < n (φ k) → miSetFn (hseq (φ k)) {0} (edgeImg Z) = (c (φ k)).wiretapLeakage Z / (n (φ k) : ℝ) := by
      intro k hnk
      have hnk_ne : n (φ k) ≠ 0 := Nat.ne_of_gt hnk
      simp only [miSetFn, hseq, hnk_ne, ↓reduceIte]
      rw [← add_div, ← sub_div]
      congr 1
      unfold Hraw subsetEntropy WiretapCode.wiretapLeakage WiretapCode.tapJointDist mutualInfo
      let eZ : ((i : edgeImg Z) → α (φ k) i.1) ≃ ({ e : Fin G.numE // e ∈ Z } → (Fin (n (φ k)) → Bool)) :=
        { toFun := fun f e => f ⟨e.1.succ, Finset.mem_image.mpr ⟨e.1, e.2, rfl⟩⟩
          invFun := fun g ⟨i, hi⟩ =>
            Fin.cases (motive := fun i => i ∈ edgeImg Z → α (φ k) i)
              (fun hi0 => absurd hi0 (by intro hm; rcases Finset.mem_image.mp hm with ⟨e, _, heq⟩; exact Fin.succ_ne_zero e heq))
              (fun e hi' => g ⟨e, by
                rcases Finset.mem_image.mp hi' with ⟨e', he', heq⟩; exact (Fin.succ_injective _ heq) ▸ he'⟩) i hi
          left_inv := fun f => by funext ⟨i, hi⟩; rcases Finset.mem_image.mp hi with ⟨e, he, rfl⟩; rfl
          right_inv := fun g => by funext ⟨e, he⟩; rfl }
      let ePair : ((i : ({0} ∪ edgeImg Z : Finset (Fin (G.numE + 1)))) → α (φ k) i.1) ≃
          (Fin (2 ^ Nat.ceil ((n (φ k) : ℝ) * R)) × ({ e : Fin G.numE // e ∈ Z } → (Fin (n (φ k)) → Bool))) :=
        { toFun := fun f => (f ⟨0, by simp⟩, fun e => f ⟨e.1.succ, Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨e.1, e.2, rfl⟩)⟩)
          invFun := fun q ⟨i, hi⟩ =>
            Fin.cases (fun _ => q.1) (fun e hi' => q.2 ⟨e, by
              rcases Finset.mem_union.mp hi' with h1 | h2
              · exact absurd (Finset.mem_singleton.mp h1) (Fin.succ_ne_zero e)
              · rcases Finset.mem_image.mp h2 with ⟨e', he', heq⟩; exact (Fin.succ_injective _ heq) ▸ he'⟩) i hi
          left_inv := fun f => by
            funext ⟨i, hi⟩
            rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨e, rfl⟩ <;> rfl
          right_inv := fun ⟨m, g⟩ => by ext <;> rfl }
      let e0 : ((i : ({0} : Finset (Fin (G.numE + 1)))) → α (φ k) i.1) ≃ Fin (2 ^ Nat.ceil ((n (φ k) : ℝ) * R)) :=
        { toFun := fun f => f ⟨0, by simp⟩
          invFun := fun m ⟨i, hi⟩ => by have : i = 0 := Finset.mem_singleton.mp hi; subst this; exact m
          left_inv := fun f => by funext ⟨i, hi⟩; have : i = 0 := Finset.mem_singleton.mp hi; subst this; rfl
          right_inv := fun _ => rfl }
      have hmap1 : (((c (φ k)).inputDist.map (toVec (φ k))).map
          (fun x (i : ({0} ∪ edgeImg Z : Finset _)) => x i.1)).map ePair =
          (c (φ k)).inputDist.map (fun p => (p.1, fun e : Z => (c (φ k)).evalEdge p.1 p.2 e.1)) := by
        rw [ms_probDist_map_comp, ms_probDist_map_comp]; rfl
      have hmap2 : (((c (φ k)).inputDist.map (toVec (φ k))).map (fun x (i : edgeImg Z) => x i.1)).map eZ =
          ((c (φ k)).inputDist.map (fun p => (p.1, fun e : Z => (c (φ k)).evalEdge p.1 p.2 e.1))).snd := by
        rw [ms_probDist_map_comp, ms_probDist_map_comp]; apply probDist_ext; intro y; simp only [ProbDist.map, ProbDist.snd]
        symm; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_eq_single p.1]
        · simp only [Prod.mk.injEq, true_and]; split_ifs <;> first | rfl | contradiction
        · intro m _ hm; rw [if_neg (fun h => hm (congr_arg Prod.fst h).symm)]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hmap0 : (((c (φ k)).inputDist.map (toVec (φ k))).map (fun x (i : ({0} : Finset _)) => x i.1)).map e0 =
          ((c (φ k)).inputDist.map (fun p => (p.1, fun e : Z => (c (φ k)).evalEdge p.1 p.2 e.1))).fst := by
        rw [ms_probDist_map_comp, ms_probDist_map_comp]; apply probDist_ext; intro m; simp only [ProbDist.map, ProbDist.fst]
        symm; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_eq_single (fun e : Z => (c (φ k)).evalEdge p.1 p.2 e.1)]
        · simp only [Prod.mk.injEq, and_true]; split_ifs <;> first | rfl | contradiction
        · intro y _ hy; rw [if_neg (fun h => hy (congr_arg Prod.snd h).symm)]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [← shannonEntropy_map_equiv ePair, hmap1, ← shannonEntropy_map_equiv eZ, hmap2,
          ← shannonEntropy_map_equiv e0, hmap0]
    have hlim_mi : Tendsto (fun k => miSetFn (hseq (φ k)) {0} (edgeImg Z)) atTop (nhds (miSetFn hStar {0} (edgeImg Z))) :=
      ((hlim_coord _).add (hlim_coord _)).sub (hlim_coord _)
    have hlim_0 : Tendsto (fun k => miSetFn (hseq (φ k)) {0} (edgeImg Z)) atTop (nhds 0) := by
      refine ((hleak Z hZ).comp hφ_mono.tendsto_atTop).congr' ?_
      filter_upwards [hn_sub.eventually (Filter.eventually_gt_atTop 0)] with k hk
      exact (hmi_eq k hk).symm
    exact tendsto_nhds_unique hlim_mi hlim_0
  exact ⟨hStar, hhStar_big.1, hStar_0, hStar_edge, hStar_relay, hStar_sink, hStar_tap⟩

/-! ### 3. Theorem 2 Part 1: Extraction Lower Bound (`d / (14 a) ≤ L - C_s^w(G_M)`) -/

/-- **Theorem 2, Part 1:** For any loopless rank-`r` matroid `M` (`r ≥ 1`),
`M.distToKm / (14 * a) ≤ (r + 1) - weakSecrecyCap (matroidDAG M)`. -/
theorem theorem2_matroid_lower_bound {a : ℕ} (M : FiniteMatroid a)
    (hLoopless : M.IsLoopless) (hr_pos : 1 ≤ M.totalRank) :
    M.distToKm / (14 * (a : ℝ)) ≤ ((M.totalRank : ℝ) + 1) - weakSecrecyCap (matroidDAG M) := by
  have ha_pos : 0 < a := by
    rcases Nat.eq_zero_or_pos a with rfl | hpos
    · exfalso
      have : M.totalRank = 0 := by
        unfold FiniteMatroid.totalRank
        convert M.rank_empty
        ext x; exact Fin.elim0 x
      omega
    · exact hpos
  have h14a_pos : (0 : ℝ) < 14 * (a : ℝ) := by positivity
  rw [div_le_iff₀ h14a_pos]
  suffices hR_le : ∀ R : ℝ, WeaklyAchievable (matroidDAG M) R →
      R ≤ ((M.totalRank : ℝ) + 1) - M.distToKm / (14 * (a : ℝ)) by
    have hcap : weakSecrecyCap (matroidDAG M) ≤ ((M.totalRank : ℝ) + 1) - M.distToKm / (14 * (a : ℝ)) :=
      csSup_le ⟨0, zero_weaklyAchievable (matroidDAG M)⟩ hR_le
    have h1 := (div_le_iff₀ h14a_pos).mp (by linarith : M.distToKm / (14 * (a : ℝ)) ≤ ((M.totalRank : ℝ) + 1) - weakSecrecyCap (matroidDAG M))
    linarith
  intro R hR
  obtain ⟨hStar, hKm, h0, hedge, hrelay, hsink, htap⟩ :=
    exists_limit_entropy_of_weaklyAchievable (matroidDAG M) hR
  have hp_raw := almostEntropic_isPolymatroid hKm
  have hp : AbstractPolymatroid hStar := ⟨hp_raw.1, fun h => hp_raw.2.1 _ _ h, hp_raw.2.2⟩
  let eIdx (e : MatroidE M) : Fin ((matroidDAG M).numE + 1) := (equivMatroidE M e).succ
  let sX : Finset (Fin ((matroidDAG M).numE + 1)) :=
    Finset.univ.image (fun j : Fin M.totalRank => eIdx (.srcToTap false j.castSucc))
  let sY : Finset (Fin ((matroidDAG M).numE + 1)) := {eIdx (.srcToTap false (Fin.last M.totalRank))}
  let sP : Finset (Fin ((matroidDAG M).numE + 1)) :=
    Finset.univ.image (fun j : Fin M.totalRank => eIdx (.srcToTap true j.castSucc))
  let sQ : Finset (Fin ((matroidDAG M).numE + 1)) := {eIdx (.srcToTap true (Fin.last M.totalRank))}
  let sV (i : Fin a) : Finset (Fin ((matroidDAG M).numE + 1)) := {eIdx (.vBottleneck i)}
  let sW (i : Fin a) : Finset (Fin ((matroidDAG M).numE + 1)) := {eIdx (.wBottleneck i)}
  let sC : Finset (Fin ((matroidDAG M).numE + 1)) := {eIdx .cBottleneck}
  let sD (p : DepSub M) : Finset (Fin ((matroidDAG M).numE + 1)) := {eIdx (.dBottleneck p)}
  let sEC : Finset (Fin ((matroidDAG M).numE + 1)) :=
    Finset.univ.image (fun j : Fin M.totalRank => eIdx (.auxHopToSink none j))
  let sED (p : DepSub M) : Finset (Fin ((matroidDAG M).numE + 1)) :=
    Finset.univ.image (fun j : Fin M.totalRank => eIdx (.auxHopToSink (some p) j))
  -- Helper: single-hop relay determinism for any non-source edge e with tailV = v
  have hrel_e : ∀ (e : MatroidE M), e.tailV ≠ .src →
      condSetFn hStar {eIdx e} (edgeImg ((matroidDAG M).inEdges (equivMatroidV M e.tailV))) = 0 := by
    intro e he
    have hns : (matroidDAG M).tail (equivMatroidE M e) ≠ (matroidDAG M).source := by
      simp only [matroidDAG, Equiv.symm_apply_apply]
      intro h; exact he ((equivMatroidV M).injective h)
    have htail : (matroidDAG M).tail (equivMatroidE M e) = equivMatroidV M e.tailV := by
      simp [matroidDAG]
    convert hrelay (equivMatroidE M e) hns using 2
    · rfl
    · rw [htail]
  -- Helper: if e₁ is a single-input fan-out edge from tapHop/vFan/wFan whose unique incoming edge is e₀,
  -- then condSetFn hStar {eIdx e₁} {eIdx e₀} = 0!
  have hfan_det : ∀ (e₁ e₀ : MatroidE M), e₁.tailV ≠ .src →
      (∀ e' : MatroidE M, e'.headV = e₁.tailV → e' = e₀) →
      condSetFn hStar {eIdx e₁} {eIdx e₀} = 0 := by
    intro e₁ e₀ hns huniq
    have hin_sub : edgeImg ((matroidDAG M).inEdges (equivMatroidV M e₁.tailV)) ⊆ {eIdx e₀} := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨e', he', rfl⟩
      have hh : ((equivMatroidE M).symm e').headV = e₁.tailV := by
        have := ms_mem_inEdges_head he'
        exact (equivMatroidV M).injective this
      have heq := huniq _ hh
      have he'eq : e' = equivMatroidE M e₀ := (equivMatroidE M).symm.injective (by simpa using heq)
      rw [he'eq]; exact Finset.mem_singleton_self _
    have hle := hp.cond_anti (A := {eIdx e₁}) hin_sub
    linarith [hp.cond_nonneg {eIdx e₁} {eIdx e₀}, hrel_e e₁ hns]
  -- Helper: if condSetFn hStar A B = 0 and every b ∈ B satisfies condSetFn hStar {b} C = 0, then condSetFn hStar A C = 0
  have htrans_det : ∀ (A B C : Finset (Fin ((matroidDAG M).numE + 1))),
      condSetFn hStar A B = 0 → (∀ b ∈ B, condSetFn hStar {b} C = 0) → condSetFn hStar A C = 0 := by
    intro A B C hAB hBC
    have hBC_all : condSetFn hStar B C = 0 := by
      have h1 : B = B.biUnion (fun b => {b}) := by ext x; simp
      have h2 := hp.cond_subadd_finset B (fun b => {b}) C
      rw [← h1, Finset.sum_eq_zero hBC] at h2
      linarith [hp.cond_nonneg B C]
    have hdrop := hp.cond_drop_of_det (A := A) hBC_all
    have hle := hp.cond_anti (A := A) (Finset.subset_union_right (s₁ := C) (s₂ := B))
    linarith [hp.cond_nonneg A C]
  -- Width bounds
  have hw_fin : ∀ (f : Fin M.totalRank → Fin ((matroidDAG M).numE + 1)),
      (∀ j, hStar {f j} ≤ 1) → hStar (Finset.univ.image f) ≤ (M.totalRank : ℝ) := by
    intro f hf
    have h1 : Finset.univ.image f = (Finset.univ : Finset (Fin M.totalRank)).biUnion (fun j => {f j}) := by
      ext x; simp [eq_comm]
    rw [h1]
    calc hStar _ ≤ ∑ j : Fin M.totalRank, hStar {f j} := hp.subadd_finset _ _
      _ ≤ ∑ _j : Fin M.totalRank, (1 : ℝ) := Finset.sum_le_sum fun j _ => hf j
      _ = (M.totalRank : ℝ) := by simp
  have hwX : hStar sX ≤ (M.totalRank : ℝ) := hw_fin _ fun j => hedge _
  have hwY : hStar sY ≤ 1 := hedge _
  have hwP : hStar sP ≤ (M.totalRank : ℝ) := hw_fin _ fun j => hedge _
  have hwQ : hStar sQ ≤ 1 := hedge _
  have hwV : ∀ i, hStar (sV i) ≤ 1 := fun i => hedge _
  have hwW : ∀ i, hStar (sW i) ≤ 1 := fun i => hedge _
  have hwC : hStar sC ≤ 1 := hedge _
  have hwD : ∀ p, hStar (sD p) ≤ 1 := fun p => hedge _
  have hwEC : hStar sEC ≤ (M.totalRank : ℝ) := hw_fin _ fun j => hedge _
  have hwED : ∀ p, hStar (sED p) ≤ (M.totalRank : ℝ) := fun p => hw_fin _ fun j => hedge _
  -- Relay constraints (using hrel_e + hfan_det + htrans_det)
  have hdV : ∀ i, condSetFn hStar (sV i) sX = 0 := by
    intro i
    refine htrans_det (sV i) (edgeImg ((matroidDAG M).inEdges (equivMatroidV M (.vRelay i)))) sX
      (hrel_e (.vBottleneck i) (by simp [MatroidE.tailV])) fun b hb => ?_
    rcases Finset.mem_image.mp hb with ⟨e', he', rfl⟩
    have hh : ((equivMatroidE M).symm e').headV = .vRelay i := (equivMatroidV M).injective (ms_mem_inEdges_head he')
    cases he_case : (equivMatroidE M).symm e' <;> simp [MatroidE.headV, he_case] at hh
    case xToVRelay j i' =>
      subst i'
      have he'eq : e' = equivMatroidE M (.xToVRelay j i) := (equivMatroidE M).symm.injective (by simpa using he_case)
      rw [he'eq]
      have hf := hfan_det (.xToVRelay j i) (.srcToTap false j.castSucc) (by simp [MatroidE.tailV])
        (fun e'' he'' => by cases e'' <;> simp [MatroidE.headV, MatroidE.tailV] at he'' ⊢; rcases he'' with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩)
      have hsub : {eIdx (.srcToTap false j.castSucc)} ⊆ sX :=
        Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      change condSetFn hStar {eIdx (.xToVRelay j i)} sX = 0
      linarith [hp.cond_anti (A := {eIdx (.xToVRelay j i)}) hsub, hp.cond_nonneg {eIdx (.xToVRelay j i)} sX]
  have hdW : ∀ i, condSetFn hStar (sW i) (sV i ∪ sY) = 0 := by
    intro i
    refine htrans_det (sW i) (edgeImg ((matroidDAG M).inEdges (equivMatroidV M (.wRelay i)))) (sV i ∪ sY)
      (hrel_e (.wBottleneck i) (by simp [MatroidE.tailV])) fun b hb => ?_
    rcases Finset.mem_image.mp hb with ⟨e', he', rfl⟩
    have hh : ((equivMatroidE M).symm e').headV = .wRelay i := (equivMatroidV M).injective (ms_mem_inEdges_head he')
    cases he_case : (equivMatroidE M).symm e' <;> simp [MatroidE.headV, he_case] at hh
    case vToWRelay i' =>
      subst i'
      have he'eq : e' = equivMatroidE M (.vToWRelay i) := (equivMatroidE M).symm.injective (by simpa using he_case)
      rw [he'eq]
      have hf := hfan_det (.vToWRelay i) (.vBottleneck i) (by simp [MatroidE.tailV])
        (fun e'' he'' => by cases e'' <;> simp [MatroidE.headV, MatroidE.tailV] at he'' ⊢; subst he''; rfl)
      change condSetFn hStar {eIdx (.vToWRelay i)} (sV i ∪ sY) = 0
      linarith [hp.cond_anti (A := {eIdx (.vToWRelay i)}) (Finset.subset_union_left (s₁ := sV i) (s₂ := sY)),
                hp.cond_nonneg {eIdx (.vToWRelay i)} (sV i ∪ sY)]
    case yToWRelay i' =>
      subst i'
      have he'eq : e' = equivMatroidE M (.yToWRelay i) := (equivMatroidE M).symm.injective (by simpa using he_case)
      rw [he'eq]
      have hf := hfan_det (.yToWRelay i) (.srcToTap false (Fin.last M.totalRank)) (by simp [MatroidE.tailV])
        (fun e'' he'' => by cases e'' <;> simp [MatroidE.headV, MatroidE.tailV] at he'' ⊢; rcases he'' with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩)
      change condSetFn hStar {eIdx (.yToWRelay i)} (sV i ∪ sY) = 0
      linarith [hp.cond_anti (A := {eIdx (.yToWRelay i)}) (Finset.subset_union_right (s₁ := sV i) (s₂ := sY)),
                hp.cond_nonneg {eIdx (.yToWRelay i)} (sV i ∪ sY)]
  have hdC : condSetFn hStar sC (sY ∪ sQ) = 0 := by
    refine htrans_det sC (edgeImg ((matroidDAG M).inEdges (equivMatroidV M .vC))) (sY ∪ sQ)
      (hrel_e .cBottleneck (by simp [MatroidE.tailV])) fun b hb => ?_
    rcases Finset.mem_image.mp hb with ⟨e', he', rfl⟩
    have hh : ((equivMatroidE M).symm e').headV = .vC := (equivMatroidV M).injective (ms_mem_inEdges_head he')
    cases he_case : (equivMatroidE M).symm e' <;> simp [MatroidE.headV, he_case] at hh
    case yToVC =>
      have he'eq : e' = equivMatroidE M .yToVC := (equivMatroidE M).symm.injective (by simpa using he_case)
      rw [he'eq]
      have hf := hfan_det .yToVC (.srcToTap false (Fin.last M.totalRank)) (by simp [MatroidE.tailV])
        (fun e'' he'' => by cases e'' <;> simp [MatroidE.headV, MatroidE.tailV] at he'' ⊢; rcases he'' with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩)
      change condSetFn hStar {eIdx .yToVC} (sY ∪ sQ) = 0
      linarith [hp.cond_anti (A := {eIdx .yToVC}) (Finset.subset_union_left (s₁ := sY) (s₂ := sQ)),
                hp.cond_nonneg {eIdx .yToVC} (sY ∪ sQ)]
    case qToVC =>
      have he'eq : e' = equivMatroidE M .qToVC := (equivMatroidE M).symm.injective (by simpa using he_case)
      rw [he'eq]
      have hf := hfan_det .qToVC (.srcToTap true (Fin.last M.totalRank)) (by simp [MatroidE.tailV])
        (fun e'' he'' => by cases e'' <;> simp [MatroidE.headV, MatroidE.tailV] at he'' ⊢; rcases he'' with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩)
      change condSetFn hStar {eIdx .qToVC} (sY ∪ sQ) = 0
      linarith [hp.cond_anti (A := {eIdx .qToVC}) (Finset.subset_union_right (s₁ := sY) (s₂ := sQ)),
                hp.cond_nonneg {eIdx .qToVC} (sY ∪ sQ)]
  have hdD : ∀ p : DepSub M, condSetFn hStar (sD p) (sW p.1.1 ∪ p.1.2.biUnion sV ∪ sQ) = 0 := by
    intro p
    refine htrans_det (sD p) (edgeImg ((matroidDAG M).inEdges (equivMatroidV M (.vDep p))))
      (sW p.1.1 ∪ p.1.2.biUnion sV ∪ sQ) (hrel_e (.dBottleneck p) (by simp [MatroidE.tailV])) fun b hb => ?_
    rcases Finset.mem_image.mp hb with ⟨e', he', rfl⟩
    have hh : ((equivMatroidE M).symm e').headV = .vDep p := (equivMatroidV M).injective (ms_mem_inEdges_head he')
    cases he_case : (equivMatroidE M).symm e' <;> simp [MatroidE.headV, he_case] at hh
    case wToVDep p' =>
      subst p'
      have he'eq : e' = equivMatroidE M (.wToVDep p) := (equivMatroidE M).symm.injective (by simpa using he_case)
      rw [he'eq]
      have hf := hfan_det (.wToVDep p) (.wBottleneck p.1.1) (by simp [MatroidE.tailV])
        (fun e'' he'' => by cases e'' <;> simp [MatroidE.headV, MatroidE.tailV] at he'' ⊢; subst he''; rfl)
      have hsub : sW p.1.1 ⊆ sW p.1.1 ∪ p.1.2.biUnion sV ∪ sQ :=
        Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left
      change condSetFn hStar {eIdx (.wToVDep p)} _ = 0
      linarith [hp.cond_anti (A := {eIdx (.wToVDep p)}) hsub, hp.cond_nonneg {eIdx (.wToVDep p)} (sW p.1.1 ∪ p.1.2.biUnion sV ∪ sQ)]
    case vToVDep p' j =>
      subst p'
      have he'eq : e' = equivMatroidE M (.vToVDep p j) := (equivMatroidE M).symm.injective (by simpa using he_case)
      rw [he'eq]
      have hf := hfan_det (.vToVDep p j) (.vBottleneck j.1) (by simp [MatroidE.tailV])
        (fun e'' he'' => by cases e'' <;> simp [MatroidE.headV, MatroidE.tailV] at he'' ⊢; subst he''; rfl)
      have hsub : sV j.1 ⊆ sW p.1.1 ∪ p.1.2.biUnion sV ∪ sQ := by
        refine Finset.Subset.trans ?_ (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left)
        exact Finset.subset_biUnion_of_mem sV j.2
      change condSetFn hStar {eIdx (.vToVDep p j)} _ = 0
      linarith [hp.cond_anti (A := {eIdx (.vToVDep p j)}) hsub, hp.cond_nonneg {eIdx (.vToVDep p j)} (sW p.1.1 ∪ p.1.2.biUnion sV ∪ sQ)]
    case qToVDep p' =>
      subst p'
      have he'eq : e' = equivMatroidE M (.qToVDep p) := (equivMatroidE M).symm.injective (by simpa using he_case)
      rw [he'eq]
      have hf := hfan_det (.qToVDep p) (.srcToTap true (Fin.last M.totalRank)) (by simp [MatroidE.tailV])
        (fun e'' he'' => by cases e'' <;> simp [MatroidE.headV, MatroidE.tailV] at he'' ⊢; rcases he'' with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩)
      change condSetFn hStar {eIdx (.qToVDep p)} _ = 0
      linarith [hp.cond_anti (A := {eIdx (.qToVDep p)}) (Finset.subset_union_right (s₁ := sW p.1.1 ∪ p.1.2.biUnion sV) (s₂ := sQ)),
                hp.cond_nonneg {eIdx (.qToVDep p)} (sW p.1.1 ∪ p.1.2.biUnion sV ∪ sQ)]
  -- Helper: tap equality edgeImg (matroidTap M false) = sX ∪ sY and edgeImg (matroidTap M true) = sP ∪ sQ
  have htapA_eq : edgeImg (matroidTap M false) = sX ∪ sY := by
    ext x
    constructor
    · intro hx
      rcases Finset.mem_image.mp hx with ⟨e, he, rfl⟩
      rcases Finset.mem_image.mp he with ⟨j, _, rfl⟩
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j'))
    · intro hx
      rcases Finset.mem_union.mp hx with hX | hY
      · rcases Finset.mem_image.mp hX with ⟨j', _, rfl⟩
        exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ j'.castSucc))
      · rw [Finset.mem_singleton.mp hY]
        exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ (Fin.last M.totalRank)))
  have htapB_eq : edgeImg (matroidTap M true) = sP ∪ sQ := by
    ext x
    constructor
    · intro hx
      rcases Finset.mem_image.mp hx with ⟨e, he, rfl⟩
      rcases Finset.mem_image.mp he with ⟨j, _, rfl⟩
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j'))
    · intro hx
      rcases Finset.mem_union.mp hx with hP | hQ
      · rcases Finset.mem_image.mp hP with ⟨j', _, rfl⟩
        exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ j'.castSucc))
      · rw [Finset.mem_singleton.mp hQ]
        exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ (Fin.last M.totalRank)))
  -- Sink decoding constraints
  have hdec0 : condSetFn hStar {0} ((sX ∪ sY) ∪ (sP ∪ sQ)) = 0 := by
    refine htrans_det {0} (edgeImg ((matroidDAG M).inEdges (equivMatroidV M .t0))) ((sX ∪ sY) ∪ (sP ∪ sQ))
      (hsink (equivMatroidV M .t0) (by dsimp only [matroidDAG]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [MatroidV.isSink]⟩)) fun b hb => ?_
    rcases Finset.mem_image.mp hb with ⟨e', he', rfl⟩
    have hh : ((equivMatroidE M).symm e').headV = .t0 := (equivMatroidV M).injective (ms_mem_inEdges_head he')
    cases he_case : (equivMatroidE M).symm e' <;> simp [MatroidE.headV, he_case] at hh
    case tapToT0 isB j =>
      have he'eq : e' = equivMatroidE M (.tapToT0 isB j) := (equivMatroidE M).symm.injective (by simpa using he_case)
      rw [he'eq]
      have hf := hfan_det (.tapToT0 isB j) (.srcToTap isB j) (by simp [MatroidE.tailV])
        (fun e'' he'' => by cases e'' <;> simp [MatroidE.headV, MatroidE.tailV] at he'' ⊢; rcases he'' with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩)
      have hsub : {eIdx (.srcToTap isB j)} ⊆ (sX ∪ sY) ∪ (sP ∪ sQ) := by
        rw [← htapA_eq, ← htapB_eq, Finset.singleton_subset_iff]
        cases isB
        · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
      change condSetFn hStar {eIdx (.tapToT0 isB j)} _ = 0
      linarith [hp.cond_anti (A := {eIdx (.tapToT0 isB j)}) hsub, hp.cond_nonneg {eIdx (.tapToT0 isB j)} ((sX ∪ sY) ∪ (sP ∪ sQ))]
  have hdecF : ∀ F : Finset (Fin a), M.IsBasis F → condSetFn hStar {0} ((sP ∪ sQ) ∪ sY ∪ F.biUnion sV) = 0 := by
    intro F hF
    let Fsub : BasisSub M := ⟨F, hF⟩
    refine htrans_det {0} (edgeImg ((matroidDAG M).inEdges (equivMatroidV M (.tBasis Fsub))))
      ((sP ∪ sQ) ∪ sY ∪ F.biUnion sV) (hsink (equivMatroidV M (.tBasis Fsub)) (by dsimp only [matroidDAG]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [MatroidV.isSink]⟩)) fun b hb => ?_
    rcases Finset.mem_image.mp hb with ⟨e', he', rfl⟩
    have hh : ((equivMatroidE M).symm e').headV = .tBasis Fsub := (equivMatroidV M).injective (ms_mem_inEdges_head he')
    cases he_case : (equivMatroidE M).symm e' <;> simp [MatroidE.headV, he_case] at hh
    case bToBasis j F' =>
      subst hh
      have he'eq : e' = equivMatroidE M (.bToBasis j Fsub) := (equivMatroidE M).symm.injective (by simpa using he_case)
      rw [he'eq]
      have hf := hfan_det (.bToBasis j Fsub) (.srcToTap true j) (by simp [MatroidE.tailV])
        (fun e'' he'' => by cases e'' <;> simp [MatroidE.headV, MatroidE.tailV] at he'' ⊢; rcases he'' with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩)
      have hsub : {eIdx (.srcToTap true j)} ⊆ (sP ∪ sQ) ∪ sY ∪ F.biUnion sV := by
        rw [← htapB_eq, Finset.singleton_subset_iff]
        exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))))
      change condSetFn hStar {eIdx (.bToBasis j Fsub)} _ = 0
      linarith [hp.cond_anti (A := {eIdx (.bToBasis j Fsub)}) hsub, hp.cond_nonneg {eIdx (.bToBasis j Fsub)} ((sP ∪ sQ) ∪ sY ∪ F.biUnion sV)]
    case yToBasis F' =>
      subst hh
      have he'eq : e' = equivMatroidE M (.yToBasis Fsub) := (equivMatroidE M).symm.injective (by simpa using he_case)
      rw [he'eq]
      have hf := hfan_det (.yToBasis Fsub) (.srcToTap false (Fin.last M.totalRank)) (by simp [MatroidE.tailV])
        (fun e'' he'' => by cases e'' <;> simp [MatroidE.headV, MatroidE.tailV] at he'' ⊢; rcases he'' with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩)
      have hsub : sY ⊆ (sP ∪ sQ) ∪ sY ∪ F.biUnion sV := Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left
      change condSetFn hStar {eIdx (.yToBasis Fsub)} _ = 0
      linarith [hp.cond_anti (A := {eIdx (.yToBasis Fsub)}) hsub, hp.cond_nonneg {eIdx (.yToBasis Fsub)} ((sP ∪ sQ) ∪ sY ∪ F.biUnion sV)]
    case vToBasis F' i =>
      subst hh
      have he'eq : e' = equivMatroidE M (.vToBasis Fsub i) := (equivMatroidE M).symm.injective (by simpa using he_case)
      rw [he'eq]
      have hf := hfan_det (.vToBasis Fsub i) (.vBottleneck i.1) (by simp [MatroidE.tailV])
        (fun e'' he'' => by cases e'' <;> simp [MatroidE.headV, MatroidE.tailV] at he'' ⊢; subst he''; rfl)
      have hsub : sV i.1 ⊆ (sP ∪ sQ) ∪ sY ∪ F.biUnion sV :=
        Finset.Subset.trans (Finset.subset_biUnion_of_mem sV i.2) Finset.subset_union_right
      change condSetFn hStar {eIdx (.vToBasis Fsub i)} _ = 0
      linarith [hp.cond_anti (A := {eIdx (.vToBasis Fsub i)}) hsub, hp.cond_nonneg {eIdx (.vToBasis Fsub i)} ((sP ∪ sQ) ∪ sY ∪ F.biUnion sV)]
  have hdecFi : ∀ (F : Finset (Fin a)) (i : Fin a), M.IsBasis F → i ∈ F →
      condSetFn hStar {0} ((sP ∪ sQ) ∪ sY ∪ (F.erase i).biUnion sV ∪ sW i) = 0 := by
    intro F i hF hiF
    let psub : BasisSwapSub M := ⟨(F, i), hF, hiF⟩
    refine htrans_det {0} (edgeImg ((matroidDAG M).inEdges (equivMatroidV M (.tSwap psub))))
      ((sP ∪ sQ) ∪ sY ∪ (F.erase i).biUnion sV ∪ sW i)
      (hsink (equivMatroidV M (.tSwap psub)) (by dsimp only [matroidDAG]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [MatroidV.isSink]⟩)) fun b hb => ?_
    rcases Finset.mem_image.mp hb with ⟨e', he', rfl⟩
    have hh : ((equivMatroidE M).symm e').headV = .tSwap psub := (equivMatroidV M).injective (ms_mem_inEdges_head he')
    cases he_case : (equivMatroidE M).symm e' <;> simp [MatroidE.headV, he_case] at hh
    case bToSwap j p' =>
      subst hh
      have he'eq : e' = equivMatroidE M (.bToSwap j psub) := (equivMatroidE M).symm.injective (by simpa using he_case)
      rw [he'eq]
      have hf := hfan_det (.bToSwap j psub) (.srcToTap true j) (by simp [MatroidE.tailV])
        (fun e'' he'' => by cases e'' <;> simp [MatroidE.headV, MatroidE.tailV] at he'' ⊢; rcases he'' with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩)
      have hsub : {eIdx (.srcToTap true j)} ⊆ (sP ∪ sQ) ∪ sY ∪ (F.erase i).biUnion sV ∪ sW i := by
        rw [← htapB_eq, Finset.singleton_subset_iff]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))))
      change condSetFn hStar {eIdx (.bToSwap j psub)} _ = 0
      linarith [hp.cond_anti (A := {eIdx (.bToSwap j psub)}) hsub, hp.cond_nonneg {eIdx (.bToSwap j psub)} ((sP ∪ sQ) ∪ sY ∪ (F.erase i).biUnion sV ∪ sW i)]
    case yToSwap p' =>
      subst hh
      have he'eq : e' = equivMatroidE M (.yToSwap psub) := (equivMatroidE M).symm.injective (by simpa using he_case)
      rw [he'eq]
      have hf := hfan_det (.yToSwap psub) (.srcToTap false (Fin.last M.totalRank)) (by simp [MatroidE.tailV])
        (fun e'' he'' => by cases e'' <;> simp [MatroidE.headV, MatroidE.tailV] at he'' ⊢; rcases he'' with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩)
      have hsub : sY ⊆ (sP ∪ sQ) ∪ sY ∪ (F.erase i).biUnion sV ∪ sW i :=
        Finset.Subset.trans Finset.subset_union_right (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left)
      change condSetFn hStar {eIdx (.yToSwap psub)} _ = 0
      linarith [hp.cond_anti (A := {eIdx (.yToSwap psub)}) hsub, hp.cond_nonneg {eIdx (.yToSwap psub)} ((sP ∪ sQ) ∪ sY ∪ (F.erase i).biUnion sV ∪ sW i)]
    case vToSwap p' j =>
      subst hh
      have he'eq : e' = equivMatroidE M (.vToSwap psub j) := (equivMatroidE M).symm.injective (by simpa using he_case)
      rw [he'eq]
      have hf := hfan_det (.vToSwap psub j) (.vBottleneck j.1) (by simp [MatroidE.tailV])
        (fun e'' he'' => by cases e'' <;> simp [MatroidE.headV, MatroidE.tailV] at he'' ⊢; subst he''; rfl)
      have hsub : sV j.1 ⊆ (sP ∪ sQ) ∪ sY ∪ (F.erase i).biUnion sV ∪ sW i :=
        Finset.Subset.trans (Finset.subset_biUnion_of_mem sV j.2) (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left)
      change condSetFn hStar {eIdx (.vToSwap psub j)} _ = 0
      linarith [hp.cond_anti (A := {eIdx (.vToSwap psub j)}) hsub, hp.cond_nonneg {eIdx (.vToSwap psub j)} ((sP ∪ sQ) ∪ sY ∪ (F.erase i).biUnion sV ∪ sW i)]
    case wToSwap p' =>
      subst hh
      have he'eq : e' = equivMatroidE M (.wToSwap psub) := (equivMatroidE M).symm.injective (by simpa using he_case)
      rw [he'eq]
      have hf := hfan_det (.wToSwap psub) (.wBottleneck i) (by simp [MatroidE.tailV])
        (fun e'' he'' => by cases e'' <;> simp [MatroidE.headV, MatroidE.tailV] at he'' ⊢; subst he''; rfl)
      change condSetFn hStar {eIdx (.wToSwap psub)} _ = 0
      linarith [hp.cond_anti (A := {eIdx (.wToSwap psub)}) (Finset.subset_union_right (s₁ := (sP ∪ sQ) ∪ sY ∪ (F.erase i).biUnion sV) (s₂ := sW i)),
                hp.cond_nonneg {eIdx (.wToSwap psub)} ((sP ∪ sQ) ∪ sY ∪ (F.erase i).biUnion sV ∪ sW i)]
  have hdecC : condSetFn hStar {0} (sC ∪ sEC) = 0 := by
    have hsub : edgeImg ((matroidDAG M).inEdges (equivMatroidV M (.tAux none))) ⊆ sC ∪ sEC := by
      intro b hb; rcases Finset.mem_image.mp hb with ⟨e', he', rfl⟩
      have hh : ((equivMatroidE M).symm e').headV = .tAux none := (equivMatroidV M).injective (ms_mem_inEdges_head he')
      cases he_case : (equivMatroidE M).symm e' <;> simp [MatroidE.headV, he_case] at hh
      case auxHopToSink s j =>
        subst hh
        have he'eq : e' = equivMatroidE M (.auxHopToSink none j) := (equivMatroidE M).symm.injective (by simpa using he_case)
        rw [he'eq]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      case cBottleneck =>
        have he'eq : e' = equivMatroidE M .cBottleneck := (equivMatroidE M).symm.injective (by simpa using he_case)
        rw [he'eq]; exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
    have hle := hp.cond_anti (A := {0}) hsub
    linarith [hp.cond_nonneg {0} (sC ∪ sEC), hsink (equivMatroidV M (.tAux none)) (by dsimp only [matroidDAG]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [MatroidV.isSink]⟩)]
  have hdecD : ∀ p : DepSub M, condSetFn hStar {0} (sD p ∪ sED p) = 0 := by
    intro p
    have hsub : edgeImg ((matroidDAG M).inEdges (equivMatroidV M (.tAux (some p)))) ⊆ sD p ∪ sED p := by
      intro b hb; rcases Finset.mem_image.mp hb with ⟨e', he', rfl⟩
      have hh : ((equivMatroidE M).symm e').headV = .tAux (some p) := (equivMatroidV M).injective (ms_mem_inEdges_head he')
      cases he_case : (equivMatroidE M).symm e' <;> simp [MatroidE.headV, he_case] at hh
      case auxHopToSink s j =>
        subst hh
        have he'eq : e' = equivMatroidE M (.auxHopToSink (some p) j) := (equivMatroidE M).symm.injective (by simpa using he_case)
        rw [he'eq]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      case dBottleneck p' =>
        subst p'
        have he'eq : e' = equivMatroidE M (.dBottleneck p) := (equivMatroidE M).symm.injective (by simpa using he_case)
        rw [he'eq]; exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
    have hle := hp.cond_anti (A := {0}) hsub
    linarith [hp.cond_nonneg {0} (sD p ∪ sED p), hsink (equivMatroidV M (.tAux (some p))) (by dsimp only [matroidDAG]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [MatroidV.isSink]⟩)]
  -- Secrecy constraints
  have hsecA : miSetFn hStar {0} (sX ∪ sY) = 0 := by
    rw [← htapA_eq]; exact htap (matroidTap M false) (Finset.mem_insert_self _ _)
  have hsecB : miSetFn hStar {0} (sP ∪ sQ) = 0 := by
    rw [← htapB_eq]; exact htap (matroidTap M true) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  -- Apply pure 5-step extraction theorem!
  have hextract := matroid_polymatroid_extraction M hLoopless hr_pos hStar hp
    {0} sX sY sP sQ sV sW sC sD sEC sED
    hwX hwY hwP hwQ hwV hwW hwC hwD hwEC hwED
    hdV hdW hdC hdD hdec0 hdecF hdecFi hdecC hdecD hsecA hsecB
  rw [h0] at hextract
  -- Project hStar onto the a coordinates (fun i => eIdx (.vBottleneck i))
  let fV : Fin a → Fin ((matroidDAG M).numE + 1) := fun i => eIdx (.vBottleneck i)
  have hfV_inj : Function.Injective fV := fun i₁ i₂ h =>
    MatroidE.vBottleneck.inj ((equivMatroidE M).injective (Fin.succ_injective _ h))
  have hV_Km : InAlmostEntropicCone a (fun S => hStar (S.image fV)) :=
    almostEntropic_comp_inj hKm fV hfV_inj
  have hV_dist : supDist M.rankReal (fun S => hStar (S.image fV)) ≤ 14 * (a : ℝ) * (((M.totalRank : ℝ) + 1) - R) := by
    rw [supDist_le_iff]; intro S
    have hbi : S.biUnion sV = S.image fV := by ext x; simp [sV, fV, eq_comm]
    rw [abs_sub_comm, ← hbi]
    exact hextract.2 S
  have hd_le : M.distToKm ≤ 14 * (a : ℝ) * (((M.totalRank : ℝ) + 1) - R) := by
    refine le_trans ?_ hV_dist
    unfold FiniteMatroid.distToKm distInf
    exact csInf_le ⟨0, by rintro _ ⟨u, _, rfl⟩; exact supDist_nonneg _ _⟩ ⟨_, hV_Km, rfl⟩
  have hdiv := (div_le_iff₀ h14a_pos).mpr (by linarith : M.distToKm ≤ (((M.totalRank : ℝ) + 1) - R) * (14 * (a : ℝ)))
  linarith

/-! ### 4. Theorem 2 Part 2: Perfect-Secrecy Achievability (`L - C_s^p(G_M) ≤ (r+1+2k)d / (1+d)`) -/

/-- Bitwise XOR on `Fin n → Bool`. -/
def bxor {n : ℕ} (x y : Fin n → Bool) : Fin n → Bool := fun i => xor (x i) (y i)

lemma bxor_assoc {n : ℕ} (x y z : Fin n → Bool) : bxor (bxor x y) z = bxor x (bxor y z) := by
  funext i; unfold bxor; cases x i <;> cases y i <;> cases z i <;> rfl

lemma bxor_comm {n : ℕ} (x y : Fin n → Bool) : bxor x y = bxor y x := by
  funext i; unfold bxor; cases x i <;> cases y i <;> rfl

lemma bxor_self {n : ℕ} (x : Fin n → Bool) : bxor x x = fun _ => false := by
  funext i; unfold bxor; cases x i <;> rfl

lemma bxor_false {n : ℕ} (x : Fin n → Bool) : bxor x (fun _ => false) = x := by
  funext i; unfold bxor; cases x i <;> rfl

lemma bxor_cancel_right {n : ℕ} (x y : Fin n → Bool) : bxor (bxor x y) y = x := by
  rw [bxor_assoc, bxor_self, bxor_false]

private lemma tendsto_matroid_eps (r k : ℕ) (d : ℝ) (hd : 0 ≤ d) :
    Tendsto (fun ε : ℝ => 1 + max 0 ((r : ℝ) - (1 + 2 * (k : ℝ)) * d - (2 + 4 * (k : ℝ)) * ε) / (1 + d + 2 * ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 + max 0 ((r : ℝ) - (1 + 2 * (k : ℝ)) * d) / (1 + d))) := by
  have h1d : (1 + d + 2 * (0 : ℝ)) ≠ 0 := by linarith
  have hc : ContinuousAt (fun ε : ℝ => 1 + max 0 ((r : ℝ) - (1 + 2 * (k : ℝ)) * d - (2 + 4 * (k : ℝ)) * ε) / (1 + d + 2 * ε)) 0 := by
    fun_prop (disch := assumption)
  have hval : 1 + max 0 ((r : ℝ) - (1 + 2 * (k : ℝ)) * d - (2 + 4 * (k : ℝ)) * 0) / (1 + d + 2 * 0) =
      1 + max 0 ((r : ℝ) - (1 + 2 * (k : ℝ)) * d) / (1 + d) := by simp
  exact (hval ▸ hc.tendsto).mono_left nhdsWithin_le_nhds

set_option maxHeartbeats 1200000 in
/-- **Theorem 2, Part 2:** For any loopless rank-`r` matroid `M` (`r ≥ 1`) with `d = M.distToKm`
and `k = M.depPairs.card`,
`((r + 1) : ℝ) - perfectSecrecyCap (matroidDAG M) ≤ ((r + 1 + 2 * k : ℕ) : ℝ) * d / (1 + d)`. -/
theorem theorem2_matroid_upper_bound {a : ℕ} (M : FiniteMatroid a)
    (hLoopless : M.IsLoopless) (hr_pos : 1 ≤ M.totalRank) :
    ((M.totalRank : ℝ) + 1) - perfectSecrecyCap (matroidDAG M) ≤
      ((M.totalRank + 1 + 2 * M.depPairs.card : ℕ) : ℝ) * M.distToKm / (1 + M.distToKm) := by
  classical
  have ha_pos : 0 < a := by
    rcases Nat.eq_zero_or_pos a with rfl | hpos
    · exfalso
      have : M.totalRank = 0 := by
        unfold FiniteMatroid.totalRank
        convert M.rank_empty
        ext x; exact Fin.elim0 x
      omega
    · exact hpos
  obtain ⟨hd_nn, u, huK, hu_dist⟩ := M.exists_nearest_in_Km
  set r : ℕ := M.totalRank
  set d : ℝ := M.distToKm
  set k : ℕ := M.depPairs.card
  -- Suffices to show 1 + max 0 (r - (1 + 2k) d) / (1 + d) ≤ perfectSecrecyCap (matroidDAG M)
  suffices hrate_lb : 1 + max 0 ((r : ℝ) - (1 + 2 * (k : ℝ)) * d) / (1 + d) ≤ perfectSecrecyCap (matroidDAG M) by
    have h1d : 0 < 1 + d := by linarith
    by_cases hsign : (1 + 2 * (k : ℝ)) * d ≤ (r : ℝ)
    · rw [max_eq_right (by linarith)] at hrate_lb
      have halg : (r : ℝ) - ((r : ℝ) - (1 + 2 * (k : ℝ)) * d) / (1 + d) =
          ((r + 1 + 2 * k : ℕ) : ℝ) * d / (1 + d) := by
        push_cast; field_simp [h1d.ne']; ring
      linarith
    · rw [max_eq_left (by linarith)] at hrate_lb
      rw [zero_div, add_zero] at hrate_lb
      have hlt : (r : ℝ) < (1 + 2 * (k : ℝ)) * d := not_le.mp hsign
      have halg : (r : ℝ) ≤ ((r + 1 + 2 * k : ℕ) : ℝ) * d / (1 + d) := by
        rw [le_div_iff₀ h1d]; push_cast; nlinarith
      linarith
  -- Show that for every ε > 0, 1 + max 0 (r - (1 + 2k) d - (2 + 4k) ε) / (1 + d + 2ε) ≤ perfectSecrecyCap (matroidDAG M)
  have hfor_eps : ∀ ε : ℝ, 0 < ε →
      1 + max 0 ((r : ℝ) - (1 + 2 * (k : ℝ)) * d - (2 + 4 * (k : ℝ)) * ε) / (1 + d + 2 * ε) ≤
      perfectSecrecyCap (matroidDAG M) := by
    intro ε hε
    -- Approximate u within ε by rational P' (denominator D₀) on Fin a → Fin K_alp
    obtain ⟨K_alp, hKalp_pos, D₀, hD₀_pos, num, P', hsum, hpmf, hP'_dist⟩ :=
      exists_rational_approx_of_almostEntropic' ha_pos huK hε
    set h' : Finset (Fin a) → ℝ := subsetEntropyVec P'
    -- For every q ≥ 1, let t = q * D₀; as q → ∞, (K_alp^a * log2 (t + 1)) / t → 0
    have hlim_err : Tendsto (fun q : ℕ => ((K_alp ^ a : ℕ) : ℝ) * log2 (((q * D₀ : ℕ) : ℝ) + 1) / ((q * D₀ : ℕ) : ℝ))
        atTop (nhds 0) := by
      have h0 : Tendsto (fun x : ℝ => Real.log (x + 1) / (x + 1)) atTop (nhds 0) := by
        have := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)).comp
          (tendsto_id.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
        simpa [Function.comp_def] using this
      have ht_top : Tendsto (fun q : ℕ => ((q * D₀ : ℕ) : ℝ)) atTop atTop := by
        have h1 : Tendsto (fun q : ℕ => (q : ℝ) * (D₀ : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_mul_const (Nat.cast_pos.mpr hD₀_pos)
        exact h1.congr fun q => by push_cast; rfl
      have hmul : Tendsto (fun q : ℕ => (((q * D₀ : ℕ) : ℝ) + 1) / ((q * D₀ : ℕ) : ℝ)) atTop (nhds 1) := by
        have hinv : Tendsto (fun q : ℕ => (1 : ℝ) / ((q * D₀ : ℕ) : ℝ)) atTop (nhds 0) := by
          have := tendsto_inv_atTop_zero.comp ht_top
          exact this.congr fun q => (one_div _).symm
        have h1add : Tendsto (fun q : ℕ => (1 : ℝ) + 1 / ((q * D₀ : ℕ) : ℝ)) atTop (nhds 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hinv
        refine h1add.congr' ?_
        filter_upwards [Filter.eventually_gt_atTop 0] with q hq
        have hne : ((q * D₀ : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.mul_pos hq hD₀_pos)).ne'
        field_simp
      have hcomp := (((h0.comp ht_top).mul hmul).div_const (Real.log 2)).const_mul ((K_alp ^ a : ℕ) : ℝ)
      have hcomp0 : Tendsto (fun q : ℕ => ((K_alp ^ a : ℕ) : ℝ) *
          (Real.log (((q * D₀ : ℕ) : ℝ) + 1) / (((q * D₀ : ℕ) : ℝ) + 1) *
            ((((q * D₀ : ℕ) : ℝ) + 1) / ((q * D₀ : ℕ) : ℝ)) / Real.log 2)) atTop (nhds 0) := by
        simpa using hcomp
      refine hcomp0.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop 0] with q hq
      have hne1 : ((q * D₀ : ℕ) : ℝ) + 1 ≠ 0 := by positivity
      unfold log2; field_simp
    -- For every q ≥ Q₀, we get a blocklength-n(q) zero-error perfect-secrecy code of rate 1 + b(q)/n(q)
    have hev_q : ∀ᶠ q : ℕ in atTop,
        0 < q ∧ ((K_alp ^ a : ℕ) : ℝ) * log2 (((q * D₀ : ℕ) : ℝ) + 1) ≤ ε * ((q * D₀ : ℕ) : ℝ) := by
      filter_upwards [Filter.eventually_gt_atTop 0, hlim_err.eventually (Iic_mem_nhds hε)] with q hq hle
      have htR : (0 : ℝ) < ((q * D₀ : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hq hD₀_pos)
      exact ⟨hq, (div_le_iff₀ htR).mp hle⟩
    -- Build single-code lower bound for any q satisfying hev_q
    have hcode_for_q : ∀ q : ℕ, 0 < q →
        ((K_alp ^ a : ℕ) : ℝ) * log2 (((q * D₀ : ℕ) : ℝ) + 1) ≤ ε * ((q * D₀ : ℕ) : ℝ) →
        let t := q * D₀
        let n := Nat.ceil ((t : ℝ) * (1 + d + 2 * ε))
        let b := min (r * n) (Nat.floor (max 0 ((t : ℝ) * ((r : ℝ) - (1 + 2 * (k : ℝ)) * d - (2 + 4 * (k : ℝ)) * ε))))
        ((b + n : ℕ) : ℝ) / (n : ℝ) ≤ perfectSecrecyCap (matroidDAG M) := by
      intro q hq hlog_eps t n b
      have ht_pos : 0 < t := Nat.mul_pos hq hD₀_pos
      have htR : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_pos
      have hn_pos : 0 < n := by
        have : (0 : ℝ) < (t : ℝ) * (1 + d + 2 * ε) := by positivity
        exact Nat.ceil_pos.mpr this
      have hL2 := lemma2_quasi_uniform (α := fun _ : Fin a => Fin K_alp) hD₀_pos hq P' num hsum hpmf
      have hP'_mem : P' ∈ typesSet (Fin a → Fin K_alp) ht_pos := rational_mem_typesSet hD₀_pos hq P' num hsum hpmf
      have hT_ne : (typeClass ht_pos P').Nonempty := by
        simp only [typesSet, Finset.mem_image, Finset.mem_univ, true_and] at hP'_mem
        obtain ⟨x₀, hx₀⟩ := hP'_mem; exact ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀⟩⟩
      let Q := uniformOnFinset (typeClass ht_pos P') hT_ne
      let proj (A : Finset (Fin a)) (x : Fin t → (Fin a → Fin K_alp)) : Fin t → ((i : A) → Fin K_alp) :=
        fun j i => x j i.1
      let Pmarg (A : Finset (Fin a)) : ProbDist ((i : A) → Fin K_alp) := P'.map (fun x (i : A) => x i.1)
      let Ht (A : Finset (Fin a)) : ℝ := shannonEntropy (Q.map (proj A))
      have hA_info := hL2.1
      have hfib_info := hL2.2
      -- |Ht A - t * u A| ≤ 2 * ε * t for all A
      have hHt_approx : ∀ A : Finset (Fin a), |Ht A - (t : ℝ) * u A| ≤ 2 * ε * (t : ℝ) := by
        intro A
        obtain ⟨_, _, hlo, hhi⟩ := hA_info A
        have hc : (Fintype.card ((i : A) → Fin K_alp) : ℝ) ≤ ((K_alp ^ a : ℕ) : ℝ) := by
          simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
          exact_mod_cast Nat.pow_le_pow_right hKalp_pos (le_trans (Finset.card_le_univ A) (by simp))
        have hlog_nn : 0 ≤ log2 ((t : ℝ) + 1) := by
          unfold log2; exact div_nonneg (Real.log_nonneg (by linarith)) (Real.log_pos one_lt_two).le
        have hlo' : (t : ℝ) * h' A - (Fintype.card ((i : A) → Fin K_alp) : ℝ) * log2 ((t : ℝ) + 1) ≤ Ht A := hlo
        have hhi' : Ht A ≤ (t : ℝ) * h' A := hhi
        have h1 : (t : ℝ) * h' A - ε * (t : ℝ) ≤ Ht A := by
          have : (Fintype.card ((i : A) → Fin K_alp) : ℝ) * log2 ((t : ℝ) + 1) ≤ ε * (t : ℝ) :=
            le_trans (mul_le_mul_of_nonneg_right hc hlog_nn) hlog_eps
          linarith
        have h2 := abs_le.mp (le_trans (abs_sub_le_supDist h' u A) hP'_dist)
        rw [abs_le]; constructor <;> nlinarith
      -- Embed each coordinate alphabet typeClass ht_pos (Pmarg {i}) into Fin n → Bool
      have hcoord_emb : ∀ i : Fin a,
          ∃ f : { y : Fin t → ((j : ({i} : Finset (Fin a))) → Fin K_alp) // y ∈ typeClass ht_pos (Pmarg {i}) } →
            (Fin n → Bool), Function.Injective f := by
        intro i
        obtain ⟨hAi, hQi, _, _⟩ := hA_info {i}
        have hcard_le : (typeClass ht_pos (Pmarg {i})).card ≤ 2 ^ n := by
          have hH_eq : Ht {i} = log2 ((typeClass ht_pos (Pmarg {i})).card : ℝ) := by
            unfold Ht; rw [hQi, shannonEntropy_uniformOnFinset]
          have hu_i : u {i} ≤ 1 + d := by
            have h1 := (abs_le.mp (le_trans (abs_sub_le_supDist M.rankReal u {i}) hu_dist.le)).1
            unfold FiniteMatroid.rankReal at h1; rw [hLoopless i] at h1; push_cast at h1; linarith
          have hlog_le : log2 ((typeClass ht_pos (Pmarg {i})).card : ℝ) ≤ (n : ℝ) := by
            have h1 := (abs_le.mp (hHt_approx {i})).2
            have h2 : (t : ℝ) * (1 + d + 2 * ε) ≤ (n : ℝ) := Nat.le_ceil _
            nlinarith
          have hpos : (0 : ℝ) < ((typeClass ht_pos (Pmarg {i})).card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hAi)
          have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
          unfold log2 at hlog_le
          have hexp := Real.exp_le_exp.mpr ((div_le_iff₀ hlog2).mp hlog_le)
          rw [Real.exp_log hpos] at hexp
          have hrhs : Real.exp ((n : ℝ) * Real.log 2) = ((2 ^ n : ℕ) : ℝ) := by
            rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]; push_cast; rfl
          rw [hrhs] at hexp; exact_mod_cast hexp
        have hcf : Fintype.card { y // y ∈ typeClass ht_pos (Pmarg {i}) } ≤ Fintype.card (Fin n → Bool) := by
          rw [Fintype.card_coe]; simp [hcard_le]
        exact Function.Embedding.nonempty_of_card_le hcf |>.elim fun emb => ⟨emb, emb.injective⟩
      choose embCoord hemb_inj using hcoord_emb
      -- Fiber conditioning across all k = M.depPairs.card pairs (i, J) ∈ M.depPairs
      let fiberCard (p : DepSub M) : ℕ :=
        (typeClass ht_pos (Pmarg ({p.1.1} ∪ p.1.2))).card / (typeClass ht_pos (Pmarg p.1.2)).card
      have hfib_rpow : ∀ p : DepSub M, (fiberCard p : ℝ) = (2 : ℝ) ^ (condSetFn Ht {p.1.1} p.1.2) := by
        intro p
        obtain ⟨hG_ne, _, _, _⟩ := hA_info p.1.2
        obtain ⟨g₀, hg₀⟩ := hG_ne
        have hmul := (hfib_info {p.1.1} p.1.2 g₀ hg₀).1
        have hGpos : 0 < (typeClass ht_pos (Pmarg p.1.2)).card := Finset.card_pos.mpr ⟨g₀, hg₀⟩
        have hdiv : ((typeClass ht_pos (Pmarg ({p.1.1} ∪ p.1.2))).filter
            (fun fg => (fun j (i : p.1.2) => fg j ⟨i.1, Finset.mem_union_right {p.1.1} i.2⟩) = g₀)).card = fiberCard p :=
          Nat.eq_div_of_mul_eq_left (Nat.ne_of_gt hGpos) hmul
        rw [← hdiv]; exact (hfib_info {p.1.1} p.1.2 g₀ hg₀).2
      have hfib_le_exp : ∀ p : DepSub M, condSetFn Ht {p.1.1} p.1.2 ≤ (t : ℝ) * (2 * d + 4 * ε) := by
        intro p
        have hdep := Finset.mem_filter.mp p.2
        have hrank_eq : M.rank ({p.1.1} ∪ p.1.2) = M.rank p.1.2 := by
          rw [Finset.singleton_union]; exact hdep.2.2.2.trans hdep.2.1.symm
        have hu1 := (abs_le.mp (le_trans (abs_sub_le_supDist M.rankReal u ({p.1.1} ∪ p.1.2)) hu_dist.le)).1
        have hu2 := (abs_le.mp (le_trans (abs_sub_le_supDist M.rankReal u p.1.2) hu_dist.le)).2
        have ht1 := (abs_le.mp (hHt_approx ({p.1.1} ∪ p.1.2))).2
        have ht2 := (abs_le.mp (hHt_approx p.1.2)).1
        unfold condSetFn FiniteMatroid.rankReal at *
        rw [hrank_eq] at hu1; nlinarith
      -- Pigeonhole to get nonempty retained subset S ⊆ typeClass ht_pos P'
      have hproj_in_T : ∀ (A : Finset (Fin a)) (x : Fin t → (Fin a → Fin K_alp)),
          x ∈ typeClass ht_pos P' → proj A x ∈ typeClass ht_pos (Pmarg A) := by
        intro A x hx
        simp only [typeClass, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        change empiricalType ht_pos ((fun v (i : A) => v i.1) ∘ x) = P'.map (fun v (i : A) => v i.1)
        rw [empiricalType_comp_map, hx]
      have hfib_idx : ∀ (p : DepSub M) (g : Fin t → ((j : p.1.2) → Fin K_alp)),
          g ∈ typeClass ht_pos (Pmarg p.1.2) →
          Nonempty ({ fg : Fin t → ((j : ({p.1.1} ∪ p.1.2 : Finset (Fin a))) → Fin K_alp) //
            fg ∈ typeClass ht_pos (Pmarg ({p.1.1} ∪ p.1.2)) ∧
            (fun l (j : p.1.2) => fg l ⟨j.1, Finset.mem_union_right {p.1.1} j.2⟩) = g } ≃ Fin (fiberCard p)) := by
        intro p g hg
        apply Fintype.card_eq.mp; rw [Fintype.card_fin]
        have hsub : Fintype.card { fg // fg ∈ typeClass ht_pos (Pmarg ({p.1.1} ∪ p.1.2)) ∧
            (fun l (j : p.1.2) => fg l ⟨j.1, Finset.mem_union_right {p.1.1} j.2⟩) = g } =
            ((typeClass ht_pos (Pmarg ({p.1.1} ∪ p.1.2))).filter
              (fun fg => (fun l (j : p.1.2) => fg l ⟨j.1, Finset.mem_union_right {p.1.1} j.2⟩) = g)).card := by
          rw [← Fintype.card_coe]; apply Fintype.card_congr
          exact
            { toFun := fun ⟨fg, h1, h2⟩ => ⟨fg, Finset.mem_filter.mpr ⟨h1, h2⟩⟩
              invFun := fun ⟨fg, h⟩ => ⟨fg, (Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        rw [hsub]
        have hmul := (hfib_info {p.1.1} p.1.2 g hg).1
        have hGpos : 0 < (typeClass ht_pos (Pmarg p.1.2)).card := Finset.card_pos.mpr ⟨g, hg⟩
        exact Nat.eq_div_of_mul_eq_left (Nat.ne_of_gt hGpos) hmul
      let idxOf (p : DepSub M) (g : Fin t → ((j : p.1.2) → Fin K_alp)) (hg : g ∈ typeClass ht_pos (Pmarg p.1.2)) :=
        Classical.choice (hfib_idx p g hg)
      let JointIdx := ∀ p : DepSub M, Fin (fiberCard p)
      let jointIndex (x : { x // x ∈ typeClass ht_pos P' }) : JointIdx :=
        fun p => idxOf p (proj p.1.2 x.1) (hproj_in_T _ x.1 x.2)
          ⟨proj ({p.1.1} ∪ p.1.2) x.1, hproj_in_T _ x.1 x.2, rfl⟩
      have hJne : (Finset.univ : Finset JointIdx).Nonempty := by
        obtain ⟨x₀, hx₀⟩ := hT_ne; exact ⟨jointIndex ⟨x₀, hx₀⟩, Finset.mem_univ _⟩
      obtain ⟨iStar, _, hiStar_max⟩ := Finset.exists_max_image (Finset.univ : Finset JointIdx)
        (fun i => ((Finset.univ : Finset { x // x ∈ typeClass ht_pos P' }).filter (fun x => jointIndex x = i)).card) hJne
      let SSet : Finset (Fin t → (Fin a → Fin K_alp)) :=
        ((Finset.univ : Finset { x // x ∈ typeClass ht_pos P' }).filter (fun x => jointIndex x = iStar)).map
          ⟨Subtype.val, Subtype.val_injective⟩
      have hSSet_sub : SSet ⊆ typeClass ht_pos P' := fun x hx => by
        rcases Finset.mem_map.mp hx with ⟨⟨y, hy⟩, _, rfl⟩; exact hy
      have hSSet_card : (typeClass ht_pos P').card ≤ SSet.card * Fintype.card JointIdx := by
        have hsum_fib : (typeClass ht_pos P').card =
            ∑ i : JointIdx, ((Finset.univ : Finset { x // x ∈ typeClass ht_pos P' }).filter (fun x => jointIndex x = i)).card := by
          simpa [Fintype.card_coe] using Finset.card_eq_sum_card_fiberwise (f := jointIndex)
            (s := (Finset.univ : Finset { x // x ∈ typeClass ht_pos P' }))
            (t := (Finset.univ : Finset JointIdx)) (fun _ _ => Finset.mem_univ _)
        rw [hsum_fib]
        calc ∑ i : JointIdx, _ ≤ ∑ _i : JointIdx, ((Finset.univ : Finset { x // x ∈ typeClass ht_pos P' }).filter
                (fun x => jointIndex x = iStar)).card := Finset.sum_le_sum fun i _ => hiStar_max i (Finset.mem_univ i)
          _ = Fintype.card JointIdx * SSet.card := by simp [SSet, Finset.card_map]
          _ = SSet.card * Fintype.card JointIdx := mul_comm _ _
      have hSSet_ne : SSet.Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.card_empty, zero_mul] at hSSet_card
        exact absurd hSSet_card (not_le.mpr (Finset.card_pos.mpr hT_ne))
      -- Bound 2^b ≤ SSet.card!
      have h2b_le_S : 2 ^ b ≤ SSet.card := by
        by_cases hpos_exp : 0 < (r : ℝ) - (1 + 2 * (k : ℝ)) * d - (2 + 4 * (k : ℝ)) * ε
        · have hb_le_fl : (b : ℝ) ≤ (t : ℝ) * ((r : ℝ) - (1 + 2 * (k : ℝ)) * d - (2 + 4 * (k : ℝ)) * ε) := by
            have h1 : b ≤ Nat.floor (max 0 ((t : ℝ) * ((r : ℝ) - (1 + 2 * (k : ℝ)) * d - (2 + 4 * (k : ℝ)) * ε))) :=
              min_le_right _ _
            have h2 : (b : ℝ) ≤ (Nat.floor (max 0 ((t : ℝ) * ((r : ℝ) - (1 + 2 * (k : ℝ)) * d - (2 + 4 * (k : ℝ)) * ε))) : ℝ) := by
              exact_mod_cast h1
            have h3 := Nat.floor_le (le_max_left (0 : ℝ) ((t : ℝ) * ((r : ℝ) - (1 + 2 * (k : ℝ)) * d - (2 + 4 * (k : ℝ)) * ε)))
            rw [max_eq_right (mul_nonneg htR.le hpos_exp.le)] at h2 h3
            linarith
          -- |typeClass ht_pos P'| = 2^(Ht univ) ≥ 2^(t(r - d - 2ε)) and |JointIdx| ≤ 2^(t(2kd + 4kε))
          obtain ⟨hUniv_ne, hQUniv, _, _⟩ := hA_info Finset.univ
          have hT_rpow : ((typeClass ht_pos P').card : ℝ) = (2 : ℝ) ^ (Ht Finset.univ) := by
            have hH : Ht Finset.univ = log2 ((typeClass ht_pos P').card : ℝ) := by
              have hcard_eq : (typeClass ht_pos P').card = (typeClass ht_pos (Pmarg Finset.univ)).card := by
                let eU : (Fin a → Fin K_alp) ≃ ((i : (Finset.univ : Finset (Fin a))) → Fin K_alp) :=
                  { toFun := fun v i => v i.1
                    invFun := fun v i => v ⟨i, Finset.mem_univ i⟩
                    left_inv := fun _ => rfl
                    right_inv := fun _ => rfl }
                refine Finset.card_bij (fun x _ => fun l i => x l i.1) ?_ ?_ ?_
                · intro x hx; simp only [typeClass, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
                  change empiricalType ht_pos (eU ∘ x) = P'.map eU; rw [empiricalType_comp_map, hx]
                · intro x₁ _ x₂ _ hEq; funext l i; exact congr_fun (congr_fun hEq l) ⟨i, Finset.mem_univ i⟩
                · intro y hy; refine ⟨fun l i => y l ⟨i, Finset.mem_univ i⟩, ?_, rfl⟩
                  simp only [typeClass, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
                  change empiricalType ht_pos (eU.symm ∘ y) = P'
                  rw [empiricalType_comp_map, hy]
                  apply probDist_ext; intro v; simp only [Pmarg, ProbDist.map]
                  trans (∑ w, ∑ x, if eU.symm w = v ∧ eU x = w then P'.pmf x else 0)
                  · refine Finset.sum_congr rfl fun w _ => ?_
                    by_cases h : eU.symm w = v
                    · simp only [h, true_and, ↓reduceIte]
                      refine Finset.sum_congr rfl fun x _ => by split_ifs <;> first | rfl | contradiction
                    · simp only [h, false_and, ↓reduceIte, Finset.sum_const_zero]
                  rw [Finset.sum_comm]
                  rw [Finset.sum_eq_single v]
                  · rw [Finset.sum_eq_single (eU v)]
                    · rw [if_pos ⟨eU.symm_apply_apply v, rfl⟩]
                    · intro w _ hw; rw [if_neg (fun h => hw h.2.symm)]
                    · intro h; exact absurd (Finset.mem_univ _) h
                  · intro x _ hx; refine Finset.sum_eq_zero fun w _ => by rw [if_neg (fun h => hx (by rw [← h.1, ← h.2]; exact eU.symm_apply_apply x))]
                  · intro h; exact absurd (Finset.mem_univ _) h
              unfold Ht; rw [hQUniv, shannonEntropy_uniformOnFinset, ← hcard_eq]
            rw [hH]; unfold log2
            rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
            have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
            have hpos : (0 : ℝ) < ((typeClass ht_pos P').card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hT_ne)
            have hsimp : Real.log 2 * (Real.log ((typeClass ht_pos P').card : ℝ) / Real.log 2) =
                Real.log ((typeClass ht_pos P').card : ℝ) := by field_simp
            rw [hsimp, Real.exp_log hpos]
          have hJ_le : (Fintype.card JointIdx : ℝ) ≤ (2 : ℝ) ^ ((t : ℝ) * (2 * (k : ℝ) * d + 4 * (k : ℝ) * ε)) := by
            simp only [JointIdx, Fintype.card_pi, Fintype.card_fin, Nat.cast_prod]
            simp_rw [hfib_rpow]
            rw [← Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]
            refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
            calc ∑ p : DepSub M, condSetFn Ht {p.1.1} p.1.2
                ≤ ∑ _p : DepSub M, ((t : ℝ) * (2 * d + 4 * ε)) := Finset.sum_le_sum fun p _ => hfib_le_exp p
              _ = (k : ℝ) * ((t : ℝ) * (2 * d + 4 * ε)) := by simp [k, Fintype.card_coe]
              _ = (t : ℝ) * (2 * (k : ℝ) * d + 4 * (k : ℝ) * ε) := by ring
          have hu_univ : (r : ℝ) - d ≤ u Finset.univ := by
            have h1 := (abs_le.mp (le_trans (abs_sub_le_supDist M.rankReal u Finset.univ) hu_dist.le)).2
            unfold FiniteMatroid.rankReal at h1
            change (r : ℝ) - u Finset.univ ≤ d at h1
            linarith
          have hHt_univ : (t : ℝ) * ((r : ℝ) - d - 2 * ε) ≤ Ht Finset.univ := by
            have h1 := (abs_le.mp (hHt_approx Finset.univ)).1; nlinarith
          have h2b_le_R : ((2 ^ b : ℕ) : ℝ) ≤ (SSet.card : ℝ) := by
            have hJpos : (0 : ℝ) < (Fintype.card JointIdx : ℝ) := by
              have : 0 < Fintype.card JointIdx := Fintype.card_pos_iff.mpr ⟨iStar⟩; exact_mod_cast this
            have hS_ge : ((typeClass ht_pos P').card : ℝ) / (Fintype.card JointIdx : ℝ) ≤ (SSet.card : ℝ) := by
              rw [div_le_iff₀ hJpos]; exact_mod_cast hSSet_card
            have hpow_le : ((2 ^ b : ℕ) : ℝ) ≤ (2 : ℝ) ^ (Ht Finset.univ) / (2 : ℝ) ^ ((t : ℝ) * (2 * (k : ℝ) * d + 4 * (k : ℝ) * ε)) := by
              rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
              refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
              nlinarith
            calc ((2 ^ b : ℕ) : ℝ)
                ≤ (2 : ℝ) ^ (Ht Finset.univ) / (2 : ℝ) ^ ((t : ℝ) * (2 * (k : ℝ) * d + 4 * (k : ℝ) * ε)) := hpow_le
              _ ≤ ((typeClass ht_pos P').card : ℝ) / (Fintype.card JointIdx : ℝ) := by
                  rw [hT_rpow]; exact div_le_div_of_nonneg_left (Real.rpow_nonneg (by norm_num) _) hJpos hJ_le
              _ ≤ (SSet.card : ℝ) := hS_ge
          exact_mod_cast h2b_le_R
        · have hb0 : b = 0 := by
            have hfl : Nat.floor (max 0 ((t : ℝ) * ((r : ℝ) - (1 + 2 * (k : ℝ)) * d - (2 + 4 * (k : ℝ)) * ε))) = 0 := by
              rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos htR.le (not_lt.mp hpos_exp))]; simp
            simp [b, hfl]
          rw [hb0, pow_zero]; exact Finset.one_le_card.mpr hSSet_ne
      -- Determinism on SSet for every (i, J) ∈ M.depPairs, hence for every basis F
      have hSSet_dep : ∀ (p : DepSub M) (x₁ x₂ : Fin t → (Fin a → Fin K_alp)),
          x₁ ∈ SSet → x₂ ∈ SSet → proj p.1.2 x₁ = proj p.1.2 x₂ → proj {p.1.1} x₁ = proj {p.1.1} x₂ := by
        intro p x₁ x₂ hx₁ hx₂ hJeq
        have hx₁T := hSSet_sub hx₁; have hx₂T := hSSet_sub hx₂
        have hi1 : jointIndex ⟨x₁, hx₁T⟩ = iStar := by
          rcases Finset.mem_map.mp hx₁ with ⟨⟨y, hy⟩, hyf, rfl⟩; exact (Finset.mem_filter.mp hyf).2
        have hi2 : jointIndex ⟨x₂, hx₂T⟩ = iStar := by
          rcases Finset.mem_map.mp hx₂ with ⟨⟨y, hy⟩, hyf, rfl⟩; exact (Finset.mem_filter.mp hyf).2
        have hiEq := (congr_fun hi1 p).trans (congr_fun hi2 p).symm
        let g := proj p.1.2 x₁
        have hfg : proj ({p.1.1} ∪ p.1.2) x₁ = proj ({p.1.1} ∪ p.1.2) x₂ := by
          have harg : (⟨proj ({p.1.1} ∪ p.1.2) x₁, hproj_in_T _ x₁ hx₁T, rfl⟩ :
              { fg // fg ∈ typeClass ht_pos (Pmarg ({p.1.1} ∪ p.1.2)) ∧
                (fun l (j : p.1.2) => fg l ⟨j.1, Finset.mem_union_right {p.1.1} j.2⟩) = g }) =
              ⟨proj ({p.1.1} ∪ p.1.2) x₂, hproj_in_T _ x₂ hx₂T, hJeq.symm⟩ := by
            apply (idxOf p g (hproj_in_T _ x₁ hx₁T)).injective
            dsimp only [jointIndex] at hiEq
            have htr : idxOf p (proj p.1.2 x₂) (hproj_in_T _ x₂ hx₂T)
                ⟨proj ({p.1.1} ∪ p.1.2) x₂, hproj_in_T _ x₂ hx₂T, rfl⟩ =
                idxOf p g (hproj_in_T _ x₁ hx₁T) ⟨proj ({p.1.1} ∪ p.1.2) x₂, hproj_in_T _ x₂ hx₂T, hJeq.symm⟩ := by
              dsimp only [g]
              generalize_proofs hp1 hp2; revert hp1 hp2; rw [← hJeq]; intros; rfl
            exact hiEq.trans htr
          exact congr_arg Subtype.val harg
        funext l ⟨j, hj⟩; have : j = p.1.1 := Finset.mem_singleton.mp hj; subst this
        exact congr_fun (congr_fun hfg l) ⟨p.1.1, Finset.mem_union_left _ (Finset.mem_singleton_self _)⟩
      have hSSet_basis : ∀ (F : BasisSub M) (x₁ x₂ : Fin t → (Fin a → Fin K_alp)),
          x₁ ∈ SSet → x₂ ∈ SSet → proj F.1 x₁ = proj F.1 x₂ → x₁ = x₂ := by
        intro F x₁ x₂ hx₁ hx₂ hFeq
        funext l i
        by_cases hiF : i ∈ F.1
        · exact congr_fun (congr_fun hFeq l) ⟨i, hiF⟩
        · have hp : (i, F.1) ∈ M.depPairs := M.depPairs_of_basis F.2 hiF
          have h1 := hSSet_dep ⟨(i, F.1), hp⟩ x₁ x₂ hx₁ hx₂ hFeq
          exact congr_fun (congr_fun h1 l) ⟨i, Finset.mem_singleton_self i⟩
      -- Fix injection v : (Fin b → Bool) ↪ SSet
      have hv_emb : Nonempty ((Fin b → Bool) ↪ { x // x ∈ SSet }) :=
        Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_coe]; simp [h2b_le_S])
      let vEmb : (Fin b → Bool) ↪ { x // x ∈ SSet } := Classical.choice hv_emb
      -- Helper to split/join Fin b → Bool into r chunks of Fin n → Bool (since b ≤ r * n)
      have hb_le_rn : b ≤ r * n := min_le_left _ _
      let packChunk (x : Fin b → Bool) (j : Fin r) : Fin n → Bool := fun l =>
        let idx := j.1 * n + l.1
        if h : idx < b then x ⟨idx, h⟩ else false
      let unpackChunk (chunks : Fin r → (Fin n → Bool)) : Fin b → Bool := fun idx =>
        chunks ⟨idx.1 / n, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact lt_of_lt_of_le idx.2 hb_le_rn)⟩
          ⟨idx.1 % n, Nat.mod_lt _ hn_pos⟩
      have hunpack_pack : ∀ x : Fin b → Bool, unpackChunk (packChunk x) = x := by
        intro x; funext idx
        simp only [unpackChunk, packChunk]
        have hdivmod : idx.1 / n * n + idx.1 % n = idx.1 := by rw [mul_comm]; exact Nat.div_add_mod idx.1 n
        have hlt : idx.1 / n * n + idx.1 % n < b := by rw [hdivmod]; exact idx.2
        simp only [hlt, ↓reduceDIte]
        congr 1; exact Fin.ext hdivmod
      have hpack_xor : ∀ (x y : Fin b → Bool) (j : Fin r),
          packChunk (bxor x y) j = bxor (packChunk x j) (packChunk y j) := by
        intro x y j; funext l; simp only [packChunk, bxor]
        split_ifs <;> rfl
      -- Coordinate encoding v_i(x) ∈ Fin n → Bool
      let vCoord (i : Fin a) (x : Fin b → Bool) : Fin n → Bool :=
        embCoord i ⟨proj {i} (vEmb x).1, hproj_in_T {i} (vEmb x).1 (hSSet_sub (vEmb x).2)⟩
      -- Deterministic φ_{iJ} on Fin n → Bool tuples
      let phiDep (p : DepSub M) (vJ : { j : Fin a // j ∈ p.1.2 } → (Fin n → Bool)) : Fin n → Bool :=
        if h : ∃ x : Fin b → Bool, ∀ j : { j : Fin a // j ∈ p.1.2 }, vCoord j.1 x = vJ j then
          vCoord p.1.1 (Classical.choose h)
        else fun _ => false
      have hphiDep_eq : ∀ (p : DepSub M) (x : Fin b → Bool),
          phiDep p (fun j => vCoord j.1 x) = vCoord p.1.1 x := by
        intro p x
        have hex : ∃ x' : Fin b → Bool, ∀ j : { j : Fin a // j ∈ p.1.2 }, vCoord j.1 x' = vCoord j.1 x :=
          ⟨x, fun _ => rfl⟩
        simp only [phiDep, hex, ↓reduceDIte]
        set x' := Classical.choose hex
        have hmatch := Classical.choose_spec hex
        have hJeq : proj p.1.2 (vEmb x').1 = proj p.1.2 (vEmb x).1 := by
          funext l ⟨j, hj⟩
          have hj_eq := hemb_inj j (hmatch ⟨j, hj⟩)
          exact congr_fun (congr_fun (congr_arg Subtype.val hj_eq) l) ⟨j, Finset.mem_singleton_self j⟩
        have hieq := hSSet_dep p (vEmb x').1 (vEmb x).1 (vEmb x').2 (vEmb x).2 hJeq
        unfold vCoord; congr 1; exact Subtype.ext hieq
      -- Construct the blocklength-n XOR one-time-pad WiretapCode on matroidDAG M
      -- Message K = 2^(b + n) ≃ (Fin b → Bool) × (Fin n → Bool); Rand = 2^(b + n) ≃ (Fin b → Bool) × (Fin n → Bool)
      let eMsg : Fin (2 ^ (b + n)) ≃ (Fin b → Bool) × (Fin n → Bool) :=
        (Fintype.equivFinOfCardEq (by simp [pow_add])).symm
      let getE {v : MatroidV M}
          (yIn : (e' : Fin (matroidDAG M).numE) → (matroidDAG M).head e' = equivMatroidV M v → Fin n → Bool)
          (e' : MatroidE M) (he' : e'.headV = v) : Fin n → Bool :=
        yIn (equivMatroidE M e') (by dsimp only [matroidDAG]; rw [Equiv.symm_apply_apply, he'])
      let relayFn (e0 : MatroidE M) :
          ((e' : Fin (matroidDAG M).numE) → (matroidDAG M).head e' = equivMatroidV M e0.tailV → Fin n → Bool) →
          Fin n → Bool :=
        match e0 with
        | .auxHopToSink s j => fun yIn => getE yIn (.srcToAuxHop s j) rfl
        | .tapToT0 isB j => fun yIn => getE yIn (.srcToTap isB j) rfl
        | .xToVRelay j _ => fun yIn => getE yIn (.srcToTap false j.castSucc) rfl
        | .vBottleneck i => fun yIn =>
          vCoord i (unpackChunk fun j => getE yIn (.xToVRelay j i) rfl)
        | .vToWRelay i => fun yIn => getE yIn (.vBottleneck i) rfl
        | .yToWRelay _ => fun yIn => getE yIn (.srcToTap false (Fin.last M.totalRank)) rfl
        | .wBottleneck i => fun yIn =>
          bxor (getE yIn (.vToWRelay i) rfl) (getE yIn (.yToWRelay i) rfl)
        | .bToBasis j _ => fun yIn => getE yIn (.srcToTap true j) rfl
        | .yToBasis _ => fun yIn => getE yIn (.srcToTap false (Fin.last M.totalRank)) rfl
        | .vToBasis _ i => fun yIn => getE yIn (.vBottleneck i.1) rfl
        | .bToSwap j _ => fun yIn => getE yIn (.srcToTap true j) rfl
        | .yToSwap _ => fun yIn => getE yIn (.srcToTap false (Fin.last M.totalRank)) rfl
        | .vToSwap _ j => fun yIn => getE yIn (.vBottleneck j.1) rfl
        | .wToSwap p => fun yIn => getE yIn (.wBottleneck p.1.2) rfl
        | .yToVC => fun yIn => getE yIn (.srcToTap false (Fin.last M.totalRank)) rfl
        | .qToVC => fun yIn => getE yIn (.srcToTap true (Fin.last M.totalRank)) rfl
        | .cBottleneck => fun yIn =>
          bxor (getE yIn .yToVC rfl) (getE yIn .qToVC rfl)
        | .wToVDep p => fun yIn => getE yIn (.wBottleneck p.1.1) rfl
        | .vToVDep _ j => fun yIn => getE yIn (.vBottleneck j.1) rfl
        | .qToVDep _ => fun yIn => getE yIn (.srcToTap true (Fin.last M.totalRank)) rfl
        | .dBottleneck p => fun yIn =>
          let wVal := getE yIn (.wToVDep p) rfl
          let vJVal : { j : Fin a // j ∈ p.1.2 } → (Fin n → Bool) := fun j => getE yIn (.vToVDep p j) rfl
          let qVal := getE yIn (.qToVDep p) rfl
          bxor (bxor wVal (phiDep p vJVal)) qVal
        | .srcToTap _ _ => fun _ => fun _ => false
        | .srcToAuxHop _ _ => fun _ => fun _ => false
      let decFn (v0 : MatroidV M) :
          ((e' : Fin (matroidDAG M).numE) → (matroidDAG M).head e' = equivMatroidV M v0 → Fin n → Bool) →
          Fin (2 ^ (b + n)) :=
        match v0 with
        | .t0 => fun yIn =>
          let xPad := unpackChunk fun j => getE yIn (.tapToT0 false j.castSucc) rfl
          let yPad := getE yIn (.tapToT0 false (Fin.last M.totalRank)) rfl
          let pVal := unpackChunk fun j => getE yIn (.tapToT0 true j.castSucc) rfl
          let qVal := getE yIn (.tapToT0 true (Fin.last M.totalRank)) rfl
          eMsg.symm (bxor pVal xPad, bxor qVal yPad)
        | .tBasis F => fun yIn =>
          let pVal := unpackChunk fun j => getE yIn (.bToBasis j.castSucc F) rfl
          let qVal := getE yIn (.bToBasis (Fin.last M.totalRank) F) rfl
          let yPad := getE yIn (.yToBasis F) rfl
          let vF : { i : Fin a // i ∈ F.1 } → (Fin n → Bool) := fun i => getE yIn (.vToBasis F i) rfl
          let xPad : Fin b → Bool :=
            if h : ∃ x : Fin b → Bool, ∀ i : { i : Fin a // i ∈ F.1 }, vCoord i.1 x = vF i then
              Classical.choose h else fun _ => false
          eMsg.symm (bxor pVal xPad, bxor qVal yPad)
        | .tSwap p => fun yIn =>
          let pVal := unpackChunk fun j => getE yIn (.bToSwap j.castSucc p) rfl
          let qVal := getE yIn (.bToSwap (Fin.last M.totalRank) p) rfl
          let yPad := getE yIn (.yToSwap p) rfl
          let wVal := getE yIn (.wToSwap p) rfl
          let viVal := bxor wVal yPad
          let vF : { j : Fin a // j ∈ p.1.1 } → (Fin n → Bool) := fun j =>
            if hj : j.1 = p.1.2 then viVal
            else getE yIn (.vToSwap p ⟨j.1, Finset.mem_erase.mpr ⟨hj, j.2⟩⟩) rfl
          let xPad : Fin b → Bool :=
            if h : ∃ x : Fin b → Bool, ∀ j : { j : Fin a // j ∈ p.1.1 }, vCoord j.1 x = vF j then
              Classical.choose h else fun _ => false
          eMsg.symm (bxor pVal xPad, bxor qVal yPad)
        | .tAux none => fun yIn =>
          let m1 := unpackChunk fun j => getE yIn (.auxHopToSink none j) rfl
          let m2 := getE yIn .cBottleneck rfl
          eMsg.symm (m1, m2)
        | .tAux (some p) => fun yIn =>
          let m1 := unpackChunk fun j => getE yIn (.auxHopToSink (some p) j) rfl
          let m2 := getE yIn (.dBottleneck p) rfl
          eMsg.symm (m1, m2)
        | _ => fun _ => ⟨0, Nat.pow_pos (by omega)⟩
      let code : WiretapCode (matroidDAG M) n (2 ^ (b + n)) :=
        { K_pos := Nat.pow_pos (by omega)
          numRand := 2 ^ (b + n)
          numRand_pos := Nat.pow_pos (by omega)
          randDist := ProbDist.uniform
          sourceEnc := fun m r e _ =>
            let msg := eMsg m; let pad := eMsg r
            match (equivMatroidE M).symm e with
            | .srcToTap false j =>
              Fin.lastCases pad.2 (fun j' => packChunk pad.1 j') j
            | .srcToTap true j =>
              Fin.lastCases (bxor msg.2 pad.2) (fun j' => packChunk (bxor msg.1 pad.1) j') j
            | .srcToAuxHop _ j => packChunk msg.1 j
            | _ => fun _ => false
          relay := fun e _ yIn => relayFn ((equivMatroidE M).symm e) (fun e' he' => yIn e' he')
          dec := fun v _ yIn => decFn ((equivMatroidV M).symm v) (fun e' he' => yIn e' (by
            rw [he']; exact (equivMatroidV M).apply_symm_apply v)) }
      -- Compute exact edge evaluations for code (without ever unfolding `code`!)
      have heval_src : ∀ (m rIdx : Fin (2 ^ (b + n))) (e : MatroidE M) (hs : e.tailV = .src),
          code.evalEdge m rIdx (equivMatroidE M e) = code.sourceEnc m rIdx (equivMatroidE M e) (by simp [matroidDAG, hs]) := by
        intro m rIdx e hs
        exact WiretapCode.evalEdge_source code m rIdx (equivMatroidE M e) (by simp [matroidDAG, hs])
      have hrel : ∀ (m rIdx : Fin (2 ^ (b + n))) (e0 : MatroidE M) (hns : e0.tailV ≠ .src),
          code.evalEdge m rIdx (equivMatroidE M e0) =
            relayFn e0 (fun e' _ => code.evalEdge m rIdx e') := by
        intro m rIdx e0 hns
        rw [WiretapCode.evalEdge_relay code m rIdx (equivMatroidE M e0) (by simp [matroidDAG, hns])]
        have hstep : code.relay (equivMatroidE M e0) (by simp [matroidDAG, hns])
            (fun e' _ => code.evalEdge m rIdx e') =
            relayFn ((equivMatroidE M).symm (equivMatroidE M e0)) (fun e' _ => code.evalEdge m rIdx e') := rfl
        rw [hstep]
        clear hstep hns
        have hEq : (equivMatroidE M).symm (equivMatroidE M e0) = e0 := (equivMatroidE M).symm_apply_apply e0
        generalize (equivMatroidE M).symm (equivMatroidE M e0) = e1 at hEq ⊢
        subst hEq; rfl
      have heval_vBot : ∀ m rIdx i,
          code.evalEdge m rIdx (equivMatroidE M (.vBottleneck i)) = vCoord i (eMsg rIdx).1 := by
        intro m rIdx i
        rw [hrel m rIdx (.vBottleneck i) (by simp [MatroidE.tailV])]
        dsimp only [relayFn, getE]
        have hx : (fun j : Fin r => code.evalEdge m rIdx (equivMatroidE M (.xToVRelay j i))) =
            packChunk (eMsg rIdx).1 := by
          funext j
          rw [hrel m rIdx (.xToVRelay j i) (by simp [MatroidE.tailV])]
          dsimp only [relayFn, getE]
          rw [heval_src m rIdx (.srcToTap false j.castSucc) rfl]
          simp [code]
        rw [hx, hunpack_pack]
      have heval_wBot : ∀ m rIdx i,
          code.evalEdge m rIdx (equivMatroidE M (.wBottleneck i)) = bxor (vCoord i (eMsg rIdx).1) (eMsg rIdx).2 := by
        intro m rIdx i
        rw [hrel m rIdx (.wBottleneck i) (by simp [MatroidE.tailV])]
        dsimp only [relayFn, getE]
        have hv : code.evalEdge m rIdx (equivMatroidE M (.vToWRelay i)) = vCoord i (eMsg rIdx).1 := by
          rw [hrel m rIdx (.vToWRelay i) (by simp [MatroidE.tailV])]; exact heval_vBot m rIdx i
        have hy : code.evalEdge m rIdx (equivMatroidE M (.yToWRelay i)) = (eMsg rIdx).2 := by
          rw [hrel m rIdx (.yToWRelay i) (by simp [MatroidE.tailV])]
          dsimp only [relayFn, getE]
          rw [heval_src m rIdx (.srcToTap false (Fin.last M.totalRank)) rfl]; simp [code]
        rw [hv, hy]
      have heval_cBot : ∀ m rIdx,
          code.evalEdge m rIdx (equivMatroidE M .cBottleneck) = (eMsg m).2 := by
        intro m rIdx
        rw [hrel m rIdx .cBottleneck (by simp [MatroidE.tailV])]
        dsimp only [relayFn, getE]
        have hy : code.evalEdge m rIdx (equivMatroidE M .yToVC) = (eMsg rIdx).2 := by
          rw [hrel m rIdx .yToVC (by simp [MatroidE.tailV])]
          dsimp only [relayFn, getE]
          rw [heval_src m rIdx (.srcToTap false (Fin.last M.totalRank)) rfl]; simp [code]
        have hq : code.evalEdge m rIdx (equivMatroidE M .qToVC) = bxor (eMsg m).2 (eMsg rIdx).2 := by
          rw [hrel m rIdx .qToVC (by simp [MatroidE.tailV])]
          dsimp only [relayFn, getE]
          rw [heval_src m rIdx (.srcToTap true (Fin.last M.totalRank)) rfl]; simp [code]
        rw [hy, hq, bxor_comm (eMsg rIdx).2, bxor_cancel_right]
      have heval_dBot : ∀ m rIdx p,
          code.evalEdge m rIdx (equivMatroidE M (.dBottleneck p)) = (eMsg m).2 := by
        intro m rIdx p
        rw [hrel m rIdx (.dBottleneck p) (by simp [MatroidE.tailV])]
        dsimp only [relayFn, getE]
        have hw : code.evalEdge m rIdx (equivMatroidE M (.wToVDep p)) = bxor (vCoord p.1.1 (eMsg rIdx).1) (eMsg rIdx).2 := by
          rw [hrel m rIdx (.wToVDep p) (by simp [MatroidE.tailV])]; exact heval_wBot m rIdx p.1.1
        have hvJ : (fun j : { j : Fin a // j ∈ p.1.2 } => code.evalEdge m rIdx (equivMatroidE M (.vToVDep p j))) =
            fun j => vCoord j.1 (eMsg rIdx).1 := by
          funext j
          rw [hrel m rIdx (.vToVDep p j) (by simp [MatroidE.tailV])]; exact heval_vBot m rIdx j.1
        have hq : code.evalEdge m rIdx (equivMatroidE M (.qToVDep p)) = bxor (eMsg m).2 (eMsg rIdx).2 := by
          rw [hrel m rIdx (.qToVDep p) (by simp [MatroidE.tailV])]
          dsimp only [relayFn, getE]
          rw [heval_src m rIdx (.srcToTap true (Fin.last M.totalRank)) rfl]; simp [code]
        rw [hw, hvJ, hphiDep_eq, hq, bxor_comm (vCoord p.1.1 (eMsg rIdx).1) (eMsg rIdx).2,
            bxor_cancel_right, bxor_comm (eMsg rIdx).2, bxor_cancel_right]
      -- Verify zero decoding error at every sink
      have herr_zero : ∀ v (hv : v ∈ (matroidDAG M).sinks), code.sinkErrorProb v hv = 0 := by
        intro v hv
        obtain ⟨v0, rfl⟩ := (equivMatroidV M).surjective v
        unfold WiretapCode.sinkErrorProb
        refine Finset.sum_eq_zero fun ⟨m, rIdx⟩ _ => ?_
        have hdec_step : code.decodeAt (equivMatroidV M v0) hv m rIdx =
            decFn v0 (fun e' _ => code.evalEdge m rIdx e') := by
          have h1 : code.decodeAt (equivMatroidV M v0) hv m rIdx =
              decFn ((equivMatroidV M).symm (equivMatroidV M v0)) (fun e' _ => code.evalEdge m rIdx e') := rfl
          rw [h1]
          have hEq : (equivMatroidV M).symm (equivMatroidV M v0) = v0 := (equivMatroidV M).symm_apply_apply v0
          revert hv h1
          generalize (equivMatroidV M).symm (equivMatroidV M v0) = v1 at hEq ⊢
          subst hEq; intros; rfl
        have hdec : code.decodeAt (equivMatroidV M v0) hv m rIdx = m := by
          rw [hdec_step]
          have hbasis_rec : ∀ (F : BasisSub M) (x : Fin b → Bool),
              (if h : ∃ x' : Fin b → Bool, ∀ i : { i : Fin a // i ∈ F.1 }, vCoord i.1 x' = vCoord i.1 x then
                Classical.choose h else fun _ => false) = x := by
            intro F x
            have hex : ∃ x' : Fin b → Bool, ∀ i : { i : Fin a // i ∈ F.1 }, vCoord i.1 x' = vCoord i.1 x := ⟨x, fun _ => rfl⟩
            simp only [hex, ↓reduceDIte]
            have hmatch := Classical.choose_spec hex
            have hFeq : proj F.1 (vEmb (Classical.choose hex)).1 = proj F.1 (vEmb x).1 := by
              funext l ⟨i, hi⟩
              have hi_eq := hemb_inj i (hmatch ⟨i, hi⟩)
              exact congr_fun (congr_fun (congr_arg Subtype.val hi_eq) l) ⟨i, Finset.mem_singleton_self i⟩
            exact vEmb.injective (Subtype.ext (hSSet_basis F _ _ (vEmb _).2 (vEmb _).2 hFeq))
          have hsink_v : v0.isSink = true := by
            dsimp only [matroidDAG] at hv
            have h1 := (Finset.mem_filter.mp hv).2
            rwa [Equiv.symm_apply_apply] at h1
          cases v0
          · simp [MatroidV.isSink] at hsink_v
          · simp [MatroidV.isSink] at hsink_v
          · simp [MatroidV.isSink] at hsink_v
          · simp [MatroidV.isSink] at hsink_v
          · simp [MatroidV.isSink] at hsink_v
          · simp [MatroidV.isSink] at hsink_v
          · simp [MatroidV.isSink] at hsink_v
          · simp [MatroidV.isSink] at hsink_v
          · simp [MatroidV.isSink] at hsink_v
          · -- t0
            dsimp only [decFn, getE]
            have h1 : (fun j : Fin r => code.evalEdge m rIdx (equivMatroidE M (.tapToT0 false j.castSucc))) = packChunk (eMsg rIdx).1 := by
              funext j; rw [hrel m rIdx (.tapToT0 false j.castSucc) (by simp [MatroidE.tailV])]; dsimp only [relayFn, getE]; rw [heval_src m rIdx _ rfl]; simp [code]
            have h2 : code.evalEdge m rIdx (equivMatroidE M (.tapToT0 false (Fin.last M.totalRank))) = (eMsg rIdx).2 := by
              rw [hrel m rIdx (.tapToT0 false (Fin.last M.totalRank)) (by simp [MatroidE.tailV])]; dsimp only [relayFn, getE]; rw [heval_src m rIdx _ rfl]; simp [code]
            have h3 : (fun j : Fin r => code.evalEdge m rIdx (equivMatroidE M (.tapToT0 true j.castSucc))) = packChunk (bxor (eMsg m).1 (eMsg rIdx).1) := by
              funext j; rw [hrel m rIdx (.tapToT0 true j.castSucc) (by simp [MatroidE.tailV])]; dsimp only [relayFn, getE]; rw [heval_src m rIdx _ rfl]; simp [code]
            have h4 : code.evalEdge m rIdx (equivMatroidE M (.tapToT0 true (Fin.last M.totalRank))) = bxor (eMsg m).2 (eMsg rIdx).2 := by
              rw [hrel m rIdx (.tapToT0 true (Fin.last M.totalRank)) (by simp [MatroidE.tailV])]; dsimp only [relayFn, getE]; rw [heval_src m rIdx _ rfl]; simp [code]
            simp only [h1, h2, h3, h4, hunpack_pack, bxor_cancel_right, Prod.mk.eta, Equiv.symm_apply_apply]
          · -- tBasis F
            rename_i F
            dsimp only [decFn, getE]
            have h1 : (fun j : Fin r => code.evalEdge m rIdx (equivMatroidE M (.bToBasis j.castSucc F))) = packChunk (bxor (eMsg m).1 (eMsg rIdx).1) := by
              funext j; rw [hrel m rIdx (.bToBasis j.castSucc F) (by simp [MatroidE.tailV])]; dsimp only [relayFn, getE]; rw [heval_src m rIdx _ rfl]; simp [code]
            have h2 : code.evalEdge m rIdx (equivMatroidE M (.bToBasis (Fin.last M.totalRank) F)) = bxor (eMsg m).2 (eMsg rIdx).2 := by
              rw [hrel m rIdx (.bToBasis (Fin.last M.totalRank) F) (by simp [MatroidE.tailV])]; dsimp only [relayFn, getE]; rw [heval_src m rIdx _ rfl]; simp [code]
            have h3 : code.evalEdge m rIdx (equivMatroidE M (.yToBasis F)) = (eMsg rIdx).2 := by
              rw [hrel m rIdx (.yToBasis F) (by simp [MatroidE.tailV])]; dsimp only [relayFn, getE]; rw [heval_src m rIdx _ rfl]; simp [code]
            have h4 : ∀ i : { i : Fin a // i ∈ F.1 }, code.evalEdge m rIdx (equivMatroidE M (.vToBasis F i)) = vCoord i.1 (eMsg rIdx).1 := by
              intro i; rw [hrel m rIdx (.vToBasis F i) (by simp [MatroidE.tailV])]; exact heval_vBot m rIdx i.1
            simp only [h1, h2, h3, h4, hunpack_pack, hbasis_rec F, bxor_cancel_right, Prod.mk.eta, Equiv.symm_apply_apply]
          · -- tSwap p
            rename_i p
            dsimp only [decFn, getE]
            have h1 : (fun j : Fin r => code.evalEdge m rIdx (equivMatroidE M (.bToSwap j.castSucc p))) = packChunk (bxor (eMsg m).1 (eMsg rIdx).1) := by
              funext j; rw [hrel m rIdx (.bToSwap j.castSucc p) (by simp [MatroidE.tailV])]; dsimp only [relayFn, getE]; rw [heval_src m rIdx _ rfl]; simp [code]
            have h2 : code.evalEdge m rIdx (equivMatroidE M (.bToSwap (Fin.last M.totalRank) p)) = bxor (eMsg m).2 (eMsg rIdx).2 := by
              rw [hrel m rIdx (.bToSwap (Fin.last M.totalRank) p) (by simp [MatroidE.tailV])]; dsimp only [relayFn, getE]; rw [heval_src m rIdx _ rfl]; simp [code]
            have h3 : code.evalEdge m rIdx (equivMatroidE M (.yToSwap p)) = (eMsg rIdx).2 := by
              rw [hrel m rIdx (.yToSwap p) (by simp [MatroidE.tailV])]; dsimp only [relayFn, getE]; rw [heval_src m rIdx _ rfl]; simp [code]
            have h4 : code.evalEdge m rIdx (equivMatroidE M (.wToSwap p)) = bxor (vCoord p.1.2 (eMsg rIdx).1) (eMsg rIdx).2 := by
              rw [hrel m rIdx (.wToSwap p) (by simp [MatroidE.tailV])]; exact heval_wBot m rIdx p.1.2
            have h5 : ∀ j : { j : Fin a // j ∈ p.1.1 },
                (if hj : j.1 = p.1.2 then bxor (code.evalEdge m rIdx (equivMatroidE M (.wToSwap p))) (code.evalEdge m rIdx (equivMatroidE M (.yToSwap p)))
                else code.evalEdge m rIdx (equivMatroidE M (.vToSwap p ⟨j.1, Finset.mem_erase.mpr ⟨hj, j.2⟩⟩))) =
                vCoord j.1 (eMsg rIdx).1 := by
              intro ⟨j, hj⟩; by_cases hje : j = p.1.2
              · subst hje; simp [h4, h3, bxor_cancel_right]
              · simp only [hje, ↓reduceDIte]
                rw [hrel m rIdx (.vToSwap p ⟨j, Finset.mem_erase.mpr ⟨hje, hj⟩⟩) (by simp [MatroidE.tailV])]
                exact heval_vBot m rIdx j
            simp only [h5]
            simp only [h1, h2, h3, hunpack_pack, hbasis_rec ⟨p.1.1, p.2.1⟩, bxor_cancel_right, Prod.mk.eta, Equiv.symm_apply_apply]
          · -- tAux s
            rename_i s
            have hm1 : (fun j : Fin r => code.evalEdge m rIdx (equivMatroidE M (.auxHopToSink s j))) = packChunk (eMsg m).1 := by
              funext j; rw [hrel m rIdx (.auxHopToSink s j) (by simp [MatroidE.tailV])]; dsimp only [relayFn, getE]; rw [heval_src m rIdx _ rfl]; simp [code]
            cases s
            · dsimp only [decFn, getE]
              simp only [hm1, heval_cBot, hunpack_pack, Prod.mk.eta, Equiv.symm_apply_apply]
            · rename_i p
              dsimp only [decFn, getE]
              simp only [hm1, heval_dBot, hunpack_pack, Prod.mk.eta, Equiv.symm_apply_apply]
        simp [hdec]
      -- Verify exact perfect secrecy on both taps Z_A and Z_B via key-shift bijection
      have hleak_zero : ∀ Z ∈ (matroidDAG M).wiretaps, code.wiretapLeakage Z = 0 := by
        intro Z hZ
        have hshift : ∀ (σ : Fin (2 ^ (b + n)) → Fin (2 ^ (b + n)) ≃ Fin (2 ^ (b + n))),
            (∀ m rIdx (e : Fin (matroidDAG M).numE), e ∈ Z →
              code.evalEdge m (σ m rIdx) e = code.evalEdge ⟨0, Nat.pow_pos (by omega)⟩ rIdx e) →
            code.wiretapLeakage Z = 0 := by
          intro σ hσ
          let q0 : ({ e : Fin (matroidDAG M).numE // e ∈ Z } → (Fin n → Bool)) → ℝ :=
            fun y => ∑ rIdx : Fin (2 ^ (b + n)),
              if (fun e : Z => code.evalEdge ⟨0, Nat.pow_pos (by omega)⟩ rIdx e.1) = y
              then (1 : ℝ) / ((2 ^ (b + n) : ℕ) : ℝ) else 0
          have hpmf : ∀ m y, (code.tapJointDist Z).pmf (m, y) = ((1 : ℝ) / ((2 ^ (b + n) : ℕ) : ℝ)) * q0 y := by
            intro m y
            simp only [WiretapCode.tapJointDist, ProbDist.map, WiretapCode.inputDist, ProbDist.prod, ProbDist.uniform]
            rw [Fintype.sum_prod_type, Finset.sum_eq_single m]
            · have hrand : ∀ rIdx, code.randDist.pmf rIdx = (1 : ℝ) / ((2 ^ (b + n) : ℕ) : ℝ) := fun _ => by
                simp [code, ProbDist.uniform]
              simp_rw [hrand]
              simp only [Fintype.card_fin]
              have hpull : (∑ rIdx : Fin (2 ^ (b + n)),
                  if (m, fun e : Z => code.evalEdge m rIdx e.1) = (m, y)
                  then (1 : ℝ) / ((2 ^ (b + n) : ℕ) : ℝ) * ((1 : ℝ) / ((2 ^ (b + n) : ℕ) : ℝ)) else 0) =
                  ((1 : ℝ) / ((2 ^ (b + n) : ℕ) : ℝ)) * (∑ rIdx : Fin (2 ^ (b + n)),
                    if (fun e : Z => code.evalEdge m rIdx e.1) = y
                    then (1 : ℝ) / ((2 ^ (b + n) : ℕ) : ℝ) else 0) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun rIdx _ => by simp only [Prod.mk.injEq, true_and]; split_ifs <;> ring
              rw [hpull]; congr 1
              rw [← Equiv.sum_comp (σ m)]
              refine Finset.sum_congr rfl fun rIdx _ => by
                have heq : (fun e : Z => code.evalEdge m (σ m rIdx) e.1) =
                    (fun e : Z => code.evalEdge ⟨0, Nat.pow_pos (by omega)⟩ rIdx e.1) := funext fun e => hσ m rIdx e.1 e.2
                rw [heq]
            · intro m' _ hm'; refine Finset.sum_eq_zero fun rIdx _ => by
                rw [if_neg (fun h => hm' (congr_arg Prod.fst h))]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hq0_sum : ∑ y, q0 y = 1 := by
            unfold q0; rw [Finset.sum_comm]
            have h1 : ∀ rIdx : Fin (2 ^ (b + n)),
                (∑ y : Z → (Fin n → Bool),
                  if (fun e : Z => code.evalEdge ⟨0, Nat.pow_pos (by omega)⟩ rIdx e.1) = y
                  then (1 : ℝ) / ((2 ^ (b + n) : ℕ) : ℝ) else 0) = (1 : ℝ) / ((2 ^ (b + n) : ℕ) : ℝ) := by
              intro rIdx; rw [Finset.sum_eq_single (fun e : Z => code.evalEdge ⟨0, Nat.pow_pos (by omega)⟩ rIdx e.1)]
              · simp
              · intro y _ hy; rw [if_neg (Ne.symm hy)]
              · intro h; exact absurd (Finset.mem_univ _) h
            simp_rw [h1]
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have hne : ((2 ^ (b + n) : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp
          have hprod : code.tapJointDist Z = (code.tapJointDist Z).fst.prod (code.tapJointDist Z).snd := by
            apply probDist_ext; intro ⟨m, y⟩
            simp only [ProbDist.prod, ProbDist.fst, ProbDist.snd, hpmf]
            rw [← Finset.mul_sum, hq0_sum, mul_one, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul]
            have hne : ((2 ^ (b + n) : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp
          exact mutualInfo_eq_zero_of_prod _ hprod
        have hZ_cases : Z = matroidTap M false ∨ Z = matroidTap M true := by
          dsimp only [matroidDAG] at hZ
          rcases Finset.mem_insert.mp hZ with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (Finset.mem_singleton.mp h2)
        rcases hZ_cases with rfl | rfl
        · -- Z_A = (X, Y) does not depend on M at all: identity shift!
          refine hshift (fun _ => Equiv.refl _) fun m rIdx e he => ?_
          rcases Finset.mem_image.mp he with ⟨j, _, rfl⟩
          dsimp only [Equiv.refl_apply]
          rw [heval_src m rIdx (.srcToTap false j) rfl, heval_src _ rIdx (.srcToTap false j) rfl]
          simp [code]
        · -- Z_B = (M₁ ⊕ X, M₂ ⊕ Y): shift (X, Y) ↦ (X ⊕ M₁ ⊕ M₁⁰, Y ⊕ M₂ ⊕ M₂⁰)
          let m0 : Fin (2 ^ (b + n)) := ⟨0, Nat.pow_pos (by omega)⟩
          let sh (m rIdx : Fin (2 ^ (b + n))) : Fin (2 ^ (b + n)) :=
            eMsg.symm (bxor (eMsg rIdx).1 (bxor (eMsg m).1 (eMsg m0).1),
                       bxor (eMsg rIdx).2 (bxor (eMsg m).2 (eMsg m0).2))
          have hsh_inv : ∀ m rIdx, sh m (sh m rIdx) = rIdx := fun m rIdx => by
            simp only [sh, Equiv.apply_symm_apply, bxor_cancel_right, Prod.mk.eta, Equiv.symm_apply_apply]
          refine hshift (fun m => ⟨sh m, sh m, hsh_inv m, hsh_inv m⟩) fun m rIdx e he => ?_
          rcases Finset.mem_image.mp he with ⟨j, _, rfl⟩
          dsimp only [Equiv.coe_fn_mk]
          rw [heval_src m (sh m rIdx) (.srcToTap true j) rfl, heval_src m0 rIdx (.srcToTap true j) rfl]
          simp only [code, Equiv.symm_apply_apply, sh, Equiv.apply_symm_apply]
          refine Fin.lastCases ?_ (fun j' => ?_) j
          · simp only [Fin.lastCases_last]
            have : bxor (eMsg m).2 (bxor (eMsg rIdx).2 (bxor (eMsg m).2 (eMsg m0).2)) =
                bxor (eMsg m0).2 (eMsg rIdx).2 := by
              funext l; unfold bxor; cases (eMsg m).2 l <;> cases (eMsg rIdx).2 l <;> cases (eMsg m0).2 l <;> rfl
            exact this
          · simp only [Fin.lastCases_castSucc]
            congr 1
            funext l; unfold bxor; cases (eMsg m).1 l <;> cases (eMsg rIdx).1 l <;> cases (eMsg m0).1 l <;> rfl
      -- Apply single-code repetition lemma!
      have hsingle := perfectSecrecyCap_ge_of_single_code hn_pos code herr_zero hleak_zero
      have hlog : log2 ((2 ^ (b + n) : ℕ) : ℝ) = ((b + n : ℕ) : ℝ) := by
        unfold log2; rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
        have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'; field_simp
      rw [hlog] at hsingle
      exact hsingle
    -- Take q → ∞ in hcode_for_q
    set α_rate : ℝ := max 0 ((r : ℝ) - (1 + 2 * (k : ℝ)) * d - (2 + 4 * (k : ℝ)) * ε)
    have hα_nn : 0 ≤ α_rate := le_max_left _ _
    have hα_le_r : α_rate ≤ (r : ℝ) := by
      refine max_le (Nat.cast_nonneg r) ?_
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith
    have hlim_seq : Tendsto (fun q : ℕ =>
        ((min (r * Nat.ceil (((q * D₀ : ℕ) : ℝ) * (1 + d + 2 * ε)))
              (Nat.floor (max 0 (((q * D₀ : ℕ) : ℝ) * ((r : ℝ) - (1 + 2 * (k : ℝ)) * d - (2 + 4 * (k : ℝ)) * ε)))) +
          Nat.ceil (((q * D₀ : ℕ) : ℝ) * (1 + d + 2 * ε)) : ℕ) : ℝ) /
        (Nat.ceil (((q * D₀ : ℕ) : ℝ) * (1 + d + 2 * ε)) : ℝ))
        atTop (nhds (1 + α_rate / (1 + d + 2 * ε))) := by
      -- Since α_rate ≤ r * (1 + d + 2ε), eventually the min is the floor term, and floor(t α)/ceil(t(1+d+2ε)) → α/(1+d+2ε)
      have hden_pos : 0 < 1 + d + 2 * ε := by linarith
      have ht_top : Tendsto (fun q : ℕ => ((q * D₀ : ℕ) : ℝ)) atTop atTop :=
        (tendsto_natCast_atTop_atTop.atTop_mul_const (Nat.cast_pos.mpr hD₀_pos)).congr fun q => by push_cast; rfl
      have hinv_t : Tendsto (fun q : ℕ => (1 : ℝ) / ((q * D₀ : ℕ) : ℝ)) atTop (nhds 0) :=
        (tendsto_inv_atTop_zero.comp ht_top).congr fun q => (one_div _).symm
      have hfl_div : Tendsto (fun q : ℕ =>
          (Nat.floor (((q * D₀ : ℕ) : ℝ) * α_rate) : ℝ) / ((q * D₀ : ℕ) : ℝ)) atTop (nhds α_rate) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
          (by simpa using (tendsto_const_nhds (x := α_rate)).sub hinv_t) tendsto_const_nhds ?_ ?_
        · filter_upwards [Filter.eventually_gt_atTop 0] with q hq
          have htR : (0 : ℝ) < ((q * D₀ : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hq hD₀_pos)
          rw [le_div_iff₀ htR]
          have h1 : (α_rate - (D₀ : ℝ)⁻¹ * (q : ℝ)⁻¹) * ((q * D₀ : ℕ) : ℝ) = ((q * D₀ : ℕ) : ℝ) * α_rate - 1 := by
            push_cast; field_simp
          rw [h1]; linarith [Nat.lt_floor_add_one (((q * D₀ : ℕ) : ℝ) * α_rate)]
        · filter_upwards [Filter.eventually_gt_atTop 0] with q hq
          have htR : (0 : ℝ) < ((q * D₀ : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hq hD₀_pos)
          rw [div_le_iff₀ htR]; linarith [Nat.floor_le (mul_nonneg htR.le hα_nn)]
      have hcl_div : Tendsto (fun q : ℕ =>
          (Nat.ceil (((q * D₀ : ℕ) : ℝ) * (1 + d + 2 * ε)) : ℝ) / ((q * D₀ : ℕ) : ℝ)) atTop (nhds (1 + d + 2 * ε)) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
          (by simpa using (tendsto_const_nhds (x := 1 + d + 2 * ε)).add hinv_t) ?_ ?_
        · filter_upwards [Filter.eventually_gt_atTop 0] with q hq
          have htR : (0 : ℝ) < ((q * D₀ : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hq hD₀_pos)
          rw [le_div_iff₀ htR, mul_comm]; exact Nat.le_ceil _
        · filter_upwards [Filter.eventually_gt_atTop 0] with q hq
          have htR : (0 : ℝ) < ((q * D₀ : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hq hD₀_pos)
          rw [div_le_iff₀ htR]
          have h1 : (1 + d + 2 * ε + (D₀ : ℝ)⁻¹ * (q : ℝ)⁻¹) * ((q * D₀ : ℕ) : ℝ) = ((q * D₀ : ℕ) : ℝ) * (1 + d + 2 * ε) + 1 := by
            push_cast; field_simp
          rw [h1]; exact (Nat.ceil_lt_add_one (by positivity)).le
      have hratio := (tendsto_const_nhds (x := (1 : ℝ))).add (hfl_div.div hcl_div hden_pos.ne')
      refine hratio.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop 0] with q hq
      have htR : (0 : ℝ) < ((q * D₀ : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hq hD₀_pos)
      have hn_pos : 0 < Nat.ceil (((q * D₀ : ℕ) : ℝ) * (1 + d + 2 * ε)) := Nat.ceil_pos.mpr (by positivity)
      have hnR : (0 : ℝ) < (Nat.ceil (((q * D₀ : ℕ) : ℝ) * (1 + d + 2 * ε)) : ℝ) := Nat.cast_pos.mpr hn_pos
      have hmax_eq : max (0 : ℝ) (((q * D₀ : ℕ) : ℝ) * ((r : ℝ) - (1 + 2 * (k : ℝ)) * d - (2 + 4 * (k : ℝ)) * ε)) =
          ((q * D₀ : ℕ) : ℝ) * α_rate := by
        unfold α_rate; rw [mul_max_of_nonneg _ _ htR.le, mul_zero]
      have hmin_eq : min (r * Nat.ceil (((q * D₀ : ℕ) : ℝ) * (1 + d + 2 * ε)))
          (Nat.floor (((q * D₀ : ℕ) : ℝ) * α_rate)) = Nat.floor (((q * D₀ : ℕ) : ℝ) * α_rate) := by
        apply min_eq_right
        have h1 : ((Nat.floor (((q * D₀ : ℕ) : ℝ) * α_rate) : ℕ) : ℝ) ≤
            ((r * Nat.ceil (((q * D₀ : ℕ) : ℝ) * (1 + d + 2 * ε)) : ℕ) : ℝ) := by
          have hfl := Nat.floor_le (mul_nonneg htR.le hα_nn)
          have hcl : ((q * D₀ : ℕ) : ℝ) * (1 + d + 2 * ε) ≤ (Nat.ceil (((q * D₀ : ℕ) : ℝ) * (1 + d + 2 * ε)) : ℝ) :=
            Nat.le_ceil _
          push_cast at hfl hcl ⊢
          have hα_le_r' : α_rate ≤ (r : ℝ) * (1 + d + 2 * ε) := by
            have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
            nlinarith [hα_le_r]
          nlinarith
        exact_mod_cast h1
      rw [hmax_eq, hmin_eq]
      dsimp only [Pi.div_apply]
      push_cast
      field_simp [htR.ne', hnR.ne']
      ring
    exact le_of_tendsto hlim_seq (hev_q.mono fun q ⟨hq, hlog⟩ => hcode_for_q q hq hlog)
  -- Let ε ↓ 0 in hfor_eps
  exact le_of_tendsto (tendsto_matroid_eps r k d hd_nn) (eventually_nhdsWithin_of_forall fun ε hε => hfor_eps ε hε)

/-- **Theorem 2 (`thm:matroid`, Single-Pad Two-Tap Matroid Sandwich):**
For every loopless matroid `M = ([a], ρ)` of rank `r ≥ 1`, the simple unit-capacity wiretap
DAG `matroidDAG M` (with two disjoint source taps of size `L = r + 1`) satisfies:
1. `d / (14 a) ≤ L - C_s^w(G_M) ≤ L - C_s^p(G_M) ≤ (r + 1 + 2k) d / (1 + d)`.
2. `C_s^w(G_M) = L ↔ C_s^p(G_M) = L ↔ M.IsAlmostEntropic`. -/
theorem theorem2_matroid_sandwich {a : ℕ} (M : FiniteMatroid a)
    (hLoopless : M.IsLoopless) (hr_pos : 1 ≤ M.totalRank) :
    let L : ℝ := (M.totalRank : ℝ) + 1
    (M.distToKm / (14 * (a : ℝ)) ≤ L - weakSecrecyCap (matroidDAG M) ∧
     L - weakSecrecyCap (matroidDAG M) ≤ L - perfectSecrecyCap (matroidDAG M) ∧
     L - perfectSecrecyCap (matroidDAG M) ≤
       ((M.totalRank + 1 + 2 * M.depPairs.card : ℕ) : ℝ) * M.distToKm / (1 + M.distToKm)) ∧
    (weakSecrecyCap (matroidDAG M) = L ↔ M.IsAlmostEntropic) ∧
    (perfectSecrecyCap (matroidDAG M) = L ↔ M.IsAlmostEntropic) := by
  intro L
  have h1 := theorem2_matroid_lower_bound M hLoopless hr_pos
  have h2 : perfectSecrecyCap (matroidDAG M) ≤ weakSecrecyCap (matroidDAG M) :=
    le_trans (perfectSecrecyCap_le_zeroErrorStrong _) (zeroErrorStrongSecrecyCap_le_weak _)
  have h3 := theorem2_matroid_upper_bound M hLoopless hr_pos
  have ha_pos : 0 < a := by
    rcases Nat.eq_zero_or_pos a with rfl | hpos
    · exfalso
      have : M.totalRank = 0 := by
        unfold FiniteMatroid.totalRank
        convert M.rank_empty
        ext x; exact Fin.elim0 x
      omega
    · exact hpos
  have hd_nn : 0 ≤ M.distToKm := M.exists_nearest_in_Km.1
  have hw_le_L : weakSecrecyCap (matroidDAG M) ≤ L := by
    have : 0 ≤ M.distToKm / (14 * (a : ℝ)) := by positivity
    linarith
  refine ⟨⟨h1, by linarith, h3⟩, ?_, ?_⟩
  · rw [← M.distToKm_eq_zero_iff]
    constructor
    · intro hw
      have hle0 : M.distToKm / (14 * (a : ℝ)) ≤ 0 := by linarith
      have hpos : (0 : ℝ) < 14 * (a : ℝ) := by positivity
      have hd_le0 : M.distToKm ≤ 0 := (div_nonpos_iff.mp hle0).elim (fun h => by linarith) (fun h => h.1)
      exact le_antisymm hd_le0 hd_nn
    · intro hd0
      rw [hd0, mul_zero, zero_div] at h3
      linarith
  · rw [← M.distToKm_eq_zero_iff]
    constructor
    · intro hp
      have hw : weakSecrecyCap (matroidDAG M) = L := le_antisymm hw_le_L (by linarith)
      have hle0 : M.distToKm / (14 * (a : ℝ)) ≤ 0 := by linarith
      have hpos : (0 : ℝ) < 14 * (a : ℝ) := by positivity
      have hd_le0 : M.distToKm ≤ 0 := (div_nonpos_iff.mp hle0).elim (fun h => by linarith) (fun h => h.1)
      exact le_antisymm hd_le0 hd_nn
    · intro hd0
      rw [hd0, mul_zero, zero_div] at h3
      linarith

end InfoTheory.PaperProofs.SecureNetworkCodingWiretap
