import InfoTheory.PaperProofs.SampleCompressionSideBitsSupport.ChernoffElimination
import InfoTheory.PaperProofs.SampleCompressionSideBitsSupport.KLProjection
import Mathlib.Data.Finset.Sort
import Mathlib.Order.WellFounded

/-! Theorem 2 (Unordered KL-Projection Compression With Subset-Index Coding)
and Proposition 3 (Converse Characterization of Linear Sample Compression). -/

namespace InfoTheory.PaperProofs.SampleCompressionSideBits

open Finset
open scoped BigOperators

/-- Number of subsets of `[K]` of size at most `s`: `M(K, s) = ∑_{i=0}^s C(K, i)`. -/
def subsetCount (K s : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (s + 1), K.choose i

/-- Subset-index side-information bit budget `b_W = ⌈log₂ M(K, s)⌉`. -/
noncomputable def subsetBits (K s : ℕ) : ℕ :=
  ⌈log2 (subsetCount K s : ℝ)⌉₊

lemma subsetCount_pos (K s : ℕ) : 1 ≤ subsetCount K s := by
  unfold subsetCount
  have hmem : 0 ∈ Finset.range (s + 1) := Finset.mem_range.mpr (Nat.succ_pos s)
  have hle := Finset.single_le_sum (f := fun i => K.choose i) (fun _ _ => Nat.zero_le _) hmem
  simpa using hle

lemma subsetCount_le_two_pow {K s : ℕ} (hsK : s ≤ K) : subsetCount K s ≤ 2 ^ K := by
  unfold subsetCount
  have hsub : ∑ i ∈ Finset.range (s + 1), K.choose i ≤
      ∑ i ∈ Finset.range (K + 1), K.choose i :=
    Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  rwa [Nat.sum_range_choose K] at hsub

lemma subsetBits_le {K s : ℕ} (hsK : s ≤ K) : subsetBits K s ≤ K := by
  unfold subsetBits
  apply Nat.ceil_le.mpr
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold log2
  rw [div_le_iff₀ hlog2]
  have hcnt : (subsetCount K s : ℝ) ≤ (2 : ℝ) ^ K := by
    exact_mod_cast subsetCount_le_two_pow hsK
  have hpos : (0 : ℝ) < (subsetCount K s : ℝ) := by
    exact_mod_cast subsetCount_pos K s
  have hlog := Real.log_le_log hpos hcnt
  rwa [Real.log_pow] at hlog

lemma subsetCount_le_two_pow_subsetBits (K s : ℕ) :
    subsetCount K s ≤ 2 ^ subsetBits K s := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpos : (0 : ℝ) < (subsetCount K s : ℝ) := by exact_mod_cast subsetCount_pos K s
  have hceil : log2 (subsetCount K s : ℝ) ≤ (subsetBits K s : ℝ) := Nat.le_ceil _
  unfold log2 at hceil
  have hmul : Real.log (subsetCount K s : ℝ) ≤ (subsetBits K s : ℝ) * Real.log 2 :=
    (div_le_iff₀ hlog2).mp hceil
  have hexp : (subsetCount K s : ℝ) ≤ (2 : ℝ) ^ subsetBits K s := by
    rw [← Real.log_pow] at hmul
    exact (Real.log_le_log_iff hpos (by positivity)).mp hmul
  exact_mod_cast hexp

lemma card_slots_eq_subsetCount (K s : ℕ) :
    Fintype.card {J : Finset (Fin K) // J.card ≤ s} = subsetCount K s := by
  classical
  let sub := (Finset.univ : Finset (Finset (Fin K))).filter (fun J => J.card ≤ s)
  have hsub (J : Finset (Fin K)) : J ∈ sub ↔ J.card ≤ s := by simp [sub]
  rw [Fintype.card_of_subtype sub hsub, Finset.card_eq_sum_ones,
    ← Finset.sum_fiberwise_of_maps_to (g := Finset.card)
      (t := Finset.range (s + 1)) (fun J hJ => Finset.mem_range.mpr (Nat.lt_succ_of_le ((hsub J).mp hJ)))]
  unfold subsetCount
  apply Finset.sum_congr rfl
  intro i hi
  have hfilt : sub.filter (fun J => J.card = i) = (Finset.univ : Finset (Fin K)).powersetCard i := by
    ext J
    simp only [Finset.mem_filter, hsub, Finset.mem_powersetCard_univ]
    exact ⟨fun h => h.2, fun h => ⟨h.symm ▸ Nat.le_of_lt_succ (Finset.mem_range.mp hi), h⟩⟩
  rw [hfilt, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

/-- A `(s, B, γ)` KL-bounded hypothesis pool family for a concept class `C` (hypotheses (10)
of Theorem 2). -/
structure KLBoundedPools {X : Type*} (C : Set (X → Bool)) (s : ℕ) (B γ : ℝ) where
  pool : {W : Finset X // W.card ≤ s} → Finset (X → Bool)
  prior : (W : {W : Finset X // W.card ≤ s}) → ProbDist (pool W)
  witness : ∀ S : Sample X, (∃ c ∈ C, Consistent c S) →
    ∃ (W : {W : Finset X // W.card ≤ s}) (q : ProbDist (pool W)),
      W.1 ⊆ S.points ∧
      klNats q (prior W) ≤ B ∧
      Feasible (fun (h : pool W) => h.1) (prior W) γ S q

/-- Insert a single point from `S` into a subsample `U` of `S`. -/
private noncomputable def insertFromSample {X : Type*} [DecidableEq X]
    (U S : Sample X) (z : S.points) : Sample X where
  points := insert z.1 U.points
  label := fun x =>
    if h : x.1 = z.1 then S.label z
    else U.label ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left h⟩

private lemma subsample_insertFromSample {X : Type*} [DecidableEq X]
    {U S : Sample X} (hUS : Subsample U S) (z : S.points) :
    Subsample U (insertFromSample U S z) ∧ Subsample (insertFromSample U S z) S := by
  constructor
  · refine ⟨Finset.subset_insert z.1 U.points, fun x => ?_⟩
    dsimp only [insertFromSample]
    split_ifs with h
    · rw [hUS.2 x]
      exact congrArg S.label (Subtype.ext h)
    · rfl
  · refine ⟨Finset.insert_subset z.2 hUS.1, fun x => ?_⟩
    dsimp only [insertFromSample]
    split_ifs with h
    · exact congrArg S.label (Subtype.ext h.symm)
    · exact hUS.2 ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left h⟩

/-- Core termination lemma for the unordered KL-projection loop: starting from any
subsample `U` of `S` containing `W` whose KL projection has divergence at least
`(U.points.card - W.card) * step`, we reach a subsample `U_final` with `U_final.points.card ≤ s + m`
whose KL projection achieves pointwise error `< 1/2` on all of `S`. -/
private lemma kl_loop_terminates {X : Type*} [DecidableEq X]
    {H : Type*} [Fintype H] (eval : H → X → Bool) (p : ProbDist H)
    {B γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 2)
    (S : Sample X) (q : ProbDist H) (hqB : klNats q p ≤ B) (hqF : Feasible eval p γ S q)
    (W : Finset X) (hWS : W ⊆ S.points) :
    ∀ (rem : ℕ) (U : Sample X),
      W ⊆ U.points → Subsample U S → S.points.card - U.points.card ≤ rem →
      ∀ (hneU : ∃ r, Feasible eval p γ U r),
        ((U.points.card - W.card : ℕ) : ℝ) * binKL (1 / 2 - γ) (1 / 2) ≤
          klNats (Classical.choose (exists_unique_kl_minimizer eval p γ U hneU)) p →
      ∃ (U' : Sample X) (hneU' : ∃ r, Feasible eval p γ U' r),
        W ⊆ U'.points ∧ Subsample U' S ∧
        U'.points.card ≤ W.card + ⌊B / binKL (1 / 2 - γ) (1 / 2)⌋₊ ∧
        ∀ z : S.points,
          errorProb eval (Classical.choose (exists_unique_kl_minimizer eval p γ U' hneU'))
            z.1 (S.label z) < 1 / 2 := by
  intro rem
  induction rem with
  | zero =>
    intro U hWU hUS hrem hneU hdiv
    have hcard_eq : U.points = S.points :=
      Finset.eq_of_subset_of_card_le hUS.1 (by omega)
    let rU := Classical.choose (exists_unique_kl_minimizer eval p γ U hneU)
    have hrU_spec := (Classical.choose_spec (exists_unique_kl_minimizer eval p γ U hneU)).1
    have hqU : Feasible eval p γ U q := by
      refine ⟨hqF.1, fun w => ?_⟩
      have hw := hqF.2 ⟨w.1, hUS.1 w.2⟩
      rwa [← hUS.2 w] at hw
    have hdiv_le_B : klNats rU p ≤ B := (hrU_spec.2 q hqU).trans hqB
    have hstep_pos : 0 < binKL (1 / 2 - γ) (1 / 2) :=
      lt_trans (by positivity) (binKL_half_gt_two_sq hγ0 hγ1)
    have hadd_le : U.points.card - W.card ≤ ⌊B / binKL (1 / 2 - γ) (1 / 2)⌋₊ := by
      apply Nat.le_floor
      rw [le_div_iff₀ hstep_pos]
      exact hdiv.trans hdiv_le_B
    have hWle : W.card ≤ U.points.card := Finset.card_le_card hWU
    refine ⟨U, hneU, hWU, hUS, by omega, fun z => ?_⟩
    have hzU : z.1 ∈ U.points := hcard_eq.symm ▸ z.2
    have herr := hrU_spec.1.2 ⟨z.1, hzU⟩
    have hlab : U.label ⟨z.1, hzU⟩ = S.label z := hUS.2 ⟨z.1, hzU⟩
    rw [hlab] at herr
    linarith
  | succ rem ih =>
    intro U hWU hUS hrem hneU hdiv
    let rU := Classical.choose (exists_unique_kl_minimizer eval p γ U hneU)
    have hrU_spec := (Classical.choose_spec (exists_unique_kl_minimizer eval p γ U hneU)).1
    by_cases hall : ∀ z : S.points, errorProb eval rU z.1 (S.label z) < 1 / 2
    · -- Terminate now!
      have hqU : Feasible eval p γ U q := by
        refine ⟨hqF.1, fun w => ?_⟩
        have hw := hqF.2 ⟨w.1, hUS.1 w.2⟩
        rwa [← hUS.2 w] at hw
      have hdiv_le_B : klNats rU p ≤ B := (hrU_spec.2 q hqU).trans hqB
      have hstep_pos : 0 < binKL (1 / 2 - γ) (1 / 2) :=
        lt_trans (by positivity) (binKL_half_gt_two_sq hγ0 hγ1)
      have hadd_le : U.points.card - W.card ≤ ⌊B / binKL (1 / 2 - γ) (1 / 2)⌋₊ := by
        apply Nat.le_floor
        rw [le_div_iff₀ hstep_pos]
        exact hdiv.trans hdiv_le_B
      have hWle : W.card ≤ U.points.card := Finset.card_le_card hWU
      exact ⟨U, hneU, hWU, hUS, by omega, hall⟩
    · -- Pick a violated point z ∈ S \ U
      push_neg at hall
      obtain ⟨z, hz_err⟩ := hall
      have hz_notU : z.1 ∉ U.points := by
        intro hzU
        have herr := hrU_spec.1.2 ⟨z.1, hzU⟩
        have hlab : U.label ⟨z.1, hzU⟩ = S.label z := hUS.2 ⟨z.1, hzU⟩
        rw [hlab] at herr
        linarith
      let U1 := insertFromSample U S z
      have ⟨hUU1, hU1S⟩ := subsample_insertFromSample hUS z
      have hWU1 : W ⊆ U1.points := hWU.trans hUU1.1
      have hU1_card : U1.points.card = U.points.card + 1 := Finset.card_insert_of_notMem hz_notU
      have hU1_le_S : U1.points.card ≤ S.points.card := Finset.card_le_card hU1S.1
      have hrem1 : S.points.card - U1.points.card ≤ rem := by omega
      have hneU1 : ∃ r, Feasible eval p γ U1 r := by
        refine ⟨q, hqF.1, fun w => ?_⟩
        have hw := hqF.2 ⟨w.1, hU1S.1 w.2⟩
        rwa [← hU1S.2 w] at hw
      have hzU1 : z.1 ∈ U1.points := Finset.mem_insert_self z.1 U.points
      have hz_lab : U1.label ⟨z.1, hzU1⟩ = S.label z := by
        simp [U1, insertFromSample]
      have hstep := kl_projection_step eval p hγ0 hγ1 U U1 hUU1 ⟨z.1, hzU1⟩ hneU1
      have hgain := (hstep.2.2 (by rwa [hz_lab])).2.2.2
      have hWle : W.card ≤ U.points.card := Finset.card_le_card hWU
      have hsub_eq : ((U1.points.card - W.card : ℕ) : ℝ) = ((U.points.card - W.card : ℕ) : ℝ) + 1 := by
        have : U1.points.card - W.card = (U.points.card - W.card) + 1 := by omega
        rw [this]; push_cast; ring
      have hdiv1 : ((U1.points.card - W.card : ℕ) : ℝ) * binKL (1 / 2 - γ) (1 / 2) ≤
          klNats (Classical.choose (exists_unique_kl_minimizer eval p γ U1 hneU1)) p := by
        rw [hsub_eq]
        linarith
      exact ih U1 hWU1 hU1S hrem1 hneU1 hdiv1

/-- Theorem 2 (part 1, ordered domain): a `(s, B, γ)` KL-bounded hypothesis pool yields
a `(K, b_W)` unordered labeled sample compression scheme where
`m = ⌊B / d_KL(1/2 - γ ‖ 1/2)⌋`, `K = s + m`, `b_W = ⌈log₂ ∑_{i=0}^s C(K, i)⌉ ≤ K`. -/
theorem unordered_kl_projection_scheme_linearOrder {X : Type*} [LinearOrder X]
    {C : Set (X → Bool)} {s : ℕ} {B γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 2)
    (pools : KLBoundedPools C s B γ) :
    let m := ⌊B / binKL (1 / 2 - γ) (1 / 2)⌋₊
    let K := s + m
    AdmitsCompression C K (subsetBits K s) := by
  classical
  intro m K
  let M := subsetCount K s
  have hM_le : M ≤ 2 ^ subsetBits K s := subsetCount_le_two_pow_subsetBits K s
  let idxEquiv : {J : Finset (Fin K) // J.card ≤ s} ≃ Fin M :=
    Fintype.equivFinOfCardEq (card_slots_eq_subsetCount K s)
  -- Unified decoder
  let decode : {U : Sample X // U.points.card ≤ K} → Fin (2 ^ subsetBits K s) → X → Bool :=
    fun U j =>
      if hj : j.val < M then
        let J := idxEquiv.symm ⟨j.val, hj⟩
        let ℓ := U.1.points.card
        let u : Fin ℓ ↪o X := U.1.points.orderEmbOfFin rfl
        let Wpts' : Finset X :=
          (Finset.univ : Finset (Fin ℓ)).filter (fun t : Fin ℓ =>
            (⟨t.val, lt_of_lt_of_le t.2 U.2⟩ : Fin K) ∈ J.1) |>.image u
        have hWcard : Wpts'.card ≤ s := by
          have hinj : Set.InjOn (fun t : Fin ℓ => (⟨t.val, lt_of_lt_of_le t.2 U.2⟩ : Fin K))
              ↑((Finset.univ : Finset (Fin ℓ)).filter (fun t : Fin ℓ =>
                (⟨t.val, lt_of_lt_of_le t.2 U.2⟩ : Fin K) ∈ J.1)) := by
            intro a _ b _ h
            exact Fin.ext (by simpa using congrArg Fin.val h)
          calc Wpts'.card
            _ ≤ ((Finset.univ : Finset (Fin ℓ)).filter (fun t : Fin ℓ =>
                  (⟨t.val, lt_of_lt_of_le t.2 U.2⟩ : Fin K) ∈ J.1)).card := Finset.card_image_le
            _ ≤ J.1.card := Finset.card_le_card_of_injOn _
                  (fun t ht => Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp ht)).2) hinj
            _ ≤ s := J.2
        let W : {W : Finset X // W.card ≤ s} := ⟨Wpts', hWcard⟩
        let pW := pools.prior W
        if hne : ∃ r : ProbDist (pools.pool W), Feasible (fun h => h.1) pW γ U.1 r then
          let rU := Classical.choose (exists_unique_kl_minimizer (fun h => h.1) pW γ U.1 hne)
          fun x => decide (1 / 2 < ∑ h : pools.pool W, if h.1 x = true then rU.pmf h else 0)
        else fun _ => false
      else fun _ => false
  refine ⟨decode, ?_⟩
  intro S hS
  -- Handle S = ∅ and nonempty S uniformly via pools.witness S hS
  obtain ⟨W, q, hWS, hqB, hqF⟩ := pools.witness S hS
  let U0 : Sample X := ⟨W.1, fun x => S.label ⟨x.1, hWS x.2⟩⟩
  have hU0S : Subsample U0 S := ⟨hWS, fun _ => rfl⟩
  have hneU0 : ∃ r, Feasible (fun h => h.1) (pools.prior W) γ U0 r := by
    refine ⟨q, hqF.1, fun w => ?_⟩
    exact hqF.2 ⟨w.1, hWS w.2⟩
  have hdiv0 : ((U0.points.card - W.1.card : ℕ) : ℝ) * binKL (1 / 2 - γ) (1 / 2) ≤
      klNats (Classical.choose (exists_unique_kl_minimizer (fun h => h.1) (pools.prior W) γ U0 hneU0))
        (pools.prior W) := by
    simp only [U0, Nat.sub_self, Nat.cast_zero, zero_mul]
    have hr0_spec := (Classical.choose_spec
      (exists_unique_kl_minimizer (fun h => h.1) (pools.prior W) γ U0 hneU0)).1
    exact klNats_nonneg hr0_spec.1.1
  obtain ⟨U, hneU, hWU, hUS, hUcard_W, herr⟩ :=
    kl_loop_terminates (fun h => h.1) (pools.prior W) hγ0 hγ1 S q hqB hqF W.1 hWS
      (S.points.card - U0.points.card) U0 (subset_rfl) hU0S le_rfl hneU0 hdiv0
  have hUcard : U.points.card ≤ K := by
    have := W.2; dsimp only [K, m]; omega
  -- Encode W ⊆ U.points via its sorted index set J_W ⊆ Fin K
  let ℓ := U.points.card
  let u : Fin ℓ ↪o X := U.points.orderEmbOfFin rfl
  let Jset : Finset (Fin K) :=
    ((Finset.univ : Finset (Fin ℓ)).filter (fun t : Fin ℓ => u t ∈ W.1)).image
      (fun t => ⟨t.val, lt_of_lt_of_le t.2 hUcard⟩)
  have hJcard : Jset.card ≤ s := by
    have hbij : ((Finset.univ : Finset (Fin ℓ)).filter (fun t : Fin ℓ => u t ∈ W.1)).image u = W.1 := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨t, ht, rfl⟩; exact ht
      · intro hx
        have hxU : x ∈ U.points := hWU hx
        have hx' : x ∈ Set.range u := by rw [Finset.range_orderEmbOfFin]; exact hxU
        obtain ⟨t, ht⟩ := hx'
        exact ⟨t, ht.symm ▸ hx, ht⟩
    have hcard_W : ((Finset.univ : Finset (Fin ℓ)).filter (fun t : Fin ℓ => u t ∈ W.1)).card =
        W.1.card := by
      have := Finset.card_image_of_injective ((Finset.univ : Finset (Fin ℓ)).filter (fun t : Fin ℓ => u t ∈ W.1)) u.injective
      rw [hbij] at this
      exact this.symm
    calc Jset.card
      _ ≤ ((Finset.univ : Finset (Fin ℓ)).filter (fun t : Fin ℓ => u t ∈ W.1)).card :=
          Finset.card_image_le
      _ = W.1.card := hcard_W
      _ ≤ s := W.2
  let jIdx : Fin M := idxEquiv ⟨Jset, hJcard⟩
  let j : Fin (2 ^ subsetBits K s) := ⟨jIdx.val, lt_of_lt_of_le jIdx.2 hM_le⟩
  refine ⟨⟨U, hUcard⟩, j, hUS, ?_⟩
  -- Verify decoder recovers W and outputs a hypothesis consistent with S
  have hj_lt : j.val < M := jIdx.2
  have hJ_rec : idxEquiv.symm ⟨j.val, hj_lt⟩ = ⟨Jset, hJcard⟩ := by
    have : (⟨j.val, hj_lt⟩ : Fin M) = jIdx := Fin.ext rfl
    rw [this, Equiv.symm_apply_apply]
  have hW_rec :
      ((Finset.univ : Finset (Fin ℓ)).filter (fun t : Fin ℓ =>
        (⟨t.val, lt_of_lt_of_le t.2 hUcard⟩ : Fin K) ∈ (idxEquiv.symm ⟨j.val, hj_lt⟩).1)).image u =
      W.1 := by
    rw [hJ_rec]
    ext x
    simp only [Jset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨t, ⟨t', ht', heq⟩, rfl⟩
      have htt' : t' = t := Fin.ext (by simpa using congrArg Fin.val heq)
      exact htt' ▸ ht'
    · intro hx
      have hxU : x ∈ U.points := hWU hx
      have hx' : x ∈ Set.range u := by rw [Finset.range_orderEmbOfFin]; exact hxU
      obtain ⟨t, ht⟩ := hx'
      exact ⟨t, ⟨t, ht.symm ▸ hx, rfl⟩, ht⟩
  let Wrec : {W' : Finset X // W'.card ≤ s} :=
    ⟨((Finset.univ : Finset (Fin ℓ)).filter (fun t : Fin ℓ =>
        (⟨t.val, lt_of_lt_of_le t.2 hUcard⟩ : Fin K) ∈ (idxEquiv.symm ⟨j.val, hj_lt⟩).1)).image u,
      by
        have hinj : Set.InjOn (fun t : Fin ℓ => (⟨t.val, lt_of_lt_of_le t.2 hUcard⟩ : Fin K))
            ↑((Finset.univ : Finset (Fin ℓ)).filter (fun t : Fin ℓ =>
              (⟨t.val, lt_of_lt_of_le t.2 hUcard⟩ : Fin K) ∈ (idxEquiv.symm ⟨j.val, hj_lt⟩).1)) := by
          intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        calc (((Finset.univ : Finset (Fin ℓ)).filter (fun t : Fin ℓ =>
              (⟨t.val, lt_of_lt_of_le t.2 hUcard⟩ : Fin K) ∈ (idxEquiv.symm ⟨j.val, hj_lt⟩).1)).image u).card
          _ ≤ ((Finset.univ : Finset (Fin ℓ)).filter (fun t : Fin ℓ =>
                (⟨t.val, lt_of_lt_of_le t.2 hUcard⟩ : Fin K) ∈ (idxEquiv.symm ⟨j.val, hj_lt⟩).1)).card :=
                Finset.card_image_le
          _ ≤ (idxEquiv.symm ⟨j.val, hj_lt⟩).1.card := Finset.card_le_card_of_injOn _
                (fun t ht => Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp ht)).2) hinj
          _ ≤ s := (idxEquiv.symm ⟨j.val, hj_lt⟩).2⟩
  have hW_sub_eq : Wrec = W := Subtype.ext hW_rec
  intro z
  dsimp only [decode]
  simp only [hj_lt, ↓reduceDIte]
  have hdec_val :
      (if hne : ∃ r : ProbDist (pools.pool Wrec), Feasible (fun h => h.1) (pools.prior Wrec) γ U r
        then fun x => decide (1 / 2 < ∑ h : pools.pool Wrec,
          if h.1 x = true then
            (Classical.choose (exists_unique_kl_minimizer (fun h => h.1) (pools.prior Wrec) γ U hne)).pmf h
          else 0)
        else fun _ => false) z.1 =
      decide (1 / 2 < ∑ h : pools.pool W,
        if h.1 z.1 = true then
          (Classical.choose (exists_unique_kl_minimizer (fun h => h.1) (pools.prior W) γ U hneU)).pmf h
        else 0) := by
    rw [hW_sub_eq]
    simp only [hneU, ↓reduceDIte]
  rw [hdec_val]
  let rU := Classical.choose (exists_unique_kl_minimizer (fun h => h.1) (pools.prior W) γ U hneU)
  have hz_err : errorProb (fun h => h.1) rU z.1 (S.label z) < 1 / 2 := herr z
  cases hlab : S.label z
  · -- S.label z = false: errorProb = ∑_{h(z)=true} rU(h) < 1/2
    rw [hlab] at hz_err
    have heq_sum : (∑ h : pools.pool W, if h.1 z.1 = true then rU.pmf h else 0) =
        errorProb (fun h => h.1) rU z.1 false := by
      unfold errorProb
      apply Finset.sum_congr rfl
      intro h _
      cases hh : h.1 z.1 <;> simp [hh]
    rw [heq_sum]
    exact decide_eq_false (not_lt_of_ge hz_err.le)
  · -- S.label z = true: ∑_{h(z)=true} rU(h) = 1 - errorProb > 1/2
    rw [hlab] at hz_err
    have hcompl : (∑ h : pools.pool W, if h.1 z.1 = true then rU.pmf h else 0) +
        errorProb (fun h => h.1) rU z.1 true = 1 := by
      unfold errorProb
      rw [← Finset.sum_add_distrib]
      have : ∀ h : pools.pool W,
          (if h.1 z.1 = true then rU.pmf h else 0) +
          (if h.1 z.1 ≠ true then rU.pmf h else 0) = rU.pmf h := by
        intro h; cases hh : h.1 z.1 <;> simp [hh]
      simp_rw [this]
      exact rU.sum_one
    have hgt : 1 / 2 < ∑ h : pools.pool W, if h.1 z.1 = true then rU.pmf h else 0 := by linarith
    exact decide_eq_true hgt

/-- Theorem 2 (complete): on any domain `X`, a `(s, B, γ)` KL-bounded hypothesis pool
yields a `(K, b_W)` scheme (`b_W ≤ K`), a zero-side-bits scheme of size
`2 ⌈4.51 K + 1.36 b_W⌉ ≤ 11.74 K + 2`, and in the special case `γ = 1/2, B = s ln 2`,
`m = s`, `K = 2s`, and size `≤ 23.48 s + 2`. -/
theorem unordered_kl_projection_compression {X : Type*} {C : Set (X → Bool)}
    {s : ℕ} {B γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 2)
    (pools : KLBoundedPools C s B γ) :
    let m := ⌊B / binKL (1 / 2 - γ) (1 / 2)⌋₊
    let K := s + m
    let bW := subsetBits K s
    bW ≤ K ∧
    AdmitsCompression C K bW ∧
    AdmitsCompression C (2 * ⌈(451 / 100 : ℝ) * K + (136 / 100 : ℝ) * bW⌉₊) 0 ∧
    ((2 * ⌈(451 / 100 : ℝ) * K + (136 / 100 : ℝ) * bW⌉₊ : ℕ) : ℝ) ≤
      (1174 / 100 : ℝ) * K + 2 ∧
    (γ = 1 / 2 → B = (s : ℝ) * Real.log 2 →
      m = s ∧ K = 2 * s ∧
      ((2 * ⌈(451 / 100 : ℝ) * K + (136 / 100 : ℝ) * bW⌉₊ : ℕ) : ℝ) ≤
        (2348 / 100 : ℝ) * s + 2) := by
  classical
  dsimp only
  let m := ⌊B / binKL (1 / 2 - γ) (1 / 2)⌋₊
  let K := s + m
  let bW := subsetBits K s
  have hbW_le : bW ≤ K := subsetBits_le (by omega)
  have hKB : AdmitsCompression C K bW := by
    let _ : LinearOrder X := linearOrderOfSTO WellOrderingRel
    exact unordered_kl_projection_scheme_linearOrder hγ0 hγ1 pools
  have hzero : AdmitsCompression C (2 * ⌈(451 / 100 : ℝ) * K + (136 / 100 : ℝ) * bW⌉₊) 0 ∧
      ((2 * ⌈(451 / 100 : ℝ) * K + (136 / 100 : ℝ) * bW⌉₊ : ℕ) : ℝ) ≤
        (1174 / 100 : ℝ) * K + 2 := by
    by_cases hK0 : K = 0
    · have hb0 : bW = 0 := by omega
      simp only [hK0, hb0, Nat.cast_zero, mul_zero, add_zero, Nat.ceil_zero]
      exact ⟨by simpa [hK0, hb0] using hKB, by norm_num⟩
    · have hK1 : 1 ≤ K := Nat.pos_of_ne_zero hK0
      obtain ⟨hadm, hbd⟩ := zero_side_bits_conversion_explicit hK1 hKB
      have hbW_r : (bW : ℝ) ≤ (K : ℝ) := by exact_mod_cast hbW_le
      refine ⟨hadm, by linarith⟩
  refine ⟨hbW_le, hKB, hzero.1, hzero.2, fun hγ B_eq => ?_⟩
  have hm_eq : m = s := by
    dsimp only [m]
    rw [hγ, B_eq, show (1 / 2 : ℝ) - 1 / 2 = 0 by norm_num, binKL_zero_half,
      mul_div_cancel_right₀ _ (ne_of_gt (Real.log_pos (by norm_num))), Nat.floor_natCast]
  have hK_eq : K = 2 * s := by dsimp only [K]; omega
  refine ⟨hm_eq, hK_eq, ?_⟩
  change ((2 * ⌈(451 / 100 : ℝ) * K + (136 / 100 : ℝ) * bW⌉₊ : ℕ) : ℝ) ≤ (2348 / 100 : ℝ) * s + 2
  calc ((2 * ⌈(451 / 100 : ℝ) * K + (136 / 100 : ℝ) * bW⌉₊ : ℕ) : ℝ)
    _ ≤ (1174 / 100 : ℝ) * K + 2 := hzero.2
    _ = (2348 / 100 : ℝ) * s + 2 := by rw [hK_eq]; push_cast; ring

/-- Proposition 3 (Part 1): if a nonempty concept class `C` admits a `(s, 0)` zero-side-bits
unordered labeled compression scheme, then `C` admits `(s, s ln 2, 1/2)` KL-bounded pools. -/
theorem kl_pool_converse {X : Type*} {C : Set (X → Bool)} {s : ℕ}
    (hCne : C.Nonempty) (hcomp : AdmitsCompression C s 0) :
    Nonempty (KLBoundedPools C s ((s : ℝ) * Real.log 2) (1 / 2)) := by
  classical
  obtain ⟨decode0, hdecode0⟩ := hcomp
  obtain ⟨c0, hc0⟩ := hCne
  let poolOf : {W : Finset X // W.card ≤ s} → Finset (X → Bool) := fun W =>
    (Finset.univ : Finset (W.1 → Bool)).image (fun y => decode0 ⟨⟨W.1, y⟩, W.2⟩ ⟨0, by simp⟩)
  have hpool_ne : ∀ W : {W : Finset X // W.card ≤ s}, Nonempty (poolOf W) := by
    intro W
    let y0 : W.1 → Bool := fun x => c0 x.1
    exact ⟨⟨decode0 ⟨⟨W.1, y0⟩, W.2⟩ ⟨0, by simp⟩,
      Finset.mem_image.mpr ⟨y0, Finset.mem_univ _, rfl⟩⟩⟩
  have hpool_card : ∀ W : {W : Finset X // W.card ≤ s}, (poolOf W).card ≤ 2 ^ s := by
    intro W
    calc (poolOf W).card
      _ ≤ (Finset.univ : Finset (W.1 → Bool)).card := Finset.card_image_le
      _ = 2 ^ W.1.card := by simp
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) W.2
  let priorOf : (W : {W : Finset X // W.card ≤ s}) → ProbDist (poolOf W) := fun W =>
    @ProbDist.uniform (poolOf W) _ (hpool_ne W)
  refine ⟨⟨poolOf, priorOf, ?_⟩⟩
  intro S hS
  obtain ⟨⟨T, hTcard⟩, j, hTsub, hTcons⟩ := hdecode0 S hS
  have hj0 : j = ⟨0, by simp⟩ := Fin.ext (by have := j.2; simp at this; omega)
  subst hj0
  let W : {W : Finset X // W.card ≤ s} := ⟨T.points, hTcard⟩
  let hstar : X → Bool := decode0 ⟨T, hTcard⟩ ⟨0, by simp⟩
  have hhstar_mem : hstar ∈ poolOf W := by
    dsimp only [poolOf, hstar]
    refine Finset.mem_image.mpr ⟨T.label, Finset.mem_univ _, ?_⟩
    rfl
  let hpt : poolOf W := ⟨hstar, hhstar_mem⟩
  let q : ProbDist (poolOf W) :=
    { pmf := fun h => if h = hpt then 1 else 0
      nonneg := fun h => by split_ifs <;> norm_num
      sum_one := by simp }
  refine ⟨W, q, hTsub.1, ?_, ?_, ?_⟩
  · -- D(q ‖ p_W) = ln |H_W| ≤ s ln 2
    have hcard_pos : (0 : ℝ) < ((poolOf W).card : ℝ) := by
      haveI := hpool_ne W
      exact_mod_cast (Finset.card_pos.mpr ⟨hstar, hhstar_mem⟩)
    have hkl : klNats q (priorOf W) = Real.log ((poolOf W).card : ℝ) := by
      unfold klNats
      rw [Finset.sum_eq_single hpt]
      · simp only [q, ↓reduceIte, one_ne_zero, one_mul, priorOf, ProbDist.uniform, Fintype.card_coe]
        rw [one_div_one_div]
      · intro b _ hb; simp [q, hb]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hkl]
    have hle : ((poolOf W).card : ℝ) ≤ (2 : ℝ) ^ s := by exact_mod_cast hpool_card W
    have hlog := Real.log_le_log hcard_pos hle
    rwa [Real.log_pow] at hlog
  · -- SuppSubset q (priorOf W)
    intro h _
    simp only [priorOf, ProbDist.uniform, Fintype.card_coe]
    have hcard_pos : (0 : ℝ) < ((poolOf W).card : ℝ) := by
      exact_mod_cast (Finset.card_pos.mpr ⟨hstar, hhstar_mem⟩)
    positivity
  · -- errorProb = 0 ≤ 1/2 - 1/2
    intro z
    unfold errorProb
    have hzero : ∀ h : poolOf W, (if h.1 z.1 ≠ S.label z then q.pmf h else 0) = 0 := by
      intro h
      by_cases hh : h = hpt
      · subst hh
        have hok : hstar z.1 = S.label z := hTcons z
        simp [hpt, hok]
      · simp [q, hh]
    simp [hzero]

/-- Proposition 3 (Part 2): linear zero-side-bits compression `k(C) = O(d)` is equivalent
to the existence of `(O(d), O(d), Ω(1))` KL-bounded hypothesis pools. -/
theorem linear_compression_iff_kl_pools :
    (∃ c : ℕ, ∀ (X : Type) (C : Set (X → Bool)) (d : ℕ), 1 ≤ d → C.Nonempty → VCDimLe C d →
      AdmitsCompression C (c * d) 0) ↔
    (∃ (c_s : ℕ) (c_B γ : ℝ), 0 ≤ c_B ∧ 0 < γ ∧ γ ≤ 1 / 2 ∧
      ∀ (X : Type) (C : Set (X → Bool)) (d : ℕ), 1 ≤ d → C.Nonempty → VCDimLe C d →
        Nonempty (KLBoundedPools C (c_s * d) (c_B * d) γ)) := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, (c : ℝ) * Real.log 2, 1 / 2, by positivity, by norm_num, by norm_num, ?_⟩
    intro X C d hd hCne hvc
    have h := kl_pool_converse hCne (hc X C d hd hCne hvc)
    have heq : ((c * d : ℕ) : ℝ) * Real.log 2 = ((c : ℝ) * Real.log 2) * (d : ℝ) := by
      push_cast; ring
    rwa [heq] at h
  · rintro ⟨c_s, c_B, γ, hcB, hγ0, hγ1, hpools⟩
    have hstep_pos : 0 < binKL (1 / 2 - γ) (1 / 2) :=
      lt_trans (by positivity) (binKL_half_gt_two_sq hγ0 hγ1)
    let c_m : ℕ := ⌈c_B / binKL (1 / 2 - γ) (1 / 2)⌉₊
    refine ⟨12 * (c_s + c_m) + 2, fun X C d hd hCne hvc => ?_⟩
    obtain ⟨pools⟩ := hpools X C d hd hCne hvc
    have hthm := unordered_kl_projection_compression hγ0 hγ1 pools
    let m := ⌊c_B * (d : ℝ) / binKL (1 / 2 - γ) (1 / 2)⌋₊
    let K := c_s * d + m
    let bW := subsetBits K (c_s * d)
    have hm_le : m ≤ c_m * d := by
      have h1 : (m : ℝ) ≤ c_B * (d : ℝ) / binKL (1 / 2 - γ) (1 / 2) :=
        Nat.floor_le (by positivity)
      have h2 : c_B / binKL (1 / 2 - γ) (1 / 2) ≤ (c_m : ℝ) := Nat.le_ceil _
      have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      have h3 : (m : ℝ) ≤ ((c_m * d : ℕ) : ℝ) := by
        push_cast
        have hmul := mul_le_mul_of_nonneg_right h2 hd0
        linarith [show c_B * (d : ℝ) / binKL (1 / 2 - γ) (1 / 2) =
          (c_B / binKL (1 / 2 - γ) (1 / 2)) * (d : ℝ) by ring]
      exact_mod_cast h3
    have hK_le : K ≤ (c_s + c_m) * d := by
      calc K = c_s * d + m := rfl
        _ ≤ c_s * d + c_m * d := Nat.add_le_add_left hm_le _
        _ = (c_s + c_m) * d := by ring
    have hbound : 2 * ⌈(451 / 100 : ℝ) * K + (136 / 100 : ℝ) * bW⌉₊ ≤ (12 * (c_s + c_m) + 2) * d := by
      have hreal := hthm.2.2.2.1
      have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hKr : (K : ℝ) ≤ (((c_s + c_m) * d : ℕ) : ℝ) := by exact_mod_cast hK_le
      have htot : ((2 * ⌈(451 / 100 : ℝ) * K + (136 / 100 : ℝ) * bW⌉₊ : ℕ) : ℝ) ≤
          (((12 * (c_s + c_m) + 2) * d : ℕ) : ℝ) := by
        calc _ ≤ (1174 / 100 : ℝ) * K + 2 := hreal
          _ ≤ (1174 / 100 : ℝ) * (((c_s + c_m) * d : ℕ) : ℝ) + 2 * (d : ℝ) := by nlinarith
          _ ≤ (((12 * (c_s + c_m) + 2) * d : ℕ) : ℝ) := by
              push_cast
              have : (0 : ℝ) ≤ ((c_s + c_m : ℕ) : ℝ) := Nat.cast_nonneg _
              nlinarith
      exact_mod_cast htot
    exact admitsCompression_mono_k hbound hthm.2.2.1

end InfoTheory.PaperProofs.SampleCompressionSideBits
