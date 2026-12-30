import InfoTheory.PaperProofs.BroadcastChannelCornerDualitySupport.Defs

/-!
# Lemma 1 (`lem:modulus`): Injective-Row Continuity Modulus

Defines the injective-row modulus `eta0 W t` and its least concave majorant `etaHat W t`
for the reduced receiver-1 channel `reducedCh W : DMC (RowClass W) Y₁`, and proves:
- Part (a): `eta0` is well-defined (attained), nondecreasing, bounded by `log2 |K|`,
  satisfies `eta0 0 = 0`, and `Tendsto (eta0 W) (𝓝[≥] 0) (𝓝 0)`.
- Part (b): `etaHat` is concave on `[0, ∞)`, nondecreasing on `[0, ∞)`, continuous on `[0, ∞)`,
  and satisfies `etaHat 0 = 0` and `Tendsto (etaHat W) (𝓝[≥] 0) (𝓝 0)`.
- Part (c): `H(K | U) ≤ etaHat (I(K; Y₁ | U))` for every Markov chain `U - K - Y₁`
  (and hence `H(K | U) ≤ etaHat (I(X; Y₁ | U))` whenever `U - X - Y₁`).
-/

open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.BroadcastChannelCornerDuality

open InfoTheory InfoTheory.Bridge InfoTheory.Known InfoTheory.Known.Operational

/-! ### Continuity of `negPLogP`, `shannonEntropy`, and `DMC.mutualInfo` on `simplex` -/

lemma continuous_negPLogP : Continuous negPLogP := by
  have h : negPLogP = fun p : ℝ => -(max p 0 * Real.log (max p 0)) / Real.log 2 := by
    funext p
    unfold negPLogP log2
    by_cases hp : p ≤ 0
    · simp [hp]
    · push Not at hp
      simp [not_le.mpr hp, max_eq_left hp.le]
      ring
  rw [h]
  exact (Real.continuous_mul_log.comp (continuous_id.max continuous_const)).neg.div_const _

/-- Entropy functional on `X → ℝ` (agrees with `shannonEntropy` on `simplex X`). -/
noncomputable def entropyVec {X : Type*} [Fintype X] (p : X → ℝ) : ℝ :=
  ∑ x : X, negPLogP (p x)

lemma continuous_entropyVec {X : Type*} [Fintype X] : Continuous (entropyVec (X := X)) := by
  unfold entropyVec
  have h : ∀ x : X, Continuous (fun p : X → ℝ => negPLogP (p x)) :=
    fun x => continuous_negPLogP.comp (continuous_apply x)
  fun_prop

lemma entropyVec_toVec {X : Type*} [Fintype X] (P : ProbDist X) :
    entropyVec (toVec P) = shannonEntropy P := rfl

/-- Mutual information functional of a DMC `Ch` on `X → ℝ` (agrees with `Ch.mutualInfo` on `simplex X`). -/
noncomputable def dmcMIVec {X Y : Type*} [Fintype X] [Fintype Y]
    (Ch : DMC X Y) (p : X → ℝ) : ℝ :=
  entropyVec p + entropyVec (fun y => ∑ x, p x * Ch.trans x y) -
    ∑ xy : X × Y, negPLogP (p xy.1 * Ch.trans xy.1 xy.2)

lemma continuous_dmcMIVec {X Y : Type*} [Fintype X] [Fintype Y] (Ch : DMC X Y) :
    Continuous (dmcMIVec Ch) := by
  unfold dmcMIVec
  have h1 : Continuous (fun p : X → ℝ => fun y : Y => ∑ x, p x * Ch.trans x y) := by
    refine continuous_pi fun y => ?_
    fun_prop
  have h2 : ∀ xy : X × Y, Continuous (fun p : X → ℝ => negPLogP (p xy.1 * Ch.trans xy.1 xy.2)) :=
    fun xy => continuous_negPLogP.comp ((continuous_apply xy.1).mul continuous_const)
  have h3 : Continuous (fun p : X → ℝ => ∑ xy : X × Y, negPLogP (p xy.1 * Ch.trans xy.1 xy.2)) := by
    fun_prop
  exact (continuous_entropyVec.add (continuous_entropyVec.comp h1)).sub h3

lemma dmcMIVec_toVec {X Y : Type*} [Fintype X] [Fintype Y]
    (Ch : DMC X Y) (P : ProbDist X) :
    dmcMIVec Ch (toVec P) = Ch.mutualInfo P := by
  unfold dmcMIVec DMC.mutualInfo mutualInfo shannonEntropy entropyVec toVec
  have hfst : (Ch.joint P).fst = P := dmc_joint_fst Ch P
  rw [hfst]
  rfl

/-! ### Definitions of `eta0` and `etaHat` -/

/-- `η₀(t) := sup { H(π) : π ∈ Δ(K), I(K; Y₁)_π ≤ t }`. -/
noncomputable def eta0 {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W : BroadcastChannel X Y₁ Y₂) (t : ℝ) : ℝ :=
  sSup { h : ℝ | ∃ π : ProbDist (RowClass W),
    (reducedCh W).mutualInfo π ≤ t ∧ h = shannonEntropy π }

/-- Least concave majorant `η̂(t) := inf { a + b t : a, b ∈ ℝ, ∀ s ≥ 0, a + b s ≥ η₀(s) }`. -/
noncomputable def etaHat {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W : BroadcastChannel X Y₁ Y₂) (t : ℝ) : ℝ :=
  sInf { v : ℝ | ∃ a b : ℝ, (∀ s : ℝ, 0 ≤ s → eta0 W s ≤ a + b * s) ∧ v = a + b * t }

/-! ### Part (a): Properties of `eta0` -/

/-- Point-mass distribution `δ_a` on a finite type. -/
noncomputable def ProbDist.delta {α : Type*} [Fintype α] [DecidableEq α] (a : α) : ProbDist α where
  pmf x := if x = a then 1 else 0
  nonneg x := by split_ifs <;> norm_num
  sum_one := by simp

lemma shannonEntropy_delta {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    shannonEntropy (ProbDist.delta a) = 0 := by
  unfold shannonEntropy ProbDist.delta
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases h : x = a
  · subst h; simp [negPLogP, log2]
  · simp [h, negPLogP]

lemma dmc_mutualInfo_delta {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (Ch : DMC α β) (a : α) : Ch.mutualInfo (ProbDist.delta a) = 0 := by
  have h1 : Ch.mutualInfo (ProbDist.delta a) ≤ shannonEntropy (ProbDist.delta a) := by
    unfold DMC.mutualInfo mutualInfo
    have hce := condEntropy_nonneg (Ch.joint (ProbDist.delta a))
    unfold condEntropy at hce
    rw [dmc_joint_fst]
    linarith
  have h2 := dmc_mutualInfo_nonneg Ch (ProbDist.delta a)
  rw [shannonEntropy_delta] at h1
  linarith

lemma shannonEntropy_eq_zero_of_reducedCh_mi_eq_zero
    {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W : BroadcastChannel X Y₁ Y₂) (π : ProbDist (RowClass W))
    (h0 : (reducedCh W).mutualInfo π = 0) :
    shannonEntropy π = 0 := by
  have hindep := (mutualInfo_eq_zero_iff_indep ((reducedCh W).joint π)).1 h0
  have hfst : ((reducedCh W).joint π).fst = π := dmc_joint_fst (reducedCh W) π
  rw [hfst] at hindep
  -- Every k in supp(π) has the same transition row `((reducedCh W).joint π).snd.pmf`
  have hrow : ∀ k : RowClass W, 0 < π.pmf k →
      (reducedCh W).trans k = ((reducedCh W).joint π).snd.pmf := by
    intro k hk
    funext y₁
    have hpmf := congr_arg (fun Q : ProbDist (RowClass W × Y₁) => Q.pmf (k, y₁)) hindep
    simp only [DMC.joint, ProbDist.prod] at hpmf
    exact mul_left_cancel₀ hk.ne' hpmf
  -- Hence supp(π) has at most one element
  have huniq : ∀ k₁ k₂ : RowClass W, 0 < π.pmf k₁ → 0 < π.pmf k₂ → k₁ = k₂ := by
    intro k₁ k₂ h1 h2
    exact reducedCh_injective W ((hrow k₁ h1).trans (hrow k₂ h2).symm)
  -- Since ∑ π.pmf = 1, there exists a unique k₀ with π.pmf k₀ = 1
  have hex : ∃ k₀ : RowClass W, 0 < π.pmf k₀ := by
    by_contra h
    push Not at h
    have hsum : ∑ k : RowClass W, π.pmf k = 0 :=
      Finset.sum_eq_zero fun k _ => le_antisymm (h k) (π.nonneg k)
    linarith [π.sum_one]
  obtain ⟨k₀, hk₀⟩ := hex
  have hother : ∀ k : RowClass W, k ≠ k₀ → π.pmf k = 0 := by
    intro k hk
    by_contra hne
    have hpos : 0 < π.pmf k := lt_of_le_of_ne (π.nonneg k) (Ne.symm hne)
    exact hk (huniq k k₀ hpos hk₀)
  have hk₀_one : π.pmf k₀ = 1 := by
    have hsum := π.sum_one
    rw [Finset.sum_eq_single k₀ (fun k _ hk => hother k hk) (by simp)] at hsum
    exact hsum
  have hπ : π = ProbDist.delta k₀ := by
    refine probDist_eq_of_toVec ?_
    funext k
    unfold toVec ProbDist.delta
    by_cases h : k = k₀
    · subst h; simp [hk₀_one]
    · simp [h, hother k h]
  rw [hπ, shannonEntropy_delta]

lemma eta0_set_nonempty {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂] [Nonempty X]
    (W : BroadcastChannel X Y₁ Y₂) {t : ℝ} (ht : 0 ≤ t) :
    { h : ℝ | ∃ π : ProbDist (RowClass W),
      (reducedCh W).mutualInfo π ≤ t ∧ h = shannonEntropy π }.Nonempty := by
  let k₀ : RowClass W := Classical.arbitrary _
  refine ⟨0, ProbDist.delta k₀, ?_, (shannonEntropy_delta k₀).symm⟩
  rw [dmc_mutualInfo_delta]
  exact ht

lemma eta0_set_bddAbove {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂] [Nonempty X]
    (W : BroadcastChannel X Y₁ Y₂) (t : ℝ) :
    BddAbove { h : ℝ | ∃ π : ProbDist (RowClass W),
      (reducedCh W).mutualInfo π ≤ t ∧ h = shannonEntropy π } := by
  refine ⟨log2 (Fintype.card (RowClass W) : ℝ), ?_⟩
  rintro h ⟨π, -, rfl⟩
  exact shannonEntropy_le_log2_card π

/-- Lemma 1(a) attainment: `η₀(t)` is attained by some `π ∈ Δ(K)` with `ι(π) ≤ t`. -/
theorem eta0_attained {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂] [Nonempty X]
    (W : BroadcastChannel X Y₁ Y₂) {t : ℝ} (ht : 0 ≤ t) :
    ∃ π : ProbDist (RowClass W), (reducedCh W).mutualInfo π ≤ t ∧ shannonEntropy π = eta0 W t := by
  let K := RowClass W
  let S : Set (K → ℝ) := simplex K ∩ { p | dmcMIVec (reducedCh W) p ≤ t }
  have hS_comp : IsCompact S :=
    (isCompact_simplex K).inter_right (isClosed_le (continuous_dmcMIVec (reducedCh W)) continuous_const)
  have hS_ne : S.Nonempty := by
    let k₀ : K := Classical.arbitrary K
    refine ⟨toVec (ProbDist.delta k₀), toVec_mem_simplex _, ?_⟩
    change dmcMIVec (reducedCh W) (toVec (ProbDist.delta k₀)) ≤ t
    rw [dmcMIVec_toVec, dmc_mutualInfo_delta]
    exact ht
  obtain ⟨p, hpS, hpmax⟩ := hS_comp.exists_isMaxOn hS_ne continuous_entropyVec.continuousOn
  have hp_mi : (reducedCh W).mutualInfo (ofSimplex hpS.1) ≤ t := by
    rw [← dmcMIVec_toVec, toVec_ofSimplex]; exact hpS.2
  refine ⟨ofSimplex hpS.1, hp_mi, ?_⟩
  · apply le_antisymm
    · exact le_csSup (eta0_set_bddAbove W t) ⟨ofSimplex hpS.1, hp_mi, rfl⟩
    · refine csSup_le (eta0_set_nonempty W ht) ?_
      rintro h ⟨π, hπ, rfl⟩
      have hmem : toVec π ∈ S := ⟨toVec_mem_simplex π, by
        change dmcMIVec (reducedCh W) (toVec π) ≤ t
        rwa [dmcMIVec_toVec]⟩
      rw [← entropyVec_toVec, ← entropyVec_toVec, toVec_ofSimplex]
      exact hpmax hmem

lemma eta0_nonneg {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂] [Nonempty X]
    (W : BroadcastChannel X Y₁ Y₂) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ eta0 W t := by
  obtain ⟨π, -, hπ⟩ := eta0_attained W ht
  rw [← hπ]
  exact shannonEntropy_nonneg π

lemma eta0_le_log2_card {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂] [Nonempty X]
    (W : BroadcastChannel X Y₁ Y₂) {t : ℝ} (ht : 0 ≤ t) :
    eta0 W t ≤ log2 (Fintype.card (RowClass W) : ℝ) := by
  obtain ⟨π, -, hπ⟩ := eta0_attained W ht
  rw [← hπ]
  exact shannonEntropy_le_log2_card π

lemma eta0_mono {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂] [Nonempty X]
    (W : BroadcastChannel X Y₁ Y₂) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    eta0 W s ≤ eta0 W t := by
  refine csSup_le_csSup (eta0_set_bddAbove W t) (eta0_set_nonempty W hs) ?_
  rintro h ⟨π, hπ, rfl⟩
  exact ⟨π, hπ.trans hst, rfl⟩

lemma eta0_zero {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂] [Nonempty X]
    (W : BroadcastChannel X Y₁ Y₂) : eta0 W 0 = 0 := by
  obtain ⟨π, hπ, heq⟩ := eta0_attained W le_rfl
  have h0 : (reducedCh W).mutualInfo π = 0 :=
    le_antisymm hπ (dmc_mutualInfo_nonneg (reducedCh W) π)
  rw [← heq]
  exact shannonEntropy_eq_zero_of_reducedCh_mi_eq_zero W π h0

/-- Lemma 1(a) right-continuity at `0`: `lim_{t → 0⁺} η₀(t) = 0`. -/
theorem eta0_tendsto_zero {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂] [Nonempty X]
    (W : BroadcastChannel X Y₁ Y₂) :
    Filter.Tendsto (eta0 W) (𝓝[≥] (0 : ℝ)) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  by_contra h
  push Not at h
  -- For every n, pick t_n ∈ [0, 1/(n+1)) with eta0 W t_n ≥ ε
  have hex : ∀ n : ℕ, ∃ t : ℝ, 0 ≤ t ∧ t < 1 / ((n : ℝ) + 1) ∧ ε ≤ eta0 W t := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨t, ht0, hdist, hge⟩ := h (1 / ((n : ℝ) + 1)) hpos
    refine ⟨t, ht0, ?_, ?_⟩
    · rw [Real.dist_eq, sub_zero, abs_of_nonneg ht0] at hdist; exact hdist
    · rw [Real.dist_eq, sub_zero, abs_of_nonneg (eta0_nonneg W ht0)] at hge; exact hge
  choose t ht0 htlt htge using hex
  have hatt : ∀ n, ∃ π : ProbDist (RowClass W),
      (reducedCh W).mutualInfo π ≤ t n ∧ shannonEntropy π = eta0 W (t n) :=
    fun n => eta0_attained W (ht0 n)
  choose π hπmi hπH using hatt
  -- Extract convergent subsequence in compact `simplex (RowClass W)`
  obtain ⟨p, hp, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_simplex (RowClass W)).tendsto_subseq (fun n => toVec_mem_simplex (π n))
  have hmi_lim : Filter.Tendsto (fun n => dmcMIVec (reducedCh W) (toVec (π (φ n))))
      Filter.atTop (𝓝 (dmcMIVec (reducedCh W) p)) :=
    (continuous_dmcMIVec (reducedCh W)).continuousAt.tendsto.comp hφ_lim
  have hH_lim : Filter.Tendsto (fun n => entropyVec (toVec (π (φ n))))
      Filter.atTop (𝓝 (entropyVec p)) :=
    continuous_entropyVec.continuousAt.tendsto.comp hφ_lim
  have ht_lim : Filter.Tendsto (fun n => t (φ n)) Filter.atTop (𝓝 0) := by
    refine squeeze_zero (fun n => ht0 (φ n)) (fun n => (htlt (φ n)).le) ?_
    exact (tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ_mono.tendsto_atTop
  have hmi_le : dmcMIVec (reducedCh W) p ≤ 0 :=
    le_of_tendsto_of_tendsto hmi_lim ht_lim (Filter.Eventually.of_forall fun n => by
      dsimp only; rw [dmcMIVec_toVec]; exact hπmi (φ n))
  have hmi_eq : (reducedCh W).mutualInfo (ofSimplex hp) = 0 := by
    apply le_antisymm
    · rwa [← dmcMIVec_toVec, toVec_ofSimplex]
    · exact dmc_mutualInfo_nonneg _ _
  have hH_zero : entropyVec p = 0 := by
    rw [← toVec_ofSimplex hp, entropyVec_toVec]
    exact shannonEntropy_eq_zero_of_reducedCh_mi_eq_zero W (ofSimplex hp) hmi_eq
  have hH_ge : ε ≤ entropyVec p :=
    ge_of_tendsto hH_lim (Filter.Eventually.of_forall fun n => by
      rw [entropyVec_toVec, hπH (φ n)]; exact htge (φ n))
  linarith

/-! ### Part (b): Properties of the least concave majorant `etaHat` -/

lemma etaHat_set_nonempty {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂] [Nonempty X]
    (W : BroadcastChannel X Y₁ Y₂) (t : ℝ) :
    { v : ℝ | ∃ a b : ℝ, (∀ s : ℝ, 0 ≤ s → eta0 W s ≤ a + b * s) ∧ v = a + b * t }.Nonempty := by
  refine ⟨log2 (Fintype.card (RowClass W) : ℝ), log2 (Fintype.card (RowClass W) : ℝ), 0, ?_, by ring⟩
  intro s hs
  simpa using eta0_le_log2_card W hs

lemma etaHat_set_bddBelow {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂] [Nonempty X]
    (W : BroadcastChannel X Y₁ Y₂) {t : ℝ} (ht : 0 ≤ t) :
    BddBelow { v : ℝ | ∃ a b : ℝ, (∀ s : ℝ, 0 ≤ s → eta0 W s ≤ a + b * s) ∧ v = a + b * t } := by
  refine ⟨eta0 W t, ?_⟩
  rintro v ⟨a, b, hab, rfl⟩
  exact hab t ht

lemma eta0_le_etaHat {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂] [Nonempty X]
    (W : BroadcastChannel X Y₁ Y₂) {t : ℝ} (ht : 0 ≤ t) :
    eta0 W t ≤ etaHat W t :=
  le_csInf (etaHat_set_nonempty W t) fun _ ⟨_, _, hab, hv⟩ => hv ▸ hab t ht

lemma etaHat_nonneg {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂] [Nonempty X]
    (W : BroadcastChannel X Y₁ Y₂) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ etaHat W t :=
  (eta0_nonneg W ht).trans (eta0_le_etaHat W ht)

lemma etaHat_le_affine {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂] [Nonempty X]
    (W : BroadcastChannel X Y₁ Y₂) {a b : ℝ} (hab : ∀ s : ℝ, 0 ≤ s → eta0 W s ≤ a + b * s)
    {t : ℝ} (ht : 0 ≤ t) :
    etaHat W t ≤ a + b * t :=
  csInf_le (etaHat_set_bddBelow W ht) ⟨a, b, hab, rfl⟩

lemma etaHat_slope_nonneg {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂] [Nonempty X]
    (W : BroadcastChannel X Y₁ Y₂) {a b : ℝ} (hab : ∀ s : ℝ, 0 ≤ s → eta0 W s ≤ a + b * s) :
    0 ≤ b := by
  by_contra hb
  push Not at hb
  let s := max 0 ((-a - 1) / b)
  have hs0 : 0 ≤ s := le_max_left _ _
  have h1 := eta0_nonneg W hs0
  have h2 := hab s hs0
  have h3 : (-a - 1) / b ≤ s := le_max_right _ _
  have h4 : b * s ≤ b * ((-a - 1) / b) := mul_le_mul_of_nonpos_left h3 hb.le
  rw [mul_div_cancel₀ _ hb.ne] at h4
  linarith

lemma etaHat_mono {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂] [Nonempty X]
    (W : BroadcastChannel X Y₁ Y₂) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    etaHat W s ≤ etaHat W t := by
  refine le_csInf (etaHat_set_nonempty W t) ?_
  rintro v ⟨a, b, hab, rfl⟩
  have hb : 0 ≤ b := etaHat_slope_nonneg W hab
  exact (etaHat_le_affine W hab hs).trans (by nlinarith)

lemma etaHat_concave {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂] [Nonempty X]
    (W : BroadcastChannel X Y₁ Y₂) :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) (etaHat W) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
  have hxy : 0 ≤ a * x + b * y := add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  refine le_csInf (etaHat_set_nonempty W (a * x + b * y)) ?_
  rintro v ⟨c, d, hcd, rfl⟩
  have h1 : etaHat W x ≤ c + d * x := etaHat_le_affine W hcd hx
  have h2 : etaHat W y ≤ c + d * y := etaHat_le_affine W hcd hy
  simp only [smul_eq_mul]
  calc a * etaHat W x + b * etaHat W y
      ≤ a * (c + d * x) + b * (c + d * y) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
    _ = (a + b) * c + d * (a * x + b * y) := by ring
    _ = c + d * (a * x + b * y) := by rw [hab, one_mul]

lemma etaHat_le_secant {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂] [Nonempty X]
    (W : BroadcastChannel X Y₁ Y₂) {s : ℝ} (hs : 0 < s) {t : ℝ} (ht : 0 ≤ t) :
    etaHat W t ≤ eta0 W s + (log2 (Fintype.card (RowClass W) : ℝ) / s) * t := by
  refine etaHat_le_affine W (fun u hu => ?_) ht
  have hcard_ge : (1 : ℝ) ≤ (Fintype.card (RowClass W) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := RowClass W)
  have hlog_nn : 0 ≤ log2 (Fintype.card (RowClass W) : ℝ) := by
    unfold log2
    exact div_nonneg (Real.log_nonneg hcard_ge) (Real.log_pos one_lt_two).le
  by_cases hus : u ≤ s
  · have h1 := eta0_mono W hu hus
    have h2 : 0 ≤ (log2 (Fintype.card (RowClass W) : ℝ) / s) * u := by positivity
    linarith
  · push Not at hus
    have h1 := eta0_le_log2_card W hu
    have h2 := eta0_nonneg W hs.le
    have h3 : log2 (Fintype.card (RowClass W) : ℝ) ≤
        (log2 (Fintype.card (RowClass W) : ℝ) / s) * u := by
      calc log2 (Fintype.card (RowClass W) : ℝ)
          = (log2 (Fintype.card (RowClass W) : ℝ) / s) * s := by field_simp [hs.ne']
        _ ≤ (log2 (Fintype.card (RowClass W) : ℝ) / s) * u :=
            mul_le_mul_of_nonneg_left hus.le (div_nonneg hlog_nn hs.le)
    linarith

lemma etaHat_zero {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂] [Nonempty X]
    (W : BroadcastChannel X Y₁ Y₂) : etaHat W 0 = 0 := by
  apply le_antisymm
  · by_contra h
    push Not at h
    have hlim := eta0_tendsto_zero W
    rw [Metric.tendsto_nhdsWithin_nhds] at hlim
    obtain ⟨δ, hδ, hδ_lt⟩ := hlim (etaHat W 0 / 2) (by linarith)
    let s := δ / 2
    have hs : 0 < s := by positivity
    have hsec := etaHat_le_secant W hs le_rfl
    simp only [mul_zero, add_zero] at hsec
    have hdist : dist s 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs]; dsimp only [s]; linarith
    have hlt := hδ_lt hs.le hdist
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (eta0_nonneg W hs.le)] at hlt
    linarith
  · exact etaHat_nonneg W le_rfl

lemma etaHat_tendsto_zero {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂] [Nonempty X]
    (W : BroadcastChannel X Y₁ Y₂) :
    Filter.Tendsto (etaHat W) (𝓝[≥] (0 : ℝ)) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hlim := eta0_tendsto_zero W
  rw [Metric.tendsto_nhdsWithin_nhds] at hlim
  obtain ⟨δ, hδ, hδ_lt⟩ := hlim (ε / 2) (by linarith)
  let s := δ / 2
  have hs : 0 < s := by positivity
  have h0s : eta0 W s < ε / 2 := by
    have hd : dist s 0 < δ := by rw [Real.dist_eq, sub_zero, abs_of_pos hs]; dsimp only [s]; linarith
    have := hδ_lt hs.le hd
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (eta0_nonneg W hs.le)] at this
  let L := log2 (Fintype.card (RowClass W) : ℝ) / s + 1
  have hL : 0 < L := by
    have hcard_ge : (1 : ℝ) ≤ (Fintype.card (RowClass W) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := RowClass W)
    have hlog_nn : 0 ≤ log2 (Fintype.card (RowClass W) : ℝ) := by
      unfold log2; exact div_nonneg (Real.log_nonneg hcard_ge) (Real.log_pos one_lt_two).le
    have : 0 ≤ log2 (Fintype.card (RowClass W) : ℝ) / s := div_nonneg hlog_nn hs.le
    linarith
  refine ⟨ε / (2 * L), by positivity, fun t ht0 htdist => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ht0] at htdist
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (etaHat_nonneg W ht0)]
  have hsec := etaHat_le_secant W hs ht0
  have hmul : (log2 (Fintype.card (RowClass W) : ℝ) / s) * t ≤ L * t :=
    mul_le_mul_of_nonneg_right (by linarith) ht0
  have hLt : L * t < ε / 2 := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * L)).1 htdist
    linarith
  linarith

lemma etaHat_continuousOn {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂] [Nonempty X]
    (W : BroadcastChannel X Y₁ Y₂) :
    ContinuousOn (etaHat W) (Set.Ici (0 : ℝ)) := by
  intro t ht
  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ t from ht) with rfl | htpos
  · exact (etaHat_tendsto_zero W).mono_right (by rw [etaHat_zero])
  · have hopen : ContinuousOn (etaHat W) (Set.Ioi (0 : ℝ)) :=
      ((etaHat_concave W).subset Set.Ioi_subset_Ici_self (convex_Ioi 0)).continuousOn isOpen_Ioi
    exact (hopen.continuousAt (isOpen_Ioi.mem_nhds htpos)).continuousWithinAt

/-! ### Part (c): Conditional-entropy Jensen inequality `H(K | U) ≤ η̂(I(K; Y₁ | U))` -/

/-- Conditioning a finite distribution `P : ProbDist (U × K)` on `U = u` (with `P.fst.pmf u > 0`). -/
noncomputable def condDist {U K : Type*} [Fintype U] [Fintype K]
    (P : ProbDist (U × K)) (u : U) (hu : 0 < P.fst.pmf u) : ProbDist K where
  pmf k := P.pmf (u, k) / P.fst.pmf u
  nonneg k := div_nonneg (P.nonneg (u, k)) hu.le
  sum_one := by
    rw [← Finset.sum_div]
    exact div_self hu.ne'

lemma condEntropy_eq_sum_condDist {U K : Type*} [Fintype U] [Fintype K]
    (P : ProbDist (U × K)) :
    condEntropy (P.map Prod.swap) =
      ∑ u : U, if h : 0 < P.fst.pmf u then P.fst.pmf u * shannonEntropy (condDist P u h) else 0 := by
  classical
  have hswap_snd : (P.map Prod.swap).snd = P.fst := snd_map_swap P
  unfold condEntropy
  rw [shannonEntropy_swap, hswap_snd]
  unfold shannonEntropy
  rw [Fintype.sum_prod_type]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hu : 0 < P.fst.pmf u
  · rw [dif_pos hu]
    unfold condDist
    rw [Finset.mul_sum]
    have hsum_eq : ∑ k : K, P.fst.pmf u * negPLogP (P.pmf (u, k) / P.fst.pmf u) =
        ∑ k : K, (negPLogP (P.pmf (u, k)) + P.pmf (u, k) * log2 (P.fst.pmf u)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hpk : P.pmf (u, k) ≤ 0
      · have hp0 : P.pmf (u, k) = 0 := le_antisymm hpk (P.nonneg _)
        simp [hp0, negPLogP]
      · push Not at hpk
        have hdiv : 0 < P.pmf (u, k) / P.fst.pmf u := div_pos hpk hu
        unfold negPLogP
        rw [if_neg (not_le.mpr hdiv), if_neg (not_le.mpr hpk), log2_div_pos hpk hu]
        field_simp [hu.ne']
        ring
    rw [hsum_eq, Finset.sum_add_distrib, ← Finset.sum_mul]
    have hfst_u : ∑ k : K, P.pmf (u, k) = P.fst.pmf u := rfl
    rw [hfst_u]
    unfold negPLogP
    rw [if_neg (not_le.mpr hu)]
    ring
  · rw [dif_neg hu]
    have hu0 : P.fst.pmf u = 0 := le_antisymm (not_lt.mp hu) (P.fst.nonneg u)
    have hall : ∀ k : K, P.pmf (u, k) = 0 := fun k => by
      have hle : P.pmf (u, k) ≤ ∑ k' : K, P.pmf (u, k') :=
        Finset.single_le_sum (fun k' _ => P.nonneg (u, k')) (Finset.mem_univ k)
      have : ∑ k' : K, P.pmf (u, k') = 0 := hu0
      linarith [P.nonneg (u, k)]
    simp [hu0, hall, negPLogP]

lemma condMutualInfo_channel_eq_sum {U K Y : Type*} [Fintype U] [Fintype K] [Fintype Y]
    (Ch : DMC K Y) (P : ProbDist (U × K)) :
    let J : ProbDist ((U × K) × Y) := (dmcPrecomp Ch Prod.snd).joint P
    condMutualInfo (J.map (fun z => (z.1.2, z.2, z.1.1))) =
      ∑ u : U, if h : 0 < P.fst.pmf u then P.fst.pmf u * Ch.mutualInfo (condDist P u h) else 0 := by
  classical
  intro J
  -- Express I(K; Y | U) = H(K | U) + H(Y | U) - H(K, Y | U)
  -- and use condEntropy_eq_sum_condDist on each term
  have h1 : (J.map (fun z => (z.1.2, z.2, z.1.1))).map (fun t => (t.1, t.2.2)) =
      P.map Prod.swap := by
    rw [map_comp_eq]
    refine probDist_eq_of_toVec ?_
    funext ku
    simp only [toVec, ProbDist.map, J, DMC.joint, dmcPrecomp, Function.comp_def]
    rw [Fintype.sum_prod_type]
    have hsub : ∀ uk : U × K,
        (∑ y : Y, if (uk.2, uk.1) = ku then P.pmf uk * Ch.trans uk.2 y else 0) =
        if Prod.swap uk = ku then P.pmf uk else 0 := fun uk => by
      by_cases h : (uk.2, uk.1) = ku
      · simp [h, Prod.swap, ← Finset.mul_sum, Ch.sum_one]
      · simp [h, Prod.swap]
    exact Finset.sum_congr rfl fun uk _ => by convert hsub uk
  have hPz : (J.map (fun z => (z.1.2, z.2, z.1.1))).map (fun t => t.2.2) = P.fst := by
    rw [map_comp_eq]
    refine probDist_eq_of_toVec ?_
    funext u
    simp only [toVec, ProbDist.map, ProbDist.fst, J, DMC.joint, dmcPrecomp, Function.comp_def]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single u]
    · refine Finset.sum_congr rfl fun k _ => ?_
      simp [← Finset.mul_sum, Ch.sum_one]
    · intro u' _ hu'; refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun y _ => by simp [hu']
    · simp
  -- Let P_UY = J.map (u, y) and P_U_KY = J.map (u, (k, y))
  let P_UY : ProbDist (U × Y) := J.map (fun z => (z.1.1, z.2))
  let P_UKY : ProbDist (U × (K × Y)) := J.map (fun z => (z.1.1, (z.1.2, z.2)))
  have hUY_fst : P_UY.fst = P.fst := by
    refine probDist_eq_of_toVec ?_
    funext u
    simp only [toVec, ProbDist.fst, P_UY, ProbDist.map, J, DMC.joint, dmcPrecomp]
    rw [Finset.sum_comm]
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single u]
    · refine Finset.sum_congr rfl fun k _ => ?_
      have hsub : ∀ y : Y,
          (∑ y' : Y, if (u, y) = (u, y') then P.pmf (u, k) * Ch.trans k y else 0) =
          P.pmf (u, k) * Ch.trans k y := fun y => by
        rw [Finset.sum_eq_single y]; simp; intro y' _ hy; simp [Ne.symm hy]; simp
      simp_rw [hsub, ← Finset.mul_sum, Ch.sum_one, mul_one]
    · intro u' _ hu'; refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun y _ =>
        Finset.sum_eq_zero fun y' _ => by simp [hu']
    · simp
  have hUKY_fst : P_UKY.fst = P.fst := by
    refine probDist_eq_of_toVec ?_
    funext u
    simp only [toVec, ProbDist.fst, P_UKY, ProbDist.map, J, DMC.joint, dmcPrecomp]
    rw [Finset.sum_comm]
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single u]
    · refine Finset.sum_congr rfl fun k _ => ?_
      have hsub : ∀ y : Y,
          (∑ k' : K, ∑ y' : Y, if (u, k, y) = (u, k', y') then P.pmf (u, k) * Ch.trans k y else 0) =
          P.pmf (u, k) * Ch.trans k y := fun y => by
        rw [Finset.sum_eq_single k]
        · rw [Finset.sum_eq_single y]; simp; intro y' _ hy; simp [Ne.symm hy]; simp
        · intro k' _ hk; refine Finset.sum_eq_zero fun y' _ => by simp [Ne.symm hk]
        · simp
      simp_rw [hsub, ← Finset.mul_sum, Ch.sum_one, mul_one]
    · intro u' _ hu'; refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun y _ =>
        Finset.sum_eq_zero fun k' _ => Finset.sum_eq_zero fun y' _ => by simp [hu']
    · simp
  have hUY_swap : (J.map (fun z => (z.1.2, z.2, z.1.1))).map (fun t => (t.2.1, t.2.2)) =
      P_UY.map Prod.swap := by
    rw [map_comp_eq, map_comp_eq]; rfl
  have hUKY_ent : shannonEntropy (J.map (fun z => (z.1.2, z.2, z.1.1))) =
      shannonEntropy (P_UKY.map Prod.swap) := by
    let e : K × Y × U ≃ (K × Y) × U :=
      { toFun := fun t => ((t.1, t.2.1), t.2.2)
        invFun := fun t => (t.1.1, t.1.2, t.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← shannonEntropy_map_equiv e, map_comp_eq]
    congr 1
    rw [map_comp_eq]; rfl
  have hCMI : condMutualInfo (J.map (fun z => (z.1.2, z.2, z.1.1))) =
      condEntropy (P.map Prod.swap) + condEntropy (P_UY.map Prod.swap) -
        condEntropy (P_UKY.map Prod.swap) := by
    unfold condMutualInfo condEntropy
    rw [h1, hUY_swap, hUKY_ent, hPz, snd_map_swap, snd_map_swap, snd_map_swap,
      hUY_fst, hUKY_fst]
    ring
  rw [hCMI, condEntropy_eq_sum_condDist P, condEntropy_eq_sum_condDist P_UY,
    condEntropy_eq_sum_condDist P_UKY]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hu : 0 < P.fst.pmf u
  · have hu1 : 0 < P_UY.fst.pmf u := by rwa [hUY_fst]
    have hu2 : 0 < P_UKY.fst.pmf u := by rwa [hUKY_fst]
    rw [dif_pos hu, dif_pos hu, dif_pos hu1, dif_pos hu2, hUY_fst, hUKY_fst]
    have hcond_UKY : condDist P_UKY u hu2 = Ch.joint (condDist P u hu) := by
      refine probDist_eq_of_toVec ?_
      funext ⟨k, y⟩
      have hden : P_UKY.fst.pmf u = P.fst.pmf u := congr_arg (fun Q => Q.pmf u) hUKY_fst
      simp only [toVec, condDist, DMC.joint, hden]
      simp only [P_UKY, ProbDist.map, J, DMC.joint, dmcPrecomp]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single (u, k)]
      · rw [Finset.sum_eq_single y]
        · simp [mul_div_right_comm]
        · intro y' _ hy; simp [hy]
        · simp
      · intro uk _ huk
        refine Finset.sum_eq_zero fun y' _ => ?_
        have : ¬ (uk.1 = u ∧ uk.2 = k ∧ y' = y) := fun ⟨h1, h2, _⟩ => huk (Prod.ext h1 h2)
        simp [this]
      · simp
    have hcond_UY : condDist P_UY u hu1 = (Ch.joint (condDist P u hu)).snd := by
      refine probDist_eq_of_toVec ?_
      funext y
      have hden : P_UY.fst.pmf u = P.fst.pmf u := congr_arg (fun Q => Q.pmf u) hUY_fst
      simp only [toVec, condDist, ProbDist.snd, DMC.joint, hden]
      simp only [P_UY, ProbDist.map, J, DMC.joint, dmcPrecomp]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single u]
      · simp only [Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_eq_single y]
        · simp [mul_div_right_comm]
        · intro y' _ hy; simp [hy]
        · simp
      · intro u' _ hu'
        refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun y' _ => ?_
        simp [hu']
      · simp
    rw [hcond_UKY, hcond_UY]
    unfold DMC.mutualInfo mutualInfo
    rw [dmc_joint_fst]
    ring
  · have hu1 : ¬ 0 < P_UY.fst.pmf u := by rwa [hUY_fst]
    have hu2 : ¬ 0 < P_UKY.fst.pmf u := by rwa [hUKY_fst]
    rw [dif_neg hu, dif_neg hu, dif_neg hu1, dif_neg hu2]
    ring

/-- **Lemma 1 (`lem:modulus`, Part (c))**: For any finite `U` and Markov chain `U - K - Y₁`
through the reduced channel `A = reducedCh W`, `H(K | U) ≤ η̂(I(K; Y₁ | U))`. -/
theorem modulus_condEntropy_le {U X Y₁ Y₂ : Type*}
    [Fintype U] [Fintype X] [Fintype Y₁] [Fintype Y₂] [Nonempty X]
    (W : BroadcastChannel X Y₁ Y₂) (P : ProbDist (U × RowClass W)) :
    let J := (dmcPrecomp (reducedCh W) Prod.snd).joint P
    condEntropy (P.map Prod.swap) ≤
      etaHat W (condMutualInfo (J.map (fun z => (z.1.2, z.2, z.1.1)))) := by
  classical
  intro J
  rw [condEntropy_eq_sum_condDist P, condMutualInfo_channel_eq_sum (reducedCh W) P]
  have hMI_nn : 0 ≤ ∑ u : U, if h : 0 < P.fst.pmf u then
      P.fst.pmf u * (reducedCh W).mutualInfo (condDist P u h) else 0 :=
    Finset.sum_nonneg fun u _ => by
      split_ifs with h
      · exact mul_nonneg h.le (dmc_mutualInfo_nonneg _ _)
      · exact le_rfl
  refine le_csInf (etaHat_set_nonempty W _) ?_
  rintro v ⟨a, b, hab, rfl⟩
  have hstep : ∀ u : U,
      (if h : 0 < P.fst.pmf u then P.fst.pmf u * shannonEntropy (condDist P u h) else 0) ≤
      P.fst.pmf u * a + b * (if h : 0 < P.fst.pmf u then
        P.fst.pmf u * (reducedCh W).mutualInfo (condDist P u h) else 0) := fun u => by
    by_cases hu : 0 < P.fst.pmf u
    · rw [dif_pos hu, dif_pos hu]
      have hmi := dmc_mutualInfo_nonneg (reducedCh W) (condDist P u hu)
      have hH : shannonEntropy (condDist P u hu) ≤ eta0 W ((reducedCh W).mutualInfo (condDist P u hu)) :=
        le_csSup (eta0_set_bddAbove W _) ⟨condDist P u hu, le_rfl, rfl⟩
      have haff := hab _ hmi
      have hle : shannonEntropy (condDist P u hu) ≤ a + b * (reducedCh W).mutualInfo (condDist P u hu) :=
        hH.trans haff
      nlinarith
    · rw [dif_neg hu, dif_neg hu]
      have hu0 : P.fst.pmf u = 0 := le_antisymm (not_lt.mp hu) (P.fst.nonneg u)
      simp [hu0]
  calc ∑ u : U, (if h : 0 < P.fst.pmf u then P.fst.pmf u * shannonEntropy (condDist P u h) else 0)
      ≤ ∑ u : U, (P.fst.pmf u * a + b * (if h : 0 < P.fst.pmf u then
          P.fst.pmf u * (reducedCh W).mutualInfo (condDist P u h) else 0)) :=
        Finset.sum_le_sum fun u _ => hstep u
    _ = (∑ u : U, P.fst.pmf u) * a + b * (∑ u : U, if h : 0 < P.fst.pmf u then
          P.fst.pmf u * (reducedCh W).mutualInfo (condDist P u h) else 0) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    _ = a + b * (∑ u : U, if h : 0 < P.fst.pmf u then
          P.fst.pmf u * (reducedCh W).mutualInfo (condDist P u h) else 0) := by
        rw [P.fst.sum_one, one_mul]

/-- Bundled **Lemma 1 (`lem:modulus`)** statement combining Parts (a), (b), and (c). -/
theorem modulus_properties {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂] [Nonempty X]
    (W : BroadcastChannel X Y₁ Y₂) :
    -- (a) eta0 nondecreasing, eta0 0 = 0, lim_{t → 0⁺} eta0 t = 0
    (∀ s t, 0 ≤ s → s ≤ t → eta0 W s ≤ eta0 W t) ∧
    eta0 W 0 = 0 ∧
    Filter.Tendsto (eta0 W) (𝓝[≥] (0 : ℝ)) (𝓝 0) ∧
    -- (b) etaHat concave, nondecreasing, continuous on [0, ∞), etaHat 0 = 0, lim_{t → 0⁺} etaHat t = 0
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) (etaHat W) ∧
    (∀ s t, 0 ≤ s → s ≤ t → etaHat W s ≤ etaHat W t) ∧
    ContinuousOn (etaHat W) (Set.Ici (0 : ℝ)) ∧
    etaHat W 0 = 0 ∧
    Filter.Tendsto (etaHat W) (𝓝[≥] (0 : ℝ)) (𝓝 0) ∧
    -- (c) H(K | U) ≤ etaHat(I(K; Y₁ | U)) for all finite U with U - K - Y₁
    (∀ (kU : ℕ) (P : ProbDist (Fin kU × RowClass W)),
      let J := (dmcPrecomp (reducedCh W) Prod.snd).joint P
      condEntropy (P.map Prod.swap) ≤
        etaHat W (condMutualInfo (J.map (fun z => (z.1.2, z.2, z.1.1))))) :=
  ⟨fun _ _ hs hst => eta0_mono W hs hst,
   eta0_zero W,
   eta0_tendsto_zero W,
   etaHat_concave W,
   fun _ _ hs hst => etaHat_mono W hs hst,
   etaHat_continuousOn W,
   etaHat_zero W,
   etaHat_tendsto_zero W,
   fun _ P => modulus_condEntropy_le W P⟩

end InfoTheory.PaperProofs.BroadcastChannelCornerDuality
