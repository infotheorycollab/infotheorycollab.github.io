import InfoTheory.PaperProofs.UniversalPolarCodesCompoundGapSupport.UnionBound
import InfoTheory.PaperProofs.UniversalPolarCodesCompoundGapSupport.CitedInputs

/-!
# Proposition 1(3): the polarizing finite-family limit

For a finite family `F` of BMS channels let
`M_k(F) = ℓ^{-k} Σ_{v ∈ [ℓ]^k} max_{W ∈ F} H(W_k^{(v)})`.
`M_k` is nondecreasing in `k` and bounded by one. The depth-`k` converse gives
`R_G(F) ≤ 1 - M_k(F)` under standard ties. For a polarizing kernel, KSU's
Theorem 9 and the entropy union bound give `R_G(F) ≥ 1 - lim_k M_k(F)` under
arbitrary ties. Hence, under standard ties,
`R_G(F) = 1 - lim_k M_k(F)`. For two channels of equal capacity this is
`C - R_G({S, E}) = lim_k (1/2) E|H_k(S) - H_k(E)|`.
-/

open scoped BigOperators
open Filter Topology

namespace InfoTheory.PaperProofs.UniversalPolarCodesCompoundGap

open InfoTheory.Solutions.PolarCodeScalingExponent
open InfoTheory.Problems.PolarCodeScalingExponent

variable {ℓ : ℕ}

theorem IsPolarizing.one_lt {G : Fin ℓ → Fin ℓ → ZMod 2} (h : IsPolarizing ℓ G) : 1 < ℓ := by
  obtain ⟨i, j, hji, -⟩ := h.2 (Equiv.refl _)
  have := i.isLt
  have : j.val < i.val := hji
  omega

/-! ## The worst-case entropy profile -/

/-- Worst entropy over the family at the depth-`k` node `v`. -/
noncomputable def maxEnt (G : Fin ℓ → Fin ℓ → ZMod 2) (F : Finset FiniteBMS) (hF : F.Nonempty)
    (k : ℕ) (v : Fin k → Fin ℓ) : ℝ :=
  F.sup' hF fun W => (descend (FiniteBMS.child G) k W v).entropy

/-- `M_k(F)`: the average over depth-`k` nodes of the worst entropy. -/
noncomputable def maxEntMean (G : Fin ℓ → Fin ℓ → ZMod 2) (F : Finset FiniteBMS)
    (hF : F.Nonempty) (k : ℕ) : ℝ :=
  ((ℓ : ℝ) ^ k)⁻¹ * ∑ v : Fin k → Fin ℓ, maxEnt G F hF k v

theorem le_maxEnt (G : Fin ℓ → Fin ℓ → ZMod 2) {F : Finset FiniteBMS} (hF : F.Nonempty)
    {k : ℕ} (v : Fin k → Fin ℓ) {W : FiniteBMS} (hW : W ∈ F) :
    (descend (FiniteBMS.child G) k W v).entropy ≤ maxEnt G F hF k v :=
  Finset.le_sup' (f := fun W => (descend (FiniteBMS.child G) k W v).entropy) hW

theorem maxEnt_mem_Icc (G : Fin ℓ → Fin ℓ → ZMod 2) {F : Finset FiniteBMS} (hF : F.Nonempty)
    {k : ℕ} (v : Fin k → Fin ℓ) : maxEnt G F hF k v ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨W, hW⟩ := hF
  refine ⟨(FiniteBMS.entropy_mem_Icc _).1.trans (le_maxEnt G ⟨W, hW⟩ v hW), ?_⟩
  exact Finset.sup'_le _ _ fun W _ => (FiniteBMS.entropy_mem_Icc _).2

theorem maxEntMean_mem_Icc (hℓ : 0 < ℓ) (G : Fin ℓ → Fin ℓ → ZMod 2) {F : Finset FiniteBMS}
    (hF : F.Nonempty) (k : ℕ) : maxEntMean G F hF k ∈ Set.Icc (0 : ℝ) 1 := by
  have hpos : (0 : ℝ) < (ℓ : ℝ) ^ k := by positivity
  unfold maxEntMean
  refine ⟨mul_nonneg (inv_nonneg.mpr hpos.le)
    (Finset.sum_nonneg fun v _ => (maxEnt_mem_Icc G hF v).1), ?_⟩
  rw [inv_mul_le_iff₀ hpos, mul_one]
  calc ∑ v : Fin k → Fin ℓ, maxEnt G F hF k v ≤ ∑ _v : Fin k → Fin ℓ, (1 : ℝ) :=
        Finset.sum_le_sum fun v _ => (maxEnt_mem_Icc G hF v).2
    _ = (ℓ : ℝ) ^ k := by simp [Fintype.card_pi]

/-- `M_k(F)` is nondecreasing: refining a node can only expose more
disagreement between the channels. -/
theorem maxEntMean_le_succ (hℓ : 0 < ℓ) (G : Fin ℓ → Fin ℓ → ZMod 2)
    (hG : IsInvertibleKernel ℓ G) {F : Finset FiniteBMS} (hF : F.Nonempty) (k : ℕ) :
    maxEntMean G F hF k ≤ maxEntMean G F hF (k + 1) := by
  have hℓR : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  -- regroup depth-(k+1) nodes as (depth-k node, last branch)
  have hsplit : ∑ i : Fin (k + 1) → Fin ℓ, maxEnt G F hF (k + 1) i =
      ∑ v : Fin k → Fin ℓ, ∑ w : Fin 1 → Fin ℓ,
        F.sup' hF fun W => (descend (FiniteBMS.child G) 1
          (descend (FiniteBMS.child G) k W v) w).entropy := by
    rw [← sum_paths_split (I := Fin ℓ) (k := k) (n := 1) (fun v w =>
      F.sup' hF fun W => (descend (FiniteBMS.child G) 1
        (descend (FiniteBMS.child G) k W v) w).entropy)]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold maxEnt
    simp_rw [descend_split (FiniteBMS.child G) k 1]
  have hnode : ∀ v : Fin k → Fin ℓ, (ℓ : ℝ) * maxEnt G F hF k v ≤
      ∑ w : Fin 1 → Fin ℓ, F.sup' hF fun W => (descend (FiniteBMS.child G) 1
        (descend (FiniteBMS.child G) k W v) w).entropy := by
    intro v
    obtain ⟨W, hW, hmax⟩ := Finset.exists_mem_eq_sup' hF
      (fun W => (descend (FiniteBMS.child G) k W v).entropy)
    have hcons := sum_descend_entropy G hG 1 (descend (FiniteBMS.child G) k W v)
    rw [pow_one] at hcons
    unfold maxEnt
    rw [hmax, ← hcons]
    exact Finset.sum_le_sum fun w _ => Finset.le_sup'
      (f := fun W => (descend (FiniteBMS.child G) 1
        (descend (FiniteBMS.child G) k W v) w).entropy) hW
  unfold maxEntMean
  rw [hsplit, pow_succ, mul_inv, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (by positivity))
  rw [le_inv_mul_iff₀ hℓR, Finset.mul_sum]
  exact Finset.sum_le_sum fun v _ => hnode v

theorem maxEntMean_monotone (hℓ : 0 < ℓ) (G : Fin ℓ → Fin ℓ → ZMod 2)
    (hG : IsInvertibleKernel ℓ G) {F : Finset FiniteBMS} (hF : F.Nonempty) :
    Monotone (maxEntMean G F hF) :=
  monotone_nat_of_le_succ (maxEntMean_le_succ hℓ G hG hF)

theorem maxEntMean_bddAbove (hℓ : 0 < ℓ) (G : Fin ℓ → Fin ℓ → ZMod 2)
    {F : Finset FiniteBMS} (hF : F.Nonempty) : BddAbove (Set.range (maxEntMean G F hF)) :=
  ⟨1, by rintro _ ⟨k, rfl⟩; exact (maxEntMean_mem_Icc hℓ G hF k).2⟩

/-- `M_k(F)` converges, to its supremum. -/
theorem tendsto_maxEntMean (hℓ : 0 < ℓ) (G : Fin ℓ → Fin ℓ → ZMod 2)
    (hG : IsInvertibleKernel ℓ G) {F : Finset FiniteBMS} (hF : F.Nonempty) :
    Tendsto (maxEntMean G F hF) atTop (𝓝 (⨆ k, maxEntMean G F hF k)) :=
  tendsto_atTop_ciSup (maxEntMean_monotone hℓ G hG hF) (maxEntMean_bddAbove hℓ G hF)

/-! ## Converse -/

/-- Depth-`k` converse for a finite family, worst channel chosen per node. -/
theorem compoundRate_le_one_sub_maxEntMean (hℓ : 0 < ℓ) (G : Fin ℓ → Fin ℓ → ZMod 2)
    (hG : IsInvertibleKernel ℓ G) {F : Finset FiniteBMS} (hF : F.Nonempty) (D : DecoderFamily ℓ)
    (hD : ∀ W m A, IsStandardSC hℓ G W (D W m A)) (k : ℕ) :
    compoundRate ℓ ↑F (scError hℓ G D) ≤ 1 - maxEntMean G F hF k := by
  have hc := fun v : Fin k → Fin ℓ => Finset.exists_mem_eq_sup' hF
    (fun W => (descend (FiniteBMS.child G) k W v).entropy)
  choose choice hchoice hmax using hc
  have h := compoundRate_le_depth hℓ G hG (↑F) D hD k choice (fun v => hchoice v)
  unfold maxEntMean maxEnt
  simp_rw [hmax]
  exact h

theorem compoundRate_le_one_sub_iSup (hℓ : 0 < ℓ) (G : Fin ℓ → Fin ℓ → ZMod 2)
    (hG : IsInvertibleKernel ℓ G) {F : Finset FiniteBMS} (hF : F.Nonempty) (D : DecoderFamily ℓ)
    (hD : ∀ W m A, IsStandardSC hℓ G W (D W m A)) :
    compoundRate ℓ ↑F (scError hℓ G D) ≤ 1 - ⨆ k, maxEntMean G F hF k := by
  have : (⨆ k, maxEntMean G F hF k) ≤ 1 - compoundRate ℓ ↑F (scError hℓ G D) :=
    ciSup_le fun k => by
      linarith [compoundRate_le_one_sub_maxEntMean hℓ G hG hF D hD k]
  linarith

/-! ## Achievability -/

/-- `ℓ^n 2^{-ℓ^{nβ}} → 0`. -/
theorem tendsto_pow_mul_threshold (hℓ : 1 < ℓ) {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun n : ℕ => (ℓ : ℝ) ^ n * (2 : ℝ) ^ (-(ℓ : ℝ) ^ ((n : ℝ) * β))) atTop (𝓝 0) := by
  have hℓR : (1 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hx : Tendsto (fun n : ℕ => (ℓ : ℝ) ^ ((n : ℝ) * β)) atTop atTop :=
    (tendsto_rpow_atTop_of_base_gt_one _ hℓR).comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const hβ)
  have hlim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / β) (Real.log 2)
    (Real.log_pos one_lt_two)).comp hx
  refine hlim.congr fun n => ?_
  simp only [Function.comp]
  rw [← Real.rpow_mul (by positivity), mul_assoc, mul_one_div_cancel hβ.ne', mul_one,
    Real.rpow_natCast, Real.rpow_def_of_pos two_pos]
  ring_nf

/-- The per-node counting inequality behind the achievability rate. -/
theorem bad_le (G : Fin ℓ → Fin ℓ → ZMod 2) {F : Finset FiniteBMS} (hF : F.Nonempty)
    (θ : ℝ) {n : ℕ} (v : Fin n → Fin ℓ) [Decidable (∀ W ∈ F,
      (descend (FiniteBMS.child G) n W v).bhattacharyya ≤ θ)] :
    (1 : ℝ) - (if ∀ W ∈ F, (descend (FiniteBMS.child G) n W v).bhattacharyya ≤ θ then 1 else 0) ≤
      maxEnt G F hF n v + ∑ W ∈ F,
        (if θ < (descend (FiniteBMS.child G) n W v).bhattacharyya then
          1 - (descend (FiniteBMS.child G) n W v).entropy else 0) := by
  classical
  have hterm : ∀ W ∈ F, 0 ≤ (if θ < (descend (FiniteBMS.child G) n W v).bhattacharyya then
      1 - (descend (FiniteBMS.child G) n W v).entropy else 0) := fun W _ => by
    split_ifs
    · exact sub_nonneg.mpr (FiniteBMS.entropy_mem_Icc _).2
    · exact le_rfl
  split_ifs with hgood
  · linarith [(maxEnt_mem_Icc G hF v).1, Finset.sum_nonneg hterm]
  · push_neg at hgood
    obtain ⟨W, hW, hZ⟩ := hgood
    have h1 := Finset.single_le_sum hterm hW
    simp only [if_pos hZ] at h1
    linarith [le_maxEnt G hF v hW]

/-- **Achievability for polarizing kernels (arbitrary ties).** Every rate
below `1 - lim_k M_k(F)` is achievable over the finite family `F`. -/
theorem compoundAchievable_of_polarizing (hKSU : KSUTheorem9) (hℓ : 0 < ℓ)
    (G : Fin ℓ → Fin ℓ → ZMod 2) (hpol : IsPolarizing ℓ G) {F : Finset FiniteBMS}
    (hF : F.Nonempty) (D : DecoderFamily ℓ) (hD : ∀ W m A, IsSCDecision hℓ G W (D W m A))
    {R : ℝ} (hR : R < 1 - ⨆ k, maxEntMean G F hF k) :
    CompoundAchievable ℓ ↑F (scError hℓ G D) R := by
  classical
  have hG := hpol.1
  have hℓ1 := hpol.one_lt
  have hℓR : (1 : ℝ) < ℓ := by exact_mod_cast hℓ1
  set L := ⨆ k, maxEntMean G F hF k
  have hML : ∀ n, maxEntMean G F hF n ≤ L := fun n =>
    le_ciSup (maxEntMean_bddAbove hℓ G hF) n
  have hL0 : 0 ≤ L := (maxEntMean_mem_Icc hℓ G hF 0).1.trans (hML 0)
  set δ := (1 - L - R) / 2 with hδ
  have hδpos : 0 < δ := by rw [hδ]; linarith
  -- the exponent and the threshold
  set β : ℝ := Real.logb ℓ 2 / ℓ / 2
  have hlogb : 0 < Real.logb ℓ 2 / ℓ :=
    div_pos (Real.logb_pos hℓR one_lt_two) (by positivity)
  have hβ : 0 < β := by positivity
  have hβlt : β < Real.logb ℓ 2 / ℓ := by simp only [β]; linarith
  set θ : ℕ → ℝ := fun n => (2 : ℝ) ^ (-(ℓ : ℝ) ^ ((n : ℝ) * β))
  have hθpos : ∀ n, 0 < θ n := fun n => by positivity
  have hNθ := tendsto_pow_mul_threshold hℓ1 hβ
  have hθ0 : Tendsto θ atTop (𝓝 0) := by
    refine squeeze_zero (fun n => (hθpos n).le) (fun n => ?_) hNθ
    have : (1 : ℝ) ≤ (ℓ : ℝ) ^ n := one_le_pow₀ hℓR.le
    nlinarith [hθpos n]
  -- the good sets
  let good (n : ℕ) : Finset (Fin n → Fin ℓ) :=
    Finset.univ.filter fun v => ∀ W ∈ F, (descend (FiniteBMS.child G) n W v).bhattacharyya ≤ θ n
  let goodW (W : FiniteBMS) (n : ℕ) : Finset (Fin n → Fin ℓ) :=
    Finset.univ.filter fun v => (descend (FiniteBMS.child G) n W v).bhattacharyya ≤ θ n
  have hgoodW : ∀ W n, goodFraction ℓ G W β n = ((goodW W n).card : ℝ) / (ℓ : ℝ) ^ n := by
    intro W n; rfl
  -- slack per channel tends to zero
  let slack (W : FiniteBMS) (n : ℕ) : ℝ :=
    (1 - W.entropy) - (1 - θ n) * goodFraction ℓ G W β n
  have hslack : Tendsto (fun n => ∑ W ∈ F, slack W n) atTop (𝓝 0) := by
    have : Tendsto (fun n => ∑ W ∈ F, slack W n) atTop
        (𝓝 (∑ W ∈ F, ((1 - W.entropy) - (1 - 0) * (1 - W.entropy)))) :=
      tendsto_finsetSum _ fun W _ =>
        tendsto_const_nhds.sub ((tendsto_const_nhds.sub hθ0).mul
          (hKSU ℓ G hpol W β hβ hβlt))
    simpa using this
  -- counting bound on the good set
  have hcount : ∀ n, 1 - ((good n).card : ℝ) / (ℓ : ℝ) ^ n ≤
      maxEntMean G F hF n + ∑ W ∈ F, slack W n := by
    intro n
    have hpos : (0 : ℝ) < (ℓ : ℝ) ^ n := by positivity
    have hcard_univ : (Fintype.card (Fin n → Fin ℓ) : ℝ) = (ℓ : ℝ) ^ n := by
      simp [Fintype.card_pi]
    -- per-channel bound on the bad mass
    have hW : ∀ W ∈ F, ∑ v : Fin n → Fin ℓ,
        (if θ n < (descend (FiniteBMS.child G) n W v).bhattacharyya then
          1 - (descend (FiniteBMS.child G) n W v).entropy else 0) ≤ (ℓ : ℝ) ^ n * slack W n := by
      intro W _
      have hsplit : ∀ v : Fin n → Fin ℓ,
          (if θ n < (descend (FiniteBMS.child G) n W v).bhattacharyya then
            1 - (descend (FiniteBMS.child G) n W v).entropy else 0) =
          (1 - (descend (FiniteBMS.child G) n W v).entropy) -
            (if (descend (FiniteBMS.child G) n W v).bhattacharyya ≤ θ n then
              1 - (descend (FiniteBMS.child G) n W v).entropy else 0) := by
        intro v
        by_cases h : θ n < (descend (FiniteBMS.child G) n W v).bhattacharyya
        · rw [if_pos h, if_neg (not_le.mpr h)]; ring
        · rw [if_neg h, if_pos (not_lt.mp h)]; ring
      have hlow : ((goodW W n).card : ℝ) * (1 - θ n) ≤ ∑ v : Fin n → Fin ℓ,
          (if (descend (FiniteBMS.child G) n W v).bhattacharyya ≤ θ n then
            1 - (descend (FiniteBMS.child G) n W v).entropy else 0) := by
        rw [← Finset.sum_filter]
        calc ((goodW W n).card : ℝ) * (1 - θ n) = ∑ v ∈ goodW W n, (1 - θ n) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ _ := Finset.sum_le_sum fun v hv => by
              have hv' := (Finset.mem_filter.mp hv).2
              have := (descend (FiniteBMS.child G) n W v).entropy_le_bhattacharyya
              linarith
      have hcons := sum_descend_entropy G hG n W
      simp_rw [hsplit]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hcons, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one, hcard_univ]
      simp only [slack, hgoodW]
      field_simp
      nlinarith [hlow]
    -- sum the per-node inequality
    have hnode := fun v : Fin n → Fin ℓ => bad_le G hF (θ n) v
    have hsum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hnode v
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_comm] at hsum
    have hgood_sum : ∑ v : Fin n → Fin ℓ,
        (if ∀ W ∈ F, (descend (FiniteBMS.child G) n W v).bhattacharyya ≤ θ n then (1 : ℝ) else 0) =
        ((good n).card : ℝ) := by
      rw [Finset.sum_boole]
    rw [hgood_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard_univ] at hsum
    have hbad : ∑ W ∈ F, ∑ v : Fin n → Fin ℓ,
        (if θ n < (descend (FiniteBMS.child G) n W v).bhattacharyya then
          1 - (descend (FiniteBMS.child G) n W v).entropy else 0) ≤
        (ℓ : ℝ) ^ n * ∑ W ∈ F, slack W n := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hW
    have hM : ∑ v : Fin n → Fin ℓ, maxEnt G F hF n v = (ℓ : ℝ) ^ n * maxEntMean G F hF n := by
      unfold maxEntMean
      field_simp
    rw [hM] at hsum
    have hfrac : ((good n).card : ℝ) / (ℓ : ℝ) ^ n * (ℓ : ℝ) ^ n = (good n).card :=
      div_mul_cancel₀ _ hpos.ne'
    have hkey : (ℓ : ℝ) ^ n * (1 - ((good n).card : ℝ) / (ℓ : ℝ) ^ n) ≤
        (ℓ : ℝ) ^ n * (maxEntMean G F hF n + ∑ W ∈ F, slack W n) := by
      rw [mul_sub, mul_one, mul_comm _ (((good n).card : ℝ) / _), hfrac, mul_add]
      linarith
    exact le_of_mul_le_mul_left hkey hpos
  -- eventually the good set is large
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hslack.eventually (gt_mem_nhds hδpos))
  have hlarge : ∀ n, M₀ ≤ n → R * (ℓ : ℝ) ^ n ≤ (good n).card := by
    intro n hn
    have hpos : (0 : ℝ) < (ℓ : ℝ) ^ n := by positivity
    have h1 := hcount n
    have h2 := hM₀ n hn
    have h3 := hML n
    have : R ≤ ((good n).card : ℝ) / (ℓ : ℝ) ^ n := by linarith
    rwa [le_div_iff₀ hpos] at this
  have hR1 : R ≤ 1 := by linarith
  refine ⟨fun n => if M₀ ≤ n then good n else Finset.univ, fun n => ?_, fun ε hε => ?_⟩
  · dsimp only
    split_ifs with hn
    · exact hlarge n hn
    · rw [Finset.card_univ, Fintype.card_pi]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow]
      have : (0 : ℝ) ≤ (ℓ : ℝ) ^ n := by positivity
      nlinarith
  · obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp (hNθ.eventually (ge_mem_nhds hε))
    refine ⟨max M₀ M₁, fun n hn W hWF => ?_⟩
    have hn₀ : M₀ ≤ n := le_of_max_le_left hn
    have hn₁ : M₁ ≤ n := le_of_max_le_right hn
    simp only [hn₀, if_true]
    unfold scError
    refine (seqBlockError_le_sum_entropy hℓ G hG W (good n) _ (hD _ _ _)).trans ?_
    calc ∑ v ∈ good n, (descend (FiniteBMS.child G) n W v).entropy
        ≤ ∑ _v ∈ good n, θ n := Finset.sum_le_sum fun v hv =>
          ((descend (FiniteBMS.child G) n W v).entropy_le_bhattacharyya).trans
            ((Finset.mem_filter.mp hv).2 W hWF)
      _ = (good n).card * θ n := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (ℓ : ℝ) ^ n * θ n := by
          refine mul_le_mul_of_nonneg_right ?_ (hθpos n).le
          have := Finset.card_le_univ (good n)
          rw [Fintype.card_pi] at this
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
          exact_mod_cast this
      _ ≤ ε := hM₁ n hn₁

/-- **Proposition 1(3), finite families.** For a polarizing kernel under
standard SC tie-breaking, `R_G(F) = 1 - lim_k M_k(F)`. -/
theorem compoundRate_eq_of_polarizing (hKSU : KSUTheorem9) (hℓ : 0 < ℓ)
    (G : Fin ℓ → Fin ℓ → ZMod 2) (hpol : IsPolarizing ℓ G) {F : Finset FiniteBMS}
    (hF : F.Nonempty) (D : DecoderFamily ℓ) (hD : ∀ W m A, IsStandardSC hℓ G W (D W m A)) :
    compoundRate ℓ ↑F (scError hℓ G D) = 1 - ⨆ k, maxEntMean G F hF k := by
  refine le_antisymm (compoundRate_le_one_sub_iSup hℓ G hpol.1 hF D hD) ?_
  refine le_of_forall_lt_imp_le_of_dense fun R hR => ?_
  have h0 : 0 ≤ compoundRate ℓ ↑F (scError hℓ G D) :=
    le_compoundRate le_rfl (compoundAchievable_zero fun W m => (seqBlockError_empty hℓ G W _).le)
  rcases lt_or_ge R 0 with hneg | hnn
  · linarith
  · exact le_compoundRate hnn
      (compoundAchievable_of_polarizing hKSU hℓ G hpol hF D (fun W m A => (hD W m A).1) hR)

end InfoTheory.PaperProofs.UniversalPolarCodesCompoundGap
