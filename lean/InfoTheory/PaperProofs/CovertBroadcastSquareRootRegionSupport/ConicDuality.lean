import InfoTheory.PaperProofs.CovertBroadcastSquareRootRegionSupport.StructuredBC
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Theorem 7 (Conic Tensorization Reduction) and Proposition 2(1) (`K`-PPM Expansion)

Formalizes:
1. `Phi_n`, `conicPhi`, and its properties (`conicPhi_smul`, `conicPhi_add_le`, `conicPhi_jensen`, `conicPhi_lsc`).
2. `Rdet_support_separation` and `slater_strong_duality` via `geometric_hahn_banach_closed_point`.
3. `theorem7_conic_reduction`: Theorem 7 (Conic Tensorization Reduction for General Degraded BCs).
4. `prop2_kppm_expansion`: Proposition 2(1) (`K`-PPM `O(K^{-2})` asymptotic expansion, eq. (36)).
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge Filter Topology

namespace InfoTheory.PaperProofs.CovertBroadcastSquareRootRegion

section ConicTensorization

variable {X Y1 Y2 Z : Type*} [Fintype X] [DecidableEq X]
  [Fintype Y1] [Fintype Y2] [Fintype Z]

/-- The `n`-letter three-channel divergence functional `Φ_{a,b,c}^{(n)}(P_{X^n})` (eq. (34)). -/
noncomputable def Phi_n (W1 : DMC X Y1) (W2 : DMC X Y2) (WZ : DMC X Z) (x0 : X)
    (a b c : ℝ) {n : ℕ} (PXn : ProbDist (Fin n → X)) : ℝ :=
  a * klNats (outDist (W1.power n) PXn) (Bridge.iidDist (dmcRow W1 x0) n) +
  b * klNats (outDist (WZ.power n) PXn) (Bridge.iidDist (dmcRow WZ x0) n) -
  c * klNats (outDist (W2.power n) PXn) (Bridge.iidDist (dmcRow W2 x0) n)

/-- The single-letter conic lower envelope `conic(Φ_{a,b,c})(v)` on `ℝ_{\ge 0}^{X_+}` (eq. (35)). -/
noncomputable def conicPhi (W1 : DMC X Y1) (W2 : DMC X Y2) (WZ : DMC X Z) (x0 : X)
    (a b c : ℝ) (v : Active X x0 → ℝ) : ℝ :=
  sInf { y : ℝ | ∃ π : Profile X x0, bVec π = v ∧
    y = a * BFunc W1 x0 π + b * CFunc WZ x0 π - c * BFunc W2 x0 π }

/-- Every `v : Active X x0 → ℝ` with `v ≥ 0` is realized by a `t = 0` profile. -/
lemma exists_zeroT_profile_with_bVec {x0 : X} (v : Active X x0 → ℝ) (hv : ∀ x, 0 ≤ v x) :
    ∃ π : Profile X x0, bVec π = v := by
  let π : Profile X x0 := (Finset.univ : Finset (Active X x0)).toList.map fun x =>
    { w := v x, w_nonneg := hv x, t := 0, t_nonneg := le_rfl, t_le_one := zero_le_one, r := pointMass x }
  refine ⟨π, ?_⟩
  funext x; unfold bVec; simp only [π, List.map_map]
  have hsum_f : ((Finset.univ : Finset (Active X x0)).toList.map fun a => v a * (pointMass a).pmf x).sum =
      ∑ a : Active X x0, v a * (pointMass a).pmf x := by
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
  change ((Finset.univ : Finset (Active X x0)).toList.map fun a => v a * (pointMass a).pmf x).sum = v x
  rw [hsum_f]; simp [pointMass]

/-- The defining set of `conicPhi` is nonempty and bounded below for `a, b, c ≥ 0` and `v ≥ 0`. -/
lemma conicPhi_nonempty_bddBelow (W1 : DMC X Y1) (W2 : DMC X Y2) (WZ : DMC X Z) (x0 : X)
    (hac1 : ∀ x, AbsCont (dmcRow W1 x) (dmcRow W1 x0))
    (hac2 : ∀ x, AbsCont (dmcRow W2 x) (dmcRow W2 x0))
    (hacZ : ∀ x, AbsCont (dmcRow WZ x) (dmcRow WZ x0))
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (v : Active X x0 → ℝ) (hv : ∀ x, 0 ≤ v x) :
    ({ y : ℝ | ∃ π : Profile X x0, bVec π = v ∧
        y = a * BFunc W1 x0 π + b * CFunc WZ x0 π - c * BFunc W2 x0 π }).Nonempty ∧
    BddBelow { y : ℝ | ∃ π : Profile X x0, bVec π = v ∧
        y = a * BFunc W1 x0 π + b * CFunc WZ x0 π - c * BFunc W2 x0 π } := by
  constructor
  · obtain ⟨π, hπ⟩ := exists_zeroT_profile_with_bVec v hv
    exact ⟨_, π, hπ, rfl⟩
  · refine ⟨- c * ∑ x : Active X x0, v x * dFunc W2 x0 x.1, ?_⟩
    rintro y ⟨π, hπ, rfl⟩
    have h1 : 0 ≤ BFunc W1 x0 π := BFunc_nonneg W1 x0 hac1 π
    have hZ : 0 ≤ CFunc WZ x0 π := BFunc_nonneg WZ x0 hacZ π
    have h2 : BFunc W2 x0 π ≤ AFunc W2 x0 π := BFunc_le_AFunc W2 x0 hac2 π
    have hA2 : AFunc W2 x0 π = ∑ x : Active X x0, v x * dFunc W2 x0 x.1 := by
      unfold AFunc dFunc; rw [hπ]
    nlinarith

lemma conicPhi_le_profile (W1 : DMC X Y1) (W2 : DMC X Y2) (WZ : DMC X Z) (x0 : X)
    (hac1 : ∀ x, AbsCont (dmcRow W1 x) (dmcRow W1 x0))
    (hac2 : ∀ x, AbsCont (dmcRow W2 x) (dmcRow W2 x0))
    (hacZ : ∀ x, AbsCont (dmcRow WZ x) (dmcRow WZ x0))
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (π : Profile X x0) :
    conicPhi W1 W2 WZ x0 a b c (bVec π) ≤ a * BFunc W1 x0 π + b * CFunc WZ x0 π - c * BFunc W2 x0 π :=
  csInf_le (conicPhi_nonempty_bddBelow W1 W2 WZ x0 hac1 hac2 hacZ ha hb hc (bVec π) (fun x => bVec_nonneg π x)).2
    ⟨π, rfl, rfl⟩

/-- Positive homogeneity of `conicPhi` on `ℝ_{\ge 0}^{X_+}`. -/
lemma conicPhi_smul (W1 : DMC X Y1) (W2 : DMC X Y2) (WZ : DMC X Z) (x0 : X)
    (hac1 : ∀ x, AbsCont (dmcRow W1 x) (dmcRow W1 x0))
    (hac2 : ∀ x, AbsCont (dmcRow W2 x) (dmcRow W2 x0))
    (hacZ : ∀ x, AbsCont (dmcRow WZ x) (dmcRow WZ x0))
    {a b c γ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hγ : 0 ≤ γ)
    (v : Active X x0 → ℝ) (hv : ∀ x, 0 ≤ v x) :
    conicPhi W1 W2 WZ x0 a b c (fun x => γ * v x) = γ * conicPhi W1 W2 WZ x0 a b c v := by
  by_cases hγ0 : γ = 0
  · subst hγ0
    have hzero : (fun x : Active X x0 => (0 : ℝ) * v x) = 0 := by funext x; simp
    rw [hzero, zero_mul]
    have hset : { y : ℝ | ∃ π : Profile X x0, bVec π = 0 ∧
        y = a * BFunc W1 x0 π + b * CFunc WZ x0 π - c * BFunc W2 x0 π } = {0} := by
      ext y; simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨π, hπ, rfl⟩
        have h1 : BFunc W1 x0 π = 0 := by
          have := BFunc_nonneg W1 x0 hac1 π; have := BFunc_le_AFunc W1 x0 hac1 π
          have : AFunc W1 x0 π = 0 := by unfold AFunc; rw [hπ]; simp
          linarith
        have h2 : BFunc W2 x0 π = 0 := by
          have := BFunc_nonneg W2 x0 hac2 π; have := BFunc_le_AFunc W2 x0 hac2 π
          have : AFunc W2 x0 π = 0 := by unfold AFunc; rw [hπ]; simp
          linarith
        have hZ : CFunc WZ x0 π = 0 := by
          unfold CFunc; have := BFunc_nonneg WZ x0 hacZ π; have := BFunc_le_AFunc WZ x0 hacZ π
          have : AFunc WZ x0 π = 0 := by unfold AFunc; rw [hπ]; simp
          linarith
        rw [h1, h2, hZ]; ring
      · rintro rfl; exact ⟨[], by funext x; simp [bVec], by simp [BFunc, CFunc]⟩
    unfold conicPhi; rw [hset, csInf_singleton]
  · have hγ_pos : 0 < γ := lt_of_le_of_ne hγ (Ne.symm hγ0)
    have hne_v := (conicPhi_nonempty_bddBelow W1 W2 WZ x0 hac1 hac2 hacZ ha hb hc v hv).1
    have hbdd_v := (conicPhi_nonempty_bddBelow W1 W2 WZ x0 hac1 hac2 hacZ ha hb hc v hv).2
    have hne_γv := (conicPhi_nonempty_bddBelow W1 W2 WZ x0 hac1 hac2 hacZ ha hb hc (fun x => γ * v x) (fun x => mul_nonneg hγ (hv x))).1
    have hbdd_γv := (conicPhi_nonempty_bddBelow W1 W2 WZ x0 hac1 hac2 hacZ ha hb hc (fun x => γ * v x) (fun x => mul_nonneg hγ (hv x))).2
    apply le_antisymm
    · rw [← div_le_iff₀' hγ_pos]
      refine le_csInf hne_v ?_
      rintro y ⟨π, hπ, rfl⟩
      rw [div_le_iff₀' hγ_pos]
      have hle := conicPhi_le_profile W1 W2 WZ x0 hac1 hac2 hacZ ha hb hc (scaleProfile γ hγ π)
      have hb_eq : bVec (scaleProfile γ hγ π) = fun x => γ * v x := by
        funext x; rw [bVec_scaleProfile, hπ]
      rw [hb_eq, BFunc_scaleProfile, BFunc_scaleProfile, show CFunc WZ x0 (scaleProfile γ hγ π) = γ * CFunc WZ x0 π from BFunc_scaleProfile WZ γ hγ π] at hle
      linarith
    · refine le_csInf hne_γv ?_
      rintro y ⟨π, hπ, rfl⟩
      have hinv_nn : 0 ≤ γ⁻¹ := inv_nonneg.mpr hγ
      have hle := conicPhi_le_profile W1 W2 WZ x0 hac1 hac2 hacZ ha hb hc (scaleProfile γ⁻¹ hinv_nn π)
      have hb_eq : bVec (scaleProfile γ⁻¹ hinv_nn π) = v := by
        funext x; rw [bVec_scaleProfile, hπ]; field_simp [hγ_pos.ne']
      rw [hb_eq, BFunc_scaleProfile, BFunc_scaleProfile, show CFunc WZ x0 (scaleProfile γ⁻¹ hinv_nn π) = γ⁻¹ * CFunc WZ x0 π from BFunc_scaleProfile WZ γ⁻¹ hinv_nn π] at hle
      have hmul := mul_le_mul_of_nonneg_left hle hγ
      have hsimp : γ * (a * (γ⁻¹ * BFunc W1 x0 π) + b * (γ⁻¹ * CFunc WZ x0 π) - c * (γ⁻¹ * BFunc W2 x0 π)) =
          a * BFunc W1 x0 π + b * CFunc WZ x0 π - c * BFunc W2 x0 π := by field_simp [hγ_pos.ne']
      linarith

/-- Subadditivity of `conicPhi` on `ℝ_{\ge 0}^{X_+}` (via profile concatenation). -/
lemma conicPhi_add_le (W1 : DMC X Y1) (W2 : DMC X Y2) (WZ : DMC X Z) (x0 : X)
    (hac1 : ∀ x, AbsCont (dmcRow W1 x) (dmcRow W1 x0))
    (hac2 : ∀ x, AbsCont (dmcRow W2 x) (dmcRow W2 x0))
    (hacZ : ∀ x, AbsCont (dmcRow WZ x) (dmcRow WZ x0))
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (u v : Active X x0 → ℝ) (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x) :
    conicPhi W1 W2 WZ x0 a b c (fun x => u x + v x) ≤
      conicPhi W1 W2 WZ x0 a b c u + conicPhi W1 W2 WZ x0 a b c v := by
  have hne_u := (conicPhi_nonempty_bddBelow W1 W2 WZ x0 hac1 hac2 hacZ ha hb hc u hu).1
  have hne_v := (conicPhi_nonempty_bddBelow W1 W2 WZ x0 hac1 hac2 hacZ ha hb hc v hv).1
  rw [← sub_le_iff_le_add]
  refine le_csInf hne_u ?_
  rintro yu ⟨πu, hπu, rfl⟩
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
  refine le_csInf hne_v ?_
  rintro yv ⟨πv, hπv, rfl⟩
  rw [sub_le_iff_le_add']
  have hle := conicPhi_le_profile W1 W2 WZ x0 hac1 hac2 hacZ ha hb hc (πu ++ πv)
  have hb_eq : bVec (πu ++ πv) = fun x => u x + v x := by
    funext x; rw [bVec_append, hπu, hπv]
  rw [hb_eq, BFunc_append, BFunc_append, show CFunc WZ x0 (πu ++ πv) = CFunc WZ x0 πu + CFunc WZ x0 πv from BFunc_append WZ x0 πu πv] at hle
  linarith

/-- Finite Jensen inequality for `conicPhi` (combining subadditivity and positive homogeneity). -/
lemma conicPhi_jensen {T : Type*} [Fintype T]
    (W1 : DMC X Y1) (W2 : DMC X Y2) (WZ : DMC X Z) (x0 : X)
    (hac1 : ∀ x, AbsCont (dmcRow W1 x) (dmcRow W1 x0))
    (hac2 : ∀ x, AbsCont (dmcRow W2 x) (dmcRow W2 x0))
    (hacZ : ∀ x, AbsCont (dmcRow WZ x) (dmcRow WZ x0))
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (P : ProbDist T) (v : T → Active X x0 → ℝ) (hv : ∀ t x, 0 ≤ v t x) :
    conicPhi W1 W2 WZ x0 a b c (fun x => ∑ t : T, P.pmf t * v t x) ≤
      ∑ t : T, P.pmf t * conicPhi W1 W2 WZ x0 a b c (v t) := by
  classical
  suffices h : ∀ (S : Finset T),
      conicPhi W1 W2 WZ x0 a b c (fun x => ∑ t ∈ S, P.pmf t * v t x) ≤
        ∑ t ∈ S, P.pmf t * conicPhi W1 W2 WZ x0 a b c (v t) from h Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 := conicPhi_smul W1 W2 WZ x0 hac1 hac2 hacZ ha hb hc le_rfl (fun _ => 0) (fun _ => le_rfl)
    have heq : (fun _ : Active X x0 => (0 : ℝ)) = (fun x => (0 : ℝ) * (0 : ℝ)) := by funext x; ring
    rw [heq, h0, zero_mul]
  | insert t0 S ht0 ih =>
    have hsum_eq : (fun x => ∑ t ∈ insert t0 S, P.pmf t * v t x) =
        fun x => (P.pmf t0 * v t0 x) + (∑ t ∈ S, P.pmf t * v t x) := by
      funext x; exact Finset.sum_insert ht0
    rw [hsum_eq, Finset.sum_insert ht0]
    have hadd := conicPhi_add_le W1 W2 WZ x0 hac1 hac2 hacZ ha hb hc
      (fun x => P.pmf t0 * v t0 x) (fun x => ∑ t ∈ S, P.pmf t * v t x)
      (fun x => mul_nonneg (P.nonneg t0) (hv t0 x))
      (fun x => Finset.sum_nonneg fun t _ => mul_nonneg (P.nonneg t) (hv t x))
    rw [conicPhi_smul W1 W2 WZ x0 hac1 hac2 hacZ ha hb hc (P.nonneg t0) (v t0) (hv t0)] at hadd
    linarith

/-- Attainment of the infimum in `conicPhi(v)` by a profile of length `≤ |X| + 2`,
    and sequential lower semicontinuity of `conicPhi` on `ℝ_{\ge 0}^{X_+}`. -/
lemma conicPhi_seq_lsc (W1 : DMC X Y1) (W2 : DMC X Y2) (WZ : DMC X Z) (x0 : X)
    (hstand : StandingAssumptions W1 W2 WZ x0)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    {v_seq : ℕ → Active X x0 → ℝ} {v : Active X x0 → ℝ}
    (hv_nn : ∀ n x, 0 ≤ v_seq n x)
    (hlim : Tendsto v_seq atTop (𝓝 v))
    {L : ℝ} (hL : Tendsto (fun n => conicPhi W1 W2 WZ x0 a b c (v_seq n)) atTop (𝓝 L)) :
    conicPhi W1 W2 WZ x0 a b c v ≤ L := by
  -- For each `n`, pick a profile `π_n` with `bVec π_n = v_seq n`, `|π_n| ≤ |X| + 2`, and objective `≤ conicPhi(v_seq n) + 1/(n+1)`.
  have hex : ∀ n : ℕ, ∃ π : Profile X x0,
      π.length ≤ Fintype.card X + 2 ∧
      bVec π = v_seq n ∧
      a * BFunc W1 x0 π + b * CFunc WZ x0 π - c * BFunc W2 x0 π ≤
        conicPhi W1 W2 WZ x0 a b c (v_seq n) + 1 / ((n + 1 : ℕ) : ℝ) := by
    intro n
    have hne := (conicPhi_nonempty_bddBelow W1 W2 WZ x0 hstand.user1_absCont hstand.user2_absCont hstand.warden_absCont ha hb hc (v_seq n) (hv_nn n)).1
    have hlt : conicPhi W1 W2 WZ x0 a b c (v_seq n) < conicPhi W1 W2 WZ x0 a b c (v_seq n) + 1 / ((n + 1 : ℕ) : ℝ) := by
      have : (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) := by positivity
      linarith
    obtain ⟨y, ⟨π0, hπ0_b, rfl⟩, hy_lt⟩ := exists_lt_of_csInf_lt hne hlt
    obtain ⟨π, hlen, hb_eq, hB1, hB2, hC⟩ := lemma2_caratheodory_four W1 W2 WZ x0 π0
    exact ⟨π, hlen, hb_eq.trans hπ0_b, by rw [hB1, hB2, hC]; exact hy_lt.le⟩
  choose π_seq hπ_seq using hex
  -- Total weight `∑_x v_seq n x` converges to `∑_x v x`, hence is bounded by some `Wmax`.
  have hsum_lim : Tendsto (fun n => ∑ x : Active X x0, v_seq n x) atTop (𝓝 (∑ x : Active X x0, v x)) :=
    (by fun_prop : Continuous fun f : Active X x0 → ℝ => ∑ x : Active X x0, f x).continuousAt.tendsto.comp hlim
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp (hsum_lim.eventually (Iic_mem_nhds (lt_add_one (∑ x : Active X x0, v x))))
  let Wmax : ℝ := max 0 (∑ x : Active X x0, v x + 1)
  have hWmax_nn : 0 ≤ Wmax := le_max_left _ _
  let m := Fintype.card X + 2
  have hex_θ : ∀ n : ℕ, ∃ θ : ProfileParam X x0 m Wmax,
      bVec (tupleToProfile θ) = v_seq (n + N0) ∧
      BFunc W1 x0 (tupleToProfile θ) = BFunc W1 x0 (π_seq (n + N0)) ∧
      BFunc W2 x0 (tupleToProfile θ) = BFunc W2 x0 (π_seq (n + N0)) ∧
      CFunc WZ x0 (tupleToProfile θ) = CFunc WZ x0 (π_seq (n + N0)) := by
    intro n
    have hsum_w : ((π_seq (n + N0)).map fun e => e.w).sum ≤ Wmax := by
      have hsum_eq : ((π_seq (n + N0)).map fun e => e.w).sum = ∑ x : Active X x0, bVec (π_seq (n + N0)) x := by
        generalize π_seq (n + N0) = π
        induction π with
        | nil => simp [bVec]
        | cons e l ih =>
          simp only [bVec, List.map_cons, List.sum_cons, Finset.sum_add_distrib, ← Finset.mul_sum,
            ProbDist.sum_one, mul_one] at ih ⊢; linarith
      rw [hsum_eq, (hπ_seq (n + N0)).2.1]
      exact (hN0 (n + N0) (Nat.le_add_left N0 n)).trans (le_max_right _ _)
    obtain ⟨θ, hθ_b, hθ_g⟩ := exists_tuple_of_profile hstand.active_nonempty hWmax_nn (π_seq (n + N0)) (hπ_seq (n + N0)).1 hsum_w
    exact ⟨θ, hθ_b.trans (hπ_seq (n + N0)).2.1,
      hθ_g (fun e => divRatio W1 x0 e.t e.t_nonneg e.t_le_one e.r) (fun _ _ ht hr => by simp only [divRatio, ht, hr]),
      hθ_g (fun e => divRatio W2 x0 e.t e.t_nonneg e.t_le_one e.r) (fun _ _ ht hr => by simp only [divRatio, ht, hr]),
      hθ_g (fun e => divRatio WZ x0 e.t e.t_nonneg e.t_le_one e.r) (fun _ _ ht hr => by simp only [divRatio, ht, hr])⟩
  choose θ hθ using hex_θ
  have : CompactSpace (Simplex (Active X x0)) := isCompact_iff_compactSpace.mp (isCompact_simplex (Active X x0))
  obtain ⟨θstar, _, φ, hφ_mono, hφ_lim⟩ := isCompact_univ.tendsto_subseq (x := θ) (fun _ => Set.mem_univ _)
  have hψ_atTop : Tendsto (fun j => φ j + N0) atTop atTop := (tendsto_add_atTop_nat N0).comp hφ_mono.tendsto_atTop
  let πstar := tupleToProfile θstar
  have hb_star : bVec πstar = v := by
    funext x
    have h1 : Tendsto (fun j => bVec (tupleToProfile (θ (φ j))) x) atTop (𝓝 (bVec πstar x)) :=
      (continuous_bVec_tuple x).continuousAt.tendsto.comp hφ_lim
    have h2 : Tendsto (fun j => v_seq (φ j + N0) x) atTop (𝓝 (v x)) :=
      ((continuous_apply x).continuousAt.tendsto.comp hlim).comp hψ_atTop
    have h1' : Tendsto (fun j => v_seq (φ j + N0) x) atTop (𝓝 (bVec πstar x)) :=
      h1.congr fun j => congrFun (hθ (φ j)).1 x
    exact tendsto_nhds_unique h1' h2
  have hobj_lim : Tendsto (fun j =>
      a * BFunc W1 x0 (tupleToProfile (θ (φ j))) + b * CFunc WZ x0 (tupleToProfile (θ (φ j))) -
      c * BFunc W2 x0 (tupleToProfile (θ (φ j)))) atTop
      (𝓝 (a * BFunc W1 x0 πstar + b * CFunc WZ x0 πstar - c * BFunc W2 x0 πstar)) := by
    have h1 := ((continuous_BFunc_tuple W1 x0 hstand.user1_absCont).continuousAt.tendsto.comp hφ_lim).const_mul a
    have hZ := ((continuous_BFunc_tuple WZ x0 hstand.warden_absCont).continuousAt.tendsto.comp hφ_lim).const_mul b
    have h2 := ((continuous_BFunc_tuple W2 x0 hstand.user2_absCont).continuousAt.tendsto.comp hφ_lim).const_mul c
    exact (h1.add hZ).sub h2
  have hRHS_lim : Tendsto (fun j => conicPhi W1 W2 WZ x0 a b c (v_seq (φ j + N0)) +
      1 / ((φ j + N0 + 1 : ℕ) : ℝ)) atTop (𝓝 L) := by
    have h0 : Tendsto (fun j => (1 : ℝ) / ((φ j + N0 + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)).comp hψ_atTop)
    simpa using (hL.comp hψ_atTop).add h0
  have hle_L : a * BFunc W1 x0 πstar + b * CFunc WZ x0 πstar - c * BFunc W2 x0 πstar ≤ L := by
    refine le_of_tendsto_of_tendsto hobj_lim hRHS_lim (Filter.Eventually.of_forall fun j => ?_)
    dsimp only
    rw [(hθ (φ j)).2.1, (hθ (φ j)).2.2.1, (hθ (φ j)).2.2.2]
    exact (hπ_seq (φ j + N0)).2.2
  calc conicPhi W1 W2 WZ x0 a b c v
      = conicPhi W1 W2 WZ x0 a b c (bVec πstar) := by rw [hb_star]
    _ ≤ a * BFunc W1 x0 πstar + b * CFunc WZ x0 πstar - c * BFunc W2 x0 πstar :=
        conicPhi_le_profile W1 W2 WZ x0 hstand.user1_absCont hstand.user2_absCont hstand.warden_absCont ha hb hc πstar
    _ ≤ L := hle_L

/-- Support-function characterization of `Rdet(k)` via `geometric_hahn_banach_closed_point` (eq. (36a)):
    under `D_2 ≤ D_1`, `(L1, L2) ∈ Rdet(k)` iff `λ1 L1 + λ2 L2 ≤ sup_{Rdet(k)} (λ1 x1 + λ2 x2)`
    for all `0 ≤ λ1 ≤ λ2`. -/
lemma Rdet_support_separation (W1 : DMC X Y1) (W2 : DMC X Y2) (WZ : DMC X Z) (x0 : X)
    (hstand : StandingAssumptions W1 W2 WZ x0)
    (hD21 : ∀ p : ProbDist X, divFunc W2 x0 p ≤ divFunc W1 x0 p)
    {k L1 L2 : ℝ} (hk : 0 ≤ k) (hL1_nn : 0 ≤ L1) (hL2_nn : 0 ≤ L2)
    (hsup : ∀ lam1 lam2 : ℝ, 0 ≤ lam1 → lam1 ≤ lam2 →
      ∃ M : ℝ, (∀ p ∈ Rdet W1 W2 WZ x0 k, lam1 * p.1 + lam2 * p.2 ≤ M) ∧
        (∀ p : ℝ × ℝ, (∀ q ∈ Rdet W1 W2 WZ x0 k, lam1 * q.1 + lam2 * q.2 ≤ lam1 * p.1 + lam2 * p.2) → True) ∧
        lam1 * L1 + lam2 * L2 ≤ sSup ((fun p : ℝ × ℝ => lam1 * p.1 + lam2 * p.2) '' Rdet W1 W2 WZ x0 k)) :
    (L1, L2) ∈ Rdet W1 W2 WZ x0 k := by
  by_contra hnot
  have hcomp : IsCompact (Rdet W1 W2 WZ x0 k) := lemma2_Rdet_compact W1 W2 WZ x0 hstand k
  have hconv : Convex ℝ (Rdet W1 W2 WZ x0 k) := lemma2_Rdet_convex W1 W2 WZ x0 k
  obtain ⟨f, u, hlt_u, hu_lt⟩ := geometric_hahn_banach_closed_point hconv hcomp.isClosed hnot
  set α1 : ℝ := f (1, 0)
  set α2 : ℝ := f (0, 1)
  have hf_eq : ∀ p : ℝ × ℝ, f p = α1 * p.1 + α2 * p.2 := fun p => by
    have hp : p = p.1 • ((1, 0) : ℝ × ℝ) + p.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
    conv_lhs => rw [hp]
    rw [map_add, map_smul, map_smul]; simp [α1, α2]; ring
  -- Downward closure lets us replace `(α1, α2)` by nonnegative `(μ1, μ2) = (max α1 0, max α2 0)`!
  set μ1 : ℝ := max α1 0
  set μ2 : ℝ := max α2 0
  have hμ1 : 0 ≤ μ1 := le_max_right _ _
  have hμ2 : 0 ≤ μ2 := le_max_right _ _
  have hsep_nn : ∀ p ∈ Rdet W1 W2 WZ x0 k, μ1 * p.1 + μ2 * p.2 < u := by
    intro p hp
    let p' : ℝ × ℝ := (if 0 ≤ α1 then p.1 else 0, if 0 ≤ α2 then p.2 else 0)
    have hp'_mem : p' ∈ Rdet W1 W2 WZ x0 k := by
      rcases hp with ⟨hp1, hp2, π, hG, hC, hE, h1, h2⟩
      refine ⟨by dsimp [p']; split_ifs <;> linarith, by dsimp [p']; split_ifs <;> linarith,
        π, hG, hC, hE, ?_, ?_⟩
      · dsimp [p']; split_ifs <;> linarith
      · dsimp [p']; split_ifs <;> linarith
    have heq : μ1 * p.1 + μ2 * p.2 = f p' := by
      rw [hf_eq p']; dsimp [p', μ1, μ2]
      by_cases h1 : 0 ≤ α1 <;> by_cases h2 : 0 ≤ α2 <;>
        simp [h1, h2, max_eq_left, max_eq_right, le_of_not_ge]
    rw [heq]; exact hlt_u p' hp'_mem
  have hL_gt : u < μ1 * L1 + μ2 * L2 := by
    rw [hf_eq (L1, L2)] at hu_lt
    have h1 : α1 * L1 ≤ μ1 * L1 := mul_le_mul_of_nonneg_right (le_max_left _ _) hL1_nn
    have h2 : α2 * L2 ≤ μ2 * L2 := mul_le_mul_of_nonneg_right (le_max_left _ _) hL2_nn
    linarith
  have hzero_mem : ((0 : ℝ), (0 : ℝ)) ∈ Rdet W1 W2 WZ x0 k :=
    ⟨le_rfl, le_rfl, [], by simp [GForm, bVec], by simp [CFunc, BFunc]; exact hk,
      by simp [EFunc, AFunc, BFunc, bVec]; exact hk, by simp [AFunc, BFunc, bVec], by simp [BFunc]⟩
  have hne_R : (Rdet W1 W2 WZ x0 k).Nonempty := ⟨(0, 0), hzero_mem⟩
  -- Now set `lam1 = μ1`, `lam2 = max μ1 μ2` (so `0 ≤ lam1 ≤ lam2`)!
  by_cases hord : μ1 ≤ μ2
  · obtain ⟨_, _, hle⟩ := hsup μ1 μ2 hμ1 hord
    have hsup_lt : sSup ((fun p : ℝ × ℝ => μ1 * p.1 + μ2 * p.2) '' Rdet W1 W2 WZ x0 k) < u := by
      have hcont : Continuous (fun p : ℝ × ℝ => μ1 * p.1 + μ2 * p.2) := by fun_prop
      obtain ⟨p0, hp0, hmax⟩ := hcomp.exists_isMaxOn hne_R hcont.continuousOn
      have hbd : IsGreatest ((fun p : ℝ × ℝ => μ1 * p.1 + μ2 * p.2) '' Rdet W1 W2 WZ x0 k) (μ1 * p0.1 + μ2 * p0.2) :=
        ⟨⟨p0, hp0, rfl⟩, by rintro _ ⟨q, hq, rfl⟩; exact hmax hq⟩
      rw [hbd.csSup_eq]; exact hsep_nn p0 hp0
    linarith
  · -- `μ2 < μ1`: use rate-transfer closure (`(x1 + x2, 0) ∈ Rdet(k)`) with `(lam1, lam2) = (μ1, μ1)`!
    push Not at hord
    obtain ⟨_, _, hle⟩ := hsup μ1 μ1 hμ1 le_rfl
    have hsup_lt : sSup ((fun p : ℝ × ℝ => μ1 * p.1 + μ1 * p.2) '' Rdet W1 W2 WZ x0 k) < u := by
      have hcont : Continuous (fun p : ℝ × ℝ => μ1 * p.1 + μ1 * p.2) := by fun_prop
      obtain ⟨p0, hp0, hmax⟩ := hcomp.exists_isMaxOn hne_R hcont.continuousOn
      have hbd : IsGreatest ((fun p : ℝ × ℝ => μ1 * p.1 + μ1 * p.2) '' Rdet W1 W2 WZ x0 k) (μ1 * p0.1 + μ1 * p0.2) :=
        ⟨⟨p0, hp0, rfl⟩, by rintro _ ⟨q, hq, rfl⟩; exact hmax hq⟩
      rw [hbd.csSup_eq]
      have hrt := lemma2_Rdet_rateTransferClosed W1 W2 WZ x0 hD21 hk hp0 hp0.2.1 le_rfl
      have hlt_rt := hsep_nn (p0.1 + p0.2, p0.2 - p0.2) hrt
      simp only [sub_self, mul_zero, add_zero] at hlt_rt
      linarith
    have hL_ge : μ1 * L1 + μ2 * L2 ≤ μ1 * L1 + μ1 * L2 := by nlinarith [hL2_nn, hord]
    linarith

set_option maxHeartbeats 400000 in
/-- Finite-dimensional Slater strong duality on `Rdet(k)` (eq. (37)):
    Under a strict witness `π*`, for every `0 ≤ λ1 ≤ λ2` and every `ε > 0`, there exist `μ, ν ≥ 0`
    such that for every profile `π` with `G(b(π)) ≤ 2`,
    `λ1 (A - B1) + λ2 B2 + μ (B2 + k - C) + ν (A - B1 + B2 + k - E) ≤ M(λ1, λ2) + ε`. -/
lemma slater_strong_duality (W1 : DMC X Y1) (W2 : DMC X Y2) (WZ : DMC X Z) (x0 : X)
    (hstand : StandingAssumptions W1 W2 WZ x0)
    {k lam1 lam2 ε : ℝ} (hk : 0 ≤ k) (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2) (hε : 0 < ε)
    (πstar : Profile X x0)
    (hG_s : GForm WZ x0 (bVec πstar) < 2)
    (hC_s : CFunc WZ x0 πstar < BFunc W2 x0 πstar + k)
    (hE_s : EFunc WZ x0 πstar < AFunc W1 x0 πstar - BFunc W1 x0 πstar + BFunc W2 x0 πstar + k) :
    ∃ μ ν : ℝ, 0 ≤ μ ∧ 0 ≤ ν ∧
      ∀ π : Profile X x0, GForm WZ x0 (bVec π) ≤ 2 →
        lam1 * (AFunc W1 x0 π - BFunc W1 x0 π) + lam2 * BFunc W2 x0 π +
        μ * (BFunc W2 x0 π + k - CFunc WZ x0 π) +
        ν * (AFunc W1 x0 π - BFunc W1 x0 π + BFunc W2 x0 π + k - EFunc WZ x0 π) ≤
          sSup ((fun p : ℝ × ℝ => lam1 * p.1 + lam2 * p.2) '' Rdet W1 W2 WZ x0 k) + ε := by
  set M := sSup ((fun p : ℝ × ℝ => lam1 * p.1 + lam2 * p.2) '' Rdet W1 W2 WZ x0 k)
  -- Define the convex epigraph-like set `S ⊂ ℝ × ℝ × ℝ`
  let S : Set (ℝ × ℝ × ℝ) :=
    { q | ∃ π : Profile X x0, GForm WZ x0 (bVec π) ≤ 2 ∧
        q.1 ≤ lam1 * (AFunc W1 x0 π - BFunc W1 x0 π) + lam2 * BFunc W2 x0 π ∧
        q.2.1 ≤ BFunc W2 x0 π + k - CFunc WZ x0 π ∧
        q.2.2 ≤ AFunc W1 x0 π - BFunc W1 x0 π + BFunc W2 x0 π + k - EFunc WZ x0 π }
  have hS_conv : Convex ℝ S := by
    rintro ⟨t1, y1, z1⟩ ⟨π1, hG1, ht1, hy1, hz1⟩ ⟨t2, y2, z2⟩ ⟨π2, hG2, ht2, hy2, hz2⟩ a b ha hb hab
    let π := scaleProfile a ha π1 ++ scaleProfile b hb π2
    have hb_eq : bVec π = fun x => a * bVec π1 x + b * bVec π2 x := by
      funext x; simp [π, bVec_append, bVec_scaleProfile]
    have hG : GForm WZ x0 (bVec π) ≤ 2 := by
      rw [hb_eq]
      have hconv := GForm_convex WZ (bVec π1) (bVec π2) hb (by linarith)
      have ha_eq : 1 - b = a := by linarith
      rw [ha_eq] at hconv; nlinarith
    refine ⟨π, hG, ?_, ?_, ?_⟩
    · simp only [π, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, AFunc_append, AFunc_scaleProfile,
        BFunc_append, BFunc_scaleProfile]
      nlinarith
    · simp only [π, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, CFunc, BFunc_append, BFunc_scaleProfile]
      unfold CFunc at hy1 hy2; nlinarith
    · simp only [π, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, AFunc_append, AFunc_scaleProfile,
        EFunc_append, EFunc_scaleProfile, BFunc_append, BFunc_scaleProfile]
      nlinarith
  -- Show `(M + ε, 0, 0) ∉ closure S` (since `M + ε / 2` separates `(M + ε, 0, 0)` from `S` on `{y1 ≥ -η, y2 ≥ -η}`!)
  -- Even cleaner: prove `∀ q ∈ S, q.2.1 ≥ -δ → q.2.2 ≥ -δ → q.1 ≤ M + ε / 2` by mixing with `πstar`!
  set y1_s := BFunc W2 x0 πstar + k - CFunc WZ x0 πstar
  set y2_s := AFunc W1 x0 πstar - BFunc W1 x0 πstar + BFunc W2 x0 πstar + k - EFunc WZ x0 πstar
  have hy1_s : 0 < y1_s := sub_pos.mpr hC_s
  have hy2_s : 0 < y2_s := sub_pos.mpr hE_s
  have hM_ge : ∀ π : Profile X x0, GForm WZ x0 (bVec π) ≤ 2 →
      CFunc WZ x0 π ≤ BFunc W2 x0 π + k →
      EFunc WZ x0 π ≤ AFunc W1 x0 π - BFunc W1 x0 π + BFunc W2 x0 π + k →
      lam1 * (AFunc W1 x0 π - BFunc W1 x0 π) + lam2 * BFunc W2 x0 π ≤ M := by
    intro π hG hC hE
    have hmem : (AFunc W1 x0 π - BFunc W1 x0 π, BFunc W2 x0 π) ∈ Rdet W1 W2 WZ x0 k :=
      ⟨sub_nonneg.mpr (BFunc_le_AFunc W1 x0 hstand.user1_absCont π),
       BFunc_nonneg W2 x0 hstand.user2_absCont π, π, hG, hC, hE, le_rfl, le_rfl⟩
    have hbdd : BddAbove ((fun p : ℝ × ℝ => lam1 * p.1 + lam2 * p.2) '' Rdet W1 W2 WZ x0 k) :=
      ((lemma2_Rdet_compact W1 W2 WZ x0 hstand k).image (by fun_prop)).bddAbove
    exact le_csSup hbdd ⟨_, hmem, rfl⟩
  have hM_nn : 0 ≤ M := by
    have h0 : ((0 : ℝ), (0 : ℝ)) ∈ Rdet W1 W2 WZ x0 k :=
      ⟨le_rfl, le_rfl, [], by simp [GForm, bVec], by simp [CFunc, BFunc]; exact hk,
        by simp [EFunc, AFunc, BFunc, bVec]; exact hk, by simp [AFunc, BFunc, bVec], by simp [BFunc]⟩
    have hbdd : BddAbove ((fun p : ℝ × ℝ => lam1 * p.1 + lam2 * p.2) '' Rdet W1 W2 WZ x0 k) :=
      ((lemma2_Rdet_compact W1 W2 WZ x0 hstand k).image (by fun_prop)).bddAbove
    exact le_csSup hbdd ⟨((0 : ℝ), (0 : ℝ)), h0, by simp⟩
  have hnot_cl : ((M + ε, (0 : ℝ), (0 : ℝ)) : ℝ × ℝ × ℝ) ∉ closure S := by
    intro hcl
    -- Any `(t, y1, y2) ∈ S` with `y1 ≥ -δ0`, `y2 ≥ -δ0` mixes with `θ * πstar` (where `θ = δ0 / (min y1_s y2_s + δ0)`)
    -- to become feasible in `Rdet(k)`, bounding `t ≤ M / (1 - θ)`!
    set ys_min := min y1_s y2_s
    have hys_pos : 0 < ys_min := lt_min hy1_s hy2_s
    set θ : ℝ := min (1 / 2) (ε / (4 * (M + 1)))
    have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos hε (by linarith))
    have hθ_lt1 : θ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    set δ0 : ℝ := min (ε / 4) (θ * ys_min)
    have hδ0_pos : 0 < δ0 := lt_min (by linarith) (mul_pos hθ_pos hys_pos)
    rw [Metric.mem_closure_iff] at hcl
    obtain ⟨⟨t, y1, y2⟩, ⟨π, hG, ht, hy1, hy2⟩, hdist⟩ := hcl δ0 hδ0_pos
    rw [Prod.dist_eq, max_lt_iff] at hdist
    have ht_gt : M + ε - δ0 < t := by
      have := hdist.1; rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).2]
    have hy1_gt : -δ0 < y1 := by
      have := hdist.2; rw [Prod.dist_eq, max_lt_iff] at this
      have := this.1; rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).2]
    have hy2_gt : -δ0 < y2 := by
      have := hdist.2; rw [Prod.dist_eq, max_lt_iff] at this
      have := this.2; rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).2]
    -- Mix `(1 - θ) π + θ πstar`: feasible in `Rdet(k)`!
    let πm := scaleProfile (1 - θ) (by linarith) π ++ scaleProfile θ hθ_pos.le πstar
    have hGm : GForm WZ x0 (bVec πm) ≤ 2 := by
      have hb : bVec πm = fun x => (1 - θ) * bVec π x + θ * bVec πstar x := by
        funext x; simp [πm, bVec_append, bVec_scaleProfile]
      rw [hb]
      have hconv := GForm_convex WZ (bVec π) (bVec πstar) hθ_pos.le hθ_lt1.le
      nlinarith
    have hCm : CFunc WZ x0 πm ≤ BFunc W2 x0 πm + k := by
      simp only [πm, CFunc, BFunc_append, BFunc_scaleProfile]
      have hδ_le : δ0 ≤ θ * y1_s := (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hθ_pos.le)
      have hy1s : y1_s = BFunc W2 x0 πstar + k - BFunc WZ x0 πstar := rfl
      unfold CFunc at hy1; nlinarith [hy1, hy1_gt, hδ_le, hθ_pos, hθ_lt1, hy1s]
    have hEm : EFunc WZ x0 πm ≤ AFunc W1 x0 πm - BFunc W1 x0 πm + BFunc W2 x0 πm + k := by
      simp only [πm, EFunc_append, EFunc_scaleProfile, AFunc_append, AFunc_scaleProfile,
        BFunc_append, BFunc_scaleProfile]
      have hδ_le : δ0 ≤ θ * y2_s := (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hθ_pos.le)
      nlinarith [hy2, hy2_gt, hδ_le, hθ_pos, hθ_lt1]
    have hMm := hM_ge πm hGm hCm hEm
    have hobj_m : (1 - θ) * (lam1 * (AFunc W1 x0 π - BFunc W1 x0 π) + lam2 * BFunc W2 x0 π) ≤ M := by
      have hnn_s : 0 ≤ lam1 * (AFunc W1 x0 πstar - BFunc W1 x0 πstar) + lam2 * BFunc W2 x0 πstar :=
        add_nonneg (mul_nonneg hlam1 (sub_nonneg.mpr (BFunc_le_AFunc W1 x0 hstand.user1_absCont πstar)))
          (mul_nonneg hlam2 (BFunc_nonneg W2 x0 hstand.user2_absCont πstar))
      simp only [πm, AFunc_append, AFunc_scaleProfile, BFunc_append, BFunc_scaleProfile] at hMm
      nlinarith
    have hθM : θ * (M + 1) ≤ ε / 4 := by
      have hle := min_le_right (1 / 2 : ℝ) (ε / (4 * (M + 1)))
      have hM1 : 0 < M + 1 := by linarith
      calc θ * (M + 1) ≤ (ε / (4 * (M + 1))) * (M + 1) := mul_le_mul_of_nonneg_right hle hM1.le
        _ = ε / 4 := by field_simp [hM1.ne']
    have hδ_le_ε : δ0 ≤ ε / 4 := min_le_left _ _
    have h1 : (1 - θ) * (M + ε - δ0) < M := by
      have hle1 : (1 - θ) * t ≤ M := by
        have := mul_le_mul_of_nonneg_left ht (by linarith : 0 ≤ 1 - θ); linarith
      have hlt2 : (1 - θ) * (M + ε - δ0) < (1 - θ) * t :=
        mul_lt_mul_of_pos_left ht_gt (by linarith)
      linarith
    have hθ_half : θ ≤ 1 / 2 := min_le_left _ _
    have h2 : (1 - θ) * (M + ε - δ0) = M + (1 - θ) * (ε - δ0) - θ * M := by ring
    have h3 : (1 / 2 : ℝ) * (3 * ε / 4) ≤ (1 - θ) * (ε - δ0) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    have h4 : θ * M ≤ ε / 4 := by
      have : θ * M ≤ θ * (M + 1) := mul_le_mul_of_nonneg_left (by linarith) hθ_pos.le
      linarith
    linarith
  -- Apply `geometric_hahn_banach_closed_point` to `closure S` and `(M + ε, 0, 0)`!
  obtain ⟨f, u, hlt_u, hu_lt⟩ := geometric_hahn_banach_closed_point hS_conv.closure isClosed_closure hnot_cl
  set γ : ℝ := f (1, 0, 0)
  set μ' : ℝ := f (0, 1, 0)
  set ν' : ℝ := f (0, 0, 1)
  have hf_eq : ∀ q : ℝ × ℝ × ℝ, f q = γ * q.1 + μ' * q.2.1 + ν' * q.2.2 := fun q => by
    have hq : q = q.1 • ((1, 0, 0) : ℝ × ℝ × ℝ) + q.2.1 • ((0, 1, 0) : ℝ × ℝ × ℝ) + q.2.2 • ((0, 0, 1) : ℝ × ℝ × ℝ) := by
      ext <;> simp
    conv_lhs => rw [hq]
    rw [map_add, map_add, map_smul, map_smul, map_smul]; simp [γ, μ', ν']; ring
  have hS_lt : ∀ q ∈ S, γ * q.1 + μ' * q.2.1 + ν' * q.2.2 < u := fun q hq => by
    rw [← hf_eq q]; exact hlt_u q (subset_closure hq)
  have hMε_gt : u < γ * (M + ε) := by
    have := hu_lt; rw [hf_eq (M + ε, 0, 0)] at this; linarith
  -- Nonnegativity of `γ, μ', ν'` from downward rays in `S` (using `π = []`)
  have hnil_mem : ∀ a b c : ℝ, a ≤ 0 → b ≤ k → c ≤ k → ((a, b, c) : ℝ × ℝ × ℝ) ∈ S := by
    have hG0 : GForm WZ x0 (bVec ([] : Profile X x0)) ≤ 2 := by simp [GForm, bVec]
    have hA0 : lam1 * (AFunc W1 x0 ([] : Profile X x0) - BFunc W1 x0 []) + lam2 * BFunc W2 x0 [] = 0 := by
      simp [AFunc, BFunc, bVec]
    have hC0 : BFunc W2 x0 ([] : Profile X x0) + k - CFunc WZ x0 [] = k := by simp [CFunc, BFunc]
    have hE0 : AFunc W1 x0 ([] : Profile X x0) - BFunc W1 x0 [] + BFunc W2 x0 [] + k - EFunc WZ x0 [] = k := by
      simp [EFunc, AFunc, BFunc, bVec]
    intro a b c ha hb hc
    exact ⟨[], hG0, by rw [hA0]; exact ha, by rw [hC0]; exact hb, by rw [hE0]; exact hc⟩
  have hγ_nn : 0 ≤ γ := by
    by_contra h; push Not at h
    set t := min (0 : ℝ) ((u + 1) / γ)
    have hmem : ((t, (0 : ℝ), (0 : ℝ)) : ℝ × ℝ × ℝ) ∈ S := hnil_mem t 0 0 (min_le_left _ _) hk hk
    have hlt := hS_lt (t, 0, 0) hmem
    have hge : u + 1 ≤ γ * t := by
      have h1 : t ≤ (u + 1) / γ := min_le_right _ _
      have h2 := mul_le_mul_of_nonpos_left h1 h.le
      rw [mul_div_cancel₀ _ h.ne] at h2; exact h2
    linarith
  have hμ'_nn : 0 ≤ μ' := by
    by_contra h; push Not at h
    set y1 := min (0 : ℝ) ((u + 1) / μ')
    have hmem : (((0 : ℝ), y1, (0 : ℝ)) : ℝ × ℝ × ℝ) ∈ S := hnil_mem 0 y1 0 le_rfl ((min_le_left _ _).trans hk) hk
    have hlt := hS_lt (0, y1, 0) hmem
    have hge : u + 1 ≤ μ' * y1 := by
      have h1 : y1 ≤ (u + 1) / μ' := min_le_right _ _
      have h2 := mul_le_mul_of_nonpos_left h1 h.le
      rw [mul_div_cancel₀ _ h.ne] at h2; exact h2
    linarith
  have hν'_nn : 0 ≤ ν' := by
    by_contra h; push Not at h
    set y2 := min (0 : ℝ) ((u + 1) / ν')
    have hmem : (((0 : ℝ), (0 : ℝ), y2) : ℝ × ℝ × ℝ) ∈ S := hnil_mem 0 0 y2 le_rfl hk ((min_le_left _ _).trans hk)
    have hlt := hS_lt (0, 0, y2) hmem
    have hge : u + 1 ≤ ν' * y2 := by
      have h1 : y2 ≤ (u + 1) / ν' := min_le_right _ _
      have h2 := mul_le_mul_of_nonpos_left h1 h.le
      rw [mul_div_cancel₀ _ h.ne] at h2; exact h2
    linarith
  have hγ_pos : 0 < γ := by
    refine lt_of_le_of_ne hγ_nn ?_
    intro h0; rw [← h0, zero_mul] at hMε_gt
    have hnn_s : 0 ≤ lam1 * (AFunc W1 x0 πstar - BFunc W1 x0 πstar) + lam2 * BFunc W2 x0 πstar :=
      add_nonneg (mul_nonneg hlam1 (sub_nonneg.mpr (BFunc_le_AFunc W1 x0 hstand.user1_absCont πstar)))
        (mul_nonneg hlam2 (BFunc_nonneg W2 x0 hstand.user2_absCont πstar))
    have hmem_s : (((0 : ℝ), y1_s, y2_s) : ℝ × ℝ × ℝ) ∈ S :=
      ⟨πstar, hG_s.le, hnn_s, le_rfl, le_rfl⟩
    have hlt := hS_lt (0, y1_s, y2_s) hmem_s
    rw [← h0, zero_mul, zero_add] at hlt
    have hpos : 0 ≤ μ' * y1_s + ν' * y2_s := add_nonneg (mul_nonneg hμ'_nn hy1_s.le) (mul_nonneg hν'_nn hy2_s.le)
    linarith
  refine ⟨μ' / γ, ν' / γ, div_nonneg hμ'_nn hγ_pos.le, div_nonneg hν'_nn hγ_pos.le, ?_⟩
  intro π hG
  have hmem : ((lam1 * (AFunc W1 x0 π - BFunc W1 x0 π) + lam2 * BFunc W2 x0 π,
      BFunc W2 x0 π + k - CFunc WZ x0 π,
      AFunc W1 x0 π - BFunc W1 x0 π + BFunc W2 x0 π + k - EFunc WZ x0 π) : ℝ × ℝ × ℝ) ∈ S :=
    ⟨π, hG, le_rfl, le_rfl, le_rfl⟩
  have hlt := hS_lt _ hmem
  have hcomb : γ * (lam1 * (AFunc W1 x0 π - BFunc W1 x0 π) + lam2 * BFunc W2 x0 π) +
      μ' * (BFunc W2 x0 π + k - CFunc WZ x0 π) +
      ν' * (AFunc W1 x0 π - BFunc W1 x0 π + BFunc W2 x0 π + k - EFunc WZ x0 π) ≤ γ * (M + ε) := by
    linarith
  have hdiv := div_le_div_of_nonneg_right hcomb hγ_pos.le
  rw [mul_div_cancel_left₀ _ hγ_pos.ne'] at hdiv
  calc lam1 * (AFunc W1 x0 π - BFunc W1 x0 π) + lam2 * BFunc W2 x0 π +
        (μ' / γ) * (BFunc W2 x0 π + k - CFunc WZ x0 π) +
        (ν' / γ) * (AFunc W1 x0 π - BFunc W1 x0 π + BFunc W2 x0 π + k - EFunc WZ x0 π)
      = (γ * (lam1 * (AFunc W1 x0 π - BFunc W1 x0 π) + lam2 * BFunc W2 x0 π) +
         μ' * (BFunc W2 x0 π + k - CFunc WZ x0 π) +
         ν' * (AFunc W1 x0 π - BFunc W1 x0 π + BFunc W2 x0 π + k - EFunc WZ x0 π)) / γ := by
        field_simp [hγ_pos.ne']
    _ ≤ M + ε := hdiv

end ConicTensorization

end InfoTheory.PaperProofs.CovertBroadcastSquareRootRegion
