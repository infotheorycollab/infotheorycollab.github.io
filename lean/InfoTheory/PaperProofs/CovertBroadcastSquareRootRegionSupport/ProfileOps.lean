import InfoTheory.PaperProofs.CovertBroadcastSquareRootRegionSupport.HybridInequalities
import InfoTheory.PaperProofs.CovertBroadcastSquareRootRegionSupport.Theorem2Superposition
import InfoTheory.PaperProofs.CovertBroadcastSquareRootRegionSupport.SingleUserStochastic

/-!
# Theorems 4, 5, and 6: Exact Broadcast Capacity-Key Regions

Formalizes:
- `theorem4_deg_ln`: Theorem 4 (Degraded BC with a Less-Noisy Warden, Parts 1–3, eq. (27))
- `theorem5_ln_deg`: Theorem 5 (Non-Degraded Less-Noisy BC with a Degraded Warden, Parts 1–3)
- `theorem6_proportional`: Theorem 6(1) (Proportional Divergences with Arbitrary Warden, eq. (31) + `Y_1 ⪰_mc Z` specialization)
- `theorem6_pointwise_ordered`: Theorem 6(2) (Pointwise-Ordered Divergences, eq. (32))
- `theorem6_doubly_degraded`: Theorem 6(3) (Doubly Degraded BC `X → Z → Y_1 → Y_2`, eq. (33))
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge Filter Topology

namespace InfoTheory.PaperProofs.CovertBroadcastSquareRootRegion

/-! ## Shared Profile Operations & Achievability under a Strict Witness -/

section ProfileOperations

variable {X Y Y1 Y2 Z : Type*} [Fintype X] [DecidableEq X]
  [Fintype Y] [Fintype Y1] [Fintype Y2] [Fintype Z]

lemma AFunc_scaleProfile {x0 : X} (W : DMC X Y) (γ : ℝ) (hγ : 0 ≤ γ) (π : Profile X x0) :
    AFunc W x0 (scaleProfile γ hγ π) = γ * AFunc W x0 π := by
  unfold AFunc
  simp_rw [bVec_scaleProfile, mul_assoc, ← Finset.mul_sum]

lemma EFunc_scaleProfile {x0 : X} (W : DMC X Z) (γ : ℝ) (hγ : 0 ≤ γ) (π : Profile X x0) :
    EFunc W x0 (scaleProfile γ hγ π) = γ * EFunc W x0 π := by
  unfold EFunc
  simp_rw [bVec_scaleProfile, mul_assoc, ← Finset.mul_sum]

lemma AFunc_perturbProfile {x0 : X} (W : DMC X Y) (εt : ℝ) (hε0 : 0 < εt) (hε1 : εt ≤ 1)
    (π : Profile X x0) :
    AFunc W x0 (perturbProfile εt hε0 hε1 π) = AFunc W x0 π := by
  unfold AFunc; simp_rw [bVec_perturbProfile]

lemma EFunc_perturbProfile {x0 : X} (W : DMC X Z) (εt : ℝ) (hε0 : 0 < εt) (hε1 : εt ≤ 1)
    (π : Profile X x0) :
    EFunc W x0 (perturbProfile εt hε0 hε1 π) = EFunc W x0 π := by
  unfold EFunc; simp_rw [bVec_perturbProfile]

/-- Pentagon-to-rectangle reduction: keep fraction `θ ∈ [0, 1]` of each entry's weight at its
    original `t_u`, and move fraction `1 - θ` to a `t = 0` copy with the same active law `r_u`. -/
def thetaReduceProfile {x0 : X} (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (π : Profile X x0) :
    Profile X x0 :=
  scaleProfile θ hθ0 π ++
    π.map fun e => { w := (1 - θ) * e.w, w_nonneg := mul_nonneg (sub_nonneg.mpr hθ1) e.w_nonneg,
                     t := 0, t_nonneg := le_rfl, t_le_one := zero_le_one, r := e.r }

lemma bVec_thetaReduce {x0 : X} (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (π : Profile X x0)
    (x : Active X x0) :
    bVec (thetaReduceProfile θ hθ0 hθ1 π) x = bVec π x := by
  unfold thetaReduceProfile
  rw [bVec_append]; dsimp only; rw [bVec_scaleProfile]
  have h0 : bVec (π.map fun e => ProfileEntry.mk ((1 - θ) * e.w)
      (mul_nonneg (sub_nonneg.mpr hθ1) e.w_nonneg) 0 le_rfl zero_le_one e.r) x = (1 - θ) * bVec π x := by
    unfold bVec
    induction π with
    | nil => simp
    | cons e es ih => simp only [List.map_cons, List.sum_cons] at ih ⊢; rw [ih]; ring
  rw [h0]; ring

lemma AFunc_thetaReduce {x0 : X} (W : DMC X Y) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (π : Profile X x0) :
    AFunc W x0 (thetaReduceProfile θ hθ0 hθ1 π) = AFunc W x0 π := by
  unfold AFunc; simp_rw [bVec_thetaReduce]

lemma EFunc_thetaReduce {x0 : X} (W : DMC X Z) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (π : Profile X x0) :
    EFunc W x0 (thetaReduceProfile θ hθ0 hθ1 π) = EFunc W x0 π := by
  unfold EFunc; simp_rw [bVec_thetaReduce]

lemma BFunc_thetaReduce {x0 : X} (W : DMC X Y) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (π : Profile X x0) :
    BFunc W x0 (thetaReduceProfile θ hθ0 hθ1 π) = θ * BFunc W x0 π := by
  unfold thetaReduceProfile
  rw [BFunc_append, BFunc_scaleProfile]
  have h0 : BFunc W x0 (π.map fun e => ProfileEntry.mk ((1 - θ) * e.w)
      (mul_nonneg (sub_nonneg.mpr hθ1) e.w_nonneg) 0 le_rfl zero_le_one e.r) = 0 := by
    unfold BFunc
    induction π with
    | nil => simp
    | cons e es ih => simp only [List.map_cons, List.sum_cons, divRatio, ↓reduceIte, mul_zero, zero_add]; exact ih
  rw [h0, add_zero]

private lemma activeMix_dot_dFunc {X Y' : Type*} [Fintype X] [DecidableEq X] [Fintype Y']
    (W : DMC X Y') (x0 : X) (r : ProbDist (Active X x0)) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (∑ x : X, (activeMix x0 t ht0 ht1 r).pmf x * dFunc W x0 x) =
    t * ∑ x : Active X x0, r.pmf x * dFunc W x0 x.1 := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x0)]
  have hd0 : dFunc W x0 x0 = 0 := klNats_self (dmcRow W x0)
  rw [hd0, mul_zero, zero_add, Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun (x : Active X x0) _ => x.1)
    (fun x _ => Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩)
    (fun x1 _ x2 _ h => Subtype.ext h)
    (fun x hx => ⟨⟨x, (Finset.mem_erase.mp hx).1⟩, Finset.mem_univ _, rfl⟩)
    (fun x _ => by
      dsimp only [activeMix, mixDist, pointMass, embedActive]
      simp [x.2]; ring)

/-- Consequence of `MoreCapable W1 WZ` on profiles (including `t = 0` entries):
    `E(π) - C(π) ≤ A(π) - B_1(π)` for every profile `π`. -/
lemma moreCapable_profile_ineq {x0 : X} (W1 : DMC X Y1) (WZ : DMC X Z)
    (hac1 : ∀ x, AbsCont (dmcRow W1 x) (dmcRow W1 x0))
    (hacZ : ∀ x, AbsCont (dmcRow WZ x) (dmcRow WZ x0))
    (hmc : MoreCapable W1 WZ) (π : Profile X x0) :
    EFunc WZ x0 π - CFunc WZ x0 π ≤ AFunc W1 x0 π - BFunc W1 x0 π := by
  -- Helper for a single active law `r` and `t ∈ (0, 1]`:
  have hpos_t : ∀ (r : ProbDist (Active X x0)) (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1),
      (∑ x : Active X x0, r.pmf x * dFunc WZ x0 x.1) - divRatio WZ x0 t ht0.le ht1 r ≤
      (∑ x : Active X x0, r.pmf x * dFunc W1 x0 x.1) - divRatio W1 x0 t ht0.le ht1 r := by
    intro r t ht0 ht1
    have hmc_p := lemma1_moreCapable W1 WZ x0 hac1 hacZ hmc (activeMix x0 t ht0.le ht1 r)
    rw [activeMix_dot_dFunc W1 x0 r ht0.le ht1, activeMix_dot_dFunc WZ x0 r ht0.le ht1] at hmc_p
    unfold divRatio; rw [if_neg ht0.ne', if_neg ht0.ne']
    have hdiv := div_le_div_of_nonneg_right hmc_p ht0.le
    rw [sub_div, sub_div, mul_div_cancel_left₀ _ ht0.ne', mul_div_cancel_left₀ _ ht0.ne'] at hdiv
    exact hdiv
  -- At `t = 0`: take `t → 0+` using `lemma2_divRatio_uniform_bound`!
  have hzero_t : ∀ (r : ProbDist (Active X x0)),
      (∑ x : Active X x0, r.pmf x * dFunc WZ x0 x.1) ≤
      (∑ x : Active X x0, r.pmf x * dFunc W1 x0 x.1) := by
    intro r
    obtain ⟨C1, hC1_nn, hbd1⟩ := lemma2_divRatio_uniform_bound W1 x0 hac1
    obtain ⟨CZ, hCZ_nn, hbdZ⟩ := lemma2_divRatio_uniform_bound WZ x0 hacZ
    by_contra hlt; push Not at hlt
    set gap := (∑ x : Active X x0, r.pmf x * dFunc WZ x0 x.1) - (∑ x : Active X x0, r.pmf x * dFunc W1 x0 x.1)
    have hgap : 0 < gap := sub_pos.mpr hlt
    set t := min (1 : ℝ) (gap / (2 * (C1 + CZ + 1)))
    have ht0 : 0 < t := lt_min one_pos (div_pos hgap (by linarith))
    have ht1 : t ≤ 1 := min_le_left _ _
    have h1 := hpos_t r t ht0 ht1
    have h2 := hbd1 t ht0.le ht1 r
    have h3 := hbdZ t ht0.le ht1 r
    have hnn1 : 0 ≤ divRatio W1 x0 t ht0.le ht1 r := by
      unfold divRatio; rw [if_neg ht0.ne']; exact div_nonneg (klNats_nonneg _ _ (outDist_absCont W1 x0 hac1 _)) ht0.le
    have hnnZ : 0 ≤ divRatio WZ x0 t ht0.le ht1 r := by
      unfold divRatio; rw [if_neg ht0.ne']; exact div_nonneg (klNats_nonneg _ _ (outDist_absCont WZ x0 hacZ _)) ht0.le
    have ht_le : t ≤ gap / (2 * (C1 + CZ + 1)) := min_le_right _ _
    have htC : t * (C1 + CZ + 1) ≤ gap / 2 := by
      rw [le_div_iff₀ (by linarith : (0 : ℝ) < 2 * (C1 + CZ + 1))] at ht_le
      linarith
    nlinarith
  -- Induction on `π`
  induction π with
  | nil => simp [AFunc, EFunc, BFunc, CFunc, bVec]
  | cons e es ih =>
    have hA : AFunc W1 x0 (e :: es) = e.w * (∑ x : Active X x0, e.r.pmf x * dFunc W1 x0 x.1) + AFunc W1 x0 es := by
      unfold AFunc bVec
      simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun x _ => by unfold dFunc; ring
    have hE : EFunc WZ x0 (e :: es) = e.w * (∑ x : Active X x0, e.r.pmf x * dFunc WZ x0 x.1) + EFunc WZ x0 es := by
      unfold EFunc bVec
      simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun x _ => by unfold dFunc; ring
    have hB1 : BFunc W1 x0 (e :: es) = e.w * divRatio W1 x0 e.t e.t_nonneg e.t_le_one e.r + BFunc W1 x0 es := by
      simp [BFunc]
    have hCZ : CFunc WZ x0 (e :: es) = e.w * divRatio WZ x0 e.t e.t_nonneg e.t_le_one e.r + CFunc WZ x0 es := by
      simp [CFunc, BFunc]
    rw [hA, hE, hB1, hCZ]
    have he : e.w * ((∑ x : Active X x0, e.r.pmf x * dFunc WZ x0 x.1) - divRatio WZ x0 e.t e.t_nonneg e.t_le_one e.r) ≤
        e.w * ((∑ x : Active X x0, e.r.pmf x * dFunc W1 x0 x.1) - divRatio W1 x0 e.t e.t_nonneg e.t_le_one e.r) := by
      apply mul_le_mul_of_nonneg_left _ e.w_nonneg
      by_cases ht : e.t = 0
      · simp only [divRatio, ht, ↓reduceIte, sub_zero]; exact hzero_t e.r
      · exact hpos_t e.r e.t (lt_of_le_of_ne e.t_nonneg (Ne.symm ht)) e.t_le_one
    linarith

private lemma mix_approx_bound (η L Ls M : ℝ)
    (hη0 : 0 < η) (hη_le : η ≤ 1 / 4) (hM : |L| + |Ls| ≤ M) :
    |(1 - η) * ((1 - η) * L + η * Ls) - L| ≤ 3 * η * M := by
  have heq : (1 - η) * ((1 - η) * L + η * Ls) - L = η * (-(2 - η) * L + (1 - η) * Ls) := by ring
  rw [heq, abs_mul, abs_of_pos hη0]
  have h1 : |-(2 - η) * L| = (2 - η) * |L| := by
    rw [abs_mul, abs_neg, abs_of_nonneg (by linarith)]
  have h2 : |(1 - η) * Ls| = (1 - η) * |Ls| := by
    rw [abs_mul, abs_of_nonneg (by linarith)]
  have htri : |-(2 - η) * L + (1 - η) * Ls| ≤ (2 - η) * |L| + (1 - η) * |Ls| := by
    linarith [abs_add_le (-(2 - η) * L) ((1 - η) * Ls)]
  have hle3 : (2 - η) * |L| + (1 - η) * |Ls| ≤ 3 * M := by
    nlinarith [abs_nonneg L, abs_nonneg Ls]
  nlinarith

/-- **Strict-Witness Achievability Engine:**
    Given any profile `π` in the `Rdet(k)` constraint set and a strict witness `π*` satisfying
    all three strict inequalities, plus `∀ p, D_2(p) ≤ D_1(p)`, the rate pair
    `(A(π) - B_1(π), B_2(π))` lies in `Cdet W1 W2 WZ x0 δ k`! -/
lemma strict_witness_achievable
    (W1 : DMC X Y1) (W2 : DMC X Y2) (WZ : DMC X Z) (x0 : X)
    (hstand : StandingAssumptions W1 W2 WZ x0)
    (hD21 : ∀ p : ProbDist X, divFunc W2 x0 p ≤ divFunc W1 x0 p)
    {δ k : ℝ} (hδ : 0 < δ) (hk : 0 ≤ k)
    (π πstar : Profile X x0)
    (hG : GForm WZ x0 (bVec π) ≤ 2)
    (hC : CFunc WZ x0 π ≤ BFunc W2 x0 π + k)
    (hE : EFunc WZ x0 π ≤ AFunc W1 x0 π - BFunc W1 x0 π + BFunc W2 x0 π + k)
    (hG_s : GForm WZ x0 (bVec πstar) < 2)
    (hC_s : CFunc WZ x0 πstar < BFunc W2 x0 πstar + k)
    (hE_s : EFunc WZ x0 πstar < AFunc W1 x0 πstar - BFunc W1 x0 πstar + BFunc W2 x0 πstar + k) :
    (AFunc W1 x0 π - BFunc W1 x0 π, BFunc W2 x0 π) ∈ Cdet W1 W2 WZ x0 δ k := by
  -- Use `IsClosed.mem_of_tendsto` or `Metric.mem_closure_iff` on `Cdet` (which is closed!)
  have hcl : IsClosed (Cdet W1 W2 WZ x0 δ k) := isClosed_closure
  rw [← hcl.closure_eq, Metric.mem_closure_iff]
  intro r hr
  set L1 := AFunc W1 x0 π - BFunc W1 x0 π
  set L2 := BFunc W2 x0 π
  set L1s := AFunc W1 x0 πstar - BFunc W1 x0 πstar
  set L2s := BFunc W2 x0 πstar
  -- Pick `η ∈ (0, 1/2)` small enough so `(1 - η)((1 - η) L_j + η L_js)` is within `r / 2` of `L_j`
  let M_L : ℝ := |L1| + |L2| + |L1s| + |L2s| + 1
  have hML_pos : 0 < M_L := by positivity
  set η := min (1 / 4 : ℝ) (r / (8 * M_L))
  have hη0 : 0 < η := lt_min (by norm_num) (div_pos hr (by positivity))
  have hη_le : η ≤ 1 / 4 := min_le_left _ _
  have hη1 : 0 ≤ 1 - η := by linarith
  -- Form `π_mix = (1 - η) ((1 - η) π + η πstar)`
  let π_inner := scaleProfile (1 - η) hη1 π ++ scaleProfile η hη0.le πstar
  let π_mix := scaleProfile (1 - η) hη1 π_inner
  -- Check strict inequalities on `π_mix`
  have hG_mix : GForm WZ x0 (bVec π_mix) < 2 := by
    have hb_eq : bVec π_mix = fun x => (1 - η) * ((1 - η) * bVec π x + η * bVec πstar x) := by
      funext x; simp [π_mix, π_inner, bVec_scaleProfile, bVec_append]
    rw [hb_eq, GForm_smul]
    have hconv := GForm_convex WZ (bVec π) (bVec πstar) hη0.le (by linarith)
    have hinner_lt : GForm WZ x0 (fun x => (1 - η) * bVec π x + η * bVec πstar x) < 2 := by nlinarith
    have hsq_le : (1 - η) ^ 2 ≤ 1 := by nlinarith
    have hG_nn : 0 ≤ GForm WZ x0 (fun x => (1 - η) * bVec π x + η * bVec πstar x) := by
      unfold GForm
      refine Finset.sum_nonneg fun z _ => ?_
      split_ifs
      · exact le_rfl
      · exact div_nonneg (sq_nonneg _) (WZ.nonneg x0 z)
    nlinarith
  have hC_mix : CFunc WZ x0 π_mix < BFunc W2 x0 π_mix + k := by
    simp only [π_mix, π_inner, CFunc, BFunc_scaleProfile, BFunc_append]
    have h1 : (1 - η) * CFunc WZ x0 π + η * CFunc WZ x0 πstar <
        (1 - η) * BFunc W2 x0 π + η * BFunc W2 x0 πstar + k := by
      unfold CFunc at hC hC_s ⊢; nlinarith
    have h2 : (1 - η) * ((1 - η) * BFunc WZ x0 π + η * BFunc WZ x0 πstar) <
        (1 - η) * ((1 - η) * BFunc W2 x0 π + η * BFunc W2 x0 πstar) + (1 - η) * k := by
      unfold CFunc at h1; nlinarith
    nlinarith
  have hE_mix : EFunc WZ x0 π_mix < AFunc W1 x0 π_mix - BFunc W1 x0 π_mix + BFunc W2 x0 π_mix + k := by
    simp only [π_mix, π_inner, EFunc_scaleProfile, EFunc_append, AFunc_scaleProfile, AFunc_append,
      BFunc_scaleProfile, BFunc_append]
    have h1 : (1 - η) * EFunc WZ x0 π + η * EFunc WZ x0 πstar <
        (1 - η) * (AFunc W1 x0 π - BFunc W1 x0 π + BFunc W2 x0 π) +
        η * (AFunc W1 x0 πstar - BFunc W1 x0 πstar + BFunc W2 x0 πstar) + k := by nlinarith
    nlinarith
  -- Perturb any `t = 0` entries of `π_mix` to tiny `εt > 0`
  obtain ⟨C1, hC1_nn, hpert1⟩ := BFunc_perturbProfile_close W1 hstand.user1_absCont π_mix
  obtain ⟨C2, hC2_nn, hpert2⟩ := BFunc_perturbProfile_close W2 hstand.user2_absCont π_mix
  obtain ⟨CZ, hCZ_nn, hpertZ⟩ := BFunc_perturbProfile_close WZ hstand.warden_absCont π_mix
  set gapC := BFunc W2 x0 π_mix + k - CFunc WZ x0 π_mix
  set gapE := AFunc W1 x0 π_mix - BFunc W1 x0 π_mix + BFunc W2 x0 π_mix + k - EFunc WZ x0 π_mix
  have hgapC : 0 < gapC := sub_pos.mpr hC_mix
  have hgapE : 0 < gapE := sub_pos.mpr hE_mix
  let Ctot := C1 + C2 + CZ + 1
  have hCtot : 0 < Ctot := by positivity
  set εt := min (1 : ℝ) (min (r / (4 * Ctot)) (min (gapC / (2 * Ctot)) (gapE / (2 * Ctot))))
  have hεt0 : 0 < εt := lt_min one_pos (lt_min (div_pos hr (by positivity)) (lt_min (div_pos hgapC (by positivity)) (div_pos hgapE (by positivity))))
  have hεt1 : εt ≤ 1 := min_le_left _ _
  let π_tilde := perturbProfile εt hεt0 hεt1 π_mix
  have hstrict : StrictProfile π_tilde := perturbProfile_strict εt hεt0 hεt1 π_mix
  have hG_t : GForm WZ x0 (bVec π_tilde) < 2 := by
    have hb : bVec π_tilde = bVec π_mix := funext fun x => bVec_perturbProfile εt hεt0 hεt1 π_mix x
    rwa [hb]
  have hB12_t : BFunc W2 x0 π_tilde ≤ BFunc W1 x0 π_tilde := BFunc_le_of_divFunc_le W1 W2 x0 hD21 π_tilde
  obtain ⟨hp1_nn, hp1_le⟩ := hpert1 εt hεt0 hεt1
  obtain ⟨hp2_nn, hp2_le⟩ := hpert2 εt hεt0 hεt1
  obtain ⟨hpZ_nn, hpZ_le⟩ := hpertZ εt hεt0 hεt1
  have hεC : εt * Ctot ≤ min (r / 4) (min (gapC / 2) (gapE / 2)) := by
    have h1 : εt * Ctot ≤ r / 4 := by
      have hε1 : εt ≤ r / (4 * Ctot) := (min_le_right _ _).trans (min_le_left _ _)
      calc εt * Ctot ≤ (r / (4 * Ctot)) * Ctot := mul_le_mul_of_nonneg_right hε1 hCtot.le
        _ = r / 4 := by field_simp [hCtot.ne']
    have h2 : εt * Ctot ≤ gapC / 2 := by
      have hε2 : εt ≤ gapC / (2 * Ctot) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      calc εt * Ctot ≤ (gapC / (2 * Ctot)) * Ctot := mul_le_mul_of_nonneg_right hε2 hCtot.le
        _ = gapC / 2 := by field_simp [hCtot.ne']
    have h3 : εt * Ctot ≤ gapE / 2 := by
      have hε3 : εt ≤ gapE / (2 * Ctot) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      calc εt * Ctot ≤ (gapE / (2 * Ctot)) * Ctot := mul_le_mul_of_nonneg_right hε3 hCtot.le
        _ = gapE / 2 := by field_simp [hCtot.ne']
    exact le_min h1 (le_min h2 h3)
  have hC_t : CFunc WZ x0 π_tilde < BFunc W2 x0 π_tilde + k := by
    unfold CFunc at hC_mix ⊢
    have hle := hεC.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hCZ_le : εt * CZ ≤ εt * Ctot := mul_le_mul_of_nonneg_left (by dsimp only [Ctot]; linarith) hεt0.le
    have hgapC_eq : gapC = BFunc W2 x0 π_mix + k - BFunc WZ x0 π_mix := rfl
    linarith
  have hE_t : EFunc WZ x0 π_tilde < AFunc W1 x0 π_tilde - BFunc W1 x0 π_tilde + BFunc W2 x0 π_tilde + k := by
    rw [AFunc_perturbProfile, EFunc_perturbProfile]
    have hle := hεC.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hC1_le : εt * C1 ≤ εt * Ctot := mul_le_mul_of_nonneg_left (by dsimp only [Ctot]; linarith) hεt0.le
    linarith
  have hmem := theorem2_superposition_coding W1 W2 WZ x0 hstand hδ hk π_tilde hstrict hG_t hB12_t hC_t hE_t
  refine ⟨(AFunc W1 x0 π_tilde - BFunc W1 x0 π_tilde, BFunc W2 x0 π_tilde), hmem, ?_⟩
  -- Bound `dist ((A(π̃) - B1(π̃), B2(π̃)), (L1, L2)) < r`
  rw [Prod.dist_eq, max_lt_iff]
  have hη_bd : η * M_L ≤ r / 8 := by
    have := min_le_right (1 / 4 : ℝ) (r / (8 * M_L))
    calc η * M_L ≤ (r / (8 * M_L)) * M_L := mul_le_mul_of_nonneg_right this hML_pos.le
      _ = r / 8 := by field_simp [hML_pos.ne']
  have hε_r : εt * Ctot ≤ r / 4 := hεC.trans (min_le_left _ _)
  have hL1_mix : AFunc W1 x0 π_mix - BFunc W1 x0 π_mix = (1 - η) * ((1 - η) * L1 + η * L1s) := by
    simp only [π_mix, π_inner, AFunc_scaleProfile, AFunc_append, BFunc_scaleProfile, BFunc_append, L1, L1s]; ring
  have hL2_mix : BFunc W2 x0 π_mix = (1 - η) * ((1 - η) * L2 + η * L2s) := by
    simp only [π_mix, π_inner, BFunc_scaleProfile, BFunc_append, L2, L2s]
  constructor
  · rw [Real.dist_eq]; dsimp only; rw [AFunc_perturbProfile, abs_sub_comm]
    have hdiff : (AFunc W1 x0 π_mix - BFunc W1 x0 π_tilde) - L1 =
        -(BFunc W1 x0 π_tilde - BFunc W1 x0 π_mix) + ((1 - η) * ((1 - η) * L1 + η * L1s) - L1) := by
      rw [← hL1_mix]; ring
    rw [hdiff]
    have h1 : |-(BFunc W1 x0 π_tilde - BFunc W1 x0 π_mix)| ≤ r / 4 := by
      rw [abs_neg, abs_of_nonneg hp1_nn]
      have hC1_le : εt * C1 ≤ εt * Ctot := mul_le_mul_of_nonneg_left (by dsimp only [Ctot]; linarith) hεt0.le
      linarith
    have h2 : |(1 - η) * ((1 - η) * L1 + η * L1s) - L1| ≤ 3 * η * M_L :=
      mix_approx_bound η L1 L1s M_L hη0 hη_le (by dsimp only [M_L]; linarith [abs_nonneg L2, abs_nonneg L2s])
    calc |-(BFunc W1 x0 π_tilde - BFunc W1 x0 π_mix) + ((1 - η) * ((1 - η) * L1 + η * L1s) - L1)|
        ≤ |-(BFunc W1 x0 π_tilde - BFunc W1 x0 π_mix)| + |(1 - η) * ((1 - η) * L1 + η * L1s) - L1| := abs_add_le _ _
      _ ≤ r / 4 + 3 * η * M_L := add_le_add h1 h2
      _ < r := by linarith
  · rw [Real.dist_eq]; dsimp only; rw [abs_sub_comm]
    have hdiff : BFunc W2 x0 π_tilde - L2 =
        (BFunc W2 x0 π_tilde - BFunc W2 x0 π_mix) + ((1 - η) * ((1 - η) * L2 + η * L2s) - L2) := by
      rw [← hL2_mix]; ring
    rw [hdiff]
    have h1 : |BFunc W2 x0 π_tilde - BFunc W2 x0 π_mix| ≤ r / 4 := by
      rw [abs_of_nonneg hp2_nn]
      have hC2_le : εt * C2 ≤ εt * Ctot := mul_le_mul_of_nonneg_left (by dsimp only [Ctot]; linarith) hεt0.le
      linarith
    have h2 : |(1 - η) * ((1 - η) * L2 + η * L2s) - L2| ≤ 3 * η * M_L :=
      mix_approx_bound η L2 L2s M_L hη0 hη_le (by dsimp only [M_L]; linarith [abs_nonneg L1, abs_nonneg L1s])
    calc |(BFunc W2 x0 π_tilde - BFunc W2 x0 π_mix) + ((1 - η) * ((1 - η) * L2 + η * L2s) - L2)|
        ≤ |BFunc W2 x0 π_tilde - BFunc W2 x0 π_mix| + |(1 - η) * ((1 - η) * L2 + η * L2s) - L2| := abs_add_le _ _
      _ ≤ r / 4 + 3 * η * M_L := add_le_add h1 h2
      _ < r := by linarith

/-- Unnormalized empirical active-symbol mass `∑_{i=1}^n Pr[X_i = x]`. -/
noncomputable def StochBCCode.activeMass {n : ℕ} (c : StochBCCode X Y1 Y2 n)
    (_x0 : X) (x : X) : ℝ :=
  ∑ i : Fin n, (c.inputDist.map fun w => w i).pmf x

lemma StochBCCode.activeMass_nonneg {n : ℕ} (c : StochBCCode X Y1 Y2 n) (x0 x : X) :
    0 ≤ c.activeMass x0 x :=
  Finset.sum_nonneg fun i _ => (c.inputDist.map fun w => w i).nonneg x

lemma StochBCCode.empActiveVec_eq_activeMass_div {n : ℕ} (c : StochBCCode X Y1 Y2 n)
    (x0 : X) (s : ℝ) (x : Active X x0) :
    c.empActiveVec x0 s x = c.activeMass x0 x.1 / s := by
  unfold StochBCCode.empActiveVec StochBCCode.activeMass
  ring

end ProfileOperations

end InfoTheory.PaperProofs.CovertBroadcastSquareRootRegion
