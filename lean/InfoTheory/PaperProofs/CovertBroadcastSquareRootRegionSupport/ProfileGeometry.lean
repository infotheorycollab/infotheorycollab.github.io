import InfoTheory.PaperProofs.CovertBroadcastSquareRootRegionSupport.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Compactness.Compact

/-!
# Covert Broadcast Square-Root Region — Conic Profile Formalism & Lemma 2

Definitions of profiles, active-mass vectors, linear profile functionals `(A, E, B_j, C)`,
quadratic covertness form `G(b)`, superposition regions `Rstar(k)` and `Rdet(k)`,
single-user functional `Lsl(k)`, and Lemma 2 (regularity, conic Carathéodory cardinality,
coercivity, compactness, convexity, downward closure, and rate-transfer closure).
-/

open scoped BigOperators Topology
open InfoTheory InfoTheory.Bridge Filter Set

namespace InfoTheory.PaperProofs.CovertBroadcastSquareRootRegion

section ProfileDefinitions

variable {X Y Y1 Y2 Z : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [Fintype Y1] [Fintype Y2] [Fintype Z]

/-- A single weighted entry `(w_u, t_u, r_u)` in a conic profile (Definition 3). -/
structure ProfileEntry (X : Type*) [Fintype X] [DecidableEq X] (x0 : X) where
  w : ℝ
  w_nonneg : 0 ≤ w
  t : ℝ
  t_nonneg : 0 ≤ t
  t_le_one : t ≤ 1
  r : ProbDist (Active X x0)

/-- A finite conic profile `π = {(w_u, t_u, r_u)}_{u=1}^K` (Definition 3). -/
abbrev Profile (X : Type*) [Fintype X] [DecidableEq X] (x0 : X) := List (ProfileEntry X x0)

/-- Induced input distribution `p_u = (1 - t_u) δ_{x0} + t_u r_u` of a profile entry. -/
def ProfileEntry.inputDist {x0 : X} (e : ProfileEntry X x0) : ProbDist X :=
  activeMix x0 e.t e.t_nonneg e.t_le_one e.r

/-- Scale the weight of a profile entry by `α ≥ 0`. -/
def ProfileEntry.scale {x0 : X} (α : ℝ) (hα : 0 ≤ α) (e : ProfileEntry X x0) : ProfileEntry X x0 where
  w := α * e.w
  w_nonneg := mul_nonneg hα e.w_nonneg
  t := e.t
  t_nonneg := e.t_nonneg
  t_le_one := e.t_le_one
  r := e.r

/-- Move a profile entry to `t = 0` while keeping its weight and active law `r`. -/
def ProfileEntry.toZeroT {x0 : X} (e : ProfileEntry X x0) : ProfileEntry X x0 where
  w := e.w
  w_nonneg := e.w_nonneg
  t := 0
  t_nonneg := le_rfl
  t_le_one := by norm_num
  r := e.r

/-- Scale all weights in a profile by `α ≥ 0`. -/
def scaleProfile {x0 : X} (α : ℝ) (hα : 0 ≤ α) (π : Profile X x0) : Profile X x0 :=
  π.map (ProfileEntry.scale α hα)

/-- Divergence ratio `D_W((1 - t) δ_{x0} + t r) / t`, extended continuously to `0` at `t = 0`. -/
noncomputable def divRatio (W : DMC X Y) (x0 : X) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (r : ProbDist (Active X x0)) : ℝ :=
  if t = 0 then 0 else divFunc W x0 (activeMix x0 t ht0 ht1 r) / t

/-- Active-mass vector `b(π) ∈ ℝ_{≥ 0}^{𝒳₊}` of a profile `π`. -/
def bVec {x0 : X} (π : Profile X x0) : Active X x0 → ℝ :=
  fun x => (π.map fun e => e.w * e.r.pmf x).sum

/-- Linear functional `A(π) := d_1 · b(π)`. -/
noncomputable def AFunc (W1 : DMC X Y1) (x0 : X) (π : Profile X x0) : ℝ :=
  ∑ x : Active X x0, bVec π x * dFunc W1 x0 x.1

/-- Linear functional `E(π) := d_Z · b(π)`. -/
noncomputable def EFunc (WZ : DMC X Z) (x0 : X) (π : Profile X x0) : ℝ :=
  ∑ x : Active X x0, bVec π x * dFunc WZ x0 x.1

/-- Linear profile divergence functional `B_W(π) := ∑_u w_u D_W(p_u) / t_u`. -/
noncomputable def BFunc (W : DMC X Y) (x0 : X) (π : Profile X x0) : ℝ :=
  (π.map fun e => e.w * divRatio W x0 e.t e.t_nonneg e.t_le_one e.r).sum

/-- Warden profile divergence functional `C(π) := B_Z(π)`. -/
noncomputable def CFunc (WZ : DMC X Z) (x0 : X) (π : Profile X x0) : ℝ :=
  BFunc WZ x0 π

/-- Quadratic covertness form `G(b)` on `ℝ^{𝒳₊}` (Definition 3, eq. (6)). -/
noncomputable def GForm (WZ : DMC X Z) (x0 : X) (b : Active X x0 → ℝ) : ℝ :=
  ∑ z : Z, if WZ.trans x0 z ≤ 0 then 0 else
    (∑ x : Active X x0, b x * (WZ.trans x.1 z - WZ.trans x0 z)) ^ 2 / WZ.trans x0 z

/-- Single-letter broadcast superposition region `ℛ*(k)` (eq. (7)). -/
def Rstar (W1 : DMC X Y1) (W2 : DMC X Y2) (WZ : DMC X Z) (x0 : X) (k : ℝ) : Set (ℝ × ℝ) :=
  { p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧
    ∃ π : Profile X x0,
      GForm WZ x0 (bVec π) ≤ 2 ∧
      BFunc W2 x0 π + k ≥ CFunc WZ x0 π ∧
      p.1 ≤ AFunc W1 x0 π - BFunc W1 x0 π ∧
      p.2 ≤ BFunc W2 x0 π }

/-- Single-letter deterministic broadcast superposition region `ℛ_sup^det(k)` (eq. (8)). -/
def Rdet (W1 : DMC X Y1) (W2 : DMC X Y2) (WZ : DMC X Z) (x0 : X) (k : ℝ) : Set (ℝ × ℝ) :=
  { p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧
    ∃ π : Profile X x0,
      GForm WZ x0 (bVec π) ≤ 2 ∧
      BFunc W2 x0 π + k ≥ CFunc WZ x0 π ∧
      AFunc W1 x0 π - BFunc W1 x0 π + BFunc W2 x0 π + k ≥ EFunc WZ x0 π ∧
      p.1 ≤ AFunc W1 x0 π - BFunc W1 x0 π ∧
      p.2 ≤ BFunc W2 x0 π }

/-- Unlimited-key single-letter superposition region `ℛ*(∞)`. -/
def RstarInf (W1 : DMC X Y1) (W2 : DMC X Y2) (WZ : DMC X Z) (x0 : X) : Set (ℝ × ℝ) :=
  { p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧
    ∃ π : Profile X x0,
      GForm WZ x0 (bVec π) ≤ 2 ∧
      p.1 ≤ AFunc W1 x0 π - BFunc W1 x0 π ∧
      p.2 ≤ BFunc W2 x0 π }

/-- Single-user stochastic capacity-key tradeoff functional `L_stoch^SL(k)` (eq. (19)). -/
noncomputable def Lsl (WY : DMC X Y) (WZ : DMC X Z) (x0 : X) (k : ℝ) : ℝ :=
  sSup { v : ℝ | ∃ π : Profile X x0,
    GForm WZ x0 (bVec π) ≤ 2 ∧ BFunc WY x0 π + k ≥ BFunc WZ x0 π ∧ v = BFunc WY x0 π }

lemma bVec_nonneg {x0 : X} (π : Profile X x0) (x : Active X x0) : 0 ≤ bVec π x := by
  unfold bVec
  exact List.sum_nonneg fun v hv => by
    rcases List.mem_map.mp hv with ⟨e, _, rfl⟩
    exact mul_nonneg e.w_nonneg (e.r.nonneg x)

lemma bVec_nil {x0 : X} : bVec ([] : Profile X x0) = 0 := by
  funext x; simp [bVec]

lemma bVec_append {x0 : X} (π1 π2 : Profile X x0) :
    bVec (π1 ++ π2) = fun x => bVec π1 x + bVec π2 x := by
  funext x; simp [bVec]

lemma bVec_scale {x0 : X} (α : ℝ) (hα : 0 ≤ α) (π : Profile X x0) :
    bVec (scaleProfile α hα π) = fun x => α * bVec π x := by
  funext x
  simp only [bVec, scaleProfile, List.map_map]
  induction π with
  | nil => simp
  | cons e tl ih =>
    simp only [List.map_cons, List.sum_cons, Function.comp_apply, ProfileEntry.scale, ih]
    ring

lemma bVec_sum {x0 : X} (π : Profile X x0) :
    (∑ x : Active X x0, bVec π x) = (π.map fun e => e.w).sum := by
  induction π with
  | nil => simp [bVec]
  | cons e tl ih =>
    have hcons : ∀ x : Active X x0, bVec (e :: tl) x = e.w * e.r.pmf x + bVec tl x := fun x => by
      simp [bVec]
    simp_rw [hcons, Finset.sum_add_distrib, ← Finset.mul_sum, e.r.sum_one, mul_one, ih]
    simp

lemma BFunc_nil (W : DMC X Y) (x0 : X) : BFunc W x0 ([] : Profile X x0) = 0 := by
  simp [BFunc]

lemma BFunc_append (W : DMC X Y) (x0 : X) (π1 π2 : Profile X x0) :
    BFunc W x0 (π1 ++ π2) = BFunc W x0 π1 + BFunc W x0 π2 := by
  simp [BFunc]

lemma BFunc_scale (W : DMC X Y) (x0 : X) (α : ℝ) (hα : 0 ≤ α) (π : Profile X x0) :
    BFunc W x0 (scaleProfile α hα π) = α * BFunc W x0 π := by
  simp only [BFunc, scaleProfile, List.map_map]
  induction π with
  | nil => simp
  | cons e tl ih =>
    simp only [List.map_cons, List.sum_cons, Function.comp_apply, ProfileEntry.scale, ih]
    ring

lemma AFunc_nil (W1 : DMC X Y1) (x0 : X) : AFunc W1 x0 ([] : Profile X x0) = 0 := by
  simp [AFunc, bVec_nil]

lemma AFunc_append (W1 : DMC X Y1) (x0 : X) (π1 π2 : Profile X x0) :
    AFunc W1 x0 (π1 ++ π2) = AFunc W1 x0 π1 + AFunc W1 x0 π2 := by
  simp only [AFunc, bVec_append, add_mul, Finset.sum_add_distrib]

lemma AFunc_scale (W1 : DMC X Y1) (x0 : X) (α : ℝ) (hα : 0 ≤ α) (π : Profile X x0) :
    AFunc W1 x0 (scaleProfile α hα π) = α * AFunc W1 x0 π := by
  simp only [AFunc, bVec_scale, mul_assoc, ← Finset.mul_sum]

lemma EFunc_nil (WZ : DMC X Z) (x0 : X) : EFunc WZ x0 ([] : Profile X x0) = 0 := by
  simp [EFunc, bVec_nil]

lemma EFunc_append (WZ : DMC X Z) (x0 : X) (π1 π2 : Profile X x0) :
    EFunc WZ x0 (π1 ++ π2) = EFunc WZ x0 π1 + EFunc WZ x0 π2 := by
  simp only [EFunc, bVec_append, add_mul, Finset.sum_add_distrib]

lemma EFunc_scale (WZ : DMC X Z) (x0 : X) (α : ℝ) (hα : 0 ≤ α) (π : Profile X x0) :
    EFunc WZ x0 (scaleProfile α hα π) = α * EFunc WZ x0 π := by
  simp only [EFunc, bVec_scale, mul_assoc, ← Finset.mul_sum]

lemma GForm_zero (WZ : DMC X Z) (x0 : X) : GForm WZ x0 0 = 0 := by
  simp [GForm]

lemma GForm_nonneg (WZ : DMC X Z) (x0 : X) (b : Active X x0 → ℝ) : 0 ≤ GForm WZ x0 b := by
  apply Finset.sum_nonneg
  intro z _
  split_ifs with h
  · exact le_rfl
  · exact div_nonneg (sq_nonneg _) (WZ.nonneg x0 z)

lemma GForm_smul (WZ : DMC X Z) (x0 : X) (α : ℝ) (b : Active X x0 → ℝ) :
    GForm WZ x0 (fun x => α * b x) = α ^ 2 * GForm WZ x0 b := by
  simp only [GForm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  split_ifs
  · simp
  · have hsum : (∑ x : Active X x0, α * b x * (WZ.trans x.1 z - WZ.trans x0 z)) =
        α * ∑ x : Active X x0, b x * (WZ.trans x.1 z - WZ.trans x0 z) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hsum, mul_pow, mul_div_assoc]

/-- Minkowski / triangle inequality for `√(G(b))`. -/
lemma sqrt_GForm_add_le (WZ : DMC X Z) (x0 : X) (b1 b2 : Active X x0 → ℝ) :
    Real.sqrt (GForm WZ x0 (fun x => b1 x + b2 x)) ≤
      Real.sqrt (GForm WZ x0 b1) + Real.sqrt (GForm WZ x0 b2) := by
  let u : EuclideanSpace ℝ Z := WithLp.toLp 2 fun z =>
    if WZ.trans x0 z ≤ 0 then 0 else
      (∑ x : Active X x0, b1 x * (WZ.trans x.1 z - WZ.trans x0 z)) / Real.sqrt (WZ.trans x0 z)
  let v : EuclideanSpace ℝ Z := WithLp.toLp 2 fun z =>
    if WZ.trans x0 z ≤ 0 then 0 else
      (∑ x : Active X x0, b2 x * (WZ.trans x.1 z - WZ.trans x0 z)) / Real.sqrt (WZ.trans x0 z)
  have hnorm_sq : ∀ (b : Active X x0 → ℝ),
      let w : EuclideanSpace ℝ Z := WithLp.toLp 2 fun z =>
        if WZ.trans x0 z ≤ 0 then 0 else
          (∑ x : Active X x0, b x * (WZ.trans x.1 z - WZ.trans x0 z)) / Real.sqrt (WZ.trans x0 z)
      ‖w‖ ^ 2 = GForm WZ x0 b := by
    intro b w
    rw [EuclideanSpace.norm_sq_eq]
    unfold GForm
    refine Finset.sum_congr rfl fun z _ => ?_
    change ‖w z‖ ^ 2 = _
    simp only [w, Real.norm_eq_abs, sq_abs]
    split_ifs with h
    · simp
    · rw [div_pow, Real.sq_sqrt (WZ.nonneg x0 z)]
  have hnorm : ∀ (b : Active X x0 → ℝ),
      let w : EuclideanSpace ℝ Z := WithLp.toLp 2 fun z =>
        if WZ.trans x0 z ≤ 0 then 0 else
          (∑ x : Active X x0, b x * (WZ.trans x.1 z - WZ.trans x0 z)) / Real.sqrt (WZ.trans x0 z)
      ‖w‖ = Real.sqrt (GForm WZ x0 b) := by
    intro b w
    rw [← hnorm_sq b, Real.sqrt_sq (norm_nonneg w)]
  have hadd : u + v = WithLp.toLp 2 (fun z =>
      if WZ.trans x0 z ≤ 0 then 0 else
        (∑ x : Active X x0, (b1 x + b2 x) * (WZ.trans x.1 z - WZ.trans x0 z)) /
          Real.sqrt (WZ.trans x0 z)) := by
    apply PiLp.ext; intro z
    change u z + v z = _
    simp only [u, v]
    split_ifs
    · simp
    · rw [← add_div, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun x _ => by ring
  have htri := norm_add_le u v
  rw [hadd] at htri
  have hu : ‖u‖ = Real.sqrt (GForm WZ x0 b1) := hnorm b1
  have hv : ‖v‖ = Real.sqrt (GForm WZ x0 b2) := hnorm b2
  have huv : ‖WithLp.toLp 2 (fun z =>
      if WZ.trans x0 z ≤ 0 then 0 else
        (∑ x : Active X x0, (b1 x + b2 x) * (WZ.trans x.1 z - WZ.trans x0 z)) /
          Real.sqrt (WZ.trans x0 z))‖ = Real.sqrt (GForm WZ x0 (fun x => b1 x + b2 x)) :=
    hnorm (fun x => b1 x + b2 x)
  linarith

end ProfileDefinitions

section Lemma2Regularity

variable {X Y Y1 Y2 Z : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [Fintype Y1] [Fintype Y2] [Fintype Z]

/-- Convexity of `KL(· ‖ Q)` on finite probability distributions. -/
theorem klNats_convex_left (P1 P2 Q : ProbDist Y)
    (h1 : AbsCont P1 Q) (h2 : AbsCont P2 Q)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    klNats (mixDist t ht0 ht1 P1 P2) Q ≤ (1 - t) * klNats P1 Q + t * klNats P2 Q := by
  rw [klNats_eq_sum, klNats_eq_sum, klNats_eq_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases hQy : Q.pmf y ≤ 0
  · have hQ0 : Q.pmf y = 0 := le_antisymm hQy (Q.nonneg y)
    have hP1 : P1.pmf y = 0 := h1 y hQ0
    have hP2 : P2.pmf y = 0 := h2 y hQ0
    simp [mixDist_pmf, hP1, hP2]
  · have hQpos : 0 < Q.pmf y := lt_of_not_ge hQy
    have hconv := Real.convexOn_mul_log
    have h1' := hconv.2 (Set.mem_Ici.mpr (div_nonneg (P1.nonneg y) hQpos.le))
      (Set.mem_Ici.mpr (div_nonneg (P2.nonneg y) hQpos.le)) (sub_nonneg.mpr ht1) ht0 (by ring)
    simp only [smul_eq_mul] at h1'
    have hcomb : (1 - t) * (P1.pmf y / Q.pmf y) + t * (P2.pmf y / Q.pmf y) =
        (mixDist t ht0 ht1 P1 P2).pmf y / Q.pmf y := by
      simp only [mixDist_pmf]; ring
    rw [hcomb] at h1'
    have hmul := mul_le_mul_of_nonneg_left h1' hQpos.le
    have hterm : ∀ (p : ℝ), 0 ≤ p →
        (if p ≤ 0 then (0 : ℝ) else p * Real.log (p / Q.pmf y)) =
          Q.pmf y * ((p / Q.pmf y) * Real.log (p / Q.pmf y)) := by
      intro p hp
      split_ifs with h
      · have hp0 : p = 0 := le_antisymm h hp
        simp [hp0]
      · field_simp [hQpos.ne']
    rw [hterm _ ((mixDist t ht0 ht1 P1 P2).nonneg y), hterm _ (P1.nonneg y), hterm _ (P2.nonneg y)]
    linarith

omit [DecidableEq X] in
/-- Convexity of `divFunc W x0` on `ProbDist X`. -/
theorem divFunc_convex (W : DMC X Y) (x0 : X)
    (hac : ∀ x, AbsCont (dmcRow W x) (dmcRow W x0))
    (p1 p2 : ProbDist X) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    divFunc W x0 (mixDist t ht0 ht1 p1 p2) ≤
      (1 - t) * divFunc W x0 p1 + t * divFunc W x0 p2 := by
  rw [divFunc, outDist_mix]
  exact klNats_convex_left _ _ _
    (absCont_outDist_of_rows W x0 hac p1) (absCont_outDist_of_rows W x0 hac p2) t ht0 ht1

/-- **Lemma 2, Part 1 (Monotonicity):** For fixed `r`, `t ↦ D_W((1-t)δ_0 + t r)/t` is nondecreasing on `[0, 1]`. -/
theorem lemma2_divRatio_mono (W : DMC X Y) (x0 : X)
    (hac : ∀ x, AbsCont (dmcRow W x) (dmcRow W x0))
    (r : ProbDist (Active X x0))
    {t1 t2 : ℝ} (ht1_0 : 0 ≤ t1) (ht1_1 : t1 ≤ 1)
    (ht2_0 : 0 ≤ t2) (ht2_1 : t2 ≤ 1) (hle : t1 ≤ t2) :
    divRatio W x0 t1 ht1_0 ht1_1 r ≤ divRatio W x0 t2 ht2_0 ht2_1 r := by
  by_cases h1 : t1 = 0
  · subst h1
    simp only [divRatio, ↓reduceIte]
    split_ifs with h2
    · exact le_rfl
    · exact div_nonneg (divFunc_nonneg W x0 hac _) ht2_0
  have ht1_pos : 0 < t1 := lt_of_le_of_ne ht1_0 (Ne.symm h1)
  have ht2_pos : 0 < t2 := ht1_pos.trans_le hle
  simp only [divRatio, h1, ht2_pos.ne', ↓reduceIte]
  set θ : ℝ := t1 / t2
  have hθ0 : 0 ≤ θ := div_nonneg ht1_0 ht2_pos.le
  have hθ1 : θ ≤ 1 := (div_le_one ht2_pos).mpr hle
  have hmix : activeMix x0 t1 ht1_0 ht1_1 r =
      mixDist θ hθ0 hθ1 (pointMass x0) (activeMix x0 t2 ht2_0 ht2_1 r) := by
    apply probDist_ext; intro x
    simp only [activeMix, mixDist_pmf, θ]
    field_simp [ht2_pos.ne']
    ring
  rw [hmix]
  have hconv := divFunc_convex W x0 hac (pointMass x0) (activeMix x0 t2 ht2_0 ht2_1 r) θ hθ0 hθ1
  rw [divFunc_pointMass_self W x0, mul_zero, zero_add] at hconv
  rw [div_le_div_iff₀ ht1_pos ht2_pos]
  have h1' : θ * t2 = t1 := div_mul_cancel₀ t1 ht2_pos.ne'
  have hmul := mul_le_mul_of_nonneg_right hconv ht2_pos.le
  have h2' : θ * divFunc W x0 (activeMix x0 t2 ht2_0 ht2_1 r) * t2 =
      divFunc W x0 (activeMix x0 t2 ht2_0 ht2_1 r) * (θ * t2) := by ring
  rw [h2', h1'] at hmul
  exact hmul

/-- Uniform `O(t)` upper bound on `divRatio` (gives uniform limit `0` as `t → 0⁺`). -/
theorem lemma2_divRatio_uniform_bound (W : DMC X Y) (x0 : X)
    (hac : ∀ x, AbsCont (dmcRow W x) (dmcRow W x0)) :
    ∃ M > 0, ∀ (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (r : ProbDist (Active X x0)),
      0 ≤ divRatio W x0 t ht0 ht1 r ∧ divRatio W x0 t ht0 ht1 r ≤ M * t := by
  let supp : Finset Y := Finset.univ.filter fun y => 0 < W.trans x0 y
  have hsupp_ne : supp.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hsum : ∑ y : Y, W.trans x0 y = 0 := by
      apply Finset.sum_eq_zero; intro y _
      have hy : y ∉ supp := hemp ▸ Finset.notMem_empty y
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hy
      exact le_antisymm hy (W.nonneg x0 y)
    linarith [W.sum_one x0]
  obtain ⟨y_min, hy_min_mem, hy_min_le⟩ := supp.exists_min_image (fun y => W.trans x0 y) hsupp_ne
  set m : ℝ := W.trans x0 y_min
  have hm_pos : 0 < m := (Finset.mem_filter.mp hy_min_mem).2
  refine ⟨(Fintype.card Y : ℝ) / m + 1, by positivity, fun t ht0 ht1 r => ?_⟩
  constructor
  · unfold divRatio
    split_ifs
    · exact le_rfl
    · exact div_nonneg (divFunc_nonneg W x0 hac _) ht0
  · unfold divRatio
    split_ifs with ht
    · subst ht; simp
    have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
    have hkl : divFunc W x0 (activeMix x0 t ht0 ht1 r) ≤
        t ^ 2 * chi2 (outDist W (embedActive x0 r)) (dmcRow W x0) := by
      rw [divFunc, activeMix, outDist_mix, outDist_pointMass]
      exact klNats_mix_le_sq_mul_chi2 _ _ (absCont_outDist_of_rows W x0 hac _) t ht0 ht1
    have hchi : chi2 (outDist W (embedActive x0 r)) (dmcRow W x0) ≤ (Fintype.card Y : ℝ) / m := by
      unfold chi2
      calc ∑ y : Y, (if (dmcRow W x0).pmf y ≤ 0 then 0 else
              ((outDist W (embedActive x0 r)).pmf y - (dmcRow W x0).pmf y) ^ 2 / (dmcRow W x0).pmf y)
          ≤ ∑ _y : Y, (1 / m) := by
            refine Finset.sum_le_sum fun y _ => ?_
            split_ifs with hy
            · positivity
            · have hy_pos : 0 < W.trans x0 y := lt_of_not_ge hy
              have hy_ge : m ≤ W.trans x0 y := hy_min_le y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_pos⟩)
              have hp1 : (outDist W (embedActive x0 r)).pmf y ≤ 1 := by
                have := Finset.single_le_sum (f := (outDist W (embedActive x0 r)).pmf)
                  (fun y' _ => (outDist W (embedActive x0 r)).nonneg y') (Finset.mem_univ y)
                linarith [(outDist W (embedActive x0 r)).sum_one]
              have hq1 : W.trans x0 y ≤ 1 := by
                have := Finset.single_le_sum (f := W.trans x0) (fun y' _ => W.nonneg x0 y') (Finset.mem_univ y)
                linarith [W.sum_one x0]
              have hdiff : ((outDist W (embedActive x0 r)).pmf y - W.trans x0 y) ^ 2 ≤ 1 := by
                have h0p := (outDist W (embedActive x0 r)).nonneg y
                nlinarith
              calc ((outDist W (embedActive x0 r)).pmf y - W.trans x0 y) ^ 2 / W.trans x0 y
                  ≤ 1 / W.trans x0 y := div_le_div_of_nonneg_right hdiff hy_pos.le
                _ ≤ 1 / m := one_div_le_one_div_of_le hm_pos hy_ge
        _ = (Fintype.card Y : ℝ) / m := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div]
    rw [div_le_iff₀ ht_pos]
    calc divFunc W x0 (activeMix x0 t ht0 ht1 r)
        ≤ t ^ 2 * chi2 (outDist W (embedActive x0 r)) (dmcRow W x0) := hkl
      _ ≤ t ^ 2 * ((Fintype.card Y : ℝ) / m) := mul_le_mul_of_nonneg_left hchi (sq_nonneg t)
      _ ≤ ((Fintype.card Y : ℝ) / m + 1) * t * t := by nlinarith

/-- For every profile `π`, `B_W(π) ≤ A_W(π)` (from convexity of `D_W` and `D_W(δ_0) = 0`). -/
theorem BFunc_le_AFunc (W : DMC X Y) (x0 : X)
    (hac : ∀ x, AbsCont (dmcRow W x) (dmcRow W x0)) (π : Profile X x0) :
    BFunc W x0 π ≤ AFunc W x0 π := by
  induction π with
  | nil => simp [BFunc_nil, AFunc_nil]
  | cons e tl ih =>
    have hB : BFunc W x0 (e :: tl) = e.w * divRatio W x0 e.t e.t_nonneg e.t_le_one e.r + BFunc W x0 tl := by
      simp [BFunc]
    have hA : AFunc W x0 (e :: tl) = e.w * (∑ x : Active X x0, e.r.pmf x * dFunc W x0 x.1) + AFunc W x0 tl := by
      unfold AFunc
      have hcons : ∀ x : Active X x0, bVec (e :: tl) x = e.w * e.r.pmf x + bVec tl x := fun x => by
        simp [bVec]
      simp_rw [hcons, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    rw [hB, hA]
    have hstep : divRatio W x0 e.t e.t_nonneg e.t_le_one e.r ≤
        ∑ x : Active X x0, e.r.pmf x * dFunc W x0 x.1 := by
      have h1 := lemma2_divRatio_mono W x0 hac e.r e.t_nonneg e.t_le_one (by norm_num) le_rfl e.t_le_one
      have h2 : divRatio W x0 1 (by norm_num) le_rfl e.r = divFunc W x0 (embedActive x0 e.r) := by
        simp only [divRatio, one_ne_zero, ↓reduceIte, div_one]
        congr 1
        apply probDist_ext; intro x
        simp [activeMix, mixDist_pmf]
      have h3 : divFunc W x0 (embedActive x0 e.r) ≤ ∑ x : Active X x0, e.r.pmf x * dFunc W x0 x.1 := by
        have hmi := miNats_eq_dot_sub_divFunc W x0 hac (embedActive x0 e.r)
        have hmi_nonneg := miNats_nonneg (W.joint (embedActive x0 e.r))
        have hdot : (∑ x : X, (embedActive x0 e.r).pmf x * dFunc W x0 x) =
            ∑ x : Active X x0, e.r.pmf x * dFunc W x0 x.1 := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ≠ x0)]
          have hz : (∑ x ∈ Finset.univ.filter (fun x => ¬ x ≠ x0),
              (embedActive x0 e.r).pmf x * dFunc W x0 x) = 0 := by
            apply Finset.sum_eq_zero; intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hx
            simp [embedActive, hx]
          rw [hz, add_zero]
          symm
          refine Finset.sum_bij (fun x _ => x.1)
            (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
            (fun x1 _ x2 _ h => Subtype.ext h)
            (fun x hx => ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
            (fun x _ => by simp [embedActive, x.2])
        linarith
      linarith
    have := mul_le_mul_of_nonneg_left hstep e.w_nonneg
    linarith

lemma BFunc_nonneg (W : DMC X Y) (x0 : X)
    (hac : ∀ x, AbsCont (dmcRow W x) (dmcRow W x0)) (π : Profile X x0) :
    0 ≤ BFunc W x0 π := by
  unfold BFunc
  exact List.sum_nonneg fun v hv => by
    rcases List.mem_map.mp hv with ⟨e, _, rfl⟩
    apply mul_nonneg e.w_nonneg
    unfold divRatio
    split_ifs
    · exact le_rfl
    · exact div_nonneg (divFunc_nonneg W x0 hac _) e.t_nonneg

end Lemma2Regularity

section ConicCaratheodory

/-- **Conic Carathéodory Theorem** in `Fin d → ℝ`: any nonnegative linear combination of a
    finite list of vectors can be rewritten as a nonnegative linear combination of a sublist
    of length at most `d`. -/
theorem conic_caratheodory {α : Type*} {d : ℕ} (v : α → (Fin d → ℝ)) :
    ∀ (l : List (ℝ × α)), (∀ p ∈ l, 0 ≤ p.1) →
      ∃ l' : List (ℝ × α), l'.length ≤ d ∧
        (∀ p ∈ l', 0 ≤ p.1) ∧
        (∀ p ∈ l', ∃ q ∈ l, p.2 = q.2) ∧
        (∀ j : Fin d, (l'.map fun p => p.1 * v p.2 j).sum = (l.map fun p => p.1 * v p.2 j).sum) := by
  intro l
  induction hlen : l.length using Nat.strong_induction_on generalizing l with
  | ind m ih =>
    intro hnonneg
    by_cases hle : l.length ≤ d
    · exact ⟨l, hle, hnonneg, fun p hp => ⟨p, hp, rfl⟩, fun _ => rfl⟩
    · have hgt : d < l.length := Nat.lt_of_not_le hle
      -- Map `Fin l.length` to `Fin d → ℝ`: linearly dependent since `d < l.length`.
      let f : Fin l.length → (Fin d → ℝ) := fun i => v (l[i]).2
      have hnot_indep : ¬ LinearIndependent ℝ f := by
        intro hind
        have hcard := hind.fintype_card_le_finrank
        rw [Fintype.card_fin, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul, Module.finrank_self, mul_one] at hcard
        omega
      rw [Fintype.linearIndependent_iff] at hnot_indep
      push Not at hnot_indep
      obtain ⟨c, hc_sum, i0, hi0⟩ := hnot_indep
      -- Ensure at least one `c i > 0` (flip sign if needed).
      have hpos_ex : ∃ c' : Fin l.length → ℝ,
          (∑ i, c' i • f i = 0) ∧ (∃ i, 0 < c' i) := by
        rcases lt_or_gt_of_ne hi0 with hlt | hgt'
        · refine ⟨fun i => -c i, ?_, i0, neg_pos.mpr hlt⟩
          simp only [neg_smul, Finset.sum_neg_distrib, hc_sum, neg_zero]
        · exact ⟨c, hc_sum, i0, hgt'⟩
      obtain ⟨c', hc'_sum, i_pos, hi_pos⟩ := hpos_ex
      let posIdx : Finset (Fin l.length) := Finset.univ.filter fun i => 0 < c' i
      have hpos_ne : posIdx.Nonempty := ⟨i_pos, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_pos⟩⟩
      obtain ⟨i_star, hi_star_mem, hi_star_min⟩ :=
        posIdx.exists_min_image (fun i => (l[i]).1 / c' i) hpos_ne
      have hc_star_pos : 0 < c' i_star := (Finset.mem_filter.mp hi_star_mem).2
      set θ : ℝ := (l[i_star]).1 / c' i_star
      have hw_nonneg : ∀ i : Fin l.length, 0 ≤ (l[i]).1 := fun i =>
        hnonneg (l[i]) (List.getElem_mem i.isLt)
      have hθ_nonneg : 0 ≤ θ := div_nonneg (hw_nonneg i_star) hc_star_pos.le
      -- New coefficients `w' i = w i - θ * c' i ≥ 0`, with `w' i_star = 0`.
      let w' : Fin l.length → ℝ := fun i => (l[i]).1 - θ * c' i
      have hw'_nonneg : ∀ i : Fin l.length, 0 ≤ w' i := by
        intro i
        by_cases hci : 0 < c' i
        · have hmin := hi_star_min i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩)
          have := (le_div_iff₀ hci).mp hmin
          dsimp only [w', θ] at *
          linarith
        · have hle0 : c' i ≤ 0 := not_lt.mp hci
          have := mul_nonpos_of_nonneg_of_nonpos hθ_nonneg hle0
          dsimp only [w']
          linarith [hw_nonneg i]
      have hw'_zero : w' i_star = 0 := by
        dsimp only [w', θ]
        rw [div_mul_cancel₀ _ hc_star_pos.ne', sub_self]
      -- Build the shorter list by omitting `i_star`.
      let indices : List (Fin l.length) := (List.finRange l.length).erase i_star
      let l1 : List (ℝ × α) := indices.map fun i => (w' i, (l[i]).2)
      have hl1_len : l1.length < m := by
        rw [List.length_map]
        have hmem : i_star ∈ List.finRange l.length := List.mem_finRange i_star
        rw [List.length_erase_of_mem hmem, List.length_finRange]
        omega
      have hl1_nonneg : ∀ p ∈ l1, 0 ≤ p.1 := by
        intro p hp
        rcases List.mem_map.mp hp with ⟨i, _, rfl⟩
        exact hw'_nonneg i
      have hl1_sub : ∀ p ∈ l1, ∃ q ∈ l, p.2 = q.2 := by
        intro p hp
        rcases List.mem_map.mp hp with ⟨i, _, rfl⟩
        exact ⟨l[i], List.getElem_mem i.isLt, rfl⟩
      have hl1_sum : ∀ j : Fin d,
          (l1.map fun p => p.1 * v p.2 j).sum = (l.map fun p => p.1 * v p.2 j).sum := by
        intro j
        have h1 : (l1.map fun p => p.1 * v p.2 j).sum =
            ∑ i : Fin l.length, w' i * f i j := by
          simp only [l1, List.map_map]
          have hfin : (∑ i : Fin l.length, w' i * f i j) =
              ((List.finRange l.length).map fun i => w' i * f i j).sum := by
            rw [Fin.sum_univ_def]
          rw [hfin]
          have hperm : (i_star :: indices).Perm (List.finRange l.length) :=
            (List.perm_cons_erase (List.mem_finRange i_star)).symm
          have hsum_perm := (hperm.map (fun i => w' i * f i j)).sum_eq
          rw [List.map_cons, List.sum_cons, hw'_zero, zero_mul, zero_add] at hsum_perm
          exact hsum_perm
        have h2 : (l.map fun p => p.1 * v p.2 j).sum =
            ∑ i : Fin l.length, (l[i]).1 * f i j := by
          rw [Fin.sum_univ_def]
          conv_lhs => rw [← List.ofFn_getElem (xs := l)]
          simp only [List.ofFn_eq_map, List.map_map]
          rfl
        rw [h1, h2]
        have hc'_j : (∑ i : Fin l.length, c' i * f i j) = 0 := by
          have := congr_fun hc'_sum j
          simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
        have hdiff : (∑ i : Fin l.length, w' i * f i j) =
            (∑ i : Fin l.length, (l[i]).1 * f i j) - θ * (∑ i : Fin l.length, c' i * f i j) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp only [w']; ring
        rw [hdiff, hc'_j, mul_zero, sub_zero]
      obtain ⟨l', hl'_len, hl'_nonneg, hl'_sub, hl'_sum⟩ := ih l1.length hl1_len l1 rfl hl1_nonneg
      refine ⟨l', hl'_len, hl'_nonneg, ?_, fun j => (hl'_sum j).trans (hl1_sum j)⟩
      intro p hp
      obtain ⟨q, hq1, hpq⟩ := hl'_sub p hp
      obtain ⟨r, hr, hqr⟩ := hl1_sub q hq1
      exact ⟨r, hr, hpq.trans hqr⟩

/-- **Lemma 2, Part 2 (Full 4-channel Carathéodory):** Every profile `π` can be replaced by `π'`
    with `π'.length ≤ |𝒳| + 2` preserving `(b, B_1, B_2, C)` exactly. -/
theorem lemma2_caratheodory_four {X Y1 Y2 Z : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y1] [Fintype Y2] [Fintype Z]
    (W1 : DMC X Y1) (W2 : DMC X Y2) (WZ : DMC X Z) (x0 : X) (π : Profile X x0) :
    ∃ π' : Profile X x0, π'.length ≤ Fintype.card X + 2 ∧
      bVec π' = bVec π ∧
      BFunc W1 x0 π' = BFunc W1 x0 π ∧
      BFunc W2 x0 π' = BFunc W2 x0 π ∧
      CFunc WZ x0 π' = CFunc WZ x0 π := by
  let eAct : Active X x0 ≃ Fin (Fintype.card (Active X x0)) := Fintype.equivFin (Active X x0)
  let m : ℕ := Fintype.card (Active X x0)
  have hm : m + 1 = Fintype.card X := by
    have h1 : Fintype.card {x : X // x ≠ x0} = Fintype.card X - Fintype.card {x : X // x = x0} :=
      Fintype.card_subtype_compl (fun x : X => x = x0)
    have h2 : Fintype.card {x : X // x = x0} = 1 := Fintype.card_unique
    have h3 : 1 ≤ Fintype.card X := Fintype.card_pos_iff.mpr ⟨x0⟩
    change Fintype.card {x : X // x ≠ x0} + 1 = Fintype.card X
    omega
  let d : ℕ := m + 3
  let vec : ProfileEntry X x0 → (Fin d → ℝ) := fun e j =>
    if h : j.1 < m then e.r.pmf (eAct.symm ⟨j.1, h⟩)
    else if j.1 = m then divRatio W1 x0 e.t e.t_nonneg e.t_le_one e.r
    else if j.1 = m + 1 then divRatio W2 x0 e.t e.t_nonneg e.t_le_one e.r
    else divRatio WZ x0 e.t e.t_nonneg e.t_le_one e.r
  let l : List (ℝ × ProfileEntry X x0) := π.map fun e => (e.w, e)
  have hl_nonneg : ∀ p ∈ l, 0 ≤ p.1 := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨e, _, rfl⟩
    exact e.w_nonneg
  obtain ⟨l', hl'_len, hl'_nonneg, _, hl'_sum⟩ := conic_caratheodory vec l hl_nonneg
  let π' : Profile X x0 := l'.attach.map fun ⟨p, hp⟩ =>
    { w := p.1
      w_nonneg := hl'_nonneg p hp
      t := p.2.t
      t_nonneg := p.2.t_nonneg
      t_le_one := p.2.t_le_one
      r := p.2.r }
  have hsum_eq : ∀ (g : ProfileEntry X x0 → ℝ),
      (∀ e1 e2 : ProfileEntry X x0, e1.t = e2.t → e1.r = e2.r → g e1 = g e2) →
      (π'.map fun e => e.w * g e).sum = (l'.map fun p => p.1 * g p.2).sum := by
    intro g hg
    have haux : ∀ (l0 : List (ℝ × ProfileEntry X x0)) (h0 : ∀ p ∈ l0, 0 ≤ p.1),
        ((l0.attach.map fun ⟨p, hp⟩ =>
            ({ w := p.1, w_nonneg := h0 p hp, t := p.2.t, t_nonneg := p.2.t_nonneg,
               t_le_one := p.2.t_le_one, r := p.2.r } : ProfileEntry X x0)).map
          fun e => e.w * g e).sum =
        (l0.map fun p => p.1 * g p.2).sum := by
      intro l0 h0
      induction l0 with
      | nil => simp
      | cons a tl ih =>
        simp only [List.attach_cons, List.map_cons, List.sum_cons]
        have hhead : g (ProfileEntry.mk a.1 (h0 a List.mem_cons_self) a.2.t a.2.t_nonneg a.2.t_le_one a.2.r) = g a.2 :=
          hg _ _ rfl rfl
        rw [hhead]
        congr 1
        have htl := ih (fun p hp => h0 p (List.mem_cons_of_mem _ hp))
        rw [← htl]
        congr 1
        simp only [List.map_map]
        rfl
    exact haux l' hl'_nonneg
  have hl_map : ∀ (g : ProfileEntry X x0 → ℝ),
      (l.map fun p => p.1 * g p.2).sum = (π.map fun e => e.w * g e).sum := by
    intro g; simp only [l, List.map_map]; rfl
  refine ⟨π', ?_, ?_, ?_, ?_, ?_⟩
  · simp only [π', List.length_map, List.length_attach]
    omega
  · funext x
    unfold bVec
    rw [hsum_eq (fun e => e.r.pmf x) (fun _ _ _ hr => by rw [hr])]
    have hj := hl'_sum ⟨(eAct x).1, Nat.lt_trans (eAct x).2 (by omega)⟩
    have hv : ∀ e : ProfileEntry X x0, vec e ⟨(eAct x).1, Nat.lt_trans (eAct x).2 (by omega)⟩ = e.r.pmf x := by
      intro e
      dsimp only [vec]
      rw [dif_pos (eAct x).2]
      simp
    simp_rw [hv] at hj
    exact hj.trans (hl_map (fun e => e.r.pmf x))
  · unfold BFunc
    rw [hsum_eq (fun e => divRatio W1 x0 e.t e.t_nonneg e.t_le_one e.r)
      (fun e1 e2 ht hr => by cases e1; cases e2; dsimp at ht hr; subst ht; subst hr; rfl)]
    have hj := hl'_sum ⟨m, by omega⟩
    have hv : ∀ e : ProfileEntry X x0, vec e ⟨m, by omega⟩ = divRatio W1 x0 e.t e.t_nonneg e.t_le_one e.r := by
      intro e; simp [vec]
    simp_rw [hv] at hj
    exact hj.trans (hl_map (fun e => divRatio W1 x0 e.t e.t_nonneg e.t_le_one e.r))
  · unfold BFunc
    rw [hsum_eq (fun e => divRatio W2 x0 e.t e.t_nonneg e.t_le_one e.r)
      (fun e1 e2 ht hr => by cases e1; cases e2; dsimp at ht hr; subst ht; subst hr; rfl)]
    have hj := hl'_sum ⟨m + 1, by omega⟩
    have hv : ∀ e : ProfileEntry X x0, vec e ⟨m + 1, by omega⟩ = divRatio W2 x0 e.t e.t_nonneg e.t_le_one e.r := by
      intro e; simp [vec]
    simp_rw [hv] at hj
    exact hj.trans (hl_map (fun e => divRatio W2 x0 e.t e.t_nonneg e.t_le_one e.r))
  · unfold CFunc BFunc
    rw [hsum_eq (fun e => divRatio WZ x0 e.t e.t_nonneg e.t_le_one e.r)
      (fun e1 e2 ht hr => by cases e1; cases e2; dsimp at ht hr; subst ht; subst hr; rfl)]
    have hj := hl'_sum ⟨m + 2, by omega⟩
    have hv : ∀ e : ProfileEntry X x0, vec e ⟨m + 2, by omega⟩ = divRatio WZ x0 e.t e.t_nonneg e.t_le_one e.r := by
      intro e
      have h1 : ¬ m + 2 < m := by omega
      have h2 : m + 2 ≠ m := by omega
      have h3 : m + 2 ≠ m + 1 := by omega
      simp [vec, h1, h2, h3]
    simp_rw [hv] at hj
    exact hj.trans (hl_map (fun e => divRatio WZ x0 e.t e.t_nonneg e.t_le_one e.r))

/-- **Lemma 2, Part 2 (3-channel Carathéodory):** Every profile `π` can be replaced by `π'`
    with `π'.length ≤ |𝒳| + 1` preserving `(b, B_2, C)` exactly. -/
theorem lemma2_caratheodory_three {X Y2 Z : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y2] [Fintype Z]
    (W2 : DMC X Y2) (WZ : DMC X Z) (x0 : X) (π : Profile X x0) :
    ∃ π' : Profile X x0, π'.length ≤ Fintype.card X + 1 ∧
      bVec π' = bVec π ∧
      BFunc W2 x0 π' = BFunc W2 x0 π ∧
      CFunc WZ x0 π' = CFunc WZ x0 π := by
  let eAct : Active X x0 ≃ Fin (Fintype.card (Active X x0)) := Fintype.equivFin (Active X x0)
  let m : ℕ := Fintype.card (Active X x0)
  have hm : m + 1 = Fintype.card X := by
    have h1 : Fintype.card {x : X // x ≠ x0} = Fintype.card X - Fintype.card {x : X // x = x0} :=
      Fintype.card_subtype_compl (fun x : X => x = x0)
    have h2 : Fintype.card {x : X // x = x0} = 1 := Fintype.card_unique
    have h3 : 1 ≤ Fintype.card X := Fintype.card_pos_iff.mpr ⟨x0⟩
    change Fintype.card {x : X // x ≠ x0} + 1 = Fintype.card X
    omega
  let d : ℕ := m + 2
  let vec : ProfileEntry X x0 → (Fin d → ℝ) := fun e j =>
    if h : j.1 < m then e.r.pmf (eAct.symm ⟨j.1, h⟩)
    else if j.1 = m then divRatio W2 x0 e.t e.t_nonneg e.t_le_one e.r
    else divRatio WZ x0 e.t e.t_nonneg e.t_le_one e.r
  let l : List (ℝ × ProfileEntry X x0) := π.map fun e => (e.w, e)
  have hl_nonneg : ∀ p ∈ l, 0 ≤ p.1 := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨e, _, rfl⟩
    exact e.w_nonneg
  obtain ⟨l', hl'_len, hl'_nonneg, _, hl'_sum⟩ := conic_caratheodory vec l hl_nonneg
  let π' : Profile X x0 := l'.attach.map fun ⟨p, hp⟩ =>
    { w := p.1
      w_nonneg := hl'_nonneg p hp
      t := p.2.t
      t_nonneg := p.2.t_nonneg
      t_le_one := p.2.t_le_one
      r := p.2.r }
  have hsum_eq : ∀ (g : ProfileEntry X x0 → ℝ),
      (∀ e1 e2 : ProfileEntry X x0, e1.t = e2.t → e1.r = e2.r → g e1 = g e2) →
      (π'.map fun e => e.w * g e).sum = (l'.map fun p => p.1 * g p.2).sum := by
    intro g hg
    have haux : ∀ (l0 : List (ℝ × ProfileEntry X x0)) (h0 : ∀ p ∈ l0, 0 ≤ p.1),
        ((l0.attach.map fun ⟨p, hp⟩ =>
            ({ w := p.1, w_nonneg := h0 p hp, t := p.2.t, t_nonneg := p.2.t_nonneg,
               t_le_one := p.2.t_le_one, r := p.2.r } : ProfileEntry X x0)).map
          fun e => e.w * g e).sum =
        (l0.map fun p => p.1 * g p.2).sum := by
      intro l0 h0
      induction l0 with
      | nil => simp
      | cons a tl ih =>
        simp only [List.attach_cons, List.map_cons, List.sum_cons]
        have hhead : g (ProfileEntry.mk a.1 (h0 a List.mem_cons_self) a.2.t a.2.t_nonneg a.2.t_le_one a.2.r) = g a.2 :=
          hg _ _ rfl rfl
        rw [hhead]
        congr 1
        have htl := ih (fun p hp => h0 p (List.mem_cons_of_mem _ hp))
        rw [← htl]
        congr 1
        simp only [List.map_map]
        rfl
    exact haux l' hl'_nonneg
  have hl_map : ∀ (g : ProfileEntry X x0 → ℝ),
      (l.map fun p => p.1 * g p.2).sum = (π.map fun e => e.w * g e).sum := by
    intro g; simp only [l, List.map_map]; rfl
  refine ⟨π', ?_, ?_, ?_, ?_⟩
  · simp only [π', List.length_map, List.length_attach]
    omega
  · funext x
    unfold bVec
    rw [hsum_eq (fun e => e.r.pmf x) (fun _ _ _ hr => by rw [hr])]
    have hj := hl'_sum ⟨(eAct x).1, Nat.lt_trans (eAct x).2 (by omega)⟩
    have hv : ∀ e : ProfileEntry X x0, vec e ⟨(eAct x).1, Nat.lt_trans (eAct x).2 (by omega)⟩ = e.r.pmf x := by
      intro e
      dsimp only [vec]
      rw [dif_pos (eAct x).2]
      simp
    simp_rw [hv] at hj
    exact hj.trans (hl_map (fun e => e.r.pmf x))
  · unfold BFunc
    rw [hsum_eq (fun e => divRatio W2 x0 e.t e.t_nonneg e.t_le_one e.r)
      (fun e1 e2 ht hr => by cases e1; cases e2; dsimp at ht hr; subst ht; subst hr; rfl)]
    have hj := hl'_sum ⟨m, by omega⟩
    have hv : ∀ e : ProfileEntry X x0, vec e ⟨m, by omega⟩ = divRatio W2 x0 e.t e.t_nonneg e.t_le_one e.r := by
      intro e; simp [vec]
    simp_rw [hv] at hj
    exact hj.trans (hl_map (fun e => divRatio W2 x0 e.t e.t_nonneg e.t_le_one e.r))
  · unfold CFunc BFunc
    rw [hsum_eq (fun e => divRatio WZ x0 e.t e.t_nonneg e.t_le_one e.r)
      (fun e1 e2 ht hr => by cases e1; cases e2; dsimp at ht hr; subst ht; subst hr; rfl)]
    have hj := hl'_sum ⟨m + 1, by omega⟩
    have hv : ∀ e : ProfileEntry X x0, vec e ⟨m + 1, by omega⟩ = divRatio WZ x0 e.t e.t_nonneg e.t_le_one e.r := by
      intro e
      have h1 : ¬ m + 1 < m := by omega
      simp [vec, h1]
    simp_rw [hv] at hj
    exact hj.trans (hl_map (fun e => divRatio WZ x0 e.t e.t_nonneg e.t_le_one e.r))

end ConicCaratheodory

section Lemma2CompactnessAndGeometry

variable {X Y Y1 Y2 Z : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [Fintype Y1] [Fintype Y2] [Fintype Z]

/-- Topological probability simplex `Δ(α) ⊆ (α → ℝ)`. -/
def Simplex (α : Type*) [Fintype α] : Set (α → ℝ) :=
  { r | (∀ a, 0 ≤ r a) ∧ ∑ a : α, r a = 1 }

lemma continuous_finset_sum' {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

lemma isCompact_simplex (α : Type*) [Fintype α] : IsCompact (Simplex α) := by
  have hsub : Simplex α ⊆ Set.pi Set.univ (fun _ : α => Set.Icc (0 : ℝ) 1) := by
    intro r ⟨h0, hsum⟩ a _
    refine ⟨h0 a, ?_⟩
    have hle := Finset.single_le_sum (f := r) (fun b _ => h0 b) (Finset.mem_univ a)
    linarith
  have hclosed : IsClosed (Simplex α) := by
    have h1 : IsClosed { r : α → ℝ | ∀ a, 0 ≤ r a } := by
      rw [show { r : α → ℝ | ∀ a, 0 ≤ r a } = ⋂ a : α, { r : α → ℝ | 0 ≤ r a } by ext; simp]
      exact isClosed_iInter fun a => isClosed_le continuous_const (continuous_apply a)
    have h2 : IsClosed { r : α → ℝ | ∑ a : α, r a = 1 } :=
      isClosed_eq (by fun_prop) continuous_const
    exact h1.inter h2
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub

/-- Convert a point in `Simplex α` to a `ProbDist α`. -/
def simplexToProbDist {α : Type*} [Fintype α] (r : Simplex α) : ProbDist α where
  pmf := r.1
  nonneg := r.2.1
  sum_one := r.2.2

/-- **Lemma 2, Part 1 (Continuity):** `(t, r) ↦ divRatio W x0 t r` is continuous on `[0, 1] × Δ(𝒳₊)`. -/
theorem lemma2_divRatio_continuous (W : DMC X Y) (x0 : X)
    (hac : ∀ x, AbsCont (dmcRow W x) (dmcRow W x0)) :
    Continuous (fun p : Set.Icc (0 : ℝ) 1 × Simplex (Active X x0) =>
      divRatio W x0 p.1.1 p.1.2.1 p.1.2.2 (simplexToProbDist p.2)) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨⟨t, ht0, ht1⟩, r⟩
  by_cases ht : t = 0
  · subst ht
    obtain ⟨M, hMpos, hM⟩ := lemma2_divRatio_uniform_bound W x0 hac
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have hmem : { q : Set.Icc (0 : ℝ) 1 × Simplex (Active X x0) | q.1.1 < ε / M } ∈
        𝓝 ((⟨0, ht0, ht1⟩, r) : Set.Icc (0 : ℝ) 1 × Simplex (Active X x0)) := by
      have hopen : IsOpen { q : Set.Icc (0 : ℝ) 1 × Simplex (Active X x0) | q.1.1 < ε / M } :=
        isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const
      refine hopen.mem_nhds ?_
      change (0 : ℝ) < ε / M
      exact div_pos hε hMpos
    filter_upwards [hmem] with q hq
    simp only [Real.dist_eq, show divRatio W x0 0 ht0 ht1 (simplexToProbDist r) = 0 from by simp [divRatio],
      sub_zero]
    have hb := hM q.1.1 q.1.2.1 q.1.2.2 (simplexToProbDist q.2)
    rw [abs_of_nonneg hb.1]
    have hlt : M * q.1.1 < ε := by
      have := (lt_div_iff₀' hMpos).mp hq
      linarith
    exact hb.2.trans_lt hlt
  · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
    have hnear : ∀ᶠ q : Set.Icc (0 : ℝ) 1 × Simplex (Active X x0) in
        𝓝 ((⟨t, ht0, ht1⟩, r) : Set.Icc (0 : ℝ) 1 × Simplex (Active X x0)),
        divRatio W x0 q.1.1 q.1.2.1 q.1.2.2 (simplexToProbDist q.2) =
          (∑ y : Y, if W.trans x0 y ≤ 0 then 0 else
            let py := (1 - q.1.1) * W.trans x0 y +
              q.1.1 * ∑ x : Active X x0, q.2.1 x * W.trans x.1 y
            W.trans x0 y * ((py / W.trans x0 y) * Real.log (py / W.trans x0 y))) / q.1.1 := by
      have hopen : IsOpen { q : Set.Icc (0 : ℝ) 1 × Simplex (Active X x0) | 0 < q.1.1 } :=
        isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst)
      filter_upwards [hopen.mem_nhds ht_pos] with q hq
      simp only [divRatio, hq.ne', ↓reduceIte]
      congr 1
      rw [divFunc, klNats_eq_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hpy : (outDist W (activeMix x0 q.1.1 q.1.2.1 q.1.2.2 (simplexToProbDist q.2))).pmf y =
          (1 - q.1.1) * W.trans x0 y + q.1.1 * ∑ x : Active X x0, q.2.1 x * W.trans x.1 y := by
        simp only [outDist_pmf, activeMix, mixDist_pmf, pointMass_pmf, add_mul,
          Finset.sum_add_distrib, mul_assoc]
        congr 1
        · rw [Finset.sum_eq_single x0]
          · simp
          · intro x _ hx; simp [hx]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [← Finset.mul_sum]
          congr 1
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ≠ x0)]
          have hz : (∑ x ∈ Finset.univ.filter (fun x => ¬ x ≠ x0),
              (embedActive x0 (simplexToProbDist q.2)).pmf x * W.trans x y) = 0 := by
            apply Finset.sum_eq_zero; intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hx
            simp [embedActive, hx]
          rw [hz, add_zero]
          symm
          refine Finset.sum_bij (fun x _ => x.1)
            (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
            (fun x1 _ x2 _ h => Subtype.ext h)
            (fun x hx => ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
            (fun x _ => by simp [embedActive, simplexToProbDist, x.2])
      by_cases hW0 : W.trans x0 y ≤ 0
      · have hW0z : W.trans x0 y = 0 := le_antisymm hW0 (W.nonneg x0 y)
        have hpmf0 : (outDist W (activeMix x0 q.1.1 q.1.2.1 q.1.2.2 (simplexToProbDist q.2))).pmf y = 0 :=
          absCont_outDist_of_rows W x0 hac _ y hW0z
        rw [hpmf0]
        simp [hW0]
      · have hW0p : 0 < W.trans x0 y := lt_of_not_ge hW0
        simp only [hW0, ↓reduceIte]
        rw [hpy]
        set py := (1 - q.1.1) * W.trans x0 y + q.1.1 * ∑ x : Active X x0, q.2.1 x * W.trans x.1 y
        have hpy_nn : 0 ≤ py := by
          rw [← hpy]; exact (outDist W _).nonneg y
        split_ifs with hle
        · have hpz : py = 0 := le_antisymm hle hpy_nn
          simp [hpz]
        · change py * Real.log (py / W.trans x0 y) = _
          field_simp [hW0p.ne']
    have hcont : ContinuousAt (fun q : Set.Icc (0 : ℝ) 1 × Simplex (Active X x0) =>
        (∑ y : Y, if W.trans x0 y ≤ 0 then 0 else
          let py := (1 - q.1.1) * W.trans x0 y +
            q.1.1 * ∑ x : Active X x0, q.2.1 x * W.trans x.1 y
          W.trans x0 y * ((py / W.trans x0 y) * Real.log (py / W.trans x0 y))) / q.1.1)
        (⟨t, ht0, ht1⟩, r) := by
      have hnum : Continuous (fun q : Set.Icc (0 : ℝ) 1 × Simplex (Active X x0) =>
          ∑ y : Y, if W.trans x0 y ≤ 0 then 0 else
            let py := (1 - q.1.1) * W.trans x0 y +
              q.1.1 * ∑ x : Active X x0, q.2.1 x * W.trans x.1 y
            W.trans x0 y * ((py / W.trans x0 y) * Real.log (py / W.trans x0 y))) := by
        refine continuous_finset_sum' Finset.univ fun y _ => ?_
        by_cases hW0 : W.trans x0 y ≤ 0
        · simp only [hW0, ↓reduceIte]; exact continuous_const
        · simp only [hW0, ↓reduceIte]
          apply Continuous.mul continuous_const
          have hpy_cont : Continuous (fun q : Set.Icc (0 : ℝ) 1 × Simplex (Active X x0) =>
              ((1 - q.1.1) * W.trans x0 y +
                q.1.1 * ∑ x : Active X x0, q.2.1 x * W.trans x.1 y) / W.trans x0 y) := by
            apply Continuous.div_const
            apply Continuous.add
            · exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_const
            · exact (continuous_subtype_val.comp continuous_fst).mul
                (continuous_finset_sum' Finset.univ fun x _ =>
                  ((continuous_apply x).comp (continuous_subtype_val.comp continuous_snd)).mul continuous_const)
          exact Real.continuous_mul_log.comp hpy_cont
      exact hnum.continuousAt.div (continuous_subtype_val.comp continuous_fst).continuousAt ht_pos.ne'
    exact hcont.congr (Filter.EventuallyEq.symm hnear)

/-- **Lemma 2, Part 3 (Coercivity):** Under non-redundancy, `∃ c_2 > 0` such that
    `G(b) ≥ c_2 (∑_x b_x)^2` for all `b ≥ 0`. -/
theorem lemma2_GForm_coercive (WZ : DMC X Z) (x0 : X)
    (hact : Nonempty (Active X x0))
    (hac : ∀ x, AbsCont (dmcRow WZ x) (dmcRow WZ x0))
    (hnon : (dmcRow WZ x0).pmf ∉ convexHull ℝ (Set.range fun x : Active X x0 => (dmcRow WZ x.1).pmf)) :
    ∃ c2 > 0, ∀ b : Active X x0 → ℝ, (∀ x, 0 ≤ b x) →
      c2 * (∑ x : Active X x0, b x) ^ 2 ≤ GForm WZ x0 b := by
  have hne : (Simplex (Active X x0)).Nonempty := by
    obtain ⟨x_star⟩ := hact
    refine ⟨fun x => if x = x_star then 1 else 0, fun x => by dsimp only; split_ifs <;> norm_num, by simp⟩
  have hcont : ContinuousOn (fun r : Active X x0 → ℝ => GForm WZ x0 r) (Simplex (Active X x0)) := by
    apply Continuous.continuousOn
    unfold GForm
    refine continuous_finset_sum' Finset.univ fun z _ => ?_
    by_cases hz : WZ.trans x0 z ≤ 0
    · simp only [hz, ↓reduceIte]; exact continuous_const
    · simp only [hz, ↓reduceIte]
      fun_prop
  obtain ⟨r0, hr0_mem, hr0_min⟩ := (isCompact_simplex (Active X x0)).exists_isMinOn hne hcont
  set c2 : ℝ := GForm WZ x0 r0
  have hc2_pos : 0 < c2 := by
    have hnn := GForm_nonneg WZ x0 r0
    refine lt_of_le_of_ne hnn (Ne.symm fun h0 => hnon ?_)
    -- If `GForm WZ x0 r0 = 0`, then `outDist WZ (embedActive x0 r0) = dmcRow WZ x0`.
    let rDist : ProbDist (Active X x0) := ⟨r0, hr0_mem.1, hr0_mem.2⟩
    have hchi0 : chi2 (outDist WZ (embedActive x0 rDist)) (dmcRow WZ x0) = 0 := by
      have heq : chi2 (outDist WZ (embedActive x0 rDist)) (dmcRow WZ x0) = GForm WZ x0 r0 := by
        unfold chi2 GForm
        refine Finset.sum_congr rfl fun z _ => ?_
        change (if WZ.trans x0 z ≤ 0 then 0 else
            ((outDist WZ (embedActive x0 rDist)).pmf z - WZ.trans x0 z) ^ 2 / WZ.trans x0 z) = _
        split_ifs
        · rfl
        · congr 2
          have h1 : (outDist WZ (embedActive x0 rDist)).pmf z = ∑ x : Active X x0, r0 x * WZ.trans x.1 z := by
            simp only [outDist_pmf]
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ≠ x0)]
            have hz : (∑ x ∈ Finset.univ.filter (fun x => ¬ x ≠ x0),
                (embedActive x0 rDist).pmf x * WZ.trans x z) = 0 := by
              apply Finset.sum_eq_zero; intro x hx
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hx
              simp [embedActive, hx]
            rw [hz, add_zero]
            symm
            refine Finset.sum_bij (fun x _ => x.1)
              (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
              (fun x1 _ x2 _ h => Subtype.ext h)
              (fun x hx => ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
              (fun x _ => by simp [embedActive, rDist, x.2])
          rw [h1]
          have hsum1 : (∑ x : Active X x0, r0 x * WZ.trans x0 z) = WZ.trans x0 z := by
            rw [← Finset.sum_mul, hr0_mem.2, one_mul]
          conv_lhs => rw [← hsum1]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun x _ => by ring
      rw [heq]; exact h0
    have hdist_eq : outDist WZ (embedActive x0 rDist) = dmcRow WZ x0 :=
      (chi2_eq_zero_iff _ _ (absCont_outDist_of_rows WZ x0 hac _)).mp hchi0
    rw [convexHull_range_eq_exists_affineCombination]
    refine ⟨Finset.univ, r0, fun x _ => hr0_mem.1 x, hr0_mem.2, ?_⟩
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hr0_mem.2]
    funext z
    have hpmf := congrArg (fun P : ProbDist Z => P.pmf z) hdist_eq
    have h1 : (outDist WZ (embedActive x0 rDist)).pmf z = ∑ x : Active X x0, r0 x * WZ.trans x.1 z := by
      simp only [outDist_pmf]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ≠ x0)]
      have hz : (∑ x ∈ Finset.univ.filter (fun x => ¬ x ≠ x0),
          (embedActive x0 rDist).pmf x * WZ.trans x z) = 0 := by
        apply Finset.sum_eq_zero; intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hx
        simp [embedActive, hx]
      rw [hz, add_zero]
      symm
      refine Finset.sum_bij (fun x _ => x.1)
        (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
        (fun x1 _ x2 _ h => Subtype.ext h)
        (fun x hx => ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
        (fun x _ => by simp [embedActive, rDist, x.2])
    rw [h1] at hpmf
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dmcRow] using hpmf
  refine ⟨c2, hc2_pos, fun b hb => ?_⟩
  set S : ℝ := ∑ x : Active X x0, b x
  by_cases hS : S = 0
  · rw [hS]; simp [GForm_nonneg]
  have hS_pos : 0 < S := lt_of_le_of_ne (Finset.sum_nonneg fun x _ => hb x) (Ne.symm hS)
  let r : Active X x0 → ℝ := fun x => b x / S
  have hr_mem : r ∈ Simplex (Active X x0) := by
    refine ⟨fun x => div_nonneg (hb x) hS_pos.le, ?_⟩
    simp only [r, ← Finset.sum_div]
    exact div_self hS_pos.ne'
  have hb_eq : b = fun x => S * r x := by
    funext x; simp [r, mul_div_cancel₀ _ hS_pos.ne']
  rw [hb_eq, GForm_smul]
  have hmin : c2 ≤ GForm WZ x0 r := hr0_min hr_mem
  have := mul_le_mul_of_nonneg_left hmin (sq_nonneg S)
  linarith

/-- **Lemma 2, Part 3 (Convexity of `Rstar`):** `ℛ*(k)` is convex for every `k ≥ 0`. -/
theorem lemma2_Rstar_convex (W1 : DMC X Y1) (W2 : DMC X Y2) (WZ : DMC X Z) (x0 : X) (k : ℝ) :
    Convex ℝ (Rstar W1 W2 WZ x0 k) := by
  rintro ⟨x1, y1⟩ ⟨hx1, hy1, π1, hG1, hC1, hL1_1, hL2_1⟩
    ⟨x2, y2⟩ ⟨hx2, hy2, π2, hG2, hC2, hL1_2, hL2_2⟩ a b ha hb hab
  refine ⟨add_nonneg (mul_nonneg ha hx1) (mul_nonneg hb hx2),
    add_nonneg (mul_nonneg ha hy1) (mul_nonneg hb hy2),
    scaleProfile a ha π1 ++ scaleProfile b hb π2, ?_, ?_, ?_, ?_⟩
  · have htri := sqrt_GForm_add_le WZ x0 (bVec (scaleProfile a ha π1)) (bVec (scaleProfile b hb π2))
    rw [bVec_append]
    rw [bVec_scale, bVec_scale, GForm_smul, GForm_smul,
      Real.sqrt_mul (sq_nonneg a), Real.sqrt_mul (sq_nonneg b),
      Real.sqrt_sq ha, Real.sqrt_sq hb] at htri
    rw [bVec_scale, bVec_scale]
    have hs1 : Real.sqrt (GForm WZ x0 (bVec π1)) ≤ Real.sqrt 2 := Real.sqrt_le_sqrt hG1
    have hs2 : Real.sqrt (GForm WZ x0 (bVec π2)) ≤ Real.sqrt 2 := Real.sqrt_le_sqrt hG2
    have hsum : Real.sqrt (GForm WZ x0 (fun x => a * bVec π1 x + b * bVec π2 x)) ≤
        Real.sqrt 2 := by
      have h1 := mul_le_mul_of_nonneg_left hs1 ha
      have h2 := mul_le_mul_of_nonneg_left hs2 hb
      have h3 : a * Real.sqrt 2 + b * Real.sqrt 2 = Real.sqrt 2 := by rw [← add_mul, hab, one_mul]
      linarith
    have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hsum
    rw [Real.mul_self_sqrt (GForm_nonneg _ _ _), Real.mul_self_sqrt (by norm_num)] at hsq
    exact hsq
  · simp only [BFunc_append, BFunc_scale, CFunc] at hC1 hC2 ⊢
    have h1 := mul_le_mul_of_nonneg_left hC1 ha
    have h2 := mul_le_mul_of_nonneg_left hC2 hb
    have hk : a * k + b * k = k := by rw [← add_mul, hab, one_mul]
    linarith
  · simp only [AFunc_append, AFunc_scale, BFunc_append, BFunc_scale, Prod.smul_fst, smul_eq_mul, Prod.fst_add]
    nlinarith
  · simp only [BFunc_append, BFunc_scale, Prod.smul_snd, smul_eq_mul, Prod.snd_add]
    nlinarith

/-- **Lemma 2, Part 3 (Convexity of `Rdet`):** `ℛ_sup^det(k)` is convex for every `k ≥ 0`. -/
theorem lemma2_Rdet_convex (W1 : DMC X Y1) (W2 : DMC X Y2) (WZ : DMC X Z) (x0 : X) (k : ℝ) :
    Convex ℝ (Rdet W1 W2 WZ x0 k) := by
  rintro ⟨x1, y1⟩ ⟨hx1, hy1, π1, hG1, hC1, hE1, hL1_1, hL2_1⟩
    ⟨x2, y2⟩ ⟨hx2, hy2, π2, hG2, hC2, hE2, hL1_2, hL2_2⟩ a b ha hb hab
  refine ⟨add_nonneg (mul_nonneg ha hx1) (mul_nonneg hb hx2),
    add_nonneg (mul_nonneg ha hy1) (mul_nonneg hb hy2),
    scaleProfile a ha π1 ++ scaleProfile b hb π2, ?_, ?_, ?_, ?_, ?_⟩
  · have htri := sqrt_GForm_add_le WZ x0 (bVec (scaleProfile a ha π1)) (bVec (scaleProfile b hb π2))
    rw [bVec_append]
    rw [bVec_scale, bVec_scale, GForm_smul, GForm_smul,
      Real.sqrt_mul (sq_nonneg a), Real.sqrt_mul (sq_nonneg b),
      Real.sqrt_sq ha, Real.sqrt_sq hb] at htri
    rw [bVec_scale, bVec_scale]
    have hs1 : Real.sqrt (GForm WZ x0 (bVec π1)) ≤ Real.sqrt 2 := Real.sqrt_le_sqrt hG1
    have hs2 : Real.sqrt (GForm WZ x0 (bVec π2)) ≤ Real.sqrt 2 := Real.sqrt_le_sqrt hG2
    have hsum : Real.sqrt (GForm WZ x0 (fun x => a * bVec π1 x + b * bVec π2 x)) ≤
        Real.sqrt 2 := by
      have h1 := mul_le_mul_of_nonneg_left hs1 ha
      have h2 := mul_le_mul_of_nonneg_left hs2 hb
      have h3 : a * Real.sqrt 2 + b * Real.sqrt 2 = Real.sqrt 2 := by rw [← add_mul, hab, one_mul]
      linarith
    have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hsum
    rw [Real.mul_self_sqrt (GForm_nonneg _ _ _), Real.mul_self_sqrt (by norm_num)] at hsq
    exact hsq
  · simp only [BFunc_append, BFunc_scale, CFunc] at hC1 hC2 ⊢
    have h1 := mul_le_mul_of_nonneg_left hC1 ha
    have h2 := mul_le_mul_of_nonneg_left hC2 hb
    have hk : a * k + b * k = k := by rw [← add_mul, hab, one_mul]
    linarith
  · simp only [AFunc_append, AFunc_scale, BFunc_append, BFunc_scale, EFunc_append, EFunc_scale]
    have h1 := mul_le_mul_of_nonneg_left hE1 ha
    have h2 := mul_le_mul_of_nonneg_left hE2 hb
    have hk : a * k + b * k = k := by rw [← add_mul, hab, one_mul]
    linarith
  · simp only [AFunc_append, AFunc_scale, BFunc_append, BFunc_scale, Prod.smul_fst, smul_eq_mul, Prod.fst_add]
    nlinarith
  · simp only [BFunc_append, BFunc_scale, Prod.smul_snd, smul_eq_mul, Prod.snd_add]; nlinarith

/-- **Lemma 2, Part 3 (Downward closure):** Both `ℛ*(k)` and `ℛ_sup^det(k)` are downward-closed on `ℝ_{≥ 0}^2`. -/
theorem lemma2_Rstar_downwardClosed (W1 : DMC X Y1) (W2 : DMC X Y2) (WZ : DMC X Z) (x0 : X) (k : ℝ)
    {p q : ℝ × ℝ} (hp : p ∈ Rstar W1 W2 WZ x0 k) (hq1 : 0 ≤ q.1) (hq2 : 0 ≤ q.2)
    (h1 : q.1 ≤ p.1) (h2 : q.2 ≤ p.2) :
    q ∈ Rstar W1 W2 WZ x0 k := by
  rcases hp with ⟨_, _, π, hG, hC, hL1, hL2⟩
  exact ⟨hq1, hq2, π, hG, hC, h1.trans hL1, h2.trans hL2⟩

theorem lemma2_Rdet_downwardClosed (W1 : DMC X Y1) (W2 : DMC X Y2) (WZ : DMC X Z) (x0 : X) (k : ℝ)
    {p q : ℝ × ℝ} (hp : p ∈ Rdet W1 W2 WZ x0 k) (hq1 : 0 ≤ q.1) (hq2 : 0 ≤ q.2)
    (h1 : q.1 ≤ p.1) (h2 : q.2 ≤ p.2) :
    q ∈ Rdet W1 W2 WZ x0 k := by
  rcases hp with ⟨_, _, π, hG, hC, hE, hL1, hL2⟩
  exact ⟨hq1, hq2, π, hG, hC, hE, h1.trans hL1, h2.trans hL2⟩

/-- Helper: build a profile from a fixed-size `Fin K` tuple of `(w, t, r)` parameters. -/
abbrev ProfileParam (X : Type*) [Fintype X] [DecidableEq X] (x0 : X) (K : ℕ) (Wmax : ℝ) :=
  (Fin K → Set.Icc (0 : ℝ) Wmax) × (Fin K → Set.Icc (0 : ℝ) 1) × (Fin K → Simplex (Active X x0))

def tupleToProfile {x0 : X} {K : ℕ} {Wmax : ℝ} (param : ProfileParam X x0 K Wmax) :
    Profile X x0 :=
  (List.finRange K).map fun i =>
    { w := (param.1 i).1
      w_nonneg := (param.1 i).2.1
      t := (param.2.1 i).1
      t_nonneg := (param.2.1 i).2.1
      t_le_one := (param.2.1 i).2.2
      r := simplexToProbDist (param.2.2 i) }

lemma continuous_bVec_tuple {x0 : X} {K : ℕ} {Wmax : ℝ} (x : Active X x0) :
    Continuous (fun param : ProfileParam X x0 K Wmax => bVec (tupleToProfile param) x) := by
  have heq : (fun param : ProfileParam X x0 K Wmax => bVec (tupleToProfile param) x) =
      fun param => ∑ i : Fin K, (param.1 i).1 * (param.2.2 i).1 x := by
    funext param
    simp only [bVec, tupleToProfile, List.map_map, Fin.sum_univ_def]
    rfl
  rw [heq]
  exact continuous_finset_sum' Finset.univ fun i _ =>
    (continuous_subtype_val.comp ((continuous_apply i).comp continuous_fst)).mul
      ((continuous_apply x).comp (continuous_subtype_val.comp
        ((continuous_apply i).comp (continuous_snd.comp continuous_snd))))

lemma continuous_BFunc_tuple (W : DMC X Y) (x0 : X)
    (hac : ∀ x, AbsCont (dmcRow W x) (dmcRow W x0)) {K : ℕ} {Wmax : ℝ} :
    Continuous (fun param : ProfileParam X x0 K Wmax => BFunc W x0 (tupleToProfile param)) := by
  have heq : (fun param : ProfileParam X x0 K Wmax => BFunc W x0 (tupleToProfile param)) =
      fun param => ∑ i : Fin K, (param.1 i).1 *
        divRatio W x0 (param.2.1 i).1 (param.2.1 i).2.1 (param.2.1 i).2.2 (simplexToProbDist (param.2.2 i)) := by
    funext param
    simp only [BFunc, tupleToProfile, List.map_map, Fin.sum_univ_def]
    rfl
  rw [heq]
  refine continuous_finset_sum' Finset.univ fun i _ => ?_
  have h1 : Continuous (fun param : ProfileParam X x0 K Wmax => (param.1 i).1) :=
    continuous_subtype_val.comp ((continuous_apply i).comp continuous_fst)
  have h2 : Continuous (fun param : ProfileParam X x0 K Wmax =>
      (param.2.1 i, param.2.2 i)) :=
    ((continuous_apply i).comp (continuous_fst.comp continuous_snd)).prodMk
      ((continuous_apply i).comp (continuous_snd.comp continuous_snd))
  exact h1.mul ((lemma2_divRatio_continuous W x0 hac).comp h2)

lemma continuous_GForm_tuple (WZ : DMC X Z) (x0 : X) {K : ℕ} {Wmax : ℝ} :
    Continuous (fun param : ProfileParam X x0 K Wmax => GForm WZ x0 (bVec (tupleToProfile param))) := by
  unfold GForm
  refine continuous_finset_sum' Finset.univ fun z _ => ?_
  by_cases hz : WZ.trans x0 z ≤ 0
  · simp only [hz, ↓reduceIte]; exact continuous_const
  · simp only [hz, ↓reduceIte]
    exact ((continuous_finset_sum' Finset.univ fun x _ => (continuous_bVec_tuple x).mul continuous_const).pow 2).div_const _

lemma continuous_AFunc_tuple (W1 : DMC X Y1) (x0 : X) {K : ℕ} {Wmax : ℝ} :
    Continuous (fun param : ProfileParam X x0 K Wmax => AFunc W1 x0 (tupleToProfile param)) :=
  continuous_finset_sum' Finset.univ fun x _ => (continuous_bVec_tuple x).mul continuous_const

lemma continuous_EFunc_tuple (WZ : DMC X Z) (x0 : X) {K : ℕ} {Wmax : ℝ} :
    Continuous (fun param : ProfileParam X x0 K Wmax => EFunc WZ x0 (tupleToProfile param)) :=
  continuous_finset_sum' Finset.univ fun x _ => (continuous_bVec_tuple x).mul continuous_const

/-- Helper: pad any profile of length `≤ K` with total weight `≤ Wmax` into a `Fin K` tuple. -/
lemma exists_tuple_of_profile {x0 : X} (hact : Nonempty (Active X x0))
    {K : ℕ} {Wmax : ℝ} (hWmax : 0 ≤ Wmax) (π : Profile X x0)
    (hlen : π.length ≤ K) (hsum : (π.map fun e => e.w).sum ≤ Wmax) :
    ∃ param : ProfileParam X x0 K Wmax,
      bVec (tupleToProfile param) = bVec π ∧
      (∀ (g : ProfileEntry X x0 → ℝ),
        (∀ e1 e2 : ProfileEntry X x0, e1.t = e2.t → e1.r = e2.r → g e1 = g e2) →
        ((tupleToProfile param).map fun e => e.w * g e).sum = (π.map fun e => e.w * g e).sum) := by
  obtain ⟨x_star⟩ := hact
  let rDef : Simplex (Active X x0) :=
    ⟨fun x => if x = x_star then 1 else 0, fun x => by dsimp only; split_ifs <;> norm_num, by simp⟩
  have he_le : ∀ (i : Fin K) (hi : i.1 < π.length), (π[i.1]'hi).w ≤ Wmax := by
    intro i hi
    have hmem : (π[i.1]'hi).w ∈ π.map (fun e => e.w) :=
      List.mem_map.mpr ⟨π[i.1]'hi, List.getElem_mem hi, rfl⟩
    have hnn : ∀ v ∈ π.map (fun e => e.w), 0 ≤ v := fun v hv => by
      rcases List.mem_map.mp hv with ⟨e, _, rfl⟩; exact e.w_nonneg
    have hsingle : ∀ (l : List ℝ) (a : ℝ), a ∈ l → (∀ v ∈ l, 0 ≤ v) → a ≤ l.sum := by
      intro l a ha h0
      induction l with
      | nil => cases ha
      | cons hd tl ih =>
        simp only [List.sum_cons]
        rcases List.mem_cons.mp ha with rfl | hmem'
        · linarith [List.sum_nonneg fun v hv => h0 v (List.mem_cons_of_mem _ hv)]
        · linarith [ih hmem' (fun v hv => h0 v (List.mem_cons_of_mem _ hv)), h0 hd (List.mem_cons_self ..)]
    exact (hsingle _ _ hmem hnn).trans hsum
  let wFun : Fin K → Set.Icc (0 : ℝ) Wmax := fun i =>
    if hi : i.1 < π.length then ⟨(π[i.1]'hi).w, (π[i.1]'hi).w_nonneg, he_le i hi⟩
    else ⟨0, le_rfl, hWmax⟩
  let tFun : Fin K → Set.Icc (0 : ℝ) 1 := fun i =>
    if hi : i.1 < π.length then ⟨(π[i.1]'hi).t, (π[i.1]'hi).t_nonneg, (π[i.1]'hi).t_le_one⟩
    else ⟨0, le_rfl, by norm_num⟩
  let rFun : Fin K → Simplex (Active X x0) := fun i =>
    if hi : i.1 < π.length then ⟨(π[i.1]'hi).r.pmf, (π[i.1]'hi).r.nonneg, (π[i.1]'hi).r.sum_one⟩
    else rDef
  refine ⟨(wFun, tFun, rFun), ?_, ?_⟩
  · funext x
    have h1 : bVec (tupleToProfile (wFun, tFun, rFun)) x =
        ∑ i : Fin K, (wFun i).1 * (rFun i).1 x := by
      simp only [bVec, tupleToProfile, List.map_map, Fin.sum_univ_def]
      rfl
    rw [h1]
    have h2 : (∑ i : Fin K, (wFun i).1 * (rFun i).1 x) =
        ∑ i : Fin π.length, (π[i]).w * (π[i]).r.pmf x := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin K => i.1 < π.length)]
      have hz : (∑ i ∈ Finset.univ.filter (fun i : Fin K => ¬ i.1 < π.length),
          (wFun i).1 * (rFun i).1 x) = 0 := by
        apply Finset.sum_eq_zero; intro i hi
        have hnot : ¬ i.1 < π.length := (Finset.mem_filter.mp hi).2
        simp [wFun, hnot]
      rw [hz, add_zero]
      symm
      refine Finset.sum_bij (fun i _ => ⟨i.1, Nat.lt_of_lt_of_le i.2 hlen⟩)
        (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
        (fun i1 _ i2 _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun i hi => ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun i _ => by simp [wFun, rFun, i.2])
    rw [h2, Fin.sum_univ_def]
    unfold bVec
    conv_rhs => rw [← List.ofFn_getElem (xs := π)]
    simp only [List.ofFn_eq_map, List.map_map]
    rfl
  · intro g hg
    let mkEntry : Fin K → ProfileEntry X x0 := fun i =>
      { w := (wFun i).1, w_nonneg := (wFun i).2.1,
        t := (tFun i).1, t_nonneg := (tFun i).2.1, t_le_one := (tFun i).2.2,
        r := simplexToProbDist (rFun i) }
    have h1 : ((tupleToProfile (wFun, tFun, rFun)).map fun e => e.w * g e).sum =
        ∑ i : Fin K, (wFun i).1 * g (mkEntry i) := by
      simp only [tupleToProfile, List.map_map, Fin.sum_univ_def]
      rfl
    rw [h1]
    have h2 : (∑ i : Fin K, (wFun i).1 * g (mkEntry i)) =
        ∑ i : Fin π.length, (π[i]).w * g (π[i]) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin K => i.1 < π.length)]
      have hz : (∑ i ∈ Finset.univ.filter (fun i : Fin K => ¬ i.1 < π.length),
          (wFun i).1 * g (mkEntry i)) = 0 := by
        apply Finset.sum_eq_zero; intro i hi
        have hnot : ¬ i.1 < π.length := (Finset.mem_filter.mp hi).2
        simp [wFun, hnot]
      rw [hz, add_zero]
      symm
      refine Finset.sum_bij (fun i _ => ⟨i.1, Nat.lt_of_lt_of_le i.2 hlen⟩)
        (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
        (fun i1 _ i2 _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun i hi => ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun i _ => by
          have hr : (mkEntry ⟨i.1, Nat.lt_of_lt_of_le i.2 hlen⟩).r = (π[i]).r := by
            apply probDist_ext; intro x; simp [mkEntry, simplexToProbDist, rFun, i.2]
          have ht : (mkEntry ⟨i.1, Nat.lt_of_lt_of_le i.2 hlen⟩).t = (π[i]).t := by
            simp [mkEntry, tFun, i.2]
          have hw : (wFun ⟨i.1, Nat.lt_of_lt_of_le i.2 hlen⟩).1 = (π[i]).w := by
            simp [wFun, i.2]
          rw [hw, hg _ (π[i]) ht hr])
    rw [h2, Fin.sum_univ_def]
    conv_rhs => rw [← List.ofFn_getElem (xs := π)]
    simp only [List.ofFn_eq_map, List.map_map]
    rfl

/-- **Lemma 2, Part 3 (Compactness of `Rstar`):** Under Definition 1, `ℛ*(k)` is compact. -/
theorem lemma2_Rstar_compact (W1 : DMC X Y1) (W2 : DMC X Y2) (WZ : DMC X Z) (x0 : X)
    (hsa : StandingAssumptions W1 W2 WZ x0) (k : ℝ) :
    IsCompact (Rstar W1 W2 WZ x0 k) := by
  obtain ⟨c2, hc2_pos, hc2⟩ := lemma2_GForm_coercive WZ x0 hsa.active_nonempty hsa.warden_absCont hsa.warden_nonRedundant
  generalize hWmax_def : Real.sqrt (2 / c2) = Wmax
  have hWmax_nn : 0 ≤ Wmax := hWmax_def ▸ Real.sqrt_nonneg _
  generalize hK_def : Fintype.card X + 2 = K
  letI : CompactSpace (Simplex (Active X x0)) := isCompact_iff_compactSpace.mp (isCompact_simplex _)
  let fA : ProfileParam X x0 K Wmax → ℝ := fun p => AFunc W1 x0 (tupleToProfile p) - BFunc W1 x0 (tupleToProfile p)
  let fB : ProfileParam X x0 K Wmax → ℝ := fun p => BFunc W2 x0 (tupleToProfile p)
  have hfA_cont : Continuous fA :=
    (continuous_AFunc_tuple W1 x0).sub (continuous_BFunc_tuple W1 x0 hsa.user1_absCont)
  have hfB_cont : Continuous fB := continuous_BFunc_tuple W2 x0 hsa.user2_absCont
  let S : Set (ProfileParam X x0 K Wmax × Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :=
    { q | GForm WZ x0 (bVec (tupleToProfile q.1)) ≤ 2 ∧
          BFunc W2 x0 (tupleToProfile q.1) + k ≥ CFunc WZ x0 (tupleToProfile q.1) }
  have hS_closed : IsClosed S := by
    have h1 : IsClosed { q : ProfileParam X x0 K Wmax × Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 |
        GForm WZ x0 (bVec (tupleToProfile q.1)) ≤ 2 } :=
      isClosed_le ((continuous_GForm_tuple WZ x0).comp continuous_fst) continuous_const
    have h2 : IsClosed { q : ProfileParam X x0 K Wmax × Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 |
        CFunc WZ x0 (tupleToProfile q.1) ≤ BFunc W2 x0 (tupleToProfile q.1) + k } :=
      isClosed_le ((continuous_BFunc_tuple WZ x0 hsa.warden_absCont).comp continuous_fst)
        (((continuous_BFunc_tuple W2 x0 hsa.user2_absCont).comp continuous_fst).add continuous_const)
    exact h1.inter h2
  have hS_compact : IsCompact S := hS_closed.isCompact
  let Φ : ProfileParam X x0 K Wmax × Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 → ℝ × ℝ :=
    fun q => (q.2.1.1 * fA q.1, q.2.2.1 * fB q.1)
  have hΦ_cont : Continuous Φ :=
    ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).mul (hfA_cont.comp continuous_fst)).prodMk
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).mul (hfB_cont.comp continuous_fst))
  have hEq : Rstar W1 W2 WZ x0 k = Φ '' S := by
    ext ⟨L1, L2⟩
    constructor
    · rintro ⟨hL1_0, hL2_0, π, hG, hC, hL1, hL2⟩
      obtain ⟨π', hlen, hb, hB1, hB2, hC'⟩ := lemma2_caratheodory_four W1 W2 WZ x0 π
      rw [hK_def] at hlen
      have hsum_le : (π'.map fun e => e.w).sum ≤ Wmax := by
        rw [← bVec_sum, hb, ← hWmax_def]
        have h1 := hc2 (bVec π) (bVec_nonneg π)
        have hsq : (∑ x : Active X x0, bVec π x) ^ 2 ≤ 2 / c2 := by
          rw [le_div_iff₀ hc2_pos]; linarith
        calc ∑ x : Active X x0, bVec π x
            = Real.sqrt ((∑ x : Active X x0, bVec π x) ^ 2) :=
              (Real.sqrt_sq (Finset.sum_nonneg fun x _ => bVec_nonneg π x)).symm
          _ ≤ Real.sqrt (2 / c2) := Real.sqrt_le_sqrt hsq
      obtain ⟨param, hpb, hpB⟩ :=
        exists_tuple_of_profile (K := K) (Wmax := Wmax) hsa.active_nonempty hWmax_nn π' hlen hsum_le
      have hA_eq : AFunc W1 x0 (tupleToProfile param) = AFunc W1 x0 π := by
        simp only [AFunc, hpb, hb]
      have hB1_eq : BFunc W1 x0 (tupleToProfile param) = BFunc W1 x0 π :=
        (hpB (fun e => divRatio W1 x0 e.t e.t_nonneg e.t_le_one e.r)
          (fun e1 e2 ht hr => by cases e1; cases e2; dsimp at ht hr; subst ht; subst hr; rfl)).trans hB1
      have hB2_eq : BFunc W2 x0 (tupleToProfile param) = BFunc W2 x0 π :=
        (hpB (fun e => divRatio W2 x0 e.t e.t_nonneg e.t_le_one e.r)
          (fun e1 e2 ht hr => by cases e1; cases e2; dsimp at ht hr; subst ht; subst hr; rfl)).trans hB2
      have hC_eq : CFunc WZ x0 (tupleToProfile param) = CFunc WZ x0 π :=
        (hpB (fun e => divRatio WZ x0 e.t e.t_nonneg e.t_le_one e.r)
          (fun e1 e2 ht hr => by cases e1; cases e2; dsimp at ht hr; subst ht; subst hr; rfl)).trans hC'
      let α1 : ℝ := if fA param = 0 then 0 else L1 / fA param
      let α2 : ℝ := if fB param = 0 then 0 else L2 / fB param
      have hfA_nn : 0 ≤ fA param := by
        dsimp only [fA]; rw [hA_eq, hB1_eq]; linarith [BFunc_le_AFunc W1 x0 hsa.user1_absCont π]
      have hfB_nn : 0 ≤ fB param := by
        dsimp only [fB]; rw [hB2_eq]; exact BFunc_nonneg W2 x0 hsa.user2_absCont π
      have hα1 : α1 ∈ Set.Icc (0 : ℝ) 1 := by
        dsimp only [α1]
        split_ifs with h0
        · exact ⟨le_rfl, by norm_num⟩
        · have hpos : 0 < fA param := lt_of_le_of_ne hfA_nn (Ne.symm h0)
          exact ⟨div_nonneg hL1_0 hpos.le, (div_le_one hpos).mpr (by dsimp only [fA]; rw [hA_eq, hB1_eq]; exact hL1)⟩
      have hα2 : α2 ∈ Set.Icc (0 : ℝ) 1 := by
        dsimp only [α2]
        split_ifs with h0
        · exact ⟨le_rfl, by norm_num⟩
        · have hpos : 0 < fB param := lt_of_le_of_ne hfB_nn (Ne.symm h0)
          exact ⟨div_nonneg hL2_0 hpos.le, (div_le_one hpos).mpr (by dsimp only [fB]; rw [hB2_eq]; exact hL2)⟩
      refine ⟨(param, ⟨α1, hα1⟩, ⟨α2, hα2⟩), ⟨by rw [hpb, hb]; exact hG, by rw [hB2_eq, hC_eq]; exact hC⟩, ?_⟩
      ext
      · change α1 * fA param = L1
        dsimp only [α1]
        split_ifs with h0
        · dsimp only [fA] at h0; rw [hA_eq, hB1_eq] at h0; linarith
        · exact div_mul_cancel₀ L1 h0
      · change α2 * fB param = L2
        dsimp only [α2]
        split_ifs with h0
        · dsimp only [fB] at h0; rw [hB2_eq] at h0; linarith
        · exact div_mul_cancel₀ L2 h0
    · rintro ⟨⟨param, ⟨α1, hα1_0, hα1_1⟩, ⟨α2, hα2_0, hα2_1⟩⟩, ⟨hG, hC⟩, hEqPair⟩
      have h1 : α1 * fA param = L1 := congrArg Prod.fst hEqPair
      have h2 : α2 * fB param = L2 := congrArg Prod.snd hEqPair
      have hfA_nn : 0 ≤ fA param := sub_nonneg.mpr (BFunc_le_AFunc W1 x0 hsa.user1_absCont _)
      have hfB_nn : 0 ≤ fB param := BFunc_nonneg W2 x0 hsa.user2_absCont _
      refine ⟨by rw [← h1]; exact mul_nonneg hα1_0 hfA_nn,
        by rw [← h2]; exact mul_nonneg hα2_0 hfB_nn,
        tupleToProfile param, hG, hC, ?_, ?_⟩
      · rw [← h1]; nlinarith
      · rw [← h2]; nlinarith
  rw [hEq]
  exact hS_compact.image hΦ_cont

/-- **Lemma 2, Part 3 (Compactness of `Rdet`):** Under Definition 1, `ℛ_sup^det(k)` is compact. -/
theorem lemma2_Rdet_compact (W1 : DMC X Y1) (W2 : DMC X Y2) (WZ : DMC X Z) (x0 : X)
    (hsa : StandingAssumptions W1 W2 WZ x0) (k : ℝ) :
    IsCompact (Rdet W1 W2 WZ x0 k) := by
  obtain ⟨c2, hc2_pos, hc2⟩ := lemma2_GForm_coercive WZ x0 hsa.active_nonempty hsa.warden_absCont hsa.warden_nonRedundant
  generalize hWmax_def : Real.sqrt (2 / c2) = Wmax
  have hWmax_nn : 0 ≤ Wmax := hWmax_def ▸ Real.sqrt_nonneg _
  generalize hK_def : Fintype.card X + 2 = K
  letI : CompactSpace (Simplex (Active X x0)) := isCompact_iff_compactSpace.mp (isCompact_simplex _)
  let fA : ProfileParam X x0 K Wmax → ℝ := fun p => AFunc W1 x0 (tupleToProfile p) - BFunc W1 x0 (tupleToProfile p)
  let fB : ProfileParam X x0 K Wmax → ℝ := fun p => BFunc W2 x0 (tupleToProfile p)
  have hfA_cont : Continuous fA :=
    (continuous_AFunc_tuple W1 x0).sub (continuous_BFunc_tuple W1 x0 hsa.user1_absCont)
  have hfB_cont : Continuous fB := continuous_BFunc_tuple W2 x0 hsa.user2_absCont
  let S : Set (ProfileParam X x0 K Wmax × Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :=
    { q | GForm WZ x0 (bVec (tupleToProfile q.1)) ≤ 2 ∧
          BFunc W2 x0 (tupleToProfile q.1) + k ≥ CFunc WZ x0 (tupleToProfile q.1) ∧
          AFunc W1 x0 (tupleToProfile q.1) - BFunc W1 x0 (tupleToProfile q.1) +
            BFunc W2 x0 (tupleToProfile q.1) + k ≥ EFunc WZ x0 (tupleToProfile q.1) }
  have hS_closed : IsClosed S := by
    have h1 : IsClosed { q : ProfileParam X x0 K Wmax × Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 |
        GForm WZ x0 (bVec (tupleToProfile q.1)) ≤ 2 } :=
      isClosed_le ((continuous_GForm_tuple WZ x0).comp continuous_fst) continuous_const
    have h2 : IsClosed { q : ProfileParam X x0 K Wmax × Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 |
        CFunc WZ x0 (tupleToProfile q.1) ≤ BFunc W2 x0 (tupleToProfile q.1) + k } :=
      isClosed_le ((continuous_BFunc_tuple WZ x0 hsa.warden_absCont).comp continuous_fst)
        (((continuous_BFunc_tuple W2 x0 hsa.user2_absCont).comp continuous_fst).add continuous_const)
    have h3 : IsClosed { q : ProfileParam X x0 K Wmax × Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 |
        EFunc WZ x0 (tupleToProfile q.1) ≤
          AFunc W1 x0 (tupleToProfile q.1) - BFunc W1 x0 (tupleToProfile q.1) +
            BFunc W2 x0 (tupleToProfile q.1) + k } :=
      isClosed_le ((continuous_EFunc_tuple WZ x0).comp continuous_fst)
        (((hfA_cont.comp continuous_fst).add (hfB_cont.comp continuous_fst)).add continuous_const)
    exact h1.inter (h2.inter h3)
  have hS_compact : IsCompact S := hS_closed.isCompact
  let Φ : ProfileParam X x0 K Wmax × Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 → ℝ × ℝ :=
    fun q => (q.2.1.1 * fA q.1, q.2.2.1 * fB q.1)
  have hΦ_cont : Continuous Φ :=
    ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).mul (hfA_cont.comp continuous_fst)).prodMk
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).mul (hfB_cont.comp continuous_fst))
  have hEq : Rdet W1 W2 WZ x0 k = Φ '' S := by
    ext ⟨L1, L2⟩
    constructor
    · rintro ⟨hL1_0, hL2_0, π, hG, hC, hE, hL1, hL2⟩
      obtain ⟨π', hlen, hb, hB1, hB2, hC'⟩ := lemma2_caratheodory_four W1 W2 WZ x0 π
      rw [hK_def] at hlen
      have hsum_le : (π'.map fun e => e.w).sum ≤ Wmax := by
        rw [← bVec_sum, hb, ← hWmax_def]
        have h1 := hc2 (bVec π) (bVec_nonneg π)
        have hsq : (∑ x : Active X x0, bVec π x) ^ 2 ≤ 2 / c2 := by
          rw [le_div_iff₀ hc2_pos]; linarith
        calc ∑ x : Active X x0, bVec π x
            = Real.sqrt ((∑ x : Active X x0, bVec π x) ^ 2) :=
              (Real.sqrt_sq (Finset.sum_nonneg fun x _ => bVec_nonneg π x)).symm
          _ ≤ Real.sqrt (2 / c2) := Real.sqrt_le_sqrt hsq
      obtain ⟨param, hpb, hpB⟩ :=
        exists_tuple_of_profile (K := K) (Wmax := Wmax) hsa.active_nonempty hWmax_nn π' hlen hsum_le
      have hA_eq : AFunc W1 x0 (tupleToProfile param) = AFunc W1 x0 π := by simp only [AFunc, hpb, hb]
      have hE_eq : EFunc WZ x0 (tupleToProfile param) = EFunc WZ x0 π := by simp only [EFunc, hpb, hb]
      have hB1_eq : BFunc W1 x0 (tupleToProfile param) = BFunc W1 x0 π :=
        (hpB (fun e => divRatio W1 x0 e.t e.t_nonneg e.t_le_one e.r)
          (fun e1 e2 ht hr => by cases e1; cases e2; dsimp at ht hr; subst ht; subst hr; rfl)).trans hB1
      have hB2_eq : BFunc W2 x0 (tupleToProfile param) = BFunc W2 x0 π :=
        (hpB (fun e => divRatio W2 x0 e.t e.t_nonneg e.t_le_one e.r)
          (fun e1 e2 ht hr => by cases e1; cases e2; dsimp at ht hr; subst ht; subst hr; rfl)).trans hB2
      have hC_eq : CFunc WZ x0 (tupleToProfile param) = CFunc WZ x0 π :=
        (hpB (fun e => divRatio WZ x0 e.t e.t_nonneg e.t_le_one e.r)
          (fun e1 e2 ht hr => by cases e1; cases e2; dsimp at ht hr; subst ht; subst hr; rfl)).trans hC'
      let α1 : ℝ := if fA param = 0 then 0 else L1 / fA param
      let α2 : ℝ := if fB param = 0 then 0 else L2 / fB param
      have hfA_nn : 0 ≤ fA param := by
        dsimp only [fA]; rw [hA_eq, hB1_eq]; linarith [BFunc_le_AFunc W1 x0 hsa.user1_absCont π]
      have hfB_nn : 0 ≤ fB param := by
        dsimp only [fB]; rw [hB2_eq]; exact BFunc_nonneg W2 x0 hsa.user2_absCont π
      have hα1 : α1 ∈ Set.Icc (0 : ℝ) 1 := by
        dsimp only [α1]
        split_ifs with h0
        · exact ⟨le_rfl, by norm_num⟩
        · have hpos : 0 < fA param := lt_of_le_of_ne hfA_nn (Ne.symm h0)
          exact ⟨div_nonneg hL1_0 hpos.le, (div_le_one hpos).mpr (by dsimp only [fA]; rw [hA_eq, hB1_eq]; exact hL1)⟩
      have hα2 : α2 ∈ Set.Icc (0 : ℝ) 1 := by
        dsimp only [α2]
        split_ifs with h0
        · exact ⟨le_rfl, by norm_num⟩
        · have hpos : 0 < fB param := lt_of_le_of_ne hfB_nn (Ne.symm h0)
          exact ⟨div_nonneg hL2_0 hpos.le, (div_le_one hpos).mpr (by dsimp only [fB]; rw [hB2_eq]; exact hL2)⟩
      refine ⟨(param, ⟨α1, hα1⟩, ⟨α2, hα2⟩),
        ⟨by rw [hpb, hb]; exact hG, by rw [hB2_eq, hC_eq]; exact hC,
         by rw [hA_eq, hB1_eq, hB2_eq, hE_eq]; exact hE⟩, ?_⟩
      ext
      · change α1 * fA param = L1
        dsimp only [α1]
        split_ifs with h0
        · dsimp only [fA] at h0; rw [hA_eq, hB1_eq] at h0; linarith
        · exact div_mul_cancel₀ L1 h0
      · change α2 * fB param = L2
        dsimp only [α2]
        split_ifs with h0
        · dsimp only [fB] at h0; rw [hB2_eq] at h0; linarith
        · exact div_mul_cancel₀ L2 h0
    · rintro ⟨⟨param, ⟨α1, hα1_0, hα1_1⟩, ⟨α2, hα2_0, hα2_1⟩⟩, ⟨hG, hC, hE⟩, hEqPair⟩
      have h1 : α1 * fA param = L1 := congrArg Prod.fst hEqPair
      have h2 : α2 * fB param = L2 := congrArg Prod.snd hEqPair
      have hfA_nn : 0 ≤ fA param := sub_nonneg.mpr (BFunc_le_AFunc W1 x0 hsa.user1_absCont _)
      have hfB_nn : 0 ≤ fB param := BFunc_nonneg W2 x0 hsa.user2_absCont _
      refine ⟨by rw [← h1]; exact mul_nonneg hα1_0 hfA_nn,
        by rw [← h2]; exact mul_nonneg hα2_0 hfB_nn,
        tupleToProfile param, hG, hC, hE, ?_, ?_⟩
      · rw [← h1]; nlinarith
      · rw [← h2]; nlinarith
  rw [hEq]
  exact hS_compact.image hΦ_cont

/-- Helper: partial zero-t thinning of a profile `π` by fraction `θ ∈ [0, 1]`. -/
def thinProfile {x0 : X} (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (π : Profile X x0) : Profile X x0 :=
  scaleProfile θ hθ0 π ++ (scaleProfile (1 - θ) (sub_nonneg.mpr hθ1) π).map ProfileEntry.toZeroT

lemma bVec_thinProfile {x0 : X} (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (π : Profile X x0) :
    bVec (thinProfile θ hθ0 hθ1 π) = bVec π := by
  funext x
  simp only [thinProfile, bVec_append, bVec_scale]
  have hzero : bVec ((scaleProfile (1 - θ) (sub_nonneg.mpr hθ1) π).map ProfileEntry.toZeroT) x =
      (1 - θ) * bVec π x := by
    have hmap : ∀ π0 : Profile X x0, bVec (π0.map ProfileEntry.toZeroT) x = bVec π0 x := by
      intro π0
      induction π0 with
      | nil => simp [bVec]
      | cons e tl ih => simp [bVec, ProfileEntry.toZeroT] at ih ⊢; linarith
    rw [hmap, bVec_scale]
  rw [hzero]; ring

lemma BFunc_thinProfile (W : DMC X Y) (x0 : X) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (π : Profile X x0) :
    BFunc W x0 (thinProfile θ hθ0 hθ1 π) = θ * BFunc W x0 π := by
  simp only [thinProfile, BFunc_append, BFunc_scale]
  have hz : BFunc W x0 ((scaleProfile (1 - θ) (sub_nonneg.mpr hθ1) π).map ProfileEntry.toZeroT) = 0 := by
    have hzero_list : ∀ π0 : Profile X x0, BFunc W x0 (π0.map ProfileEntry.toZeroT) = 0 := by
      intro π0
      induction π0 with
      | nil => simp [BFunc]
      | cons e tl ih =>
        rw [List.map_cons]
        change (ProfileEntry.toZeroT e).w * divRatio W x0 0 le_rfl (by norm_num) e.r +
          BFunc W x0 (tl.map ProfileEntry.toZeroT) = 0
        rw [ih, add_zero]
        simp [divRatio]
    exact hzero_list _
  rw [hz, add_zero]

lemma BFunc_le_of_divFunc_le (W1 : DMC X Y1) (W2 : DMC X Y2) (x0 : X)
    (hle : ∀ p : ProbDist X, divFunc W2 x0 p ≤ divFunc W1 x0 p) (π : Profile X x0) :
    BFunc W2 x0 π ≤ BFunc W1 x0 π := by
  induction π with
  | nil => simp [BFunc_nil]
  | cons e tl ih =>
    simp only [BFunc, List.map_cons, List.sum_cons] at ih ⊢
    have hstep : divRatio W2 x0 e.t e.t_nonneg e.t_le_one e.r ≤
        divRatio W1 x0 e.t e.t_nonneg e.t_le_one e.r := by
      unfold divRatio
      split_ifs
      · exact le_rfl
      · exact div_le_div_of_nonneg_right (hle _) e.t_nonneg
    nlinarith [e.w_nonneg]

/-- **Lemma 2, Part 4 (Rate-transfer closure for `Rdet`):** Whenever `D_1 ≥ D_2` pointwise,
    `ℛ_sup^det(k)` is rate-transfer-closed for `k ≥ 0`. -/
theorem lemma2_Rdet_rateTransferClosed (W1 : DMC X Y1) (W2 : DMC X Y2) (WZ : DMC X Z) (x0 : X)
    (hle : ∀ p : ProbDist X, divFunc W2 x0 p ≤ divFunc W1 x0 p)
    {k : ℝ} (hk : 0 ≤ k) {L1 L2 Δ : ℝ}
    (hmem : (L1, L2) ∈ Rdet W1 W2 WZ x0 k) (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ L2) :
    (L1 + Δ, L2 - Δ) ∈ Rdet W1 W2 WZ x0 k := by
  rcases hmem with ⟨hL1_0, hL2_0, π, hG, hC, hE, hL1, hL2⟩
  by_cases hB2 : BFunc W2 x0 π = 0
  · have hL2z : L2 = 0 := by linarith
    have hΔz : Δ = 0 := by linarith
    rw [hΔz, add_zero, sub_zero]
    exact ⟨hL1_0, hL2_0, π, hG, hC, hE, hL1, hL2⟩
  have hB2_pos : 0 < BFunc W2 x0 π := lt_of_le_of_ne (by linarith) (Ne.symm hB2)
  set θ : ℝ := (L2 - Δ) / BFunc W2 x0 π
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hB2_pos.le
  have hθ1 : θ ≤ 1 := (div_le_one hB2_pos).mpr (by linarith)
  let π' := thinProfile θ hθ0 hθ1 π
  have hb' : bVec π' = bVec π := bVec_thinProfile θ hθ0 hθ1 π
  have hA' : AFunc W1 x0 π' = AFunc W1 x0 π := by simp only [AFunc, hb']
  have hE' : EFunc WZ x0 π' = EFunc WZ x0 π := by simp only [EFunc, hb']
  have hB1' : BFunc W1 x0 π' = θ * BFunc W1 x0 π := BFunc_thinProfile W1 x0 θ hθ0 hθ1 π
  have hB2' : BFunc W2 x0 π' = L2 - Δ := by
    rw [BFunc_thinProfile W2 x0 θ hθ0 hθ1 π]
    exact div_mul_cancel₀ _ hB2_pos.ne'
  have hC' : CFunc WZ x0 π' = θ * CFunc WZ x0 π := BFunc_thinProfile WZ x0 θ hθ0 hθ1 π
  have hB1_ge_B2 : BFunc W2 x0 π ≤ BFunc W1 x0 π := BFunc_le_of_divFunc_le W1 W2 x0 hle π
  refine ⟨by linarith, by linarith, π', by rw [hb']; exact hG, ?_, ?_, ?_, by rw [hB2']⟩
  · rw [hC', BFunc_thinProfile W2 x0 θ hθ0 hθ1 π]
    nlinarith
  · rw [hA', hE', hB1', BFunc_thinProfile W2 x0 θ hθ0 hθ1 π]
    nlinarith
  · rw [hA', hB1']
    have hθB2 : θ * BFunc W2 x0 π = L2 - Δ := div_mul_cancel₀ _ hB2_pos.ne'
    nlinarith

/-- **Lemma 2, Part 4 (Rate-transfer closure for `Rstar`):** Whenever `D_1 ≥ D_2` pointwise,
    `ℛ*(k)` is rate-transfer-closed for `k ≥ 0`. -/
theorem lemma2_Rstar_rateTransferClosed (W1 : DMC X Y1) (W2 : DMC X Y2) (WZ : DMC X Z) (x0 : X)
    (hle : ∀ p : ProbDist X, divFunc W2 x0 p ≤ divFunc W1 x0 p)
    {k : ℝ} (hk : 0 ≤ k) {L1 L2 Δ : ℝ}
    (hmem : (L1, L2) ∈ Rstar W1 W2 WZ x0 k) (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ L2) :
    (L1 + Δ, L2 - Δ) ∈ Rstar W1 W2 WZ x0 k := by
  rcases hmem with ⟨hL1_0, hL2_0, π, hG, hC, hL1, hL2⟩
  by_cases hB2 : BFunc W2 x0 π = 0
  · have hL2z : L2 = 0 := by linarith
    have hΔz : Δ = 0 := by linarith
    rw [hΔz, add_zero, sub_zero]
    exact ⟨hL1_0, hL2_0, π, hG, hC, hL1, hL2⟩
  have hB2_pos : 0 < BFunc W2 x0 π := lt_of_le_of_ne (by linarith) (Ne.symm hB2)
  set θ : ℝ := (L2 - Δ) / BFunc W2 x0 π
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hB2_pos.le
  have hθ1 : θ ≤ 1 := (div_le_one hB2_pos).mpr (by linarith)
  let π' := thinProfile θ hθ0 hθ1 π
  have hb' : bVec π' = bVec π := bVec_thinProfile θ hθ0 hθ1 π
  have hA' : AFunc W1 x0 π' = AFunc W1 x0 π := by simp only [AFunc, hb']
  have hB1' : BFunc W1 x0 π' = θ * BFunc W1 x0 π := BFunc_thinProfile W1 x0 θ hθ0 hθ1 π
  have hB2' : BFunc W2 x0 π' = L2 - Δ := by
    rw [BFunc_thinProfile W2 x0 θ hθ0 hθ1 π]
    exact div_mul_cancel₀ _ hB2_pos.ne'
  have hC' : CFunc WZ x0 π' = θ * CFunc WZ x0 π := BFunc_thinProfile WZ x0 θ hθ0 hθ1 π
  have hB1_ge_B2 : BFunc W2 x0 π ≤ BFunc W1 x0 π := BFunc_le_of_divFunc_le W1 W2 x0 hle π
  refine ⟨by linarith, by linarith, π', by rw [hb']; exact hG, ?_, ?_, by rw [hB2']⟩
  · rw [hC', BFunc_thinProfile W2 x0 θ hθ0 hθ1 π]
    nlinarith
  · rw [hA', hB1']
    have hθB2 : θ * BFunc W2 x0 π = L2 - Δ := div_mul_cancel₀ _ hB2_pos.ne'
    nlinarith

end Lemma2CompactnessAndGeometry

end InfoTheory.PaperProofs.CovertBroadcastSquareRootRegion
