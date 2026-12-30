import InfoTheory.Problems.PartiallyAsynchronousMac
import InfoTheory.Bridge.CoverThomas
import InfoTheory.Bridge.NetworkIT
import InfoTheory.Bridge.ContinuityAndShearer
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Core Definitions for the Partially Asynchronous DM-MAC

Faithful Lean 4 definitions matching Sections II–VI of the manuscript:
- Nonempty sender subsets `SubsetId` (`{1}`, `{2}`, `{1,2}`) and rate/weight functionals `macF_S`
- Conditional-dependence parameter `Δ(W) = sup_{p,q} I(X₁; X₂ | Y)`
- Synchronous (`cSync`) and totally asynchronous (`cAsync`) capacity regions
- Multi-letter short-block experiment `shortBlockJoint`, `shortJ_S`, `shortF_S`, `multiLetterRegion`
- Infinite-window (informed multi-block) achievability `IsPartAsyncMacInfAchievable`
- Continuum phase profiles on `𝕋 = ℝ/ℤ` (identified with `[0, 1)`) and functional `U(W, α, w₁, w₂)`
- Noiseless `K`-ary collision MAC `W_K`, band-overlap functional `V_α`, and extremal constant `c*(α)`
- Noiseless binary XOR MAC `W_⊕` and product-law ray capacity `C_ray^{prod}`
-/

open scoped BigOperators
open MeasureTheory
open InfoTheory
open InfoTheory.Bridge (macPentagon)
open InfoTheory.Problems.PartiallyAsynchronousMac

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

/-! ### Nonempty Subsets of `{1, 2}` and Single-Letter MAC Functionals -/

/-- Nonempty subsets `∅ ≠ S ⊆ {1, 2}`. -/
inductive SubsetId : Type
  | s1   -- {1}
  | s2   -- {2}
  | s12  -- {1, 2}
  deriving DecidableEq

instance : Nonempty SubsetId := ⟨.s1⟩

instance : Fintype SubsetId where
  elems := {.s1, .s2, .s12}
  complete := fun x => by cases x <;> simp

/-- `R(S) = ∑_{i ∈ S} R_i`. -/
def rateSum (S : SubsetId) (R₁ R₂ : ℝ) : ℝ :=
  match S with
  | .s1 => R₁
  | .s2 => R₂
  | .s12 => R₁ + R₂

/-- `w(S) = ∑_{i ∈ S} w_i`. -/
def weightSum (S : SubsetId) (w₁ w₂ : ℝ) : ℝ := rateSum S w₁ w₂

/-- Cardinality `|S|`. -/
def subsetCard (S : SubsetId) : ℕ :=
  match S with
  | .s1 => 1
  | .s2 => 1
  | .s12 => 2

/-- Single-letter MAC mutual information `f_S(p, q) = I(X_S; Y | X_{S^c})` (eq. (3)). -/
noncomputable def macF_S {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : MACChannel X₁ X₂ Y) (S : SubsetId) (p : ProbDist X₁) (q : ProbDist X₂) : ℝ :=
  let J : ProbDist ((X₁ × X₂) × Y) := W.joint (p.prod q)
  match S with
  | .s1 => condMutualInfo (J.map (fun t => (t.1.1, t.2, t.1.2)))
  | .s2 => condMutualInfo (J.map (fun t => (t.1.2, t.2, t.1.1)))
  | .s12 => mutualInfo J

/-- Conditional mutual information `I(X₁; X₂ | Y)` under product input `p × q`. -/
noncomputable def macCondDep {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : MACChannel X₁ X₂ Y) (p : ProbDist X₁) (q : ProbDist X₂) : ℝ :=
  let J : ProbDist ((X₁ × X₂) × Y) := W.joint (p.prod q)
  condMutualInfo (J.map (fun t => (t.1.1, t.1.2, t.2)))

/-- Conditional-dependence parameter `Δ(W) = sup_{p, q} I(X₁; X₂ | Y)` (eq. (4)). -/
noncomputable def condDepParam {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : MACChannel X₁ X₂ Y) : ℝ :=
  sSup { r : ℝ | ∃ (p : ProbDist X₁) (q : ProbDist X₂), r = macCondDep W p q }

/-- Totally asynchronous MAC capacity region `C_async(W) = ⋃_{p, q} R(p × q)` (eq. (2)). -/
def cAsync {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : MACChannel X₁ X₂ Y) : Set (ℝ × ℝ) :=
  ⋃ (p : ProbDist X₁) (q : ProbDist X₂), macPentagon W p q

/-- Synchronous MAC capacity region `C_sync(W) = conv(C_async(W))` (eq. (1)). -/
def cSync {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : MACChannel X₁ X₂ Y) : Set (ℝ × ℝ) :=
  convexHull ℝ (cAsync W)

/-- Asynchronous ray capacity `C_ray^{async}(W, w₁, w₂)`. -/
noncomputable def cAsyncRay {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : MACChannel X₁ X₂ Y) (w₁ w₂ : ℝ) : ℝ :=
  sSup { R : ℝ | 0 ≤ R ∧ (w₁ * R, w₂ * R) ∈ cAsync W }

/-! ### Multi-Letter Short-Block Experiment (Section III) -/

/-- Three-fold i.i.d. product distribution `P^{⊗ 3}` on `α × α × α`. -/
def tripleProd {α : Type*} [Fintype α] (P : ProbDist α) : ProbDist (α × α × α) :=
  P.prod (P.prod P)

/-- Short-block shifted symbol for word triple `(u_prev, u_curr, u_next)` of length `m`
    at delay `e ≤ d_m < m` and observation time `j ∈ Fin (m + d_m)`. -/
def shortShiftedSym {X : Type*} {m d_m : ℕ} (hd : d_m < m)
    (u_prev u_curr u_next : Fin m → X) (e : ℕ) (he : e ≤ d_m) (j : Fin (m + d_m)) : X :=
  if h1 : j.1 < e then
    u_prev ⟨m - e + j.1, by omega⟩
  else if h2 : j.1 < e + m then
    u_curr ⟨j.1 - e, by omega⟩
  else
    u_next ⟨j.1 - e - m, by omega⟩

/-- Joint distribution of `((u₁p, u₁c, u₁n), (u₂p, u₂c, u₂n), Z_e)` in the short length-`m`
    experiment with input laws `P₁, P₂` and short delays `(e₁, e₂) ∈ {0, ..., d_m}²`. -/
noncomputable def shortBlockFullJoint {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : MACChannel X₁ X₂ Y) {m d_m : ℕ} (hd : d_m < m)
    (P₁ : ProbDist (Fin m → X₁)) (P₂ : ProbDist (Fin m → X₂))
    (e₁ e₂ : ℕ) (he₁ : e₁ ≤ d_m) (he₂ : e₂ ≤ d_m) :
    ProbDist (((Fin m → X₁) × (Fin m → X₁) × (Fin m → X₁)) ×
              ((Fin m → X₂) × (Fin m → X₂) × (Fin m → X₂)) ×
              (Fin (m + d_m) → Y)) where
  pmf := fun ⟨u₁, u₂, z⟩ =>
    (tripleProd P₁).pmf u₁ * (tripleProd P₂).pmf u₂ *
      (W.power (m + d_m)).trans
        (fun j => (shortShiftedSym hd u₁.1 u₁.2.1 u₁.2.2 e₁ he₁ j,
                   shortShiftedSym hd u₂.1 u₂.2.1 u₂.2.2 e₂ he₂ j)) z
  nonneg := fun ⟨u₁, u₂, z⟩ =>
    mul_nonneg (mul_nonneg ((tripleProd P₁).nonneg u₁) ((tripleProd P₂).nonneg u₂))
      ((W.power (m + d_m)).nonneg _ z)
  sum_one := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ u₁, ∑ x : ((Fin m → X₂) × (Fin m → X₂) × (Fin m → X₂)) × (Fin (m + d_m) → Y),
        (tripleProd P₁).pmf u₁ * (tripleProd P₂).pmf x.1 *
          (W.power (m + d_m)).trans
            (fun j => (shortShiftedSym hd u₁.1 u₁.2.1 u₁.2.2 e₁ he₁ j,
                       shortShiftedSym hd x.1.1 x.1.2.1 x.1.2.2 e₂ he₂ j)) x.2 =
        (tripleProd P₁).pmf u₁ := fun u₁ => by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, (W.power (m + d_m)).sum_one, mul_one]
      rw [← Finset.mul_sum, (tripleProd P₂).sum_one, mul_one]
    simp_rw [hinner]
    exact (tripleProd P₁).sum_one

/-- Marginal joint distribution of `(U₁, U₂, Z_e)` in the short length-`m` experiment. -/
noncomputable def shortBlockJoint {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : MACChannel X₁ X₂ Y) {m d_m : ℕ} (hd : d_m < m)
    (P₁ : ProbDist (Fin m → X₁)) (P₂ : ProbDist (Fin m → X₂))
    (e₁ e₂ : ℕ) (he₁ : e₁ ≤ d_m) (he₂ : e₂ ≤ d_m) :
    ProbDist ((Fin m → X₁) × (Fin m → X₂) × (Fin (m + d_m) → Y)) :=
  (shortBlockFullJoint W hd P₁ P₂ e₁ e₂ he₁ he₂).map (fun t => (t.1.2.1, t.2.1.2.1, t.2.2))

/-- Short-block mutual information `J_S(e) = I(U_S; Z_e | U_{S^c})` (eq. (5)). -/
noncomputable def shortJ_S {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : MACChannel X₁ X₂ Y) {m d_m : ℕ} (hd : d_m < m)
    (P₁ : ProbDist (Fin m → X₁)) (P₂ : ProbDist (Fin m → X₂))
    (S : SubsetId) (e₁ e₂ : ℕ) (he₁ : e₁ ≤ d_m) (he₂ : e₂ ≤ d_m) : ℝ :=
  let J := shortBlockJoint W hd P₁ P₂ e₁ e₂ he₁ he₂
  match S with
  | .s1 => condMutualInfo (J.map (fun t => (t.1, t.2.2, t.2.1)))
  | .s2 => condMutualInfo (J.map (fun t => (t.2.1, t.2.2, t.1)))
  | .s12 => mutualInfo (J.map (fun t => ((t.1, t.2.1), t.2.2)))

/-- Minimum over all short delay pairs `e ∈ {0, ..., d_m}²` of `J_S(e)`. -/
noncomputable def shortMinJ_S {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : MACChannel X₁ X₂ Y) {m d_m : ℕ} (hd : d_m < m)
    (P₁ : ProbDist (Fin m → X₁)) (P₂ : ProbDist (Fin m → X₂)) (S : SubsetId) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    (fun e : Fin (d_m + 1) × Fin (d_m + 1) =>
      shortJ_S W hd P₁ P₂ S e.1.val e.2.val (Nat.lt_succ_iff.mp e.1.isLt)
        (Nat.lt_succ_iff.mp e.2.isLt))

/-- Normalized worst-delay rate bound `F_S(m, P₁, P₂) = ((1 - θ_m) / m) min_e J_S(e)` (eq. (5)). -/
noncomputable def shortF_S {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : MACChannel X₁ X₂ Y) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (m : ℕ) (hm : 1 ≤ m) (P₁ : ProbDist (Fin m → X₁)) (P₂ : ProbDist (Fin m → X₂))
    (S : SubsetId) : ℝ :=
  let d_m := Nat.floor (α * (m : ℝ))
  have hd : d_m < m := by
    have hlt : α * (m : ℝ) < (m : ℝ) := by
      have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      nlinarith
    exact Nat.floor_lt (by positivity) |>.mpr hlt
  let θ_m := α * (m : ℝ) - (d_m : ℝ)
  ((1 - θ_m) / (m : ℝ)) * shortMinJ_S W hd P₁ P₂ S

/-- Multi-letter capacity region `M_α(W)` (RHS of eq. (6)). -/
def multiLetterRegion {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : MACChannel X₁ X₂ Y) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) : Set (ℝ × ℝ) :=
  closure { r : ℝ × ℝ | 0 ≤ r.1 ∧ 0 ≤ r.2 ∧
    ∃ (m : ℕ) (hm : 1 ≤ m) (P₁ : ProbDist (Fin m → X₁)) (P₂ : ProbDist (Fin m → X₂)),
      ∀ S : SubsetId, rateSum S r.1 r.2 ≤ shortF_S W α hα0 hα1 m hm P₁ P₂ S }

/-- Multi-letter ray formula over multiples `m` of `b` for rational `α = a/b` (eq. (7)). -/
noncomputable def multiLetterRay {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : MACChannel X₁ X₂ Y) (a b : ℕ) (ha : 0 < a) (hab : a < b) (w₁ w₂ : ℝ) : ℝ :=
  sSup { R : ℝ | ∃ (k : ℕ) (hk : 1 ≤ k)
    (P₁ : ProbDist (Fin (k * b) → X₁)) (P₂ : ProbDist (Fin (k * b) → X₂)),
    have hd : k * a < k * b := Nat.mul_lt_mul_of_pos_left hab (by omega)
    R = Finset.univ.inf' Finset.univ_nonempty (fun S : SubsetId =>
      (1 / ((k * b : ℕ) * weightSum S w₁ w₂)) * shortMinJ_S W hd P₁ P₂ S) }

/-! ### Infinite-Window (Multi-Block Informed) Operational Capacity -/

/-- Multi-block transmitted symbol at position `t ∈ Fin (B * n + d)` for `B` consecutive blocks
    with boundary messages `m_prev`, `m_next`, current blocks `msgs : Fin B → Fin M`,
    and delay `δ ≤ d < n`. -/
def multiBlockSym {X : Type*} {B n d M : ℕ} (hd : d < n)
    (enc : Fin M → Fin n → X) (m_prev : Fin M) (msgs : Fin B → Fin M) (m_next : Fin M)
    (δ : ℕ) (hδ : δ ≤ d) (t : Fin (B * n + d)) : X :=
  if h1 : t.1 < δ then
    enc m_prev ⟨n - δ + t.1, by omega⟩
  else if h2 : t.1 < δ + B * n then
    enc (msgs ⟨(t.1 - δ) / n, Nat.div_lt_of_lt_mul (by have : B * n = n * B := Nat.mul_comm B n; omega)⟩)
      ⟨(t.1 - δ) % n, Nat.mod_lt _ (by omega)⟩
  else
    enc m_next ⟨t.1 - δ - B * n, by omega⟩

/-- Per-block average error probability of an informed multi-block decoder observing all
    `B * n + d` outputs and knowing `(d₁, d₂)` and boundary messages `(m₁p, m₁n, m₂p, m₂n)`.
    This upper-bounds any causal/non-causal finite-radius or infinite-window decoder. -/
noncomputable def multiBlockInformedAvgError {X₁ X₂ Y : Type*}
    [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : MACChannel X₁ X₂ Y) {B n d M₁ M₂ : ℕ} (hd : d < n)
    (enc₁ : Fin M₁ → Fin n → X₁) (enc₂ : Fin M₂ → Fin n → X₂)
    (dec : Fin B → Fin M₁ → Fin M₁ → Fin M₂ → Fin M₂ → (Fin (B * n + d) → Y) → Fin M₁ × Fin M₂)
    (d₁ d₂ : ℕ) (hd₁ : d₁ ≤ d) (hd₂ : d₂ ≤ d) (blk : Fin B) : ℝ :=
  if M₁ = 0 ∨ M₂ = 0 then 0 else
    ((1 : ℝ) / (((M₁ * M₂ : ℕ) ^ (B + 2) : ℕ) : ℝ)) *
      ∑ m₁p : Fin M₁, ∑ m₁s : Fin B → Fin M₁, ∑ m₁n : Fin M₁,
        ∑ m₂p : Fin M₂, ∑ m₂s : Fin B → Fin M₂, ∑ m₂n : Fin M₂,
          ∑ y : Fin (B * n + d) → Y,
            if dec blk m₁p m₁n m₂p m₂n y ≠ (m₁s blk, m₂s blk) then
              (W.power (B * n + d)).trans
                (fun t => (multiBlockSym hd enc₁ m₁p m₁s m₁n d₁ hd₁ t,
                           multiBlockSym hd enc₂ m₂p m₂s m₂n d₂ hd₂ t)) y
            else 0

/-- Informed multi-block / infinite-window achievability `C_α^{(∞)}(W)`: a rate pair `(R₁, R₂)`
    is achievable if for every `ε > 0` and large `n`, there exist encoders `(enc₁, enc₂)` such
    that for every `B ≥ 1` and every delay pair `(d₁, d₂) ≤ d`, an informed multi-block decoder
    achieves per-block error `≤ ε` on every block `blk : Fin B`. -/
def IsPartAsyncMacInfAchievable {X₁ X₂ Y : Type*}
    [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : MACChannel X₁ X₂ Y) (α R₁ R₂ : ℝ) : Prop :=
  0 ≤ R₁ ∧ 0 ≤ R₂ ∧
  ∀ ε > 0, ∃ N : ℕ, ∃ _ : 1 ≤ N, ∀ (n : ℕ) (hn : N ≤ n),
    let d := min (Nat.floor (α * (n : ℝ))) (n - 1)
    let M₁ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)))
    let M₂ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂)))
    ∃ (enc₁ : Fin M₁ → Fin n → X₁) (enc₂ : Fin M₂ → Fin n → X₂),
      ∀ (B : ℕ) (_ : 1 ≤ B) (d₁ d₂ : ℕ) (hd₁ : d₁ ≤ d) (hd₂ : d₂ ≤ d),
        ∃ dec : Fin B → Fin M₁ → Fin M₁ → Fin M₂ → Fin M₂ →
            (Fin (B * n + d) → Y) → Fin M₁ × Fin M₂,
          ∀ blk : Fin B,
            multiBlockInformedAvgError W
              (Nat.lt_of_le_of_lt (min_le_right _ _) (by omega : n - 1 < n))
              enc₁ enc₂ dec d₁ d₂ hd₁ hd₂ blk ≤ ε

/-- Infinite-window capacity region `C_α^{(∞)}(W)`. -/
def partAsyncMacInfCapacityRegion {X₁ X₂ Y : Type*}
    [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : MACChannel X₁ X₂ Y) (α : ℝ) : Set (ℝ × ℝ) :=
  closure { p | IsPartAsyncMacInfAchievable W α p.1 p.2 }

/-- Infinite-window ray capacity `C_ray^{(∞)}(W, α, w₁, w₂)`. -/
noncomputable def partAsyncMacInfRayCapacity {X₁ X₂ Y : Type*}
    [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : MACChannel X₁ X₂ Y) (α w₁ w₂ : ℝ) : ℝ :=
  sSup { R : ℝ | 0 ≤ R ∧ (w₁ * R, w₂ * R) ∈ partAsyncMacInfCapacityRegion W α }

/-! ### Continuum Phase Profiles on `𝕋 = ℝ/ℤ` and Functional `U` (Section IV) -/

/-- Fractional part `x mod 1 ∈ [0, 1)` on the circle `𝕋 = ℝ/ℤ`. -/
noncomputable def circleMod (x : ℝ) : ℝ := Int.fract x

/-- A measurable simplex-valued phase profile `p : 𝕋 → Δ(X)` represented on `ℝ` as a
    `1`-periodic measurable map `t ↦ p(t) ∈ ProbDist X`. -/
structure PhaseProfile (X : Type*) [Fintype X] where
  val : ℝ → ProbDist X
  periodic : ∀ t : ℝ, val (t + 1) = val t
  measurable : ∀ x : X, Measurable (fun t => (val t).pmf x)

/-- Continuum phase-profile integral `∫_0^1 f_S(p(t), q(t + δ)) dt`. -/
noncomputable def profileIntegral {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : MACChannel X₁ X₂ Y) (S : SubsetId)
    (p : PhaseProfile X₁) (q : PhaseProfile X₂) (δ : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, macF_S W S (p.val t) (q.val (t + δ))

/-- Continuum phase-profile functional `U(W, α, w₁, w₂)` (eq. (9)). -/
noncomputable def profileUpperBound {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : MACChannel X₁ X₂ Y) (α w₁ w₂ : ℝ) : ℝ :=
  sSup { R : ℝ | ∃ (p : PhaseProfile X₁) (q : PhaseProfile X₂),
    R = Finset.univ.inf' Finset.univ_nonempty (fun S : SubsetId =>
      sInf { v : ℝ | ∃ δ : ℝ, |δ| ≤ α ∧ v = (1 / weightSum S w₁ w₂) * profileIntegral W S p q δ }) }

/-! ### Noiseless `K`-ary Collision MAC `W_K` and Extremal Functional `c*(α)` (Section V) -/

/-- Deterministic output function of the noiseless `K`-ary collision MAC `W_K`. -/
def collisionOut (K : ℕ) (x₁ x₂ : Fin (K + 1)) : Fin (2 * K + 2) :=
  if x₁.val = 0 ∧ x₂.val = 0 then ⟨0, by omega⟩
  else if x₂.val = 0 then ⟨x₁.val, by omega⟩
  else if x₁.val = 0 then ⟨K + x₂.val, by omega⟩
  else ⟨2 * K + 1, by omega⟩

/-- Noiseless `K`-ary collision MAC `W_K` on `Fin (K + 1) × Fin (K + 1) → Fin (2 * K + 2)`. -/
def collisionMac (K : ℕ) : MACChannel (Fin (K + 1)) (Fin (K + 1)) (Fin (2 * K + 2)) where
  trans := fun x y => if y = collisionOut K x.1 x.2 then 1 else 0
  nonneg := fun _ _ => by split_ifs <;> norm_num
  sum_one := fun x => by simp

/-- A measurable `1`-periodic activity profile `a : 𝕋 → [0, 1]`. -/
structure ActivityProfile where
  val : ℝ → ℝ
  periodic : ∀ t : ℝ, val (t + 1) = val t
  mem_Icc : ∀ t : ℝ, val t ∈ Set.Icc (0 : ℝ) 1
  measurable : Measurable val

/-- Mean activity `A = ∫_0^1 a(t) dt`. -/
noncomputable def ActivityProfile.mean (a : ActivityProfile) : ℝ :=
  ∫ t in (0 : ℝ)..1, a.val t

/-- Shifted inner product `⟨a, b_δ⟩ = ∫_0^1 a(t) b(t + δ) dt`. -/
noncomputable def activityOverlap (a b : ActivityProfile) (δ : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, a.val t * b.val (t + δ)

/-- Symmetric band-overlap functional `V_α(a, b)` (eq. (17)). -/
noncomputable def bandOverlapV (α : ℝ) (a b : ActivityProfile) : ℝ :=
  min a.mean b.mean - sSup { v : ℝ | ∃ δ : ℝ, |δ| ≤ α ∧ v = activityOverlap a b δ }

/-- Extremal collision-MAC constant `c*(α) = sup_{a, b} V_α(a, b)` (eq. (17)). -/
noncomputable def cStar (α : ℝ) : ℝ :=
  sSup { v : ℝ | ∃ a b : ActivityProfile, v = bandOverlapV α a b }

/-- Discrete band-overlap functional `V_{n, d}^{disc}(a, b)` on `Fin n → [0, 1]`. -/
noncomputable def discV (n d : ℕ) (a b : Fin n → ℝ) : ℝ :=
  if hn : n = 0 then 0
  else
    let meanA := (1 / (n : ℝ)) * ∑ j : Fin n, a j
    let meanB := (1 / (n : ℝ)) * ∑ j : Fin n, b j
    let maxOv := Finset.univ.sup' Finset.univ_nonempty (fun s : Fin (2 * d + 1) =>
      (1 / (n : ℝ)) * ∑ j : Fin n, a j * b ⟨(j.val + (n - d % n) + s.val) % n, Nat.mod_lt _ (by omega)⟩)
    min meanA meanB - maxOv

/-- Analytic upper-bound quantities `E_α`, `m*(E)`, and `η(α)` from Proposition 1(2). -/
noncomputable def E_alpha (α : ℝ) : ℝ :=
  2 * ∫ x in (0 : ℝ)..(1 / 2), max (1 : ℝ) ((Nat.ceil (x / (2 * α)) : ℕ) : ℝ)

noncomputable def mStar (E : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((2 * E + 1) - Real.sqrt (4 * E ^ 2 + 1))

noncomputable def etaAlpha (α : ℝ) : ℝ :=
  max (1 / 2 : ℝ) (Real.sin (2 * Real.pi * α) / (2 * Real.pi * α))

/-! ### Noiseless Binary XOR MAC `W_⊕` and Product-Law Ray Capacity (Section VI) -/

/-- Noiseless binary XOR MAC `W_⊕ : Bool × Bool → Bool`, `Y = X₁ ⊕ X₂`. -/
def xorMac : MACChannel Bool Bool Bool where
  trans := fun x y => if y = xor x.1 x.2 then 1 else 0
  nonneg := fun _ _ => by split_ifs <;> norm_num
  sum_one := fun x => by simp

/-- Temporally independent product distribution `⨂_{j=0}^{m-1} p_j` on `Fin m → X`. -/
def prodBlockDist {X : Type*} [Fintype X] {m : ℕ} (p : Fin m → ProbDist X) :
    ProbDist (Fin m → X) where
  pmf := fun u => ∏ j : Fin m, (p j).pmf (u j)
  nonneg := fun u => Finset.prod_nonneg (fun j _ => (p j).nonneg (u j))
  sum_one := by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one (fun j _ => (p j).sum_one)

/-- Product-law restriction `C_ray^{prod}(W_⊕, a/b, 1, 1)` (eq. (21)). -/
noncomputable def xorProdRay (a b : ℕ) (ha : 0 < a) (hab : a < b) : ℝ :=
  sSup { R : ℝ | ∃ (k : ℕ) (hk : 1 ≤ k)
    (p₁ p₂ : Fin (k * b) → ProbDist Bool),
    have hd : k * a < k * b := Nat.mul_lt_mul_of_pos_left hab (by omega)
    R = Finset.univ.inf' Finset.univ_nonempty (fun S : SubsetId =>
      (1 / ((k * b : ℕ) * (subsetCard S : ℝ))) *
        shortMinJ_S xorMac hd (prodBlockDist p₁) (prodBlockDist p₂) S) }

end InfoTheory.PaperProofs.PartiallyAsynchronousMac
