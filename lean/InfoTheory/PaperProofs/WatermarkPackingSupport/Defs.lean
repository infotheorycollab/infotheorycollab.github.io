import Mathlib

/-!
# Core Definitions for Exact-Cover Watermarking With a Prescribed Key Law

Defines the prescribed-key watermarking model, exact and approximate (total-variation)
codes, the fractional packing value `V(B)`, and the unrestricted-key hypothesis test
value `U(B)`, together with their basic monotonicity, boundedness, and attainment
properties.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators

namespace InfoTheory.PaperProofs.WatermarkPacking

/-- A discrete memoryless channel (stochastic matrix) from `Y` to `T`. -/
@[ext]
structure Channel (Y T : Type*) [Fintype T] where
  prob : Y → T → ℝ
  nonneg : ∀ y t, 0 ≤ prob y t
  sum_one : ∀ y, ∑ t : T, prob y t = 1

/-- Restrict a channel on an extended alphabet `Yext` along an embedding `ι : Y ↪ Yext`. -/
def Channel.restrict {Y Yext T : Type*} [Fintype T] (ι : Y ↪ Yext) (W : Channel Yext T) : Channel Y T where
  prob y t := W.prob (ι y) t
  nonneg y t := W.nonneg (ι y) t
  sum_one y := W.sum_one (ι y)

/-- Extend a channel on `Y` to an extended alphabet `Yext` along an embedding `ι : Y ↪ Yext`. -/
noncomputable def Channel.extend {Y Yext T : Type*} [Fintype T] [Nonempty Y]
    (ι : Y ↪ Yext) (W : Channel Y T) : Channel Yext T :=
  letI := Classical.decPred (fun yext : Yext => ∃ y : Y, ι y = yext)
  { prob := fun yext t => if h : ∃ y, ι y = yext then W.prob (Classical.choose h) t
      else W.prob (Classical.arbitrary Y) t
    nonneg := fun yext t => by split_ifs <;> exact W.nonneg _ t
    sum_one := fun yext => by split_ifs <;> exact W.sum_one _ }

lemma Channel.extend_restrict {Y Yext T : Type*} [Fintype T] [Nonempty Y]
    (ι : Y ↪ Yext) (W : Channel Y T) : (W.extend ι).restrict ι = W := by
  ext y t
  unfold Channel.restrict Channel.extend
  dsimp only
  split_ifs with h
  · have : Classical.choose h = y := ι.injective (Classical.choose_spec h)
    rw [this]
  · exact absurd ⟨y, rfl⟩ h

/-- Zero-extension of a PMF `P` on `Y` to a larger finite alphabet `Yext` along `ι : Y ↪ Yext`. -/
def extendPMF {Y Yext : Type*} [Fintype Y] [DecidableEq Yext] (ι : Y ↪ Yext) (P : Y → ℝ) (yext : Yext) : ℝ :=
  ∑ y : Y, if ι y = yext then P y else 0

lemma extendPMF_apply {Y Yext : Type*} [Fintype Y] [DecidableEq Yext] (ι : Y ↪ Yext) (P : Y → ℝ) (y : Y) :
    extendPMF ι P (ι y) = P y := by
  unfold extendPMF
  rw [Finset.sum_eq_single y]
  · simp
  · intro x _ hxy
    simp only [ι.injective.eq_iff, ite_eq_right_iff]
    intro h
    exact absurd h hxy
  · intro h
    exact absurd (Finset.mem_univ y) h

lemma extendPMF_of_not_mem {Y Yext : Type*} [Fintype Y] [DecidableEq Yext] (ι : Y ↪ Yext) (P : Y → ℝ)
    {yext : Yext} (h : ∀ y : Y, ι y ≠ yext) :
    extendPMF ι P yext = 0 := by
  unfold extendPMF
  exact Finset.sum_eq_zero fun y _ => by simp [h y]

lemma extendPMF_nonneg {Y Yext : Type*} [Fintype Y] [DecidableEq Yext] (ι : Y ↪ Yext) {P : Y → ℝ}
    (hP : ∀ y, 0 ≤ P y) (yext : Yext) : 0 ≤ extendPMF ι P yext :=
  Finset.sum_nonneg fun y _ => by split_ifs; exact hP y; exact le_rfl

lemma extendPMF_sum {Y Yext : Type*} [Fintype Y] [Fintype Yext] [DecidableEq Yext]
    (ι : Y ↪ Yext) (P : Y → ℝ) :
    ∑ yext : Yext, extendPMF ι P yext = ∑ y : Y, P y := by
  unfold extendPMF
  rw [Finset.sum_comm]
  simp

/-- Probability that channel `W` maps `y` into a subset `S ⊆ T`. -/
def Channel.probSet {Y T : Type*} [Fintype T] (W : Channel Y T) (y : Y) (S : Finset T) : ℝ :=
  ∑ t ∈ S, W.prob y t

lemma Channel.probSet_nonneg {Y T : Type*} [Fintype T] (W : Channel Y T) (y : Y) (S : Finset T) :
    0 ≤ W.probSet y S :=
  Finset.sum_nonneg fun t _ => W.nonneg y t

lemma Channel.probSet_le_one {Y T : Type*} [Fintype T] (W : Channel Y T) (y : Y) (S : Finset T) :
    W.probSet y S ≤ 1 := by
  calc W.probSet y S = ∑ t ∈ S, W.prob y t := rfl
    _ ≤ ∑ t : T, W.prob y t :=
      Finset.sum_le_univ_sum_of_nonneg (fun t => W.nonneg y t)
    _ = 1 := W.sum_one y

/-- A prescribed-key watermarking model on finite text/output alphabets `Y, T` and
countable key space `K` with strictly positive cover law `P` and key law `p`. -/
structure WatermarkModel where
  Y : Type
  T : Type
  K : Type
  [fintypeY : Fintype Y]
  [decEqY : DecidableEq Y]
  [fintypeT : Fintype T]
  [decEqT : DecidableEq T]
  [countableK : Countable K]
  [decEqK : DecidableEq K]
  P : Y → ℝ
  P_pos : ∀ y, 0 < P y
  P_sum : ∑ y : Y, P y = 1
  p : K → ℝ
  p_pos : ∀ k, 0 < p k
  p_sum : HasSum p 1
  𝒲 : Set (Channel Y T)
  𝒲_nonempty : 𝒲.Nonempty

attribute [instance] WatermarkModel.fintypeY WatermarkModel.decEqY
  WatermarkModel.fintypeT WatermarkModel.decEqT
  WatermarkModel.countableK WatermarkModel.decEqK

namespace WatermarkModel

variable (M : WatermarkModel)

lemma p_nonneg (k : M.K) : 0 ≤ M.p k := le_of_lt (M.p_pos k)

lemma p_summable : Summable M.p := M.p_sum.summable

lemma p_le_one (k : M.K) : M.p k ≤ 1 := by
  rw [← M.p_sum.tsum_eq]
  exact M.p_summable.le_tsum k (fun j _ => M.p_nonneg j)

lemma P_nonneg (y : M.Y) : 0 ≤ M.P y := le_of_lt (M.P_pos y)

lemma P_le_one (y : M.Y) : M.P y ≤ 1 := by
  rw [← M.P_sum]
  exact Finset.single_le_sum (fun y' _ => M.P_nonneg y') (Finset.mem_univ y)

lemma nonemptyY : Nonempty M.Y := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h0 : ∑ y : M.Y, M.P y = 0 := Fintype.sum_empty M.P
  linarith [M.P_sum]

lemma cardY_pos : 0 < Fintype.card M.Y := by
  have := M.nonemptyY
  exact Fintype.card_pos

/-- Alphabet size parameter `H = |Y| * (1 + |T|)`. -/
def alphabetH : ℕ := Fintype.card M.Y * (1 + Fintype.card M.T)

lemma alphabetH_pos : 0 < M.alphabetH :=
  Nat.mul_pos M.cardY_pos (by omega)

/-- A `J`-message randomized watermarking code (possibly without exact cover, and allowing
a failure output `⊥` via sub-stochastic decoding `∑ m, dec k t m ≤ 1`). -/
structure Code (J : ℕ) where
  Q : Fin J → M.K → M.Y → ℝ
  Q_nonneg : ∀ m k y, 0 ≤ Q m k y
  Q_sum : ∀ m k, ∑ y : M.Y, Q m k y = 1
  dec : M.K → M.T → Fin J → ℝ
  dec_nonneg : ∀ k t m, 0 ≤ dec k t m
  dec_sum : ∀ k t, ∑ m : Fin J, dec k t m ≤ 1

/-- A `J`-message randomized watermarking code on an extended finite encoder alphabet `Yext`
(allowing encoder mass outside `supp(P)` and failure output `⊥`). -/
structure ExtCode (Yext : Type) [Fintype Yext] [DecidableEq Yext] (J : ℕ) where
  Q : Fin J → M.K → Yext → ℝ
  Q_nonneg : ∀ m k y, 0 ≤ Q m k y
  Q_sum : ∀ m k, ∑ y : Yext, Q m k y = 1
  dec : M.K → M.T → Fin J → ℝ
  dec_nonneg : ∀ k t m, 0 ≤ dec k t m
  dec_sum : ∀ k t, ∑ m : Fin J, dec k t m ≤ 1

section CodeAndPacking

variable {M : WatermarkModel}

/-- A code has a deterministic decoder (with optional failure output `⊥`) when every
decoding probability is `0` or `1`; by `dec_sum ≤ 1`, at most one message receives `1`. -/
def Code.IsDeterministic {J : ℕ} (C : M.Code J) : Prop :=
  ∀ k t m, C.dec k t m = 0 ∨ C.dec k t m = 1

/-- Lift a code on `M.Y` to an `ExtCode` on `M.Y`. -/
def Code.toExtCode {J : ℕ} (C : M.Code J) : M.ExtCode M.Y J where
  Q := C.Q
  Q_nonneg := C.Q_nonneg
  Q_sum := C.Q_sum
  dec := C.dec
  dec_nonneg := C.dec_nonneg
  dec_sum := C.dec_sum

/-- Per-message text marginal `P_m(y) = ∑'_k p_k Q_{mk}(y)`. -/
noncomputable def Code.marginal {J : ℕ} (C : M.Code J) (m : Fin J) (y : M.Y) : ℝ :=
  ∑' k : M.K, M.p k * C.Q m k y

lemma Code.Q_le_one {J : ℕ} (C : M.Code J) (m : Fin J) (k : M.K) (y : M.Y) :
    C.Q m k y ≤ 1 := by
  rw [← C.Q_sum m k]
  exact Finset.single_le_sum (fun y' _ => C.Q_nonneg m k y') (Finset.mem_univ y)

lemma Code.dec_le_one {J : ℕ} (C : M.Code J) (k : M.K) (t : M.T) (m : Fin J) :
    C.dec k t m ≤ 1 :=
  le_trans (Finset.single_le_sum (fun m' _ => C.dec_nonneg k t m') (Finset.mem_univ m))
    (C.dec_sum k t)

lemma Code.summable_pQ {J : ℕ} (C : M.Code J) (m : Fin J) (y : M.Y) :
    Summable (fun k => M.p k * C.Q m k y) :=
  Summable.of_nonneg_of_le (fun k => mul_nonneg (M.p_nonneg k) (C.Q_nonneg m k y))
    (fun k => mul_le_of_le_one_right (M.p_nonneg k) (C.Q_le_one m k y)) M.p_summable

lemma Code.marginal_nonneg {J : ℕ} (C : M.Code J) (m : Fin J) (y : M.Y) :
    0 ≤ C.marginal m y :=
  tsum_nonneg fun k => mul_nonneg (M.p_nonneg k) (C.Q_nonneg m k y)

lemma Code.marginal_sum {J : ℕ} (C : M.Code J) (m : Fin J) :
    ∑ y : M.Y, C.marginal m y = 1 := by
  unfold Code.marginal
  rw [← Summable.tsum_finsetSum (fun y _ => C.summable_pQ m y)]
  simp_rw [← Finset.mul_sum, C.Q_sum, mul_one]
  exact M.p_sum.tsum_eq

/-- Exact cover condition: every message induces text marginal `P`. -/
def Code.IsExact {J : ℕ} (C : M.Code J) : Prop :=
  ∀ m y, C.marginal m y = M.P y

/-- Success probability of code `C` on message `m` and channel `W`. -/
noncomputable def Code.success {J : ℕ} (C : M.Code J) (m : Fin J) (W : Channel M.Y M.T) : ℝ :=
  ∑' k : M.K, M.p k * ∑ y : M.Y, C.Q m k y * ∑ t : M.T, W.prob y t * C.dec k t m

lemma Code.success_term_nonneg {J : ℕ} (C : M.Code J) (m : Fin J) (W : Channel M.Y M.T) (k : M.K) :
    0 ≤ M.p k * ∑ y : M.Y, C.Q m k y * ∑ t : M.T, W.prob y t * C.dec k t m := by
  refine mul_nonneg (M.p_nonneg k) (Finset.sum_nonneg fun y _ => ?_)
  exact mul_nonneg (C.Q_nonneg m k y)
    (Finset.sum_nonneg fun t _ => mul_nonneg (W.nonneg y t) (C.dec_nonneg k t m))

lemma Code.success_term_le_p {J : ℕ} (C : M.Code J) (m : Fin J) (W : Channel M.Y M.T) (k : M.K) :
    M.p k * ∑ y : M.Y, C.Q m k y * ∑ t : M.T, W.prob y t * C.dec k t m ≤ M.p k := by
  refine mul_le_of_le_one_right (M.p_nonneg k) ?_
  calc ∑ y : M.Y, C.Q m k y * ∑ t : M.T, W.prob y t * C.dec k t m
      ≤ ∑ y : M.Y, C.Q m k y * 1 := by
        refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (C.Q_nonneg m k y)
        calc ∑ t : M.T, W.prob y t * C.dec k t m
            ≤ ∑ t : M.T, W.prob y t * 1 :=
              Finset.sum_le_sum fun t _ =>
                mul_le_mul_of_nonneg_left (C.dec_le_one k t m) (W.nonneg y t)
          _ = 1 := by simp [W.sum_one]
    _ = 1 := by simp [C.Q_sum]

lemma Code.summable_success {J : ℕ} (C : M.Code J) (m : Fin J) (W : Channel M.Y M.T) :
    Summable (fun k => M.p k * ∑ y : M.Y, C.Q m k y * ∑ t : M.T, W.prob y t * C.dec k t m) :=
  Summable.of_nonneg_of_le (C.success_term_nonneg m W) (C.success_term_le_p m W) M.p_summable

lemma Code.success_nonneg {J : ℕ} (C : M.Code J) (m : Fin J) (W : Channel M.Y M.T) :
    0 ≤ C.success m W :=
  tsum_nonneg (C.success_term_nonneg m W)

lemma Code.success_le_one {J : ℕ} (C : M.Code J) (m : Fin J) (W : Channel M.Y M.T) :
    C.success m W ≤ 1 := by
  calc C.success m W ≤ ∑' k : M.K, M.p k :=
        (C.summable_success m W).tsum_le_tsum (C.success_term_le_p m W) M.p_summable
    _ = 1 := M.p_sum.tsum_eq

/-- Worst-case error of code `C` is at most `e` iff for all messages and channels,
success is at least `1 - e`. -/
def Code.HasErrorAtMost {J : ℕ} (C : M.Code J) (e : ℝ) : Prop :=
  ∀ m : Fin J, ∀ W ∈ M.𝒲, 1 - e ≤ C.success m W

section ExtCodeDefs

variable {Yext : Type} [Fintype Yext] [DecidableEq Yext]

/-- Per-message text marginal on the extended alphabet `Yext`. -/
noncomputable def ExtCode.marginal {J : ℕ} (C : M.ExtCode Yext J) (m : Fin J) (yext : Yext) : ℝ :=
  ∑' k : M.K, M.p k * C.Q m k yext

lemma ExtCode.Q_le_one {J : ℕ} (C : M.ExtCode Yext J) (m : Fin J) (k : M.K) (yext : Yext) :
    C.Q m k yext ≤ 1 := by
  rw [← C.Q_sum m k]
  exact Finset.single_le_sum (fun y' _ => C.Q_nonneg m k y') (Finset.mem_univ yext)

lemma ExtCode.dec_le_one {J : ℕ} (C : M.ExtCode Yext J) (k : M.K) (t : M.T) (m : Fin J) :
    C.dec k t m ≤ 1 :=
  le_trans (Finset.single_le_sum (fun m' _ => C.dec_nonneg k t m') (Finset.mem_univ m))
    (C.dec_sum k t)

lemma ExtCode.summable_pQ {J : ℕ} (C : M.ExtCode Yext J) (m : Fin J) (yext : Yext) :
    Summable (fun k => M.p k * C.Q m k yext) :=
  Summable.of_nonneg_of_le (fun k => mul_nonneg (M.p_nonneg k) (C.Q_nonneg m k yext))
    (fun k => mul_le_of_le_one_right (M.p_nonneg k) (C.Q_le_one m k yext)) M.p_summable

lemma ExtCode.marginal_nonneg {J : ℕ} (C : M.ExtCode Yext J) (m : Fin J) (yext : Yext) :
    0 ≤ C.marginal m yext :=
  tsum_nonneg fun k => mul_nonneg (M.p_nonneg k) (C.Q_nonneg m k yext)

lemma ExtCode.marginal_sum {J : ℕ} (C : M.ExtCode Yext J) (m : Fin J) :
    ∑ yext : Yext, C.marginal m yext = 1 := by
  unfold ExtCode.marginal
  rw [← Summable.tsum_finsetSum (fun y _ => C.summable_pQ m y)]
  simp_rw [← Finset.mul_sum, C.Q_sum, mul_one]
  exact M.p_sum.tsum_eq

/-- Success probability of an extended code `C` on message `m` and channel `W : Yext → Δ(T)`. -/
noncomputable def ExtCode.success {J : ℕ} (C : M.ExtCode Yext J) (m : Fin J) (W : Channel Yext M.T) : ℝ :=
  ∑' k : M.K, M.p k * ∑ yext : Yext, C.Q m k yext * ∑ t : M.T, W.prob yext t * C.dec k t m

lemma ExtCode.success_term_nonneg {J : ℕ} (C : M.ExtCode Yext J) (m : Fin J) (W : Channel Yext M.T)
    (k : M.K) :
    0 ≤ M.p k * ∑ yext : Yext, C.Q m k yext * ∑ t : M.T, W.prob yext t * C.dec k t m := by
  refine mul_nonneg (M.p_nonneg k) (Finset.sum_nonneg fun y _ => ?_)
  exact mul_nonneg (C.Q_nonneg m k y)
    (Finset.sum_nonneg fun t _ => mul_nonneg (W.nonneg y t) (C.dec_nonneg k t m))

lemma ExtCode.success_term_le_p {J : ℕ} (C : M.ExtCode Yext J) (m : Fin J) (W : Channel Yext M.T)
    (k : M.K) :
    M.p k * ∑ yext : Yext, C.Q m k yext * ∑ t : M.T, W.prob yext t * C.dec k t m ≤ M.p k := by
  refine mul_le_of_le_one_right (M.p_nonneg k) ?_
  calc ∑ yext : Yext, C.Q m k yext * ∑ t : M.T, W.prob yext t * C.dec k t m
      ≤ ∑ yext : Yext, C.Q m k yext * 1 := by
        refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (C.Q_nonneg m k y)
        calc ∑ t : M.T, W.prob y t * C.dec k t m
            ≤ ∑ t : M.T, W.prob y t * 1 :=
              Finset.sum_le_sum fun t _ =>
                mul_le_mul_of_nonneg_left (C.dec_le_one k t m) (W.nonneg y t)
          _ = 1 := by simp [W.sum_one]
    _ = 1 := by simp [C.Q_sum]

lemma ExtCode.summable_success {J : ℕ} (C : M.ExtCode Yext J) (m : Fin J) (W : Channel Yext M.T) :
    Summable (fun k => M.p k * ∑ yext : Yext, C.Q m k yext * ∑ t : M.T, W.prob yext t * C.dec k t m) :=
  Summable.of_nonneg_of_le (C.success_term_nonneg m W) (C.success_term_le_p m W) M.p_summable

/-- Total variation distance on `Yext` between `C.marginal m` and the zero-extension of `M.P`. -/
noncomputable def ExtCode.tvDistTo {J : ℕ} (C : M.ExtCode Yext J) (ι : M.Y ↪ Yext) (m : Fin J) : ℝ :=
  (1 / 2 : ℝ) * ∑ yext : Yext, |C.marginal m yext - extendPMF ι M.P yext|

/-- Extended code `C` has maximum per-message total variation at most `δ` relative to `M.P`. -/
def ExtCode.HasTVAtMost {J : ℕ} (C : M.ExtCode Yext J) (ι : M.Y ↪ Yext) (δ : ℝ) : Prop :=
  ∀ m : Fin J, C.tvDistTo ι m ≤ δ

/-- Worst-case error of an extended code `C` on all channels `Wext : Yext → Δ(T)` extending `M.𝒲`. -/
def ExtCode.HasErrorAtMost {J : ℕ} (C : M.ExtCode Yext J) (ι : M.Y ↪ Yext) (e : ℝ) : Prop :=
  ∀ m : Fin J, ∀ Wext : Channel Yext M.T, Wext.restrict ι ∈ M.𝒲 → 1 - e ≤ C.success m Wext

end ExtCodeDefs

end CodeAndPacking

/-- Total variation distance between two distributions on `Y`. -/
noncomputable def tvDist (P₁ P₂ : M.Y → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ y : M.Y, |P₁ y - P₂ y|

/-- Code `C` has maximum per-message total variation at most `δ`. -/
def Code.HasTVAtMost {M : WatermarkModel} {J : ℕ} (C : M.Code J) (δ : ℝ) : Prop :=
  ∀ m : Fin J, M.tvDist (C.marginal m) M.P ≤ δ

/-- A `B`-feasible fractional packing `(a, x)` satisfying equations (1)–(3) of the paper. -/
structure Packing (B : ℝ) where
  a : M.K → Finset M.T → ℝ
  x : M.K → Finset M.T → M.Y → ℝ
  a_nonneg : ∀ k S, 0 ≤ a k S
  x_nonneg : ∀ k S y, 0 ≤ x k S y
  a_sum : ∀ k, ∑ S : Finset M.T, a k S = 1
  a_budget : ∀ k t, ∑ S ∈ Finset.univ.filter (fun S : Finset M.T => t ∈ S), a k S ≤ B⁻¹
  x_sum_y : ∀ k S, ∑ y : M.Y, x k S y = a k S
  x_dom : ∀ k S y, M.p k * x k S y ≤ a k S * M.P y
  x_cover : ∀ y, HasSum (fun k => ∑ S : Finset M.T, M.p k * x k S y) (M.P y)

section PackingLemmas

variable {M : WatermarkModel}

/-- Channel-wise objective of a fractional packing `π`. -/
noncomputable def Packing.channelObj {B : ℝ} (π : M.Packing B) (W : Channel M.Y M.T) : ℝ :=
  ∑' k : M.K, M.p k * ∑ S : Finset M.T, ∑ y : M.Y, π.x k S y * W.probSet y S

lemma Packing.channelObj_term_nonneg {B : ℝ} (π : M.Packing B) (W : Channel M.Y M.T) (k : M.K) :
    0 ≤ M.p k * ∑ S : Finset M.T, ∑ y : M.Y, π.x k S y * W.probSet y S :=
  mul_nonneg (M.p_nonneg k) (Finset.sum_nonneg fun S _ =>
    Finset.sum_nonneg fun y _ => mul_nonneg (π.x_nonneg k S y) (W.probSet_nonneg y S))

lemma Packing.channelObj_term_le_p {B : ℝ} (π : M.Packing B) (W : Channel M.Y M.T) (k : M.K) :
    M.p k * ∑ S : Finset M.T, ∑ y : M.Y, π.x k S y * W.probSet y S ≤ M.p k := by
  refine mul_le_of_le_one_right (M.p_nonneg k) ?_
  calc ∑ S : Finset M.T, ∑ y : M.Y, π.x k S y * W.probSet y S
      ≤ ∑ S : Finset M.T, ∑ y : M.Y, π.x k S y * 1 :=
        Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (W.probSet_le_one y S) (π.x_nonneg k S y)
    _ = ∑ S : Finset M.T, π.a k S := by simp [π.x_sum_y]
    _ = 1 := π.a_sum k

lemma Packing.summable_channelObj {B : ℝ} (π : M.Packing B) (W : Channel M.Y M.T) :
    Summable (fun k => M.p k * ∑ S : Finset M.T, ∑ y : M.Y, π.x k S y * W.probSet y S) :=
  Summable.of_nonneg_of_le (π.channelObj_term_nonneg W) (π.channelObj_term_le_p W) M.p_summable

lemma Packing.channelObj_nonneg {B : ℝ} (π : M.Packing B) (W : Channel M.Y M.T) :
    0 ≤ π.channelObj W :=
  tsum_nonneg (π.channelObj_term_nonneg W)

lemma Packing.channelObj_le_one {B : ℝ} (π : M.Packing B) (W : Channel M.Y M.T) :
    π.channelObj W ≤ 1 := by
  calc π.channelObj W ≤ ∑' k : M.K, M.p k :=
        (π.summable_channelObj W).tsum_le_tsum (π.channelObj_term_le_p W) M.p_summable
    _ = 1 := M.p_sum.tsum_eq

/-- Worst-channel objective of a packing `π`: `inf_{W ∈ 𝒲} channelObj π W`. -/
noncomputable def Packing.obj {B : ℝ} (π : M.Packing B) : ℝ :=
  sInf (π.channelObj '' M.𝒲)

lemma Packing.obj_nonneg {B : ℝ} (π : M.Packing B) : 0 ≤ π.obj := by
  apply Real.sInf_nonneg
  rintro _ ⟨W, _, rfl⟩
  exact π.channelObj_nonneg W

lemma Packing.obj_le_one {B : ℝ} (π : M.Packing B) : π.obj ≤ 1 := by
  obtain ⟨W₀, hW₀⟩ := M.𝒲_nonempty
  exact le_trans (csInf_le ⟨0, by rintro _ ⟨W, _, rfl⟩; exact π.channelObj_nonneg W⟩
    ⟨W₀, hW₀, rfl⟩) (π.channelObj_le_one W₀)

lemma Packing.obj_le_channelObj {B : ℝ} (π : M.Packing B) {W : Channel M.Y M.T} (hW : W ∈ M.𝒲) :
    π.obj ≤ π.channelObj W :=
  csInf_le ⟨0, by rintro _ ⟨W', _, rfl⟩; exact π.channelObj_nonneg W'⟩ ⟨W, hW, rfl⟩

lemma Packing.le_obj {B : ℝ} (π : M.Packing B) {c : ℝ}
    (hc : ∀ W ∈ M.𝒲, c ≤ π.channelObj W) : c ≤ π.obj := by
  apply le_csInf (M.𝒲_nonempty.image _)
  rintro _ ⟨W, hW, rfl⟩
  exact hc W hW

end PackingLemmas

/-- The trivial empty-set packing, feasible for every `B > 0`. -/
noncomputable def trivialPacking {B : ℝ} (hB : 0 < B) : M.Packing B where
  a _ S := if S = ∅ then 1 else 0
  x _ S y := if S = ∅ then M.P y else 0
  a_nonneg _ S := by split_ifs <;> norm_num
  x_nonneg _ S y := by split_ifs; exact M.P_nonneg y; norm_num
  a_sum _ := by simp
  a_budget _ t := by
    have : ∑ S ∈ Finset.univ.filter (fun S : Finset M.T => t ∈ S),
        (if S = ∅ then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun S hS => ?_
      have ht : t ∈ S := (Finset.mem_filter.mp hS).2
      have hne : S ≠ ∅ := Finset.ne_empty_of_mem ht
      simp [hne]
    rw [this]
    exact inv_nonneg.mpr (le_of_lt hB)
  x_sum_y _ S := by split_ifs; exact M.P_sum; simp
  x_dom k S y := by
    split_ifs
    · simp only [one_mul]
      exact mul_le_of_le_one_left (M.P_nonneg y) (M.p_le_one k)
    · simp
  x_cover y := by
    have hfun : (fun k => ∑ S : Finset M.T, M.p k * (if S = ∅ then M.P y else 0)) =
        (fun k => M.p k * M.P y) := by
      ext k; simp
    rw [hfun]
    simpa [one_mul] using M.p_sum.mul_right (M.P y)

/-- The fractional packing value `V(B)`. -/
noncomputable def V (B : ℝ) : ℝ :=
  sSup (Set.range (fun π : M.Packing B => π.obj))

lemma V_nonneg {B : ℝ} (hB : 0 < B) : 0 ≤ M.V B := by
  have hne : (Set.range (fun π : M.Packing B => π.obj)).Nonempty :=
    ⟨(M.trivialPacking hB).obj, M.trivialPacking hB, rfl⟩
  have hbdd : BddAbove (Set.range (fun π : M.Packing B => π.obj)) :=
    ⟨1, by rintro _ ⟨π, rfl⟩; exact π.obj_le_one⟩
  exact le_trans (M.trivialPacking hB).obj_nonneg
    (le_csSup hbdd ⟨M.trivialPacking hB, rfl⟩)

lemma V_le_one {B : ℝ} (hB : 0 < B) : M.V B ≤ 1 := by
  have hne : (Set.range (fun π : M.Packing B => π.obj)).Nonempty :=
    ⟨(M.trivialPacking hB).obj, M.trivialPacking hB, rfl⟩
  exact csSup_le hne (by rintro _ ⟨π, rfl⟩; exact π.obj_le_one)

lemma Packing.obj_le_V {M : WatermarkModel} {B : ℝ} (π : M.Packing B) : π.obj ≤ M.V B :=
  le_csSup ⟨1, by rintro _ ⟨π', rfl⟩; exact π'.obj_le_one⟩ ⟨π, rfl⟩

lemma exists_packing_gt {B ε : ℝ} (hB : 0 < B) (hε : 0 < ε) :
    ∃ π : M.Packing B, M.V B - ε < π.obj := by
  have hne : (Set.range (fun π : M.Packing B => π.obj)).Nonempty :=
    ⟨(M.trivialPacking hB).obj, M.trivialPacking hB, rfl⟩
  have hlt : M.V B - ε < M.V B := by linarith
  obtain ⟨v, ⟨π, rfl⟩, hv⟩ := exists_lt_of_lt_csSup hne hlt
  exact ⟨π, hv⟩

/-- Monotonicity of `V(B)`: larger `B` means tighter budget, so smaller `V(B)`. -/
lemma V_antitone {B₁ B₂ : ℝ} (hB₁ : 0 < B₁) (hle : B₁ ≤ B₂) : M.V B₂ ≤ M.V B₁ := by
  have hB₂ : 0 < B₂ := lt_of_lt_of_le hB₁ hle
  have hne : (Set.range (fun π : M.Packing B₂ => π.obj)).Nonempty :=
    ⟨(M.trivialPacking hB₂).obj, M.trivialPacking hB₂, rfl⟩
  refine csSup_le hne ?_
  rintro _ ⟨π, rfl⟩
  let π' : M.Packing B₁ :=
    { a := π.a
      x := π.x
      a_nonneg := π.a_nonneg
      x_nonneg := π.x_nonneg
      a_sum := π.a_sum
      a_budget := fun k t => le_trans (π.a_budget k t) (inv_anti₀ hB₁ hle)
      x_sum_y := π.x_sum_y
      x_dom := π.x_dom
      x_cover := π.x_cover }
  exact π'.obj_le_V

/-- A `B`-feasible hypothesis test `w : Y → T → [0, 1]` with `∑_y P(y) w(y,t) ≤ B⁻¹`. -/
def IsFeasibleTest (B : ℝ) (w : M.Y → M.T → ℝ) : Prop :=
  (∀ y t, 0 ≤ w y t ∧ w y t ≤ 1) ∧ (∀ t, ∑ y : M.Y, M.P y * w y t ≤ B⁻¹)

/-- Channel-wise objective of a test `w`. -/
def testChannelObj (w : M.Y → M.T → ℝ) (W : Channel M.Y M.T) : ℝ :=
  ∑ y : M.Y, ∑ t : M.T, M.P y * W.prob y t * w y t

lemma testChannelObj_nonneg {w : M.Y → M.T → ℝ} (hw : ∀ y t, 0 ≤ w y t) (W : Channel M.Y M.T) :
    0 ≤ M.testChannelObj w W :=
  Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun t _ =>
    mul_nonneg (mul_nonneg (M.P_nonneg y) (W.nonneg y t)) (hw y t)

lemma testChannelObj_le_one {w : M.Y → M.T → ℝ} (hw : ∀ y t, w y t ≤ 1) (W : Channel M.Y M.T) :
    M.testChannelObj w W ≤ 1 := by
  calc M.testChannelObj w W
      ≤ ∑ y : M.Y, ∑ t : M.T, M.P y * W.prob y t * 1 :=
        Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun t _ =>
          mul_le_mul_of_nonneg_left (hw y t) (mul_nonneg (M.P_nonneg y) (W.nonneg y t))
    _ = ∑ y : M.Y, M.P y * ∑ t : M.T, W.prob y t := by simp [Finset.mul_sum]
    _ = 1 := by simp [W.sum_one, M.P_sum]

/-- Worst-channel objective of a test `w`. -/
noncomputable def testObj (w : M.Y → M.T → ℝ) : ℝ :=
  sInf (M.testChannelObj w '' M.𝒲)

lemma testObj_nonneg {w : M.Y → M.T → ℝ} (hw : ∀ y t, 0 ≤ w y t) : 0 ≤ M.testObj w := by
  apply Real.sInf_nonneg
  rintro _ ⟨W, _, rfl⟩
  exact M.testChannelObj_nonneg hw W

lemma testObj_le_one {w : M.Y → M.T → ℝ} (hw : ∀ y t, 0 ≤ w y t ∧ w y t ≤ 1) :
    M.testObj w ≤ 1 := by
  obtain ⟨W₀, hW₀⟩ := M.𝒲_nonempty
  exact le_trans (csInf_le ⟨0, by rintro _ ⟨W, _, rfl⟩; exact M.testChannelObj_nonneg (fun y t => (hw y t).1) W⟩
    ⟨W₀, hW₀, rfl⟩) (M.testChannelObj_le_one (fun y t => (hw y t).2) W₀)

lemma testObj_le_channelObj {w : M.Y → M.T → ℝ} (hw : ∀ y t, 0 ≤ w y t)
    {W : Channel M.Y M.T} (hW : W ∈ M.𝒲) : M.testObj w ≤ M.testChannelObj w W :=
  csInf_le ⟨0, by rintro _ ⟨W', _, rfl⟩; exact M.testChannelObj_nonneg hw W'⟩ ⟨W, hW, rfl⟩

lemma le_testObj {w : M.Y → M.T → ℝ} {c : ℝ}
    (hc : ∀ W ∈ M.𝒲, c ≤ M.testChannelObj w W) : c ≤ M.testObj w := by
  apply le_csInf (M.𝒲_nonempty.image _)
  rintro _ ⟨W, hW, rfl⟩
  exact hc W hW

/-- The unrestricted-key test value `U(B)`. -/
noncomputable def U (B : ℝ) : ℝ :=
  sSup (M.testObj '' {w | M.IsFeasibleTest B w})

lemma zero_isFeasibleTest {B : ℝ} (hB : 0 < B) : M.IsFeasibleTest B (fun _ _ => 0) :=
  ⟨fun _ _ => ⟨le_rfl, zero_le_one⟩, fun _ => by simp [inv_nonneg.mpr (le_of_lt hB)]⟩

lemma U_nonneg {B : ℝ} (hB : 0 < B) : 0 ≤ M.U B := by
  have hbdd : BddAbove (M.testObj '' {w | M.IsFeasibleTest B w}) :=
    ⟨1, by rintro _ ⟨w, hw, rfl⟩; exact M.testObj_le_one hw.1⟩
  exact le_trans (M.testObj_nonneg fun _ _ => le_rfl)
    (le_csSup hbdd ⟨fun _ _ => 0, M.zero_isFeasibleTest hB, rfl⟩)

lemma U_le_one {B : ℝ} (hB : 0 < B) : M.U B ≤ 1 := by
  have hne : (M.testObj '' {w | M.IsFeasibleTest B w}).Nonempty :=
    ⟨M.testObj (fun _ _ => 0), fun _ _ => 0, M.zero_isFeasibleTest hB, rfl⟩
  exact csSup_le hne (by rintro _ ⟨w, hw, rfl⟩; exact M.testObj_le_one hw.1)

lemma testObj_le_U {B : ℝ} {w : M.Y → M.T → ℝ} (hw : M.IsFeasibleTest B w) :
    M.testObj w ≤ M.U B :=
  le_csSup ⟨1, by rintro _ ⟨w', hw', rfl⟩; exact M.testObj_le_one hw'.1⟩ ⟨w, hw, rfl⟩

lemma U_antitone {B₁ B₂ : ℝ} (hB₁ : 0 < B₁) (hle : B₁ ≤ B₂) : M.U B₂ ≤ M.U B₁ := by
  have hB₂ : 0 < B₂ := lt_of_lt_of_le hB₁ hle
  have hne : (M.testObj '' {w | M.IsFeasibleTest B₂ w}).Nonempty :=
    ⟨M.testObj (fun _ _ => 0), fun _ _ => 0, M.zero_isFeasibleTest hB₂, rfl⟩
  refine csSup_le hne ?_
  rintro _ ⟨w, hw, rfl⟩
  exact M.testObj_le_U ⟨hw.1, fun t => le_trans (hw.2 t) (inv_anti₀ hB₁ hle)⟩

/-- Upper semicontinuity of `testObj` on the feasible set and compactness imply
that the maximum `U(B)` is attained by an optimal feasible test `w*`. -/
theorem exists_optimal_test {B : ℝ} (hB : 0 < B) :
    ∃ w, M.IsFeasibleTest B w ∧ M.testObj w = M.U B := by
  let S : Set (M.Y → M.T → ℝ) := {w | M.IsFeasibleTest B w}
  have hS_ne : S.Nonempty := ⟨fun _ _ => 0, M.zero_isFeasibleTest hB⟩
  have hS_compact : IsCompact S := by
    have hbox : IsCompact {w : M.Y → M.T → ℝ | ∀ y t, w y t ∈ Set.Icc (0 : ℝ) 1} := by
      have : {w : M.Y → M.T → ℝ | ∀ y t, w y t ∈ Set.Icc (0 : ℝ) 1} =
          Set.pi Set.univ (fun _ : M.Y => Set.pi Set.univ (fun _ : M.T => Set.Icc (0 : ℝ) 1)) := by
        ext w
        simp only [Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
      rw [this]
      exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
    have hclosed : IsClosed {w : M.Y → M.T → ℝ | ∀ t, ∑ y : M.Y, M.P y * w y t ≤ B⁻¹} := by
      have : {w : M.Y → M.T → ℝ | ∀ t, ∑ y : M.Y, M.P y * w y t ≤ B⁻¹} =
          ⋂ t : M.T, {w | ∑ y : M.Y, M.P y * w y t ≤ B⁻¹} := by
        ext w; simp
      rw [this]
      refine isClosed_iInter fun t => isClosed_le ?_ continuous_const
      fun_prop
    have hEq : S = {w | ∀ y t, w y t ∈ Set.Icc (0 : ℝ) 1} ∩
        {w | ∀ t, ∑ y : M.Y, M.P y * w y t ≤ B⁻¹} := by
      ext w; simp [S, IsFeasibleTest, Set.mem_Icc]
    rw [hEq]
    exact hbox.inter_right hclosed
  -- For each n, the superlevel set S_n = S ∩ {w | U(B) - 1/(n+1) ≤ testObj w} is nonempty,
  -- closed, compact, and decreasing.
  let F : ℕ → Set (M.Y → M.T → ℝ) := fun n =>
    S ∩ ⋂ W ∈ M.𝒲, {w | M.U B - (1 : ℝ) / ((n : ℝ) + 1) ≤ M.testChannelObj w W}
  have hF_closed : ∀ n, IsClosed (F n) := fun n => by
    refine hS_compact.isClosed.inter (isClosed_biInter fun W _ => ?_)
    refine isClosed_le continuous_const ?_
    unfold testChannelObj
    fun_prop
  have hF_compact : ∀ n, IsCompact (F n) := fun n =>
    hS_compact.of_isClosed_subset (hF_closed n) Set.inter_subset_left
  have hF_ne : ∀ n, (F n).Nonempty := fun n => by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hlt : M.U B - 1 / ((n : ℝ) + 1) < M.U B := by linarith
    obtain ⟨v, ⟨w, hw, rfl⟩, hv⟩ := exists_lt_of_lt_csSup (hS_ne.image _) hlt
    refine ⟨w, hw, Set.mem_iInter₂.mpr fun W hW => ?_⟩
    exact le_trans (le_of_lt hv) (M.testObj_le_channelObj (fun y t => (hw.1 y t).1) hW)
  have hF_anti : ∀ i : ℕ, F (i + 1) ⊆ F i := fun i w ⟨hwS, hwW⟩ => by
    refine ⟨hwS, Set.mem_iInter₂.mpr fun W hW => ?_⟩
    have h1 : M.U B - (1 : ℝ) / (((i + 1 : ℕ) : ℝ) + 1) ≤ M.testChannelObj w W :=
      Set.mem_iInter₂.mp hwW W hW
    have hle : (1 : ℝ) / (((i + 1 : ℕ) : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) := by
      gcongr
      exact_mod_cast Nat.le_succ i
    show M.U B - (1 : ℝ) / ((i : ℝ) + 1) ≤ M.testChannelObj w W
    linarith
  obtain ⟨w, hw⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    F hF_anti hF_ne (hF_compact 0) hF_closed
  have hw0 := Set.mem_iInter.mp hw 0
  have hwS : M.IsFeasibleTest B w := hw0.1
  refine ⟨w, hwS, le_antisymm (M.testObj_le_U hwS) ?_⟩
  refine M.le_testObj fun W hW => ?_
  by_contra hlt
  push Not at hlt
  have hdiff : 0 < M.U B - M.testChannelObj w W := sub_pos.mpr hlt
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hdiff
  have hmem : M.U B - (1 : ℝ) / ((n : ℝ) + 1) ≤ M.testChannelObj w W :=
    Set.mem_iInter₂.mp (Set.mem_iInter.mp hw n).2 W hW
  linarith

end WatermarkModel

end InfoTheory.PaperProofs.WatermarkPacking
