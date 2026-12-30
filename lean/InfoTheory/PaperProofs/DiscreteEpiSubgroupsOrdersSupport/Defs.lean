import InfoTheory.Core
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Shared Definitions for Quantitative Discrete EPIs Across Subgroups and Orders

Core discrete probability definitions on arbitrary additive abelian groups `G`:
probability mass functions `GroupPMF G`, convolutions `groupConv` and `groupConvPow`,
pushforwards `groupMap`, Shannon entropy `groupEntropy`, total variation `groupTV`,
shift TV `shiftTV` and `multiShiftTV`, binary entropy `binEnt`, and the Gaussian
monotonicity benchmark `bSeq n = (1/2) * log ((n + 1) / n)`.
-/

namespace InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport

open scoped BigOperators Topology

/-- A discrete probability mass function on a type `α`. -/
structure GroupPMF (α : Type*) where
  pmf : α → ℝ
  nonneg : ∀ x, 0 ≤ pmf x
  summable : Summable pmf
  tsum_one : ∑' x, pmf x = 1

namespace GroupPMF

variable {α β : Type*}

lemma le_one (P : GroupPMF α) (x : α) : P.pmf x ≤ 1 := by
  have h := P.summable.le_tsum x (fun y _ => P.nonneg y)
  linarith [P.tsum_one]

/-- Support `{x | 0 < P.pmf x}` of a discrete PMF. -/
def support (P : GroupPMF α) : Set α := {x | 0 < P.pmf x}

/-- Finite support predicate. -/
def HasFiniteSupport (P : GroupPMF α) : Prop := P.support.Finite

lemma mem_support_iff (P : GroupPMF α) (x : α) : x ∈ P.support ↔ 0 < P.pmf x := Iff.rfl

lemma pmf_eq_zero_of_not_mem_support (P : GroupPMF α) {x : α} (hx : x ∉ P.support) :
    P.pmf x = 0 :=
  le_antisymm (not_lt.mp hx) (P.nonneg x)

lemma support_countable (P : GroupPMF α) : P.support.Countable := by
  have h := P.summable.countable_support
  refine h.mono ?_
  intro x hx
  exact ne_of_gt hx

/-- Dirac mass at `a`. -/
noncomputable def dirac [DecidableEq α] (a : α) : GroupPMF α where
  pmf x := if x = a then 1 else 0
  nonneg x := by split_ifs <;> norm_num
  summable := summable_of_ne_finset_zero (s := {a}) fun x hx => by
    simp only [Finset.mem_singleton] at hx
    simp [hx]
  tsum_one := by simp

/-- Convert between `GroupPMF ℤ` and `InfoTheory.IntProbDist`. -/
def toIntProbDist (P : GroupPMF ℤ) : IntProbDist where
  pmf := P.pmf
  nonneg := P.nonneg
  summable := P.summable
  tsum_one := P.tsum_one

def ofIntProbDist (P : IntProbDist) : GroupPMF ℤ where
  pmf := P.pmf
  nonneg := P.nonneg
  summable := P.summable
  tsum_one := P.tsum_one

/-- Entropy summand `x ↦ -x log x` (with `0` for `x ≤ 0`). -/
noncomputable def entTerm (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else -x * Real.log x

lemma entTerm_eq_negMulLog {x : ℝ} (hx : 0 ≤ x) : entTerm x = Real.negMulLog x := by
  unfold entTerm Real.negMulLog
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp
  · simp [not_le.mpr hpos]

lemma entTerm_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ entTerm x := by
  unfold entTerm
  split_ifs with h
  · exact le_rfl
  · have hpos : 0 < x := lt_of_not_ge h
    have hlog : Real.log x ≤ 0 := Real.log_nonpos hx0 hx1
    nlinarith

lemma entTerm_zero : entTerm 0 = 0 := by simp [entTerm]
lemma entTerm_one : entTerm 1 = 0 := by simp [entTerm]

/-- Finite-entropy predicate for `GroupPMF`. -/
def HasFiniteEntropy (P : GroupPMF α) : Prop :=
  Summable (fun x => entTerm (P.pmf x))

/-- Shannon entropy (in nats) of a discrete PMF. -/
noncomputable def entropy (P : GroupPMF α) : ℝ :=
  ∑' x, entTerm (P.pmf x)

lemma entropy_nonneg (P : GroupPMF α) : 0 ≤ P.entropy :=
  tsum_nonneg fun x => entTerm_nonneg (P.nonneg x) (P.le_one x)

lemma entropy_eq_intEntropy (P : GroupPMF ℤ) : P.entropy = intEntropy P.toIntProbDist := rfl

lemma hasFiniteEntropy_iff_int (P : GroupPMF ℤ) :
    P.HasFiniteEntropy ↔ HasFiniteIntEntropy P.toIntProbDist := Iff.rfl

lemma hasFiniteEntropy_of_finite_support (P : GroupPMF α) (hfin : P.HasFiniteSupport) :
    P.HasFiniteEntropy := by
  refine summable_of_ne_finset_zero (s := hfin.toFinset) ?_
  intro x hx
  have hx' : x ∉ P.support := hfin.mem_toFinset.not.mp hx
  rw [P.pmf_eq_zero_of_not_mem_support hx', entTerm_zero]

lemma entropy_eq_finset_sum (P : GroupPMF α) {s : Finset α}
    (hs : ∀ x, x ∉ s → P.pmf x = 0) :
    P.entropy = ∑ x ∈ s, entTerm (P.pmf x) := by
  unfold entropy
  exact tsum_eq_sum fun x hx => by rw [hs x hx, entTerm_zero]

/-- Binary Shannon entropy `h₂(u)` in nats. -/
noncomputable def binEnt (u : ℝ) : ℝ :=
  entTerm u + entTerm (1 - u)

lemma binEnt_nonneg {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : 0 ≤ binEnt u :=
  add_nonneg (entTerm_nonneg hu0 hu1) (entTerm_nonneg (by linarith) (by linarith))

lemma binEnt_symm (u : ℝ) : binEnt (1 - u) = binEnt u := by
  unfold binEnt
  rw [sub_sub_cancel, add_comm]

lemma binEnt_zero : binEnt 0 = 0 := by simp [binEnt, entTerm_zero, entTerm_one]
lemma binEnt_one : binEnt 1 = 0 := by simp [binEnt, entTerm_zero, entTerm_one]

lemma binEnt_half : binEnt (1 / 2) = Real.log 2 := by
  unfold binEnt entTerm
  have h1 : ¬ ((1 / 2 : ℝ) ≤ 0) := by norm_num
  have h2 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h2, ite_eq_right_iff.mpr (fun h => absurd h h1)]
  rw [Real.log_div one_ne_zero two_ne_zero, Real.log_one]
  ring

/-- Total variation distance `TV(P, Q) = (1/2) ∑_x |P(x) - Q(x)|`. -/
noncomputable def tvDist (P Q : GroupPMF α) : ℝ :=
  (1 / 2 : ℝ) * ∑' x, |P.pmf x - Q.pmf x|

lemma summable_abs_sub (P Q : GroupPMF α) :
    Summable (fun x => |P.pmf x - Q.pmf x|) := by
  refine Summable.of_nonneg_of_le (fun x => abs_nonneg _) (fun x => ?_) (P.summable.add Q.summable)
  calc |P.pmf x - Q.pmf x| ≤ |P.pmf x| + |Q.pmf x| := abs_sub _ _
    _ = P.pmf x + Q.pmf x := by rw [abs_of_nonneg (P.nonneg x), abs_of_nonneg (Q.nonneg x)]

lemma tvDist_nonneg (P Q : GroupPMF α) : 0 ≤ tvDist P Q := by
  unfold tvDist
  exact mul_nonneg (by norm_num) (tsum_nonneg fun _ => abs_nonneg _)

lemma tvDist_le_one (P Q : GroupPMF α) : tvDist P Q ≤ 1 := by
  unfold tvDist
  have hle : ∑' x, |P.pmf x - Q.pmf x| ≤ ∑' x, (P.pmf x + Q.pmf x) :=
    (summable_abs_sub P Q).tsum_le_tsum (fun x => by
      calc |P.pmf x - Q.pmf x| ≤ |P.pmf x| + |Q.pmf x| := abs_sub _ _
        _ = P.pmf x + Q.pmf x := by rw [abs_of_nonneg (P.nonneg x), abs_of_nonneg (Q.nonneg x)])
      (P.summable.add Q.summable)
  rw [P.summable.tsum_add Q.summable, P.tsum_one, Q.tsum_one] at hle
  linarith

/-- Pushforward of a `GroupPMF` along any map `f : α → β`. -/
noncomputable def map (f : α → β) (P : GroupPMF α) : GroupPMF β := by
  classical
  exact {
    pmf := fun y => ∑' x : α, if f x = y then P.pmf x else 0
    nonneg := fun y => tsum_nonneg fun x => by split_ifs <;> [exact P.nonneg x; exact le_rfl]
    summable := by
      have hcomp : Summable (fun p : (y : β) × ↑{x : α | f x = y} => P.pmf p.2.1) := by
        let e : α ≃ (y : β) × ↑{x : α | f x = y} :=
          { toFun := fun x => ⟨f x, ⟨x, rfl⟩⟩
            invFun := fun p => p.2.1
            left_inv := fun _ => rfl
            right_inv := fun ⟨y, ⟨x, hx⟩⟩ => by subst hx; rfl }
        exact (e.summable_iff).mp P.summable
      have hsigma : Summable (fun y : β => ∑' x : ↑{x : α | f x = y}, P.pmf x.1) :=
        hcomp.sigma
      refine hsigma.congr fun y => ?_
      have hsub := tsum_subtype ({x : α | f x = y}) P.pmf
      simpa [Set.indicator] using hsub
    tsum_one := by
      let e : α ≃ (y : β) × ↑{x : α | f x = y} :=
        { toFun := fun x => ⟨f x, ⟨x, rfl⟩⟩
          invFun := fun p => p.2.1
          left_inv := fun _ => rfl
          right_inv := fun ⟨y, ⟨x, hx⟩⟩ => by subst hx; rfl }
      have hcomp : Summable (fun p : (y : β) × ↑{x : α | f x = y} => P.pmf p.2.1) :=
        (e.summable_iff).mp P.summable
      have h1 : (∑' y : β, ∑' x : α, if f x = y then P.pmf x else 0) =
          ∑' y : β, ∑' x : ↑{x : α | f x = y}, P.pmf x.1 := by
        refine tsum_congr fun y => ?_
        have hsub := tsum_subtype ({x : α | f x = y}) P.pmf
        simpa [Set.indicator] using hsub.symm
      rw [h1, ← hcomp.tsum_sigma' hcomp.sigma_factor]
      have h2 : (∑' p : (y : β) × ↑{x : α | f x = y}, P.pmf p.2.1) = ∑' x : α, P.pmf x :=
        (e.tsum_eq (fun p => P.pmf p.2.1)).symm
      rw [h2, P.tsum_one]
  }

/-- Pushforward along a map injective on `P.support` preserves entropy. -/
lemma entropy_map_of_injOn (f : α → β) (P : GroupPMF α)
    (hinj : Set.InjOn f P.support) :
    (P.map f).entropy = P.entropy := by
  classical
  have hpmf : ∀ x ∈ P.support, (P.map f).pmf (f x) = P.pmf x := by
    intro x hx
    change (∑' x' : α, if f x' = f x then P.pmf x' else 0) = P.pmf x
    rw [tsum_eq_single x]
    · simp
    · intro x' hx'
      split_ifs with hfx
      · by_contra hne
        have hx's : x' ∈ P.support := lt_of_le_of_ne (P.nonneg x') (Ne.symm hne)
        exact hx' (hinj hx's hx hfx)
      · rfl
  have hzero : ∀ y : β, y ∉ f '' P.support → (P.map f).pmf y = 0 := by
    intro y hy
    change (∑' x' : α, if f x' = y then P.pmf x' else 0) = 0
    have hall : ∀ x' : α, (if f x' = y then P.pmf x' else 0) = 0 := by
      intro x'
      split_ifs with hfx
      · by_contra hne
        have hx's : x' ∈ P.support := lt_of_le_of_ne (P.nonneg x') (Ne.symm hne)
        exact hy ⟨x', hx's, hfx⟩
      · rfl
    simp [hall]
  have hL : (P.map f).entropy = ∑' y : f '' P.support, entTerm ((P.map f).pmf y.1) := by
    unfold entropy
    rw [← tsum_subtype_eq_of_support_subset (s := f '' P.support)]
    intro y hy
    by_contra hnot
    exact hy (by dsimp only; rw [hzero y hnot, entTerm_zero])
  have hR : P.entropy = ∑' x : P.support, entTerm (P.pmf x.1) := by
    unfold entropy
    rw [← tsum_subtype_eq_of_support_subset (s := P.support)]
    intro x hx
    by_contra hnot
    exact hx (by dsimp only; rw [P.pmf_eq_zero_of_not_mem_support hnot, entTerm_zero])
  rw [hL, hR]
  let e : P.support ≃ f '' P.support := Equiv.Set.imageOfInjOn f P.support hinj
  rw [← e.tsum_eq (fun y => entTerm ((P.map f).pmf y.1))]
  refine tsum_congr fun x => ?_
  change entTerm ((P.map f).pmf (f x.1)) = entTerm (P.pmf x.1)
  rw [hpmf x.1 x.2]

/-- Product of two independent discrete PMFs. -/
noncomputable def prod (P : GroupPMF α) (Q : GroupPMF β) : GroupPMF (α × β) where
  pmf p := P.pmf p.1 * Q.pmf p.2
  nonneg p := mul_nonneg (P.nonneg p.1) (Q.nonneg p.2)
  summable := P.summable.mul_of_nonneg Q.summable P.nonneg Q.nonneg
  tsum_one := by
    rw [tsum_mul_tsum_of_summable_norm (P.summable.norm) (Q.summable.norm) |>.symm]
    rw [P.tsum_one, Q.tsum_one, mul_one]

/-- Convolution of two PMFs on an additive group `G`. -/
noncomputable def conv {G : Type*} [AddCommGroup G] (P Q : GroupPMF G) : GroupPMF G :=
  (P.prod Q).map (fun p => p.1 + p.2)

lemma conv_pmf_eq {G : Type*} [AddCommGroup G] (P Q : GroupPMF G) (z : G) :
    (P.conv Q).pmf z = ∑' x : G, P.pmf x * Q.pmf (z - x) := by
  classical
  change (∑' p : G × G, if p.1 + p.2 = z then P.pmf p.1 * Q.pmf p.2 else 0) = _
  let e : G × G ≃ G × G :=
    { toFun := fun p => (p.1, p.1 + p.2)
      invFun := fun p => (p.1, p.2 - p.1)
      left_inv := fun ⟨a, b⟩ => by simp
      right_inv := fun ⟨a, b⟩ => by simp }
  rw [← e.symm.tsum_eq]
  simp only [e, Equiv.coe_fn_symm_mk, add_sub_cancel]
  have hsumm : Summable (fun p : G × G => if p.2 = z then P.pmf p.1 * Q.pmf (p.2 - p.1) else 0) := by
    have hprod : Summable (fun p : G × G => P.pmf p.1 * Q.pmf (p.2 - p.1)) := by
      exact (e.symm.summable_iff).mpr (P.prod Q).summable
    refine Summable.of_nonneg_of_le (fun p => by split_ifs <;> [exact mul_nonneg (P.nonneg _) (Q.nonneg _); exact le_rfl])
      (fun p => by split_ifs <;> [exact le_rfl; exact mul_nonneg (P.nonneg _) (Q.nonneg _)]) hprod
  rw [hsumm.tsum_prod]
  refine tsum_congr fun x => ?_
  rw [tsum_eq_single z]
  · simp
  · intro y hy; simp [hy]

/-- `n`-fold convolution power of a PMF on an additive commutative group `G`. -/
noncomputable def convPow {G : Type*} [AddCommGroup G] [DecidableEq G] (P : GroupPMF G) :
    ℕ → GroupPMF G
  | 0 => dirac 0
  | n + 1 => (convPow P n).conv P

/-- Gaussian monotonicity benchmark `b_n = (1/2) ln((n+1)/n)`. -/
noncomputable def bSeq (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (((n : ℝ) + 1) / (n : ℝ))

/-- Entropy increment `δ_n(P) = H(S_{n+1}) - H(S_n)`. -/
noncomputable def deltaSeq {G : Type*} [AddCommGroup G] [DecidableEq G]
    (P : GroupPMF G) (n : ℕ) : ℝ :=
  (P.convPow (n + 1)).entropy - (P.convPow n).entropy

/-- Shift total variation `τ_r(W) = TV(W, W + r)` on `ℤ`. -/
noncomputable def shiftTV (P : GroupPMF ℤ) (r : ℤ) : ℝ :=
  tvDist P (P.map (· + r))

/-- Multi-shift diameter `θ_n(W, r) = max_{1 ≤ ℓ ≤ n} τ_{ℓ r}(W)` on `ℤ`. -/
noncomputable def multiShiftTV (P : GroupPMF ℤ) (n : ℕ) (r : ℤ) : ℝ :=
  (Finset.Icc (1 : ℕ) n).fold max 0 (fun ℓ : ℕ => shiftTV P ((ℓ : ℤ) * r))

lemma shiftTV_le_multiShiftTV (P : GroupPMF ℤ) {n ℓ : ℕ} (h1 : 1 ≤ ℓ) (hn : ℓ ≤ n) (r : ℤ) :
    shiftTV P ((ℓ : ℤ) * r) ≤ multiShiftTV P n r := by
  have hmem : ℓ ∈ Finset.Icc (1 : ℕ) n := Finset.mem_Icc.mpr ⟨h1, hn⟩
  have h : (0 : ℝ) ≤ multiShiftTV P n r ∧
      ∀ x ∈ Finset.Icc (1 : ℕ) n, shiftTV P ((x : ℤ) * r) ≤ multiShiftTV P n r := by
    rw [← Finset.fold_max_le]
    exact le_rfl
  exact h.2 ℓ hmem

lemma multiShiftTV_le_iff (P : GroupPMF ℤ) {n : ℕ} (r : ℤ) {c : ℝ} (hc : 0 ≤ c) :
    multiShiftTV P n r ≤ c ↔ ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ n → shiftTV P ((ℓ : ℤ) * r) ≤ c := by
  unfold multiShiftTV
  rw [Finset.fold_max_le]
  simp only [Finset.mem_Icc, and_imp, hc, true_and]

end GroupPMF

end InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
