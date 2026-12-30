import InfoTheory.Core
import InfoTheory.Bridge
import InfoTheory.Known.Certificates.BroadcastChannel
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Core Definitions for Broadcast Channel Corner-Point Duality

Defines the row-class quotient `RowClass W`, canonical map `kappa W : X → RowClass W`,
reduced channel `reducedCh W : DMC (RowClass W) Y₁`, the probability simplex embedding
`simplex X ⊆ (X → ℝ)`, upper concave and lower convex envelopes `concaveEnv` / `convexEnv`,
the single-letter functionals `gFunc`, `f12Func`, `f2KFunc`, `DFunc`, `GKFunc`,
the corner dual curve `psiCurve`, `mStar`, and the three corner capacities
`cornerCap`, `cornerMarton`, `cornerUV`.
-/

open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.BroadcastChannelCornerDuality

open InfoTheory InfoTheory.Bridge InfoTheory.Known InfoTheory.Known.Operational

/-! ### Simplex embedding and compactness in `X → ℝ` -/

/-- The probability simplex as a subset of `X → ℝ`. -/
def simplex (X : Type*) [Fintype X] : Set (X → ℝ) :=
  { p | (∀ x, 0 ≤ p x) ∧ ∑ x : X, p x = 1 }

/-- Embed `ProbDist X` into `X → ℝ`. -/
def toVec {X : Type*} [Fintype X] (P : ProbDist X) : X → ℝ := P.pmf

/-- Construct a `ProbDist X` from a point in `simplex X`. -/
def ofSimplex {X : Type*} [Fintype X] {p : X → ℝ} (hp : p ∈ simplex X) : ProbDist X where
  pmf := p
  nonneg := hp.1
  sum_one := hp.2

lemma toVec_mem_simplex {X : Type*} [Fintype X] (P : ProbDist X) : toVec P ∈ simplex X :=
  ⟨P.nonneg, P.sum_one⟩

lemma ofSimplex_toVec {X : Type*} [Fintype X] (P : ProbDist X) :
    ofSimplex (toVec_mem_simplex P) = P := by
  cases P; rfl

lemma toVec_ofSimplex {X : Type*} [Fintype X] {p : X → ℝ} (hp : p ∈ simplex X) :
    toVec (ofSimplex hp) = p := rfl

lemma probDist_eq_of_toVec {X : Type*} [Fintype X] {P Q : ProbDist X}
    (h : toVec P = toVec Q) : P = Q := by
  cases P; cases Q; cases h; rfl

lemma convex_simplex (X : Type*) [Fintype X] : Convex ℝ (simplex X) := by
  intro p hp q hq a b ha hb hab
  refine ⟨fun x => add_nonneg (mul_nonneg ha (hp.1 x)) (mul_nonneg hb (hq.1 x)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hp.2, hq.2, mul_one, hab]

lemma isClosed_simplex (X : Type*) [Fintype X] : IsClosed (simplex X) := by
  have h1 : IsClosed { p : X → ℝ | ∀ x, 0 ≤ p x } := by
    rw [show { p : X → ℝ | ∀ x, 0 ≤ p x } = ⋂ x : X, { p : X → ℝ | 0 ≤ p x } by ext; simp]
    exact isClosed_iInter fun x => isClosed_le continuous_const (continuous_apply x)
  have h2 : IsClosed { p : X → ℝ | ∑ x : X, p x = 1 } :=
    isClosed_eq (by fun_prop) continuous_const
  exact h1.inter h2

lemma isCompact_simplex (X : Type*) [Fintype X] : IsCompact (simplex X) := by
  refine IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun _ : X => isCompact_Icc (a := (0 : ℝ)) (b := 1))
    (isClosed_simplex X) ?_
  intro p hp x _
  refine ⟨hp.1 x, ?_⟩
  calc p x ≤ ∑ y : X, p y :=
        Finset.single_le_sum (fun y _ => hp.1 y) (Finset.mem_univ x)
    _ = 1 := hp.2

lemma simplex_nonempty (X : Type*) [Fintype X] [Nonempty X] : (simplex X).Nonempty :=
  ⟨toVec ProbDist.uniform, toVec_mem_simplex _⟩

/-- Convex combination of two `ProbDist`s. -/
def ProbDist.mix {X : Type*} [Fintype X] (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (P Q : ProbDist X) : ProbDist X where
  pmf x := t * P.pmf x + (1 - t) * Q.pmf x
  nonneg x := add_nonneg (mul_nonneg ht0 (P.nonneg x)) (mul_nonneg (by linarith) (Q.nonneg x))
  sum_one := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, P.sum_one, Q.sum_one]
    ring

/-! ### Row-class equivalence and reduced channel `A : K → Y₁` -/

/-- Row-class equivalence on `X`: `x ∼₁ x'` iff `W₁(· | x) = W₁(· | x')`. -/
def rowClassSetoid {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W : BroadcastChannel X Y₁ Y₂) : Setoid X where
  r x x' := ∀ y₁ : Y₁, (marginalFst W).trans x y₁ = (marginalFst W).trans x' y₁
  iseqv := ⟨fun _ _ => rfl, fun h y => (h y).symm, fun h1 h2 y => (h1 y).trans (h2 y)⟩

/-- The set of row equivalence classes `K = X / ∼₁`. -/
def RowClass {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W : BroadcastChannel X Y₁ Y₂) : Type _ :=
  Quotient (rowClassSetoid W)

noncomputable instance rowClassDecidableEq {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W : BroadcastChannel X Y₁ Y₂) : DecidableEq (RowClass W) :=
  Classical.decEq _

noncomputable instance rowClassFintype {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W : BroadcastChannel X Y₁ Y₂) : Fintype (RowClass W) := by
  classical
  exact Quotient.fintype (rowClassSetoid W)

instance rowClassNonempty {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    [Nonempty X] (W : BroadcastChannel X Y₁ Y₂) : Nonempty (RowClass W) :=
  ⟨Quotient.mk (rowClassSetoid W) (Classical.arbitrary X)⟩

/-- Canonical quotient map `κ : X → K`. -/
def kappa {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W : BroadcastChannel X Y₁ Y₂) : X → RowClass W :=
  Quotient.mk (rowClassSetoid W)

lemma kappa_surjective {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W : BroadcastChannel X Y₁ Y₂) : Function.Surjective (kappa W) :=
  Quotient.mk_surjective

lemma kappa_eq_iff {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W : BroadcastChannel X Y₁ Y₂) (x x' : X) :
    kappa W x = kappa W x' ↔ ∀ y₁, (marginalFst W).trans x y₁ = (marginalFst W).trans x' y₁ :=
  Quotient.eq

/-- The reduced receiver-1 channel `A : K → Y₁` with pairwise distinct rows. -/
def reducedCh {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W : BroadcastChannel X Y₁ Y₂) : DMC (RowClass W) Y₁ where
  trans k y₁ := Quotient.liftOn k (fun x => (marginalFst W).trans x y₁) (fun _ _ h => h y₁)
  nonneg k y₁ := Quotient.inductionOn k fun x => (marginalFst W).nonneg x y₁
  sum_one k := Quotient.inductionOn k fun x => (marginalFst W).sum_one x

lemma reducedCh_trans_kappa {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W : BroadcastChannel X Y₁ Y₂) (x : X) (y₁ : Y₁) :
    (reducedCh W).trans (kappa W x) y₁ = (marginalFst W).trans x y₁ := rfl

lemma reducedCh_injective {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W : BroadcastChannel X Y₁ Y₂) :
    Function.Injective (fun k : RowClass W => (reducedCh W).trans k) := by
  intro k₁ k₂ h
  induction k₁ using Quotient.inductionOn with
  | h x₁ =>
    induction k₂ using Quotient.inductionOn with
    | h x₂ =>
      exact Quotient.sound fun y₁ => congr_fun h y₁

lemma marginalFst_eq_dmcPrecomp_reducedCh {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W : BroadcastChannel X Y₁ Y₂) :
    marginalFst W = dmcPrecomp (reducedCh W) (kappa W) := by
  unfold dmcPrecomp
  cases h : marginalFst W with
  | mk trans nonneg sum_one =>
    congr 1
    funext x y₁
    rw [reducedCh_trans_kappa, h]

lemma marginalFst_mutualInfo_eq_reducedCh {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W : BroadcastChannel X Y₁ Y₂) (p : ProbDist X) :
    (marginalFst W).mutualInfo p = (reducedCh W).mutualInfo (p.map (kappa W)) := by
  rw [marginalFst_eq_dmcPrecomp_reducedCh W]
  exact dmcPrecomp_mutualInfo_eq (reducedCh W) p (kappa W)

/-! ### Upper concave and lower convex envelopes on `ProbDist X` -/

/-- Upper concave envelope `Cav(f)(p)` of `f : ProbDist X → ℝ` via finite convex combinations. -/
noncomputable def concaveEnv {X : Type*} [Fintype X]
    (f : ProbDist X → ℝ) (p : ProbDist X) : ℝ :=
  sSup { v : ℝ | ∃ (r : ℕ) (w : Fin r → ℝ) (q : Fin r → ProbDist X),
    (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧
    (∀ x, ∑ j, w j * (q j).pmf x = p.pmf x) ∧
    v = ∑ j, w j * f (q j) }

/-- Lower convex envelope `Vex(f)(p) = -Cav(-f)(p)`. -/
noncomputable def convexEnv {X : Type*} [Fintype X]
    (f : ProbDist X → ℝ) (p : ProbDist X) : ℝ :=
  -concaveEnv (fun q => -f q) p

lemma concaveEnv_set_nonempty {X : Type*} [Fintype X]
    (f : ProbDist X → ℝ) (p : ProbDist X) :
    { v : ℝ | ∃ (r : ℕ) (w : Fin r → ℝ) (q : Fin r → ProbDist X),
      (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧
      (∀ x, ∑ j, w j * (q j).pmf x = p.pmf x) ∧
      v = ∑ j, w j * f (q j) }.Nonempty :=
  ⟨f p, 1, fun _ => 1, fun _ => p, fun _ => zero_le_one, by simp, fun x => by simp, by simp⟩

lemma concaveEnv_set_bddAbove {X : Type*} [Fintype X]
    {f : ProbDist X → ℝ} (hf : BddAbove (Set.range f)) (p : ProbDist X) :
    BddAbove { v : ℝ | ∃ (r : ℕ) (w : Fin r → ℝ) (q : Fin r → ProbDist X),
      (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧
      (∀ x, ∑ j, w j * (q j).pmf x = p.pmf x) ∧
      v = ∑ j, w j * f (q j) } := by
  obtain ⟨M, hM⟩ := hf
  refine ⟨M, ?_⟩
  rintro v ⟨r, w, q, hw0, hw1, -, rfl⟩
  calc ∑ j, w j * f (q j)
      ≤ ∑ j, w j * M := Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hM ⟨q j, rfl⟩) (hw0 j)
    _ = (∑ j, w j) * M := (Finset.sum_mul _ _ _).symm
    _ = M := by rw [hw1, one_mul]

lemma le_concaveEnv {X : Type*} [Fintype X]
    {f : ProbDist X → ℝ} (hf : BddAbove (Set.range f)) (p : ProbDist X) :
    f p ≤ concaveEnv f p :=
  le_csSup (concaveEnv_set_bddAbove hf p)
    ⟨1, fun _ => 1, fun _ => p, fun _ => zero_le_one, by simp, fun x => by simp, by simp⟩

lemma convexComb_le_concaveEnv {X : Type*} [Fintype X]
    {f : ProbDist X → ℝ} (hf : BddAbove (Set.range f)) (p : ProbDist X)
    {r : ℕ} (w : Fin r → ℝ) (q : Fin r → ProbDist X)
    (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1)
    (hmean : ∀ x, ∑ j, w j * (q j).pmf x = p.pmf x) :
    ∑ j, w j * f (q j) ≤ concaveEnv f p :=
  le_csSup (concaveEnv_set_bddAbove hf p) ⟨r, w, q, hw0, hw1, hmean, rfl⟩

lemma concaveEnv_le_const {X : Type*} [Fintype X]
    {f : ProbDist X → ℝ} {M : ℝ} (hM : ∀ q, f q ≤ M) (p : ProbDist X) :
    concaveEnv f p ≤ M := by
  refine csSup_le (concaveEnv_set_nonempty f p) ?_
  rintro v ⟨r, w, q, hw0, hw1, -, rfl⟩
  calc ∑ j, w j * f (q j)
      ≤ ∑ j, w j * M := Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hM (q j)) (hw0 j)
    _ = (∑ j, w j) * M := (Finset.sum_mul _ _ _).symm
    _ = M := by rw [hw1, one_mul]

lemma concaveEnv_mono {X : Type*} [Fintype X]
    {f g : ProbDist X → ℝ} (hg : BddAbove (Set.range g))
    (hfg : ∀ q, f q ≤ g q) (p : ProbDist X) :
    concaveEnv f p ≤ concaveEnv g p := by
  refine csSup_le (concaveEnv_set_nonempty f p) ?_
  rintro v ⟨r, w, q, hw0, hw1, hmean, rfl⟩
  calc ∑ j, w j * f (q j)
      ≤ ∑ j, w j * g (q j) := Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hfg (q j)) (hw0 j)
    _ ≤ concaveEnv g p := convexComb_le_concaveEnv hg p w q hw0 hw1 hmean

lemma convexEnv_le {X : Type*} [Fintype X]
    {f : ProbDist X → ℝ} (hf : BddBelow (Set.range f)) (p : ProbDist X) :
    convexEnv f p ≤ f p := by
  have hneg : BddAbove (Set.range fun q => -f q) := by
    obtain ⟨m, hm⟩ := hf
    exact ⟨-m, by rintro _ ⟨q, rfl⟩; exact neg_le_neg (hm ⟨q, rfl⟩)⟩
  have h := le_concaveEnv hneg p
  unfold convexEnv; linarith

lemma convexEnv_le_convexComb {X : Type*} [Fintype X]
    {f : ProbDist X → ℝ} (hf : BddBelow (Set.range f)) (p : ProbDist X)
    {r : ℕ} (w : Fin r → ℝ) (q : Fin r → ProbDist X)
    (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1)
    (hmean : ∀ x, ∑ j, w j * (q j).pmf x = p.pmf x) :
    convexEnv f p ≤ ∑ j, w j * f (q j) := by
  have hneg : BddAbove (Set.range fun q => -f q) := by
    obtain ⟨m, hm⟩ := hf
    exact ⟨-m, by rintro _ ⟨q, rfl⟩; exact neg_le_neg (hm ⟨q, rfl⟩)⟩
  have h := convexComb_le_concaveEnv hneg p w q hw0 hw1 hmean
  simp only [mul_neg, Finset.sum_neg_distrib] at h
  unfold convexEnv; linarith

lemma affine_le_convexEnv {X : Type*} [Fintype X]
    {f : ProbDist X → ℝ} (c : X → ℝ)
    (hle : ∀ q : ProbDist X, ∑ x, c x * q.pmf x ≤ f q) (p : ProbDist X) :
    ∑ x, c x * p.pmf x ≤ convexEnv f p := by
  unfold convexEnv
  rw [le_neg]
  refine csSup_le (concaveEnv_set_nonempty (fun q => -f q) p) ?_
  rintro v ⟨r, w, q, hw0, hw1, hmean, rfl⟩
  have h1 : ∑ j, w j * (-f (q j)) ≤ ∑ j, w j * (-(∑ x, c x * (q j).pmf x)) :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (neg_le_neg (hle (q j))) (hw0 j)
  have h2 : ∑ j, w j * (-(∑ x, c x * (q j).pmf x)) = -(∑ x, c x * p.pmf x) := by
    simp_rw [mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← hmean x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  linarith

lemma concaveEnv_le_affine {X : Type*} [Fintype X]
    {f : ProbDist X → ℝ} (c : X → ℝ)
    (hle : ∀ q : ProbDist X, f q ≤ ∑ x, c x * q.pmf x) (p : ProbDist X) :
    concaveEnv f p ≤ ∑ x, c x * p.pmf x := by
  refine csSup_le (concaveEnv_set_nonempty f p) ?_
  rintro v ⟨r, w, q, hw0, hw1, hmean, rfl⟩
  calc ∑ j, w j * f (q j)
      ≤ ∑ j, w j * (∑ x, c x * (q j).pmf x) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hle (q j)) (hw0 j)
    _ = ∑ x, c x * (∑ j, w j * (q j).pmf x) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ x, c x * p.pmf x := by simp_rw [hmean]

/-! ### Single-letter corner functionals and corner capacities -/

/-- Receiver-1 single-user capacity `C₁ = max_p I(X; Y₁)_p`. -/
noncomputable def C₁ {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W : BroadcastChannel X Y₁ Y₂) : ℝ :=
  (marginalFst W).capacity

/-- Set of receiver-1 capacity-achieving input distributions `P₁*`. -/
def capAchievingSet {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W : BroadcastChannel X Y₁ Y₂) : Set (ProbDist X) :=
  { p | (marginalFst W).mutualInfo p = C₁ W }

/-- `g(p) := I(X; Y₂ | K)_p`. -/
noncomputable def gFunc {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W : BroadcastChannel X Y₁ Y₂) (p : ProbDist X) : ℝ :=
  condMutualInfo (((marginalSnd W).joint p).map (fun xy => (xy.1, xy.2, kappa W xy.1)))

/-- `f₁₂(p) := I(X; Y₂)_p - I(X; Y₁)_p`. -/
noncomputable def f12Func {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W : BroadcastChannel X Y₁ Y₂) (p : ProbDist X) : ℝ :=
  (marginalSnd W).mutualInfo p - (marginalFst W).mutualInfo p

/-- `f₂K(p) := I(X; Y₂)_p - H(K)_p`. -/
noncomputable def f2KFunc {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W : BroadcastChannel X Y₁ Y₂) (p : ProbDist X) : ℝ :=
  (marginalSnd W).mutualInfo p - shannonEntropy (p.map (kappa W))

/-- `D(p) := f₁₂(p) - Vex(f₁₂)(p)`. -/
noncomputable def DFunc {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W : BroadcastChannel X Y₁ Y₂) (p : ProbDist X) : ℝ :=
  f12Func W p - convexEnv (f12Func W) p

/-- `G_K(p) := f₂K(p) - Vex(f₂K)(p)`. -/
noncomputable def GKFunc {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W : BroadcastChannel X Y₁ Y₂) (p : ProbDist X) : ℝ :=
  f2KFunc W p - convexEnv (f2KFunc W) p

/-- Corner dual curve `Ψ_p(λ) := λ f₁₂(p) + Cav(G_K - λ f₁₂)(p)`. -/
noncomputable def psiCurve {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W : BroadcastChannel X Y₁ Y₂) (p : ProbDist X) (lam : ℝ) : ℝ :=
  lam * f12Func W p + concaveEnv (fun q => GKFunc W q - lam * f12Func W q) p

/-- Interior minimum `m*(p) := inf_{λ ∈ [0,1]} Ψ_p(λ)`. -/
noncomputable def mStar {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W : BroadcastChannel X Y₁ Y₂) (p : ProbDist X) : ℝ :=
  sInf { v : ℝ | ∃ lam ∈ Set.Icc (0 : ℝ) 1, v = psiCurve W p lam }

/-- Operational corner capacity `R₂*(W) := sup { R₂ ≥ 0 | (C₁, R₂) ∈ C(W) }`. -/
noncomputable def cornerCap {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W : BroadcastChannel X Y₁ Y₂) : ℝ :=
  sSup { R₂ : ℝ | 0 ≤ R₂ ∧ (C₁ W, R₂) ∈ bcCapacityRegion W }

/-- Marton corner value `R₂^M(W) := sup { R₂ ≥ 0 | (C₁, R₂) ∈ R_M(W) }`. -/
noncomputable def cornerMarton {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W : BroadcastChannel X Y₁ Y₂) : ℝ :=
  sSup { R₂ : ℝ | 0 ≤ R₂ ∧ (C₁ W, R₂) ∈ martonInnerBound W }

/-- Nair–El Gamal UV outer bound corner `UV*(W) := sup { R₂ ≥ 0 | (C₁, R₂) ∈ R_UV(W) }`. -/
noncomputable def cornerUV {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
    (W : BroadcastChannel X Y₁ Y₂) : ℝ :=
  sSup { R₂ : ℝ | 0 ≤ R₂ ∧ (C₁ W, R₂) ∈ uvOuterBound W }

end InfoTheory.PaperProofs.BroadcastChannelCornerDuality
