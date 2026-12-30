import InfoTheory.Problems.FourSourceEntropyCharacterization
import InfoTheory.Bridge
import InfoTheory.Known
import Mathlib.Analysis.Convex.Hull
import Mathlib.Topology.MetricSpace.Basic

/-!
# Core Definitions for Four-Source Entropy Regions and Parallel Binning

Defines:
- General `k`-source (`k = m + 1`) entropy tuples `kSourceTuple`, finite-blocklength set
  `kSourceSet`, asymptotic region `kSourceRegion`, output projection `kSourceOutRegion`,
  and signed support function `kSourceSupport`.
- Exact bridge between `kSourceRegion`/`kSourceSupport` at `m = 3` and the catalog definitions
  `fourSourceEntropyRegion`/`fourSourceSupport`.
- Single-letter inner-bound classes (Definition 1): `S1`, `Rm`, `RmBounded`, `RparStoch`, `RparDet`,
  plus the equivalence with non-monotone cost parameterizations (Remark 1).
- Channel orders (`StochDegraded`, `LessNoisy`) and standard channels (`erasureChannel`, `bscChannel`).
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Problems.FourSourceEntropyCharacterization

noncomputable section

namespace InfoTheory.PaperProofs.FourSourceEntropyBinning

/-! ### Channels and auxiliary couplings -/

/-- A discrete memoryless channel (stochastic matrix) from `X` to `Y`. -/
abbrev Channel (X Y : Type) [Fintype X] [Fintype Y] := X → ProbDist Y

/-- Point-mass (Dirac) distribution at `a : α`. -/
def pointMass {α : Type*} [Fintype α] [DecidableEq α] (a : α) : ProbDist α where
  pmf := fun x => if x = a then 1 else 0
  nonneg := fun x => by split_ifs <;> norm_num
  sum_one := by simp

/-- Deterministic channel induced by a function `f : X → Y`. -/
def detChannel {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y] (f : X → Y) : Channel X Y :=
  fun x => pointMass (f x)

/-- Joint distribution `(X, Y)` from input law `pX` and channel `W`. -/
def jointOfChannel {X Y : Type} [Fintype X] [Fintype Y]
    (pX : ProbDist X) (W : Channel X Y) : ProbDist (X × Y) where
  pmf := fun xy => pX.pmf xy.1 * (W xy.1).pmf xy.2
  nonneg := fun xy => mul_nonneg (pX.nonneg xy.1) ((W xy.1).nonneg xy.2)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, (W _).sum_one, mul_one]
    exact pX.sum_one

/-- Output marginal `pX W` of passing `pX` through channel `W`. -/
def pushforward {X Y : Type} [Fintype X] [Fintype Y]
    (pX : ProbDist X) (W : Channel X Y) : ProbDist Y :=
  (jointOfChannel pX W).snd

/-- Composition `W₁ ∘ W₂` of channels `W₁ : X → Y` and `W₂ : Y → Z` (matrix product `W₁ D`). -/
def compChannel {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    (W₁ : Channel X Y) (D : Channel Y Z) : Channel X Z :=
  fun x => pushforward (W₁ x) D

/-- Couple an auxiliary `U` to `(X, Ω)` via a reverse channel `Q : X → ProbDist U`,
    giving a joint distribution on `U × (X × Ω)` satisfying `U - X - Ω`. -/
def coupleAux {X Ω U : Type} [Fintype X] [Fintype Ω] [Fintype U]
    (P : ProbDist (X × Ω)) (Q : Channel X U) : ProbDist (U × X × Ω) where
  pmf := fun t => P.pmf (t.2.1, t.2.2) * (Q t.2.1).pmf t.1
  nonneg := fun t => mul_nonneg (P.nonneg _) ((Q _).nonneg _)
  sum_one := by
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    have hsum : ∀ x : X × Ω, ∑ u : U, (Q x.1).pmf u = 1 := fun x => (Q x.1).sum_one
    simp_rw [hsum, mul_one]
    exact P.sum_one

/-- Channel `W_a` is stochastically degraded w.r.t. `W_b` (`X - Y_b - Y_a`) if `W_a = W_b D`. -/
def StochDegraded {X Yb Ya : Type} [Fintype X] [Fintype Yb] [Fintype Ya]
    (Wb : Channel X Yb) (Wa : Channel X Ya) : Prop :=
  ∃ D : Channel Yb Ya, Wa = compChannel Wb D

/-- Channel `W_b` is less noisy than `W_a` (`Y_b ⪰_ln Y_a`) if `I(U; Y_b) ≥ I(U; Y_a)` for every
    input law `pX` and finite auxiliary `U - X - (Y_a, Y_b)`. -/
def LessNoisy {X Yb Ya : Type} [Fintype X] [Fintype Yb] [Fintype Ya]
    (Wb : Channel X Yb) (Wa : Channel X Ya) : Prop :=
  ∀ (pX : ProbDist X) (U : Type) [Fintype U] (Q : Channel X U),
    let Jb := (coupleAux (jointOfChannel pX Wb) Q).map (fun t => (t.1, t.2.2))
    let Ja := (coupleAux (jointOfChannel pX Wa) Q).map (fun t => (t.1, t.2.2))
    mutualInfo Ja ≤ mutualInfo Jb

/-- Erasure channel `E_q` with reveal probability `q ∈ [0, 1]` on `Option X` (`some x` = reveal,
    `none` = erasure symbol `e`). -/
def erasureChannel {X : Type} [Fintype X] [DecidableEq X]
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : Channel X (Option X) :=
  fun x =>
    { pmf := fun o =>
        match o with
        | none => 1 - q
        | some x' => if x' = x then q else 0
      nonneg := fun o => by
        cases o with
        | none => linarith
        | some x' => dsimp only; split_ifs <;> linarith
      sum_one := by
        rw [Fintype.sum_option]
        simp }

/-- Binary symmetric channel `BSC(p)` on `Bool`. -/
def bscProbChannel (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Channel Bool Bool :=
  fun x =>
    { pmf := fun y => if y = x then 1 - p else p
      nonneg := fun y => by split_ifs <;> linarith
      sum_one := by cases x <;> simp }

/-- Parametrized BSC `B_r := BSC((1 - r) / 2)` for `r ∈ [0, 1]`. -/
def bscChannel (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : Channel Bool Bool :=
  bscProbChannel ((1 - r) / 2) (by linarith) (by linarith)

/-- `J(z) := 1 - h_2((1 + z) / 2)` for `z ∈ [-1, 1]`. -/
def Jfunc (z : ℝ) : ℝ := 1 - binaryEntropy ((1 + z) / 2)

/-! ### General `k`-source (`k = m + 1`) entropy regions and support functions -/

/-- Dot product on `Fin k → ℝ`. -/
def dot {k : ℕ} (w v : Fin k → ℝ) : ℝ := ∑ i : Fin k, w i * v i

/-- Normalized conditional entropy tuple `(H(Xⁿ|F)/n, H(Y₁ⁿ|F)/n, ..., H(Y_mⁿ|F)/n)`
    for a `(m + 1)`-source `P` on `X × (∀ j : Fin m, Y j)`. -/
def kSourceTuple {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j))) (n K : ℕ) (f : (Fin n → X) → Fin K) :
    Fin (m + 1) → ℝ :=
  let Pn := prodDist P n
  Fin.cases
    (condEntropy (Pn.map (fun z => (fun i => (z i).1, f (fun i => (z i).1)))) / (n : ℝ))
    (fun j => condEntropy (Pn.map (fun z => (fun i => (z i).2 j, f (fun i => (z i).1)))) / (n : ℝ))

/-- Finite-blocklength achievable set `E₀(P) ⊆ ℝ^(m+1)`. -/
def kSourceSet {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j))) : Set (Fin (m + 1) → ℝ) :=
  { v | ∃ (n K : ℕ) (f : (Fin n → X) → Fin K),
      1 ≤ n ∧ 1 ≤ K ∧ v = kSourceTuple P n K f }

/-- Asymptotic entropy region `E(P) := closure E₀(P) ⊆ ℝ^(m+1)`. -/
def kSourceRegion {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j))) : Set (Fin (m + 1) → ℝ) :=
  closure (kSourceSet P)

/-- Output projection `E_out(P) ⊆ ℝ^m` of `E(P)`. -/
def kSourceOutRegion {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j))) : Set (Fin m → ℝ) :=
  (fun v : Fin (m + 1) → ℝ => fun j : Fin m => v j.succ) '' kSourceRegion P

/-- Signed support function `s_P(w) := sup_{v ∈ E(P)} w · v`. -/
def kSourceSupport {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j))) (w : Fin (m + 1) → ℝ) : ℝ :=
  sSup { val : ℝ | ∃ v ∈ kSourceRegion P, val = dot w v }

/-- Input marginal entropy `H(X)` of a `(m + 1)`-source `P`. -/
def sourceHX {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j))) : ℝ :=
  shannonEntropy P.fst

/-- Output marginal entropy `H(Y_j)` of a `(m + 1)`-source `P`. -/
def sourceHY {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j))) (j : Fin m) : ℝ :=
  shannonEntropy (P.map (fun t => t.2 j))

/-- Conditional output entropy `H(Y_j | X)` of a `(m + 1)`-source `P`. -/
def sourceHYGivenX {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j))) (j : Fin m) : ℝ :=
  condEntropy (P.map (fun t => (t.2 j, t.1)))

/-- Mutual information `I(X; Y_j)` of a `(m + 1)`-source `P`. -/
def sourceIXY {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j))) (j : Fin m) : ℝ :=
  mutualInfo (P.map (fun t => (t.1, t.2 j)))

/-! ### Exact bridge between `kSource` (`m = 3`) and `FourSourceEntropyCharacterization` -/

/-- Type family on `Fin 3` for a 4-source `(X, Y₁, Y₂, Y₃)`. -/
def Fin3Out (Y₁ Y₂ Y₃ : Type) : Fin 3 → Type
  | ⟨0, _⟩ => Y₁
  | ⟨1, _⟩ => Y₂
  | ⟨2, _⟩ => Y₃

instance instFintypeFin3Out {Y₁ Y₂ Y₃ : Type} [Fintype Y₁] [Fintype Y₂] [Fintype Y₃] :
    ∀ j : Fin 3, Fintype (Fin3Out Y₁ Y₂ Y₃ j)
  | ⟨0, _⟩ => inferInstanceAs (Fintype Y₁)
  | ⟨1, _⟩ => inferInstanceAs (Fintype Y₂)
  | ⟨2, _⟩ => inferInstanceAs (Fintype Y₃)

/-- Equivalence between `Y₁ × Y₂ × Y₃` and `∀ j : Fin 3, Fin3Out Y₁ Y₂ Y₃ j`. -/
def fin3OutEquiv (Y₁ Y₂ Y₃ : Type) :
    (Y₁ × Y₂ × Y₃) ≃ (∀ j : Fin 3, Fin3Out Y₁ Y₂ Y₃ j) where
  toFun t j := match j with
    | ⟨0, _⟩ => t.1
    | ⟨1, _⟩ => t.2.1
    | ⟨2, _⟩ => t.2.2
  invFun f := (f ⟨0, by omega⟩, f ⟨1, by omega⟩, f ⟨2, by omega⟩)
  left_inv t := by rfl
  right_inv f := by
    funext j
    fin_cases j <;> rfl

/-- Convert a 4-source `ProbDist (X × Y₁ × Y₂ × Y₃)` into a `kSource` (`m = 3`). -/
def fourToKSource {X Y₁ Y₂ Y₃ : Type} [Fintype X] [Fintype Y₁] [Fintype Y₂] [Fintype Y₃]
    (P : ProbDist (X × Y₁ × Y₂ × Y₃)) :
    ProbDist (X × (∀ j : Fin 3, Fin3Out Y₁ Y₂ Y₃ j)) :=
  P.map (fun t => (t.1, fin3OutEquiv Y₁ Y₂ Y₃ t.2))

/-- Canonical homeomorphism between `Fin 4 → ℝ` and `ℝ × ℝ × ℝ × ℝ`. -/
def fin4ToProd4 : (Fin 4 → ℝ) ≃ₜ (ℝ × ℝ × ℝ × ℝ) where
  toFun v := (v 0, v 1, v 2, v 3)
  invFun t := ![t.1, t.2.1, t.2.2.1, t.2.2.2]
  left_inv v := by
    funext i
    fin_cases i <;> rfl
  right_inv t := by rfl
  continuous_toFun := by
    refine Continuous.prodMk (continuous_apply 0)
      (Continuous.prodMk (continuous_apply 1)
        (Continuous.prodMk (continuous_apply 2) (continuous_apply 3)))
  continuous_invFun := by
    rw [continuous_pi_iff]
    intro i
    fin_cases i
    · exact continuous_fst
    · exact continuous_fst.comp continuous_snd
    · exact continuous_fst.comp (continuous_snd.comp continuous_snd)
    · exact continuous_snd.comp (continuous_snd.comp continuous_snd)

@[simp] lemma fin4ToProd4_apply (v : Fin 4 → ℝ) : fin4ToProd4 v = (v 0, v 1, v 2, v 3) := rfl

lemma fourToKSource_tuple {X Y₁ Y₂ Y₃ : Type} [Fintype X] [Fintype Y₁] [Fintype Y₂] [Fintype Y₃]
    (P : ProbDist (X × Y₁ × Y₂ × Y₃)) (n K : ℕ) (f : (Fin n → X) → Fin K) :
    fin4ToProd4 (kSourceTuple (fourToKSource P) n K f) = fourSourceEntropyTuple P n K f := by
  have hprod : prodDist (fourToKSource P) n =
      (prodDist P n).map (fun z i => ((z i).1, fin3OutEquiv Y₁ Y₂ Y₃ (z i).2)) := by
    let e : (X × Y₁ × Y₂ × Y₃) ≃ (X × (∀ j : Fin 3, Fin3Out Y₁ Y₂ Y₃ j)) :=
      Equiv.prodCongr (Equiv.refl X) (fin3OutEquiv Y₁ Y₂ Y₃)
    let eN : (Fin n → X × Y₁ × Y₂ × Y₃) ≃ (Fin n → X × (∀ j : Fin 3, Fin3Out Y₁ Y₂ Y₃ j)) :=
      Equiv.piCongrRight (fun _ => e)
    unfold prodDist ProbDist.map
    congr 1
    funext w
    rw [Finset.sum_eq_single (eN.symm w)]
    · have hEq : (fun i => ((eN.symm w i).1, fin3OutEquiv Y₁ Y₂ Y₃ (eN.symm w i).2)) = w := by
        simpa [eN, e] using eN.apply_symm_apply w
      rw [if_pos hEq]
      refine Finset.prod_congr rfl fun i _ => ?_
      change ∑ t : X × Y₁ × Y₂ × Y₃, _ = P.pmf (e.symm (w i))
      rw [Finset.sum_eq_single (e.symm (w i))]
      · have hEi : ((e.symm (w i)).1, fin3OutEquiv Y₁ Y₂ Y₃ (e.symm (w i)).2) = w i :=
          e.apply_symm_apply (w i)
        rw [if_pos hEi]
      · intro t _ hne
        have : ((t.1, fin3OutEquiv Y₁ Y₂ Y₃ t.2)) ≠ w i := fun h =>
          hne (by rw [← h]; exact (e.symm_apply_apply t).symm)
        rw [if_neg this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro z _ hne
      have : (fun i => ((z i).1, fin3OutEquiv Y₁ Y₂ Y₃ (z i).2)) ≠ w := fun h =>
        hne (by rw [← h]; exact (eN.symm_apply_apply z).symm)
      rw [if_neg this]
    · intro h; exact absurd (Finset.mem_univ _) h
  unfold kSourceTuple fourSourceEntropyTuple
  simp only [fin4ToProd4_apply, Fin.cases_zero, Fin.cases_succ, hprod, InfoTheory.Bridge.map_comp_eq]
  rfl

theorem fourToKSource_region {X Y₁ Y₂ Y₃ : Type} [Fintype X] [Fintype Y₁] [Fintype Y₂] [Fintype Y₃]
    (P : ProbDist (X × Y₁ × Y₂ × Y₃)) :
    fin4ToProd4 '' kSourceRegion (fourToKSource P) = fourSourceEntropyRegion P := by
  unfold kSourceRegion fourSourceEntropyRegion
  rw [fin4ToProd4.image_closure]
  congr 1
  ext u
  constructor
  · rintro ⟨v, ⟨n, K, f, hn, hK, rfl⟩, rfl⟩
    exact ⟨n, K, f, hn, hK, fourToKSource_tuple P n K f⟩
  · rintro ⟨n, K, f, hn, hK, rfl⟩
    exact ⟨kSourceTuple (fourToKSource P) n K f, ⟨n, K, f, hn, hK, rfl⟩, fourToKSource_tuple P n K f⟩

theorem fourToKSource_support {X Y₁ Y₂ Y₃ : Type} [Fintype X] [Fintype Y₁] [Fintype Y₂] [Fintype Y₃]
    (P : ProbDist (X × Y₁ × Y₂ × Y₃)) (w : Fin 4 → ℝ) :
    kSourceSupport (fourToKSource P) w = fourSourceSupport P (fin4ToProd4 w) := by
  unfold kSourceSupport fourSourceSupport
  congr 1
  ext val
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨fin4ToProd4 v, ?_, ?_⟩
    · rw [← fourToKSource_region]; exact ⟨v, hv, rfl⟩
    · unfold dot
      rw [Fin.sum_univ_four]
      simp only [fin4ToProd4_apply]
  · rintro ⟨u, hu, rfl⟩
    rw [← fourToKSource_region] at hu
    rcases hu with ⟨v, hv, rfl⟩
    refine ⟨v, hv, ?_⟩
    unfold dot
    rw [Fin.sum_univ_four]
    simp only [fin4ToProd4_apply]

/-! ### Single-letter inner-bound classes (Definition 1) -/

/-- Unbinned single-auxiliary point `(H(X|U), H(Y₁|U), ..., H(Y_m|U))` for `U - X - Y`. -/
def singleAuxPoint {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j)))
    {U : Type} [Fintype U] (Q : Channel X U) : Fin (m + 1) → ℝ :=
  let J := coupleAux P Q
  Fin.cases
    (condEntropy (J.map (fun t => (t.2.1, t.1))))
    (fun j => condEntropy (J.map (fun t => (t.2.2 j, t.1))))

/-- Set of raw unbinned single-auxiliary points. -/
def S1Raw {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j))) : Set (Fin (m + 1) → ℝ) :=
  { v | ∃ (U : Type) (_ : Fintype U) (Q : Channel X U), v = singleAuxPoint P Q }

/-- Unbinned single-auxiliary hull `S₁(P) := conv S1Raw(P)` (Definition 1.1). -/
def S1 {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j))) : Set (Fin (m + 1) → ℝ) :=
  convexHull ℝ (S1Raw P)

/-- A Markov chain `U₀ - U₁ - ... - U_r - U_{r+1} - Y` with `U₀ = const`, `U_{r+1} = X`,
    represented by a joint distribution on `(∀ s : Fin (r + 2), U s) × X × (∀ j, Y j)`
    where `U 0 = Unit`, `U (Fin.last (r + 1)) = X`, and the chain is Markovian. -/
structure NestedChain {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j))) (r : ℕ) where
  /-- Intermediate auxiliary alphabets `U₁, ..., U_r`. -/
  U : Fin r → Type
  instFin : ∀ s : Fin r, Fintype (U s)
  /-- Full alphabet family `U₀ = Unit`, `U₁, ..., U_r`, `U_{r+1} = X`. -/
  joint : ProbDist ((∀ s : Fin r, U s) × X × (∀ j : Fin m, Y j))
  /-- Marginal on `(X, Y)` equals `P`. -/
  margXY : joint.map (fun t => (t.2.1, t.2.2)) = P
  /-- Markovity `(U₁, ..., U_r) - X - Y`. -/
  markovY : IsMarkovChain (joint.map (fun t => (t.1, t.2.1, t.2.2)))
  /-- Chain Markovity: for each `s : Fin r`, `(U_1, ..., U_s) - U_s - (U_{s+1}, ..., U_r, X)`.
      Equivalently, `I((U_0, ..., U_{s-1}); X | U_s) = 0` and for `s + 1 < r` the prefix
      is conditionally independent of the suffix given `U_s`. -/
  markovStep : ∀ (s : Fin r),
    IsMarkovChain (joint.map (fun t =>
      ((fun k : {k : Fin r // k.1 < s.1} => t.1 k.1),
       t.1 s,
       ((fun k : {k : Fin r // s.1 < k.1} => t.1 k.1), t.2.1))))

attribute [instance] NestedChain.instFin

/-- Full `r + 2` stage variable `U_s` of a `NestedChain` (`s = 0` is `Unit`, `s = r + 1` is `X`). -/
def NestedChain.stageType {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)] {P : ProbDist (X × (∀ j : Fin m, Y j))} {r : ℕ}
    (C : NestedChain P r) : Fin (r + 2) → Type :=
  fun s =>
    if h0 : s.1 = 0 then Unit
    else if h1 : s.1 ≤ r then C.U ⟨s.1 - 1, by omega⟩
    else X

instance NestedChain.instFintypeStage {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)] {P : ProbDist (X × (∀ j : Fin m, Y j))} {r : ℕ}
    (C : NestedChain P r) (s : Fin (r + 2)) : Fintype (C.stageType s) := by
  unfold NestedChain.stageType
  split_ifs <;> infer_instance

/-- Extract stage `s : Fin (r + 2)` from a sample of `C.joint`. -/
def NestedChain.stageVal {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)] {P : ProbDist (X × (∀ j : Fin m, Y j))} {r : ℕ}
    (C : NestedChain P r) (s : Fin (r + 2))
    (t : (∀ k : Fin r, C.U k) × X × (∀ j : Fin m, Y j)) : C.stageType s := by
  unfold NestedChain.stageType
  split_ifs with h0 h1
  · exact ()
  · exact t.1 ⟨s.1 - 1, by omega⟩
  · exact t.2.1

/-- Conditional mutual information `I(X; U_s | U_{s-1})` for `1 ≤ s ≤ r + 1`. -/
def NestedChain.stageStepInfo {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)] {P : ProbDist (X × (∀ j : Fin m, Y j))} {r : ℕ}
    (C : NestedChain P r) (s : Fin (r + 1)) : ℝ :=
  condMutualInfo (C.joint.map (fun t =>
    (t.2.1, C.stageVal s.succ t, C.stageVal s.castSucc t)))

/-- Tuple produced by a `NestedChain` and cost vector `c : Fin (r + 2) → ℝ` (eq. (4)). -/
def NestedChain.tuple {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)] {P : ProbDist (X × (∀ j : Fin m, Y j))} {r : ℕ}
    (C : NestedChain P r) (c : Fin (r + 2) → ℝ) : Fin (m + 1) → ℝ :=
  Fin.cases
    (c (Fin.last (r + 1)))
    (fun j => Finset.univ.inf' Finset.univ_nonempty (fun s : Fin (r + 2) =>
      condEntropy (C.joint.map (fun t => (t.2.2 j, C.stageVal s t))) + c s))

/-- Monotone feasibility of costs `c : Fin (r + 2) → ℝ` (eq. (3)). -/
def NestedChain.FeasibleCosts {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)] {P : ProbDist (X × (∀ j : Fin m, Y j))} {r : ℕ}
    (C : NestedChain P r) (c : Fin (r + 2) → ℝ) : Prop :=
  c 0 = 0 ∧ ∀ s : Fin (r + 1),
    0 ≤ c s.succ - c s.castSucc ∧ c s.succ - c s.castSucc ≤ C.stageStepInfo s

/-- `r`-stage nested binning region `R_r(P)` (Definition 1.2). -/
def Rm {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j))) (r : ℕ) : Set (Fin (m + 1) → ℝ) :=
  { v | ∃ (C : NestedChain P r) (c : Fin (r + 2) → ℝ),
      C.FeasibleCosts c ∧ v = C.tuple c }

/-- Alphabet-bounded `r`-stage nested binning region `R_r^(M)(P)` (Definition 1.2). -/
def RmBounded {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j))) (r M : ℕ) : Set (Fin (m + 1) → ℝ) :=
  { v | ∃ (C : NestedChain P r) (c : Fin (r + 2) → ℝ),
      (∀ s : Fin r, Fintype.card (C.U s) ≤ M) ∧ C.FeasibleCosts c ∧ v = C.tuple c }

/-- Subset-lattice potential `Φ(Z)` for stochastic parallel binning (eq. (5)). -/
def parallelPhi {Ω : Type} [Fintype Ω] {d : ℕ} {V : Fin d → Type} [∀ l, Fintype (V l)]
    (J : ProbDist ((∀ l : Fin d, V l) × Ω)) (R : Fin d → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun S : Finset (Fin d) =>
    condEntropy (J.map (fun t => ((fun l : S => t.1 l.1), t.2))) +
      ∑ l ∈ Sᶜ, R l)

/-- Unconditional subset-lattice potential `Φ(const)` (eq. (5) with `Z = Unit`). -/
def parallelPhiConst {d : ℕ} {V : Fin d → Type} [∀ l, Fintype (V l)]
    (PV : ProbDist (∀ l : Fin d, V l)) (R : Fin d → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun S : Finset (Fin d) =>
    shannonEntropy (PV.map (fun v (l : S) => v l.1)) + ∑ l ∈ Sᶜ, R l)

/-- Tuple generated by stochastic subset-lattice parallel binning `(V, Q, R)` (eq. (6)). -/
def parallelTuple {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j)))
    {d : ℕ} {V : Fin d → Type} [∀ l, Fintype (V l)]
    (Q : Channel X (∀ l : Fin d, V l)) (R : Fin d → ℝ) : Fin (m + 1) → ℝ :=
  let J := coupleAux P Q
  let phiC := parallelPhiConst (J.map (fun t => t.1)) R
  let phiX := parallelPhi (J.map (fun t => (t.1, t.2.1))) R
  Fin.cases
    (sourceHX P - phiC + phiX)
    (fun j => sourceHY P j - phiC + parallelPhi (J.map (fun t => (t.1, t.2.2 j))) R)

/-- Stochastic subset-lattice parallel binning region `R_par^stoch(P)` (Definition 1.3). -/
def RparStoch {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j))) : Set (Fin (m + 1) → ℝ) :=
  { v | ∃ (d : ℕ) (_ : 1 ≤ d) (V : Fin d → Type) (_ : ∀ l, Fintype (V l))
      (Q : Channel X (∀ l, V l)) (R : Fin d → ℝ),
      (∀ l, 0 ≤ R l) ∧ v = parallelTuple P Q R }

/-- Deterministic parallel binning region `R_par^det(P)` (Definition 1.4). -/
def RparDet {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j))) : Set (Fin (m + 1) → ℝ) :=
  { v | ∃ (d : ℕ) (_ : 1 ≤ d) (V : Fin d → Type) (_ : ∀ l, Fintype (V l))
      (_ : ∀ l, DecidableEq (V l)) (g : ∀ l : Fin d, X → V l) (R : Fin d → ℝ),
      (∀ l, 0 ≤ R l) ∧ v = parallelTuple P (detChannel (fun x l => g l x)) R }

/-- Independent product `P ⊗ Q` of two `(m + 1)`-sources. -/
def prodSource {m : ℕ} {X₁ X₂ : Type} {Y₁ Y₂ : Fin m → Type}
    [Fintype X₁] [Fintype X₂] [∀ j, Fintype (Y₁ j)] [∀ j, Fintype (Y₂ j)]
    (P : ProbDist (X₁ × (∀ j : Fin m, Y₁ j)))
    (Q : ProbDist (X₂ × (∀ j : Fin m, Y₂ j))) :
    ProbDist ((X₁ × X₂) × (∀ j : Fin m, Y₁ j × Y₂ j)) :=
  (P.prod Q).map (fun pq => ((pq.1.1, pq.2.1), fun j => (pq.1.2 j, pq.2.2 j)))

/-- Universal binning-closure clamping operator `B_t(v)` (Theorem 1(a)). -/
def binningClamp {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j))) (t : ℝ) (v : Fin (m + 1) → ℝ) : Fin (m + 1) → ℝ :=
  Fin.cases t (fun j => min (v j.succ) (sourceHYGivenX P j + t))

end InfoTheory.PaperProofs.FourSourceEntropyBinning
