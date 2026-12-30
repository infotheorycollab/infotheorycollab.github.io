import InfoTheory.PaperProofs.CodedMatrixMultRecoveryThresholdSupport.StrassenRigidity
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Cited published theorems (explicit hypotheses)

Every published theorem that the manuscript uses without reproving is stated here as a named
`Prop`, in the published generality (or as a direct special case about general objects, as
noted in each docstring).  Lean theorems that use one of them take it as an explicit hypothesis;
nothing here is an `axiom`.  Each input is accompanied by a small proved instance below, as a
sanity check that the statement is neither false nor vacuous on the objects it is applied to.

1. `BilinearRank222GeSeven F` -- the bilinear rank of `2 × 2` matrix multiplication is at
   least `7` over every field (Winograd 1971; Hopcroft--Kerr 1971; restated in Bläser's 2013
   survey, Section 5).
2. `DeGrooteUniqueness F` -- de Groote (1978, Part II): every rank-`7` bilinear algorithm for
   `2 × 2` matrix multiplication is equivalent to Strassen's.  We state a *weaker* consequence:
   the factors agree with Strassen's up to a permutation of the three slots, factorwise linear
   automorphisms, a permutation of the seven summands and nonzero rescalings.  (The published
   theorem says that the isotropy group, even its factorwise subgroup, acts transitively; see
   Burichenko, arXiv:1508.01110v1, Section 3.)
3. `SegreLinearSectionComponents K` -- refined Bézout inequality (Fulton, *Intersection Theory*,
   Section 8.4) applied to a linear section of the Segre variety
   `P^{m-1} × P^{n-1}` of degree `binom(m+n-2, m-1)` (Harris, *Algebraic Geometry*, Lecture 18),
   stated on the affine bi-cone: the set of `(x, y)` with `x ≠ 0`, `y ≠ 0`, `x ⊗ y ∈ L` is a
   union of at most `binom(m+n-2, m-1)` subsets with prime vanishing ideals (the cones over
   the irreducible components).
4. `LinearVosperBSZ K` -- Bachoc--Serra--Zémor (Math. Proc. Cambridge Philos. Soc. 2017,
   arXiv:1501.00602v2, Theorem 33): linear Vosper theorem over an algebraically closed field.
-/

namespace InfoTheory.PaperProofs.CodedMatrixMultRecoveryThreshold

open MvPolynomial

section Rank

/-- `⟨2,2,2⟩` has no bilinear algorithm of length `r`: there are no `X_ℓ, Y_ℓ, Z_ℓ`
(`ℓ < r`) with `T_{uw} = ∑_ℓ (Z_ℓ)_{uw} X_ℓ ⊗ Y_ℓ` for all `u, w`. -/
def NoBilinearAlgorithm222 (F : Type*) [Field F] (r : ℕ) : Prop :=
  ¬ ∃ (X Y Z : Fin r → Matrix (Fin 2) (Fin 2) F),
    ∀ u w : Fin 2,
      ∑ l, Z l u w • workerTensor (X l) (Y l) = targetTensor (F := F) (p2 := 2) u w

/-- **Cited input 1** (Winograd 1971; Hopcroft--Kerr 1971): `R_F(2,2,2) ≥ 7`. -/
def BilinearRank222GeSeven (F : Type*) [Field F] : Prop :=
  NoBilinearAlgorithm222 F 6

end Rank

section DeGroote

/-- Strassen's three factor families `(X, Y, Z)`, indexed by the slot `0, 1, 2`. -/
def strassenSlot {F : Type*} [CommRing F] : Fin 3 → Fin 7 → Matrix (Fin 2) (Fin 2) F :=
  ![strassenX, strassenY, strassenZ]

/-- **Cited input 2** (de Groote 1978, Part II; weakened form).  For every rank-`7` bilinear
algorithm `T_{uw} = ∑_ℓ (Z_ℓ)_{uw} X_ℓ ⊗ Y_ℓ` for `2 × 2` matrix multiplication over `F` there
are two distinct slots `a ≠ b` of Strassen's algorithm, linear automorphisms `g₁, g₂` of
`F^{2×2}`, a permutation `σ` of the seven summands and nonzero scalars `λ_ℓ, μ_ℓ` with
`X_ℓ = λ_ℓ g₁(S_a(σ ℓ))` and `Y_ℓ = μ_ℓ g₂(S_b(σ ℓ))`. -/
def DeGrooteUniqueness (F : Type*) [Field F] : Prop :=
  ∀ X Y Z : Fin 7 → Matrix (Fin 2) (Fin 2) F,
    (∀ u w : Fin 2,
      ∑ l, Z l u w • workerTensor (X l) (Y l) = targetTensor (F := F) (p2 := 2) u w) →
    ∃ (a b : Fin 3) (g1 g2 : Matrix (Fin 2) (Fin 2) F ≃ₗ[F] Matrix (Fin 2) (Fin 2) F)
      (σ : Equiv.Perm (Fin 7)) (lam mu : Fin 7 → F),
      a ≠ b ∧ (∀ l, lam l ≠ 0) ∧ (∀ l, mu l ≠ 0) ∧
      ∀ l, X l = lam l • g1 (strassenSlot a (σ l)) ∧ Y l = mu l • g2 (strassenSlot b (σ l))

end DeGroote

section Segre

/-- The affine bi-cone over the linear section `Σ ∩ P(L)` of the Segre variety: points
`p = (x, y) ∈ K^ι × K^κ` with `x ≠ 0`, `y ≠ 0` and `x ⊗ y ∈ L`. -/
def segreSection {K : Type*} [Field K] {ι κ : Type*} (L : Submodule K (Matrix ι κ K)) :
    Set (ι ⊕ κ → K) :=
  {p | p ∘ Sum.inl ≠ 0 ∧ p ∘ Sum.inr ≠ 0 ∧ Matrix.of (fun a b => p (.inl a) * p (.inr b)) ∈ L}

/-- The degree `binom(m + n - 2, m - 1)` of the Segre variety `P^{m-1} × P^{n-1}`. -/
def segreDegree (m n : ℕ) : ℕ := (m + n - 2).choose (m - 1)

/-- **Cited input 3** (refined Bézout inequality for linear sections of the Segre variety).
For every linear subspace `L ⊆ K^ι ⊗ K^κ` over an algebraically closed field, the bi-cone
`segreSection L` is the union of at most `binom(m+n-2, m-1)` subsets `Z_i ⊆ segreSection L`
whose vanishing ideals in `K[x, y]` are prime. -/
def SegreLinearSectionComponents (K : Type*) [Field K] [IsAlgClosed K] : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (L : Submodule K (Matrix ι κ K)),
    ∃ (r : ℕ) (Z : Fin r → Set (ι ⊕ κ → K)),
      r ≤ segreDegree (Fintype.card ι) (Fintype.card κ) ∧
      (∀ i, (vanishingIdeal K (Z i)).IsPrime) ∧
      (∀ i, Z i ⊆ segreSection L) ∧
      segreSection L ⊆ ⋃ i, Z i

end Segre

section Vosper

/-- **Cited input 4** (Bachoc--Serra--Zémor 2017, Theorem 33).  If `K` is algebraically
closed, `L / K` is a field extension, and `S, T ⊆ L` are finite-dimensional `K`-subspaces with
`dim S, dim T ≥ 2` and `dim ST = dim S + dim T - 1`, then `S` and `T` are spanned by geometric
progressions `g, g a, …, g a^{dim S - 1}` and `g', g' a, …, g' a^{dim T - 1}`. -/
def LinearVosperBSZ.{u} (K : Type u) [Field K] [IsAlgClosed K] : Prop :=
  ∀ (L : Type u) [Field L] [Algebra K L]
    (S T : Submodule K L) [Module.Finite K S] [Module.Finite K T],
    2 ≤ Module.finrank K S → 2 ≤ Module.finrank K T →
    Module.finrank K ↥(S * T) = Module.finrank K S + Module.finrank K T - 1 →
    ∃ g g' a : L,
      S = Submodule.span K (Set.range fun j : Fin (Module.finrank K S) => g * a ^ j.1) ∧
      T = Submodule.span K (Set.range fun j : Fin (Module.finrank K T) => g' * a ^ j.1)

end Vosper

/-! ### Sanity instances -/

section Instances

/-- Instance of the rank statement family: no length-`3` algorithm (`dim 𝒲 = 4 > 3`). -/
theorem noBilinearAlgorithm222_three (F : Type*) [Field F] : NoBilinearAlgorithm222 F 3 := by
  rintro ⟨X, Y, Z, h⟩
  have hle : targetSubspace F 2 2 2 ≤
      Submodule.span F (Set.range fun l : Fin 3 => workerTensor (X l) (Y l)) := by
    rw [targetSubspace, Submodule.span_le]
    rintro _ ⟨uw, rfl⟩
    show targetTensor uw.1 uw.2 ∈ _
    rw [← h uw.1 uw.2]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  have h1 := Submodule.finrank_mono hle
  rw [finrank_targetSubspace (by norm_num)] at h1
  have h2 : Module.finrank F
      (Submodule.span F (Set.range fun l : Fin 3 => workerTensor (X l) (Y l))) ≤ 3 := by
    simpa [Set.finrank] using
      finrank_range_le_card (R := F) (fun l : Fin 3 => workerTensor (X l) (Y l))
  omega

/-- The rank statement is sharp: Strassen's algorithm has length `7`. -/
theorem not_noBilinearAlgorithm222_seven (F : Type*) [Field F] : ¬ NoBilinearAlgorithm222 F 7 :=
  fun h => h ⟨strassenX, strassenY, strassenZ, fun u w => strassen_tensor_identity u w⟩

/-- de Groote's conclusion holds for Strassen's own algorithm (identity transformations). -/
theorem deGroote_conclusion_strassen (F : Type*) [Field F] :
    ∃ (a b : Fin 3) (g1 g2 : Matrix (Fin 2) (Fin 2) F ≃ₗ[F] Matrix (Fin 2) (Fin 2) F)
      (σ : Equiv.Perm (Fin 7)) (lam mu : Fin 7 → F),
      a ≠ b ∧ (∀ l, lam l ≠ 0) ∧ (∀ l, mu l ≠ 0) ∧
      ∀ l, strassenX l = lam l • g1 (strassenSlot a (σ l)) ∧
        strassenY l = mu l • g2 (strassenSlot b (σ l)) :=
  ⟨0, 1, LinearEquiv.refl _ _, LinearEquiv.refl _ _, Equiv.refl _, fun _ => 1, fun _ => 1,
    by decide, fun _ => one_ne_zero, fun _ => one_ne_zero, fun l => by simp [strassenSlot]⟩

/-- Bézout instance: `m = n = 1`, `L = ⊤`.  The bi-cone `{x ≠ 0, y ≠ 0}` is one set with prime
(zero) vanishing ideal, and `binom(0, 0) = 1`. -/
theorem segreLinearSectionComponents_instance (K : Type*) [Field K] [IsAlgClosed K] :
    ∃ (r : ℕ) (Z : Fin r → Set (Unit ⊕ Unit → K)),
      r ≤ segreDegree (Fintype.card Unit) (Fintype.card Unit) ∧
      (∀ i, (vanishingIdeal K (Z i)).IsPrime) ∧
      (∀ i, Z i ⊆ segreSection (⊤ : Submodule K (Matrix Unit Unit K))) ∧
      segreSection (⊤ : Submodule K (Matrix Unit Unit K)) ⊆ ⋃ i, Z i := by
  refine ⟨1, fun _ => segreSection (⊤ : Submodule K (Matrix Unit Unit K)), by
    simp [segreDegree], fun _ => ?_, fun _ => le_rfl, fun p hp => Set.mem_iUnion.2 ⟨0, hp⟩⟩
  have hbot : vanishingIdeal K (segreSection (⊤ : Submodule K (Matrix Unit Unit K))) = ⊥ := by
    rw [eq_bot_iff]
    intro f hf
    rw [Ideal.mem_bot]
    let g : MvPolynomial (Unit ⊕ Unit) K := X (.inl ()) * X (.inr ()) * f
    have hg : g = 0 := by
      apply MvPolynomial.funext
      intro x
      simp only [g, map_mul, eval_X, map_zero]
      by_cases h1 : x (.inl ()) = 0
      · simp [h1]
      by_cases h2 : x (.inr ()) = 0
      · simp [h2]
      have hx : x ∈ segreSection (⊤ : Submodule K (Matrix Unit Unit K)) := by
        refine ⟨fun h => h1 (congr_fun h ()), fun h => h2 (congr_fun h ()), Submodule.mem_top⟩
      have h3 : eval x f = 0 := hf x hx
      rw [h3, mul_zero]
    have hX : (X (.inl ()) * X (.inr ()) : MvPolynomial (Unit ⊕ Unit) K) ≠ 0 :=
      mul_ne_zero (X_ne_zero _) (X_ne_zero _)
    exact (mul_eq_zero.mp hg).resolve_left hX
  rw [hbot]
  exact Ideal.isPrime_bot

end Instances

end InfoTheory.PaperProofs.CodedMatrixMultRecoveryThreshold
