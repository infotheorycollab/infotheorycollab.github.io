module
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Tactic.NormNum

/-!
# Lemma 2 (`lem:annihilator`): `U_{1/2}^⊥` Subspace-Annihilator 3-AP Reduction

Full formalization of Lemma 2 of `main.tex`:
- Abstract submodule formulation (`linked`, `left`, `right`, `middle`, `half_dimension`, `annihilator`).
- Concrete polynomial specialization on `ℚ[T]_{≤ t}` (`Polynomial.degreeLT ℚ δ`) with
  `s_i = i + 1` (`1 ≤ i ≤ b`) and admissible 4-tuples `τ = (A₁₂₃, A₁₂, A₁₃, A₂₃) ∈ 𝒞_{b,δ}`.
-/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.OptimalPureQuantumLrcLengths
open Module Polynomial

variable {V : Type} [AddCommGroup V] [Module ℚ V]
variable (A B C : Submodule ℚ V)

def linked : Submodule ℚ (V × V) :=
  A.comap (LinearMap.fst ℚ V V) ⊓
    (B.comap (LinearMap.snd ℚ V V) ⊓
      C.comap (LinearMap.snd ℚ V V - LinearMap.fst ℚ V V))

def left : linked A B C →ₗ[ℚ] V :=
  (LinearMap.fst ℚ V V).comp (linked A B C).subtype

def right : linked A B C →ₗ[ℚ] V :=
  (LinearMap.snd ℚ V V).comp (linked A B C).subtype

def middle : linked A B C →ₗ[ℚ] V :=
  (2:ℚ) • right A B C - left A B C

variable {A B C}

theorem conditions (x : linked A B C) :
    left A B C x ∈ A ∧ right A B C x ∈ B ∧ right A B C x - left A B C x ∈ C :=
  x.property

theorem projections_disjoint (hab : Disjoint A B) :
    Disjoint (LinearMap.range (left A B C)) (LinearMap.range (right A B C)) := by
  apply Submodule.disjoint_def.mpr
  intro u hu hv
  exact Submodule.disjoint_def.mp hab u
    (by obtain ⟨x,rfl⟩ := hu; exact (conditions x).1)
    (by obtain ⟨x,rfl⟩ := hv; exact (conditions x).2.1)

theorem left_zero (hbc : Disjoint B C) (x : linked A B C) (hx : left A B C x = 0) :
    x = 0 := by
  have h := (conditions x).2.2
  rw [hx, sub_zero] at h
  have hy := Submodule.disjoint_def.mp hbc _ (conditions x).2.1 h
  exact Subtype.ext (Prod.ext hx hy)

theorem right_zero (hac : Disjoint A C) (x : linked A B C) (hy : right A B C x = 0) :
    x = 0 := by
  have h := (conditions x).2.2
  rw [hy, zero_sub] at h
  have hx := Submodule.disjoint_def.mp hac _ (conditions x).1
    (show left A B C x ∈ C by simpa using C.neg_mem h)
  exact Subtype.ext (Prod.ext hx hy)

theorem left_injective (hbc : Disjoint B C) : Function.Injective (left A B C) := by
  intro x y h
  apply sub_eq_zero.mp
  apply left_zero hbc
  rw [map_sub, h, sub_self]

theorem right_injective (hac : Disjoint A C) : Function.Injective (right A B C) := by
  intro x y h
  apply sub_eq_zero.mp
  apply right_zero hac
  rw [map_sub, h, sub_self]

theorem middle_apply (x : linked A B C) :
    middle A B C x = (2:ℚ) • right A B C x - left A B C x := rfl

theorem middle_mem (hab : Disjoint A B) (hac : Disjoint A C)
    (x : linked A B C) (h : middle A B C x ∈ A) : x = 0 := by
  have hm := A.add_mem h (conditions x).1
  rw [middle_apply, sub_add_cancel] at hm
  have hz := Submodule.disjoint_def.mp hab _ hm (B.smul_mem (2:ℚ) (conditions x).2.1)
  exact right_zero hac x ((smul_eq_zero.mp hz).resolve_left (by norm_num))

theorem middle_injective (hab : Disjoint A B) (hac : Disjoint A C) :
    Function.Injective (middle A B C) := by
  intro x y h
  apply sub_eq_zero.mp
  apply middle_mem hab hac
  rw [map_sub, h, sub_self]
  exact A.zero_mem

theorem middle_disjoint (hab : Disjoint A B) (hac : Disjoint A C) :
    Disjoint (LinearMap.range (left A B C)) (LinearMap.range (middle A B C)) := by
  apply Submodule.disjoint_def.mpr
  rintro _ ⟨x,hx⟩ ⟨y,rfl⟩
  have hy := middle_mem hab hac y (hx ▸ (conditions x).1)
  rw [hy, map_zero]

theorem half_dimension [FiniteDimensional ℚ V]
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C) :
    2 * finrank ℚ (linked A B C) ≤ finrank ℚ V := by
  have h := Submodule.finrank_add_finrank_le_of_disjoint (middle_disjoint hab hac)
  rw [LinearMap.finrank_range_of_inj (left_injective hbc),
    LinearMap.finrank_range_of_inj (middle_injective hab hac)] at h
  rwa [two_mul]

theorem annihilator {Y : Type} [AddCommGroup Y] [Module ℚ Y]
    (hab : Disjoint A B) (hac : Disjoint A C)
    (ψ : V →ₗ[ℚ] Y) (hψ : LinearMap.ker ψ = LinearMap.range (middle A B C)) :
    (∀ x, ψ (middle A B C x) = 0) ∧
    Set.InjOn ψ (LinearMap.range (left A B C) : Set V) := by
  constructor
  · intro x
    rw [← LinearMap.mem_ker, hψ]
    exact ⟨x,rfl⟩
  · intro u hu v hv he
    apply sub_eq_zero.mp
    apply Submodule.disjoint_def.mp (middle_disjoint hab hac)
    · exact (LinearMap.range (left A B C)).sub_mem hu hv
    · rw [← hψ, LinearMap.mem_ker, map_sub, he, sub_self]

/-! ### Polynomial Specialization of Lemma 2 on `ℚ[T]_{≤ t} ≅ ℚ^δ` -/

/-- Admissible ordered 4-tuple `τ = (A₁₂₃, A₁₂, A₁₃, A₂₃) ∈ 𝒞_{b,δ}` of pairwise disjoint
subsets of `Fin b` satisfying the three local weight lower bounds `|U_a| ≥ δ`. -/
structure AdmissibleConfig (b δ : ℕ) where
  A123 : Finset (Fin b)
  A12 : Finset (Fin b)
  A13 : Finset (Fin b)
  A23 : Finset (Fin b)
  hdisj_0_12 : Disjoint A123 A12
  hdisj_0_13 : Disjoint A123 A13
  hdisj_0_23 : Disjoint A123 A23
  hdisj_12_13 : Disjoint A12 A13
  hdisj_12_23 : Disjoint A12 A23
  hdisj_13_23 : Disjoint A13 A23
  hU1 : δ ≤ (A123 ∪ A12 ∪ A13).card
  hU2 : δ ≤ (A123 ∪ A12 ∪ A23).card
  hU3 : δ ≤ (A123 ∪ A13 ∪ A23).card

/-- Evaluation of a coefficient vector `a : Fin δ → ℚ` as a polynomial `∑_{j=0}^{δ-1} a_j T^j`
at `x : ℚ`. -/
def evalCoeff {δ : ℕ} (a : Fin δ → ℚ) (x : ℚ) : ℚ :=
  ∑ j : Fin δ, a j * x ^ (j : ℕ)

/-- Polynomial associated to a coefficient vector `a : Fin δ → ℚ`. -/
def coeffToPoly {δ : ℕ} (a : Fin δ → ℚ) : ℚ[X] :=
  ∑ j : Fin δ, Polynomial.C (a j) * Polynomial.X ^ (j : ℕ)

lemma eval_coeffToPoly {δ : ℕ} (a : Fin δ → ℚ) (x : ℚ) :
    (coeffToPoly a).eval x = evalCoeff a x := by
  rw [coeffToPoly, ← Polynomial.coe_evalRingHom, map_sum]
  simp [evalCoeff]

lemma natDegree_coeffToPoly_lt {δ : ℕ} (a : Fin δ → ℚ) (ha : coeffToPoly a ≠ 0) :
    (coeffToPoly a).natDegree < δ := by
  by_contra hge
  have hge : δ ≤ (coeffToPoly a).natDegree := Nat.le_of_not_lt hge
  have hlc : (coeffToPoly a).coeff (coeffToPoly a).natDegree ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr ha
  apply hlc
  have hzero : ∀ k, δ ≤ k → (coeffToPoly a).coeff k = 0 := by
    intro k hk
    rw [coeffToPoly, ← Polynomial.lcoeff_apply, map_sum]
    apply Finset.sum_eq_zero
    intro j _
    simp [Polynomial.lcoeff_apply, show k ≠ (j : ℕ) by omega]
  exact hzero _ hge

lemma coeff_coeffToPoly {δ : ℕ} (a : Fin δ → ℚ) (j : Fin δ) :
    (coeffToPoly a).coeff j = a j := by
  simp [coeffToPoly, Fin.val_inj]

lemma coeffToPoly_eq_zero_iff {δ : ℕ} (a : Fin δ → ℚ) :
    coeffToPoly a = 0 ↔ a = 0 := by
  constructor
  · intro h
    funext j
    have := coeff_coeffToPoly a j
    rw [h, Polynomial.coeff_zero] at this
    exact this.symm
  · rintro rfl
    simp [coeffToPoly]

/-- If a coefficient vector `a : Fin δ → ℚ` vanishes at `≥ δ` distinct points in `ℚ`,
then `a = 0`. -/
lemma coeff_eq_zero_of_roots {δ b : ℕ} (a : Fin δ → ℚ) (S : Finset (Fin b))
    (hS : δ ≤ S.card) (heval : ∀ i ∈ S, evalCoeff a ((i : ℕ) + 1 : ℚ) = 0) :
    a = 0 := by
  by_contra ha
  have hp_ne : coeffToPoly a ≠ 0 := mt (coeffToPoly_eq_zero_iff a).mp ha
  have hpts_card : (S.image (fun i : Fin b => ((i : ℕ) + 1 : ℚ))).card = S.card := by
    apply Finset.card_image_of_injective
    intro i j hij
    have : ((i : ℕ) : ℚ) = ((j : ℕ) : ℚ) := add_right_cancel hij
    exact Fin.ext (Nat.cast_injective this)
  have hsub : S.image (fun i : Fin b => ((i : ℕ) + 1 : ℚ)) ⊆ (coeffToPoly a).roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp_ne, Polynomial.IsRoot, eval_coeffToPoly]
    exact heval i hi
  have hle1 : S.card ≤ (coeffToPoly a).roots.card := by
    rw [← hpts_card]
    exact (Finset.card_le_card hsub).trans (Multiset.toFinset_card_le _)
  have hle2 : (coeffToPoly a).roots.card ≤ (coeffToPoly a).natDegree :=
    Polynomial.card_roots' (coeffToPoly a)
  have hlt : (coeffToPoly a).natDegree < δ := natDegree_coeffToPoly_lt a hp_ne
  omega

/-- Evaluation-vanishing submodule on `S ⊆ Fin b` at points `s_i = i + 1`. -/
def evalSubmodule (δ b : ℕ) (S : Finset (Fin b)) : Submodule ℚ (Fin δ → ℚ) where
  carrier := {a | ∀ i ∈ S, evalCoeff a ((i : ℕ) + 1 : ℚ) = 0}
  zero_mem' := by intro i _; simp [evalCoeff]
  add_mem' := by
    intro a₁ a₂ h₁ h₂ i hi
    have : evalCoeff (a₁ + a₂) ((i : ℕ) + 1 : ℚ) =
        evalCoeff a₁ ((i : ℕ) + 1 : ℚ) + evalCoeff a₂ ((i : ℕ) + 1 : ℚ) := by
      simp [evalCoeff, add_mul, Finset.sum_add_distrib]
    rw [this, h₁ i hi, h₂ i hi, add_zero]
  smul_mem' := by
    intro c a ha i hi
    have : evalCoeff (c • a) ((i : ℕ) + 1 : ℚ) = c * evalCoeff a ((i : ℕ) + 1 : ℚ) := by
      simp [evalCoeff, mul_assoc, Finset.mul_sum]
    rw [this, ha i hi, mul_zero]

/-- Two evaluation submodules are disjoint whenever the union of their support sets has size `≥ δ`. -/
lemma disjoint_evalSubmodule {δ b : ℕ} {S₁ S₂ : Finset (Fin b)}
    (hcard : δ ≤ (S₁ ∪ S₂).card) :
    Disjoint (evalSubmodule δ b S₁) (evalSubmodule δ b S₂) := by
  rw [Submodule.disjoint_def]
  intro a ha₁ ha₂
  apply coeff_eq_zero_of_roots a (S₁ ∪ S₂) hcard
  intro i hi
  rcases Finset.mem_union.mp hi with h1 | h2
  · exact ha₁ i h1
  · exact ha₂ i h2

/-- The rational solution subspace `W_τ ⊆ (Fin δ → ℚ) × (Fin δ → ℚ)` of Lemma 2. -/
def Wtau {b δ : ℕ} (τ : AdmissibleConfig b δ) :
    Submodule ℚ ((Fin δ → ℚ) × (Fin δ → ℚ)) :=
  linked (evalSubmodule δ b (τ.A123 ∪ τ.A12))
         (evalSubmodule δ b (τ.A123 ∪ τ.A13))
         (evalSubmodule δ b τ.A23)

/-- Lemma 2 (`lem:annihilator`): Full statement for `ℚ[T]_{≤ t} ≅ ℚ^δ` with `s_i = i + 1`
and any admissible configuration `τ ∈ 𝒞_{b,δ}`, including integer annihilator matrix `Ψ_τ`. -/
theorem lem_annihilator {b δ : ℕ} (hδ : 2 ≤ δ) (τ : AdmissibleConfig b δ) :
    let A := evalSubmodule δ b (τ.A123 ∪ τ.A12)
    let B := evalSubmodule δ b (τ.A123 ∪ τ.A13)
    let C := evalSubmodule δ b τ.A23
    let W := linked A B C
    let dW := finrank ℚ W
    let V2 := LinearMap.range (left A B C)
    let V3 := LinearMap.range (right A B C)
    let Uhalf := LinearMap.range (middle A B C)
    -- (1) V₂ ∩ V₃ = {0}, π₂ and π₃ are isomorphisms, dim V₂ = dim V₃ = d_W
    Disjoint V2 V3 ∧
    Function.Injective (left A B C) ∧
    Function.Injective (right A B C) ∧
    finrank ℚ V2 = dW ∧
    finrank ℚ V3 = dW ∧
    -- (2) dim U_{1/2} = d_W, V₂ ∩ U_{1/2} = {0}, 2 d_W ≤ δ
    finrank ℚ Uhalf = dW ∧
    Disjoint V2 Uhalf ∧
    2 * dW ≤ δ ∧
    -- (3) For r_τ = δ - d_W ≥ ⌈δ/2⌉ ≥ 1 and any integer matrix Ψ_τ whose rows form a ℚ-basis of U_{1/2}^⊥,
    -- Ψ_τ(2g₃ - g₂) = 0 on W_τ and Ψ_τ|_{V₂} is injective.
    (1 ≤ δ - dW ∧ (δ + 1) / 2 ≤ δ - dW) ∧
    (∀ (Ψ : Matrix (Fin (δ - dW)) (Fin δ) ℤ),
      let ΨQ : (Fin δ → ℚ) →ₗ[ℚ] (Fin (δ - dW) → ℚ) :=
        Matrix.mulVecLin (Ψ.map (Int.cast : ℤ → ℚ))
      LinearMap.ker ΨQ = Uhalf →
      (∀ x : W, ΨQ (middle A B C x) = 0) ∧
      Set.InjOn ΨQ (V2 : Set (Fin δ → ℚ))) := by
  intro A B C W dW V2 V3 Uhalf
  have hab : Disjoint A B := by
    apply disjoint_evalSubmodule
    have : (τ.A123 ∪ τ.A12) ∪ (τ.A123 ∪ τ.A13) = τ.A123 ∪ τ.A12 ∪ τ.A13 := by
      ext x; simp only [Finset.mem_union]; tauto
    rw [this]; exact τ.hU1
  have hac : Disjoint A C := by
    apply disjoint_evalSubmodule
    exact τ.hU2
  have hbc : Disjoint B C := by
    apply disjoint_evalSubmodule
    exact τ.hU3
  have hleft_inj := left_injective (A := A) (B := B) (C := C) hbc
  have hright_inj := right_injective (A := A) (B := B) (C := C) hac
  have hmid_inj := middle_injective (A := A) (B := B) (C := C) hab hac
  have h2dW : 2 * dW ≤ δ := by
    have h := half_dimension (A := A) (B := B) (C := C) hab hac hbc
    simpa [Module.finrank_fin_fun] using h
  refine ⟨projections_disjoint hab, hleft_inj, hright_inj,
    LinearMap.finrank_range_of_inj hleft_inj,
    LinearMap.finrank_range_of_inj hright_inj,
    LinearMap.finrank_range_of_inj hmid_inj,
    middle_disjoint hab hac,
    h2dW,
    ⟨by omega, by omega⟩,
    ?_⟩
  intro Ψ ΨQ hker
  exact annihilator hab hac ΨQ hker

end InfoTheory.PaperProofs.OptimalPureQuantumLrcLengths
