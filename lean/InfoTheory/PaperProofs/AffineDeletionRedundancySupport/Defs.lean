import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Core Definitions for Binary Affine Deletion Codes

Definitions of binary words over `𝔽₂ = ZMod 2`, subsequences, `t`-deletion-correcting codes,
binary affine codes `u + V`, dual parity-check spaces `V⊥`, minimum affine redundancy `A_t(n)`,
and minimum unrestricted redundancy `r_t(n)`, matching Section II of
*Sharp Redundancy of Binary Affine Deletion Codes*.
-/

namespace InfoTheory.PaperProofs.AffineDeletionRedundancy

open scoped BigOperators

/-- `w` is a subsequence of `x` if there is a strictly increasing index map matching coordinates. -/
def IsSubseq {m n : ℕ} (w : Fin m → ZMod 2) (x : Fin n → ZMod 2) : Prop :=
  ∃ f : Fin m → Fin n, StrictMono f ∧ ∀ k, x (f k) = w k

/-- Two binary words of length `n` share a common subsequence of length `m`. -/
def HasCommonSubseq {n : ℕ} (x y : Fin n → ZMod 2) (m : ℕ) : Prop :=
  ∃ (f g : Fin m → Fin n), StrictMono f ∧ StrictMono g ∧ ∀ k, x (f k) = y (g k)

theorem hasCommonSubseq_iff {n m : ℕ} (x y : Fin n → ZMod 2) :
    HasCommonSubseq x y m ↔ ∃ w : Fin m → ZMod 2, IsSubseq w x ∧ IsSubseq w y := by
  constructor
  · rintro ⟨f, g, hf, hg, hfg⟩
    exact ⟨fun k => x (f k), ⟨f, hf, fun _ => rfl⟩, ⟨g, hg, fun k => (hfg k).symm⟩⟩
  · rintro ⟨w, ⟨f, hf, hfx⟩, ⟨g, hg, hgy⟩⟩
    exact ⟨f, g, hf, hg, fun k => by rw [hfx k, hgy k]⟩

theorem hasCommonSubseq_mono {n m₁ m₂ : ℕ} {x y : Fin n → ZMod 2}
    (h : HasCommonSubseq x y m₂) (hm : m₁ ≤ m₂) : HasCommonSubseq x y m₁ := by
  rcases h with ⟨f, g, hf, hg, hfg⟩
  refine ⟨fun k => f (Fin.castLE hm k), fun k => g (Fin.castLE hm k), ?_, ?_, fun k => hfg _⟩
  · intro a b hab
    exact hf (show Fin.castLE hm a < Fin.castLE hm b from hab)
  · intro a b hab
    exact hg (show Fin.castLE hm a < Fin.castLE hm b from hab)

/-- A binary code `C ⊆ 𝔽₂ⁿ` corrects `t` deletions if distinct codewords have no common
subsequence of length `n - t`. -/
def CorrectsDeletions {n : ℕ} (t : ℕ) (C : Set (Fin n → ZMod 2)) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ¬ HasCommonSubseq x y (n - t)

/-- The binary affine code `u + V = {x | x - u ∈ V}`. -/
def affineCode {n : ℕ} (u : Fin n → ZMod 2)
    (V : Submodule (ZMod 2) (Fin n → ZMod 2)) : Set (Fin n → ZMod 2) :=
  {x | x - u ∈ V}

theorem mem_affineCode_iff {n : ℕ} {u : Fin n → ZMod 2}
    {V : Submodule (ZMod 2) (Fin n → ZMod 2)} {x : Fin n → ZMod 2} :
    x ∈ affineCode u V ↔ x - u ∈ V := Iff.rfl

theorem add_mem_affineCode {n : ℕ} {u : Fin n → ZMod 2}
    {V : Submodule (ZMod 2) (Fin n → ZMod 2)} {x v : Fin n → ZMod 2}
    (hx : x ∈ affineCode u V) (hv : v ∈ V) : x + v ∈ affineCode u V := by
  show (x + v) - u ∈ V
  have h : (x + v) - u = (x - u) + v := by abel
  rw [h]
  exact V.add_mem hx hv

/-- Standard binary dot product on `𝔽₂ⁿ`. -/
def dot2 {n : ℕ} (x y : Fin n → ZMod 2) : ZMod 2 :=
  ∑ i : Fin n, x i * y i

theorem dot2_comm {n : ℕ} (x y : Fin n → ZMod 2) : dot2 x y = dot2 y x := by
  simp only [dot2, mul_comm]

/-- The orthogonal complement / parity-check space `V⊥ ⊆ 𝔽₂ⁿ`. -/
def dualSpace {n : ℕ} (V : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Submodule (ZMod 2) (Fin n → ZMod 2) where
  carrier := {h | ∀ v ∈ V, dot2 h v = 0}
  zero_mem' := by intro v _; simp [dot2]
  add_mem' := by
    intro h₁ h₂ hh₁ hh₂ v hv
    have h1 : dot2 h₁ v = 0 := hh₁ v hv
    have h2 : dot2 h₂ v = 0 := hh₂ v hv
    simp only [dot2, Pi.add_apply, add_mul, Finset.sum_add_distrib] at h1 h2 ⊢
    rw [h1, h2, add_zero]
  smul_mem' := by
    intro c h hh v hv
    have h1 : dot2 h v = 0 := hh v hv
    simp only [dot2, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum] at h1 ⊢
    rw [h1, mul_zero]

/-- Linear map sending `h ∈ 𝔽₂ⁿ` to the linear functional `v ↦ h · v` on `V`. -/
def dotEval {n : ℕ} (V : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    (Fin n → ZMod 2) →ₗ[ZMod 2] Module.Dual (ZMod 2) V where
  toFun h :=
    { toFun := fun v => dot2 h v.1
      map_add' := fun v w => by simp [dot2, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by simp [dot2, mul_left_comm, ← Finset.mul_sum] }
  map_add' h₁ h₂ := by
    ext v
    simp [dot2, add_mul, Finset.sum_add_distrib]
  map_smul' c h := by
    ext v
    simp [dot2, mul_assoc, ← Finset.mul_sum]

theorem ker_dotEval {n : ℕ} (V : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    LinearMap.ker (dotEval V) = dualSpace V := by
  ext h
  simp only [LinearMap.mem_ker, dualSpace, Submodule.mem_mk, AddSubmonoid.mem_mk,
    AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
  constructor
  · intro hh v hv
    have h0 : (dotEval V h) ⟨v, hv⟩ = 0 := by rw [hh]; rfl
    exact h0
  · intro hh
    ext ⟨v, hv⟩
    exact hh v hv

theorem dotEval_surjective {n : ℕ} (V : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Function.Surjective (dotEval V) := by
  intro φ
  obtain ⟨W, hVW⟩ := Submodule.exists_isCompl V
  let projV : (Fin n → ZMod 2) →ₗ[ZMod 2] V := Submodule.linearProjOfIsCompl V W hVW
  let ψ : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 := φ.comp projV
  refine ⟨fun i => ψ (Pi.single i 1), ?_⟩
  ext ⟨v, hv⟩
  change ∑ i : Fin n, ψ (Pi.single i 1) * v i = φ ⟨v, hv⟩
  have hv_eq : v = ∑ i : Fin n, v i • Pi.single i (1 : ZMod 2) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hψv : ψ v = ∑ i : Fin n, ψ (Pi.single i 1) * v i := by
    conv_lhs => rw [hv_eq]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  rw [← hψv]
  change φ (projV v) = φ ⟨v, hv⟩
  congr 1
  exact Submodule.linearProjOfIsCompl_apply_left hVW ⟨v, hv⟩

theorem finrank_add_finrank_dualSpace {n : ℕ} (V : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Module.finrank (ZMod 2) V + Module.finrank (ZMod 2) (dualSpace V) = n := by
  have h := (dotEval V).finrank_range_add_finrank_ker
  rw [ker_dotEval, LinearMap.range_eq_top.mpr (dotEval_surjective V), finrank_top,
    Subspace.dual_finrank_eq, Module.finrank_fin_fun] at h
  exact h

theorem dualSpace_dualSpace {n : ℕ} (V : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    dualSpace (dualSpace V) = V := by
  have hle : V ≤ dualSpace (dualSpace V) := by
    intro v hv h hh
    rw [dot2_comm]
    exact hh v hv
  have h1 := finrank_add_finrank_dualSpace V
  have h2 := finrank_add_finrank_dualSpace (dualSpace V)
  have hfr : Module.finrank (ZMod 2) V = Module.finrank (ZMod 2) (dualSpace (dualSpace V)) := by
    omega
  exact (Submodule.eq_of_le_of_finrank_eq hle hfr).symm

/-- Redundancy `r = dim(V⊥)` of a linear subspace `V ⊆ 𝔽₂ⁿ`. -/
noncomputable def affineRedundancy {n : ℕ} (V : Submodule (ZMod 2) (Fin n → ZMod 2)) : ℕ :=
  Module.finrank (ZMod 2) (dualSpace V)

theorem affineRedundancy_add_finrank {n : ℕ} (V : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Module.finrank (ZMod 2) V + affineRedundancy V = n :=
  finrank_add_finrank_dualSpace V

/-- `A_t(n)`: minimum redundancy `dim(V⊥)` over all binary affine `t`-deletion-correcting codes
of length `n`. -/
noncomputable def minAffineRedundancy (n t : ℕ) : ℕ :=
  sInf {r : ℕ | ∃ (u : Fin n → ZMod 2) (V : Submodule (ZMod 2) (Fin n → ZMod 2)),
    CorrectsDeletions t (affineCode u V) ∧ affineRedundancy V = r}

theorem affineRedundancy_set_nonempty (n t : ℕ) :
    ({r : ℕ | ∃ (u : Fin n → ZMod 2) (V : Submodule (ZMod 2) (Fin n → ZMod 2)),
      CorrectsDeletions t (affineCode u V) ∧ affineRedundancy V = r}).Nonempty := by
  refine ⟨affineRedundancy (⊥ : Submodule (ZMod 2) (Fin n → ZMod 2)), 0, ⊥, ?_, rfl⟩
  intro x hx y hy hxy
  simp only [affineCode, Set.mem_ofPred_eq, sub_zero, Submodule.mem_bot] at hx hy
  exact False.elim (hxy (hx.trans hy.symm))

theorem minAffineRedundancy_le {n t : ℕ} (u : Fin n → ZMod 2)
    (V : Submodule (ZMod 2) (Fin n → ZMod 2)) (hC : CorrectsDeletions t (affineCode u V)) :
    minAffineRedundancy n t ≤ affineRedundancy V :=
  Nat.sInf_le ⟨u, V, hC, rfl⟩

theorem le_minAffineRedundancy {n t k : ℕ}
    (h : ∀ (u : Fin n → ZMod 2) (V : Submodule (ZMod 2) (Fin n → ZMod 2)),
      CorrectsDeletions t (affineCode u V) → k ≤ affineRedundancy V) :
    k ≤ minAffineRedundancy n t := by
  apply le_csInf (affineRedundancy_set_nonempty n t)
  rintro r ⟨u, V, hC, rfl⟩
  exact h u V hC

/-- `r_t(n)`: minimum redundancy `n - log₂ |C|` over all nonempty unrestricted binary
`t`-deletion-correcting codes of length `n`. -/
noncomputable def minUnrestrictedRedundancy (n t : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ C : Finset (Fin n → ZMod 2), C.Nonempty ∧
    CorrectsDeletions t (C : Set (Fin n → ZMod 2)) ∧
    r = (n : ℝ) - Real.logb 2 (C.card : ℝ)}

theorem unrestrictedRedundancy_set_nonempty (n t : ℕ) :
    ({r : ℝ | ∃ C : Finset (Fin n → ZMod 2), C.Nonempty ∧
      CorrectsDeletions t (C : Set (Fin n → ZMod 2)) ∧
      r = (n : ℝ) - Real.logb 2 (C.card : ℝ)}).Nonempty := by
  refine ⟨(n : ℝ) - Real.logb 2 (({(0 : Fin n → ZMod 2)} : Finset _).card : ℝ),
    {0}, Finset.singleton_nonempty _, ?_, rfl⟩
  intro x hx y hy hxy
  simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
  exact False.elim (hxy (hx.trans hy.symm))

theorem unrestrictedRedundancy_set_bddBelow (n t : ℕ) :
    BddBelow {r : ℝ | ∃ C : Finset (Fin n → ZMod 2), C.Nonempty ∧
      CorrectsDeletions t (C : Set (Fin n → ZMod 2)) ∧
      r = (n : ℝ) - Real.logb 2 (C.card : ℝ)} := by
  refine ⟨0, ?_⟩
  rintro r ⟨C, hCne, _, rfl⟩
  have hcard_le : (C.card : ℝ) ≤ (2 : ℝ) ^ n := by
    have h1 : C.card ≤ Fintype.card (Fin n → ZMod 2) := Finset.card_le_univ C
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin] at h1
    exact_mod_cast h1
  have hpos : (0 : ℝ) < (C.card : ℝ) := Nat.cast_pos.mpr hCne.card_pos
  have hlog : Real.logb 2 (C.card : ℝ) ≤ (n : ℝ) := by
    calc Real.logb 2 (C.card : ℝ)
        ≤ Real.logb 2 ((2 : ℝ) ^ n) :=
          Real.logb_le_logb_of_le (by norm_num) hpos hcard_le
      _ = (n : ℝ) := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  linarith

theorem minUnrestrictedRedundancy_le {n t : ℕ} (C : Finset (Fin n → ZMod 2))
    (hCne : C.Nonempty) (hC : CorrectsDeletions t (C : Set (Fin n → ZMod 2))) :
    minUnrestrictedRedundancy n t ≤ (n : ℝ) - Real.logb 2 (C.card : ℝ) :=
  csInf_le (unrestrictedRedundancy_set_bddBelow n t) ⟨C, hCne, hC, rfl⟩

end InfoTheory.PaperProofs.AffineDeletionRedundancy
