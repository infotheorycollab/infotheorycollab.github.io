/-
Lemma 4 (Chain Decomposition), Lemma 3(a) (Linear Cauchy–Davenport over algebraically closed
fields), Lemma 3(b) base case n = 2, and the explicit Strassen-block bilinear rank upper bound
used in Corollary 1.  (Theorem 4 and Corollary 1 are in `Theorem4.lean`.)
-/
import InfoTheory.PaperProofs.CodedMatrixMultRecoveryThresholdSupport.Defs
import InfoTheory.PaperProofs.CodedMatrixMultRecoveryThresholdSupport.Theorem222Achiev
import InfoTheory.PaperProofs.CodedMatrixMultRecoveryThresholdSupport.StrassenRigidity
import InfoTheory.PaperProofs.CodedMatrixMultRecoveryThresholdSupport.SymBlockObstruction
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open scoped BigOperators
open Polynomial

namespace InfoTheory.PaperProofs.CodedMatrixMultRecoveryThreshold

section TranscendenceAndChains

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Over an algebraically closed field `K`, any element `t ∈ L \ K` is transcendental over `K`. -/
lemma not_isIntegral_of_not_mem_range [IsAlgClosed K] {t : L}
    (ht : t ∉ Set.range (algebraMap K L)) : ¬ IsIntegral K t := by
  intro hint
  have hdeg : 0 < (minpoly K t).natDegree := minpoly.natDegree_pos hint
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_root (minpoly K t) (by
    intro h0
    have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
    omega)
  have hdvd : (X - C c) ∣ minpoly K t := Polynomial.dvd_iff_isRoot.mpr hc
  have hirr : Irreducible (minpoly K t) := minpoly.irreducible hint
  have hmon1 : (X - C c).Monic := Polynomial.monic_X_sub_C c
  have hmon2 : (minpoly K t).Monic := minpoly.monic hint
  obtain ⟨u, hu⟩ := hdvd
  rcases hirr.isUnit_or_isUnit hu with h1 | h2
  · have := Polynomial.natDegree_eq_zero_of_isUnit h1
    simp at this
  · have hu_eq : u = 1 := by
      have hlc : (minpoly K t).leadingCoeff = (X - C c).leadingCoeff * u.leadingCoeff := by
        rw [hu, Polynomial.leadingCoeff_mul]
      rw [hmon2.leadingCoeff, hmon1.leadingCoeff, one_mul] at hlc
      have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit h2
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
      have : u.coeff 0 = 1 := by
        rw [Polynomial.leadingCoeff, hdeg0] at hlc
        exact hlc.symm
      rw [this, map_one]
    rw [hu_eq, mul_one] at hu
    have haeval := minpoly.aeval K t
    rw [hu, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at haeval
    exact ht ⟨c, (sub_eq_zero.mp haeval).symm⟩

/-- Over `IsAlgClosed K`, if `t ∈ L \ K` and a finite-dimensional `K`-subspace `U ⊆ L`
satisfies `t • U ≤ U`, then `U = ⊥`. -/
lemma eq_bot_of_mul_le [IsAlgClosed K] {t : L}
    (ht : t ∉ Set.range (algebraMap K L))
    (U : Submodule K L) [Module.Finite K U]
    (hU : U.map (mulLeftF (F := K) t) ≤ U) : U = ⊥ := by
  by_contra hne
  have hmem : ∃ u : L, u ∈ U ∧ u ≠ 0 := by
    by_contra hall; push Not at hall
    exact hne ((Submodule.eq_bot_iff U).mpr hall)
  obtain ⟨u, huU, hu0⟩ := hmem
  have hpow : ∀ k : ℕ, t ^ k * u ∈ U := by
    intro k
    induction k with
    | zero => simpa using huU
    | succ k ih =>
      have : t ^ (k + 1) * u = t * (t ^ k * u) := by ring
      rw [this]
      exact hU ⟨t ^ k * u, ih, rfl⟩
  set d := Module.finrank K U
  let v : Fin (d + 1) → U := fun k => ⟨t ^ k.1 * u, hpow k.1⟩
  have hnd : ¬ LinearIndependent K v := by
    intro hli
    have hle := hli.fintype_card_le_finrank
    rw [Fintype.card_fin] at hle
    omega
  rw [Fintype.not_linearIndependent_iff] at hnd
  obtain ⟨c, hc_sum, k0, hk0⟩ := hnd
  let p : K[X] := ∑ k : Fin (d + 1), C (c k) * X ^ k.1
  have hp_ne : p ≠ 0 := by
    intro h0
    have hcoeff : Polynomial.lcoeff K k0.1 p = 0 := by rw [h0, map_zero]
    dsimp only [p] at hcoeff
    rw [map_sum] at hcoeff
    rw [Finset.sum_eq_single k0] at hcoeff
    · simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        ↓reduceIte, mul_one] at hcoeff
      exact hk0 hcoeff
    · intro k _ hkk0
      have : k0.1 ≠ k.1 := fun h => hkk0 (Fin.ext h.symm)
      simp [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hval := congrArg Subtype.val hc_sum
  rw [Submodule.coe_sum, ZeroMemClass.coe_zero] at hval
  have haeval_mul : Polynomial.aeval t p * u = 0 := by
    simp only [p, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
      Finset.sum_mul]
    rw [← hval]
    refine Finset.sum_congr rfl fun k _ => ?_
    change algebraMap K L (c k) * t ^ k.1 * u = c k • (t ^ k.1 * u)
    rw [Algebra.smul_def, mul_assoc]
  have haeval : Polynomial.aeval t p = 0 := (mul_eq_zero.mp haeval_mul).resolve_right hu0
  have hint : IsIntegral K t := by
    refine ⟨p * C (p.leadingCoeff⁻¹), ?_, ?_⟩
    · rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
      exact mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hp_ne)
    · rw [← Polynomial.aeval_def, map_mul, haeval, zero_mul]
  exact not_isIntegral_of_not_mem_range ht hint

/-- The length-`ℓ` polynomial chain `a · K[t]_{≤ ℓ - 1} = span_K {a, t a, ..., t^{ℓ-1} a}`. -/
def polyChain (K : Type*) [Field K] {L : Type*} [Field L] [Algebra K L]
    (a t : L) (ℓ : ℕ) : Submodule K L :=
  Submodule.span K (Set.range fun j : Fin ℓ => t ^ j.1 * a)

lemma polyChain_zero (a t : L) : polyChain K a t 0 = ⊥ := by
  simp [polyChain]

lemma polyChain_one (a t : L) : polyChain K a t 1 = K ∙ a := by
  unfold polyChain
  congr 1
  ext x
  simp only [Set.mem_range, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨j, hj⟩, rfl⟩
    have : j = 0 := by omega
    subst this; simp
  · rintro rfl
    exact ⟨⟨0, by omega⟩, by simp⟩

lemma polyChain_succ (a t : L) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    polyChain K a t (ℓ + 1) = polyChain K a t ℓ ⊔ (polyChain K a t ℓ).map (mulLeftF (F := K) t) := by
  classical
  cases ℓ with
  | zero => omega
  | succ m =>
    apply le_antisymm
    · rw [polyChain, Submodule.span_le]
      rintro _ ⟨⟨j, hj⟩, rfl⟩
      by_cases hj' : j < m + 1
      · exact Submodule.mem_sup_left (Submodule.subset_span ⟨⟨j, hj'⟩, rfl⟩)
      · have hjeq : j = m + 1 := by omega
        subst hjeq
        refine Submodule.mem_sup_right ⟨t ^ m * a, Submodule.subset_span ⟨⟨m, by omega⟩, rfl⟩, ?_⟩
        change t * (t ^ m * a) = t ^ (m + 1) * a
        rw [pow_succ']; ring
    · refine sup_le ?_ ?_
      · rw [polyChain, Submodule.span_le]
        rintro _ ⟨⟨j, hj⟩, rfl⟩
        exact Submodule.subset_span ⟨⟨j, by omega⟩, rfl⟩
      · rw [Submodule.map_le_iff_le_comap, polyChain, Submodule.span_le]
        rintro _ ⟨⟨j, hj⟩, rfl⟩
        show t * (t ^ j * a) ∈ polyChain K a t (m + 2)
        have : t * (t ^ j * a) = t ^ (j + 1) * a := by rw [pow_succ']; ring
        rw [this]
        exact Submodule.subset_span ⟨⟨j + 1, by omega⟩, rfl⟩

/-- For `a ≠ 0` and `t ∈ L \ K` over `IsAlgClosed K`, `{a, t a, ..., t^{ℓ-1} a}` is
`K`-linearly independent. -/
lemma polyChain_linearIndependent [IsAlgClosed K] {a t : L} (ha : a ≠ 0)
    (ht : t ∉ Set.range (algebraMap K L)) (ℓ : ℕ) :
    LinearIndependent K (fun j : Fin ℓ => t ^ j.1 * a) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hne
  push Not at hne
  obtain ⟨k0, hk0⟩ := hne
  let p : K[X] := ∑ j : Fin ℓ, C (c j) * X ^ j.1
  have hp_ne : p ≠ 0 := by
    intro h0
    have hcoeff : Polynomial.lcoeff K k0.1 p = 0 := by rw [h0, map_zero]
    dsimp only [p] at hcoeff
    rw [map_sum] at hcoeff
    rw [Finset.sum_eq_single k0] at hcoeff
    · simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        ↓reduceIte, mul_one] at hcoeff
      exact hk0 hcoeff
    · intro k _ hkk0
      have : k0.1 ≠ k.1 := fun h => hkk0 (Fin.ext h.symm)
      simp [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have haeval_mul : Polynomial.aeval t p * a = 0 := by
    simp only [p, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
      Finset.sum_mul]
    rw [← hc]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, mul_assoc]
  have haeval : Polynomial.aeval t p = 0 := (mul_eq_zero.mp haeval_mul).resolve_right ha
  have hint : IsIntegral K t := by
    refine ⟨p * C (p.leadingCoeff⁻¹), ?_, ?_⟩
    · rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
      exact mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hp_ne)
    · rw [← Polynomial.aeval_def, map_mul, haeval, zero_mul]
  exact not_isIntegral_of_not_mem_range ht hint

lemma finrank_polyChain [IsAlgClosed K] {a t : L} (ha : a ≠ 0)
    (ht : t ∉ Set.range (algebraMap K L)) (ℓ : ℕ) :
    Module.finrank K (polyChain K a t ℓ) = ℓ := by
  rw [polyChain, finrank_span_eq_card (polyChain_linearIndependent ha ht ℓ), Fintype.card_fin]

lemma finrank_map_mulLeftF {c : L} (hc : c ≠ 0) (U : Submodule K L) :
    Module.finrank K ↥(U.map (mulLeftF (F := K) c)) = Module.finrank K U :=
  (Submodule.equivMapOfInjective (mulLeftF (F := K) c)
    (fun _ _ h => mul_left_cancel₀ hc h) U).finrank_eq.symm

lemma finite_mul (V1 V2 : Submodule K L) [Module.Finite K V1] [Module.Finite K V2] :
    Module.Finite K ↥(V1 * V2) := by
  classical
  let b1 := Module.finBasis K V1
  let b2 := Module.finBasis K V2
  have hspan : V1 * V2 = Submodule.span K
      (Set.range fun p : Fin (Module.finrank K V1) × Fin (Module.finrank K V2) =>
        (b1 p.1 : L) * (b2 p.2 : L)) := by
    apply le_antisymm
    · rw [Submodule.mul_le]
      intro x hx y hy
      have hx' : x = ∑ i, b1.repr ⟨x, hx⟩ i • (b1 i : L) := by
        have h := congrArg V1.subtype (b1.sum_repr ⟨x, hx⟩).symm
        rw [map_sum] at h
        exact h
      have hy' : y = ∑ j, b2.repr ⟨y, hy⟩ j • (b2 j : L) := by
        have h := congrArg V2.subtype (b2.sum_repr ⟨y, hy⟩).symm
        rw [map_sum] at h
        exact h
      rw [hx', hy', Finset.sum_mul]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [Finset.mul_sum]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [smul_mul_smul_comm]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, j), rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨⟨i, j⟩, rfl⟩
      exact Submodule.mul_mem_mul (b1 i).2 (b2 j).2
  rw [hspan]
  exact Module.Finite.span_of_finite K (Set.finite_range _)

lemma finite_polyChain (a t : L) (ℓ : ℕ) : Module.Finite K (polyChain K a t ℓ) :=
  Module.Finite.span_of_finite K (Set.finite_range _)

/-- If a finite family of finite-dimensional submodules `S : Fin k → Submodule K V` satisfies
`∑ i, finrank K (S i) = finrank K ↥(⨆ i, S i)`, then `iSupIndep S`. -/
lemma iSupIndep_of_sum_finrank_eq {V : Type*} [AddCommGroup V] [Module K V]
    {k : ℕ} (S : Fin k → Submodule K V) [∀ i, Module.Finite K (S i)]
    (hsum : ∑ i : Fin k, Module.finrank K (S i) = Module.finrank K ↥(⨆ i, S i)) :
    iSupIndep S := by
  classical
  have hfin_sup : ∀ s : Finset (Fin k), Module.Finite K ↥(⨆ i ∈ s, S i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have : (⨆ i ∈ (∅ : Finset (Fin k)), S i) = ⊥ := by simp
      rw [this]; infer_instance
    | insert a s _ ih =>
      rw [Finset.iSup_insert]
      exact Module.Finite.of_surjective
        ((Submodule.subtype (S a)).coprod (Submodule.subtype (⨆ i ∈ s, S i)) |>.codRestrict
          (S a ⊔ ⨆ i ∈ s, S i) (fun x => Submodule.add_mem_sup x.1.2 x.2.2))
        (by
          rintro ⟨x, hx⟩
          rw [Submodule.mem_sup] at hx
          obtain ⟨y, hy, z, hz, rfl⟩ := hx
          exact ⟨(⟨y, hy⟩, ⟨z, hz⟩), Subtype.ext rfl⟩)
  have hle_sum : ∀ s : Finset (Fin k),
      Module.finrank K ↥(⨆ i ∈ s, S i) ≤ ∑ i ∈ s, Module.finrank K (S i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      haveI := hfin_sup s
      rw [Finset.iSup_insert, Finset.sum_insert ha]
      have hmod := Submodule.finrank_sup_add_finrank_inf_eq (S a) (⨆ i ∈ s, S i)
      omega
  rw [iSupIndep_def]
  intro i
  rw [disjoint_iff]
  let s : Finset (Fin k) := Finset.univ.erase i
  haveI := hfin_sup s
  have hbiSup : (⨆ j ≠ i, S j) = ⨆ j ∈ s, S j := by
    simp [s]
  have hsup_eq : S i ⊔ ⨆ j ∈ s, S j = ⨆ j, S j := by
    have : insert i s = Finset.univ := Finset.insert_erase (Finset.mem_univ i)
    rw [← Finset.iSup_insert, this]
    simp
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq (S i) (⨆ j ∈ s, S j)
  rw [hsup_eq, ← hsum] at hmod
  have hs_sum : Module.finrank K (S i) + ∑ j ∈ s, Module.finrank K (S j) =
      ∑ j : Fin k, Module.finrank K (S j) :=
    Finset.add_sum_erase Finset.univ (fun j => Module.finrank K (S j)) (Finset.mem_univ i)
  have hs_le := hle_sum s
  have hinf_zero : Module.finrank K ↥(S i ⊓ ⨆ j ∈ s, S j) = 0 := by omega
  rw [hbiSup]
  exact Submodule.finrank_eq_zero.mp hinf_zero

/-- **Lemma 4 (Chain Decomposition):**
Let `L / K` be a field extension over an algebraically closed field `K`, `W ⊆ L` a finite-dimensional
`K`-subspace of dimension `d ≥ 1`, and `t ∈ L \ K`. Set `δ := dim_K(W + tW) - d`.
Then `δ ≥ 1`, and there exist `a₁, ..., a_δ ∈ W` (nonzero) and integers `ℓ₁, ..., ℓ_δ ≥ 1`
with `∑ ℓ_i = d` such that `W = ⨁_{i=1}^δ a_i · K[t]_{≤ ℓ_i - 1}`. -/
theorem lemma_4_chain_decomposition [IsAlgClosed K]
    {t : L} (ht : t ∉ Set.range (algebraMap K L))
    (W : Submodule K L) [Module.Finite K W]
    (hW_pos : 1 ≤ Module.finrank K W) :
    let d := Module.finrank K W
    let δ := Module.finrank K ↥(W ⊔ W.map (mulLeftF (F := K) t)) - d
    1 ≤ δ ∧ ∃ (a : Fin δ → L) (ℓ : Fin δ → ℕ),
      (∀ i, a i ∈ W) ∧ (∀ i, a i ≠ 0) ∧ (∀ i, 1 ≤ ℓ i) ∧
      (∑ i : Fin δ, ℓ i = d) ∧
      (⨆ i : Fin δ, polyChain K (a i) t (ℓ i) = W) ∧
      iSupIndep (fun i : Fin δ => polyChain K (a i) t (ℓ i)) := by
  -- Strong induction on `d = Module.finrank K W`.
  suffices hall : ∀ d : ℕ, 1 ≤ d → ∀ (W : Submodule K L) [Module.Finite K W],
      Module.finrank K W = d →
      let δ := Module.finrank K ↥(W ⊔ W.map (mulLeftF (F := K) t)) - d
      1 ≤ δ ∧ ∃ (a : Fin δ → L) (ℓ : Fin δ → ℕ),
        (∀ i, a i ∈ W) ∧ (∀ i, a i ≠ 0) ∧ (∀ i, 1 ≤ ℓ i) ∧
        (∑ i : Fin δ, ℓ i = d) ∧
        (⨆ i : Fin δ, polyChain K (a i) t (ℓ i) = W) ∧
        iSupIndep (fun i : Fin δ => polyChain K (a i) t (ℓ i)) by
    exact hall (Module.finrank K W) hW_pos W rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd W _ hWd
    classical
    have ht0 : t ≠ 0 := fun h0 => ht ⟨0, by simp [h0]⟩
    have ht_inv : t⁻¹ ∉ Set.range (algebraMap K L) := by
      rintro ⟨c, hc⟩
      have hc0 : c ≠ 0 := by
        intro h0; rw [h0, map_zero] at hc; exact inv_ne_zero ht0 hc.symm
      exact ht ⟨c⁻¹, by rw [map_inv₀, hc, inv_inv]⟩
    let tW : Submodule K L := W.map (mulLeftF (F := K) t)
    have hfin_tW : Module.Finite K tW := Module.Finite.map W (mulLeftF (F := K) t)
    have hdim_tW : Module.finrank K tW = d := by
      rw [← hWd]; exact finrank_map_mulLeftF ht0 W
    let W1 : Submodule K L := W ⊓ tW
    have hfin_W1 : Module.Finite K W1 :=
      Module.Finite.of_injective (Submodule.inclusion (inf_le_left : W1 ≤ W))
        (Submodule.inclusion_injective _)
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq W tW
    change Module.finrank K ↥(W ⊔ tW) + Module.finrank K W1 =
      Module.finrank K W + Module.finrank K tW at hmod
    rw [hWd, hdim_tW] at hmod
    have hW_le_sup : d ≤ Module.finrank K ↥(W ⊔ tW) := by
      rw [← hWd]; exact Submodule.finrank_mono le_sup_left
    set δ := Module.finrank K ↥(W ⊔ tW) - d
    have hδ_eq : δ = d - Module.finrank K W1 := by omega
    -- `W1 < W`: otherwise `W ≤ tW`, so `t⁻¹ • W ≤ W`, forcing `W = ⊥`.
    have hW1_lt : Module.finrank K W1 < d := by
      by_contra hge
      have hW1_le_d : Module.finrank K W1 ≤ d := by
        rw [← hWd]; exact Submodule.finrank_mono (inf_le_left : W1 ≤ W)
      have hW1_eq : W1 = W :=
        Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega)
      have hle_tW : W ≤ tW := by rw [← hW1_eq]; exact inf_le_right
      have hinv_le : W.map (mulLeftF (F := K) t⁻¹) ≤ W := by
        rintro _ ⟨w, hw, rfl⟩
        obtain ⟨w', hw', hww'⟩ := hle_tW hw
        have : t⁻¹ * w = w' := by
          change t * w' = w at hww'
          rw [← hww', inv_mul_cancel_left₀ ht0]
        change t⁻¹ * w ∈ W
        rw [this]; exact hw'
      have hbot := eq_bot_of_mul_le ht_inv W hinv_le
      rw [hbot, finrank_bot] at hWd; omega
    have hδ_pos : 1 ≤ δ := by omega
    refine ⟨hδ_pos, ?_⟩
    -- Define `U := t⁻¹ • W1 ≤ W`, so `t • U = W1` and `finrank U = finrank W1 < d`.
    let U : Submodule K L := W1.map (mulLeftF (F := K) t⁻¹)
    have hfin_U : Module.Finite K U := Module.Finite.map W1 (mulLeftF (F := K) t⁻¹)
    have hdim_U : Module.finrank K U = Module.finrank K W1 :=
      finrank_map_mulLeftF (inv_ne_zero ht0) W1
    have hU_le_W : U ≤ W := by
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨w, hw, htw⟩ := hy.2
      change t⁻¹ * y ∈ W
      change t * w = y at htw
      rw [← htw, inv_mul_cancel_left₀ ht0]
      exact hw
    have htU_eq : U.map (mulLeftF (F := K) t) = W1 := by
      ext x
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        change t * (t⁻¹ * y) ∈ W1
        rw [mul_inv_cancel_left₀ ht0]
        exact hy
      · intro hx
        exact ⟨t⁻¹ * x, ⟨x, hx, rfl⟩, by change t * (t⁻¹ * x) = x; rw [mul_inv_cancel_left₀ ht0]⟩
    by_cases hU0 : Module.finrank K U = 0
    · -- Base case `W1 = ⊥`, so `δ = d`: any basis of `W` gives `d` chains of length 1.
      have hδd : δ = d := by omega
      let bW : Module.Basis (Fin d) K W := (Module.finBasis K W).reindex (finCongr hWd)
      let a : Fin δ → L := fun i => (bW ⟨i.1, by omega⟩ : L)
      let ℓ : Fin δ → ℕ := fun _ => 1
      refine ⟨a, ℓ, fun i => (bW ⟨i.1, by omega⟩).2, ?_, fun _ => le_refl 1, ?_, ?_, ?_⟩
      · intro i
        have hne := bW.ne_zero ⟨i.1, by omega⟩
        intro h0; exact hne (Subtype.ext h0)
      · simp [ℓ, hδd]
      · simp_rw [ℓ, polyChain_one]
        apply le_antisymm
        · exact iSup_le fun i => (Submodule.span_singleton_le_iff_mem _ _).mpr (bW ⟨i.1, by omega⟩).2
        · intro x hx
          have hval : x = ∑ i : Fin d, bW.repr ⟨x, hx⟩ i • (bW i : L) := by
            have h := congrArg W.subtype (bW.sum_repr ⟨x, hx⟩).symm
            rw [map_sum] at h; exact h
          rw [hval]
          refine Submodule.sum_mem _ fun i _ => ?_
          have hmem : bW.repr ⟨x, hx⟩ i • (bW i : L) ∈ K ∙ a ⟨i.1, by omega⟩ :=
            Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
          exact Submodule.mem_iSup_of_mem ⟨i.1, by omega⟩ hmem
      · haveI : ∀ i : Fin δ, Module.Finite K (polyChain K (a i) t (ℓ i)) :=
          fun i => finite_polyChain (a i) t (ℓ i)
        apply iSupIndep_of_sum_finrank_eq
        have hsup : (⨆ i : Fin δ, polyChain K (a i) t (ℓ i)) = W := by
          simp_rw [ℓ, polyChain_one]
          apply le_antisymm
          · exact iSup_le fun i => (Submodule.span_singleton_le_iff_mem _ _).mpr (bW ⟨i.1, by omega⟩).2
          · intro x hx
            have hval : x = ∑ i : Fin d, bW.repr ⟨x, hx⟩ i • (bW i : L) := by
              have h := congrArg W.subtype (bW.sum_repr ⟨x, hx⟩).symm
              rw [map_sum] at h; exact h
            rw [hval]
            refine Submodule.sum_mem _ fun i _ => ?_
            exact Submodule.mem_iSup_of_mem ⟨i.1, by omega⟩
              (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))
        rw [hsup, hWd]
        have h1 : ∀ i : Fin δ, Module.finrank K (polyChain K (a i) t (ℓ i)) = 1 := by
          intro i
          have ha0 : a i ≠ 0 := fun h0 => bW.ne_zero ⟨i.1, by omega⟩ (Subtype.ext h0)
          exact finrank_polyChain ha0 ht 1
        simp [h1, hδd]
    · -- Inductive step: `1 ≤ finrank U < d`. Apply IH to `U`.
      have hU_pos : 1 ≤ Module.finrank K U := by omega
      have hU_lt : Module.finrank K U < d := by omega
      set δ' := Module.finrank K ↥(U ⊔ U.map (mulLeftF (F := K) t)) - Module.finrank K U
      obtain ⟨hδ'_pos, a', ℓ', ha'U, ha'0, hℓ'1, hsum', hsup', _⟩ :=
        ih (Module.finrank K U) hU_lt hU_pos U rfl
      -- Notice `U ⊔ tU = U ⊔ W1 ≤ W`.
      let UW1 : Submodule K L := U ⊔ W1
      have hUW1_eq : U ⊔ U.map (mulLeftF (F := K) t) = UW1 := by rw [htU_eq]
      have hUW1_le : UW1 ≤ W := sup_le hU_le_W inf_le_left
      have hfin_UW1 : Module.Finite K UW1 :=
        Module.Finite.of_injective (Submodule.inclusion hUW1_le) (Submodule.inclusion_injective _)
      have hdim_UW1_le : Module.finrank K UW1 ≤ d := by
        rw [← hWd]; exact Submodule.finrank_mono hUW1_le
      have hdim_UW1 : Module.finrank K UW1 = Module.finrank K U + δ' := by
        have hU_le_UW1 : U ≤ UW1 := le_sup_left
        have hle : Module.finrank K U ≤ Module.finrank K UW1 := Submodule.finrank_mono hU_le_UW1
        rw [← hUW1_eq] at hle ⊢
        omega
      have hδ'_le_δ : δ' ≤ δ := by omega
      -- Extend every chain of `U` by 1 step: their supremum is `U ⊔ tU = UW1`.
      have hsup_ext : (⨆ i : Fin δ', polyChain K (a' i) t (ℓ' i + 1)) = UW1 := by
        have hstep : ∀ i : Fin δ', polyChain K (a' i) t (ℓ' i + 1) =
            polyChain K (a' i) t (ℓ' i) ⊔ (polyChain K (a' i) t (ℓ' i)).map (mulLeftF (F := K) t) :=
          fun i => polyChain_succ (a' i) t (hℓ'1 i)
        simp_rw [hstep]
        rw [iSup_sup_eq, ← Submodule.map_iSup, hsup', htU_eq]
      -- Pick a complement `C` of `UW1` inside `W` (of dimension `δ - δ'`).
      let UW1_in_W : Submodule K W := UW1.comap W.subtype
      obtain ⟨C_in_W, hC_comp⟩ := Submodule.exists_isCompl UW1_in_W
      let C : Submodule K L := C_in_W.map W.subtype
      have hC_le : C ≤ W := Submodule.map_subtype_le W C_in_W
      have hfin_C : Module.Finite K C := Module.Finite.map C_in_W W.subtype
      have hUW1_sup_C : UW1 ⊔ C = W := by
        apply le_antisymm (sup_le hUW1_le hC_le)
        intro x hx
        have htop : (⟨x, hx⟩ : W) ∈ UW1_in_W ⊔ C_in_W := by rw [hC_comp.sup_eq_top]; trivial
        rw [Submodule.mem_sup] at htop
        obtain ⟨y, hy, z, hz, hyz⟩ := htop
        have hval : (y : L) + (z : L) = x := congrArg Subtype.val hyz
        rw [← hval]
        exact Submodule.add_mem_sup hy ⟨z, hz, rfl⟩
      have hUW1_inf_C : UW1 ⊓ C = ⊥ := by
        rw [Submodule.eq_bot_iff]
        rintro x ⟨hx1, ⟨z, hz, rfl⟩⟩
        have hz1 : z ∈ UW1_in_W := hx1
        have hz_bot : z ∈ UW1_in_W ⊓ C_in_W := ⟨hz1, hz⟩
        rw [hC_comp.inf_eq_bot, Submodule.mem_bot] at hz_bot
        exact congrArg Subtype.val hz_bot
      have hdim_C : Module.finrank K C = δ - δ' := by
        have hmodC := Submodule.finrank_sup_add_finrank_inf_eq UW1 C
        rw [hUW1_sup_C, hUW1_inf_C, finrank_bot, add_zero, hWd, hdim_UW1] at hmodC
        omega
      let bC : Module.Basis (Fin (δ - δ')) K C := (Module.finBasis K C).reindex (finCongr hdim_C)
      -- Combine the `δ'` extended chains with the `δ - δ'` length-1 chains from `bC`.
      let a : Fin δ → L := fun i =>
        if h : i.1 < δ' then a' ⟨i.1, h⟩ else (bC ⟨i.1 - δ', by omega⟩ : L)
      let ℓ : Fin δ → ℕ := fun i =>
        if h : i.1 < δ' then ℓ' ⟨i.1, h⟩ + 1 else 1
      have haW : ∀ i : Fin δ, a i ∈ W := by
        intro i; dsimp only [a]
        split_ifs with h
        · exact hU_le_W (ha'U ⟨i.1, h⟩)
        · exact hC_le (bC ⟨i.1 - δ', by omega⟩).2
      have ha0 : ∀ i : Fin δ, a i ≠ 0 := by
        intro i; dsimp only [a]
        split_ifs with h
        · exact ha'0 ⟨i.1, h⟩
        · intro h0; exact bC.ne_zero ⟨i.1 - δ', by omega⟩ (Subtype.ext h0)
      have hℓ1 : ∀ i : Fin δ, 1 ≤ ℓ i := by
        intro i; dsimp only [ℓ]; split_ifs <;> omega
      have hsum_ℓ : ∑ i : Fin δ, ℓ i = d := by
        let e : Fin δ' ⊕ Fin (δ - δ') ≃ Fin δ :=
          (finSumFinEquiv).trans (finCongr (by omega))
        rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
        have hL : ∑ i : Fin δ', ℓ (e (Sum.inl i)) = ∑ i : Fin δ', (ℓ' i + 1) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hi : (e (Sum.inl i)).1 = i.1 := by simp [e, finSumFinEquiv]
          have hlt : (e (Sum.inl i)).1 < δ' := by rw [hi]; exact i.2
          dsimp only [ℓ]; rw [dif_pos hlt]
          have hfin : (⟨(e (Sum.inl i)).1, hlt⟩ : Fin δ') = i := Fin.ext hi
          rw [hfin]
        have hR : ∑ j : Fin (δ - δ'), ℓ (e (Sum.inr j)) = δ - δ' := by
          have : ∀ j : Fin (δ - δ'), ℓ (e (Sum.inr j)) = 1 := by
            intro j
            have hj : (e (Sum.inr j)).1 = δ' + j.1 := by simp [e, finSumFinEquiv]
            have hge : ¬ ((e (Sum.inr j)).1 < δ') := by omega
            dsimp only [ℓ]; rw [dif_neg hge]
          simp [this]
        rw [hL, hR, Finset.sum_add_distrib, hsum', Finset.sum_const, Finset.card_univ,
          Fintype.card_fin]
        simp only [smul_eq_mul, mul_one]
        omega
      have hsup_all : (⨆ i : Fin δ, polyChain K (a i) t (ℓ i)) = W := by
        rw [← hUW1_sup_C]
        apply le_antisymm
        · refine iSup_le fun i => ?_
          by_cases h : i.1 < δ'
          · have h1 : polyChain K (a i) t (ℓ i) = polyChain K (a' ⟨i.1, h⟩) t (ℓ' ⟨i.1, h⟩ + 1) := by
              simp [a, ℓ, h]
            rw [h1, ← hsup_ext]
            exact le_trans (le_iSup (fun j : Fin δ' => polyChain K (a' j) t (ℓ' j + 1)) ⟨i.1, h⟩)
              le_sup_left
          · have h1 : polyChain K (a i) t (ℓ i) = K ∙ (bC ⟨i.1 - δ', by omega⟩ : L) := by
              simp [a, ℓ, h, polyChain_one]
            rw [h1]
            exact le_trans ((Submodule.span_singleton_le_iff_mem _ _).mpr (bC ⟨i.1 - δ', by omega⟩).2)
              le_sup_right
        · refine sup_le ?_ ?_
          · rw [← hsup_ext]
            refine iSup_le fun j => ?_
            have hj : j.1 < δ := by omega
            have h1 : polyChain K (a' j) t (ℓ' j + 1) = polyChain K (a ⟨j.1, hj⟩) t (ℓ ⟨j.1, hj⟩) := by
              simp [a, ℓ, j.2]
            rw [h1]
            exact le_iSup (fun i : Fin δ => polyChain K (a i) t (ℓ i)) ⟨j.1, hj⟩
          · intro x hx
            have hval : x = ∑ j : Fin (δ - δ'), bC.repr ⟨x, hx⟩ j • (bC j : L) := by
              have h := congrArg C.subtype (bC.sum_repr ⟨x, hx⟩).symm
              rw [map_sum] at h; exact h
            rw [hval]
            refine Submodule.sum_mem _ fun j _ => ?_
            have hidx : δ' + j.1 < δ := by omega
            have hnot : ¬ (δ' + j.1 < δ') := by omega
            have h1 : polyChain K (a ⟨δ' + j.1, hidx⟩) t (ℓ ⟨δ' + j.1, hidx⟩) = K ∙ (bC j : L) := by
              have hsub : (δ' + j.1) - δ' = j.1 := by omega
              simp [a, ℓ, hnot, polyChain_one, hsub]
            refine Submodule.mem_iSup_of_mem ⟨δ' + j.1, hidx⟩ ?_
            rw [h1]
            exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
      have hindep : iSupIndep (fun i : Fin δ => polyChain K (a i) t (ℓ i)) := by
        haveI : ∀ i : Fin δ, Module.Finite K (polyChain K (a i) t (ℓ i)) :=
          fun i => finite_polyChain (a i) t (ℓ i)
        apply iSupIndep_of_sum_finrank_eq
        rw [hsup_all, hWd]
        have hfin_i : ∀ i : Fin δ, Module.finrank K (polyChain K (a i) t (ℓ i)) = ℓ i :=
          fun i => finrank_polyChain (ha0 i) ht (ℓ i)
        simp_rw [hfin_i]
        exact hsum_ℓ
      exact ⟨a, ℓ, haW, ha0, hℓ1, hsum_ℓ, hsup_all, hindep⟩

end TranscendenceAndChains

section LinearCauchyDavenportAndVosper

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- **Lemma 3(a) (Linear Cauchy–Davenport over algebraically closed fields, all characteristics):**
If `K` is algebraically closed, `L / K` is a field extension, and `V1, V2 ⊆ L` are
finite-dimensional `K`-subspaces of dimensions `m ≥ 1` and `n ≥ 1`, then
`dim_K(V1 · V2) ≥ m + n - 1`. -/
theorem lemma_3a_linear_cauchy_davenport [IsAlgClosed K]
    (V1 V2 : Submodule K L) [Module.Finite K V1] [Module.Finite K V2]
    (h1 : 1 ≤ Module.finrank K V1) (h2 : 1 ≤ Module.finrank K V2) :
    Module.finrank K V1 + Module.finrank K V2 - 1 ≤ Module.finrank K ↥(V1 * V2) := by
  -- Strong induction on `n = Module.finrank K V2`.
  suffices hall : ∀ n : ℕ, 1 ≤ n →
      ∀ (V1 V2 : Submodule K L) [Module.Finite K V1] [Module.Finite K V2],
        1 ≤ Module.finrank K V1 → Module.finrank K V2 = n →
        Module.finrank K V1 + n - 1 ≤ Module.finrank K ↥(V1 * V2) by
    exact hall (Module.finrank K V2) h2 V1 V2 h1 rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn V1 V2 _ _ hV1 hV2
    classical
    have hV2_ne : ∃ v2 ∈ V2, v2 ≠ 0 := by
      by_contra hall; push Not at hall
      have hbot : V2 = ⊥ := (Submodule.eq_bot_iff V2).mpr hall
      rw [hbot, finrank_bot] at hV2; omega
    obtain ⟨v2, hv2V2, hv2_ne⟩ := hV2_ne
    by_cases hn1 : n = 1
    · -- Base case `n = 1`: `v2 • V1 ≤ V1 * V2` has finrank `finrank V1`.
      have hle : V1.map (mulLeftF (F := K) v2) ≤ V1 * V2 := by
        rintro _ ⟨v1, hv1, rfl⟩
        change v2 * v1 ∈ V1 * V2
        rw [mul_comm v2 v1]
        exact Submodule.mul_mem_mul (show v1 ∈ V1 from hv1) hv2V2
      haveI : Module.Finite K ↥(V1 * V2) := finite_mul V1 V2
      have hdim_map : Module.finrank K ↥(V1.map (mulLeftF (F := K) v2)) = Module.finrank K V1 :=
        finrank_map_mulLeftF hv2_ne V1
      have hmono := Submodule.finrank_mono hle
      rw [hdim_map] at hmono
      omega
    · -- Inductive step `n ≥ 2`: find `e ≠ 0` with `V1 ⊓ e V2 ≠ ⊥` and `¬ (e V2 ≤ V1)`.
      have hn2 : 2 ≤ n := by omega
      have hex_e : ∃ e : L, e ≠ 0 ∧ V1 ⊓ V2.map (mulLeftF (F := K) e) ≠ ⊥ ∧
          ¬ (V2.map (mulLeftF (F := K) e) ≤ V1) := by
        by_contra hno
        push Not at hno
        -- Pick `t ∈ v2⁻¹ • V2 \ K` (exists since `dim(v2⁻¹ • V2) = n ≥ 2 > 1`).
        let U2 : Submodule K L := V2.map (mulLeftF (F := K) v2⁻¹)
        have hdim_U2 : Module.finrank K U2 = n := by
          rw [← hV2]; exact finrank_map_mulLeftF (inv_ne_zero hv2_ne) V2
        have hex_t : ∃ t ∈ U2, t ∉ Set.range (algebraMap K L) := by
          by_contra hall
          push Not at hall
          have hle1 : U2 ≤ Submodule.span K {(1 : L)} := by
            intro x hx
            obtain ⟨c, rfl⟩ := hall x hx
            rw [Algebra.algebraMap_eq_smul_one]
            exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton 1))
          have hfin1 : Module.finrank K (Submodule.span K {(1 : L)}) ≤ 1 := by
            simpa using finrank_span_le_card ({(1 : L)} : Set L)
          haveI : Module.Finite K (Submodule.span K {(1 : L)}) :=
            Module.Finite.span_of_finite K (Set.finite_singleton 1)
          have hmono := Submodule.finrank_mono hle1
          rw [hdim_U2] at hmono
          omega
        obtain ⟨t, htU2, htK⟩ := hex_t
        obtain ⟨w2, hw2V2, htw2⟩ := htU2
        -- Show `t • V1 ≤ V1`.
        have htV1 : V1.map (mulLeftF (F := K) t) ≤ V1 := by
          rintro _ ⟨v1, hv1, rfl⟩
          by_cases hv1_0 : v1 = 0
          · simp [mulLeftF, hv1_0]
          · let e : L := v1 * v2⁻¹
            have he0 : e ≠ 0 := mul_ne_zero hv1_0 (inv_ne_zero hv2_ne)
            have hv1_in : v1 ∈ V1 ⊓ V2.map (mulLeftF (F := K) e) :=
              ⟨hv1, ⟨v2, hv2V2, by change (v1 * v2⁻¹) * v2 = v1; rw [inv_mul_cancel_right₀ hv2_ne]⟩⟩
            have hne_bot : V1 ⊓ V2.map (mulLeftF (F := K) e) ≠ ⊥ := by
              intro hbot; rw [hbot, Submodule.mem_bot] at hv1_in; exact hv1_0 hv1_in
            have hle := hno e he0 hne_bot
            have : t * v1 = e * w2 := by
              change v2⁻¹ * w2 = t at htw2
              rw [← htw2]; dsimp only [e]; ring
            change t * v1 ∈ V1
            rw [this]
            exact hle ⟨w2, hw2V2, rfl⟩
        have hV1_bot := eq_bot_of_mul_le htK V1 htV1
        rw [hV1_bot, finrank_bot] at hV1; omega
      obtain ⟨e, he0, hne_bot, hnot_le⟩ := hex_e
      -- Linear Dyson Transform: `V1' := V1 ⊔ e V2`, `V2' := e⁻¹ (V1 ⊓ e V2)`.
      let eV2 : Submodule K L := V2.map (mulLeftF (F := K) e)
      have hfin_eV2 : Module.Finite K eV2 := Module.Finite.map V2 (mulLeftF (F := K) e)
      have hdim_eV2 : Module.finrank K eV2 = n := by
        rw [← hV2]; exact finrank_map_mulLeftF he0 V2
      let I : Submodule K L := V1 ⊓ eV2
      have hfin_I : Module.Finite K I :=
        Module.Finite.of_injective (Submodule.inclusion (inf_le_left : I ≤ V1))
          (Submodule.inclusion_injective _)
      set r := Module.finrank K I
      have hr_pos : 1 ≤ r := by
        by_contra h0
        have : r = 0 := by omega
        exact hne_bot (Submodule.finrank_eq_zero.mp this)
      have hr_lt : r < n := by
        by_contra hge
        have hle_r : r ≤ n := by rw [← hdim_eV2]; exact Submodule.finrank_mono inf_le_right
        have hI_eq : I = eV2 := Submodule.eq_of_le_of_finrank_eq inf_le_right (by omega)
        exact hnot_le (by change eV2 ≤ V1; rw [← hI_eq]; exact inf_le_left)
      let V1' : Submodule K L := V1 ⊔ eV2
      let V2' : Submodule K L := I.map (mulLeftF (F := K) e⁻¹)
      have hfin_V1' : Module.Finite K V1' :=
        Module.Finite.of_surjective
          ((Submodule.subtype V1).coprod (Submodule.subtype eV2) |>.codRestrict V1'
            (fun x => Submodule.add_mem_sup x.1.2 x.2.2))
          (by rintro ⟨x, hx⟩; rw [Submodule.mem_sup] at hx; obtain ⟨y, hy, z, hz, rfl⟩ := hx
              exact ⟨(⟨y, hy⟩, ⟨z, hz⟩), Subtype.ext rfl⟩)
      have hfin_V2' : Module.Finite K V2' := Module.Finite.map I (mulLeftF (F := K) e⁻¹)
      have hdim_V1' : Module.finrank K V1' = Module.finrank K V1 + n - r := by
        have hmod := Submodule.finrank_sup_add_finrank_inf_eq V1 eV2
        change Module.finrank K V1' + r = Module.finrank K V1 + Module.finrank K eV2 at hmod
        rw [hdim_eV2] at hmod
        omega
      have hdim_V2' : Module.finrank K V2' = r :=
        finrank_map_mulLeftF (inv_ne_zero he0) I
      -- Key inclusion: `V1' * V2' ≤ V1 * V2`.
      have hprod_le : V1' * V2' ≤ V1 * V2 := by
        rw [Submodule.mul_le]
        intro x hx y hy
        rw [Submodule.mem_sup] at hx
        obtain ⟨v1, hv1, _, ⟨v2', hv2', rfl⟩, rfl⟩ := hx
        obtain ⟨w, hwI, rfl⟩ := hy
        have hwV1 : w ∈ V1 := hwI.1
        obtain ⟨u2, hu2, hwu2⟩ := hwI.2
        have hinv_w : e⁻¹ * w = u2 := by
          change e * u2 = w at hwu2
          rw [← hwu2, inv_mul_cancel_left₀ he0]
        change (v1 + e * v2') * (e⁻¹ * w) ∈ V1 * V2
        have hsplit : (v1 + e * v2') * (e⁻¹ * w) = v1 * u2 + w * v2' := by
          rw [hinv_w]; change e * u2 = w at hwu2; rw [← hwu2]; ring
        rw [hsplit]
        exact Submodule.add_mem _ (Submodule.mul_mem_mul hv1 hu2) (Submodule.mul_mem_mul hwV1 hv2')
      haveI : Module.Finite K ↥(V1 * V2) := finite_mul V1 V2
      have hIH := ih r hr_lt hr_pos V1' V2' (by omega) hdim_V2'
      have hmono := Submodule.finrank_mono hprod_le
      omega

/-- **Lemma 3(b) base case (`n = 2`, all characteristics):**
Immediate consequence of Lemma 4 (Chain Decomposition). -/
theorem lemma_3b_linear_vosper_n2 [IsAlgClosed K]
    (V1 V2 : Submodule K L) [Module.Finite K V1] [Module.Finite K V2]
    (h1 : 2 ≤ Module.finrank K V1) (h2 : Module.finrank K V2 = 2)
    (heq : Module.finrank K ↥(V1 * V2) = Module.finrank K V1 + 1) :
    ∃ (a b t : L), a ≠ 0 ∧ b ≠ 0 ∧ t ∉ Set.range (algebraMap K L) ∧
      V1 = polyChain K a t (Module.finrank K V1) ∧ V2 = polyChain K b t 2 := by
  classical
  let bV2 : Module.Basis (Fin 2) K V2 := (Module.finBasis K V2).reindex (finCongr h2)
  let b : L := (bV2 0 : L)
  let b' : L := (bV2 1 : L)
  have hb0 : b ≠ 0 := fun h0 => bV2.ne_zero 0 (Subtype.ext h0)
  let t : L := b⁻¹ * b'
  have htK : t ∉ Set.range (algebraMap K L) := by
    rintro ⟨c, hc⟩
    have hb'_eq : b' = c • b := by
      rw [Algebra.smul_def]
      calc b' = b * (b⁻¹ * b') := (mul_inv_cancel_left₀ hb0 b').symm
        _ = b * t := rfl
        _ = b * algebraMap K L c := by rw [← hc]
        _ = algebraMap K L c * b := mul_comm _ _
    have hrel : (-c) • bV2 0 + (1 : K) • bV2 1 = 0 := by
      apply Subtype.ext
      change (-c) • b + (1 : K) • b' = 0
      rw [hb'_eq, one_smul, neg_smul, neg_add_cancel]
    have hsum : ∑ i : Fin 2, (if i = 0 then -c else (1 : K)) • bV2 i = 0 := by
      rw [Fin.sum_univ_two]
      simpa using hrel
    have h10 := Fintype.linearIndependent_iff.mp bV2.linearIndependent _ hsum 1
    simp at h10
  have hV2_eq : V2 = polyChain K b t 2 := by
    apply le_antisymm
    · intro x hx
      have hval : x = ∑ i : Fin 2, bV2.repr ⟨x, hx⟩ i • (bV2 i : L) := by
        have h := congrArg V2.subtype (bV2.sum_repr ⟨x, hx⟩).symm
        rw [map_sum] at h; exact h
      rw [Fin.sum_univ_two] at hval
      rw [hval]
      refine Submodule.add_mem _ ?_ ?_
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, by simp [b]⟩)
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, by
          show t ^ 1 * b = b'; dsimp only [t]; rw [pow_one, mul_comm, mul_inv_cancel_left₀ hb0]⟩)
    · rw [polyChain, Submodule.span_le]
      rintro _ ⟨⟨j, hj⟩, rfl⟩
      dsimp only
      have hj01 : j = 0 ∨ j = 1 := by omega
      rcases hj01 with rfl | rfl
      · simpa [b] using (bV2 0).2
      · have : t ^ 1 * b = b' := by
          dsimp only [t]; rw [pow_one, mul_comm, mul_inv_cancel_left₀ hb0]
        rw [this]; exact (bV2 1).2
  -- Show `V1 * V2 = b • (V1 ⊔ t • V1)`.
  have hprod_eq : V1 * V2 = (V1 ⊔ V1.map (mulLeftF (F := K) t)).map (mulLeftF (F := K) b) := by
    apply le_antisymm
    · rw [Submodule.mul_le]
      intro x hx y hy
      rw [hV2_eq, polyChain, Submodule.mem_span_range_iff_exists_fun] at hy
      obtain ⟨c, rfl⟩ := hy
      refine ⟨c 0 • x + c 1 • (t * x),
        Submodule.add_mem_sup (Submodule.smul_mem _ _ hx)
          (Submodule.smul_mem _ _ ⟨x, hx, rfl⟩), ?_⟩
      change b * (c 0 • x + c 1 • (t * x)) = x * ∑ j : Fin 2, c j • (t ^ j.1 * b)
      rw [Fin.sum_univ_two]
      simp only [Fin.val_zero, Fin.val_one, Algebra.smul_def, pow_zero, one_mul, pow_one]
      ring
    · rintro _ ⟨z, hz, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_sup] at hz
      obtain ⟨v1, hv1, _, ⟨v1', hv1', rfl⟩, rfl⟩ := hz
      change b * (v1 + t * v1') ∈ V1 * V2
      have hsplit : b * (v1 + t * v1') = v1 * b + v1' * b' := by
        have htb : b * t = b' := mul_inv_cancel_left₀ hb0 b'
        calc b * (v1 + t * v1') = v1 * b + v1' * (b * t) := by ring
          _ = v1 * b + v1' * b' := by rw [htb]
      rw [hsplit]
      exact Submodule.add_mem _ (Submodule.mul_mem_mul hv1 (bV2 0).2)
        (Submodule.mul_mem_mul hv1' (bV2 1).2)
  have hdim_sup : Module.finrank K ↥(V1 ⊔ V1.map (mulLeftF (F := K) t)) = Module.finrank K V1 + 1 := by
    have hmap_dim := finrank_map_mulLeftF hb0 (V1 ⊔ V1.map (mulLeftF (F := K) t))
    rw [← hprod_eq, heq] at hmap_dim
    exact hmap_dim.symm
  obtain ⟨_, a, ℓ, _, ha0, _, hsum, hsup, _⟩ :=
    lemma_4_chain_decomposition htK V1 (by omega)
  have hδ1 : Module.finrank K ↥(V1 ⊔ V1.map (mulLeftF (F := K) t)) - Module.finrank K V1 = 1 := by
    rw [hdim_sup]; omega
  let i0 : Fin (Module.finrank K ↥(V1 ⊔ V1.map (mulLeftF (F := K) t)) - Module.finrank K V1) :=
    ⟨0, by omega⟩
  have hℓ0 : ℓ i0 = Module.finrank K V1 := by
    have hcard : ∀ i : Fin (Module.finrank K ↥(V1 ⊔ V1.map (mulLeftF (F := K) t)) - Module.finrank K V1),
        i = i0 := fun i => Fin.ext (by omega)
    rw [Finset.sum_eq_single i0] at hsum
    · exact hsum
    · intro i _ hi; exact absurd (hcard i) hi
    · intro h; exact absurd (Finset.mem_univ _) h
  have hV1_eq' : V1 = polyChain K (a i0) t (ℓ i0) := by
    rw [← hsup]
    apply le_antisymm
    · refine iSup_le fun i => ?_
      have hi : i = i0 := Fin.ext (by omega)
      subst hi; exact le_rfl
    · exact le_iSup (fun i => polyChain K (a i) t (ℓ i)) i0
  have hV1_eq : V1 = polyChain K (a i0) t (Module.finrank K V1) := by
    rwa [hℓ0] at hV1_eq'
  exact ⟨a i0, b, t, ha0 i0, hb0, htK, hV1_eq, hV2_eq⟩

end LinearCauchyDavenportAndVosper

section StrassenBlockRank

/-- **Unconditional Strassen-block bilinear rank upper bound (Corollary 1(b)):**
For every field `F` and every `p2 : ℕ`, `targetSubspace F 2 p2 2` is spanned by
`7 * (p2 / 2) + 4 * (p2 % 2) = (7 * p2 + 1) / 2` rank-1 tensors (`R_F(2, p2, 2) ≤ ⌈7 p2 / 2⌉`),
which is strictly less than `4 * p2` whenever `p2 ≥ 2`. -/
theorem strassen_block_rank_2_p2_2 (F : Type*) [Field F] (p2 : ℕ) :
    ∃ (X : Fin (7 * (p2 / 2) + 4 * (p2 % 2)) → Matrix (Fin 2) (Fin p2) F)
      (Y : Fin (7 * (p2 / 2) + 4 * (p2 % 2)) → Matrix (Fin p2) (Fin 2) F),
      targetSubspace F 2 p2 2 ≤
        Submodule.span F (Set.range fun i => workerTensor (X i) (Y i)) := by
  classical
  -- Helper: embed a `2×2` matrix into `Matrix (Fin 2) (Fin p2) F` at columns `c0, c1`.
  let embX (c0 c1 : Fin p2) (M : Matrix (Fin 2) (Fin 2) F) : Matrix (Fin 2) (Fin p2) F :=
    Matrix.of fun u v =>
      if v = c0 then M u 0 else if v = c1 then M u 1 else 0
  let embY (c0 c1 : Fin p2) (M : Matrix (Fin 2) (Fin 2) F) : Matrix (Fin p2) (Fin 2) F :=
    Matrix.of fun v w =>
      if v = c0 then M 0 w else if v = c1 then M 1 w else 0
  -- Index `7 * (p2 / 2) + 4 * (p2 % 2)` via `Fin (p2 / 2) × Fin 7` + `(if odd then Fin 4)`.
  let X : Fin (7 * (p2 / 2) + 4 * (p2 % 2)) → Matrix (Fin 2) (Fin p2) F := fun idx =>
    if h : idx.1 < 7 * (p2 / 2) then
      let b := idx.1 / 7
      let ℓ : Fin 7 := ⟨idx.1 % 7, Nat.mod_lt _ (by omega)⟩
      embX ⟨2 * b, by omega⟩ ⟨2 * b + 1, by omega⟩ (strassenX (F := F) ℓ)
    else
      let r := idx.1 - 7 * (p2 / 2)
      let u : Fin 2 := ⟨r / 2, by omega⟩
      Matrix.single u ⟨p2 - 1, by omega⟩ 1
  let Y : Fin (7 * (p2 / 2) + 4 * (p2 % 2)) → Matrix (Fin p2) (Fin 2) F := fun idx =>
    if h : idx.1 < 7 * (p2 / 2) then
      let b := idx.1 / 7
      let ℓ : Fin 7 := ⟨idx.1 % 7, Nat.mod_lt _ (by omega)⟩
      embY ⟨2 * b, by omega⟩ ⟨2 * b + 1, by omega⟩ (strassenY (F := F) ℓ)
    else
      let r := idx.1 - 7 * (p2 / 2)
      let w : Fin 2 := ⟨r % 2, Nat.mod_lt _ (by omega)⟩
      Matrix.single ⟨p2 - 1, by omega⟩ w 1
  refine ⟨X, Y, ?_⟩
  rw [targetSubspace, Submodule.span_le]
  rintro _ ⟨⟨u, w⟩, rfl⟩
  dsimp only
  -- Express `targetTensor u w` as sum over blocks `b < p2 / 2` (using Strassen) + remainder if `p2 % 2 = 1`.
  have hblock : ∀ b : Fin (p2 / 2),
      ∑ ℓ : Fin 7, strassenZ (F := F) ℓ u w •
        workerTensor (X ⟨7 * b.1 + ℓ.1, by omega⟩) (Y ⟨7 * b.1 + ℓ.1, by omega⟩) =
      Matrix.of fun (uv : Fin 2 × Fin p2) (v'w' : Fin p2 × Fin 2) =>
        if uv.1 = u ∧ v'w'.2 = w ∧ uv.2 = v'w'.1 ∧ (uv.2.1 = 2 * b.1 ∨ uv.2.1 = 2 * b.1 + 1)
        then (1 : F) else 0 := by
    intro b
    ext ⟨u', v⟩ ⟨v', w'⟩
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
    have hidx : ∀ ℓ : Fin 7,
        workerTensor (X ⟨7 * b.1 + ℓ.1, by omega⟩) (Y ⟨7 * b.1 + ℓ.1, by omega⟩) (u', v) (v', w') =
        embX ⟨2 * b.1, by omega⟩ ⟨2 * b.1 + 1, by omega⟩ (strassenX (F := F) ℓ) u' v *
        embY ⟨2 * b.1, by omega⟩ ⟨2 * b.1 + 1, by omega⟩ (strassenY (F := F) ℓ) v' w' := by
      intro ℓ
      have hlt : 7 * b.1 + ℓ.1 < 7 * (p2 / 2) := by omega
      have hdiv : (7 * b.1 + ℓ.1) / 7 = b.1 := by omega
      have hmod : (7 * b.1 + ℓ.1) % 7 = ℓ.1 := by omega
      simp only [workerTensor, Matrix.of_apply, X, Y, dif_pos hlt, hdiv, hmod]
    simp_rw [hidx]
    -- Case split on whether `v` and `v'` are in `{2*b, 2*b + 1}`.
    have hne : (⟨2 * b.1, by omega⟩ : Fin p2) ≠ ⟨2 * b.1 + 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hstr_pt : ∀ (a0 b0 : Fin 2),
        ∑ ℓ : Fin 7, strassenZ (F := F) ℓ u w * (strassenX (F := F) ℓ u' a0 * strassenY (F := F) ℓ b0 w') =
          if u' = u ∧ w' = w ∧ a0 = b0 then (1 : F) else 0 := by
      intro a0 b0
      have h := congrFun (congrFun (strassen_tensor_identity (F := F) u w) (u', a0)) (b0, w')
      simpa [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, workerTensor, targetTensor] using h
    by_cases hv0 : v = ⟨2 * b.1, by omega⟩
    · by_cases hv'0 : v' = ⟨2 * b.1, by omega⟩
      · subst hv0; subst hv'0
        simp only [embX, embY, Matrix.of_apply, ↓reduceIte]
        rw [hstr_pt 0 0]; simp
      · by_cases hv'1 : v' = ⟨2 * b.1 + 1, by omega⟩
        · subst hv0; subst hv'1
          simp only [embX, embY, Matrix.of_apply, ↓reduceIte, hne.symm]
          rw [hstr_pt 0 1]
          simp [Fin.ext_iff, show 2 * b.1 ≠ 2 * b.1 + 1 by omega]
        · simp [embX, embY, hv'0, hv'1, hv0, Ne.symm hv'0]
    · by_cases hv1 : v = ⟨2 * b.1 + 1, by omega⟩
      · by_cases hv'0 : v' = ⟨2 * b.1, by omega⟩
        · subst hv1; subst hv'0
          simp only [embX, embY, Matrix.of_apply, ↓reduceIte, hne.symm]
          rw [hstr_pt 1 0]
          simp [Fin.ext_iff, show 2 * b.1 + 1 ≠ 2 * b.1 by omega]
        · by_cases hv'1 : v' = ⟨2 * b.1 + 1, by omega⟩
          · subst hv1; subst hv'1
            simp only [embX, embY, Matrix.of_apply, ↓reduceIte, hne.symm]
            rw [hstr_pt 1 1]; simp
          · simp [embX, embY, hv'0, hv'1, hv1, Ne.symm hv'1]
      · have hnot : ¬ (v.1 = 2 * b.1 ∨ v.1 = 2 * b.1 + 1) := by
          rintro (h | h)
          · exact hv0 (Fin.ext h)
          · exact hv1 (Fin.ext h)
        simp [embX, embY, hv0, hv1, hnot]
  have hmem_blocks : (∑ b : Fin (p2 / 2), ∑ ℓ : Fin 7, strassenZ (F := F) ℓ u w •
      workerTensor (X ⟨7 * b.1 + ℓ.1, by omega⟩) (Y ⟨7 * b.1 + ℓ.1, by omega⟩)) ∈
      Submodule.span F (Set.range fun i => workerTensor (X i) (Y i)) :=
    Submodule.sum_mem _ fun b _ => Submodule.sum_mem _ fun ℓ _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨7 * b.1 + ℓ.1, by omega⟩, rfl⟩)
  by_cases hmod : p2 % 2 = 0
  · have heq : targetTensor (F := F) u w = ∑ b : Fin (p2 / 2), ∑ ℓ : Fin 7, strassenZ (F := F) ℓ u w •
        workerTensor (X ⟨7 * b.1 + ℓ.1, by omega⟩) (Y ⟨7 * b.1 + ℓ.1, by omega⟩) := by
      simp_rw [hblock]
      ext ⟨u', v⟩ ⟨v', w'⟩
      simp only [targetTensor, Matrix.of_apply, Matrix.sum_apply]
      let b0 : Fin (p2 / 2) := ⟨v.1 / 2, by omega⟩
      rw [Finset.sum_eq_single b0]
      · have hv_in : v.1 = 2 * b0.1 ∨ v.1 = 2 * b0.1 + 1 := by dsimp [b0]; omega
        simp [hv_in]
      · intro b _ hbb0
        have hv_out : ¬ (v.1 = 2 * b.1 ∨ v.1 = 2 * b.1 + 1) := by
          rintro (h | h) <;> exact hbb0 (Fin.ext (by dsimp [b0]; omega))
        simp [hv_out]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [heq]; exact hmem_blocks
  · have hmod1 : p2 % 2 = 1 := by omega
    let idx_rem : Fin (7 * (p2 / 2) + 4 * (p2 % 2)) :=
      ⟨7 * (p2 / 2) + (2 * u.1 + w.1), by omega⟩
    have hrem_in : workerTensor (X idx_rem) (Y idx_rem) ∈
        Submodule.span F (Set.range fun i => workerTensor (X i) (Y i)) :=
      Submodule.subset_span ⟨idx_rem, rfl⟩
    have hrem_eq : workerTensor (X idx_rem) (Y idx_rem) =
        Matrix.of fun (uv : Fin 2 × Fin p2) (v'w' : Fin p2 × Fin 2) =>
          if uv.1 = u ∧ v'w'.2 = w ∧ uv.2 = v'w'.1 ∧ uv.2.1 = p2 - 1 then (1 : F) else 0 := by
      ext ⟨u', v⟩ ⟨v', w'⟩
      have hnot : ¬ (idx_rem.1 < 7 * (p2 / 2)) := by dsimp [idx_rem]; omega
      have hdiv : (idx_rem.1 - 7 * (p2 / 2)) / 2 = u.1 := by dsimp [idx_rem]; omega
      have hrem : (idx_rem.1 - 7 * (p2 / 2)) % 2 = w.1 := by dsimp [idx_rem]; omega
      simp only [workerTensor, Matrix.of_apply, X, Y, dif_neg hnot, hdiv, hrem, Fin.eta]
      by_cases hu : u = u' <;> by_cases hv : (⟨p2 - 1, by omega⟩ : Fin p2) = v <;>
        by_cases hv' : (⟨p2 - 1, by omega⟩ : Fin p2) = v' <;> by_cases hw : w = w'
      · subst hu; subst hv; subst hv'; subst hw; simp [Matrix.single_apply]
      · subst hu; subst hv; subst hv'; simp [Matrix.single_apply, hw, Ne.symm hw]
      · subst hu; subst hv; subst hw; simp [Matrix.single_apply, hv', Ne.symm hv']
      · subst hu; subst hv; simp [Matrix.single_apply, hv', hw, Ne.symm hw]
      · subst hu; subst hv'; subst hw; simp [Matrix.single_apply, hv, Ne.symm hv]
      · subst hu; subst hv'; simp [Matrix.single_apply, hv, hw, Ne.symm hv]
      · subst hu; subst hw; simp [Matrix.single_apply, hv, hv', show v.1 ≠ p2 - 1 from fun h => hv (Fin.ext h.symm)]
      · subst hu; simp [Matrix.single_apply, hv, hv', hw, Ne.symm hw]
      · subst hv; subst hv'; subst hw; simp [Matrix.single_apply, hu, Ne.symm hu]
      · subst hv; subst hv'; simp [Matrix.single_apply, hu, hw, Ne.symm hu]
      · subst hv; subst hw; simp [Matrix.single_apply, hu, hv', Ne.symm hu]
      · subst hv; simp [Matrix.single_apply, hu, hv', hw, Ne.symm hu]
      · subst hv'; subst hw; simp [Matrix.single_apply, hu, hv, Ne.symm hu]
      · subst hv'; simp [Matrix.single_apply, hu, hv, hw, Ne.symm hu]
      · subst hw; simp [Matrix.single_apply, hu, hv, hv', Ne.symm hu]
      · simp [Matrix.single_apply, hu, hv, hv', hw, Ne.symm hu]
    have heq : targetTensor (F := F) u w =
        (∑ b : Fin (p2 / 2), ∑ ℓ : Fin 7, strassenZ (F := F) ℓ u w •
          workerTensor (X ⟨7 * b.1 + ℓ.1, by omega⟩) (Y ⟨7 * b.1 + ℓ.1, by omega⟩)) +
        workerTensor (X idx_rem) (Y idx_rem) := by
      simp_rw [hblock, hrem_eq]
      ext ⟨u', v⟩ ⟨v', w'⟩
      simp only [targetTensor, Matrix.of_apply, Matrix.add_apply, Matrix.sum_apply]
      by_cases hvlast : v.1 = p2 - 1
      · have hzero : ∑ b : Fin (p2 / 2),
            (if u' = u ∧ w' = w ∧ v = v' ∧ (v.1 = 2 * b.1 ∨ v.1 = 2 * b.1 + 1)
             then (1 : F) else 0) = 0 := by
          refine Finset.sum_eq_zero fun b _ => ?_
          have : ¬ (v.1 = 2 * b.1 ∨ v.1 = 2 * b.1 + 1) := by omega
          simp [this]
        rw [hzero, zero_add]
        simp [hvlast]
      · let b0 : Fin (p2 / 2) := ⟨v.1 / 2, by omega⟩
        rw [Finset.sum_eq_single b0]
        · have hv_in : v.1 = 2 * b0.1 ∨ v.1 = 2 * b0.1 + 1 := by dsimp [b0]; omega
          simp [hv_in, hvlast]
        · intro b _ hbb0
          have hv_out : ¬ (v.1 = 2 * b.1 ∨ v.1 = 2 * b.1 + 1) := by
            rintro (h | h) <;> exact hbb0 (Fin.ext (by dsimp [b0]; omega))
          simp [hv_out]
        · intro h; exact absurd (Finset.mem_univ _) h
    rw [heq]
    exact Submodule.add_mem _ hmem_blocks hrem_in

lemma strassen_block_rank_lt_4p2 {p2 : ℕ} (hp2 : 2 ≤ p2) :
    7 * (p2 / 2) + 4 * (p2 % 2) < 4 * p2 := by omega

end StrassenBlockRank

end InfoTheory.PaperProofs.CodedMatrixMultRecoveryThreshold
