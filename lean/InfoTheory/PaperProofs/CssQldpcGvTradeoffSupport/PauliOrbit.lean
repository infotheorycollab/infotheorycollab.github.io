import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.BigOperators

/-!
# Paired-orbit coupling for `GL_m(𝔽₂)` inverse-transpose action (`thm:pauli-hashing`)

For every `m ≥ 2`:
1. `GL_m(𝔽₂)` acts transitively on `𝔽₂^m \ {0}` (orbit size `2^m - 1`).
2. The coupled action `A ↦ (A⁻¹ *ᵥ x, Aᵀ *ᵥ z)` preserves `x ⬝ᵥ z` and acts transitively on
   each nonzero-pair fiber `{ (x, z) ≠ (0, 0) | x ⬝ᵥ z = c }` (`c ∈ {0, 1}`).
3. Fiber sizes are `(2^m - 1) * 2^{m - 1}` (for `c = 1`) and `(2^m - 1) * (2^{m - 1} - 1)`
   (for `c = 0`), both at least `(1/3) * (2^m - 1)^2` since `m ≥ 2`.
4. Hence for any product of `n` independent uniform `A_j ∈ GL_m(𝔽₂)` and any `x, z ∈ (𝔽₂^m)^n`,
   the probability of hitting any pair set `T_X × T_Z` is at most `3^n` times the product
   of the marginal orbit-hit probabilities.
-/

open scoped BigOperators Matrix

namespace InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.PauliOrbit

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

abbrev GL2 (m : ℕ) : Type := Matrix.GeneralLinearGroup (Fin m) (ZMod 2)
abbrev Vec2 (m : ℕ) : Type := Fin m → ZMod 2

/-- Inverse-transpose action of `GL_m(𝔽₂)` on pairs `(x, z) : Vec2 m × Vec2 m`. -/
def glPairAct {m : ℕ} (A : GL2 m) (x z : Vec2 m) : Vec2 m × Vec2 m :=
  (A.inv *ᵥ x, A.valᵀ *ᵥ z)

/-- The coupled action preserves the binary dot product. -/
theorem glPairAct_dotProduct {m : ℕ} (A : GL2 m) (x z : Vec2 m) :
    (glPairAct A x z).1 ⬝ᵥ (glPairAct A x z).2 = x ⬝ᵥ z := by
  simp only [glPairAct]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
    Matrix.mulVec_mulVec, show A.val * A.inv = 1 from A.mul_inv, Matrix.one_mulVec]

/-- For any `x ≠ 0` and `z ≠ 0` with `x ⬝ᵥ z = 1`, there exists `B ∈ GL_m(𝔽₂)` mapping
`(x, z)` to `(e_0, e_0)`. -/
theorem exists_gl_pair_dot_one {m : ℕ} (hm : 1 ≤ m) {x z : Vec2 m}
    (hx : x ≠ 0) (hz : z ≠ 0) (hdot : x ⬝ᵥ z = 1) :
    ∃ B : GL2 m, glPairAct B x z = (Pi.single ⟨0, hm⟩ 1, Pi.single ⟨0, hm⟩ 1) := by
  let φ : Vec2 m →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun v => v ⬝ᵥ z
      map_add' := fun u v => add_dotProduct u v z
      map_smul' := fun a v => by simp [smul_dotProduct] }
  let H : Submodule (ZMod 2) (Vec2 m) := LinearMap.ker φ
  have hx_notH : x ∉ H := by
    intro hmem
    have : x ⬝ᵥ z = 0 := hmem
    rw [hdot] at this
    exact one_ne_zero this
  have hfin_H : Module.finrank (ZMod 2) H = m - 1 := by
    have hsurj : Function.Surjective φ := fun c => ⟨c • x, by simp [φ, hdot]⟩
    have h := φ.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
      Module.finrank_pi, Fintype.card_fin] at h
    exact Nat.eq_sub_of_add_eq' h
  let bH : Module.Basis (Fin (m - 1)) (ZMod 2) H := Module.finBasisOfFinrankEq _ _ hfin_H
  let v : Fin m → Vec2 m := fun j =>
    if hj : j.val = 0 then x else (bH ⟨j.val - 1, by omega⟩).val
  have hv_li : LinearIndependent (ZMod 2) v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hdot_c : (∑ j : Fin m, c j • v j) ⬝ᵥ z = 0 := by rw [hc, zero_dotProduct]
    rw [sum_dotProduct] at hdot_c
    have hc0 : c ⟨0, hm⟩ = 0 := by
      rw [Finset.sum_eq_single ⟨0, hm⟩] at hdot_c
      · simpa [v, smul_dotProduct, hdot] using hdot_c
      · intro j _ hne
        have hj0 : j.val ≠ 0 := fun h => hne (Fin.ext h)
        have hmem : (bH ⟨j.val - 1, by omega⟩).val ⬝ᵥ z = 0 := (bH ⟨j.val - 1, by omega⟩).property
        simp [v, hj0, smul_dotProduct, hmem]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hrest : ∑ r : Fin (m - 1), c ⟨r.val + 1, by omega⟩ • (bH r).val = 0 := by
      have := hc
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hm⟩ : Fin m)), hc0, zero_smul, zero_add] at this
      rw [← this]
      refine Finset.sum_bij (fun r _ => (⟨r.val + 1, by omega⟩ : Fin m)) ?_ ?_ ?_ ?_
      · intro r _; exact Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩
      · intro r1 _ r2 _ h; ext; have := congrArg Fin.val h; dsimp at this; omega
      · intro j hj
        have hj0 : j.val ≠ 0 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
        exact ⟨⟨j.val - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
      · intro r _; simp [v]
    have hcr : ∀ r : Fin (m - 1), c ⟨r.val + 1, by omega⟩ = 0 := by
      have hsub : ∑ r : Fin (m - 1), c ⟨r.val + 1, by omega⟩ • bH r = 0 := by
        apply Subtype.ext
        rw [Submodule.coe_sum]; exact hrest
      exact Fintype.linearIndependent_iff.mp bH.linearIndependent _ hsub
    intro j
    by_cases hj0 : j.val = 0
    · have hj : j = ⟨0, hm⟩ := Fin.ext hj0
      rw [hj]; exact hc0
    · have hj : j = ⟨(j.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hj]; exact hcr ⟨j.val - 1, by omega⟩
  let M : Matrix (Fin m) (Fin m) (ZMod 2) := fun i j => v j i
  have hinj : Function.Injective M.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hsum : ∑ j : Fin m, c j • v j = 0 := by
      funext i
      have hi : (M *ᵥ c) i = 0 := congrFun hc i
      simpa [M, Matrix.mulVec, dotProduct, mul_comm] using hi
    funext j
    exact Fintype.linearIndependent_iff.mp hv_li c hsum j
  let eM := LinearEquiv.ofBijective M.mulVecLin ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let N : Matrix (Fin m) (Fin m) (ZMod 2) := LinearMap.toMatrix' eM.symm.toLinearMap
  have hMN : M * N = 1 := by
    ext i j
    have h1 := congrFun (eM.apply_symm_apply (Pi.single j 1)) i
    have h2 : (M * N) i j = (M *ᵥ (N *ᵥ Pi.single j 1)) i := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_single_one]; rfl
    rw [h2]
    have h3 : N *ᵥ Pi.single j 1 = eM.symm (Pi.single j 1) := by
      change (Matrix.toLin' N) (Pi.single j 1) = _
      rw [show N = LinearMap.toMatrix' eM.symm.toLinearMap from rfl, Matrix.toLin'_toMatrix']
      rfl
    rw [h3]
    change eM (eM.symm (Pi.single j 1)) i = (1 : Matrix (Fin m) (Fin m) (ZMod 2)) i j
    rw [h1, Matrix.one_apply, Pi.single_apply]
  have hNM : N * M = 1 := mul_eq_one_comm.mp hMN
  let B : GL2 m := ⟨M, N, hMN, hNM⟩
  refine ⟨B, Prod.ext ?_ ?_⟩
  · have hBe : B.val *ᵥ Pi.single ⟨0, hm⟩ 1 = x := by
      funext i
      simp [B, M, Matrix.mulVec, dotProduct, Pi.single_apply, v]
    have := congrArg (B.inv *ᵥ ·) hBe
    rw [Matrix.mulVec_mulVec, show B.inv * B.val = 1 from B.inv_mul, Matrix.one_mulVec] at this
    exact this.symm
  · funext j
    simp only [glPairAct, B, Matrix.mulVec, dotProduct, Pi.single_apply]
    have htr : ∀ i, Mᵀ j i = v j i := fun i => rfl
    simp_rw [htr]
    by_cases hj0 : j.val = 0
    · have hj : j = ⟨0, hm⟩ := Fin.ext hj0
      subst hj
      simp only [ite_true, v, dite_true]
      exact hdot
    · have hj : j ≠ ⟨0, hm⟩ := fun h => hj0 (congrArg Fin.val h)
      simp only [hj, ite_false]
      have hvn : v j = (bH ⟨j.val - 1, by omega⟩).val := dif_neg hj0
      rw [hvn]
      exact (bH ⟨j.val - 1, by omega⟩).property

/-- Ratio bound for `m ≥ 2`: `3 * (2^(m-1) - 1) ≥ 2^m - 1`. -/
theorem orbit_ratio_ge_third {m : ℕ} (hm : 2 ≤ m) :
    2 ^ m - 1 ≤ 3 * (2 ^ (m - 1) - 1) := by
  have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
    cases m with
    | zero => omega
    | succ k => simp [pow_succ, mul_comm]
  have hge2 : 2 ≤ 2 ^ (m - 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- Exact count of nonzero vectors orthogonal to a fixed nonzero `x : Vec2 m`. -/
theorem card_orth_nonzero {m : ℕ} (hm : 1 ≤ m) {x : Vec2 m} (hx : x ≠ 0) :
    (Finset.univ.filter fun z : Vec2 m => z ≠ 0 ∧ x ⬝ᵥ z = 0).card = 2 ^ (m - 1) - 1 := by
  classical
  let φ : Vec2 m →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun z => x ⬝ᵥ z
      map_add' := fun u v => dotProduct_add x u v
      map_smul' := fun a z => by simp [dotProduct_smul] }
  have hsurj : Function.Surjective φ := by
    have hex : ∃ i : Fin m, x i ≠ 0 := by
      by_contra h; push Not at h; exact hx (funext h)
    obtain ⟨i, hi⟩ := hex
    intro c
    refine ⟨c • Pi.single i 1, ?_⟩
    have hxi : x i = 1 := by
      revert hi; generalize x i = v; fin_cases v
      · intro h; exact absurd rfl h
      · intro _; rfl
    simp [φ, dotProduct, Pi.single_apply, hxi]
  have hdim : Module.finrank (ZMod 2) (LinearMap.ker φ) = m - 1 := by
    have h := φ.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
      Module.finrank_pi, Fintype.card_fin] at h
    exact Nat.eq_sub_of_add_eq' h
  have hcard_ker : (Finset.univ.filter fun z : Vec2 m => x ⬝ᵥ z = 0).card = 2 ^ (m - 1) := by
    have h1 : Fintype.card (LinearMap.ker φ) = 2 ^ (m - 1) := by
      let b := Module.finBasisOfFinrankEq (ZMod 2) (LinearMap.ker φ) hdim
      simpa using Fintype.card_congr b.equivFun.toEquiv
    rw [← h1, Fintype.card_subtype]
    congr 1; ext z; simp [φ]
  have h0_mem : (0 : Vec2 m) ∈ Finset.univ.filter fun z : Vec2 m => x ⬝ᵥ z = 0 := by simp
  have : (Finset.univ.filter fun z : Vec2 m => z ≠ 0 ∧ x ⬝ᵥ z = 0) =
      (Finset.univ.filter fun z : Vec2 m => x ⬝ᵥ z = 0).erase 0 := by
    ext z; simp [and_comm]
  rw [this, Finset.card_erase_of_mem h0_mem, hcard_ker]

/-- Exact count of vectors with dot product `1` against a fixed nonzero `x : Vec2 m`. -/
theorem card_dot_one {m : ℕ} (hm : 1 ≤ m) {x : Vec2 m} (hx : x ≠ 0) :
    (Finset.univ.filter fun z : Vec2 m => x ⬝ᵥ z = 1).card = 2 ^ (m - 1) := by
  classical
  have h0 := card_orth_nonzero hm hx
  have hsum : (Finset.univ.filter fun z : Vec2 m => x ⬝ᵥ z = 0).card +
      (Finset.univ.filter fun z : Vec2 m => x ⬝ᵥ z = 1).card = 2 ^ m := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun z : Vec2 m => x ⬝ᵥ z = 0)
    have h1 : (Finset.univ.filter fun z : Vec2 m => ¬ x ⬝ᵥ z = 0) =
        Finset.univ.filter fun z : Vec2 m => x ⬝ᵥ z = 1 := by
      ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hne0_iff : ∀ a : ZMod 2, a ≠ 0 ↔ a = 1 := by
        intro a
        have := a.val_lt
        constructor
        · intro h
          have hv : a.val ≠ 0 := fun hv => h (by
            have := ZMod.natCast_zmod_val a; rw [hv] at this; simpa using this.symm)
          have hv1 : a.val = 1 := by omega
          exact (ZMod.natCast_zmod_val a).symm.trans (by simp [hv1])
        · rintro rfl; exact one_ne_zero
      exact hne0_iff (x ⬝ᵥ z)
    rw [h1, Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at h
    simpa using h
  have hker : (Finset.univ.filter fun z : Vec2 m => x ⬝ᵥ z = 0).card = 2 ^ (m - 1) := by
    have hmem : (0 : Vec2 m) ∈ Finset.univ.filter fun z : Vec2 m => x ⬝ᵥ z = 0 := by simp
    have : (Finset.univ.filter fun z : Vec2 m => z ≠ 0 ∧ x ⬝ᵥ z = 0) =
        (Finset.univ.filter fun z : Vec2 m => x ⬝ᵥ z = 0).erase 0 := by ext z; simp [and_comm]
    rw [this, Finset.card_erase_of_mem hmem] at h0
    have hpos : 1 ≤ (Finset.univ.filter fun z : Vec2 m => x ⬝ᵥ z = 0).card :=
      Finset.one_le_card.mpr ⟨0, hmem⟩
    have hpow : 1 ≤ 2 ^ (m - 1) := Nat.one_le_pow _ _ (by decide)
    omega
  have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
    cases m with
    | zero => omega
    | succ k => simp [pow_succ, mul_comm]
  omega

/-- Helper: construct `B : GL2 m` from a linearly independent column family `v : Fin m → Vec2 m`. -/
noncomputable def glOfCols {m : ℕ} (v : Fin m → Vec2 m) (hv : LinearIndependent (ZMod 2) v) :
    GL2 m := by
  let M : Matrix (Fin m) (Fin m) (ZMod 2) := fun i j => v j i
  have hinj : Function.Injective M.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hsum : ∑ j : Fin m, c j • v j = 0 := by
      funext i
      have hi : ∑ j : Fin m, M i j * c j = 0 := congrFun hc i
      simpa [M, mul_comm] using hi
    funext j
    exact Fintype.linearIndependent_iff.mp hv c hsum j
  let eM := LinearEquiv.ofBijective M.mulVecLin ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let N : Matrix (Fin m) (Fin m) (ZMod 2) := LinearMap.toMatrix' eM.symm.toLinearMap
  have hMN : M * N = 1 := by
    ext i j
    have h1 := congrFun (eM.apply_symm_apply (Pi.single j 1)) i
    have h2 : (M * N) i j = (M *ᵥ (N *ᵥ Pi.single j 1)) i := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_single_one]; rfl
    rw [h2]
    have h3 : N *ᵥ Pi.single j 1 = eM.symm (Pi.single j 1) := by
      change (Matrix.toLin' N) (Pi.single j 1) = _
      rw [show N = LinearMap.toMatrix' eM.symm.toLinearMap from rfl, Matrix.toLin'_toMatrix']
      rfl
    rw [h3]
    change eM (eM.symm (Pi.single j 1)) i = (1 : Matrix (Fin m) (Fin m) (ZMod 2)) i j
    rw [h1, Matrix.one_apply, Pi.single_apply]
  exact ⟨M, N, hMN, mul_eq_one_comm.mp hMN⟩

/-- Transitivity of `GL_m(𝔽₂)` on nonzero vectors: every `x ≠ 0` maps to `e_0`. -/
theorem exists_gl_vec_to_e0 {m : ℕ} (hm : 1 ≤ m) {x : Vec2 m} (hx : x ≠ 0) :
    ∃ B : GL2 m, B.inv *ᵥ x = Pi.single ⟨0, hm⟩ 1 := by
  have hx_li : LinearIndepOn (ZMod 2) id ({x} : Set (Vec2 m)) := by
    rw [linearIndepOn_singleton_iff]
    exact hx
  obtain ⟨b, -, hxb_sub, hspan, hbli⟩ :=
    exists_linearIndepOn_id_extension hx_li (Set.subset_univ ({x} : Set (Vec2 m)))
  have hxb : x ∈ b := hxb_sub rfl
  letI : Fintype b := Fintype.ofFinite b
  have hbcard : Fintype.card b = m := by
    have h1 := finrank_span_set_eq_card hbli
    rw [show Submodule.span (ZMod 2) b = ⊤ from eq_top_iff.mpr (fun y _ => hspan (Set.mem_univ y)),
      finrank_top, Module.finrank_pi, Fintype.card_fin] at h1
    simpa using h1.symm
  let eB : Fin m ≃ b := (Fintype.equivFinOfCardEq hbcard).symm
  let τ : Equiv.Perm (Fin m) := Equiv.swap ⟨0, hm⟩ (eB.symm ⟨x, hxb⟩)
  let v : Fin m → Vec2 m := fun j => (eB (τ j)).val
  have hv_li : LinearIndependent (ZMod 2) v :=
    hbli.comp (eB ∘ τ) (eB.injective.comp τ.injective)
  let B := glOfCols v hv_li
  refine ⟨B, ?_⟩
  have hBe : B.val *ᵥ Pi.single ⟨0, hm⟩ 1 = x := by
    funext i
    simp [B, glOfCols, Matrix.mulVec, dotProduct, Pi.single_apply, v, τ, Equiv.swap_apply_left]
  have := congrArg (B.inv *ᵥ ·) hBe
  rw [Matrix.mulVec_mulVec, show B.inv * B.val = 1 from B.inv_mul, Matrix.one_mulVec] at this
  exact this.symm

/-- For any `x ≠ 0, z ≠ 0` with `x ⬝ᵥ z = 0` (`m ≥ 2`), there exists `B ∈ GL_m(𝔽₂)`
mapping `(x, z)` to `(e_0, e_{m-1})`. -/
theorem exists_gl_pair_dot_zero {m : ℕ} (hm : 2 ≤ m) {x z : Vec2 m}
    (hx : x ≠ 0) (hz : z ≠ 0) (hdot : x ⬝ᵥ z = 0) :
    ∃ B : GL2 m, glPairAct B x z = (Pi.single ⟨0, by omega⟩ 1, Pi.single ⟨m - 1, by omega⟩ 1) := by
  let φ : Vec2 m →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun v => v ⬝ᵥ z
      map_add' := fun u v => add_dotProduct u v z
      map_smul' := fun a v => by simp [smul_dotProduct] }
  have hsurj : Function.Surjective φ := by
    have hex : ∃ i : Fin m, z i ≠ 0 := by
      by_contra h; push Not at h; exact hz (funext h)
    obtain ⟨i, hi⟩ := hex
    have hzi : z i = 1 := by
      revert hi
      generalize z i = v
      fin_cases v
      · intro h; exact absurd rfl h
      · intro _; rfl
    intro c
    exact ⟨c • Pi.single i 1, by simp [φ, dotProduct, Pi.single_apply, hzi]⟩
  obtain ⟨u, hu⟩ := hsurj 1
  have huz : u ⬝ᵥ z = 1 := hu
  let H := LinearMap.ker φ
  have hxH : x ∈ H := hdot
  have hx_li : LinearIndepOn (ZMod 2) id ({(⟨x, hxH⟩ : H)} : Set H) := by
    rw [linearIndepOn_singleton_iff]
    exact fun h => hx (congrArg Subtype.val h)
  obtain ⟨b, -, hxb, hspan, hbli⟩ :=
    exists_linearIndepOn_id_extension hx_li (Set.subset_univ _)
  have hfin_H : Module.finrank (ZMod 2) H = m - 1 := by
    have h := φ.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
      Module.finrank_pi, Fintype.card_fin] at h
    exact Nat.eq_sub_of_add_eq' h
  letI : Fintype b := Fintype.ofFinite b
  have hbcard : Fintype.card b = m - 1 := by
    have h1 := finrank_span_set_eq_card hbli
    rw [show Submodule.span (ZMod 2) b = ⊤ from eq_top_iff.mpr (fun y _ => hspan (Set.mem_univ y)),
      finrank_top, hfin_H] at h1
    simpa using h1.symm
  let eB : Fin (m - 1) ≃ b := (Fintype.equivFinOfCardEq hbcard).symm
  let τ : Equiv.Perm (Fin (m - 1)) := Equiv.swap ⟨0, by omega⟩ (eB.symm ⟨⟨x, hxH⟩, hxb rfl⟩)
  let v : Fin m → Vec2 m := fun j =>
    if hj : j.val < m - 1 then (eB (τ ⟨j.val, hj⟩)).val.val else u
  have hv_li : LinearIndependent (ZMod 2) v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hdot_c : (∑ j : Fin m, c j • v j) ⬝ᵥ z = 0 := by rw [hc, zero_dotProduct]
    rw [sum_dotProduct] at hdot_c
    have hlast : c ⟨m - 1, by omega⟩ = 0 := by
      rw [Finset.sum_eq_single ⟨m - 1, by omega⟩] at hdot_c
      · simpa [v, smul_dotProduct, huz] using hdot_c
      · intro j _ hne
        have hj : j.val < m - 1 := by
          have h1 : j.val ≠ m - 1 := fun h => hne (Fin.ext h)
          have h2 : j.val < m := j.isLt
          omega
        have hmem : (eB (τ ⟨j.val, hj⟩)).val.val ⬝ᵥ z = 0 := (eB (τ ⟨j.val, hj⟩)).val.property
        simp [v, hj, smul_dotProduct, hmem]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hrest : ∑ r : Fin (m - 1), c ⟨r.val, by omega⟩ • (eB (τ r)).val.val = 0 := by
      have := hc
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨m - 1, by omega⟩ : Fin m)),
        hlast, zero_smul, zero_add] at this
      rw [← this]
      refine Finset.sum_bij (fun r _ => (⟨r.val, by omega⟩ : Fin m)) ?_ ?_ ?_ ?_
      · intro r _; exact Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩
      · intro r1 _ r2 _ h; ext; simpa using congrArg Fin.val h
      · intro j hj
        have hlt : j.val < m - 1 := by
          have h1 : j.val ≠ m - 1 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
          have h2 : j.val < m := j.isLt
          omega
        exact ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro r _; simp [v, r.isLt]
    have hsub_li : LinearIndependent (ZMod 2) (fun r : Fin (m - 1) => (eB (τ r)).val) :=
      hbli.comp (eB ∘ τ) (eB.injective.comp τ.injective)
    have hcr := Fintype.linearIndependent_iff.mp hsub_li (fun r => c ⟨r.val, by omega⟩) (by
      apply Subtype.ext
      rw [Submodule.coe_sum]; exact hrest)
    intro j
    by_cases hj : j.val < m - 1
    · exact hcr ⟨j.val, hj⟩
    · have h2 : j.val < m := j.isLt
      have : j = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [this]; exact hlast
  let B := glOfCols v hv_li
  refine ⟨B, Prod.ext ?_ ?_⟩
  · have hBe : B.val *ᵥ Pi.single ⟨0, by omega⟩ 1 = x := by
      funext i
      simp [B, glOfCols, Matrix.mulVec, dotProduct, Pi.single_apply, v,
        show (0 : ℕ) < m - 1 by omega, τ, Equiv.swap_apply_left]
    have := congrArg (B.inv *ᵥ ·) hBe
    rw [Matrix.mulVec_mulVec, show B.inv * B.val = 1 from B.inv_mul, Matrix.one_mulVec] at this
    exact this.symm
  · funext j
    simp only [glPairAct, B, glOfCols, Matrix.mulVec, dotProduct, Pi.single_apply]
    by_cases hj : j.val < m - 1
    · have hne : j ≠ ⟨m - 1, by omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      simp only [hne, ite_false]
      change (∑ i, v j i * z i) = 0
      simp only [v, hj, dite_true]
      exact (eB (τ ⟨j.val, hj⟩)).val.property
    · have h2 : j.val < m := j.isLt
      have heq : j = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [heq]
      simp only [ite_true]
      change (∑ i, v ⟨m - 1, by omega⟩ i * z i) = 1
      simp only [v, lt_self_iff_false, dite_false]
      exact huz

/-! ## Right action, uniform fibers, and `3^n` coupling bound -/

/-- `glPairAct` is a right group action of `GL2 m`. -/
theorem glPairAct_mul {m : ℕ} (A B : GL2 m) (x z : Vec2 m) :
    glPairAct (A * B) x z = glPairAct B (glPairAct A x z).1 (glPairAct A x z).2 := by
  simp only [glPairAct]
  refine Prod.ext ?_ ?_
  · rw [show (A * B).inv = B.inv * A.inv from by
      change ((A * B)⁻¹ : GL2 m).val = (B⁻¹ * A⁻¹ : GL2 m).val
      rw [mul_inv_rev]]
    exact (Matrix.mulVec_mulVec x B.inv A.inv).symm
  · rw [show (A * B).val = A.val * B.val from rfl, Matrix.transpose_mul]
    exact (Matrix.mulVec_mulVec z B.valᵀ A.valᵀ).symm

/-- Transitivity on nonzero vectors under the transpose action `A ↦ Aᵀ *ᵥ z`. -/
theorem exists_gl_transpose_vec_to_e0 {m : ℕ} (hm : 1 ≤ m) {z : Vec2 m} (hz : z ≠ 0) :
    ∃ B : GL2 m, B.valᵀ *ᵥ z = Pi.single ⟨0, hm⟩ 1 := by
  obtain ⟨B, hB⟩ := exists_gl_vec_to_e0 hm hz
  let C : GL2 m := ⟨B.invᵀ, B.valᵀ,
    by rw [← Matrix.transpose_mul, show B.val * B.inv = 1 from B.mul_inv, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, show B.inv * B.val = 1 from B.inv_mul, Matrix.transpose_one]⟩
  exact ⟨C, by simpa [C, Matrix.transpose_transpose] using hB⟩

/-- Uniform fiber cardinality for any right action of a finite group that is transitive on a set `S`. -/
theorem card_fiber_eq_of_transitive {G α : Type*} [Group G] [Fintype G] [DecidableEq α]
    (act : G → α → α) (hone : ∀ a, act 1 a = a) (hmul : ∀ g h a, act (g * h) a = act h (act g a))
    {a b : α} (htrans : ∃ g : G, act g a = b) :
    (Finset.univ.filter fun g : G => act g a = b).card =
      (Finset.univ.filter fun g : G => act g a = a).card := by
  obtain ⟨g₀, hg₀⟩ := htrans
  refine Finset.card_bij (fun g _ => g * g₀⁻¹) ?_ ?_ ?_
  · intro g hg
    have hga : act g a = b := (Finset.mem_filter.mp hg).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [hmul, hga]
    have := congrArg (act g₀⁻¹) hg₀
    rw [← hmul, mul_inv_cancel, hone] at this
    exact this.symm
  · intro g₁ _ g₂ _ h
    exact mul_right_cancel h
  · intro h hh
    have hha : act h a = a := (Finset.mem_filter.mp hh).2
    refine ⟨h * g₀, ?_, by simp⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [hmul, hha, hg₀]

/-- Exact cardinality of `Vec2 m \ {0}` is `2^m - 1`. -/
theorem card_nonzero_vec (m : ℕ) :
    (Finset.univ.filter fun v : Vec2 m => v ≠ 0).card = 2 ^ m - 1 := by
  classical
  have hmem : (0 : Vec2 m) ∈ (Finset.univ : Finset (Vec2 m)) := Finset.mem_univ 0
  have heq : (Finset.univ.filter fun v : Vec2 m => v ≠ 0) = Finset.univ.erase 0 := by
    ext v; simp
  rw [heq, Finset.card_erase_of_mem hmem, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  simp

/-- Fiber size of `GL2 m` acting on nonzero vectors via `A ↦ A⁻¹ *ᵥ x` is `|GL2 m| / (2^m - 1)`. -/
theorem card_gl_hit_vec_mul_eq {m : ℕ} (hm : 1 ≤ m) {x u : Vec2 m} (hx : x ≠ 0) (hu : u ≠ 0) :
    (Finset.univ.filter fun A : GL2 m => A.inv *ᵥ x = u).card * (2 ^ m - 1) =
      Fintype.card (GL2 m) := by
  classical
  have hact : ∀ (g h : GL2 m) (v : Vec2 m), (g * h).inv *ᵥ v = h.inv *ᵥ (g.inv *ᵥ v) := fun g h v => by
    have := congrArg Prod.fst (glPairAct_mul g h v 0)
    simpa [glPairAct] using this
  have htrans : ∀ v : Vec2 m, v ≠ 0 → ∃ g : GL2 m, g.inv *ᵥ x = v := by
    intro v hv
    obtain ⟨B1, hB1⟩ := exists_gl_vec_to_e0 hm hx
    obtain ⟨B2, hB2⟩ := exists_gl_vec_to_e0 hm hv
    refine ⟨B1 * B2⁻¹, ?_⟩
    rw [hact, hB1]
    have hinv : (B2⁻¹).inv *ᵥ (B2.inv *ᵥ v) = v := by
      rw [Matrix.mulVec_mulVec, show (B2⁻¹).inv * B2.inv = 1 from B2.mul_inv, Matrix.one_mulVec]
    rw [hB2] at hinv
    exact hinv
  have hconst : ∀ v : Vec2 m, v ≠ 0 →
      (Finset.univ.filter fun A : GL2 m => A.inv *ᵥ x = v).card =
      (Finset.univ.filter fun A : GL2 m => A.inv *ᵥ x = u).card := by
    intro v hv
    have h1 := card_fiber_eq_of_transitive (fun (g : GL2 m) (w : Vec2 m) => g.inv *ᵥ w)
      (fun w => by simp) hact (htrans v hv)
    have h2 := card_fiber_eq_of_transitive (fun (g : GL2 m) (w : Vec2 m) => g.inv *ᵥ w)
      (fun w => by simp) hact (htrans u hu)
    exact h1.trans h2.symm
  have hpart : Fintype.card (GL2 m) =
      ∑ v ∈ Finset.univ.filter (fun v : Vec2 m => v ≠ 0),
        (Finset.univ.filter fun A : GL2 m => A.inv *ᵥ x = v).card := by
    rw [← Finset.card_univ]
    symm
    rw [Finset.card_eq_sum_card_fiberwise (f := fun A : GL2 m => A.inv *ᵥ x)]
    intro A _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro h0
    apply hx
    have := congrArg (A.val *ᵥ ·) h0
    rw [Matrix.mulVec_mulVec, show A.val * A.inv = 1 from A.mul_inv, Matrix.one_mulVec,
      Matrix.mulVec_zero] at this
    exact this
  rw [hpart, Finset.sum_congr rfl fun v hv => hconst v (Finset.mem_filter.mp hv).2,
    Finset.sum_const, card_nonzero_vec, smul_eq_mul, mul_comm]

/-- Fiber size of `GL2 m` acting on nonzero vectors via `A ↦ Aᵀ *ᵥ z` is `|GL2 m| / (2^m - 1)`. -/
theorem card_gl_hit_vec_tr_mul_eq {m : ℕ} (hm : 1 ≤ m) {z v : Vec2 m} (hz : z ≠ 0) (hv : v ≠ 0) :
    (Finset.univ.filter fun A : GL2 m => A.valᵀ *ᵥ z = v).card * (2 ^ m - 1) =
      Fintype.card (GL2 m) := by
  classical
  let eT : GL2 m ≃ GL2 m :=
    { toFun := fun A => ⟨A.invᵀ, A.valᵀ,
        by rw [← Matrix.transpose_mul, show A.val * A.inv = 1 from A.mul_inv, Matrix.transpose_one],
        by rw [← Matrix.transpose_mul, show A.inv * A.val = 1 from A.inv_mul, Matrix.transpose_one]⟩
      invFun := fun A => ⟨A.invᵀ, A.valᵀ,
        by rw [← Matrix.transpose_mul, show A.val * A.inv = 1 from A.mul_inv, Matrix.transpose_one],
        by rw [← Matrix.transpose_mul, show A.inv * A.val = 1 from A.inv_mul, Matrix.transpose_one]⟩
      left_inv := fun A => by ext i j; simp [Matrix.transpose_transpose]
      right_inv := fun A => by ext i j; simp [Matrix.transpose_transpose] }
  have heq : (Finset.univ.filter fun A : GL2 m => A.valᵀ *ᵥ z = v).card =
      (Finset.univ.filter fun A : GL2 m => A.inv *ᵥ z = v).card := by
    refine Finset.card_bij (fun A _ => eT A) ?_ ?_ ?_
    · intro A hA
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hA).2⟩
    · intro A₁ _ A₂ _ h; exact eT.injective h
    · intro B hB
      refine ⟨eT.symm B, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eT.apply_symm_apply B⟩
      simpa [eT, Matrix.transpose_transpose] using (Finset.mem_filter.mp hB).2
  rw [heq]
  exact card_gl_hit_vec_mul_eq hm hz hv

/-- Transitivity on each nonzero-pair dot-product fiber for `m ≥ 2`. -/
theorem exists_gl_pair_same_dot {m : ℕ} (hm : 2 ≤ m) {x z u v : Vec2 m}
    (hx : x ≠ 0) (hz : z ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (hdot : x ⬝ᵥ z = u ⬝ᵥ v) :
    ∃ B : GL2 m, glPairAct B x z = (u, v) := by
  have h01 : x ⬝ᵥ z = 0 ∨ x ⬝ᵥ z = 1 := by
    have := (x ⬝ᵥ z).val_lt
    by_cases h : (x ⬝ᵥ z).val = 0
    · left; exact (ZMod.natCast_zmod_val (x ⬝ᵥ z)).symm.trans (by simp [h])
    · right
      have hv1 : (x ⬝ᵥ z).val = 1 := by omega
      exact (ZMod.natCast_zmod_val (x ⬝ᵥ z)).symm.trans (by simp [hv1])
  rcases h01 with h0 | h1
  · obtain ⟨B1, hB1⟩ := exists_gl_pair_dot_zero hm hx hz h0
    obtain ⟨B2, hB2⟩ := exists_gl_pair_dot_zero hm hu hv (hdot.symm.trans h0)
    refine ⟨B1 * B2⁻¹, ?_⟩
    rw [glPairAct_mul, hB1]
    have := glPairAct_mul B2 B2⁻¹ u v
    rw [mul_inv_cancel] at this
    have hid : glPairAct 1 u v = (u, v) := by simp [glPairAct]
    rw [hid, hB2] at this
    exact this.symm
  · obtain ⟨B1, hB1⟩ := exists_gl_pair_dot_one (by omega) hx hz h1
    obtain ⟨B2, hB2⟩ := exists_gl_pair_dot_one (by omega) hu hv (hdot.symm.trans h1)
    refine ⟨B1 * B2⁻¹, ?_⟩
    rw [glPairAct_mul, hB1]
    have := glPairAct_mul B2 B2⁻¹ u v
    rw [mul_inv_cancel] at this
    have hid : glPairAct 1 u v = (u, v) := by simp [glPairAct]
    rw [hid, hB2] at this
    exact this.symm

/-- Exact size of the nonzero-pair dot-product fiber `O_c`. -/
theorem card_pair_fiber {m : ℕ} (hm : 2 ≤ m) (c : ZMod 2) :
    (Finset.univ.filter fun p : Vec2 m × Vec2 m => p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ⬝ᵥ p.2 = c).card =
      (2 ^ m - 1) * (if c = 1 then 2 ^ (m - 1) else 2 ^ (m - 1) - 1) := by
  classical
  have h1 : (Finset.univ.filter fun p : Vec2 m × Vec2 m => p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ⬝ᵥ p.2 = c) =
      (Finset.univ.filter fun x : Vec2 m => x ≠ 0).biUnion fun x =>
        (Finset.univ.filter fun z : Vec2 m => z ≠ 0 ∧ x ⬝ᵥ z = c).map
          ⟨fun z => (x, z), fun _ _ h => (Prod.mk.inj h).2⟩ := by
    ext ⟨x, z⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hx, hz, hd⟩; exact ⟨x, hx, z, ⟨hz, hd⟩, rfl⟩
    · rintro ⟨x', hx', z', ⟨hz', hd'⟩, heq⟩; cases heq; exact ⟨hx', hz', hd'⟩
  rw [h1, Finset.card_biUnion]
  · have hinner : ∀ x ∈ Finset.univ.filter (fun x : Vec2 m => x ≠ 0),
        ((Finset.univ.filter fun z : Vec2 m => z ≠ 0 ∧ x ⬝ᵥ z = c).map
          ⟨fun z => (x, z), fun _ _ h => (Prod.mk.inj h).2⟩).card =
        if c = 1 then 2 ^ (m - 1) else 2 ^ (m - 1) - 1 := by
      intro x hx
      rw [Finset.card_map]
      have hxne : x ≠ 0 := (Finset.mem_filter.mp hx).2
      by_cases hc : c = 1
      · subst hc
        simp only [ite_true]
        have : (Finset.univ.filter fun z : Vec2 m => z ≠ 0 ∧ x ⬝ᵥ z = 1) =
            Finset.univ.filter fun z : Vec2 m => x ⬝ᵥ z = 1 := by
          ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · exact And.right
          · intro h; refine ⟨fun h0 => by simp [h0] at h, h⟩
        rw [this]; exact card_dot_one (by omega) hxne
      · simp only [hc, ite_false]
        have hc0 : c = 0 := by
          have := c.val_lt
          have hne : c.val ≠ 1 := fun h => hc ((ZMod.natCast_zmod_val c).symm.trans (by simp [h]))
          have hv0 : c.val = 0 := by omega
          exact (ZMod.natCast_zmod_val c).symm.trans (by simp [hv0])
        subst hc0
        exact card_orth_nonzero (by omega) hxne
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, card_nonzero_vec, smul_eq_mul]
  · intro x₁ _ x₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro ⟨a, b⟩ h1 h2
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at h1 h2
    obtain ⟨_, _, h1'⟩ := h1
    obtain ⟨_, _, h2'⟩ := h2
    exact hne ((Prod.mk.inj h1').1.trans (Prod.mk.inj h2').1.symm)

/-- Pointwise single-block coupling bound for `m ≥ 2`:
`P[(A⁻¹ x, Aᵀ z) = (u, v)] ≤ 3 * P[A⁻¹ x = u] * P[Aᵀ z = v]`, expressed over `GL2 m` counts. -/
theorem card_gl_pair_le_three_mul {m : ℕ} (hm : 2 ≤ m) (x z u v : Vec2 m) :
    (Finset.univ.filter fun A : GL2 m => glPairAct A x z = (u, v)).card * Fintype.card (GL2 m) ≤
      3 * (Finset.univ.filter fun A : GL2 m => A.inv *ᵥ x = u).card *
          (Finset.univ.filter fun A : GL2 m => A.valᵀ *ᵥ z = v).card := by
  classical
  by_cases hx : x = 0
  · subst hx
    by_cases hu : u = 0
    · subst hu
      have hl : (Finset.univ.filter fun A : GL2 m => glPairAct A 0 z = (0, v)).card =
          (Finset.univ.filter fun A : GL2 m => A.valᵀ *ᵥ z = v).card := by
        congr 1; ext A; simp [glPairAct]
      have hX : (Finset.univ.filter fun A : GL2 m => A.inv *ᵥ (0 : Vec2 m) = 0).card =
          Fintype.card (GL2 m) := by simp
      rw [hl, hX]; nlinarith
    · have hl : (Finset.univ.filter fun A : GL2 m => glPairAct A 0 z = (u, v)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro A _ h; exact hu (congrArg Prod.fst h |>.symm.trans (by simp [glPairAct]))
      rw [hl, zero_mul]; exact Nat.zero_le _
  · by_cases hz : z = 0
    · subst hz
      by_cases hv : v = 0
      · subst hv
        have hl : (Finset.univ.filter fun A : GL2 m => glPairAct A x 0 = (u, 0)).card =
            (Finset.univ.filter fun A : GL2 m => A.inv *ᵥ x = u).card := by
          congr 1; ext A; simp [glPairAct]
        have hZ : (Finset.univ.filter fun A : GL2 m => A.valᵀ *ᵥ (0 : Vec2 m) = 0).card =
            Fintype.card (GL2 m) := by simp
        rw [hl, hZ]; nlinarith
      · have hl : (Finset.univ.filter fun A : GL2 m => glPairAct A x 0 = (u, v)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro A _ h; exact hv (congrArg Prod.snd h |>.symm.trans (by simp [glPairAct]))
        rw [hl, zero_mul]; exact Nat.zero_le _
    · by_cases hhit : ∃ A : GL2 m, glPairAct A x z = (u, v)
      · obtain ⟨A₀, hA₀⟩ := hhit
        have hu : u ≠ 0 := by
          intro h0; apply hx
          have h1 : A₀.inv *ᵥ x = 0 := (congrArg Prod.fst hA₀).trans h0
          have := congrArg (A₀.val *ᵥ ·) h1
          rw [Matrix.mulVec_mulVec, show A₀.val * A₀.inv = 1 from A₀.mul_inv,
            Matrix.one_mulVec, Matrix.mulVec_zero] at this
          exact this
        have hv : v ≠ 0 := by
          intro h0; apply hz
          have h1 : A₀.valᵀ *ᵥ z = 0 := (congrArg Prod.snd hA₀).trans h0
          have := congrArg (A₀.invᵀ *ᵥ ·) h1
          rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
            show A₀.val * A₀.inv = 1 from A₀.mul_inv, Matrix.transpose_one,
            Matrix.one_mulVec, Matrix.mulVec_zero] at this
          exact this
        have hdot : x ⬝ᵥ z = u ⬝ᵥ v := by
          rw [← glPairAct_dotProduct A₀ x z, hA₀]
        let c := x ⬝ᵥ z
        let O := Finset.univ.filter fun p : Vec2 m × Vec2 m => p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ⬝ᵥ p.2 = c
        have hact : ∀ (g h : GL2 m) (p : Vec2 m × Vec2 m),
            glPairAct (g * h) p.1 p.2 = glPairAct h (glPairAct g p.1 p.2).1 (glPairAct g p.1 p.2).2 :=
          fun g h p => glPairAct_mul g h p.1 p.2
        have hone : ∀ p : Vec2 m × Vec2 m, glPairAct 1 p.1 p.2 = p := fun p => by simp [glPairAct]
        have hconst : ∀ p ∈ O,
            (Finset.univ.filter fun A : GL2 m => glPairAct A x z = p).card =
            (Finset.univ.filter fun A : GL2 m => glPairAct A x z = (u, v)).card := by
          intro p hp
          obtain ⟨hp1, hp2, hpd⟩ := (Finset.mem_filter.mp hp).2
          have h1 := card_fiber_eq_of_transitive (fun g q => glPairAct g q.1 q.2) hone hact
            (a := (x, z)) (b := p) (exists_gl_pair_same_dot hm hx hz hp1 hp2 hpd.symm)
          have h2 := card_fiber_eq_of_transitive (fun g q => glPairAct g q.1 q.2) hone hact
            (a := (x, z)) (b := (u, v)) (exists_gl_pair_same_dot hm hx hz hu hv hdot)
          exact h1.trans h2.symm
        have hO_eq : (Finset.univ.filter fun A : GL2 m => glPairAct A x z = (u, v)).card * O.card =
            Fintype.card (GL2 m) := by
          have hpart : Fintype.card (GL2 m) =
              ∑ p ∈ O, (Finset.univ.filter fun A : GL2 m => glPairAct A x z = p).card := by
            rw [← Finset.card_univ]; symm
            rw [Finset.card_eq_sum_card_fiberwise (f := fun A : GL2 m => glPairAct A x z)]
            intro A _
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, glPairAct_dotProduct A x z⟩
            · intro h0; apply hx
              have h1 : A.inv *ᵥ x = 0 := h0
              have := congrArg (A.val *ᵥ ·) h1
              rw [Matrix.mulVec_mulVec, show A.val * A.inv = 1 from A.mul_inv,
                Matrix.one_mulVec, Matrix.mulVec_zero] at this
              exact this
            · intro h0; apply hz
              have h1 : A.valᵀ *ᵥ z = 0 := h0
              have := congrArg (A.invᵀ *ᵥ ·) h1
              rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
                show A.val * A.inv = 1 from A.mul_inv, Matrix.transpose_one,
                Matrix.one_mulVec, Matrix.mulVec_zero] at this
              exact this
          rw [hpart, Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
        have hO_ge : (2 ^ m - 1) ^ 2 ≤ 3 * O.card := by
          have hcardO := card_pair_fiber hm c
          have hrat := orbit_ratio_ge_third hm
          have hmin : 2 ^ (m - 1) - 1 ≤ if c = 1 then 2 ^ (m - 1) else 2 ^ (m - 1) - 1 := by
            split_ifs
            · exact Nat.sub_le _ _
            · exact le_rfl
          rw [show O.card = (2 ^ m - 1) * (if c = 1 then 2 ^ (m - 1) else 2 ^ (m - 1) - 1) from hcardO]
          nlinarith
        have hX := card_gl_hit_vec_mul_eq (by omega) hx hu
        have hZ := card_gl_hit_vec_tr_mul_eq (by omega) hz hv
        have hO_pos : 0 < O.card := by
          have h2m : 2 ≤ 2 ^ m := Nat.le_self_pow (by omega) 2
          have : 0 < (2 ^ m - 1) ^ 2 := Nat.pow_pos (by omega)
          nlinarith
        have hkey : (Finset.univ.filter fun A : GL2 m => glPairAct A x z = (u, v)).card *
            Fintype.card (GL2 m) * O.card ≤
            3 * (Finset.univ.filter fun A : GL2 m => A.inv *ᵥ x = u).card *
              (Finset.univ.filter fun A : GL2 m => A.valᵀ *ᵥ z = v).card * O.card := by
          calc (Finset.univ.filter fun A : GL2 m => glPairAct A x z = (u, v)).card *
                Fintype.card (GL2 m) * O.card
              = ((Finset.univ.filter fun A : GL2 m => glPairAct A x z = (u, v)).card * O.card) *
                Fintype.card (GL2 m) := by ring
            _ = Fintype.card (GL2 m) * Fintype.card (GL2 m) := by rw [hO_eq]
            _ = ((Finset.univ.filter fun A : GL2 m => A.inv *ᵥ x = u).card * (2 ^ m - 1)) *
                ((Finset.univ.filter fun A : GL2 m => A.valᵀ *ᵥ z = v).card * (2 ^ m - 1)) := by
                  rw [hX, hZ]
            _ = (Finset.univ.filter fun A : GL2 m => A.inv *ᵥ x = u).card *
                (Finset.univ.filter fun A : GL2 m => A.valᵀ *ᵥ z = v).card * (2 ^ m - 1) ^ 2 := by
                  ring
            _ ≤ (Finset.univ.filter fun A : GL2 m => A.inv *ᵥ x = u).card *
                (Finset.univ.filter fun A : GL2 m => A.valᵀ *ᵥ z = v).card * (3 * O.card) :=
                  Nat.mul_le_mul_left _ hO_ge
            _ = 3 * (Finset.univ.filter fun A : GL2 m => A.inv *ᵥ x = u).card *
                (Finset.univ.filter fun A : GL2 m => A.valᵀ *ᵥ z = v).card * O.card := by ring
        exact Nat.le_of_mul_le_mul_right hkey hO_pos
      · have hl : (Finset.univ.filter fun A : GL2 m => glPairAct A x z = (u, v)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro A _ h; exact hhit ⟨A, h⟩
        rw [hl, zero_mul]; exact Nat.zero_le _

/-- **Set-level `3^n` paired-orbit coupling bound** for independent `A_j ∈ GL_m(𝔽₂)` (`m ≥ 2`):
for ANY sets `TX, TZ : Finset (Fin n → Vec2 m)` (not required to be product sets!),
the coupled hit count satisfies `N_XZ * |GL|^n ≤ 3^n * N_X * N_Z`. -/
theorem gl_orbit_coupling_bound {n m : ℕ} (hm : 2 ≤ m)
    (x z : Fin n → Vec2 m) (TX TZ : Finset (Fin n → Vec2 m)) :
    (Finset.univ.filter fun A : Fin n → GL2 m =>
        (fun j => (A j).inv *ᵥ x j) ∈ TX ∧ (fun j => (A j).valᵀ *ᵥ z j) ∈ TZ).card *
      Fintype.card (GL2 m) ^ n ≤
    3 ^ n *
      (Finset.univ.filter fun A : Fin n → GL2 m => (fun j => (A j).inv *ᵥ x j) ∈ TX).card *
      (Finset.univ.filter fun A : Fin n → GL2 m => (fun j => (A j).valᵀ *ᵥ z j) ∈ TZ).card := by
  classical
  let G := Fintype.card (GL2 m)
  have hprod_card : ∀ (P : Fin n → GL2 m → Prop) [∀ j, DecidablePred (P j)],
      (Finset.univ.filter fun A : Fin n → GL2 m => ∀ j, P j (A j)).card =
        ∏ j : Fin n, (Finset.univ.filter fun a : GL2 m => P j a).card := by
    intro P _
    have h1 : (Finset.univ.filter fun A : Fin n → GL2 m => ∀ j, P j (A j)) =
        Fintype.piFinset fun j => Finset.univ.filter fun a : GL2 m => P j a := by
      ext A; simp [Fintype.mem_piFinset]
    rw [h1, Fintype.card_piFinset]
  have hpt : ∀ (u v : Fin n → Vec2 m),
      (Finset.univ.filter fun A : Fin n → GL2 m =>
          (fun j => (A j).inv *ᵥ x j) = u ∧ (fun j => (A j).valᵀ *ᵥ z j) = v).card * G ^ n ≤
      3 ^ n *
        (Finset.univ.filter fun A : Fin n → GL2 m => (fun j => (A j).inv *ᵥ x j) = u).card *
        (Finset.univ.filter fun A : Fin n → GL2 m => (fun j => (A j).valᵀ *ᵥ z j) = v).card := by
    intro u v
    have hL : (Finset.univ.filter fun A : Fin n → GL2 m =>
        (fun j => (A j).inv *ᵥ x j) = u ∧ (fun j => (A j).valᵀ *ᵥ z j) = v).card =
        ∏ j : Fin n, (Finset.univ.filter fun a : GL2 m => glPairAct a (x j) (z j) = (u j, v j)).card := by
      rw [← hprod_card]
      congr 1; ext A
      simp [funext_iff, glPairAct, Prod.ext_iff, forall_and]
    have hX : (Finset.univ.filter fun A : Fin n → GL2 m => (fun j => (A j).inv *ᵥ x j) = u).card =
        ∏ j : Fin n, (Finset.univ.filter fun a : GL2 m => a.inv *ᵥ x j = u j).card := by
      rw [← hprod_card]; congr 1; ext A; simp [funext_iff]
    have hZ : (Finset.univ.filter fun A : Fin n → GL2 m => (fun j => (A j).valᵀ *ᵥ z j) = v).card =
        ∏ j : Fin n, (Finset.univ.filter fun a : GL2 m => a.valᵀ *ᵥ z j = v j).card := by
      rw [← hprod_card]; congr 1; ext A; simp [funext_iff]
    rw [hL, hX, hZ]
    have hGn : G ^ n = ∏ _j : Fin n, G := by simp
    have h3n : (3 : ℕ) ^ n = ∏ _j : Fin n, 3 := by simp
    rw [hGn, h3n, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    have hprod_le : ∀ (s : Finset (Fin n)),
        (∏ j ∈ s, (Finset.univ.filter fun a : GL2 m => glPairAct a (x j) (z j) = (u j, v j)).card * G) ≤
        (∏ j ∈ s, 3 * (Finset.univ.filter fun a : GL2 m => a.inv *ᵥ x j = u j).card *
            (Finset.univ.filter fun a : GL2 m => a.valᵀ *ᵥ z j = v j).card) := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact Nat.mul_le_mul (card_gl_pair_le_three_mul hm (x a) (z a) (u a) (v a)) ih
    exact hprod_le Finset.univ
  have hsumL : (Finset.univ.filter fun A : Fin n → GL2 m =>
      (fun j => (A j).inv *ᵥ x j) ∈ TX ∧ (fun j => (A j).valᵀ *ᵥ z j) ∈ TZ).card =
      ∑ u ∈ TX, ∑ v ∈ TZ, (Finset.univ.filter fun A : Fin n → GL2 m =>
        (fun j => (A j).inv *ᵥ x j) = u ∧ (fun j => (A j).valᵀ *ᵥ z j) = v).card := by
    rw [← Finset.sum_product']
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun A : Fin n → GL2 m => (fun j => (A j).inv *ᵥ x j, fun j => (A j).valᵀ *ᵥ z j))
      (t := TX ×ˢ TZ) (by intro A hA; exact Finset.mem_product.mpr (Finset.mem_filter.mp hA).2)]
    refine Finset.sum_congr rfl fun ⟨u, v⟩ huv => ?_
    congr 1; ext A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
    constructor
    · exact And.right
    · intro ⟨h1, h2⟩
      exact ⟨⟨h1 ▸ (Finset.mem_product.mp huv).1, h2 ▸ (Finset.mem_product.mp huv).2⟩, h1, h2⟩
  have hsumX : (Finset.univ.filter fun A : Fin n → GL2 m => (fun j => (A j).inv *ᵥ x j) ∈ TX).card =
      ∑ u ∈ TX, (Finset.univ.filter fun A : Fin n → GL2 m => (fun j => (A j).inv *ᵥ x j) = u).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun A : Fin n → GL2 m => fun j => (A j).inv *ᵥ x j)
      (t := TX) (by intro A hA; exact (Finset.mem_filter.mp hA).2)]
    refine Finset.sum_congr rfl fun u hu => ?_
    congr 1; ext A; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨And.right, fun h => ⟨h ▸ hu, h⟩⟩
  have hsumZ : (Finset.univ.filter fun A : Fin n → GL2 m => (fun j => (A j).valᵀ *ᵥ z j) ∈ TZ).card =
      ∑ v ∈ TZ, (Finset.univ.filter fun A : Fin n → GL2 m => (fun j => (A j).valᵀ *ᵥ z j) = v).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun A : Fin n → GL2 m => fun j => (A j).valᵀ *ᵥ z j)
      (t := TZ) (by intro A hA; exact (Finset.mem_filter.mp hA).2)]
    refine Finset.sum_congr rfl fun v hv => ?_
    congr 1; ext A; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨And.right, fun h => ⟨h ▸ hv, h⟩⟩
  rw [hsumL, hsumX, hsumZ, Finset.sum_mul]
  calc ∑ u ∈ TX, (∑ v ∈ TZ, (Finset.univ.filter fun A : Fin n → GL2 m =>
          (fun j => (A j).inv *ᵥ x j) = u ∧ (fun j => (A j).valᵀ *ᵥ z j) = v).card) * G ^ n
      = ∑ u ∈ TX, ∑ v ∈ TZ, (Finset.univ.filter fun A : Fin n → GL2 m =>
          (fun j => (A j).inv *ᵥ x j) = u ∧ (fun j => (A j).valᵀ *ᵥ z j) = v).card * G ^ n :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_mul _ _ _
    _ ≤ ∑ u ∈ TX, ∑ v ∈ TZ, 3 ^ n *
          (Finset.univ.filter fun A : Fin n → GL2 m => (fun j => (A j).inv *ᵥ x j) = u).card *
          (Finset.univ.filter fun A : Fin n → GL2 m => (fun j => (A j).valᵀ *ᵥ z j) = v).card :=
          Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hpt u v
    _ = 3 ^ n * (∑ u ∈ TX, (Finset.univ.filter fun A : Fin n → GL2 m => (fun j => (A j).inv *ᵥ x j) = u).card) *
          (∑ v ∈ TZ, (Finset.univ.filter fun A : Fin n → GL2 m => (fun j => (A j).valᵀ *ᵥ z j) = v).card) := by
          simp_rw [← Finset.mul_sum]
          rw [← Finset.sum_mul, ← Finset.mul_sum]

end InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.PauliOrbit
