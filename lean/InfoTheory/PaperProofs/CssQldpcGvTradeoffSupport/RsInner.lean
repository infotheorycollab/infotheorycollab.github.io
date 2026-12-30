import InfoTheory.PaperProofs.QuantumLdpcCssBlockMixing
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.FieldTheory.Finite.Trace

/-!
# Nested Reed–Solomon pure CSS inner code (`lem:rs-inner`)

For `Δ ≥ 2`, `aX, aZ ≥ 1`, `k₀ = Δ - aX - aZ ≥ 1`, and `b ≥ 1` with `Δ ≤ 2^b`,
this module constructs the pure binary CSS code of length `m = Δ * b` (viewed as `Δ`
blocks of `b` bits) from nested Reed–Solomon evaluation codes `D ⊂ C ⊆ GF(2^b)^Δ`
expanded in trace-dual `𝔽₂`-bases of `GF(2^b)`.
-/

open scoped BigOperators Matrix

namespace InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.RsInner

open InfoTheory.PaperProofs.QuantumLdpcCssBlockMixing
open InfoTheory.Solutions.QuantumLdpcRateDistanceSupport

/-- Evaluation map of polynomials of degree `< d` at `Δ` distinct points `γ`. -/
def rsEvalMap {K : Type*} [Field K] {Δ : ℕ} (γ : Fin Δ ↪ K) (d : ℕ) :
    (Fin d → K) →ₗ[K] (Fin Δ → K) where
  toFun c j := ∑ r : Fin d, c r * (γ j) ^ r.val
  map_add' c₁ c₂ := by
    funext j; simp [add_mul, Finset.sum_add_distrib]
  map_smul' a c := by
    funext j; simp [Finset.mul_sum, mul_assoc]

/-- The polynomial associated to a coefficient vector `c : Fin d → K`. -/
noncomputable def coeffPoly {K : Type*} [Field K] {d : ℕ} (c : Fin d → K) : Polynomial K :=
  ∑ r : Fin d, Polynomial.C (c r) * Polynomial.X ^ r.val

theorem coeffPoly_eval {K : Type*} [Field K] {d : ℕ} (c : Fin d → K) (x : K) :
    (coeffPoly c).eval x = ∑ r : Fin d, c r * x ^ r.val := by
  unfold coeffPoly
  rw [← Polynomial.coe_evalRingHom, map_sum]
  simp [Polynomial.coe_evalRingHom]

theorem coeffPoly_coeff {K : Type*} [Field K] {d : ℕ} (c : Fin d → K) (r : Fin d) :
    (coeffPoly c).coeff r.val = c r := by
  unfold coeffPoly
  change (Polynomial.lcoeff K r.val) (∑ s : Fin d, Polynomial.C (c s) * Polynomial.X ^ s.val) = c r
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single r]
  · simp
  · intro r' _ hne; simp [Fin.val_ne_of_ne hne.symm]
  · intro h; exact absurd (Finset.mem_univ r) h

theorem coeffPoly_ne_zero {K : Type*} [Field K] {d : ℕ} {c : Fin d → K} (hc : c ≠ 0) :
    coeffPoly c ≠ 0 := by
  intro h
  apply hc; funext r
  have := congrArg (fun p : Polynomial K => p.coeff r.val) h
  simpa [coeffPoly_coeff] using this

theorem coeffPoly_natDegree_lt {K : Type*} [Field K] {d : ℕ} (hd : 0 < d) (c : Fin d → K) :
    (coeffPoly c).natDegree < d := by
  unfold coeffPoly
  refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
  have h : (Finset.univ : Finset (Fin d)).sup (fun r => (Polynomial.C (c r) * Polynomial.X ^ r.val).natDegree) ≤ d - 1 := by
    apply Finset.sup_le; intro r _
    refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
  exact lt_of_le_of_lt h (by omega)

/-- A nonzero RS codeword of degree `< d` has at most `d - 1` zero coordinates,
hence block support size at least `Δ + 1 - d`. -/
theorem rs_min_weight {K : Type*} [Field K] {Δ d : ℕ} (γ : Fin Δ ↪ K) (hd : 0 < d)
    {c : Fin d → K} (hc : c ≠ 0) :
    Δ + 1 - d ≤ (blockSupport (rsEvalMap γ d c)).card := by
  classical
  let p := coeffPoly c
  have hpne : p ≠ 0 := coeffPoly_ne_zero hc
  have hdeg : p.natDegree < d := coeffPoly_natDegree_lt hd c
  let zeros : Finset (Fin Δ) := Finset.univ.filter fun j => rsEvalMap γ d c j = 0
  have hzeros_le : zeros.card ≤ p.natDegree := by
    have hsub : zeros.image γ ⊆ p.roots.toFinset := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      have hev : p.eval (γ j) = 0 := by
        rw [coeffPoly_eval]; exact (Finset.mem_filter.mp hj).2
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hpne]
      exact hev
    calc zeros.card = (zeros.image γ).card := (Finset.card_image_of_injective _ γ.injective).symm
      _ ≤ p.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ p.roots.card := Multiset.toFinset_card_le p.roots
      _ ≤ p.natDegree := Polynomial.card_roots' p
  have hsupp_add : (blockSupport (rsEvalMap γ d c)).card + zeros.card = Δ := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun j : Fin Δ => rsEvalMap γ d c j ≠ 0)
    have h1 : (Finset.univ.filter fun j : Fin Δ => ¬ rsEvalMap γ d c j ≠ 0) = zeros := by
      ext j; simp [zeros]
    rw [h1, Finset.card_univ, Fintype.card_fin] at h
    exact h
  omega

/-- Injectivity of `rsEvalMap` when `d ≤ Δ`. -/
theorem rsEvalMap_injective {K : Type*} [Field K] {Δ d : ℕ} (γ : Fin Δ ↪ K) (hd : d ≤ Δ) :
    Function.Injective (rsEvalMap γ d) := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  by_contra hne
  have hd0 : 0 < d := by
    by_contra h0; push_neg at h0
    have : d = 0 := by omega
    subst this; exact hne (Subsingleton.elim c 0)
  have hw := rs_min_weight γ hd0 hne
  have h0 : (blockSupport (rsEvalMap γ d c)).card = 0 := by
    simp [blockSupport, hc]
  omega

/-- Dot-product orthogonal complement of a subspace over `K`. -/
def dotOrth {K : Type*} [Field K] {Δ : ℕ} (V : Submodule K (Fin Δ → K)) :
    Submodule K (Fin Δ → K) where
  carrier := { z | ∀ x ∈ V, x ⬝ᵥ z = 0 }
  add_mem' := fun hx hy x hxV => by rw [dotProduct_add, hx x hxV, hy x hxV, add_zero]
  zero_mem' := fun _ _ => dotProduct_zero _
  smul_mem' := fun a _ hx x hxV => by rw [dotProduct_smul, hx x hxV, smul_zero]

theorem finrank_dotOrth {K : Type*} [Field K] {Δ : ℕ} (V : Submodule K (Fin Δ → K)) :
    Module.finrank K V + Module.finrank K (dotOrth V) = Δ := by
  let φ : (Fin Δ → K) →ₗ[K] Module.Dual K V :=
    { toFun := fun z =>
        { toFun := fun x => x.val ⬝ᵥ z
          map_add' := fun x y => add_dotProduct x.val y.val z
          map_smul' := fun a x => smul_dotProduct a x.val z }
      map_add' := fun z₁ z₂ => by ext x; exact dotProduct_add x.val z₁ z₂
      map_smul' := fun a z => by ext x; exact dotProduct_smul a x.val z }
  have hker : LinearMap.ker φ = dotOrth V := by
    ext z
    simp only [LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply, dotOrth,
      Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_setOf_eq,
      Subtype.forall]
    rfl
  have hsurj : Function.Surjective φ := by
    intro f
    obtain ⟨W, hW⟩ := Submodule.exists_isCompl V
    let f' : (Fin Δ → K) →ₗ[K] K := f.comp (Submodule.linearProjOfIsCompl V W hW)
    refine ⟨fun j => f' (Pi.single j 1), ?_⟩
    ext ⟨x, hxV⟩
    change x ⬝ᵥ (fun j => f' (Pi.single j 1)) = f ⟨x, hxV⟩
    have hx_eq : x = ∑ j : Fin Δ, x j • (Pi.single j (1 : K) : Fin Δ → K) := by
      funext j; simp [Pi.single_apply]
    calc x ⬝ᵥ (fun j => f' (Pi.single j 1))
        = ∑ j : Fin Δ, x j * f' (Pi.single j 1) := rfl
      _ = f' (∑ j : Fin Δ, x j • (Pi.single j (1 : K) : Fin Δ → K)) := by
          rw [map_sum]; simp [map_smul, smul_eq_mul]
      _ = f' x := by rw [← hx_eq]
      _ = f ⟨x, hxV⟩ := by
          change f (Submodule.linearProjOfIsCompl V W hW x) = f ⟨x, hxV⟩
          congr 1
          exact Submodule.linearProjOfIsCompl_apply_left hW ⟨x, hxV⟩
  have hdim := φ.finrank_range_add_finrank_ker
  rw [hker, LinearMap.range_eq_top.mpr hsurj, finrank_top, Subspace.dual_finrank_eq,
    Module.finrank_pi, Fintype.card_fin] at hdim
  exact hdim

theorem dotOrth_dotOrth {K : Type*} [Field K] {Δ : ℕ} (V : Submodule K (Fin Δ → K)) :
    dotOrth (dotOrth V) = V := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · intro x hx z hz
    rw [dotProduct_comm]
    exact hz x hx
  · have h1 := finrank_dotOrth V
    have h2 := finrank_dotOrth (dotOrth V)
    omega

/-- Dual minimum weight of RS code: every nonzero word in `(eval(deg < d))ᗮ` has weight `≥ d + 1`. -/
theorem rs_dual_min_weight {K : Type*} [Field K] {Δ d : ℕ} (γ : Fin Δ ↪ K) (hd : d ≤ Δ)
    {z : Fin Δ → K} (hz : z ∈ dotOrth (LinearMap.range (rsEvalMap γ d))) (hne : z ≠ 0) :
    d + 1 ≤ (blockSupport z).card := by
  classical
  by_contra hlt
  push_neg at hlt
  have hcard_le : (blockSupport z).card ≤ d := by omega
  -- Extend `blockSupport z` to a set `S : Finset (Fin Δ)` of size `d`
  have hsub : ∃ S : Finset (Fin Δ), blockSupport z ⊆ S ∧ S.card = d :=
    Finset.exists_superset_card_eq hcard_le (by simpa using hd)
  obtain ⟨S, hsubS, hScard⟩ := hsub
  let eS : Fin d ≃ S := (Fintype.equivFinOfCardEq (by simpa using hScard)).symm
  -- Vandermonde matrix on `{γ (eS i) | i : Fin d}` is invertible
  let v : Fin d → K := fun i => γ (eS i).val
  have hv_inj : Function.Injective v := fun i j h => eS.injective (Subtype.ext (γ.injective h))
  let M : Matrix (Fin d) (Fin d) K := Matrix.vandermonde v
  have hdet : M.det ≠ 0 := by
    rw [Matrix.det_vandermonde]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    exact sub_ne_zero.mpr fun h => (Finset.mem_Ioi.mp hj).ne' (hv_inj h)
  have hsurj : Function.Surjective M.mulVec := by
    intro y
    refine ⟨M⁻¹ *ᵥ y, ?_⟩
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec]
  -- Every `z (eS i) = 0` by evaluating the Lagrange basis polynomial
  have hz_zero : ∀ j : Fin Δ, z j = 0 := by
    intro j
    by_cases hjS : j ∈ S
    · let i : Fin d := eS.symm ⟨j, hjS⟩
      obtain ⟨c, hc⟩ := hsurj (Pi.single i 1)
      have hdot := hz (rsEvalMap γ d c) ⟨c, rfl⟩
      have hsum : rsEvalMap γ d c ⬝ᵥ z = z j := by
        unfold dotProduct
        calc ∑ t : Fin Δ, rsEvalMap γ d c t * z t
            = ∑ t ∈ S, rsEvalMap γ d c t * z t := by
              symm; refine Finset.sum_subset (Finset.subset_univ S) fun t _ ht => ?_
              have hzt : z t = 0 := by
                by_contra hnz; exact ht (hsubS (mem_blockSupport.mpr hnz))
              simp [hzt]
          _ = ∑ k : Fin d, rsEvalMap γ d c (eS k).val * z (eS k).val := by
              rw [← Finset.sum_coe_sort S]
              exact (eS.sum_comp fun t : S => rsEvalMap γ d c t.val * z t.val).symm
          _ = ∑ k : Fin d, (M *ᵥ c) k * z (eS k).val := by
              apply Finset.sum_congr rfl; intro k _
              congr 1
              simp [rsEvalMap, M, Matrix.mulVec, dotProduct, Matrix.vandermonde, v, mul_comm]
          _ = z (eS i).val := by
              rw [hc]
              simp [Pi.single_apply]
          _ = z j := by simp [i]
      rw [hsum] at hdot
      exact hdot
    · by_contra hnz
      exact hjS (hsubS (mem_blockSupport.mpr hnz))
  exact hne (funext hz_zero)

/-- Trace-dual expansion maps `dotOrth V` to the binary orthogonal complement. -/
theorem trace_dual_dotOrth {K : Type*} [Field K] [Algebra (ZMod 2) K]
    [FiniteDimensional (ZMod 2) K] [Algebra.IsSeparable (ZMod 2) K]
    {Δ m : ℕ} (b : Module.Basis (Fin m) (ZMod 2) K)
    (V : Submodule K (Fin Δ → K)) (z : Fin (Δ * m) → ZMod 2) :
    (∀ x : Fin (Δ * m) → ZMod 2, blockCoordinates b x ∈ V → x ⬝ᵥ z = 0) ↔
      blockCoordinates b.traceDual z ∈ dotOrth V := by
  have hdot : ∀ x z : Fin (Δ * m) → ZMod 2,
      x ⬝ᵥ z = ∑ i : Fin Δ, Algebra.trace (ZMod 2) K
        (blockCoordinates b x i * blockCoordinates b.traceDual z i) := by
    intro x z
    unfold dotProduct
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro i _
    have htd : ∀ a c : K, Algebra.trace (ZMod 2) K (a * c) =
        ∑ j : Fin m, b.equivFun a j * b.traceDual.equivFun c j := by
      intro a c
      have hc : ∑ j, b.traceDual.equivFun c j • b.traceDual j = c := b.traceDual.sum_equivFun c
      conv_lhs => rw [← Algebra.traceForm_apply, ← hc]
      simp only [map_sum, map_smul, smul_eq_mul, Module.Basis.equivFun_apply,
        Module.Basis.traceDual_repr_apply]
      congr 1; funext j
      have hj := b.traceDual.traceDual_repr_apply a j
      rw [Module.Basis.traceDual_traceDual] at hj
      rw [← hj, mul_comm]
    rw [htd]
    change _ = ∑ j, b.equivFun (b.equivFun.symm (fun k => x (finProdFinEquiv (i, k)))) j *
      b.traceDual.equivFun (b.traceDual.equivFun.symm (fun k => z (finProdFinEquiv (i, k)))) j
    simp only [LinearEquiv.apply_symm_apply]
  constructor
  · intro hz x hxV
    by_contra hne
    set c : K := x ⬝ᵥ blockCoordinates b.traceDual z
    have hnd := traceForm_nondegenerate (ZMod 2) K
    have hex : ∃ a : K, Algebra.trace (ZMod 2) K (a * c) ≠ 0 := by
      by_contra hall; push_neg at hall
      have h0 : c = 0 :=
        hnd.1 c (fun a => by simpa [Algebra.traceForm_apply, mul_comm] using hall a)
      exact hne h0
    obtain ⟨a, ha⟩ := hex
    let x' : Fin (Δ * m) → ZMod 2 := (blockCoordinates b).symm (a • x)
    have hx'V : blockCoordinates b x' ∈ V := by
      simpa [x'] using V.smul_mem a hxV
    have hzero := hz x' hx'V
    rw [hdot] at hzero
    have hsum_eq : ∑ i : Fin Δ, Algebra.trace (ZMod 2) K
        (blockCoordinates b x' i * blockCoordinates b.traceDual z i) =
        Algebra.trace (ZMod 2) K (a * c) := by
      simp only [x', LinearEquiv.apply_symm_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
      rw [← map_sum]
      congr 1
      change ∑ i, a * (x i * blockCoordinates b.traceDual z i) = a * (x ⬝ᵥ blockCoordinates b.traceDual z)
      rw [← Finset.mul_sum]; rfl
    rw [hsum_eq] at hzero
    exact ha hzero
  · intro hz x hxV
    rw [hdot]
    have hsum : ∑ i, blockCoordinates b x i * blockCoordinates b.traceDual z i = 0 :=
      hz (blockCoordinates b x) hxV
    rw [← map_sum, hsum, map_zero]

/-- **Lemma `lem:rs-inner` (Nested Reed–Solomon Pure CSS Inner Code).** -/
theorem lem_rs_inner {Δ aX aZ b : ℕ}
    (hΔ : 2 ≤ Δ) (haX : 1 ≤ aX) (haZ : 1 ≤ aZ)
    (hk0 : 1 ≤ Δ - aX - aZ) (hb : 1 ≤ b) (hq : Δ ≤ 2 ^ b) :
    let k0 := Δ - aX - aZ
    let m := Δ * b
    ∃ (SX SZ NX NZ : Submodule (ZMod 2) (Fin m → ZMod 2))
      (EX EZ : (Fin (b * k0) → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2)),
      SX ≤ NX ∧ SZ ≤ NZ ∧
      (∀ x ∈ NX, ∀ z ∈ SZ, x ⬝ᵥ z = 0) ∧
      (∀ z ∈ NZ, ∀ x ∈ SX, x ⬝ᵥ z = 0) ∧
      (∀ z, (∀ x ∈ SX, x ⬝ᵥ z = 0) ↔ z ∈ NZ) ∧
      (∀ x, (∀ z ∈ SZ, x ⬝ᵥ z = 0) ↔ x ∈ NX) ∧
      Module.finrank (ZMod 2) SX = b * aZ ∧
      Module.finrank (ZMod 2) SZ = b * aX ∧
      Module.finrank (ZMod 2) NX = b * (Δ - aX) ∧
      Module.finrank (ZMod 2) NZ = b * (Δ - aZ) ∧
      Function.Injective EX ∧ Function.Injective EZ ∧
      (∀ u, EX u ∈ NX) ∧ (∀ v, EZ v ∈ NZ) ∧
      NX = LinearMap.range EX ⊔ SX ∧ Disjoint (LinearMap.range EX) SX ∧
      NZ = LinearMap.range EZ ⊔ SZ ∧ Disjoint (LinearMap.range EZ) SZ ∧
      (∀ u v, EX u ⬝ᵥ EZ v = u ⬝ᵥ v) ∧
      (∀ x ∈ NX, x ≠ 0 → aX + 1 ≤
        (Finset.univ.filter fun i : Fin Δ => ∃ j : Fin b, x (finProdFinEquiv (i, j)) ≠ 0).card) ∧
      (∀ z ∈ NZ, z ≠ 0 → aZ + 1 ≤
        (Finset.univ.filter fun i : Fin Δ => ∃ j : Fin b, z (finProdFinEquiv (i, j)) ≠ 0).card) := by
  classical
  dsimp only
  let K := GaloisField 2 b
  letI : Fintype K := Fintype.ofFinite K
  let b0 : Module.Basis (Fin b) (ZMod 2) K := binaryExtensionBasis (by omega : 0 < b)
  have hcardK : Fintype.card K = 2 ^ b := card_of_binary_basis b0
  have hle : Fintype.card (Fin Δ) ≤ Fintype.card K := by rw [Fintype.card_fin, hcardK]; exact hq
  obtain ⟨γ⟩ := Function.Embedding.nonempty_of_card_le hle
  let D : Submodule K (Fin Δ → K) := LinearMap.range (rsEvalMap γ aZ)
  let C : Submodule K (Fin Δ → K) := LinearMap.range (rsEvalMap γ (Δ - aX))
  have hDC : D ≤ C := by
    rintro _ ⟨c, rfl⟩
    refine ⟨fun r => if hr : r.val < aZ then c ⟨r.val, hr⟩ else 0, ?_⟩
    funext j
    simp only [rsEvalMap, LinearMap.coe_mk, AddHom.coe_mk]
    calc ∑ r : Fin (Δ - aX),
            (if hr : r.val < aZ then c ⟨r.val, hr⟩ else 0) * (γ j) ^ r.val
        = ∑ r ∈ Finset.univ.filter (fun r : Fin (Δ - aX) => r.val < aZ),
            (if hr : r.val < aZ then c ⟨r.val, hr⟩ else 0) * (γ j) ^ r.val := by
          symm; refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_
          have hnlt : ¬ r.val < aZ := by simpa using hr
          simp [hnlt]
      _ = ∑ r : Fin aZ, c r * (γ j) ^ r.val := by
          symm
          refine Finset.sum_bij (fun r _ => (⟨r.val, by omega⟩ : Fin (Δ - aX))) ?_ ?_ ?_ ?_
          · intro r _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩
          · intro r1 _ r2 _ h; ext; simpa using congrArg Fin.val h
          · intro r hr
            have hlt : r.val < aZ := (Finset.mem_filter.mp hr).2
            exact ⟨⟨r.val, hlt⟩, Finset.mem_univ _, by ext; rfl⟩
          · intro r _; simp [r.isLt]
  let coordψ : (Fin Δ → K) ≃ₗ[ZMod 2] (Fin (Δ * b) → ZMod 2) := (blockCoordinates b0).symm
  let coordψs : (Fin Δ → K) ≃ₗ[ZMod 2] (Fin (Δ * b) → ZMod 2) := (blockCoordinates b0.traceDual).symm
  let SX : Submodule (ZMod 2) (Fin (Δ * b) → ZMod 2) := (D.restrictScalars (ZMod 2)).map coordψ.toLinearMap
  let NX : Submodule (ZMod 2) (Fin (Δ * b) → ZMod 2) := (C.restrictScalars (ZMod 2)).map coordψ.toLinearMap
  let SZ : Submodule (ZMod 2) (Fin (Δ * b) → ZMod 2) := ((dotOrth C).restrictScalars (ZMod 2)).map coordψs.toLinearMap
  let NZ : Submodule (ZMod 2) (Fin (Δ * b) → ZMod 2) := ((dotOrth D).restrictScalars (ZMod 2)).map coordψs.toLinearMap
  have hSX_le : SX ≤ NX := Submodule.map_mono hDC
  have hSZ_le : SZ ≤ NZ := Submodule.map_mono (fun z hz x hx => hz x (hDC hx))
  have hSX_NZ : ∀ z, (∀ x ∈ SX, x ⬝ᵥ z = 0) ↔ z ∈ NZ := by
    intro z
    have hiff := trace_dual_dotOrth b0 D z
    rw [show (blockCoordinates b0.traceDual z ∈ dotOrth D) ↔ z ∈ NZ by
      constructor
      · intro h; exact ⟨blockCoordinates b0.traceDual z, h, LinearEquiv.symm_apply_apply _ _⟩
      · rintro ⟨w, hw, rfl⟩; simpa [coordψs] using hw] at hiff
    rw [← hiff]
    constructor
    · intro h x hx
      exact h x ⟨blockCoordinates b0 x, hx, LinearEquiv.symm_apply_apply _ _⟩
    · rintro h x ⟨w, hw, rfl⟩
      exact h _ (by simpa [coordψ] using hw)
  have hSZ_NX : ∀ x, (∀ z ∈ SZ, x ⬝ᵥ z = 0) ↔ x ∈ NX := by
    intro x
    have hiff := trace_dual_dotOrth b0.traceDual (dotOrth C) x
    have hdd : dotOrth (dotOrth C) = C := dotOrth_dotOrth C
    rw [Module.Basis.traceDual_traceDual, hdd] at hiff
    rw [show (blockCoordinates b0 x ∈ C) ↔ x ∈ NX by
      constructor
      · intro h; exact ⟨blockCoordinates b0 x, h, LinearEquiv.symm_apply_apply _ _⟩
      · rintro ⟨w, hw, rfl⟩; simpa [coordψ] using hw] at hiff
    rw [← hiff]
    constructor
    · intro h z hz
      rw [dotProduct_comm]
      exact h z ⟨blockCoordinates b0.traceDual z, hz, LinearEquiv.symm_apply_apply _ _⟩
    · rintro h z ⟨w, hw, rfl⟩
      rw [dotProduct_comm]
      exact h _ (by simpa [coordψs] using hw)
  have hfin_D : Module.finrank K D = aZ := by
    rw [LinearMap.finrank_range_of_inj (rsEvalMap_injective γ (by omega)),
      Module.finrank_pi, Fintype.card_fin]
  have hfin_C : Module.finrank K C = Δ - aX := by
    rw [LinearMap.finrank_range_of_inj (rsEvalMap_injective γ (by omega)),
      Module.finrank_pi, Fintype.card_fin]
  have hfin_dC : Module.finrank K (dotOrth C) = aX := by
    have := finrank_dotOrth C; rw [hfin_C] at this; omega
  have hfin_dD : Module.finrank K (dotOrth D) = Δ - aZ := by
    have := finrank_dotOrth D; rw [hfin_D] at this; omega
  have hfin_scale : ∀ (V : Submodule K (Fin Δ → K)),
      Module.finrank (ZMod 2) (V.restrictScalars (ZMod 2)) = b * Module.finrank K V := by
    intro V
    have h := Module.finrank_mul_finrank (ZMod 2) K V
    have hK : Module.finrank (ZMod 2) K = b := GaloisField.finrank 2 (by omega)
    rw [hK] at h
    exact h.symm
  have hfin_SX : Module.finrank (ZMod 2) SX = b * aZ := by
    rw [(Submodule.equivMapOfInjective coordψ.toLinearMap coordψ.injective _).finrank_eq.symm,
      hfin_scale, hfin_D]
  have hfin_NX : Module.finrank (ZMod 2) NX = b * (Δ - aX) := by
    rw [(Submodule.equivMapOfInjective coordψ.toLinearMap coordψ.injective _).finrank_eq.symm,
      hfin_scale, hfin_C]
  have hfin_SZ : Module.finrank (ZMod 2) SZ = b * aX := by
    rw [(Submodule.equivMapOfInjective coordψs.toLinearMap coordψs.injective _).finrank_eq.symm,
      hfin_scale, hfin_dC]
  have hfin_NZ : Module.finrank (ZMod 2) NZ = b * (Δ - aZ) := by
    rw [(Submodule.equivMapOfInjective coordψs.toLinearMap coordψs.injective _).finrank_eq.symm,
      hfin_scale, hfin_dD]
  have hbk0_eq : b * aZ + b * (Δ - aX - aZ) = b * (Δ - aX) := by
    rw [← Nat.mul_add]; congr 1; omega
  have hbk0_eqZ : b * aX + b * (Δ - aX - aZ) = b * (Δ - aZ) := by
    rw [← Nat.mul_add]; congr 1; omega
  -- Construct complement `LX` of `SX` in `NX`
  obtain ⟨LXsub, hLX_compl⟩ := Submodule.exists_isCompl (SX.comap NX.subtype)
  let LX : Submodule (ZMod 2) (Fin (Δ * b) → ZMod 2) := LXsub.map NX.subtype
  have hLX_le : LX ≤ NX := by rintro _ ⟨x, _, rfl⟩; exact x.property
  have hLX_disj : Disjoint LX SX := by
    rw [Submodule.disjoint_def]
    rintro v ⟨⟨x, hxN⟩, hxL, rfl⟩ hxS
    have hmem : (⟨x, hxN⟩ : NX) ∈ SX.comap NX.subtype ⊓ LXsub := ⟨hxS, hxL⟩
    rw [hLX_compl.inf_eq_bot, Submodule.mem_bot] at hmem
    exact congrArg Subtype.val hmem
  have hLX_sup : LX ⊔ SX = NX := by
    apply le_antisymm (sup_le hLX_le hSX_le)
    intro x hxN
    have hmem : (⟨x, hxN⟩ : NX) ∈ SX.comap NX.subtype ⊔ LXsub := by
      rw [hLX_compl.sup_eq_top]; trivial
    rw [Submodule.mem_sup] at hmem
    obtain ⟨w, hw, u, hu, heq⟩ := hmem
    exact Submodule.mem_sup.mpr ⟨u.val, ⟨u, hu, rfl⟩, w.val, hw, by
      have := congrArg Subtype.val heq; rw [add_comm] at this; exact this⟩
  have hfin_LX : Module.finrank (ZMod 2) LX = b * (Δ - aX - aZ) := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq LX SX
    rw [hLX_sup, hLX_disj.eq_bot, finrank_bot, add_zero, hfin_NX, hfin_SX] at h
    omega
  let eX : Module.Basis (Fin (b * (Δ - aX - aZ))) (ZMod 2) LX :=
    Module.finBasisOfFinrankEq _ _ hfin_LX
  -- Pairing map `Ψ : NZ → (Fin (b * k0) → ZMod 2)`
  let Ψ : NZ →ₗ[ZMod 2] (Fin (b * (Δ - aX - aZ)) → ZMod 2) :=
    { toFun := fun z i => (eX i).val ⬝ᵥ z.val
      map_add' := fun z₁ z₂ => by funext i; exact dotProduct_add _ _ _
      map_smul' := fun a z => by funext i; exact dotProduct_smul _ _ _ }
  have hker_Ψ : LinearMap.ker Ψ = SZ.comap NZ.subtype := by
    ext ⟨z, hzN⟩
    simp only [LinearMap.mem_ker, Ψ, LinearMap.coe_mk, AddHom.coe_mk, funext_iff,
      Pi.zero_apply, Submodule.mem_comap, Submodule.coe_subtype]
    constructor
    · intro hdot
      have hNX_zero : ∀ x ∈ NX, x ⬝ᵥ z = 0 := by
        intro x hxN
        rw [← hLX_sup, Submodule.mem_sup] at hxN
        obtain ⟨u, huL, w, hwS, rfl⟩ := hxN
        rw [add_dotProduct]
        have hw0 : w ⬝ᵥ z = 0 := (hSX_NZ z).mpr hzN w hwS
        have hu0 : u ⬝ᵥ z = 0 := by
          have hu_eq : u = ∑ i, eX.equivFun ⟨u, huL⟩ i • (eX i).val := by
            have h := congrArg Subtype.val (eX.sum_equivFun ⟨u, huL⟩)
            have h1 : (∑ i, eX.equivFun ⟨u, huL⟩ i • eX i).val =
                ∑ i, eX.equivFun ⟨u, huL⟩ i • (eX i).val := by
              rw [Submodule.coe_sum]; rfl
            exact h.symm.trans h1
          rw [hu_eq, sum_dotProduct]
          apply Finset.sum_eq_zero; intro i _
          rw [smul_dotProduct, hdot i, smul_zero]
        rw [hu0, hw0, add_zero]
      have htd := (trace_dual_dotOrth b0 C z).mp (fun x hxC => hNX_zero x ⟨blockCoordinates b0 x, hxC, LinearEquiv.symm_apply_apply _ _⟩)
      exact ⟨blockCoordinates b0.traceDual z, htd, LinearEquiv.symm_apply_apply _ _⟩
    · intro hzS i
      exact ((hSZ_NX _).mpr (hLX_le (eX i).property) z hzS)
  have hfin_ker_Ψ : Module.finrank (ZMod 2) (LinearMap.ker Ψ) = b * aX := by
    rw [hker_Ψ, (Submodule.comapSubtypeEquivOfLe hSZ_le).finrank_eq, hfin_SZ]
  have hsurj_Ψ : Function.Surjective Ψ := by
    have h := Ψ.finrank_range_add_finrank_ker
    rw [hfin_ker_Ψ, show Module.finrank (ZMod 2) NZ = b * (Δ - aZ) from hfin_NZ] at h
    have hr : Module.finrank (ZMod 2) (LinearMap.range Ψ) =
        Module.finrank (ZMod 2) (Fin (b * (Δ - aX - aZ)) → ZMod 2) := by
      rw [Module.finrank_pi, Fintype.card_fin]; omega
    exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq hr)
  let eZ_fn : Fin (b * (Δ - aX - aZ)) → NZ := fun j =>
    Classical.choose (hsurj_Ψ (Pi.single j 1))
  have hdual : ∀ i j, (eX i).val ⬝ᵥ (eZ_fn j).val = if i = j then 1 else 0 := by
    intro i j
    have := congrFun (Classical.choose_spec (hsurj_Ψ (Pi.single j 1))) i
    simpa [Ψ, Pi.single_apply] using this
  let EX : (Fin (b * (Δ - aX - aZ)) → ZMod 2) →ₗ[ZMod 2] (Fin (Δ * b) → ZMod 2) :=
    { toFun := fun u => ∑ i, u i • (eX i).val
      map_add' := fun u v => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a u => by simp [mul_smul, Finset.smul_sum] }
  let EZ : (Fin (b * (Δ - aX - aZ)) → ZMod 2) →ₗ[ZMod 2] (Fin (Δ * b) → ZMod 2) :=
    { toFun := fun v => ∑ j, v j • (eZ_fn j).val
      map_add' := fun u v => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a u => by simp [mul_smul, Finset.smul_sum] }
  have hpair : ∀ u v, EX u ⬝ᵥ EZ v = u ⬝ᵥ v := by
    intro u v
    change (∑ i, u i • (eX i).val) ⬝ᵥ (∑ j, v j • (eZ_fn j).val) = ∑ i, u i * v i
    rw [sum_dotProduct]
    apply Finset.sum_congr rfl; intro i _
    rw [dotProduct_sum]
    simp_rw [smul_dotProduct, dotProduct_smul, hdual, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hEX_inj : Function.Injective EX := by
    rw [injective_iff_map_eq_zero]
    intro u hu; funext j
    have := hpair u (Pi.single j 1)
    rw [hu, zero_dotProduct] at this
    simpa [dotProduct, Pi.single_apply] using this.symm
  have hEZ_inj : Function.Injective EZ := by
    rw [injective_iff_map_eq_zero]
    intro v hv; funext i
    have := hpair (Pi.single i 1) v
    rw [hv, dotProduct_zero] at this
    simpa [dotProduct, Pi.single_apply] using this.symm
  have hEX_mem : ∀ u, EX u ∈ NX := fun u => by
    change ∑ i, u i • (eX i).val ∈ NX
    exact Submodule.sum_mem _ fun i _ => NX.smul_mem _ (hLX_le (eX i).property)
  have hEZ_mem : ∀ v, EZ v ∈ NZ := fun v => by
    change ∑ j, v j • (eZ_fn j).val ∈ NZ
    exact Submodule.sum_mem _ fun j _ => NZ.smul_mem _ (eZ_fn j).property
  have hEX_range : LinearMap.range EX = LX := by
    apply le_antisymm
    · rintro _ ⟨u, rfl⟩
      change ∑ i, u i • (eX i).val ∈ LX
      exact Submodule.sum_mem _ fun i _ => LX.smul_mem _ (eX i).property
    · intro x hx
      refine ⟨eX.equivFun ⟨x, hx⟩, ?_⟩
      change ∑ i, eX.equivFun ⟨x, hx⟩ i • (eX i).val = x
      have h := congrArg Subtype.val (eX.sum_equivFun ⟨x, hx⟩)
      have h1 : (∑ i, eX.equivFun ⟨x, hx⟩ i • eX i).val =
          ∑ i, eX.equivFun ⟨x, hx⟩ i • (eX i).val := by
        rw [Submodule.coe_sum]; rfl
      exact h1.symm.trans h
  have hEZ_disj : Disjoint (LinearMap.range EZ) SZ := by
    rw [Submodule.disjoint_def]
    rintro _ ⟨v, rfl⟩ hvS
    have hv0 : v = 0 := by
      funext i
      have h1 := hpair (Pi.single i 1) v
      have h2 : EX (Pi.single i 1) ⬝ᵥ EZ v = 0 :=
        (hSZ_NX _).mpr (hEX_mem _) (EZ v) hvS
      rw [h2] at h1
      simpa [dotProduct, Pi.single_apply] using h1.symm
    rw [hv0, map_zero]
  have hEZ_sup : LinearMap.range EZ ⊔ SZ = NZ := by
    have hle : LinearMap.range EZ ⊔ SZ ≤ NZ := sup_le (by rintro _ ⟨v, rfl⟩; exact hEZ_mem v) hSZ_le
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range EZ) SZ
    rw [hEZ_disj.eq_bot, finrank_bot, add_zero,
      LinearMap.finrank_range_of_inj hEZ_inj, Module.finrank_pi, Fintype.card_fin,
      hfin_SZ, add_comm, hbk0_eqZ] at hdim
    exact Submodule.eq_of_le_of_finrank_eq hle (hdim.trans hfin_NZ.symm)
  -- Block-weight helper
  have hblk_eq : ∀ (b' : Module.Basis (Fin b) (ZMod 2) K) (w : Fin Δ → K),
      (Finset.univ.filter fun i : Fin Δ =>
        ∃ j : Fin b, (blockCoordinates b').symm w (finProdFinEquiv (i, j)) ≠ 0).card =
      (blockSupport w).card := by
    intro b' w
    congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_blockSupport]
    constructor
    · rintro ⟨j, hj⟩ hw0
      apply hj
      change b'.equivFun (w (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1)
        (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2 = 0
      rw [Equiv.symm_apply_apply, hw0, map_zero, Pi.zero_apply]
    · intro hwi
      by_contra hall; push_neg at hall
      apply hwi
      apply b'.equivFun.injective
      rw [map_zero]; funext j
      have := hall j
      change b'.equivFun (w (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1)
        (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2 = 0 at this
      rwa [Equiv.symm_apply_apply] at this
  refine ⟨SX, SZ, NX, NZ, EX, EZ, hSX_le, hSZ_le,
    fun x hx z hz => (hSZ_NX x).mpr hx z hz,
    fun z hz x hx => (hSX_NZ z).mpr hz x hx,
    hSX_NZ, hSZ_NX, hfin_SX, hfin_SZ, hfin_NX, hfin_NZ,
    hEX_inj, hEZ_inj, hEX_mem, hEZ_mem,
    by rw [hEX_range, hLX_sup], by rw [hEX_range]; exact hLX_disj,
    hEZ_sup.symm, hEZ_disj, hpair, ?_, ?_⟩
  · rintro _ ⟨w, ⟨c, rfl⟩, rfl⟩ hne
    change aX + 1 ≤ (Finset.univ.filter fun i : Fin Δ =>
      ∃ j : Fin b, (blockCoordinates b0).symm (rsEvalMap γ (Δ - aX) c)
        (finProdFinEquiv (i, j)) ≠ 0).card
    rw [hblk_eq b0]
    have hcne : c ≠ 0 := by
      intro hc; subst hc; apply hne; simp [coordψ]
    have hw := rs_min_weight γ (by omega : 0 < Δ - aX) hcne
    omega
  · rintro _ ⟨w, hw, rfl⟩ hne
    change aZ + 1 ≤ (Finset.univ.filter fun i : Fin Δ =>
      ∃ j : Fin b, (blockCoordinates b0.traceDual).symm w
        (finProdFinEquiv (i, j)) ≠ 0).card
    rw [hblk_eq b0.traceDual]
    have hwne : w ≠ 0 := by
      intro h0; subst h0; apply hne; simp [coordψs]
    exact rs_dual_min_weight γ (by omega : aZ ≤ Δ) hw hwne

end InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.RsInner
