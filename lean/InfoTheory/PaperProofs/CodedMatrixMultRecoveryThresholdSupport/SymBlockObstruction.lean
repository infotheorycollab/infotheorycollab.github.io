import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Ideal.Operations

/-!
# Symmetric Block Obstruction (Proposition 1, Section V)

This module formalizes Proposition 1: for any field extension `K / F` (arbitrary characteristic)
and finite-dimensional `F`-subspaces `V₁, V₂ ⊆ K` of dimensions `p₁ p₂` and `p₂ p₃` with
`𝒲 ⊆ im(μ*)`, every `c ∈ K*` satisfies
  `dim_F (V₁ ∩ c V₂) ≤ max(p₂, min(p₁, p₃) * (p₂ - 1))`,
and hence `dim_F (V₁ ∩ c V₂) < min(p₁ p₂, p₂ p₃)` whenever `p₁, p₃ ≥ 2` and `p₂ ≥ 1`.
-/

namespace InfoTheory.PaperProofs.CodedMatrixMultRecoveryThreshold

open Matrix Submodule Finset BigOperators

section Prop1

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- Left multiplication by `c ∈ K` as an `F`-linear map `K →ₗ[F] K`. -/
def mulLeftF (c : K) : K →ₗ[F] K :=
  LinearMap.mulLeft F c

/-- Core case `p₁ ≤ p₃` of Proposition 1. -/
private lemma prop_1_sym_block_le {p1 p2 p3 : ℕ}
    (V1 V2 : Submodule F K)
    (f : Module.Basis (Fin p1 × Fin p2) F V1)
    (g : Module.Basis (Fin p2 × Fin p3) F V2)
    (hW : ∀ (u : Fin p1) (w : Fin p3),
      ∃ ψ : ↥(V1 * V2) →ₗ[F] F,
        ∀ (u' : Fin p1) (v v' : Fin p2) (w' : Fin p3),
          ψ ⟨(f (u', v) : K) * (g (v', w') : K),
             Submodule.mul_mem_mul (f (u', v)).2 (g (v', w')).2⟩ =
            if u = u' ∧ v = v' ∧ w = w' then 1 else 0)
    (c : K) (hc : c ≠ 0) :
    Module.finrank F ↥(V1 ⊓ V2.map (mulLeftF (F := F) c)) ≤ max p2 (p1 * (p2 - 1)) := by
  classical
  let I : Submodule F K := V1 ⊓ V2.map (mulLeftF (F := F) c)
  have : FiniteDimensional F V1 := Module.Finite.of_basis f
  have : FiniteDimensional F I :=
    Module.Finite.of_injective (Submodule.inclusion (inf_le_left : I ≤ V1))
      (Submodule.inclusion_injective _)
  by_contra hgt
  push Not at hgt
  set r := Module.finrank F I
  have hr_gt_p2 : p2 < r := lt_of_le_of_lt (le_max_left _ _) hgt
  have hr_gt_prod : p1 * (p2 - 1) < r := lt_of_le_of_lt (le_max_right _ _) hgt
  -- Choose a basis `h_1, ..., h_r` of `I`.
  let bh : Module.Basis (Fin r) F I := Module.finBasis F I
  -- Expand `h_k ∈ V1` in basis `f`, and `c⁻¹ h_k ∈ V2` in basis `g`.
  let α : Fin p1 → Matrix (Fin p2) (Fin r) F := fun u =>
    Matrix.of fun v k => f.repr ⟨(bh k : K), (bh k).2.1⟩ (u, v)
  have hc_inv_mem : ∀ k : Fin r, c⁻¹ * (bh k : K) ∈ V2 := by
    intro k
    obtain ⟨y, hy, hyc⟩ := (bh k).2.2
    have heq : c⁻¹ * (bh k : K) = y := by
      rw [← hyc]; change c⁻¹ * (c * y) = y
      rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    rw [heq]; exact hy
  let β : Fin p3 → Matrix (Fin p2) (Fin r) F := fun w =>
    Matrix.of fun v' k => g.repr ⟨c⁻¹ * (bh k : K), hc_inv_mem k⟩ (v', w)
  -- Express `bh k` and `c⁻¹ * bh k` as sums over `f` and `g`.
  have hbh_eq : ∀ k : Fin r,
      (bh k : K) = ∑ u : Fin p1, ∑ v : Fin p2, α u v k • (f (u, v) : K) := by
    intro k
    have h1 := f.sum_repr ⟨(bh k : K), (bh k).2.1⟩
    have h2 := congr_arg Subtype.val h1
    simp only [Submodule.coe_sum, SetLike.val_smul] at h2
    rw [← h2, Fintype.sum_prod_type]
    rfl
  have hcbh_eq : ∀ k : Fin r,
      c⁻¹ * (bh k : K) = ∑ v' : Fin p2, ∑ w : Fin p3, β w v' k • (g (v', w) : K) := by
    intro k
    have h1 := g.sum_repr ⟨c⁻¹ * (bh k : K), hc_inv_mem k⟩
    have h2 := congr_arg Subtype.val h1
    simp only [Submodule.coe_sum, SetLike.val_smul] at h2
    rw [← h2, Fintype.sum_prod_type]
    rfl
  -- Stacked linear map `A_map : (Fin r → F) →ₗ[F] (Fin p1 → Fin p2 → F)` is injective.
  have hA_inj : ∀ x : Fin r → F, (∀ u : Fin p1, (α u).mulVec x = 0) → x = 0 := by
    intro x hx
    have hsum0 : ∑ k : Fin r, x k • bh k = 0 := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero]
      have h1 : ∑ k : Fin r, x k • (bh k : K) =
          ∑ u : Fin p1, ∑ v : Fin p2, ((α u).mulVec x v) • (f (u, v) : K) := by
        simp_rw [hbh_eq, Finset.smul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro u _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro v _
        simp only [Matrix.mulVec, dotProduct, Finset.sum_smul, smul_smul]
        apply Finset.sum_congr rfl; intro k _
        rw [mul_comm]
      rw [h1]
      apply Finset.sum_eq_zero; intro u _
      apply Finset.sum_eq_zero; intro v _
      rw [hx u, Pi.zero_apply, zero_smul]
    exact Fintype.linearIndependent_iff.mp bh.linearIndependent x hsum0 |> fun h => funext h
  -- Stacked linear map `B_map` is also injective.
  have hB_inj : ∀ x : Fin r → F, (∀ w : Fin p3, (β w).mulVec x = 0) → x = 0 := by
    intro x hx
    have hsum0 : ∑ k : Fin r, x k • bh k = 0 := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero]
      have hmul0 : c⁻¹ * (∑ k : Fin r, x k • (bh k : K)) = 0 := by
        rw [Finset.mul_sum]
        have h1 : ∑ k : Fin r, c⁻¹ * (x k • (bh k : K)) =
            ∑ v' : Fin p2, ∑ w : Fin p3, ((β w).mulVec x v') • (g (v', w) : K) := by
          have hsm : ∀ k : Fin r, c⁻¹ * (x k • (bh k : K)) = x k • (c⁻¹ * (bh k : K)) := by
            intro k; simp [Algebra.smul_def]; ring
          simp_rw [hsm, hcbh_eq, Finset.smul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro v' _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro w _
          simp only [Matrix.mulVec, dotProduct, Finset.sum_smul, smul_smul]
          apply Finset.sum_congr rfl; intro k _
          rw [mul_comm]
        rw [h1]
        apply Finset.sum_eq_zero; intro v' _
        apply Finset.sum_eq_zero; intro w _
        rw [hx w, Pi.zero_apply, zero_smul]
      exact (mul_eq_zero.mp hmul0).resolve_left (inv_ne_zero hc)
    exact Fintype.linearIndependent_iff.mp bh.linearIndependent x hsum0 |> fun h => funext h
  -- Symmetry of `(α u)ᵀ * (β w)` via commutativity in `K`!
  have hsym : ∀ (u : Fin p1) (w : Fin p3) (k l : Fin r),
      ((α u)ᵀ * (β w)) k l = ((α u)ᵀ * (β w)) l k := by
    intro u w k l
    obtain ⟨ψ, hψ⟩ := hW u w
    have hval : ∀ a b : Fin r,
        ((α u)ᵀ * (β w)) a b =
          ψ ⟨(bh a : K) * (c⁻¹ * (bh b : K)),
             Submodule.mul_mem_mul (bh a).2.1 (hc_inv_mem b)⟩ := by
      intro a b
      have hexp : (⟨(bh a : K) * (c⁻¹ * (bh b : K)),
            Submodule.mul_mem_mul (bh a).2.1 (hc_inv_mem b)⟩ : ↥(V1 * V2)) =
          ∑ u' : Fin p1, ∑ v : Fin p2, ∑ v' : Fin p2, ∑ w' : Fin p3,
            (α u' v a * β w' v' b) •
              (⟨(f (u', v) : K) * (g (v', w') : K),
                Submodule.mul_mem_mul (f (u', v)).2 (g (v', w')).2⟩ : ↥(V1 * V2)) := by
        apply Subtype.ext
        simp only [Submodule.coe_sum, SetLike.val_smul]
        rw [hbh_eq a, hcbh_eq b, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro u' _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro v _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro v' _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro w' _
        simp only [Algebra.smul_def, map_mul]
        ring
      rw [hexp, map_sum]
      simp_rw [map_sum, map_smul, hψ, smul_eq_mul]
      rw [Finset.sum_eq_single u]
      · simp only [Matrix.mul_apply, Matrix.transpose_apply]
        apply Finset.sum_congr rfl; intro v _
        rw [Finset.sum_eq_single v]
        · rw [Finset.sum_eq_single w]
          · simp
          · intro w' _ hw'; simp [hw'.symm]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · intro v' _ hv'; apply Finset.sum_eq_zero; intro w' _; simp [hv'.symm]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro u' _ hu'
        apply Finset.sum_eq_zero; intro v _
        apply Finset.sum_eq_zero; intro v' _
        apply Finset.sum_eq_zero; intro w' _
        simp [hu'.symm]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [hval k l, hval l k]
    congr 1; apply Subtype.ext
    change (bh k : K) * (c⁻¹ * (bh l : K)) = (bh l : K) * (c⁻¹ * (bh k : K))
    ring
  -- Pigeonhole on ranks: `∑ u, rank (α u) ≥ r > p₁ (p₂ - 1)`, so some `α u0` has `rank = p₂`.
  have hsum_rank : r ≤ ∑ u : Fin p1, (α u).rank := by
    let T : (Fin r → F) →ₗ[F] (Fin p1 → Fin p2 → F) :=
      { toFun := fun x u => (α u).mulVec x
        map_add' := fun x y => by ext u v; simp [Matrix.mulVec_add]
        map_smul' := fun s x => by ext u v; simp [Matrix.mulVec_smul] }
    have hT_inj : Function.Injective T := by
      intro x y h
      apply sub_eq_zero.mp
      apply hA_inj (x - y)
      intro u
      have := congr_fun (congr_fun h u)
      simpa [T, Matrix.mulVec_sub, sub_eq_zero] using funext this
    have hrange_le : LinearMap.range T ≤
        Submodule.pi Set.univ (fun u : Fin p1 => LinearMap.range (α u).mulVecLin) := by
      rintro _ ⟨x, rfl⟩ u _
      exact ⟨x, rfl⟩
    have hdim_pi : Module.finrank F
        ↥(Submodule.pi Set.univ (fun u : Fin p1 => LinearMap.range (α u).mulVecLin)) =
        ∑ u : Fin p1, (α u).rank := by
      let e : ↥(Submodule.pi Set.univ (fun u : Fin p1 => LinearMap.range (α u).mulVecLin)) ≃ₗ[F]
          (∀ u : Fin p1, ↥(LinearMap.range (α u).mulVecLin)) :=
        { toFun := fun v u => ⟨v.1 u, v.2 u (Set.mem_univ u)⟩
          invFun := fun v => ⟨fun u => (v u).1, fun u _ => (v u).2⟩
          left_inv := fun v => rfl
          right_inv := fun v => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      rw [e.finrank_eq, Module.finrank_pi_fintype]
      rfl
    calc r = Module.finrank F (Fin r → F) := by simp
      _ = Module.finrank F (LinearMap.range T) := (LinearEquiv.ofInjective T hT_inj).finrank_eq
      _ ≤ Module.finrank F ↥(Submodule.pi Set.univ (fun u : Fin p1 => LinearMap.range (α u).mulVecLin)) :=
        Submodule.finrank_mono hrange_le
      _ = ∑ u : Fin p1, (α u).rank := hdim_pi
  have hex_u0 : ∃ u0 : Fin p1, (α u0).rank = p2 := by
    by_contra hall; push Not at hall
    have hle : ∀ u : Fin p1, (α u).rank ≤ p2 - 1 := by
      intro u
      have h1 : (α u).rank ≤ p2 := by
        change Module.finrank F (LinearMap.range (α u).mulVecLin) ≤ p2
        exact (Submodule.finrank_le _).trans (by simp)
      have hne := hall u
      omega
    have hbound : ∑ u : Fin p1, (α u).rank ≤ p1 * (p2 - 1) := by
      calc ∑ u : Fin p1, (α u).rank
          ≤ ∑ _u : Fin p1, (p2 - 1) := Finset.sum_le_sum fun u _ => hle u
        _ = p1 * (p2 - 1) := by simp
    omega
  obtain ⟨u0, hu0⟩ := hex_u0
  -- `(α u0).mulVecLin` is surjective onto `Fin p2 → F` and has nontrivial kernel (since `r > p₂`).
  have hsurj : LinearMap.range (α u0).mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    simpa [Matrix.rank] using hu0
  have hker_pos : 0 < Module.finrank F (LinearMap.ker (α u0).mulVecLin) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (α u0).mulVecLin
    change (α u0).rank + Module.finrank F (LinearMap.ker (α u0).mulVecLin) =
      Module.finrank F (Fin r → F) at h1
    simp only [Module.finrank_pi, Fintype.card_fin] at h1
    omega
  obtain ⟨⟨x, hx_ker⟩, hx_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hker_pos
  have hx0 : x ≠ 0 := fun h => hx_ne (Subtype.ext h)
  have hAx : (α u0).mulVec x = 0 := hx_ker
  -- Show `(β w).mulVec x = 0` for all `w : Fin p3`, contradicting `hB_inj`.
  have hBx : ∀ w : Fin p3, (β w).mulVec x = 0 := by
    intro w
    ext v
    -- Pick `y` with `(α u0).mulVec y = Pi.single v 1`.
    have hmem : (Pi.single v (1 : F) : Fin p2 → F) ∈ LinearMap.range (α u0).mulVecLin := by
      rw [hsurj]; trivial
    obtain ⟨y, hy⟩ := hmem
    have hy' : (α u0).mulVec y = Pi.single v 1 := hy
    have hdot_expand : ∀ p q : Fin r → F,
        dotProduct ((α u0).mulVec p) ((β w).mulVec q) =
          ∑ k : Fin r, ∑ l : Fin r, p k * ((α u0)ᵀ * (β w)) k l * q l := by
      intro p q
      simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply]
      calc ∑ v0 : Fin p2, (∑ k : Fin r, α u0 v0 k * p k) * (∑ l : Fin r, β w v0 l * q l)
          = ∑ v0 : Fin p2, ∑ k : Fin r, ∑ l : Fin r, p k * (α u0 v0 k * β w v0 l) * q l := by
            apply Finset.sum_congr rfl; intro v0 _
            rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro k _
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro l _; ring
        _ = ∑ k : Fin r, ∑ l : Fin r, ∑ v0 : Fin p2, p k * (α u0 v0 k * β w v0 l) * q l := by
            rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro k _; rw [Finset.sum_comm]
        _ = ∑ k : Fin r, ∑ l : Fin r, p k * (∑ v0 : Fin p2, α u0 v0 k * β w v0 l) * q l := by
            apply Finset.sum_congr rfl; intro k _; apply Finset.sum_congr rfl; intro l _
            rw [Finset.mul_sum, Finset.sum_mul]
    have hdot : dotProduct ((α u0).mulVec y) ((β w).mulVec x) =
        dotProduct ((α u0).mulVec x) ((β w).mulVec y) := by
      rw [hdot_expand y x, hdot_expand x y, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro l _
      apply Finset.sum_congr rfl; intro k _
      rw [hsym u0 w k l]; ring
    rw [hy', hAx, zero_dotProduct] at hdot
    simpa [dotProduct, Pi.single_apply] using hdot
  exact hx0 (hB_inj x hBx)

/-- **Proposition 1** (Symmetric Block Obstruction, arbitrary characteristic):
For any field extension `K / F` and finite-dimensional subspaces `V₁, V₂ ⊆ K` of dimensions
`p₁ p₂` and `p₂ p₃` with `𝒲 ⊆ im(μ*)`, every nonzero `c ∈ K*` satisfies
  `dim_F (V₁ ∩ c V₂) ≤ max(p₂, min(p₁, p₃) * (p₂ - 1))`. -/
theorem prop_1_sym_block_obstruction {p1 p2 p3 : ℕ}
    (V1 V2 : Submodule F K)
    (f : Module.Basis (Fin p1 × Fin p2) F V1)
    (g : Module.Basis (Fin p2 × Fin p3) F V2)
    (hW : ∀ (u : Fin p1) (w : Fin p3),
      ∃ ψ : ↥(V1 * V2) →ₗ[F] F,
        ∀ (u' : Fin p1) (v v' : Fin p2) (w' : Fin p3),
          ψ ⟨(f (u', v) : K) * (g (v', w') : K),
             Submodule.mul_mem_mul (f (u', v)).2 (g (v', w')).2⟩ =
            if u = u' ∧ v = v' ∧ w = w' then 1 else 0)
    (c : K) (hc : c ≠ 0) :
    Module.finrank F ↥(V1 ⊓ V2.map (mulLeftF (F := F) c)) ≤
      max p2 (min p1 p3 * (p2 - 1)) := by
  by_cases h13 : p1 ≤ p3
  · rw [min_eq_left h13]
    exact prop_1_sym_block_le V1 V2 f g hW c hc
  · have h31 : p3 ≤ p1 := le_of_not_ge h13
    rw [min_eq_right h31]
    -- Transpose symmetry: swap `(V1, V2)` and replace `c` by `c⁻¹`.
    let g' : Module.Basis (Fin p3 × Fin p2) F V2 := g.reindex (Equiv.prodComm (Fin p2) (Fin p3))
    let f' : Module.Basis (Fin p2 × Fin p1) F V1 := f.reindex (Equiv.prodComm (Fin p1) (Fin p2))
    have hW' : ∀ (w : Fin p3) (u : Fin p1),
        ∃ ψ : ↥(V2 * V1) →ₗ[F] F,
          ∀ (w' : Fin p3) (v v' : Fin p2) (u' : Fin p1),
            ψ ⟨(g' (w', v) : K) * (f' (v', u') : K),
               Submodule.mul_mem_mul (g' (w', v)).2 (f' (v', u')).2⟩ =
              if w = w' ∧ v = v' ∧ u = u' then 1 else 0 := by
      intro w u
      obtain ⟨ψ, hψ⟩ := hW u w
      have hcomm : V2 * V1 = V1 * V2 := mul_comm V2 V1
      refine ⟨ψ.comp (LinearEquiv.ofEq _ _ hcomm).toLinearMap, fun w' v v' u' => ?_⟩
      have h1 : (⟨(g' (w', v) : K) * (f' (v', u') : K),
            Submodule.mul_mem_mul (g' (w', v)).2 (f' (v', u')).2⟩ : ↥(V2 * V1)) =
          (LinearEquiv.ofEq _ _ hcomm).symm
            ⟨(f (u', v') : K) * (g (v, w') : K),
             Submodule.mul_mem_mul (f (u', v')).2 (g (v, w')).2⟩ := by
        apply Subtype.ext
        simp only [g', f', Module.Basis.reindex_apply, Equiv.prodComm_symm, Equiv.prodComm_apply,
          Prod.swap, LinearEquiv.ofEq_symm, LinearEquiv.coe_ofEq_apply]
        exact mul_comm _ _
      rw [LinearMap.comp_apply, h1, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, hψ]
      apply if_congr _ rfl rfl
      tauto
    have hle := prop_1_sym_block_le V2 V1 g' f' hW' c⁻¹ (inv_ne_zero hc)
    -- `V1 ⊓ c V2 ≃ V2 ⊓ c⁻¹ V1` via multiplication by `c⁻¹`.
    let e : ↥(V1 ⊓ V2.map (mulLeftF (F := F) c)) ≃ₗ[F]
        ↥(V2 ⊓ V1.map (mulLeftF (F := F) c⁻¹)) :=
      { toFun := fun x =>
          ⟨c⁻¹ * x.1, by
            refine ⟨?_, ⟨x.1, x.2.1, rfl⟩⟩
            obtain ⟨y, hy, hyc⟩ := x.2.2
            have heq : c⁻¹ * x.1 = y := by
              rw [← hyc]; change c⁻¹ * (c * y) = y
              rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
            rw [heq]; exact hy⟩
        invFun := fun y =>
          ⟨c * y.1, by
            refine ⟨?_, ⟨y.1, y.2.1, rfl⟩⟩
            obtain ⟨x, hx, hxc⟩ := y.2.2
            have heq : c * y.1 = x := by
              rw [← hxc]; change c * (c⁻¹ * x) = x
              rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
            rw [heq]; exact hx⟩
        left_inv := fun x => by
          apply Subtype.ext; change c * (c⁻¹ * x.1) = x.1
          rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
        right_inv := fun y => by
          apply Subtype.ext; change c⁻¹ * (c * y.1) = y.1
          rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
        map_add' := fun x1 x2 => by apply Subtype.ext; exact mul_add c⁻¹ x1.1 x2.1
        map_smul' := fun s x => by
          apply Subtype.ext; simp [Algebra.smul_def]; ring }
    rw [e.finrank_eq]
    exact hle

/-- **Proposition 1 (Strict inequality corollary)**: Whenever `p₁ ≥ 2`, `p₂ ≥ 1`, `p₃ ≥ 2`,
`dim_F (V₁ ∩ c V₂) < min(p₁ p₂, p₂ p₃)` for every `c ∈ K*`. -/
theorem prop_1_sym_block_strict {p1 p2 p3 : ℕ}
    (hp1 : 2 ≤ p1) (hp2 : 1 ≤ p2) (hp3 : 2 ≤ p3)
    (V1 V2 : Submodule F K)
    (f : Module.Basis (Fin p1 × Fin p2) F V1)
    (g : Module.Basis (Fin p2 × Fin p3) F V2)
    (hW : ∀ (u : Fin p1) (w : Fin p3),
      ∃ ψ : ↥(V1 * V2) →ₗ[F] F,
        ∀ (u' : Fin p1) (v v' : Fin p2) (w' : Fin p3),
          ψ ⟨(f (u', v) : K) * (g (v', w') : K),
             Submodule.mul_mem_mul (f (u', v)).2 (g (v', w')).2⟩ =
            if u = u' ∧ v = v' ∧ w = w' then 1 else 0)
    (c : K) (hc : c ≠ 0) :
    Module.finrank F ↥(V1 ⊓ V2.map (mulLeftF (F := F) c)) < min (p1 * p2) (p2 * p3) := by
  have hle := prop_1_sym_block_obstruction V1 V2 f g hW c hc
  set m0 := min p1 p3
  have hm0 : 2 ≤ m0 := le_min hp1 hp3
  have hmin_eq : min (p1 * p2) (p2 * p3) = m0 * p2 := by
    by_cases h13 : p1 ≤ p3
    · have hmul : p1 * p2 ≤ p2 * p3 := by rw [mul_comm p2 p3]; exact Nat.mul_le_mul_right p2 h13
      rw [min_eq_left hmul]; simp [m0, min_eq_left h13]
    · have h31 : p3 ≤ p1 := le_of_not_ge h13
      have hmul : p2 * p3 ≤ p1 * p2 := by rw [mul_comm p2 p3]; exact Nat.mul_le_mul_right p2 h31
      rw [min_eq_right hmul, mul_comm p2 p3]; simp [m0, min_eq_right h31]
  rw [hmin_eq]
  have h1 : p2 < m0 * p2 := by nlinarith
  have h2 : m0 * (p2 - 1) < m0 * p2 := by
    have : p2 - 1 < p2 := by omega
    exact Nat.mul_lt_mul_of_pos_left this (by omega)
  exact lt_of_le_of_lt hle (max_lt h1 h2)

end Prop1

end InfoTheory.PaperProofs.CodedMatrixMultRecoveryThreshold
