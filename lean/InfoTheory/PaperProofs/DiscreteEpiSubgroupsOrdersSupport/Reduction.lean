import InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport.ConvEntropy
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.Monoid

/-!
# Lemma 1: Free-Abelian Projection and Countable Truncation

Formalizes Lemma 1 (`lem:reduction`) of `discrete-epi-subgroups-orders`:
- Part (a) (`freeAbelian_injective_hom`): For any discrete torsion-free abelian group `G`,
  finite subset `F ⊂ G`, and integer `m ≥ 1`, there exists an additive homomorphism
  `φ : AddSubgroup.closure F →+ ℤ` injective on `⋃_{k=1}^m kF`, preserving entropies of
  all partial sums of up to `m` independent `F`-valued random variables.
- Part (b) (`countable_truncation_tendsto`): For independent finite-entropy `G`-valued
  random variables `Y_1, ..., Y_m` and increasing finite sets `E_{i,N} ↑ supp(Y_i)` with
  `P(Y_i ∈ E_{i,N}) > 0`, both `H(Y_{1,N} + ⋯ + Y_{m,N}) → H(Y_1 + ⋯ + Y_m)` and
  `TV(Y_{1,N} + ⋯ + Y_{m,N}, Y_1 + ⋯ + Y_m) → 0`.
-/

namespace InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport

open scoped BigOperators Topology
open Filter GroupPMF

section PartA

/-- `k`-fold sumset `kF = {x₁ + ⋯ + xₖ : xᵢ ∈ F}` for a finite subset `F ⊂ G`. -/
def kFoldSumset {G : Type*} [AddCommGroup G] [DecidableEq G] (F : Finset G) : ℕ → Finset G
  | 0 => {0}
  | k + 1 => (kFoldSumset F k).biUnion fun x => F.image (x + ·)

lemma mem_kFoldSumset_closure {G : Type*} [AddCommGroup G] [DecidableEq G] (F : Finset G) :
    ∀ k x, x ∈ kFoldSumset F k → x ∈ AddSubgroup.closure (F : Set G)
  | 0, x, hx => by
    simp only [kFoldSumset, Finset.mem_singleton] at hx
    subst hx
    exact AddSubgroup.zero_mem _
  | k + 1, x, hx => by
    simp only [kFoldSumset, Finset.mem_biUnion, Finset.mem_image] at hx
    rcases hx with ⟨y, hy, z, hz, rfl⟩
    exact AddSubgroup.add_mem _ (mem_kFoldSumset_closure F k y hy)
      (AddSubgroup.subset_closure (Finset.mem_coe.mpr hz))

/-- Radix encoding uniqueness: if `|u_j| < M` for all `j : Fin d` and
    `∑ j, u_j * M^j = 0`, then `u = 0`. -/
private lemma radix_zero_of_sum_eq_zero {d : ℕ} {M : ℤ} (hM : 1 ≤ M)
    (u : Fin d → ℤ) (hbound : ∀ j : Fin d, |u j| < M)
    (hsum : ∑ j : Fin d, u j * M ^ (j : ℕ) = 0) :
    ∀ j : Fin d, u j = 0 := by
  induction d with
  | zero => intro j; exact Fin.elim0 j
  | succ d ih =>
    rw [Fin.sum_univ_succ] at hsum
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ'] at hsum
    have hdiv : M ∣ u 0 := by
      have hfactor : ∑ i : Fin d, u i.succ * (M * M ^ (i : ℕ)) =
          M * ∑ i : Fin d, u i.succ * M ^ (i : ℕ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hfactor] at hsum
      refine ⟨-(∑ i : Fin d, u i.succ * M ^ (i : ℕ)), ?_⟩
      linarith
    have hu0 : u 0 = 0 := by
      rcases hdiv with ⟨q, hq⟩
      have habs : |u 0| < M := hbound 0
      rw [hq, abs_mul, abs_of_nonneg (by omega : 0 ≤ M)] at habs
      have hq0 : |q| = 0 := by nlinarith [abs_nonneg q]
      rw [abs_eq_zero.mp hq0, mul_zero] at hq
      exact hq
    rw [hu0, zero_add] at hsum
    have hfactor : ∑ i : Fin d, u i.succ * (M * M ^ (i : ℕ)) =
        M * ∑ i : Fin d, u i.succ * M ^ (i : ℕ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hfactor] at hsum
    have hMne : M ≠ 0 := by omega
    have htail : ∑ i : Fin d, u i.succ * M ^ (i : ℕ) = 0 :=
      (mul_eq_zero.mp hsum).resolve_left hMne
    have hihtail := ih (fun i => u i.succ) (fun i => hbound i.succ) htail
    intro j
    refine Fin.cases hu0 hihtail j

/-- **Lemma 1(a) (Free-Abelian Projection to `ℤ`)**:
    For any torsion-free abelian group `G`, finite subset `F ⊂ G`, and `m ≥ 1`,
    there exists a group homomorphism `φ : AddSubgroup.closure (F : Set G) →+ ℤ`
    injective on `⋃_{k=1}^m kF` (viewed inside `AddSubgroup.closure F`). -/
theorem freeAbelian_injective_hom {G : Type*} [AddCommGroup G] [DecidableEq G]
    [Module.IsTorsionFree ℤ G] (F : Finset G) (m : ℕ) :
    ∃ φ : AddSubgroup.closure (F : Set G) →+ ℤ,
      Set.InjOn (fun x : AddSubgroup.closure (F : Set G) => φ x)
        {x : AddSubgroup.closure (F : Set G) | ∃ k ∈ Finset.Icc 1 m, x.1 ∈ kFoldSumset F k} := by
  let H := AddSubgroup.closure (F : Set G)
  haveI : Module.Finite ℤ H := by
    rw [Module.finite_def]
    refine ⟨F.attach.image (fun x => ⟨x.1, AddSubgroup.subset_closure (Finset.mem_coe.mpr x.2)⟩), ?_⟩
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ _
    induction hx using AddSubgroup.closure_induction with
    | mem y hy =>
      apply Submodule.subset_span
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_attach, true_and,
        Subtype.exists]
      exact ⟨y, Finset.mem_coe.mp hy, rfl⟩
    | zero => exact Submodule.zero_mem _
    | add y z _ _ ihy ihz => exact Submodule.add_mem _ (ihy trivial) (ihz trivial)
    | neg y _ ihy => exact Submodule.neg_mem _ (ihy trivial)
  have : Module.IsTorsionFree ℤ H := by
    constructor
    intro a ha x y hxy
    apply Subtype.ext
    have hG : a • x.1 = a • y.1 := congrArg Subtype.val hxy
    exact Module.IsTorsionFree.isSMulRegular ha hG
  haveI : Module.Free ℤ H := Module.free_of_finite_type_torsion_free'
  let b := Module.Free.chooseBasis ℤ H
  let ι : H ≃ₗ[ℤ] (Module.Free.ChooseBasisIndex ℤ H → ℤ) := b.equivFun
  haveI : Fintype (Module.Free.ChooseBasisIndex ℤ H) := Module.Free.ChooseBasisIndex.fintype ℤ H
  let eIdx : Module.Free.ChooseBasisIndex ℤ H ≃ Fin (Fintype.card (Module.Free.ChooseBasisIndex ℤ H)) :=
    Fintype.equivFin _
  let d := Fintype.card (Module.Free.ChooseBasisIndex ℤ H)
  let coord : H →ₗ[ℤ] (Fin d → ℤ) :=
    (LinearEquiv.funCongrLeft ℤ ℤ eIdx.symm).toLinearMap.comp ι.toLinearMap
  have hcoord_inj : Function.Injective coord := by
    exact (LinearEquiv.funCongrLeft ℤ ℤ eIdx.symm).injective.comp ι.injective
  -- Collect the union `S = ⋃_{k=1}^m kF` as a `Finset H`
  let S_G : Finset G := (Finset.Icc 1 m).biUnion (kFoldSumset F)
  have hS_mem : ∀ z ∈ S_G, z ∈ H := by
    intro z hz
    simp only [S_G, Finset.mem_biUnion] at hz
    rcases hz with ⟨k, _, hzk⟩
    exact mem_kFoldSumset_closure F k z hzk
  let S : Finset H := S_G.attach.image fun z => ⟨z.1, hS_mem z.1 z.2⟩
  let B : ℕ := S.sup fun z => Finset.univ.sup fun j : Fin d => (coord z j).natAbs
  let M : ℤ := 2 * (B : ℤ) + 1
  have hM : 1 ≤ M := by omega
  let φ : H →+ ℤ :=
    { toFun := fun x => ∑ j : Fin d, coord x j * M ^ (j : ℕ)
      map_zero' := by simp
      map_add' := fun x y => by
        simp only [map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib] }
  refine ⟨φ, ?_⟩
  intro z hz w hw hφ
  have hzS : z ∈ S := by
    rcases hz with ⟨k, hk, hzk⟩
    have hzG : z.1 ∈ S_G := Finset.mem_biUnion.mpr ⟨k, hk, hzk⟩
    simp only [S, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    exact ⟨z.1, hzG, Subtype.ext rfl⟩
  have hwS : w ∈ S := by
    rcases hw with ⟨k, hk, hwk⟩
    have hwG : w.1 ∈ S_G := Finset.mem_biUnion.mpr ⟨k, hk, hwk⟩
    simp only [S, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    exact ⟨w.1, hwG, Subtype.ext rfl⟩
  have hbound : ∀ j : Fin d, |coord (z - w) j| < M := by
    intro j
    have hzB : (coord z j).natAbs ≤ B :=
      le_trans (Finset.le_sup (f := fun j : Fin d => (coord z j).natAbs) (Finset.mem_univ j))
        (Finset.le_sup (f := fun z => Finset.univ.sup fun j : Fin d => (coord z j).natAbs) hzS)
    have hwB : (coord w j).natAbs ≤ B :=
      le_trans (Finset.le_sup (f := fun j : Fin d => (coord w j).natAbs) (Finset.mem_univ j))
        (Finset.le_sup (f := fun z => Finset.univ.sup fun j : Fin d => (coord z j).natAbs) hwS)
    have hzI : |coord z j| ≤ B := by
      rw [← Int.natCast_natAbs]; exact_mod_cast hzB
    have hwI : |coord w j| ≤ B := by
      rw [← Int.natCast_natAbs]; exact_mod_cast hwB
    rw [map_sub, Pi.sub_apply]
    have htri : |coord z j - coord w j| ≤ |coord z j| + |coord w j| := abs_sub _ _
    omega
  have hsum : ∑ j : Fin d, coord (z - w) j * M ^ (j : ℕ) = 0 := by
    change φ (z - w) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr hφ
  have hu0 := radix_zero_of_sum_eq_zero hM (fun j => coord (z - w) j) hbound hsum
  have hcoord0 : coord (z - w) = 0 := funext hu0
  have hzw0 : z - w = 0 := hcoord_inj (by rw [hcoord0, map_zero])
  exact sub_eq_zero.mp hzw0

/-- Extend a homomorphism `φ : AddSubgroup.closure F →+ ℤ` to a total map `G → ℤ`
    (sending elements outside the subgroup to `0`) that preserves entropies of all sums
    of up to `m` independent `F`-valued PMFs. -/
theorem freeAbelian_projection_preserves_entropy {G : Type*} [AddCommGroup G] [DecidableEq G]
    [Module.IsTorsionFree ℤ G] (F : Finset G) (m : ℕ) :
    ∃ ψ : G → ℤ,
      (∀ x y, x ∈ AddSubgroup.closure (F : Set G) → y ∈ AddSubgroup.closure (F : Set G) →
        ψ (x + y) = ψ x + ψ y) ∧
      Set.InjOn ψ {x : G | ∃ k ∈ Finset.Icc 1 m, x ∈ kFoldSumset F k} ∧
      ∀ (k : ℕ), 1 ≤ k → k ≤ m → ∀ (P : GroupPMF G),
        P.support ⊆ (kFoldSumset F k : Set G) →
        (P.map ψ).entropy = P.entropy := by
  classical
  obtain ⟨φ, hinj⟩ := freeAbelian_injective_hom F m
  let H := AddSubgroup.closure (F : Set G)
  let ψ : G → ℤ := fun x => if hx : x ∈ H then φ ⟨x, hx⟩ else 0
  refine ⟨ψ, ?_, ?_, ?_⟩
  · intro x y hx hy
    change x ∈ H at hx
    change y ∈ H at hy
    have hxy : x + y ∈ H := AddSubgroup.add_mem H hx hy
    simp only [ψ, hx, hy, hxy, dite_true]
    exact φ.map_add ⟨x, hx⟩ ⟨y, hy⟩
  · intro x hx y hy hxy
    rcases hx with ⟨kx, hkx, hxmem⟩
    rcases hy with ⟨ky, hky, hymem⟩
    have hxH : x ∈ H := mem_kFoldSumset_closure F kx x hxmem
    have hyH : y ∈ H := mem_kFoldSumset_closure F ky y hymem
    simp only [ψ, hxH, hyH, dite_true] at hxy
    have heq := hinj ⟨kx, hkx, hxmem⟩ ⟨ky, hky, hymem⟩ hxy
    exact congrArg Subtype.val heq
  · intro k hk1 hkm P hsupp
    apply entropy_map_of_injOn
    intro x hx y hy hxy
    have hxmem : x ∈ kFoldSumset F k := hsupp hx
    have hymem : y ∈ kFoldSumset F k := hsupp hy
    have hxH : x ∈ H := mem_kFoldSumset_closure F k x hxmem
    have hyH : y ∈ H := mem_kFoldSumset_closure F k y hymem
    simp only [ψ, hxH, hyH, dite_true] at hxy
    have heq := hinj ⟨k, Finset.mem_Icc.mpr ⟨hk1, hkm⟩, hxmem⟩
      ⟨k, Finset.mem_Icc.mpr ⟨hk1, hkm⟩, hymem⟩ hxy
    exact congrArg Subtype.val heq

end PartA

section PartB

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Condition a `GroupPMF` on a finite set `E` of positive mass. -/
noncomputable def condPMF (P : GroupPMF G) (E : Finset G) (hpos : 0 < ∑ x ∈ E, P.pmf x) :
    GroupPMF G where
  pmf x := if x ∈ E then P.pmf x / (∑ y ∈ E, P.pmf y) else 0
  nonneg x := by
    split_ifs
    · exact div_nonneg (P.nonneg x) hpos.le
    · exact le_rfl
  summable := summable_of_ne_finset_zero (s := E) fun x hx => by simp [hx]
  tsum_one := by
    rw [tsum_eq_sum (s := E) (fun x hx => by simp [hx])]
    have h1 : ∑ x ∈ E, (if x ∈ E then P.pmf x / ∑ y ∈ E, P.pmf y else 0) =
        ∑ x ∈ E, P.pmf x / ∑ y ∈ E, P.pmf y :=
      Finset.sum_congr rfl fun x hx => by simp [hx]
    rw [h1, ← Finset.sum_div, div_self hpos.ne']

/-- Convolution of a finite list/family `Y : Fin m → GroupPMF G`. -/
noncomputable def convFin : ∀ {m : ℕ}, (Fin m → GroupPMF G) → GroupPMF G
  | 0, _ => dirac 0
  | _ + 1, Y => (convFin (fun i => Y i.castSucc)).conv (Y (Fin.last _))

lemma hasFiniteEntropy_convFin : ∀ {m : ℕ} (Y : Fin m → GroupPMF G),
    (∀ i, (Y i).HasFiniteEntropy) → (convFin Y).HasFiniteEntropy
  | 0, _, _ => hasFiniteEntropy_convPow (dirac 0) (by
      apply hasFiniteEntropy_of_finite_support
      refine (Set.finite_singleton (0 : G)).subset fun x hx => ?_
      change 0 < (if x = 0 then (1 : ℝ) else 0) at hx
      by_contra hne
      have hne' : x ≠ 0 := by simpa using hne
      rw [ite_eq_right_iff.mpr (fun h => absurd h hne')] at hx
      exact lt_irrefl 0 hx) 0
  | _ + 1, Y, hY =>
    hasFiniteEntropy_conv _ _ (hasFiniteEntropy_convFin _ fun i => hY i.castSucc) (hY (Fin.last _))

/-- Pointwise bound: `(convFin Y_N).pmf z ≤ p_N⁻¹ * (convFin Y).pmf z` where
    `p_N = ∏ i, ∑ x ∈ E i, (Y i).pmf x`. -/
private lemma convFin_condPMF_le : ∀ {m : ℕ} (Y : Fin m → GroupPMF G)
    (E : Fin m → Finset G) (hpos : ∀ i, 0 < ∑ x ∈ E i, (Y i).pmf x) (z : G),
    (convFin (fun i => condPMF (Y i) (E i) (hpos i))).pmf z ≤
      (∏ i : Fin m, ∑ x ∈ E i, (Y i).pmf x)⁻¹ * (convFin Y).pmf z
  | 0, _, _, _, z => by simp [convFin]
  | m + 1, Y, E, hpos, z => by
    simp only [convFin]
    rw [conv_pmf_eq, conv_pmf_eq, Fin.prod_univ_castSucc, mul_inv, ← tsum_mul_left]
    have hsummL : Summable (fun x : G =>
        (convFin fun i : Fin m => condPMF (Y i.castSucc) (E i.castSucc) (hpos i.castSucc)).pmf x *
          (condPMF (Y (Fin.last m)) (E (Fin.last m)) (hpos (Fin.last m))).pmf (z - x)) :=
      Summable.of_nonneg_of_le (fun x => mul_nonneg (GroupPMF.nonneg _ _) (GroupPMF.nonneg _ _))
        (fun x => mul_le_of_le_one_right (GroupPMF.nonneg _ _) (GroupPMF.le_one _ _))
        (GroupPMF.summable _)
    have hsummR : Summable (fun x : G =>
        (∏ i : Fin m, ∑ y ∈ E i.castSucc, (Y i.castSucc).pmf y)⁻¹ *
          (∑ y ∈ E (Fin.last m), (Y (Fin.last m)).pmf y)⁻¹ *
          ((convFin fun i : Fin m => Y i.castSucc).pmf x * (Y (Fin.last m)).pmf (z - x))) :=
      (Summable.of_nonneg_of_le (fun x => mul_nonneg (GroupPMF.nonneg _ _) (GroupPMF.nonneg _ _))
        (fun x => mul_le_of_le_one_right (GroupPMF.nonneg _ _) (GroupPMF.le_one _ _))
        (GroupPMF.summable _)).mul_left _
    refine hsummL.tsum_le_tsum (fun x => ?_) hsummR
    have hih := convFin_condPMF_le (fun i : Fin m => Y i.castSucc)
      (fun i : Fin m => E i.castSucc) (fun i => hpos i.castSucc) x
    have hlast : (condPMF (Y (Fin.last m)) (E (Fin.last m)) (hpos (Fin.last m))).pmf (z - x) ≤
        (∑ y ∈ E (Fin.last m), (Y (Fin.last m)).pmf y)⁻¹ * (Y (Fin.last m)).pmf (z - x) := by
      dsimp only [condPMF]
      split_ifs
      · rw [div_eq_inv_mul]
      · exact mul_nonneg (inv_nonneg.mpr (hpos _).le) ((Y _).nonneg _)
    have hmul := mul_le_mul hih hlast (GroupPMF.nonneg _ _)
      (mul_nonneg (inv_nonneg.mpr (Finset.prod_nonneg fun i _ => (hpos i.castSucc).le))
        (GroupPMF.nonneg _ _))
    linarith

private lemma tendsto_finset_prod_one {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℕ → ℝ) (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 1)) :
    Tendsto (fun N => ∏ i ∈ s, f i N) atTop (𝓝 1) := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hmul := h1.mul h2
    rw [mul_one] at hmul
    refine hmul.congr fun N => ?_
    rw [Finset.prod_insert ha]

/-- Convergence of the normalizing constant `∑_{x ∈ E_N} P(x) → 1`. -/
private lemma tendsto_sum_cond_one (P : GroupPMF G) (E : ℕ → Finset G)
    (hmono : ∀ N, E N ⊆ E (N + 1))
    (hcover : ∀ x, x ∈ P.support → ∃ N, x ∈ E N) :
    Tendsto (fun N => ∑ x ∈ E N, P.pmf x) atTop (𝓝 1) := by
  rw [← P.tsum_one]
  have hrew : ∀ N, ∑ x ∈ E N, P.pmf x = ∑' x : G, if x ∈ E N then P.pmf x else 0 := by
    intro N
    rw [tsum_eq_sum (s := E N) (fun x hx => by simp [hx])]
    exact Finset.sum_congr rfl fun x hx => by simp [hx]
  simp_rw [hrew]
  refine tendsto_tsum_of_dominated_convergence P.summable (fun x => ?_)
    (Eventually.of_forall fun N x => ?_)
  · by_cases hx : x ∈ P.support
    · obtain ⟨N₀, hN₀⟩ := hcover x hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N₀] with N hN
      have hsub : E N₀ ⊆ E N := monotone_nat_of_le_succ hmono hN
      simp [hsub hN₀]
    · have hx0 : P.pmf x = 0 := P.pmf_eq_zero_of_not_mem_support hx
      simp [hx0]
  · rw [Real.norm_eq_abs]
    split_ifs
    · rw [abs_of_nonneg (P.nonneg x)]
    · simp [P.nonneg x]

/-- Pointwise convergence of `convFin` of conditioned PMFs. -/
private lemma tendsto_convFin_condPMF_pmf : ∀ {m : ℕ} (Y : Fin m → GroupPMF G)
    (E : Fin m → ℕ → Finset G)
    (hmono : ∀ i N, E i N ⊆ E i (N + 1))
    (hcover : ∀ i x, x ∈ (Y i).support → ∃ N, x ∈ E i N)
    (hpos : ∀ i N, 0 < ∑ x ∈ E i N, (Y i).pmf x) (z : G),
    Tendsto (fun N => (convFin (fun i => condPMF (Y i) (E i N) (hpos i N))).pmf z)
      atTop (𝓝 ((convFin Y).pmf z))
  | 0, _, _, _, _, _, z => by simp [convFin]
  | m + 1, Y, E, hmono, hcover, hpos, z => by
    simp only [convFin]
    simp_rw [conv_pmf_eq]
    -- Eventually `p_N ≥ 1/2` for each coordinate, so `condPMF ≤ 2 * Y`
    have hp_tend : ∀ i : Fin (m + 1),
        Tendsto (fun N => ∑ x ∈ E i N, (Y i).pmf x) atTop (𝓝 1) :=
      fun i => tendsto_sum_cond_one (Y i) (E i) (hmono i) (hcover i)
    have hprod_tend : Tendsto (fun N => ∏ i : Fin m, ∑ x ∈ E i.castSucc N, (Y i.castSucc).pmf x)
        atTop (𝓝 1) :=
      tendsto_finset_prod_one Finset.univ _ fun i _ => hp_tend i.castSucc
    have hev1 : ∀ᶠ N in atTop, (1 / 2 : ℝ) ≤ ∏ i : Fin m, ∑ x ∈ E i.castSucc N, (Y i.castSucc).pmf x :=
      hprod_tend.eventually (Ici_mem_nhds (by norm_num))
    have hev2 : ∀ᶠ N in atTop, (1 / 2 : ℝ) ≤ ∑ x ∈ E (Fin.last m) N, (Y (Fin.last m)).pmf x :=
      (hp_tend (Fin.last m)).eventually (Ici_mem_nhds (by norm_num))
    obtain ⟨N₀, hN₀⟩ := (hev1.and hev2).exists_forall_of_atTop
    -- Apply dominated convergence after shifting by `N₀`
    rw [← tendsto_add_atTop_iff_nat N₀]
    have hdom_summ : Summable (fun x : G => 4 * ((convFin fun i : Fin m => Y i.castSucc).pmf x *
        (Y (Fin.last m)).pmf (z - x))) :=
      (Summable.of_nonneg_of_le (fun x => mul_nonneg (GroupPMF.nonneg _ _) (GroupPMF.nonneg _ _))
        (fun x => mul_le_of_le_one_right (GroupPMF.nonneg _ _) (GroupPMF.le_one _ _))
        (GroupPMF.summable _)).mul_left 4
    refine tendsto_tsum_of_dominated_convergence hdom_summ (fun x => ?_)
      (Eventually.of_forall fun k x => ?_)
    · have hih := tendsto_convFin_condPMF_pmf (fun i : Fin m => Y i.castSucc)
        (fun i => E i.castSucc) (fun i => hmono i.castSucc) (fun i => hcover i.castSucc)
        (fun i => hpos i.castSucc) x
      have hlast : Tendsto (fun N => (condPMF (Y (Fin.last m)) (E (Fin.last m) N)
          (hpos (Fin.last m) N)).pmf (z - x)) atTop (𝓝 ((Y (Fin.last m)).pmf (z - x))) := by
        by_cases hx : z - x ∈ (Y (Fin.last m)).support
        · obtain ⟨N₁, hN₁⟩ := hcover (Fin.last m) (z - x) hx
          have h1 : Tendsto (fun N => (Y (Fin.last m)).pmf (z - x) /
              ∑ y ∈ E (Fin.last m) N, (Y (Fin.last m)).pmf y) atTop
              (𝓝 ((Y (Fin.last m)).pmf (z - x) / 1)) :=
            tendsto_const_nhds.div (hp_tend (Fin.last m)) one_ne_zero
          rw [div_one] at h1
          refine h1.congr' ?_
          filter_upwards [eventually_ge_atTop N₁] with N hN
          have hsub : E (Fin.last m) N₁ ⊆ E (Fin.last m) N :=
            monotone_nat_of_le_succ (hmono (Fin.last m)) hN
          simp [condPMF, hsub hN₁]
        · have hx0 : (Y (Fin.last m)).pmf (z - x) = 0 :=
            (Y (Fin.last m)).pmf_eq_zero_of_not_mem_support hx
          simp [condPMF, hx0]
      exact (hih.mul hlast).comp (tendsto_add_atTop_nat N₀)
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (GroupPMF.nonneg _ _) (GroupPMF.nonneg _ _))]
      have h1 := convFin_condPMF_le (fun i : Fin m => Y i.castSucc)
        (fun i => E i.castSucc (k + N₀)) (fun i => hpos i.castSucc (k + N₀)) x
      have h2 : (condPMF (Y (Fin.last m)) (E (Fin.last m) (k + N₀))
          (hpos (Fin.last m) (k + N₀))).pmf (z - x) ≤
          (∑ y ∈ E (Fin.last m) (k + N₀), (Y (Fin.last m)).pmf y)⁻¹ * (Y (Fin.last m)).pmf (z - x) := by
        dsimp only [condPMF]; split_ifs
        · rw [div_eq_inv_mul]
        · exact mul_nonneg (inv_nonneg.mpr (hpos _ _).le) ((Y _).nonneg _)
      have ⟨hp1, hp2⟩ := hN₀ (k + N₀) (Nat.le_add_left N₀ k)
      have hinv1 : (∏ i : Fin m, ∑ y ∈ E i.castSucc (k + N₀), (Y i.castSucc).pmf y)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      have hinv2 : (∑ y ∈ E (Fin.last m) (k + N₀), (Y (Fin.last m)).pmf y)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      have h1' : (convFin fun i : Fin m => condPMF (Y i.castSucc) (E i.castSucc (k + N₀))
          (hpos i.castSucc (k + N₀))).pmf x ≤ 2 * (convFin fun i : Fin m => Y i.castSucc).pmf x :=
        le_trans h1 (mul_le_mul_of_nonneg_right hinv1 (GroupPMF.nonneg _ _))
      have h2' : (condPMF (Y (Fin.last m)) (E (Fin.last m) (k + N₀))
          (hpos (Fin.last m) (k + N₀))).pmf (z - x) ≤ 2 * (Y (Fin.last m)).pmf (z - x) :=
        le_trans h2 (mul_le_mul_of_nonneg_right hinv2 ((Y _).nonneg _))
      have hmul := mul_le_mul h1' h2' (GroupPMF.nonneg _ _)
        (mul_nonneg (by norm_num) (GroupPMF.nonneg _ _))
      linarith

/-- Monotonicity of `entTerm u = -u log u` on `[0, exp (-1)]`. -/
private lemma entTerm_mono_on_Icc {u v : ℝ} (hu0 : 0 ≤ u) (huv : u ≤ v)
    (hv : v ≤ Real.exp (-1)) : entTerm u ≤ entTerm v := by
  rw [entTerm_eq_negMulLog hu0, entTerm_eq_negMulLog (le_trans hu0 huv)]
  by_cases hu : u = 0
  · subst hu; simp only [Real.negMulLog_zero]
    rw [← entTerm_eq_negMulLog (le_trans hu0 huv)]
    exact entTerm_nonneg (le_trans hu0 huv) (le_trans hv (by
      have : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      exact this))
  · have hupos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu)
    have hderiv : ∀ x ∈ Set.Ioo u v, 0 ≤ -(Real.log x + 1) := by
      intro x hx
      have hlog : Real.log x ≤ -1 := by
        have hle : x ≤ Real.exp (-1) := le_trans hx.2.le hv
        have := Real.log_le_log (lt_trans hupos hx.1) hle
        rwa [Real.log_exp] at this
      linarith
    have hcont : ContinuousOn Real.negMulLog (Set.Icc u v) :=
      Real.continuous_negMulLog.continuousOn
    have hdiff : ∀ x ∈ Set.Ioo u v, HasDerivAt Real.negMulLog (-(Real.log x + 1)) x := by
      intro x hx
      have hxne : x ≠ 0 := (lt_trans hupos hx.1).ne'
      have h1 : HasDerivAt (fun t => -t * Real.log t) ((-1) * Real.log x + (-x) * x⁻¹) x :=
        (hasDerivAt_id x).neg.mul (Real.hasDerivAt_log hxne)
      convert h1 using 1
      · funext t; unfold Real.negMulLog; ring
      · field_simp [hxne]; ring
    exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc u v) hcont
      (fun x hx => (hdiff x (by simpa [interior_Icc] using hx)).hasDerivWithinAt)
      (fun x hx => hderiv x (by simpa [interior_Icc] using hx))
      ⟨le_rfl, huv⟩ ⟨huv, le_rfl⟩ huv

/-- `entTerm u ≤ 1` for all `u ∈ [0, 1]`. -/
private lemma entTerm_le_one {u : ℝ} : entTerm u ≤ 1 := by
  unfold entTerm
  split_ifs with h
  · norm_num
  · have hpos : 0 < u := lt_of_not_ge h
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
    have hEq : u * (u⁻¹ - 1) = 1 - u := by field_simp [hpos.ne']
    linarith

/-- **Lemma 1(b) (Countable-Support Truncation)**:
    For independent finite-entropy `G`-valued random variables `Y_1, ..., Y_m` and
    increasing finite sets `E_{i,N} ↑ supp(Y_i)` with `P(Y_i ∈ E_{i,N}) > 0`,
    as `N → ∞`:
    1. `H(Y_{1,N} + ⋯ + Y_{m,N}) → H(Y_1 + ⋯ + Y_m)`,
    2. `TV(Y_{1,N} + ⋯ + Y_{m,N}, Y_1 + ⋯ + Y_m) → 0`. -/
theorem countable_truncation_tendsto {m : ℕ} (Y : Fin m → GroupPMF G)
    (hY : ∀ i, (Y i).HasFiniteEntropy)
    (E : Fin m → ℕ → Finset G)
    (hmono : ∀ i N, E i N ⊆ E i (N + 1))
    (hcover : ∀ i x, x ∈ (Y i).support → ∃ N, x ∈ E i N)
    (hpos : ∀ i N, 0 < ∑ x ∈ E i N, (Y i).pmf x) :
    Tendsto (fun N => (convFin (fun i => condPMF (Y i) (E i N) (hpos i N))).entropy)
      atTop (𝓝 (convFin Y).entropy) ∧
    Tendsto (fun N => tvDist (convFin (fun i => condPMF (Y i) (E i N) (hpos i N))) (convFin Y))
      atTop (𝓝 0) := by
  let S := convFin Y
  let S_N : ℕ → GroupPMF G := fun N => convFin (fun i => condPMF (Y i) (E i N) (hpos i N))
  have hS_ent : S.HasFiniteEntropy := hasFiniteEntropy_convFin Y hY
  have hpt : ∀ z : G, Tendsto (fun N => (S_N N).pmf z) atTop (𝓝 (S.pmf z)) :=
    fun z => tendsto_convFin_condPMF_pmf Y E hmono hcover hpos z
  have hp_tend : Tendsto (fun N => ∏ i : Fin m, ∑ x ∈ E i N, (Y i).pmf x) atTop (𝓝 1) :=
    tendsto_finset_prod_one Finset.univ _ fun i _ =>
      tendsto_sum_cond_one (Y i) (E i) (hmono i) (hcover i)
  obtain ⟨N₀, hN₀⟩ := (hp_tend.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).exists_forall_of_atTop
  constructor
  · -- Part 1: Entropy convergence via dominated convergence
    rw [← tendsto_add_atTop_iff_nat N₀]
    unfold entropy
    -- Dominating function `g z := if S.pmf z > (2 * exp 1)⁻¹ then 1 else 2 * entTerm (S.pmf z)`
    let g : G → ℝ := fun z => if (2 * Real.exp 1)⁻¹ < S.pmf z then 1 else 2 * entTerm (S.pmf z)
    have hGhi_fin : {z : G | (2 * Real.exp 1)⁻¹ < S.pmf z}.Finite := by
      have hpos_c : (0 : ℝ) < (2 * Real.exp 1)⁻¹ := by positivity
      have hfin := S.summable.tendsto_cofinite_zero.eventually (Iio_mem_nhds hpos_c)
      rw [Filter.eventually_cofinite] at hfin
      exact hfin.subset fun z hz => not_lt.mpr (le_of_lt hz)
    have hg_summ : Summable g := by
      have h2 : Summable (fun z : G => 2 * entTerm (S.pmf z)) := hS_ent.mul_left 2
      have hdiff : Summable (fun z : G => g z - 2 * entTerm (S.pmf z)) := by
        refine summable_of_ne_finset_zero (s := hGhi_fin.toFinset) fun z hz => ?_
        have hnot : ¬ (2 * Real.exp 1)⁻¹ < S.pmf z := hGhi_fin.mem_toFinset.not.mp hz
        dsimp only [g]
        rw [ite_eq_right_iff.mpr (fun h => absurd h hnot), sub_self]
      simpa using hdiff.add h2
    refine tendsto_tsum_of_dominated_convergence hg_summ (fun z => ?_)
      (Eventually.of_forall fun k z => ?_)
    · have hcont : ContinuousOn entTerm (Set.Ici 0) := by
        refine Real.continuous_negMulLog.continuousOn.congr fun x hx => entTerm_eq_negMulLog hx
      have h0 : ContinuousWithinAt entTerm (Set.Ici 0) (S.pmf z) := hcont _ (S.nonneg z)
      have hmem : ∀ᶠ N in atTop, (S_N (N + N₀)).pmf z ∈ Set.Ici (0 : ℝ) :=
        Eventually.of_forall fun N => (S_N (N + N₀)).nonneg z
      exact h0.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((hpt z).comp (tendsto_add_atTop_nat N₀)) hmem)
    · rw [Real.norm_eq_abs, abs_of_nonneg (entTerm_nonneg ((S_N _).nonneg z) ((S_N _).le_one z))]
      dsimp only [g]
      split_ifs with hhi
      · exact entTerm_le_one
      · push Not at hhi
        have hp_ge : (1 / 2 : ℝ) ≤ ∏ i : Fin m, ∑ x ∈ E i (k + N₀), (Y i).pmf x :=
          hN₀ (k + N₀) (Nat.le_add_left N₀ k)
        have hp_le1 : (∏ i : Fin m, ∑ x ∈ E i (k + N₀), (Y i).pmf x) ≤ 1 := by
          have hle_each : ∀ i : Fin m,
              0 ≤ ∑ x ∈ E i (k + N₀), (Y i).pmf x ∧ ∑ x ∈ E i (k + N₀), (Y i).pmf x ≤ 1 := by
            intro i
            exact ⟨(hpos i (k + N₀)).le, by
              calc ∑ x ∈ E i (k + N₀), (Y i).pmf x ≤ ∑' x, (Y i).pmf x :=
                    (Y i).summable.sum_le_tsum _ (fun x _ => (Y i).nonneg x)
                _ = 1 := (Y i).tsum_one⟩
          clear hp_ge hhi
          induction (Finset.univ : Finset (Fin m)) using Finset.induction with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.prod_insert ha]
            have ha' := hle_each a
            have hs0 : 0 ≤ ∏ i ∈ s, ∑ x ∈ E i (k + N₀), (Y i).pmf x :=
              Finset.prod_nonneg fun i _ => (hle_each i).1
            exact mul_le_one₀ ha'.2 hs0 ih
        let c : ℝ := (∏ i : Fin m, ∑ x ∈ E i (k + N₀), (Y i).pmf x)⁻¹
        have hc1 : 1 ≤ c := (one_le_inv₀ (by linarith)).mpr hp_le1
        have hc2 : c ≤ 2 := by
          dsimp only [c]; rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
        have hle_cs : (S_N (k + N₀)).pmf z ≤ c * S.pmf z :=
          convFin_condPMF_le Y (fun i => E i (k + N₀)) (fun i => hpos i (k + N₀)) z
        have hcs_le : c * S.pmf z ≤ Real.exp (-1) := by
          calc c * S.pmf z ≤ 2 * (2 * Real.exp 1)⁻¹ :=
                mul_le_mul hc2 hhi (S.nonneg z) (by norm_num)
            _ = Real.exp (-1) := by
                rw [Real.exp_neg]; field_simp [Real.exp_ne_zero]
        have hmono_step : entTerm ((S_N (k + N₀)).pmf z) ≤ entTerm (c * S.pmf z) :=
          entTerm_mono_on_Icc ((S_N _).nonneg z) hle_cs hcs_le
        have hscale : entTerm (c * S.pmf z) ≤ 2 * entTerm (S.pmf z) := by
          by_cases hsz : S.pmf z ≤ 0
          · have hsz0 : S.pmf z = 0 := le_antisymm hsz (S.nonneg z)
            simp [hsz0, entTerm_zero]
          · have hszp : 0 < S.pmf z := lt_of_not_ge hsz
            have hcp : 0 < c := by linarith
            unfold entTerm
            rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr (mul_pos hcp hszp))),
                ite_eq_right_iff.mpr (fun h => absurd h hsz)]
            rw [Real.log_mul hcp.ne' hszp.ne']
            have hlogc : 0 ≤ Real.log c := Real.log_nonneg hc1
            have hlogs : Real.log (S.pmf z) ≤ 0 := Real.log_nonpos hszp.le (S.le_one z)
            have h1 : -(c * S.pmf z) * (Real.log c + Real.log (S.pmf z)) =
                c * (-S.pmf z * Real.log (S.pmf z)) - c * S.pmf z * Real.log c := by ring
            rw [h1]
            have h2 : 0 ≤ c * S.pmf z * Real.log c := mul_nonneg (mul_nonneg hcp.le hszp.le) hlogc
            have h3 : 0 ≤ -S.pmf z * Real.log (S.pmf z) := by nlinarith
            nlinarith
        exact le_trans hmono_step hscale
  · -- Part 2: Total variation convergence via Scheffé's lemma
    -- `TV(S_N, S) = ∑' z, max (S(z) - S_N(z)) 0`
    have htv_eq : ∀ N : ℕ, tvDist (S_N N) S = ∑' z : G, max (S.pmf z - (S_N N).pmf z) 0 := by
      intro N
      unfold tvDist
      have hpos_summ : Summable (fun z : G => max (S.pmf z - (S_N N).pmf z) 0) :=
        Summable.of_nonneg_of_le (fun _ => le_max_right _ _)
          (fun z => max_le (sub_le_self _ ((S_N N).nonneg z)) (S.nonneg z)) S.summable
      have hsub_summ : Summable (fun z : G => (S_N N).pmf z - S.pmf z) :=
        (S_N N).summable.sub S.summable
      have hsub_zero : ∑' z : G, ((S_N N).pmf z - S.pmf z) = 0 := by
        rw [(S_N N).summable.tsum_sub S.summable, (S_N N).tsum_one, S.tsum_one, sub_self]
      have habs_eq : ∀ z : G, |(S_N N).pmf z - S.pmf z| =
          ((S_N N).pmf z - S.pmf z) + 2 * max (S.pmf z - (S_N N).pmf z) 0 := by
        intro z
        rcases le_total ((S_N N).pmf z) (S.pmf z) with h | h
        · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]; ring
        · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]; ring
      simp_rw [habs_eq]
      rw [hsub_summ.tsum_add (hpos_summ.mul_left 2), hsub_zero, zero_add, tsum_mul_left]
      ring
    change Tendsto (fun N => tvDist (S_N N) S) atTop (𝓝 0)
    simp_rw [htv_eq]
    have hzero : (0 : ℝ) = ∑' _z : G, (0 : ℝ) := by rw [tsum_zero]
    conv_rhs => rw [hzero]
    refine tendsto_tsum_of_dominated_convergence S.summable (fun z => ?_)
      (Eventually.of_forall fun N z => ?_)
    · have h1 : Tendsto (fun N => S.pmf z - (S_N N).pmf z) atTop (𝓝 (S.pmf z - S.pmf z)) :=
        tendsto_const_nhds.sub (hpt z)
      rw [sub_self] at h1
      have h2 := h1.max (tendsto_const_nhds (x := (0 : ℝ)))
      rwa [max_self] at h2
    · rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (sub_le_self _ ((S_N N).nonneg z)) (S.nonneg z)

end PartB

end InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
