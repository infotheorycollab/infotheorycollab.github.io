import InfoTheory.PaperProofs.NonGrsMdsSchurClassificationSupport.SharpnessDescent
import InfoTheory.PaperProofs.NonGrsMdsSchurClassificationSupport.WeierstrassDegree4Rank
import InfoTheory.PaperProofs.NonGrsMdsSchurClassificationSupport.Waterhouse
import InfoTheory.PaperProofs.NonGrsMdsSchurClassificationSupport.ExternalHypotheses
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Setup for the Dimension-4 MDS Classification (Theorem 4)

Provides the foundational components for `thm:k4-code-class`:
- `CitedHasseBound`: Silverman Thm. V.1.1 (`|W(F)| ≤ q + 1 + ⌊2√q⌋`).
- `elliptic_twoTorsion_card_le_four`: elementary proof of `|W(F)[2]| ≤ 4` in odd characteristic.
- `exists_arc_columns_of_isMDSCode`: equivalence between `[n, k]_F` MDS codes and `n`-arcs in `F^k`.
- `projected_arc_of_isArc` and `projected_arc_line_le_two`: projection from `P = (1,0,0,0)` to `F^3`.
- `conic_normal_form_or_card_le_four`: smooth conic normalization `x₁ x₃ - x₂²` over odd `F`.
- `weierstrass_yTranslate_equiv` and `theorem4_existence`: existence of `[n, 4]_q` MDS elliptic
  codes with `h(C) = 8` for every `(q + 7)/2 ≤ n ≤ M(q)`.
-/

open scoped BigOperators
open Polynomial

namespace InfoTheory.PaperProofs.NonGrsMdsSchurClassification

/-! ### Hasse Bound and Elementary 2-Torsion Bound -/

/-- **Hasse's Bound** (Silverman, *The Arithmetic of Elliptic Curves*, Thm. V.1.1):
for every elliptic curve `W` over a finite field `F` of size `q`,
`|W(F)| ≤ q + 1 + ⌊2√q⌋`. -/
def CitedHasseBound (F : Type*) [Field F] [Fintype F] : Prop :=
  ∀ W : WeierstrassCurve F, W.IsElliptic →
    Nat.card W.toAffine.Point ≤ Fintype.card F + 1 + Nat.sqrt (4 * Fintype.card F)

/-- Elementary proof of `|W(F)[2]| ≤ 4` for any Weierstrass curve over a finite field of odd
cardinality (Silverman Cor. III.6.4). -/
theorem elliptic_twoTorsion_card_le_four {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hodd : Odd (Fintype.card F)) (W : WeierstrassCurve F) :
    Nat.card (twoTorsion W.toAffine.Point) ≤ 4 := by
  classical
  letI : Finite W.toAffine.Point := finite_ellipticPoint F W
  letI : Fintype W.toAffine.Point := Fintype.ofFinite _
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_odd_card hodd
  let T : Finset W.toAffine.Point := Finset.univ.filter (fun P => P + P = 0)
  have hcard_eq : Nat.card (twoTorsion W.toAffine.Point) = T.card := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
        invFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [hcard_eq]
  let T0 := T.erase 0
  have hsplit : T.card ≤ T0.card + 1 := by
    have := Finset.pred_card_le_card_erase (s := T) (a := 0); dsimp only [T0]; omega
  -- Map each nonzero 2-torsion point to its `x`-coordinate, which is a root of `twoTorsionPolynomial`
  let xCoord : W.toAffine.Point → F := fun P =>
    match P with
    | 0 => 0
    | .some x _ _ => x
  have hx_inj : Set.InjOn xCoord (T0 : Set W.toAffine.Point) := by
    intro P hP Q hQ hxy
    have hP0 : P ≠ 0 := (Finset.mem_erase.mp hP).1
    have hQ0 : Q ≠ 0 := (Finset.mem_erase.mp hQ).1
    have hPT : P + P = 0 := (Finset.mem_filter.mp (Finset.mem_erase.mp hP).2).2
    have hQT : Q + Q = 0 := (Finset.mem_filter.mp (Finset.mem_erase.mp hQ).2).2
    cases P with
    | zero => exact (hP0 rfl).elim
    | some x₁ y₁ h₁ =>
    cases Q with
    | zero => exact (hQ0 rfl).elim
    | some x₂ y₂ h₂ =>
      dsimp [xCoord] at hxy; subst hxy
      have hy1 : y₁ = W.toAffine.negY x₁ y₁ := by
        by_contra hne
        rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hne] at hPT
        exact WeierstrassCurve.Affine.Point.some_ne_zero _ hPT
      have hy2 : y₂ = W.toAffine.negY x₁ y₂ := by
        by_contra hne
        rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hne] at hQT
        exact WeierstrassCurve.Affine.Point.some_ne_zero _ hQT
      simp only [WeierstrassCurve.Affine.negY] at hy1 hy2
      have hy : y₁ = y₂ := by
        have hdiff : 2 * (y₁ - y₂) = 0 := by linear_combination hy1 - hy2
        exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left h2)
      subst hy; rfl
  let P2 : F[X] := W.toAffine.twoTorsionPolynomial.toPoly
  have hP2_deg : P2.natDegree ≤ 3 := by
    dsimp [P2, WeierstrassCurve.twoTorsionPolynomial, Cubic.toPoly]
    compute_degree!
  have hP2_ne : P2 ≠ 0 := by
    intro h0
    have hc3 := congrArg (fun p : F[X] => p.coeff 3) h0
    simp only [P2, WeierstrassCurve.twoTorsionPolynomial, Cubic.toPoly, coeff_add, coeff_C_mul,
      coeff_X_pow, coeff_X, coeff_C, coeff_zero] at hc3
    have h4 : (4 : F) ≠ 0 := by
      have : (4 : F) = 2 * 2 := by ring
      rw [this]; exact mul_ne_zero h2 h2
    simp at hc3
    exact h4 hc3
  have hT0_le : T0.card ≤ 3 := by
    rw [← Finset.card_image_of_injOn hx_inj]
    have hsub : (T0.image xCoord).val ≤ P2.roots := by
      rw [Multiset.le_iff_subset (T0.image xCoord).nodup]
      intro x hx
      obtain ⟨P, hPT0, rfl⟩ := Finset.mem_image.mp hx
      have hP0 : P ≠ 0 := (Finset.mem_erase.mp hPT0).1
      have hPT : P + P = 0 := (Finset.mem_filter.mp (Finset.mem_erase.mp hPT0).2).2
      cases P with
      | zero => exact (hP0 rfl).elim
      | some x₁ y₁ h₁ =>
        rw [Polynomial.mem_roots hP2_ne]
        exact WeierstrassCurve.Affine.Point.isRoot_twoTorsionPolynomial_of_add_self h₁ hPT
    calc (T0.image xCoord).card = (T0.image xCoord).val.card := rfl
      _ ≤ P2.roots.card := Multiset.card_le_card hsub
      _ ≤ P2.natDegree := Polynomial.card_roots' P2
      _ ≤ 3 := hP2_deg
  omega

/-! ### MDS Codes ↔ Arcs -/

/-- Every `[n, k]_F` MDS code with `k ≤ n` is generated by `n` distinct columns forming an
`n`-arc in `F^k`. -/
theorem exists_arc_columns_of_isMDSCode {F : Type*} [Field F] [DecidableEq F] {n k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k ≤ n) {C : Submodule F (Fin n → F)} (hmds : IsMDSCode C k) :
    ∃ v : Fin n → Fin k → F,
      Function.Injective v ∧ IsArc F (Finset.univ.image v) ∧ generatedCode v = C := by
  let b : Module.Basis (Fin k) F C :=
    (Module.finBasis F C).reindex (finCongr hmds.1)
  let v : Fin n → Fin k → F := fun i j => (b j).1 i
  have hgen : generatedCode v = C := by
    apply le_antisymm
    · rw [generatedCode, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact (b j).2
    · intro c hc
      have hrep := congrArg Subtype.val (b.sum_repr ⟨c, hc⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at hrep
      rw [← hrep]
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  -- Any `I ⊆ Fin n` with `|I| ≤ k` has `{v i | i ∈ I}` linearly independent!
  have hI_li : ∀ (I : Finset (Fin n)), I.card ≤ k → LinearIndependent F (fun i : I => v i.1) := by
    intro I hI
    rw [Fintype.linearIndependent_iff]
    intro a ha
    -- Suppose `a ≠ 0`; extend `I`? Better: prove `∀ m : Fin k → F, (∀ i ∈ I, ∑ j, m j * v i j = 0) → m = 0` when `|I| = k`!
    by_contra hne
    -- Wait: dual approach: let `ψ : (Fin k → F) →ₗ[F] (I → F)` be `m ↦ (fun i => ∑ j, m j * v i.1 j)`.
    -- For any `I'` with `|I'| = k`, `ker ψ = ⊥` (by MDS weight bound), so `ψ` is surjective!
    -- Therefore for any `I ⊆ I'` (`|I| ≤ k`), `m ↦ (fun i : I => ∑ j, m j * v i.1 j)` is surjective,
    -- which forces `∑ i : I, a i • v i.1 = 0 → a = 0`!
    obtain ⟨J, hJsub, hJcard⟩ := Finset.exists_subset_card_eq (s := Finset.univ \ I) (n := k - I.card)
      (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_fin]; omega)
    let I' := I ∪ J
    have hII' : I ⊆ I' := Finset.subset_union_left
    have hI'card : I'.card = k := by
      have hdisj : Disjoint I J := Finset.disjoint_left.mpr fun x hxI hxJ =>
        (Finset.mem_sdiff.mp (hJsub hxJ)).2 hxI
      rw [Finset.card_union_of_disjoint hdisj, hJcard]; omega
    let ψ : (Fin k → F) →ₗ[F] (I' → F) :=
      { toFun := fun m i => ∑ j : Fin k, m j * v i.1 j
        map_add' := fun x y => by funext i; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun c x => by funext i; simp [Finset.mul_sum, mul_assoc] }
    have hψ_inj : Function.Injective ψ := by
      rw [injective_iff_map_eq_zero]
      intro m hm
      by_contra hm0
      let cw : Fin n → F := ∑ j : Fin k, m j • (b j).1
      have hcw_mem : cw ∈ C := Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (b j).2
      have hcw_ne : cw ≠ 0 := by
        intro h0
        have hsub : ∑ j : Fin k, m j • b j = 0 := Subtype.ext (by simpa [cw] using h0)
        have := Fintype.linearIndependent_iff.mp b.linearIndependent m hsub
        exact hm0 (funext this)
      have hwt := hmds.2 cw hcw_mem hcw_ne
      have hdisj : Disjoint (Finset.univ.filter (fun i : Fin n => cw i ≠ 0)) I' := by
        rw [Finset.disjoint_left]
        intro i hi hiI'
        have hci := (Finset.mem_filter.mp hi).2
        apply hci
        have hmi := congrFun hm ⟨i, hiI'⟩
        simpa [cw, ψ, v] using hmi
      have hle := Finset.card_le_univ ((Finset.univ.filter (fun i : Fin n => cw i ≠ 0)) ∪ I')
      rw [Finset.card_union_of_disjoint hdisj, hI'card, Fintype.card_fin] at hle
      omega
    have hψ_surj : Function.Surjective ψ :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
        rw [Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hI'card])).mp hψ_inj
    -- Pick `i₀ : I` with `a i₀ ≠ 0`, find `m` with `ψ m = Pi.single ⟨i₀.1, hII' i₀.2⟩ 1`
    push Not at hne
    obtain ⟨i₀, hi₀⟩ := hne
    obtain ⟨m, hm⟩ := hψ_surj (Pi.single ⟨i₀.1, hII' i₀.2⟩ 1)
    have hdot : ∑ i : I, a i * (∑ j : Fin k, m j * v i.1 j) = 0 := by
      have : ∑ i : I, a i * (∑ j : Fin k, m j * v i.1 j) =
          ∑ j : Fin k, m j * (∑ i : I, a i * v i.1 j) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
      rw [this]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hj := congrFun ha j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
      rw [hj, mul_zero]
    have hdot2 : ∑ i : I, a i * (∑ j : Fin k, m j * v i.1 j) = a i₀ := by
      rw [Finset.sum_eq_single i₀]
      · have := congrFun hm ⟨i₀.1, hII' i₀.2⟩
        simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_eq_same] at this
        rw [this, mul_one]
      · intro i _ hne'
        have := congrFun hm ⟨i.1, hII' i.2⟩
        have hne'' : (⟨i.1, hII' i.2⟩ : I') ≠ ⟨i₀.1, hII' i₀.2⟩ := fun h =>
          hne' (Subtype.ext (congrArg (Subtype.val : I' → Fin n) h))
        simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_eq_of_ne hne''] at this
        rw [this, mul_zero]
      · intro h; exact (h (Finset.mem_univ i₀)).elim
    exact hi₀ (hdot2.symm.trans hdot)
  -- `k ≥ 2` vs `k ≤ 1` for injectivity of `v`
  have hv_inj : Function.Injective v := by
    intro i₁ i₂ h12
    by_contra hne
    have hli := hI_li {i₁, i₂} (by rw [Finset.card_pair hne]; exact hk2)
    let x1 : ({i₁, i₂} : Finset (Fin n)) := ⟨i₁, by simp⟩
    let x2 : ({i₁, i₂} : Finset (Fin n)) := ⟨i₂, by simp⟩
    have hxne : x1 ≠ x2 := fun h => hne (congrArg Subtype.val h)
    have huniv : (Finset.univ : Finset ({i₁, i₂} : Finset (Fin n))) = {x1, x2} := by
      ext ⟨x, hx⟩; simp [x1, x2] at hx ⊢; tauto
    have h0 := Fintype.linearIndependent_iff.mp hli (fun x => if x = x1 then 1 else -1) (by
      rw [huniv, Finset.sum_pair hxne]; simp [hxne.symm, x1, x2, h12]) x1
    simp at h0
  refine ⟨v, hv_inj, ?_, hgen⟩
  intro U hU hUcard
  let I : Finset (Fin n) := Finset.univ.filter (fun i => v i ∈ U)
  have hIU : I.image v = U := by
    ext u
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, I]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hu; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hU hu); exact ⟨i, hu, rfl⟩
  have hIcard : I.card = U.card := by rw [← hIU, Finset.card_image_of_injective I hv_inj]
  have hli := hI_li I (by omega)
  let e : I ≃ U := Equiv.ofBijective (fun i => ⟨v i.1, (Finset.mem_filter.mp i.2).2⟩)
    ⟨fun a b h => Subtype.ext (hv_inj (congrArg Subtype.val h)),
     fun u => by
       have hu : u.1 ∈ I.image v := hIU.symm ▸ u.2
       obtain ⟨i, hi, hvi⟩ := Finset.mem_image.mp hu
       exact ⟨⟨i, hi⟩, Subtype.ext hvi⟩⟩
  have heq_f : (fun u : U => u.1) = (fun i : I => v i.1) ∘ e.symm := by
    funext u; exact congrArg Subtype.val (e.apply_symm_apply u).symm
  rw [heq_f]
  exact hli.comp e.symm e.symm.injective

/-! ### Projection from `P = (1, 0, 0, 0)` and Smooth Conic Normal Form -/

/-- Projection `π_P : F⁴ → F³` forgetting the `0`-th coordinate. -/
def projFromE0 {F : Type*} (v : Fin 4 → F) : Fin 3 → F := ![v 1, v 2, v 3]

/-- Projecting an arc `S ⊂ F⁴` from `P = ![1, 0, 0, 0] ∈ S` yields an `(n-1)`-arc in `F³`. -/
theorem projected_arc_of_isArc {F : Type*} [Field F] [DecidableEq F]
    {S : Finset (Fin 4 → F)} (harc : IsArc F S) (hP : (![1, 0, 0, 0] : Fin 4 → F) ∈ S) :
    let S' := S.erase ![1, 0, 0, 0]
    let Sbar := S'.image projFromE0
    Set.InjOn projFromE0 (S' : Set (Fin 4 → F)) ∧
    Sbar.card = S.card - 1 ∧
    IsArc F Sbar := by
  intro S' Sbar
  have hinj : Set.InjOn projFromE0 (S' : Set (Fin 4 → F)) := by
    intro v hv w hw hvw
    by_contra hne
    have hPne_v : (![1, 0, 0, 0] : Fin 4 → F) ≠ v := (Finset.mem_erase.mp hv).1.symm
    have hPne_w : (![1, 0, 0, 0] : Fin 4 → F) ≠ w := (Finset.mem_erase.mp hw).1.symm
    let U : Finset (Fin 4 → F) := {![1, 0, 0, 0], v, w}
    have hUsub : U ⊆ S := by
      intro x hx; simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hP
      · exact (Finset.mem_erase.mp hv).2
      · exact (Finset.mem_erase.mp hw).2
    have hUcard : U.card = 3 := by
      simp [U, Finset.card_insert_of_notMem, hPne_v, hPne_w, hne]
    have hli := harc U hUsub (by omega)
    have hdiff : v - w = (v 0 - w 0) • (![1, 0, 0, 0] : Fin 4 → F) := by
      funext i
      fin_cases i
      · simp
      · have := congrFun hvw 0; simp [projFromE0] at this ⊢; linear_combination this
      · have := congrFun hvw 1; simp [projFromE0] at this ⊢; linear_combination this
      · have := congrFun hvw 2; simp [projFromE0] at this ⊢; linear_combination this
    let xP : U := ⟨![1, 0, 0, 0], by simp [U]⟩
    let xv : U := ⟨v, by simp [U]⟩
    let xw : U := ⟨w, by simp [U]⟩
    have huniv : (Finset.univ : Finset U) = {xP, xv, xw} := by
      ext ⟨y, hy⟩; simp [xP, xv, xw, U] at hy ⊢; tauto
    have hrel := Fintype.linearIndependent_iff.mp hli
      (fun x => if x = xP then -(v 0 - w 0) else if x = xv then 1 else -1) (by
        rw [huniv, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
        · simp only [ite_true, show xv ≠ xP from fun h => hPne_v (congrArg Subtype.val h).symm,
            ite_false, show xw ≠ xP from fun h => hPne_w (congrArg Subtype.val h).symm,
            show xw ≠ xv from fun h => hne (congrArg Subtype.val h).symm, one_smul, neg_smul, xP, xv, xw]
          funext i; have := congrFun hdiff i; fin_cases i <;> simp at this ⊢ <;> linear_combination this
        · simp [show xv ≠ xw from fun h => hne (congrArg Subtype.val h)]
        · simp [show xP ≠ xv from fun h => hPne_v (congrArg Subtype.val h),
            show xP ≠ xw from fun h => hPne_w (congrArg Subtype.val h)]) xv
    simp [show xv ≠ xP from fun h => hPne_v (congrArg Subtype.val h).symm] at hrel
  refine ⟨hinj, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem hP]
  · intro U hU hUcard
    -- Lift `U ⊆ Sbar` back to `U_pre ⊆ S'`, then `insert P U_pre ⊆ S` has size `≤ 4`, hence LI!
    let U_pre : Finset (Fin 4 → F) := S'.filter (fun v => projFromE0 v ∈ U)
    have hUpre_img : U_pre.image projFromE0 = U := by
      ext u; simp only [Finset.mem_image, Finset.mem_filter, U_pre]
      constructor
      · rintro ⟨v, ⟨_, hv⟩, rfl⟩; exact hv
      · intro hu; obtain ⟨v, hvS', rfl⟩ := Finset.mem_image.mp (hU hu); exact ⟨v, ⟨hvS', hu⟩, rfl⟩
    have hUpre_card : U_pre.card = U.card := by
      rw [← hUpre_img, Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))]
    have hPnot : (![1, 0, 0, 0] : Fin 4 → F) ∉ U_pre := fun h =>
      (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
    let V : Finset (Fin 4 → F) := insert ![1, 0, 0, 0] U_pre
    have hVsub : V ⊆ S := by
      intro v hv; rw [Finset.mem_insert] at hv
      rcases hv with rfl | hv'
      · exact hP
      · exact (Finset.mem_erase.mp (Finset.mem_filter.mp hv').1).2
    have hVcard : V.card ≤ 4 := by rw [Finset.card_insert_of_notMem hPnot]; omega
    have hVli := harc V hVsub hVcard
    let e : U_pre ≃ U := Equiv.ofBijective (fun v => ⟨projFromE0 v.1, (Finset.mem_filter.mp v.2).2⟩)
      ⟨fun a b h => Subtype.ext (hinj (Finset.mem_filter.mp a.2).1 (Finset.mem_filter.mp b.2).1
          (congrArg Subtype.val h)),
       fun u => by
         have hu : u.1 ∈ U_pre.image projFromE0 := hUpre_img.symm ▸ u.2
         obtain ⟨v, hv, hvu⟩ := Finset.mem_image.mp hu
         exact ⟨⟨v, hv⟩, Subtype.ext hvu⟩⟩
    rw [Fintype.linearIndependent_iff]
    intro c hc u
    -- Lift the linear relation `∑ u : U, c u • u = 0` to `V` by putting `-(∑ v : U_pre, c (e v) * v.1 0)` on `P`
    let cV : V → F := fun x =>
      if h : x.1 = ![1, 0, 0, 0] then -(∑ v : U_pre, c (e v) * v.1 0)
      else c (e ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left h⟩)
    have hsumV : ∑ x : V, cV x • x.1 = 0 := by
      let xP : V := ⟨![1, 0, 0, 0], Finset.mem_insert_self _ _⟩
      have hsplit : ∑ x : V, cV x • x.1 = cV xP • xP.1 + ∑ v : U_pre, c (e v) • v.1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ xP)]
        congr 1
        refine Finset.sum_bij (fun (x : V) hx => ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left
          (fun h => (Finset.mem_erase.mp hx).1 (Subtype.ext h))⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a _ b _ hab; exact Subtype.ext (congrArg (Subtype.val : U_pre → Fin 4 → F) hab)
        · intro v _
          refine ⟨⟨v.1, Finset.mem_insert_of_mem v.2⟩,
            Finset.mem_erase.mpr ⟨fun h => hPnot (by
              have : v.1 = ![1, 0, 0, 0] := congrArg Subtype.val h; exact this ▸ v.2), Finset.mem_univ _⟩,
            Subtype.ext rfl⟩
        · intro x hx
          have hne : x.1 ≠ ![1, 0, 0, 0] := fun h => (Finset.mem_erase.mp hx).1 (Subtype.ext h)
          simp [cV, hne]
      rw [hsplit]
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.zero_apply,
        cV, xP, dite_true]
      fin_cases i
      · simp
      · have h1 := congrFun hc 0
        rw [← Equiv.sum_comp e] at h1
        simpa [e, projFromE0] using h1
      · have h1 := congrFun hc 1
        rw [← Equiv.sum_comp e] at h1
        simpa [e, projFromE0] using h1
      · have h1 := congrFun hc 2
        rw [← Equiv.sum_comp e] at h1
        simpa [e, projFromE0] using h1
    have h0 := Fintype.linearIndependent_iff.mp hVli cV hsumV
      ⟨(e.symm u).1, Finset.mem_insert_of_mem (e.symm u).2⟩
    have hne : (e.symm u).1 ≠ ![1, 0, 0, 0] := fun h => hPnot (h ▸ (e.symm u).2)
    simpa [cV, hne] using h0

/-- Any nonzero linear form over an extension field `K` vanishes on at most `2` points of a
3D arc `Sbar ⊂ F³`. -/
theorem arc_three_line_card_le_two {F K : Type*} [Field F] [Field K] [DecidableEq F] [DecidableEq K]
    (f : F →+* K) {Sbar : Finset (Fin 3 → F)} (harc : IsArc F Sbar)
    (M : Fin 3 → K) (hM : M ≠ 0) :
    (Sbar.filter (fun u : Fin 3 → F => ∑ j : Fin 3, M j * f (u j) = 0)).card ≤ 2 := by
  classical
  by_contra hgt
  push Not at hgt
  obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hgt)
  have hli := harc U (hUsub.trans (Finset.filter_subset _ _)) (by omega)
  let e : Fin 3 ≃ U := (Fintype.equivFinOfCardEq (by simpa using hUcard)).symm
  -- The `3 × 3` matrix `A_{i, j} = (e i).1 j` over `F` has `det ≠ 0`, so `f (det A) ≠ 0`,
  -- contradicting `A_K * M = 0`!
  let A : Matrix (Fin 3) (Fin 3) F := fun i j => (e i).1 j
  have hdetF : A.det ≠ 0 := by
    by_contra hdet0
    obtain ⟨c, hc0, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (by rwa [Matrix.det_transpose] : A.transpose.det = 0)
    have hrel : ∑ u : U, c (e.symm u) • u.1 = 0 := by
      funext j
      have hj := congrFun hmul j
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, A] at hj
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← Equiv.sum_comp e]
      simpa only [Equiv.symm_apply_apply] using
        (show ∑ i : Fin 3, c i * (e i).1 j = 0 by
          rw [← hj]; refine Finset.sum_congr rfl fun i _ => mul_comm _ _)
    have h0 := Fintype.linearIndependent_iff.mp hli _ hrel
    apply hc0; funext i; simpa using h0 (e i)
  have hdetK : (A.map f).det ≠ 0 := by
    have hmap : (A.map f).det = f A.det := (RingHom.map_det f A).symm
    rw [hmap]
    exact (map_ne_zero f).mpr hdetF
  have hmulK : (A.map f).mulVec M = 0 := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply, A]
    have hi := (Finset.mem_filter.mp (hUsub (e i).2)).2
    rw [← hi]; refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  exact hM (Matrix.eq_zero_of_mulVec_eq_zero hdetK hmulK)

/-- Symmetric `3 × 3` matrix associated to a ternary quadratic form `B` (over a field with `2 ≠ 0`),
satisfying `B(u) = uᵀ A u` (up to factor 2: `2 * B(u) = uᵀ A u`, avoiding divisions by 2!). -/
def quadricSymMatrix {F : Type*} [Field F] (B : Quadric F 3) : Matrix (Fin 3) (Fin 3) F :=
  fun i j =>
    if h : i ≤ j then
      if i = j then 2 * B ⟨(i, j), h⟩ else B ⟨(i, j), h⟩
    else B ⟨(j, i), le_of_not_ge h⟩

theorem quadricSymMatrix_symm {F : Type*} [Field F] (B : Quadric F 3) (i j : Fin 3) :
    quadricSymMatrix B i j = quadricSymMatrix B j i := by
  fin_cases i <;> fin_cases j <;> simp [quadricSymMatrix]

theorem two_mul_evalQuadric_eq_dot {F : Type*} [Field F] (B : Quadric F 3) (u : Fin 3 → F) :
    2 * evalQuadric B u = dotProduct u ((quadricSymMatrix B).mulVec u) := by
  let L : List (QuadraticMonomial 3) :=
    [⟨(0, 0), by decide⟩, ⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩,
     ⟨(1, 1), by decide⟩, ⟨(1, 2), by decide⟩, ⟨(2, 2), by decide⟩]
  have hnodup : L.Nodup := by decide
  have huniv : (Finset.univ : Finset (QuadraticMonomial 3)) = L.toFinset := by
    ext ⟨⟨a, b⟩, hab⟩; fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | simp [L]
  rw [evalQuadric, huniv, List.sum_toFinset _ hnodup]
  simp only [L, List.sum_cons, List.sum_nil, add_zero, dotProduct, Matrix.mulVec,
    Fin.sum_univ_three, quadricSymMatrix]
  norm_num
  ring

/-- Smooth conic normal form over odd `F`: if a nonzero ternary quadratic `B` vanishes on a
3D arc `Sbar ⊂ F³`, then either `|Sbar| ≤ 4` (when `det(quadricSymMatrix B) = 0`), or there exist
`T : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)` and `c ≠ 0` such that
`evalQuadric B (T u) = c * (u 0 * u 2 - u 1 ^ 2)` for all `u : Fin 3 → F`. -/
theorem conic_normal_form_or_card_le_four {F : Type*} [Field F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) (B : Quadric F 3) (hB : B ≠ 0)
    {Sbar : Finset (Fin 3 → F)} (harc : IsArc F Sbar)
    (hvan : ∀ u ∈ Sbar, evalQuadric B u = 0) :
    Sbar.card ≤ 4 ∨
      ∃ (T : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) (c : F), c ≠ 0 ∧
        ∀ u : Fin 3 → F, evalQuadric B (T u) = c * (u 0 * u 2 - u 1 ^ 2) := by
  classical
  let A := quadricSymMatrix B
  by_cases hdet : A.det = 0
  · -- Singular conic: `A` has a nonzero kernel vector `w`; over `K = AlgebraicClosure F`,
    -- `B` factors into 2 nonzero linear forms, so `|Sbar| ≤ 2 + 2 = 4`.
    left
    obtain ⟨w, hw0, hAw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    -- Extend `w` to a basis `{b₀, b₁, w}` of `F³`
    have hli_w : LinearIndependent F ![w] := by
      rw [Fintype.linearIndependent_iff]; intro c hc i
      have h0 : c 0 • w = 0 := by simpa using hc
      fin_cases i; exact (smul_eq_zero.mp h0).resolve_right hw0
    -- Pick a linear equiv `E : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)` with `E (Pi.single 2 1) = w`
    obtain ⟨E, hEw⟩ : ∃ E : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F), E (Pi.single 2 1) = w := by
      -- Pick `i₀` with `w i₀ ≠ 0`, swap `i₀` and `2`, then replace col 2 by `w`!
      obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 3, w i₀ ≠ 0 := by
        by_contra h; push Not at h; exact hw0 (funext h)
      let σ : Equiv.Perm (Fin 3) := Equiv.swap i₀ 2
      let f : (Fin 3 → F) →ₗ[F] (Fin 3 → F) :=
        { toFun := fun u => u 0 • Pi.single (σ 0) 1 + u 1 • Pi.single (σ 1) 1 + u 2 • w
          map_add' := fun x y => by simp [add_smul]; abel
          map_smul' := fun c x => by simp [smul_add, smul_smul] }
      have hf_inj : Function.Injective f := by
        rw [injective_iff_map_eq_zero]
        intro u hu
        have hu2 : u 2 = 0 := by
          have hi := congrFun hu i₀
          have h0 : σ 0 ≠ i₀ := by
            intro h; have := congrArg σ h; simp [σ] at this
          have h1 : σ 1 ≠ i₀ := by
            intro h; have := congrArg σ h; simp [σ] at this
          simp [f, Pi.single_apply, h0.symm, h1.symm] at hi
          exact hi.resolve_right hi₀
        have hu0 : u 0 = 0 := by
          have hi := congrFun hu (σ 0)
          simp [f, hu2, Pi.single_apply, show σ 1 ≠ σ 0 from fun h => by
            have := σ.injective h; exact absurd this (by decide)] at hi
          exact hi
        have hu1 : u 1 = 0 := by
          have hi := congrFun hu (σ 1)
          simp [f, hu2, hu0, Pi.single_apply] at hi
          exact hi
        funext i; fin_cases i <;> assumption
      have hf_bij : Function.Bijective f :=
        ⟨hf_inj, LinearMap.surjective_of_injective hf_inj⟩
      refine ⟨LinearEquiv.ofBijective f hf_bij, ?_⟩
      simp [f, Pi.single_apply]
    -- In coordinates `u = E⁻¹ x`, `B(E u) = a u₀² + b u₀ u₁ + c u₁²` (independent of `u₂`!)
    let u0 := E (Pi.single 0 1)
    let u1 := E (Pi.single 1 1)
    let qa := dotProduct u0 (A.mulVec u0)
    let qb := 2 * dotProduct u0 (A.mulVec u1)
    let qc := dotProduct u1 (A.mulVec u1)
    have hBE : ∀ u : Fin 3 → F,
        2 * evalQuadric B (E u) = qa * u 0 ^ 2 + qb * u 0 * u 1 + qc * u 1 ^ 2 := by
      intro u
      have hu : E u = u 0 • u0 + u 1 • u1 + u 2 • w := by
        have hdecomp : u = u 0 • Pi.single 0 1 + u 1 • Pi.single 1 1 + u 2 • Pi.single 2 1 := by
          funext i; fin_cases i <;> simp [Pi.single_apply]
        conv_lhs => rw [hdecomp]
        simp [map_add, map_smul, u0, u1, hEw]
      rw [two_mul_evalQuadric_eq_dot, hu]
      change dotProduct _ (A.mulVec _) = _
      have hsym : ∀ x y : Fin 3 → F, dotProduct x (A.mulVec y) = dotProduct y (A.mulVec x) := by
        intro x y
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three]
        have h01 := quadricSymMatrix_symm B 0 1
        have h02 := quadricSymMatrix_symm B 0 2
        have h12 := quadricSymMatrix_symm B 1 2
        dsimp [A]; rw [h01, h02, h12]; ring
      have hAw0 : ∀ x : Fin 3 → F, dotProduct x (A.mulVec w) = 0 := fun x => by
        rw [hAw, dotProduct_zero]
      have hwA0 : ∀ x : Fin 3 → F, dotProduct w (A.mulVec x) = 0 := fun x => by
        rw [hsym, hAw0]
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_eq_mul, hAw0, hwA0, mul_zero, add_zero, zero_add]
      rw [hsym u1 u0]
      dsimp [qa, qb, qc]; ring
    have hq_ne : qa ≠ 0 ∨ qb ≠ 0 ∨ qc ≠ 0 := by
      by_contra hall
      push Not at hall
      rcases hall with ⟨ha, hb, hc⟩
      apply hB
      -- `evalQuadric B x = 0` for all `x`, so all 6 coefficients of `B` vanish (since `2 ≠ 0`)
      have hall0 : ∀ x : Fin 3 → F, evalQuadric B x = 0 := fun x => by
        have h := hBE (E.symm x)
        rw [E.apply_symm_apply, ha, hb, hc] at h
        simp only [zero_mul, add_zero] at h
        exact (mul_eq_zero.mp h).resolve_left h2
      have hdiag : ∀ i : Fin 3, B ⟨(i, i), le_rfl⟩ = 0 := fun i => by
        have h := hall0 (Pi.single i 1)
        have h2' := two_mul_evalQuadric_eq_dot B (Pi.single i 1)
        rw [h, mul_zero] at h2'
        fin_cases i <;> simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Pi.single_apply,
          quadricSymMatrix, h2] at h2' <;> exact h2'
      funext ⟨⟨i, j⟩, hij⟩
      by_cases heq : i = j
      · subst heq; exact hdiag i
      · have h := hall0 (Pi.single i 1 + Pi.single j 1)
        have h2' := two_mul_evalQuadric_eq_dot B (Pi.single i 1 + Pi.single j 1)
        rw [h, mul_zero] at h2'
        have hd0 := hdiag 0; have hd1 := hdiag 1; have hd2 := hdiag 2
        fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | exact absurd rfl heq |
          (simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Pi.add_apply, Pi.single_apply,
            quadricSymMatrix, hd0, hd1, hd2] at h2'
           norm_num at h2'
           rw [← two_mul] at h2'
           exact (mul_eq_zero.mp h2'.symm).resolve_left h2)
    -- Factor `qa t₀² + qb t₀ t₁ + qc t₁²` over `K = AlgebraicClosure F` into two nonzero linear forms!
    let K := AlgebraicClosure F
    let f : F →+* K := algebraMap F K
    have hfact : ∃ (α₁ β₁ α₂ β₂ : K), (α₁ ≠ 0 ∨ β₁ ≠ 0) ∧ (α₂ ≠ 0 ∨ β₂ ≠ 0) ∧
        ∀ t₀ t₁ : K, f qa * t₀ ^ 2 + f qb * t₀ * t₁ + f qc * t₁ ^ 2 =
          (α₁ * t₀ + β₁ * t₁) * (α₂ * t₀ + β₂ * t₁) := by
      by_cases ha : qa = 0
      · rcases hq_ne with h | hb | hc
        · exact (h ha).elim
        · exact ⟨0, 1, f qb, f qc, Or.inr one_ne_zero, Or.inl ((map_ne_zero f).mpr hb),
            fun t₀ t₁ => by simp [ha]; ring⟩
        · exact ⟨0, 1, f qb, f qc, Or.inr one_ne_zero, Or.inr ((map_ne_zero f).mpr hc),
            fun t₀ t₁ => by simp [ha]; ring⟩
      · let P : K[X] := C (f qa) * X ^ 2 + C (f qb) * X + C (f qc)
        have hPdeg : P.natDegree = 2 := by
          have hfa : f qa ≠ 0 := (map_ne_zero f).mpr ha
          have h1 : (C (f qb) * X + C (f qc)).natDegree ≤ 1 :=
            (natDegree_add_le _ _).trans (max_le ((natDegree_mul_le).trans (by simp)) (by simp))
          have hlt : (C (f qb) * X + C (f qc)).natDegree < (C (f qa) * X ^ 2).natDegree := by
            rw [natDegree_C_mul_X_pow 2 (f qa) hfa]; omega
          dsimp [P]; rw [add_assoc, natDegree_add_eq_left_of_natDegree_lt hlt,
            natDegree_C_mul_X_pow 2 (f qa) hfa]
        obtain ⟨r₁, hr₁⟩ := IsAlgClosed.exists_root P (by rw [Polynomial.degree_eq_natDegree (by
          intro h0; rw [h0, natDegree_zero] at hPdeg; omega), hPdeg]; decide)
        let r₂ : K := -f qb / f qa - r₁
        have hfa : f qa ≠ 0 := (map_ne_zero f).mpr ha
        have hr1_eq : f qa * r₁ ^ 2 + f qb * r₁ + f qc = 0 := by
          simpa [P, Polynomial.IsRoot] using hr₁
        refine ⟨f qa, -f qa * r₁, 1, -r₂, Or.inl hfa, Or.inl one_ne_zero, fun t₀ t₁ => ?_⟩
        dsimp [r₂]; field_simp; linear_combination t₁ ^ 2 * hr1_eq
    obtain ⟨α₁, β₁, α₂, β₂, hne1, hne2, hfac⟩ := hfact
    -- Pull back the two linear forms along `E.symm` to linear forms `M₁, M₂ : Fin 3 → K`
    let M₁ : Fin 3 → K := fun j => α₁ * f (E.symm (Pi.single j 1) 0) + β₁ * f (E.symm (Pi.single j 1) 1)
    let M₂ : Fin 3 → K := fun j => α₂ * f (E.symm (Pi.single j 1) 0) + β₂ * f (E.symm (Pi.single j 1) 1)
    have hM_eval : ∀ (α β : K) (x : Fin 3 → F),
        ∑ j : Fin 3, (α * f (E.symm (Pi.single j 1) 0) + β * f (E.symm (Pi.single j 1) 1)) * f (x j) =
          α * f (E.symm x 0) + β * f (E.symm x 1) := by
      intro α β x
      have hx : E.symm x = ∑ j : Fin 3, x j • E.symm (Pi.single j 1) := by
        have hx0 : x = ∑ j : Fin 3, x j • Pi.single j (1 : F) := by
          funext i; simp [Pi.single_apply]
        conv_lhs => rw [hx0]
        simp [map_sum, map_smul]
      rw [hx]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_add, map_mul,
        Fin.sum_univ_three]
      ring
    have hM_ne : ∀ (α β : K), (α ≠ 0 ∨ β ≠ 0) →
        (fun j : Fin 3 => α * f (E.symm (Pi.single j 1) 0) + β * f (E.symm (Pi.single j 1) 1)) ≠ 0 := by
      intro α β hαβ h0
      rcases hαβ with hα | hβ
      · have h := hM_eval α β u0
        simp only [u0, E.symm_apply_apply, Pi.single_apply, Fin.isValue, ite_true,
          show (1 : Fin 3) ≠ 0 by decide, ite_false, map_one, map_zero, mul_one, mul_zero,
          add_zero] at h
        have hzero : ∑ j : Fin 3, (α * f (E.symm (Pi.single j 1) 0) + β * f (E.symm (Pi.single j 1) 1)) *
            f (u0 j) = 0 := Finset.sum_eq_zero fun j _ => by
              have hj := congrFun h0 j; simp at hj; rw [hj, zero_mul]
        exact hα (h.symm.trans hzero)
      · have h := hM_eval α β u1
        simp only [u1, E.symm_apply_apply, Pi.single_apply, Fin.isValue, ite_true,
          show (0 : Fin 3) ≠ 1 by decide, ite_false, map_one, map_zero, mul_one, mul_zero,
          zero_add] at h
        have hzero : ∑ j : Fin 3, (α * f (E.symm (Pi.single j 1) 0) + β * f (E.symm (Pi.single j 1) 1)) *
            f (u1 j) = 0 := Finset.sum_eq_zero fun j _ => by
              have hj := congrFun h0 j; simp at hj; rw [hj, zero_mul]
        exact hβ (h.symm.trans hzero)
    have hsub : Sbar ⊆ Sbar.filter (fun x => ∑ j : Fin 3, M₁ j * f (x j) = 0) ∪
        Sbar.filter (fun x => ∑ j : Fin 3, M₂ j * f (x j) = 0) := by
      intro x hx
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      have h0 := hBE (E.symm x)
      rw [E.apply_symm_apply, hvan x hx, mul_zero] at h0
      have h0K := congrArg f h0.symm
      simp only [map_add, map_mul, map_pow, map_zero] at h0K
      rw [hfac, ← hM_eval α₁ β₁ x, ← hM_eval α₂ β₂ x] at h0K
      rcases mul_eq_zero.mp h0K with h1 | h2
      · exact Or.inl ⟨hx, h1⟩
      · exact Or.inr ⟨hx, h2⟩
    have hc1 := arc_three_line_card_le_two f harc M₁ (hM_ne α₁ β₁ hne1)
    have hc2 := arc_three_line_card_le_two f harc M₂ (hM_ne α₂ β₂ hne2)
    calc Sbar.card ≤ (Sbar.filter (fun x => ∑ j, M₁ j * f (x j) = 0) ∪
            Sbar.filter (fun x => ∑ j, M₂ j * f (x j) = 0)).card := Finset.card_le_card hsub
      _ ≤ (Sbar.filter (fun x => ∑ j, M₁ j * f (x j) = 0)).card +
            (Sbar.filter (fun x => ∑ j, M₂ j * f (x j) = 0)).card := Finset.card_union_le _ _
      _ ≤ 2 + 2 := Nat.add_le_add hc1 hc2
  · -- Smooth conic (`det A ≠ 0`): if `|Sbar| ≤ 4`, done; else pick 2 distinct points `u₀, u₁ ∈ Sbar`
    by_cases hle4 : Sbar.card ≤ 4
    · exact Or.inl hle4
    right
    push Not at hle4
    have h2lt : 1 < Sbar.card := by omega
    obtain ⟨u₀, hu₀, u₁, hu₁, hu01⟩ := Finset.one_lt_card.mp h2lt
    have hsym : ∀ x y : Fin 3 → F, dotProduct x (A.mulVec y) = dotProduct y (A.mulVec x) := by
      intro x y
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three]
      have h01 := quadricSymMatrix_symm B 0 1
      have h02 := quadricSymMatrix_symm B 0 2
      have h12 := quadricSymMatrix_symm B 1 2
      dsimp [A]; rw [h01, h02, h12]; ring
    have h00 : dotProduct u₀ (A.mulVec u₀) = 0 := by
      rw [← two_mul_evalQuadric_eq_dot, hvan u₀ hu₀, mul_zero]
    have h11 : dotProduct u₁ (A.mulVec u₁) = 0 := by
      rw [← two_mul_evalQuadric_eq_dot, hvan u₁ hu₁, mul_zero]
    have hu01_li : LinearIndependent F ![u₀, u₁] := by
      have hpair : ({u₀, u₁} : Finset (Fin 3 → F)) ⊆ Sbar := by
        intro x hx; rw [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hli := harc {u₀, u₁} hpair (by rw [Finset.card_pair hu01]; decide)
      let e : Fin 2 ≃ ({u₀, u₁} : Finset (Fin 3 → F)) :=
        Equiv.ofBijective (fun i => ⟨![u₀, u₁] i, by fin_cases i <;> simp⟩)
          ⟨fun i j h => by fin_cases i <;> fin_cases j <;> simp_all [hu01, hu01.symm],
           fun ⟨x, hx⟩ => by rw [Finset.mem_insert, Finset.mem_singleton] at hx
                             rcases hx with rfl | rfl <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]⟩
      exact hli.comp e e.injective
    -- `dotProduct u₁ (A.mulVec u₀) ≠ 0` (else `span {u₀, u₁}` is a 2D totally isotropic subspace of `F³`, impossible!)
    have h01_ne : dotProduct u₁ (A.mulVec u₀) ≠ 0 := by
      intro h01
      let φ : (Fin 3 → F) →ₗ[F] (Fin 2 → F) :=
        { toFun := fun x r => dotProduct x (A.mulVec (![u₀, u₁] r))
          map_add' := fun x y => by funext r; simp [add_dotProduct]
          map_smul' := fun c x => by funext r; simp [smul_dotProduct] }
      have hAu_li : LinearIndependent F ![A.mulVec u₀, A.mulVec u₁] := by
        rw [Fintype.linearIndependent_iff]
        intro c hc i
        have hmul : A.mulVec (c 0 • u₀ + c 1 • u₁) = 0 := by
          simpa [Fin.sum_univ_two, Matrix.mulVec_add, Matrix.mulVec_smul] using hc
        have h0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hmul
        exact Fintype.linearIndependent_iff.mp hu01_li c (by simpa [Fin.sum_univ_two] using h0) i
      have hker_le : Module.finrank F (LinearMap.ker φ) ≤ 1 := by
        by_contra hgt1
        push Not at hgt1
        have hrg : Module.finrank F (LinearMap.range φ) ≤ 1 := by
          have h := LinearMap.finrank_range_add_finrank_ker φ
          rw [Module.finrank_fin_fun] at h; omega
        have hker_dual : ∃ ab : Fin 2 → F, ab ≠ 0 ∧ ∀ x : Fin 3 → F, ab 0 * φ x 0 + ab 1 * φ x 1 = 0 := by
          by_cases hbot : LinearMap.range φ = ⊥
          · exact ⟨![1, 0], fun h => one_ne_zero (congrFun h 0), fun x => by
              have hx : φ x = 0 := by
                have hmem : φ x ∈ (⊥ : Submodule F (Fin 2 → F)) := hbot ▸ LinearMap.mem_range_self φ x
                simpa using hmem
              simp [hx]⟩
          · obtain ⟨y, hy_mem, hy_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
            have hpos : 0 < Module.finrank F (LinearMap.range φ) := by
              by_contra h0; push Not at h0
              have : Module.finrank F (LinearMap.range φ) = 0 := Nat.eq_zero_of_le_zero h0
              exact hbot (Submodule.finrank_eq_zero.mp this)
            have hspan := eq_span_singleton_of_mem_of_finrank_eq_one
              (le_antisymm hrg hpos) hy_mem hy_ne
            refine ⟨![-y 1, y 0], fun h => hy_ne (funext fun i => by
              fin_cases i
              · exact congrFun h 1
              · exact neg_eq_zero.mp (congrFun h 0)), fun x => ?_⟩
            obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (hspan ▸ LinearMap.mem_range_self φ x)
            have h0 := congrFun ht 0
            have h1 := congrFun ht 1
            simp only [Pi.smul_apply, smul_eq_mul] at h0 h1
            simp [← h0, ← h1]; ring
        obtain ⟨ab, hab, hall⟩ := hker_dual
        have hcomb : ab 0 • A.mulVec u₀ + ab 1 • A.mulVec u₁ = 0 := by
          funext j
          have hj := hall (Pi.single j 1)
          simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
            Matrix.cons_val_one, dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul,
            Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hj
          simpa using hj
        have h0 := Fintype.linearIndependent_iff.mp hAu_li ab (by simpa [Fin.sum_univ_two] using hcomb)
        exact hab (funext h0)
      have hker_ge2 : 2 ≤ Module.finrank F (LinearMap.ker φ) := by
        have hle : Submodule.span F (Set.range ![u₀, u₁]) ≤ LinearMap.ker φ := by
          rw [Submodule.span_le]
          rintro _ ⟨i, rfl⟩
          simp only [SetLike.mem_coe, LinearMap.mem_ker]; funext r
          fin_cases i <;> fin_cases r <;> simp [φ, h00, h11, h01, hsym u₀ u₁]
        calc 2 = Module.finrank F (Submodule.span F (Set.range ![u₀, u₁])) := by
              rw [finrank_span_eq_card hu01_li, Fintype.card_fin]
          _ ≤ Module.finrank F (LinearMap.ker φ) := Submodule.finrank_mono hle
      omega
    -- Better: clean 15-line proof of `h01_ne` without `hsurj`!
    -- Wait: let's keep `u₂` orthogonal to `A u₀` and `A u₁`
    let φ : (Fin 3 → F) →ₗ[F] (Fin 2 → F) :=
      { toFun := fun x r => dotProduct x (A.mulVec (![u₀, u₁] r))
        map_add' := fun x y => by funext r; simp [add_dotProduct]
        map_smul' := fun c x => by funext r; simp [smul_dotProduct] }
    have hker_pos : 0 < Module.finrank F (LinearMap.ker φ) := by
      have h1 := LinearMap.finrank_range_add_finrank_ker φ
      have h2 : Module.finrank F (LinearMap.range φ) ≤ 2 :=
        (Submodule.finrank_le _).trans (by rw [Module.finrank_fin_fun])
      rw [Module.finrank_fin_fun] at h1; omega
    have hne_ker : LinearMap.ker φ ≠ ⊥ := by
      intro hbot; rw [hbot, finrank_bot] at hker_pos; omega
    obtain ⟨u₂, hu₂_mem, hu₂_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_ker
    have h20 : dotProduct u₂ (A.mulVec u₀) = 0 := congrFun (LinearMap.mem_ker.mp hu₂_mem) 0
    have h21 : dotProduct u₂ (A.mulVec u₁) = 0 := congrFun (LinearMap.mem_ker.mp hu₂_mem) 1
    -- `{u₀, u₂, u₁}` is linearly independent, hence a basis of `F³`, and `u₂ᵀ A u₂ ≠ 0`!
    have hbasis_li : LinearIndependent F ![u₀, u₂, u₁] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have hrel : c 0 • u₀ + c 1 • u₂ + c 2 • u₁ = 0 := by simpa [Fin.sum_univ_three] using hc
      have hc0 : c 0 = 0 := by
        have h := congrArg (fun x => dotProduct x (A.mulVec u₁)) hrel
        simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct, h21, h11,
          mul_zero, add_zero] at h
        rw [hsym u₀ u₁] at h
        exact (mul_eq_zero.mp h).resolve_right h01_ne
      have hc2 : c 2 = 0 := by
        have h := congrArg (fun x => dotProduct x (A.mulVec u₀)) hrel
        simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct, h00, h20,
          mul_zero, zero_add] at h
        exact (mul_eq_zero.mp h).resolve_right h01_ne
      have hc1 : c 1 = 0 := by
        simp only [hc0, hc2, zero_smul, zero_add, add_zero] at hrel
        exact (smul_eq_zero.mp hrel).resolve_right hu₂_ne
      fin_cases i <;> assumption
    have h22 : dotProduct u₂ (A.mulVec u₂) ≠ 0 := by
      intro h22_0
      have hAu2 : A.mulVec u₂ = 0 := by
        have hspan : Submodule.span F (Set.range ![u₀, u₂, u₁]) = ⊤ :=
          Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hbasis_li, Fintype.card_fin, Module.finrank_fin_fun])
        let ψ : (Fin 3 → F) →ₗ[F] F :=
          { toFun := fun x => dotProduct x (A.mulVec u₂)
            map_add' := fun x y => by simp [add_dotProduct]
            map_smul' := fun c x => by simp [smul_dotProduct] }
        have hle : Submodule.span F (Set.range ![u₀, u₂, u₁]) ≤ LinearMap.ker ψ := by
          rw [Submodule.span_le]
          rintro _ ⟨i, rfl⟩
          simp only [SetLike.mem_coe, LinearMap.mem_ker]
          fin_cases i
          · dsimp [ψ]; rw [hsym, h20]
          · exact h22_0
          · dsimp [ψ]; rw [hsym, h21]
        funext j
        have hj : Pi.single j (1 : F) ∈ LinearMap.ker ψ := hle (by rw [hspan]; trivial)
        simpa [ψ, dotProduct, Pi.single_apply] using hj
      exact hu₂_ne (Matrix.eq_zero_of_mulVec_eq_zero hdet hAu2)
    -- Rescale `u₀' := (- (u₂ᵀ A u₂) / (2 * u₁ᵀ A u₀)) • u₀` and define `T u = u 0 • u₀' + u 1 • u₂ + u 2 • u₁`
    let α := -(dotProduct u₂ (A.mulVec u₂)) / (2 * dotProduct u₁ (A.mulVec u₀))
    have hα : α ≠ 0 := div_ne_zero (neg_ne_zero.mpr h22) (mul_ne_zero h2 h01_ne)
    let Tlin : (Fin 3 → F) →ₗ[F] (Fin 3 → F) :=
      { toFun := fun u => (u 0 * α) • u₀ + u 1 • u₂ + u 2 • u₁
        map_add' := fun x y => by simp [add_mul, add_smul]; abel
        map_smul' := fun c x => by simp [smul_add, smul_smul, mul_assoc] }
    have hTinj : Function.Injective Tlin := by
      rw [injective_iff_map_eq_zero]
      intro u hu
      have h0 := Fintype.linearIndependent_iff.mp hbasis_li ![u 0 * α, u 1, u 2] (by
        simpa [Fin.sum_univ_three, Tlin] using hu)
      funext i; fin_cases i
      · exact (mul_eq_zero.mp (h0 0)).resolve_right hα
      · exact h0 1
      · exact h0 2
    let T : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F) :=
      LinearEquiv.ofBijective Tlin ⟨hTinj, LinearMap.surjective_of_injective hTinj⟩
    let c := -(dotProduct u₂ (A.mulVec u₂)) / 2
    refine ⟨T, c, div_ne_zero (neg_ne_zero.mpr h22) h2, fun u => ?_⟩
    apply mul_left_cancel₀ h2
    have hTu : T u = (u 0 * α) • u₀ + u 1 • u₂ + u 2 • u₁ := rfl
    rw [two_mul_evalQuadric_eq_dot, hTu]
    change dotProduct _ (A.mulVec _) = _
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, h00, h11, h20, h21,
      hsym u₀ u₂, hsym u₁ u₂, hsym u₀ u₁]
    dsimp [α, c]
    field_simp [h2, h01_ne]
    ring

/-! ### Pure `y`-Translation of Weierstrass Curves and Theorem 4(b) Existence -/

/-- Pure `y`-translation `(x, y) ↦ (x, y - y₀)` sends a Weierstrass curve `W` to an isomorphic
Weierstrass curve `W' = VariableChange.mk 1 0 0 y₀ • W` with the same `Δ` and an explicit
`AddEquiv` on rational points sending `(x₀, y₀) ↦ (x₀, 0)`. -/
def weierstrassYTranslate {F : Type*} [Field F] [DecidableEq F]
    (W : WeierstrassCurve F) (y₀ : F) : WeierstrassCurve F :=
  WeierstrassCurve.VariableChange.mk 1 0 0 y₀ • W

theorem weierstrassYTranslate_isElliptic {F : Type*} [Field F] [DecidableEq F]
    (W : WeierstrassCurve F) [W.IsElliptic] (y₀ : F) :
    (weierstrassYTranslate W y₀).IsElliptic := by
  refine ⟨W.Δ', ?_⟩
  rw [W.coe_Δ']
  simp [weierstrassYTranslate, WeierstrassCurve.variableChange_Δ]

/-- `AddEquiv` between `W.toAffine.Point` and `(weierstrassYTranslate W y₀).toAffine.Point`
sending `0 ↦ 0` and `(x, y) ↦ (x, y - y₀)`. -/
def weierstrassYTranslateEquiv {F : Type*} [Field F] [DecidableEq F]
    (W : WeierstrassCurve F) (y₀ : F) :
    W.toAffine.Point ≃+ (weierstrassYTranslate W y₀).toAffine.Point := by
  let W' := weierstrassYTranslate W y₀
  have ha1 : W'.a₁ = W.a₁ := by simp [W', weierstrassYTranslate, WeierstrassCurve.variableChange_a₁]
  have ha2 : W'.a₂ = W.a₂ := by simp [W', weierstrassYTranslate, WeierstrassCurve.variableChange_a₂]
  have ha3 : W'.a₃ = W.a₃ + 2 * y₀ := by simp [W', weierstrassYTranslate, WeierstrassCurve.variableChange_a₃]
  have ha4 : W'.a₄ = W.a₄ - W.a₁ * y₀ := by simp [W', weierstrassYTranslate, WeierstrassCurve.variableChange_a₄]; ring
  have ha6 : W'.a₆ = W.a₆ - W.a₃ * y₀ - y₀ ^ 2 := by simp [W', weierstrassYTranslate, WeierstrassCurve.variableChange_a₆]; ring
  have hns_iff : ∀ x y : F, W'.toAffine.Nonsingular x (y - y₀) ↔ W.toAffine.Nonsingular x y := by
    intro x y
    rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.nonsingular_iff',
      WeierstrassCurve.Affine.equation_iff, WeierstrassCurve.Affine.equation_iff]
    simp only [ha1, ha2, ha3, ha4, ha6]
    constructor <;> rintro ⟨heq, hns⟩
    · refine ⟨by linear_combination heq, ?_⟩
      rcases hns with hx | hy
      · left; intro h; apply hx; linear_combination h
      · right; intro h; apply hy; linear_combination h
    · refine ⟨by linear_combination heq, ?_⟩
      rcases hns with hx | hy
      · left; intro h; apply hx; linear_combination h
      · right; intro h; apply hy; linear_combination h
  have hnegY : ∀ x y : F, W'.toAffine.negY x (y - y₀) = W.toAffine.negY x y - y₀ := by
    intro x y; simp only [WeierstrassCurve.Affine.negY, ha1, ha3]; ring
  have hslope : ∀ x₁ x₂ y₁ y₂ : F,
      W'.toAffine.slope x₁ x₂ (y₁ - y₀) (y₂ - y₀) = W.toAffine.slope x₁ x₂ y₁ y₂ := by
    intro x₁ x₂ y₁ y₂
    unfold WeierstrassCurve.Affine.slope
    by_cases hx : x₁ = x₂
    · simp only [hx, ite_true, hnegY, sub_left_inj]
      by_cases hy : y₁ = W.toAffine.negY x₂ y₂
      · simp [hy]
      · simp only [hy, ite_false, ha1, ha2, ha4]
        congr 1 <;> ring
    · simp only [hx, ite_false]; congr 1; ring
  have haddX : ∀ x₁ x₂ ℓ : F, W'.toAffine.addX x₁ x₂ ℓ = W.toAffine.addX x₁ x₂ ℓ := by
    intro x₁ x₂ ℓ; simp [WeierstrassCurve.Affine.addX, ha1, ha2]
  have haddY : ∀ x₁ x₂ y₁ ℓ : F,
      W'.toAffine.addY x₁ x₂ (y₁ - y₀) ℓ = W.toAffine.addY x₁ x₂ y₁ ℓ - y₀ := by
    intro x₁ x₂ y₁ ℓ
    simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, haddX,
      WeierstrassCurve.Affine.negY, ha1, ha3]; ring
  refine
    { toFun := fun P => match P with
        | 0 => 0
        | .some x y h => .some x (y - y₀) ((hns_iff x y).mpr h)
      invFun := fun P => match P with
        | 0 => 0
        | .some x y h => .some x (y + y₀) ((hns_iff x (y + y₀)).mp (by simpa using h))
      left_inv := fun P => by cases P with | zero => rfl | some x y h => simp [sub_add_cancel]
      right_inv := fun P => by cases P with | zero => rfl | some x y h => simp [add_sub_cancel_right]
      map_add' := fun P Q => by
        cases P with
        | zero => cases Q <;> rfl
        | some x₁ y₁ h₁ =>
        cases Q with
        | zero => rfl
        | some x₂ y₂ h₂ =>
          by_cases hxy : x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂
          · have hxy' : x₁ = x₂ ∧ y₁ - y₀ = W'.toAffine.negY x₂ (y₂ - y₀) := by
              rw [hnegY]; exact ⟨hxy.1, by rw [hxy.2]⟩
            simp [WeierstrassCurve.Affine.Point.add_of_Y_eq hxy.1 hxy.2,
              WeierstrassCurve.Affine.Point.add_of_Y_eq hxy'.1 hxy'.2]
          · have hxy' : ¬ (x₁ = x₂ ∧ y₁ - y₀ = W'.toAffine.negY x₂ (y₂ - y₀)) := by
              rintro ⟨hx, hy⟩; rw [hnegY] at hy; exact hxy ⟨hx, by linear_combination hy⟩
            simp only [WeierstrassCurve.Affine.Point.add_some hxy,
              WeierstrassCurve.Affine.Point.add_some hxy',
              WeierstrassCurve.Affine.Point.some.injEq]
            exact ⟨by rw [hslope, haddX], by rw [hslope, haddY]⟩ }

/-- **Theorem 4(b), Existence:** For odd `q ≥ 205` and every integer `n` with
`(q + 7) / 2 ≤ n ≤ M(q)`, there exists an `[n, 4]_q` MDS code with Schur-square dimension `8`
coming from an `n`-subset `A ⊆ H` of an index-two subgroup of an elliptic curve `W/F`. -/
theorem theorem4_existence {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p m : ℕ} [CharP F p] (hp : p.Prime) (hpodd : Odd p) (hq : Fintype.card F = p ^ m)
    (hq205 : 205 ≤ Fintype.card F) (hWaterhouse : CitedWaterhouseEvenTraces F p m)
    {n : ℕ} (hn_lo : (Fintype.card F + 7) / 2 ≤ n)
    (hn_hi : n ≤ waterhouseHalfMaxOrder (Fintype.card F) p m) :
    ∃ (W : WeierstrassCurve F) (hW : W.IsElliptic) (x₀ : F)
      (hPstar : W.toAffine.Nonsingular x₀ 0)
      (H : AddSubgroup W.toAffine.Point) (A : Finset W.toAffine.Point)
      (e : Fin n ≃ A),
      H.index = 2 ∧ targetPoint W x₀ hPstar ∉ H ∧ (∀ P ∈ A, P ∈ H) ∧
      let C := generatedCode (fun i => psiPstar W x₀ hPstar (e i).1)
      IsMDSCode C 4 ∧ Module.finrank F (C * C) = 8 := by
  classical
  obtain ⟨W₀, hW₀, H₀, t₀, hH₀_card, hH₀_idx, ht₀_not, _⟩ :=
    exists_maximum_elliptic_order_indexTwo F hp hpodd hq hWaterhouse
  letI : W₀.IsElliptic := hW₀
  have ht₀_ne0 : -t₀ ≠ 0 := by
    intro h0; exact ht₀_not (by have : t₀ = 0 := neg_eq_zero.mp h0; rw [this]; exact H₀.zero_mem)
  cases hnt₀ : -t₀ with
  | zero => exact (ht₀_ne0 hnt₀).elim
  | some x₀ y₀ hns₀ =>
    let W := weierstrassYTranslate W₀ y₀
    haveI hW : W.IsElliptic := weierstrassYTranslate_isElliptic W₀ y₀
    let φ := weierstrassYTranslateEquiv W₀ y₀
    let H : AddSubgroup W.toAffine.Point := H₀.map φ.toAddMonoidHom
    have hPstar : W.toAffine.Nonsingular x₀ 0 := by
      have ha1 : W.a₁ = W₀.a₁ := by simp [W, weierstrassYTranslate, WeierstrassCurve.variableChange_a₁]
      have ha2 : W.a₂ = W₀.a₂ := by simp [W, weierstrassYTranslate, WeierstrassCurve.variableChange_a₂]
      have ha3 : W.a₃ = W₀.a₃ + 2 * y₀ := by simp [W, weierstrassYTranslate, WeierstrassCurve.variableChange_a₃]
      have ha4 : W.a₄ = W₀.a₄ - W₀.a₁ * y₀ := by simp [W, weierstrassYTranslate, WeierstrassCurve.variableChange_a₄]; ring
      have ha6 : W.a₆ = W₀.a₆ - W₀.a₃ * y₀ - y₀ ^ 2 := by simp [W, weierstrassYTranslate, WeierstrassCurve.variableChange_a₆]; ring
      rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff] at hns₀ ⊢
      dsimp [WeierstrassCurve.toAffine] at hns₀ ⊢
      simp only [ha1, ha2, ha3, ha4, ha6]
      refine ⟨by linear_combination hns₀.1, ?_⟩
      rcases hns₀.2 with hx | hy
      · left; intro h; apply hx; linear_combination h
      · right; intro h; apply hy; linear_combination h
    have hφ_Pstar : φ (-t₀) = .some x₀ 0 hPstar := by
      rw [hnt₀]; simp [φ, weierstrassYTranslateEquiv]
    have hH_card : Nat.card H = waterhouseHalfMaxOrder (Fintype.card F) p m := by
      rw [← hH₀_card]
      refine Nat.card_congr
        { toFun := fun x => ⟨φ.symm x.1, by
            obtain ⟨y, hy, hyeq⟩ := AddSubgroup.mem_map.mp x.2
            change φ y = x.1 at hyeq
            have : φ.symm x.1 = y := by rw [← hyeq, φ.symm_apply_apply]
            rwa [this]⟩
          invFun := fun y => ⟨φ y.1, AddSubgroup.mem_map.mpr ⟨y.1, y.2, rfl⟩⟩
          left_inv := fun x => Subtype.ext (φ.apply_symm_apply x.1)
          right_inv := fun y => Subtype.ext (φ.symm_apply_apply y.1) }
    have hH_idx : H.index = 2 := by
      have hW_card : Nat.card W.toAffine.Point = Nat.card W₀.toAffine.Point :=
        (Nat.card_congr φ.toEquiv).symm
      have h1 := H.index_mul_card
      have h2 := H₀.index_mul_card
      have hpos : 0 < Nat.card H₀ := by
        rw [hH₀_card]; omega
      rw [hW_card, hH_card, ← hH₀_card, ← h2, hH₀_idx] at h1
      exact Nat.eq_of_mul_eq_mul_right hpos h1
    have ht_not : targetPoint W x₀ hPstar ∉ H := by
      intro ht
      obtain ⟨P, hPH₀, hPeq⟩ := AddSubgroup.mem_map.mp ht
      change φ P = targetPoint W x₀ hPstar at hPeq
      have h1 : φ (-P) = .some x₀ 0 hPstar := by
        rw [map_neg, hPeq, targetPoint, neg_neg]
      have h2 : -P = -t₀ := φ.injective (h1.trans hφ_Pstar.symm)
      have h3 : P = t₀ := neg_inj.mp h2
      exact ht₀_not (h3 ▸ hPH₀)
    have : Finite W.toAffine.Point := finite_ellipticPoint F W
    letI : Fintype W.toAffine.Point := Fintype.ofFinite _
    let Hfin : Finset W.toAffine.Point := Finset.univ.filter (fun P => P ∈ H)
    have hHfin_card : Hfin.card = waterhouseHalfMaxOrder (Fintype.card F) p m := by
      rw [← hH_card, Nat.card_eq_fintype_card, ← Fintype.card_coe]
      exact (Fintype.card_congr
        { toFun := fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
          invFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }).symm
    obtain ⟨A, hAHfin, hAcard⟩ := Finset.exists_subset_card_eq (hHfin_card.symm ▸ hn_hi)
    have hAH : ∀ P ∈ A, P ∈ H := fun P hP => (Finset.mem_filter.mp (hAHfin hP)).2
    let e : Fin n ≃ A := (Fintype.equivFinOfCardEq (by simpa using hAcard)).symm
    have h23 : 23 ≤ A.card := by omega
    obtain ⟨himg_card, harc⟩ := psiPstar_subset_isArc W x₀ hPstar H ht_not A hAH
    have hrank := psiPstar_subset_schurRank_eq_eight W x₀ hPstar H ht_not A hAH h23
    have hinj : Function.Injective (fun i => psiPstar W x₀ hPstar (e i).1) := by
      intro i j hij
      exact e.injective (Subtype.ext (psiPstar_not_proportional W x₀ hPstar one_ne_zero (by simpa using hij)))
    have himg : Finset.univ.image (fun i => psiPstar W x₀ hPstar (e i).1) = A.image (psiPstar W x₀ hPstar) := by
      ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨(e i).1, (e i).2, rfl⟩
      · rintro ⟨P, hPA, rfl⟩; exact ⟨e.symm ⟨P, hPA⟩, by simp⟩
    have harc' : IsArc F (Finset.univ.image (fun i => psiPstar W x₀ hPstar (e i).1)) := by
      rwa [himg]
    have hreidx : Module.finrank F (quadraticEvaluation (fun i => psiPstar W x₀ hPstar (e i).1)).range =
        Module.finrank F (quadraticEvaluation (fun P : A => psiPstar W x₀ hPstar P.1)).range := by
      let ψ : (Fin n → F) ≃ₗ[F] (A → F) := LinearEquiv.funCongrLeft F F e.symm
      have hmap : Submodule.map ψ.toLinearMap (quadraticEvaluation (fun i => psiPstar W x₀ hPstar (e i).1)).range =
          (quadraticEvaluation (fun P : A => psiPstar W x₀ hPstar P.1)).range := by
        ext g; simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_coe]
        constructor
        · rintro ⟨_, ⟨Q, rfl⟩, rfl⟩; exact ⟨Q, by funext P; simp [ψ, quadraticEvaluation]⟩
        · rintro ⟨Q, rfl⟩; exact ⟨_, ⟨Q, rfl⟩, by funext P; simp [ψ, quadraticEvaluation]⟩
      rw [← hmap, LinearEquiv.finrank_map_eq]
    refine ⟨W, hW, x₀, hPstar, H, A, e, hH_idx, ht_not, hAH,
      isMDSCode_generatedCode_of_isArc (by omega) _ hinj harc', ?_⟩
    rw [← quadraticEvaluation_range_eq_schurSquare, hreidx, hrank]

end InfoTheory.PaperProofs.NonGrsMdsSchurClassification
